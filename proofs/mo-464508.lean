import OMAStatements.S_mo_464508
import Mathlib
open OMA.S_mo_464508 Module LinearMap
namespace JProof
noncomputable section
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] {n a : ℕ}

abbrev EndK (K V : Type) [Field K] [AddCommGroup V] [Module K V] := Module.End K V
abbrev F (K : Type) (n : ℕ) := Fin n → K
variable {W U : Type} [AddCommGroup W] [Module K W] [AddCommGroup U] [Module K U]

def Sim (T : EndK K V) (S : EndK K W) :=
  ∃ e : V ≃ₗ[K] W, ∀ x, e (T x) = S (e x)

lemma Sim.trans {T : EndK K V} {S : EndK K W} {R : EndK K U}
    (h : Sim T S) (g : Sim S R) : Sim T R := by
  obtain ⟨e, he⟩ := h
  obtain ⟨d, hd⟩ := g
  exact ⟨e.trans d, fun x => by simp [he, hd]⟩

lemma Sim.symm {T : EndK K V} {S : EndK K W} (h : Sim T S) : Sim S T := by
  obtain ⟨e, he⟩ := h
  exact ⟨e.symm, fun x => by apply e.injective; simp [he]⟩

def rk (T : EndK K V) (k : ℕ) := finrank K (range (T ^ k))

lemma Sim.ranks {T : EndK K V} {S : EndK K W} (h : Sim T S) (k : ℕ) :
    rk T k = rk S k := by
  obtain ⟨e, he⟩ := h
  have p (x : V) : e ((T ^ k) x) = (S ^ k) (e x) := by
    induction k with
    | zero => simp
    | succ k ih => simp only [pow_succ', Module.End.mul_apply, he, ih]
  have q : (range (T ^ k)).map e.toLinearMap = range (S ^ k) := by
    rw [← range_comp, show e.toLinearMap.comp (T ^ k) = (S ^ k).comp e.toLinearMap from
      LinearMap.ext p, range_comp, e.range, Submodule.map_top]
  unfold rk
  rw [← q, LinearEquiv.finrank_map_eq]

lemma rkProd [FiniteDimensional K V] [FiniteDimensional K W]
    (T : EndK K V) (S : EndK K W) (k : ℕ) :
    rk (T.prodMap S) k = rk T k + rk S k := by
  have p : (T.prodMap S) ^ k = (T ^ k).prodMap (S ^ k) := by
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ, ih, pow_succ, pow_succ]; rfl
  unfold rk
  rw [p, range_prodMap]
  let A := range (T ^ k)
  let B := range (S ^ k)
  let e : A.prod B ≃ₗ[K] A × B :=
    { toFun := fun x => (⟨x.val.1,x.property.1⟩,⟨x.val.2,x.property.2⟩)
      invFun := fun x => ⟨(x.1,x.2),x.1.property,x.2.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact e.finrank_eq.trans (Module.finrank_prod ..)

lemma rkZero [FiniteDimensional K V] (T : EndK K V) (k : ℕ) :
    rk T k = 0 ↔ T ^ k = 0 := by
  rw [rk, Submodule.finrank_eq_zero, range_eq_bot]

def sh (K : Type) [Field K] (a : ℕ) : EndK K (F K a) where
  toFun x i := if h : i.val + 1 < a then x ⟨_,h⟩ else 0
  map_add' x y := by ext i; simp; split <;> simp
  map_smul' c x := by ext i; simp

lemma shift (x : F K a) (i : Fin a) :
    sh K a x i = if h : i.val + 1 < a then x ⟨_,h⟩ else 0 := rfl

lemma shiftPow (k : ℕ) (x : F K a) (i : Fin a) :
    (sh K a ^ k) x i = if h : i.val + k < a then x ⟨_,h⟩ else 0 := by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, shift]
    split
    · rw [ih]
      simp only [Nat.add_assoc, add_comm 1 k]
    · rw [dif_neg (by omega)]

lemma shiftZero (k : ℕ) : sh K a ^ k = 0 ↔ a ≤ k := by
  constructor
  · intro h
    by_contra! h'
    have v := shiftPow k (fun _ : Fin a => (1 : K)) ⟨0,by omega⟩
    simp [h,h'] at v
  · intro h
    apply LinearMap.ext; intro x; funext i
    rw [shiftPow, dif_neg (by omega)]
    rfl

lemma splitOff (T : EndK K V) (h : T ^ (a+1) = 0) (g : T ^ a ≠ 0) :
    ∃ (W : Submodule K V) (S : EndK K W), Sim T ((sh K (a+1)).prodMap S) := by
  obtain ⟨v,hv⟩ : ∃ v, (T ^ a) v ≠ 0 := by
    by_contra! h'
    exact g (LinearMap.ext h')
  obtain ⟨f,hf⟩ := Module.Projective.exists_dual_eq_one K hv
  let R : V →ₗ[K] F K (a+1) := LinearMap.pi fun i => f.comp (T ^ i.val)
  have hr (x : V) : R (T x) = sh K (a+1) (R x) := by
    funext i
    change f ((T ^ i.val) (T x)) = _
    rw [shift, ← Module.End.mul_apply, ← pow_succ]
    split
    · rfl
    · rw [show i.val + 1 = a+1 by omega, h]; simp
  let L : F K (a+1) →ₗ[K] V :=
    { toFun := fun x => ∑ i : Fin (a+1), x i • (T ^ (a-i.val)) v
      map_add' := by intros; simp [add_smul, Finset.sum_add_distrib]
      map_smul' := by intros; simp [Finset.smul_sum, mul_smul] }
  have hl (x : F K (a+1)) : T (L x) = L (sh K (a+1) x) := by
    change T (∑ i : Fin (a+1), x i • (T ^ (a-i.val)) v) =
      ∑ i : Fin (a+1), sh K (a+1) x i • (T ^ (a-i.val)) v
    rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc (fun i : Fin (a+1) =>
      sh K (a+1) x i • (T ^ (a-i.val)) v), map_add, map_smul, map_sum]
    simp only [Fin.val_zero, Nat.sub_zero, ← Module.End.mul_apply, ← pow_succ', h,
      LinearMap.zero_apply, smul_zero, zero_add, shift, Fin.val_last, lt_self_iff_false,
      ↓reduceDIte, zero_smul, add_zero]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul, ← Module.End.mul_apply, ← pow_succ', dif_pos (by simp)]
    rw [show a - i.succ.val + 1 = a - i.castSucc.val by simp; omega]
    rfl
  have inj : Function.Injective (R.comp L) := by
    suffices ∀ (k : ℕ) (x : F K (a+1)), (sh K (a+1) ^ k) x = 0 →
        R (L x) = 0 → x = 0 by
      exact (injective_iff_map_eq_zero _).mpr fun x hx =>
        this (a+1) x (by rw [(shiftZero _).mpr le_rfl]; rfl) hx
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro x hx hz
      have hs := ih (sh K (a+1) x) (by rwa [pow_succ, Module.End.mul_apply] at hx)
        (by rw [← hl, hr, hz, map_zero])
      have z (i : Fin (a+1)) (hi : i ≠ 0) : x i = 0 := by
        obtain ⟨j,rfl⟩ := Fin.exists_succ_eq_of_ne_zero hi
        have u := congrFun hs j.castSucc
        rw [shift, dif_pos (by simp)] at u
        exact u
      have lx : L x = x 0 • (T ^ a) v := by
        change (∑ i : Fin (a+1), x i • (T ^ (a-i.val)) v) = _
        rw [Finset.sum_eq_single 0]
        · simp
        · intro i _ hi; rw [z i hi, zero_smul]
        · simp
      have u := congrFun hz 0
      change f ((T ^ 0) (L x)) = 0 at u
      simp [lx,hf] at u
      funext i
      by_cases hi : i = 0
      · subst i; exact u
      · exact z i hi
  let W := ker R
  let S : EndK K W := T.restrict (p := W) (by
    intro x hx
    exact show R (T x) = 0 by rw [hr, show R x = 0 from hx, map_zero])
  let D := L.coprod W.subtype
  have b : Function.Bijective D := by
    constructor
    · apply (injective_iff_map_eq_zero _).mpr
      rintro ⟨x,y⟩ hxy
      change L x + y.val = 0 at hxy
      have e : x = 0 := inj (show R (L x) = R (L 0) by
        rw [eq_neg_of_add_eq_zero_left hxy, map_neg, show R y.val = 0 from y.property]
        simp)
      subst x
      simp at hxy
      exact Prod.ext rfl hxy
    · intro x
      obtain ⟨y,hy⟩ := LinearMap.injective_iff_surjective.mp inj (R x)
      refine ⟨(y,⟨x - L y,show R (x - L y) = 0 by rw [map_sub, show R (L y) = R x from hy, sub_self]⟩),?_⟩
      exact add_sub_cancel .. 
  refine ⟨W,S,Sim.symm ?_⟩
  refine ⟨LinearEquiv.ofBijective D b, ?_⟩
  rintro ⟨x,y⟩
  change L (sh K (a+1) x) + T y.val = T (L x + y.val)
  rw [map_add, hl]

abbrev M (K : Type) (n : ℕ) := Matrix (Fin n) (Fin n) K
def J (K : Type) [Field K] (l : List ℕ) : EndK K (F K (listSum l)) :=
  (Matrix.of fun i j : Fin (listSum l) =>
    if inJordanSuper l 0 i.val j.val then (1 : K) else 0).mulVecLin

lemma edge {l : List ℕ} {o i j : ℕ} (h : inJordanSuper l o i j) :
    o ≤ i ∧ j = i+1 := by
  induction l generalizing o with
  | nil => simp [inJordanSuper] at h
  | cons a l ih =>
    rw [inJordanSuper] at h
    split at h
    · omega
    · specialize ih h; omega

lemma offset (l : List ℕ) (o i j a : ℕ) :
    inJordanSuper l (a+o) (a+i) (a+j) = inJordanSuper l o i j := by
  induction l generalizing o with
  | nil => rfl
  | cons b l ih =>
    simp only [inJordanSuper, Nat.add_assoc, Nat.add_le_add_iff_left,
      Nat.add_lt_add_iff_left, Nat.add_left_cancel_iff, ih]

lemma jsplit (K : Type) [Field K] (a : ℕ) (l : List ℕ) :
    Sim (J K (a::l)) ((sh K a).prodMap (J K l)) := by
  let b := listSum l
  let e : F K (a+b) ≃ₗ[K] F K a × F K b :=
    { toFun := fun x => (fun i => x (i.castAdd b),fun i => x (i.natAdd a))
      invFun := fun x => Fin.append x.1 x.2
      left_inv := by
        intro x; funext i; cases i using Fin.addCases <;> simp
      right_inv := by intro x; ext <;> simp
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine ⟨e, fun x => Prod.ext ?_ ?_⟩
  · funext i
    change (∑ j : Fin (a+b), (if inJordanSuper (a::l) 0 i.val j.val then (1 : K) else 0) * x j)
      = sh K a (fun i => x (i.castAdd b)) i
    rw [shift]
    have p (j : Fin (a+b)) : inJordanSuper (a::l) 0 i.val j.val = true ↔
        i.val+1 < a ∧ j.val = i.val+1 := by
      have u : inJordanSuper l a i.val j.val ≠ true := fun h => (Nat.not_le.mpr i.isLt) (edge h).1
      simp [inJordanSuper,u]
    split
    next h =>
      rw [Finset.sum_eq_single (⟨i.val+1,by omega⟩ : Fin (a+b))]
      · rw [if_pos ((p _).mpr ⟨h,rfl⟩), one_mul]; rfl
      · intro j _ hj
        simp [p, show j.val ≠ i.val+1 from fun he => hj (Fin.ext he)]
      · simp
    next h => simp [p,h]
  · funext i
    change (∑ j : Fin (a+b), (if inJordanSuper (a::l) 0 (a+i.val) j.val then (1 : K) else 0) * x j)
      = ∑ j : Fin b, (if inJordanSuper l 0 i.val j.val then (1 : K) else 0) * x (j.natAdd a)
    rw [Fin.sum_univ_add]
    have h : ¬ a + i.val + 1 < a := by omega
    have g (j : Fin a) : inJordanSuper l a (a+i.val) j.val ≠ true := by
      intro hu; have := edge hu; omega
    have u (j : Fin b) := offset l 0 i.val j.val a
    simp only [Nat.add_zero] at u
    simp [inJordanSuper,h,g,u]

def ranks (K : Type) [Field K] (k : ℕ) : List ℕ → ℕ
  | [] => 0
  | a::l => rk (sh K a) k + ranks K k l

lemma rankJ (K : Type) [Field K] (k : ℕ) (l : List ℕ) :
    rk (J K l) k = ranks K k l := by
  induction l with
  | nil =>
    rw [ranks, rkZero]
    apply LinearMap.ext; intro x; funext i; exact Fin.elim0 i
  | cons a l ih => rw [(jsplit K a l).ranks, rkProd, ih, ranks]

lemma maxR (K : Type) [Field K] (k : ℕ) (l : List ℕ) (h : IsDescPos l) :
    ranks K k l = 0 ↔ l.headD 0 ≤ k := by
  induction l with
  | nil => simp [ranks]
  | cons a l ih =>
    have u : IsDescPos l ∧ l.headD 0 ≤ a := by
      cases l <;> simp [IsDescPos] at *; tauto
    rw [ranks, Nat.add_eq_zero_iff, rkZero, shiftZero, ih u.1]
    simp only [List.headD_cons]
    omega

lemma uniq (K : Type) [Field K] (l r : List ℕ) (h : IsDescPos l) (g : IsDescPos r)
    (p : ∀ k, ranks K k l = ranks K k r) : l = r := by
  induction l generalizing r with
  | nil =>
    have u := (maxR K 0 r g).mp (p 0).symm
    cases r with
    | nil => rfl
    | cons b r => cases r <;> simp [IsDescPos] at g u <;> omega
  | cons a l ih =>
    have q (k : ℕ) := (maxR K k (a::l) h).symm.trans ((congrArg (· = 0) (p k)).to_iff.trans (maxR K k r g))
    cases r with
    | nil =>
      have u := (q 0).mpr le_rfl
      cases l <;> simp [IsDescPos] at h u <;> omega
    | cons b r =>
      have e : a = b := le_antisymm ((q b).mpr le_rfl) ((q a).mp le_rfl)
      subst b
      congr 1
      apply ih r
      · cases l <;> simp [IsDescPos] at *; tauto
      · cases r <;> simp [IsDescPos] at *; tauto
      · intro k; exact Nat.add_left_cancel (p k)

lemma decomp [FiniteDimensional K V] (T : EndK K V) (m : ℕ) (hm : T ^ m = 0) :
    ∃ l, IsDescPos l ∧ Sim T (J K l) := by
  classical
  induction hd0 : finrank K V using Nat.strong_induction_on generalizing V m with
  | h d ih =>
    let k := Nat.find (show ∃ r : ℕ, T ^ r = 0 from ⟨m,hm⟩)
    have hk : T ^ k = 0 := Nat.find_spec (show ∃ r : ℕ, T ^ r = 0 from ⟨m,hm⟩)
    have hg : ∀ i < k, T ^ i ≠ 0 := fun _ h => Nat.find_min _ h
    generalize k = j at hk hg
    cases j with
    | zero =>
      have hz (x : V) : x = 0 := DFunLike.congr_fun hk x
      refine ⟨[], trivial, ⟨{
        toFun := fun _ => 0, invFun := fun _ => 0,
        left_inv := fun x => (hz x).symm, right_inv := fun x => funext fun i => Fin.elim0 i,
        map_add' := by simp, map_smul' := by simp }, ?_⟩⟩
      intro x; funext i; exact Fin.elim0 i
    | succ a =>
      obtain ⟨W,S,p⟩ := splitOff T hk (hg a (by omega))
      have hd : d = a+1 + finrank K W := by
        obtain ⟨e,_⟩ := p
        rw [← hd0,e.finrank_eq,Module.finrank_prod,finrank_pi]
        simp
      have u := p.ranks (a+1)
      rw [(rkZero _ _).mpr hk,rkProd] at u
      have hs := (Nat.add_eq_zero_iff.mp u.symm).2
      obtain ⟨l,hl,q⟩ := ih (finrank K W) (by omega) S (a+1) ((rkZero _ _).mp hs) rfl
      have hb : l.headD 0 ≤ a+1 := (maxR K _ _ hl).mp (by rw [← rankJ, ← q.ranks, hs])
      refine ⟨(a+1)::l, ?_, p.trans (Sim.trans ?_ (jsplit K (a+1) l).symm)⟩
      · cases l <;> simp [IsDescPos] at *; tauto
      · obtain ⟨e,he⟩ := q
        exact ⟨(LinearEquiv.refl K _).prodCongr e, fun x => Prod.ext rfl (he x.2)⟩

lemma sizeJ (K : Type) [Field K] (l : List ℕ) :
    finrank K (F K (listSum l)) = listSum l := by simp [F]

abbrev mx (x : Mat n K) : M K n := Matrix.of x

lemma fs (x : Fin n → K) : finSum x = ∑ i, x i := by
  induction n with
  | zero => simp [finSum]
  | succ n ih => rw [finSum, ih, Fin.sum_univ_castSucc]; rfl

lemma mm (x y : Mat n K) : mx (matMul x y) = mx x * mx y := by
  ext i j; exact fs _

lemma mp (x : Mat n K) (m : ℕ) : mx (matPow x m) = mx x ^ m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [matPow,mm,ih,pow_succ]

lemma mt (x : Mat n K) : matTrace x = (mx x).trace := fs _

lemma conjIff (x y : Mat n K) : OMA.S_mo_464508.IsConj x y ↔
    Sim (mx x).toLin' (mx y).toLin' := by
  constructor
  · rintro ⟨P,Q,h,g,b⟩
    have pq : mx P * mx Q = 1 := by rw [← mm,h]; rfl
    have qp : mx Q * mx P = 1 := by rw [← mm,g]; rfl
    have t : mx y = mx P * (mx x * mx Q) := by rw [← b,mm,mm]
    let e : F K n ≃ₗ[K] F K n := {
      (mx P).toLin' with
      invFun := (mx Q).toLin'
      left_inv := fun v => by
        change ((mx Q).toLin'.comp (mx P).toLin') v = v
        rw [← Matrix.toLin'_mul,qp,Matrix.toLin'_one]; rfl
      right_inv := fun v => by
        change ((mx P).toLin'.comp (mx Q).toLin') v = v
        rw [← Matrix.toLin'_mul,pq,Matrix.toLin'_one]; rfl }
    refine ⟨e,fun v => ?_⟩
    change ((mx P).toLin'.comp (mx x).toLin') v = ((mx y).toLin'.comp (mx P).toLin') v
    rw [← Matrix.toLin'_mul, ← Matrix.toLin'_mul,t,mul_assoc,mul_assoc,qp,mul_one]
  · rintro ⟨e,h⟩
    have aux (A : EndK K (F K n)) : ∃ z : Mat n K, (mx z).toLin' = A := by
      obtain ⟨Z,hz⟩ := Matrix.toLin'.surjective A
      exact ⟨Z,hz⟩
    obtain ⟨P,hp⟩ := aux e.toLinearMap
    obtain ⟨Q,hq⟩ := aux e.symm.toLinearMap
    refine ⟨P,Q,?_,?_,?_⟩
    · change mx (matMul P Q) = 1
      apply Matrix.toLin'.injective
      rw [mm,Matrix.toLin'_mul,hp,hq,Matrix.toLin'_one]
      exact LinearMap.ext e.apply_symm_apply
    · change mx (matMul Q P) = 1
      apply Matrix.toLin'.injective
      rw [mm,Matrix.toLin'_mul,hp,hq,Matrix.toLin'_one]
      exact LinearMap.ext e.symm_apply_apply
    · change mx (matMul P (matMul x Q)) = mx y
      apply Matrix.toLin'.injective
      rw [mm,mm,Matrix.toLin'_mul,Matrix.toLin'_mul,hp,hq]
      apply LinearMap.ext; intro v
      simpa using h (e.symm v)

lemma jr (l : Partition n) (k : ℕ) :
    rk (mx (jordanMat (K := K) l)).toLin' k = ranks K k l.val := by
  rcases l with ⟨l,h,g⟩
  subst n
  exact rankJ K k l

lemma nilJ (l : Partition n) : matPow (jordanMat (K := K) l) n = matZero := by
  have hn : l.val.headD 0 ≤ n := by
    apply le_trans _ l.property.2.le 
    cases l.val <;> simp [listSum]
  have z := (rkZero _ _).mp ((jr (K := K) l n).trans ((maxR K n _ l.property.1).mpr hn))
  change mx (matPow (jordanMat (K := K) l) n) = 0
  apply Matrix.toLin'.injective
  rw [mp,Matrix.toLin'_pow,z,map_zero]

lemma classify (x : Mat n K) (h : OMA.S_mo_464508.IsNilpotent x) :
    ∃ l : Partition n, OMA.S_mo_464508.IsConj x (jordanMat l) ∧
      ∀ r : Partition n, OMA.S_mo_464508.IsConj x (jordanMat r) → r = l := by
  obtain ⟨m,hm⟩ := h
  have z : (mx x).toLin' ^ m = 0 := by
    rw [← Matrix.toLin'_pow,← mp,hm]
    exact map_zero Matrix.toLin'
  obtain ⟨l,hl,s⟩ := decomp _ _ z
  have sz : listSum l = n := by
    obtain ⟨e,_⟩ := s
    rw [← sizeJ K,← e.finrank_eq]; simp
  subst n
  let p : Partition (listSum l) := ⟨l,hl,rfl⟩
  refine ⟨p,(conjIff _ _).mpr s,fun r hr => Subtype.ext (uniq K _ _ r.property.1 hl ?_)⟩
  intro k
  rw [← jr (K := K),← ((conjIff _ _).mp hr).ranks,s.ranks,rankJ]

lemma fEdge (l : List ℕ) (o i j : ℕ) (h : ¬inJordanSuper l o j i) :
    jmFEntry (K := K) l o i j = 0 := by
  induction l generalizing o with
  | nil => rfl
  | cons a l ih =>
    rw [jmFEntry]
    rw [inJordanSuper] at h
    split at h
    · contradiction
    · rw [if_neg (by assumption)]; exact ih _ h

lemma hEdge (l : List ℕ) (o i j : ℕ) (h : inJordanSuper l o i j) :
    jmHEntry (K := K) l o i - jmHEntry l o j = 2 := by
  induction l generalizing o with
  | nil => contradiction
  | cons a l ih =>
    rw [inJordanSuper] at h
    rw [jmHEntry,jmHEntry]
    split at h
    · rw [if_pos (by omega),if_pos (by omega),show j-o = i-o+1 by omega]
      push_cast; ring
    · have := edge h
      rw [if_neg (by omega),if_neg (by omega)]
      exact ih _ h

lemma bound (l : List ℕ) (o i j : ℕ) (h : inJordanSuper l o i j) :
    j < o + listSum l := by
  induction l generalizing o with
  | nil => contradiction
  | cons a l ih =>
    rw [listSum]
    rw [inJordanSuper] at h
    split at h
    · omega
    · specialize ih _ h; omega

lemma diff (l : List ℕ) (o i : ℕ) :
    jmFEntry (K := K) l o (i+1) i -
    (if i = 0 then 0 else jmFEntry l o i (i-1)) = jmHEntry l o i := by
  induction l generalizing o with
  | nil => simp [jmFEntry,jmHEntry]
  | cons a l ih =>
    rw [jmFEntry,jmFEntry,jmHEntry]
    by_cases c : o ≤ i ∧ i < o+a
    · rw [if_pos c]
      have z (x y : ℕ) (hy : y < o+a) : jmFEntry (K := K) l (o+a) x y = 0 :=
        fEdge _ _ _ _ fun h => (Nat.not_le.mpr hy) (edge h).1
      rw [z _ i c.2, z _ (i-1) (by omega)]
      split_ifs <;>
        first
        | omega
        | (try rw [show i - 1 - o + 1 = i - o by omega,
              show a - 1 - (i - 1 - o) = a - (i-o) by omega])
          (try rw [show a - (i-o) = 1 by omega])
          (try rw [show a - 1 = i-o by omega])
          (try rw [show i-o = 0 by omega])
          simp only [Nat.sub_zero, Nat.cast_mul, Nat.cast_add, Nat.cast_zero, Nat.cast_one,
            Nat.cast_sub (show i-o ≤ a-1 by omega),
            Nat.cast_sub (show i-o ≤ a by omega), Nat.cast_sub (show 1 ≤ a by omega)]
          ring
    · rw [if_neg c, if_neg (by omega), if_neg (show ¬(o ≤ i-1 ∧ i-1+1 < o+a ∧ i = i-1+1) by omega)]
      exact ih _

lemma trE (l : Partition n) : matTrace (jordanMat (K := K) l) = 0 := by
  rw [matTrace,fs]
  apply Finset.sum_eq_zero
  intro i _
  exact if_neg fun h => by have := edge h; omega

lemma trF (l : Partition n) : matTrace (jmF (K := K) l) = 0 := by
  rw [matTrace,fs]
  apply Finset.sum_eq_zero
  intro i _
  exact fEdge _ _ _ _ fun h => by have := edge h; omega

lemma brH (l : Partition n) (x : Mat n K) (i j : Fin n) :
    matBracket (jmH l) x i j =
      (jmHEntry l.val 0 i.val - jmHEntry l.val 0 j.val) * x i j := by
  simp [matBracket,matSub,matMul,fs,jmH,mul_ite,mul_sub,mul_comm]

lemma ef (l : Partition n) : matBracket (jmE (K := K) l) (jmF l) = jmH l := by
  funext i j
  have p (k : Fin n) : jmE l i k * jmF (K := K) l k j =
      if i = j ∧ k.val = i.val+1 then jmF l k j else 0 := by
    unfold jmE jordanMat jmF
    by_cases h : inJordanSuper l.val 0 j.val k.val
    · have := edge h
      by_cases e : i = j
      · subst j; rw [if_pos h,if_pos ⟨rfl,this.2⟩,one_mul] 
      · rw [if_neg (show ¬inJordanSuper l.val 0 i.val k.val by
          intro u; have := edge u; omega)]
        simp [e]
    · simp [fEdge _ _ _ _ h]
  have q (k : Fin n) : jmF (K := K) l i k * jmE l k j =
      if i = j ∧ i.val = k.val+1 then jmF l i k else 0 := by
    unfold jmE jordanMat jmF
    by_cases h : inJordanSuper l.val 0 k.val i.val
    · have := edge h
      by_cases e : i = j
      · subst j; rw [if_pos h,if_pos ⟨rfl,this.2⟩,mul_one]
      · rw [if_neg (show ¬inJordanSuper l.val 0 k.val j.val by
          intro u; have := edge u; omega)]
        simp [e]
    · simp [fEdge _ _ _ _ h]
  simp only [matBracket,matSub,matMul,fs,p,q,jmH]
  by_cases e : i = j
  · subst j
    simp only [true_and,↓reduceIte,jmF]
    rw [← diff]
    congr 1
    · by_cases hi : i.val + 1 < n
      · rw [Finset.sum_eq_single (⟨_,hi⟩ : Fin n)]
        · simp
        · intro k _ hk; exact if_neg fun u => hk (Fin.ext u)
        · simp
      · rw [fEdge _ _ (i.val+1) i.val (by
          intro u; have := bound _ _ _ _ u; rw [l.property.2] at this; omega)]
        exact Finset.sum_eq_zero fun k _ => if_neg (by omega)
    · split
      · exact Finset.sum_eq_zero fun k _ => if_neg (by omega)
      · rw [Finset.sum_eq_single (⟨i.val-1,by omega⟩ : Fin n)]
        · rw [if_pos (by simp; omega)]
        · intro k _ hk; exact if_neg fun u => hk (Fin.ext (by simp; omega))
        · simp
  · simp [e]

lemma mb (x y : Mat n K) : mx (matBracket x y) = mx x * mx y - mx y * mx x := by
  rw [← mm,← mm]; rfl

lemma triple (l : Partition n) :
    IsSL2Triple (matBracket (n := n) (K := K)) (jmE l) (jmH l) (jmF l) ∧
    matTrace (jmE (K := K) l) = 0 ∧ matTrace (jmH (K := K) l) = 0 ∧
    matTrace (jmF (K := K) l) = 0 := by
  refine ⟨⟨?_,?_,ef l⟩,trE l,?_,trF l⟩
  · funext i j
    rw [brH]
    unfold matScale jmE jordanMat
    split
    next h => rw [hEdge _ _ _ _ h]
    · simp
  · funext i j
    rw [brH]
    unfold matScale jmF
    by_cases h : inJordanSuper l.val 0 j.val i.val
    · rw [← neg_sub, hEdge _ _ _ _ h]
    · simp [fEdge _ _ _ _ h]
  · rw [← ef, mt, mb, Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]

def term (A : M K n) (i : ℕ) := (natFact i : K)⁻¹ • (A ^ i)
def ex (A : M K n) (r : ℕ) := ∑ i ∈ Finset.range r, term A i

lemma fac (k : ℕ) : natFact k = k.factorial := by
  induction k with
  | zero => rfl
  | succ k ih => rw [natFact, ih, Nat.factorial_succ]

lemma coeff (k i : ℕ) (hi : i ≤ k) (h : (natFact k : K) ≠ 0) :
    (natFact k : K)⁻¹ * k.choose i =
      (natFact i : K)⁻¹ * (natFact (k-i) : K)⁻¹ := by
  simp only [fac] at *
  have p : (k.choose i : K) * i.factorial * (k-i).factorial = k.factorial := by
    rw [← Nat.cast_mul,← Nat.cast_mul,Nat.choose_mul_factorial_mul_factorial hi]
  rw [← p] at h ⊢
  obtain ⟨⟨hc,ha⟩,hb⟩ := (mul_ne_zero_iff.trans (and_congr_left' mul_ne_zero_iff)).mp h
  field_simp

lemma expansion (e x : Mat n K) (k : ℕ) (h : (natFact k : K) ≠ 0) :
    (natFact k : K)⁻¹ • mx (adPow e k x) =
    ∑ i ∈ Finset.range (k+1), term (mx e) i * mx x * term (-mx e) (k-i) := by
  let L : Module.End K (M K n) := LinearMap.mulLeft K (mx e)
  let R : Module.End K (M K n) := LinearMap.mulRight K (-mx e)
  have c : Commute L R := by
    apply LinearMap.ext
    intro y
    exact (mul_assoc (mx e) y (-mx e)).symm
  have pl (i : ℕ) (y : M K n) : (L ^ i) y = mx e ^ i * y := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ',Module.End.mul_apply,ih,pow_succ',mul_assoc]; rfl
  have pr (i : ℕ) (y : M K n) : (R ^ i) y = y * (-mx e) ^ i := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ',Module.End.mul_apply,ih,pow_succ,← mul_assoc]; rfl
  have ad (i : ℕ) : mx (adPow e i x) = ((L+R)^i) (mx x) := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [adPow,mb,ih,pow_succ',Module.End.mul_apply,LinearMap.add_apply,sub_eq_add_neg,← mul_neg]
      rfl
  rw [ad,c.add_pow,LinearMap.sum_apply,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Module.End.mul_apply,Module.End.natCast_apply,map_nsmul,Module.End.mul_apply,pl,pr,
    ← Nat.cast_smul_eq_nsmul K,smul_smul,coeff k i (by simpa using hi) h]
  simp [term,smul_smul,mul_assoc,mul_comm]

lemma exSum (e x : Mat n K) (r : ℕ) :
    mx (expAd r e x) = ∑ k ∈ Finset.range r, (natFact k : K)⁻¹ • mx (adPow e k x) := by
  induction r with
  | zero => rw [Finset.sum_range_zero]; rfl
  | succ r ih => rw [Finset.sum_range_succ,← ih]; rfl

variable {m : ℕ}
lemma exForm (e x : Mat n K) (z : mx e ^ m = 0)
    (h : ∀ j < 2*m, (natFact j : K) ≠ 0) :
    mx (expAd (2*m) e x) = ex (mx e) (2*m) * mx x * ex (-mx e) (2*m) := by
  rw [exSum]
  let f := fun i j => term (mx e) i * mx x * term (-mx e) j
  trans ∑ k ∈ Finset.range (2*m), ∑ i ∈ Finset.range (k+1), f i (k-i)
  · exact Finset.sum_congr rfl fun k hk => expansion _ _ _ (h k (Finset.mem_range.mp hk))
  rw [Finset.sum_range_diag_flip,ex,ex,Finset.sum_mul,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_subset (Finset.range_mono (Nat.sub_le _ _))
  intro j _ hj
  simp only [Finset.mem_range] at hj
  by_cases hi : m ≤ i
  · simp [f,term,pow_eq_zero_of_le hi z]
  · have zn : (-mx e) ^ m = 0 := by rw [neg_pow,z,mul_zero]
    simp [f,term,pow_eq_zero_of_le (show m ≤ j by omega) zn]

lemma inverse (e : Mat n K) (z : mx e ^ m = 0)
    (h : ∀ j < 2*m, (natFact j : K) ≠ 0) :
    ex (mx e) (2*m) * ex (-mx e) (2*m) = 1 := by
  by_cases hm : m = 0
  · subst m
    rw [pow_zero] at z
    simp [ex,z]
  have ad (i : ℕ) : mx (adPow e (i+1) matId) = 0 := by
    induction i with
    | zero =>
      rw [adPow,mb,adPow,show mx (matId (K := K) (n := n)) = 1 from rfl]
      simp
    | succ i ih => rw [adPow,mb,ih]; simp
  rw [← mul_one (ex (mx e) (2*m))]
  have p := exForm e matId z h
  change _ = ex (mx e) (2*m) * 1 * ex (-mx e) (2*m) at p
  rw [← p,exSum,Finset.sum_eq_single 0]
  · simp [natFact,adPow]; rfl
  · rintro (_|i) _ hi
    · contradiction
    · rw [ad,smul_zero]
  · simp; omega

lemma expo (e : Mat n K) (he : matPow e m = matZero)
    (h : ∀ j < 2*m, (natFact j : K) ≠ 0) :
    (∀ x y : Mat n K, expAd (2*m) e (matBracket x y) =
      matBracket (expAd (2*m) e x) (expAd (2*m) e y)) ∧
    (∀ x : Mat n K, expAd (2*m) e (expAd (2*m) (matNeg e) x) = x) ∧
    (∀ x : Mat n K, matTrace (expAd (2*m) e x) = matTrace x) ∧
    (∀ x : Mat n K, OMA.S_mo_464508.IsNilpotent x →
      OMA.S_mo_464508.IsNilpotent (expAd (2*m) e x)) := by
  have z : mx e ^ m = 0 := by rw [← mp,he]; rfl
  have ng : mx (matNeg e) = -mx e := rfl
  have zn : mx (matNeg e) ^ m = 0 := by rw [ng,neg_pow,z,mul_zero]
  let P := ex (mx e) (2*m)
  let Q := ex (-mx e) (2*m)
  have pq : P * Q = 1 := inverse e z h
  have qp : Q * P = 1 := by
    have u := inverse _ zn h
    rw [ng,neg_neg] at u; exact u
  have act (x : Mat n K) : mx (expAd (2*m) e x) = P * mx x * Q := exForm e x z h
  have mul (A B : M K n) : P * A * Q * (P * B * Q) = P * (A * B) * Q := by
    simp only [mul_assoc, ← mul_assoc Q P, qp, one_mul]
  refine ⟨fun x y => ?_, fun x => ?_, fun x => ?_, ?_⟩
  · apply Matrix.of.injective
    change mx _ = mx _
    rw [act,mb,mb,act,act,mul,mul,mul_sub,sub_mul]
  · apply Matrix.of.injective
    change mx _ = mx _
    rw [act,exForm _ _ zn h,ng,neg_neg]
    change P * (Q * mx x * P) * Q = mx x
    rw [← mul_assoc,← mul_assoc,pq,one_mul,mul_assoc,pq,mul_one]
  · rw [mt,act,Matrix.trace_mul_comm,← mul_assoc,qp,one_mul,mt]
  · rintro x ⟨k,hk⟩
    refine ⟨k,?_⟩
    have p (i : ℕ) : (P * mx x * Q) ^ i = P * mx x ^ i * Q := by
      induction i with
      | zero => simp [pq]
      | succ i ih => rw [pow_succ,ih,mul,pow_succ]
    change mx (matPow _ _) = 0
    rw [mp,act,p,← mp,hk,show mx (matZero (n := n) (K := K)) = 0 from rfl,mul_zero,zero_mul]

set_option maxHeartbeats 2000000 in
lemma sympl (K : Type) [Field K] :
    ((2 : K) ≠ 0 →
      (∀ X : Mat 4 K, IsSp4 X → matTrace X = 0) ∧
      IsSp4 (sp4RootE13 (K := K)) ∧ IsSp4 (sp4RootH13 (K := K)) ∧ IsSp4 (sp4RootF13 (K := K)) ∧
      IsSL2Triple (matBracket (n := 4) (K := K)) sp4RootE13 sp4RootH13 sp4RootF13 ∧
      sp4RootH13 (K := K) ≠ matZero ∧
      matBracket (sp4RootH13 (K := K)) sp4RootE13 ≠ matZero ∧
      ¬ IsSp4 (sp4ExtraNilp (K := K))) ∧
    ((2 : K) = 0 →
      IsSp4 (sp4ExtraNilp (K := K)) ∧ matPow (sp4ExtraNilp (K := K)) 2 = matZero ∧
      ∀ e h : Mat 4 K, matBracket h e = matScale (2 : K) e → matBracket h e = matZero) := by
  constructor
  · intro h
    refine ⟨?_,?_,?_,?_,⟨?_,?_,?_⟩,?_,?_,?_⟩
    · intro X hx
      have u := congrFun (congrFun hx 0) 2
      have v := congrFun (congrFun hx 1) 3
      norm_num [matAdd,matMul,matTrans,omega4,matZero,matTrace,fs,Fin.sum_univ_succ] at u v ⊢
      change X 1 1 + X (Fin.succ 2) (Fin.succ 2) = 0 at v
      linear_combination u + v
    all_goals
      first
      | (intro g
         first
         | (have u := congrFun (congrFun g 0) 2
            norm_num [matBracket,matSub,matAdd,matMul,matTrans,omega4,sp4RootE13,
              sp4RootH13,sp4ExtraNilp,matZero,fs,Fin.sum_univ_succ] at u; exact h u)
         | (have u := congrFun (congrFun g 0) 0
            norm_num [sp4RootH13,matZero] at u))
      | (funext i j; fin_cases i <;> fin_cases j <;>
          norm_num [matBracket,matSub,matAdd,matMul,matTrans,omega4,sp4RootE13,
            sp4RootH13,sp4RootF13,matZero,matScale,fs,Fin.sum_univ_succ])
  · intro h
    refine ⟨?_,?_,fun e x hx => ?_⟩
    · funext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [matAdd,matMul,matTrans,omega4,sp4ExtraNilp,matZero,fs,Fin.sum_univ_succ] <;> exact h
    · have p : matPow (sp4ExtraNilp (K := K)) 1 = sp4ExtraNilp := by
        apply Matrix.of.injective
        change mx _ = mx _
        rw [mp,pow_one]
      rw [matPow,p]
      funext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [matMul,sp4ExtraNilp,matZero,fs,Fin.sum_univ_succ] <;> exact h
    · rw [hx,h]; funext i j; exact zero_mul _

end
end JProof

open JProof

theorem OMA.solution : type_of% @OMA.S_mo_464508.main := by
  refine ⟨?_,?_,?_,sympl⟩
  · intro n K _ _
    exact ⟨fun l => ⟨trE l,nilJ l⟩, classify⟩
  · intro n K _ l
    exact triple l
  · intro n m K _ h e he
    exact expo e he h
