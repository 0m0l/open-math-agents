import OMAStatements.S_mo_235020
import Mathlib

open OMA.S_mo_235020 Finset
namespace Aux235
variable {K : Type} [Field K]

def D (q : List ℕ → K) : ℕ → List ℕ → K
  | _, [] => 0
  | 0, a :: l => if a = 0 then 0 else q ((a-1)::l)
  | n+1, a :: l => D (fun t => q (a::t)) n l

lemma dz (i : ℕ) (l : List ℕ) : D (fun _ => (0:K)) i l = 0 := by
  induction l generalizing i <;> cases i <;> simp_all [D]

lemma dc (q : List ℕ → K) (i j : ℕ) (l : List ℕ) :
    D (D q i) j l = D (D q j) i l := by
  induction l generalizing i j q with
  | nil => simp [D]
  | cons a l ih =>
    cases i <;> cases j <;> simp [D] <;> first | apply ih | split <;> simp_all [D,dz]

lemma tc (a : ℕ) (l : List ℕ) :
    trimZeros (a::trimZeros l) = trimZeros (a::l) := by
  have h : trimZeros (trimZeros l) = trimZeros l := by
    induction l with
    | nil => rfl
    | cons b t ih => simp only [trimZeros]; split <;> simp_all [trimZeros]
  simp only [trimZeros, h]

lemma dt (q : List ℕ → K) (i : ℕ) (l : List ℕ) :
    D (fun t => q (trimZeros t)) i (trimZeros l) =
    D (fun t => q (trimZeros t)) i l := by
  induction l generalizing i q with
  | nil => rfl
  | cons a l ih =>
    have e : trimZeros (a::l) = if a = 0 ∧ trimZeros l = [] then [] else a::trimZeros l := rfl
    rw [e]
    cases i with
    | zero => split <;> simp_all [D, tc]
    | succ i =>
      specialize ih (fun t => q (trimZeros (a::t))) i
      simp only [tc] at ih
      split
      · next he => rw [he.2] at ih; simpa [D] using ih
      · simpa [D] using ih


abbrev PairN := List ℕ × List ℕ
def sp (l : List ℕ) (f : PairN → K) := ((subExps l).map f).sum

lemma sc (a : ℕ) (l : List ℕ) (f : PairN → K) :
    sp (a::l) f = ∑ i ∈ range (a+1), sp l (fun p => f (i::p.1,(a-i)::p.2)) := by
  have e (s : List ℕ) (g : ℕ → List K) :
      (s.flatMap g).sum = (s.map (fun i => (g i).sum)).sum := by
    induction s <;> simp_all
  rw [← List.toFinset_range, List.sum_toFinset _ List.nodup_range]
  simp only [sp, subExps, List.map_flatMap, e, List.map_map, Function.comp_def]

lemma sz (l : List ℕ) (q : List ℕ → K) :
    sp l (fun p => if trimZeros p.1 = [] then q p.2 else 0) = q l := by
  induction l generalizing q with
  | nil => simp [sp,subExps,trimZeros]
  | cons a l ih =>
    rw [sc, sum_eq_single_of_mem 0 (by simp)]
    · simpa [trimZeros] using ih (fun t => q (a::t))
    · intro i _ hi
      simp [trimZeros, hi, sp]

lemma ge (n : ℕ) : genExp n ≠ [] := by cases n <;> simp [genExp]

lemma sg (l : List ℕ) (q : List ℕ → K) (n : ℕ) :
    sp l (fun p => if trimZeros p.1 = genExp n then q p.2 else 0) = D q n l := by
  induction l generalizing q n with
  | nil => simp [sp, subExps, trimZeros, Ne.symm (ge n), D]
  | cons a l ih =>
    rw [sc]
    cases n with
    | zero =>
      have e (i : ℕ) (hi : i ≠ 1) (t : List ℕ) :
          (if i = 0 ∧ t = [] then [] else i::t) ≠ [1] := by split <;> simp [hi]
      cases a with
      | zero =>
        have ez (t : List ℕ) : (if t = [] then [] else 0::t) ≠ [1] := by split <;> simp
        simp [sp, trimZeros, genExp, D, ez]
      | succ a =>
        rw [sum_eq_single_of_mem 1 (by simp)]
        · simpa [D, trimZeros, genExp] using sz l (fun t => q (a::t))
        · intro i _ hi
          simp [sp, trimZeros, genExp, e i hi]
    | succ n =>
      rw [sum_eq_single_of_mem 0 (by simp)]
      · have e (t : List ℕ) : (if t = [] then [] else 0::t) = 0::genExp n ↔ t = genExp n := by
          split <;> simp_all [Ne.symm (ge n)]
        simpa [D, trimZeros, genExp, e] using ih (fun t => q (a::t)) n
      · intro i _ hi
        simp [trimZeros, genExp, hi, sp]

lemma hm (p q : HeisPoly K) (l : List ℕ) :
    hMul p q l = if trimZeros l = l then
      sp l (fun x => p (trimZeros x.1) * q (trimZeros x.2)) else 0 := by
  have e (s : List PairN) (f : PairN → K) (b : K) :
      s.foldl (fun c x => c + f x) b = b + (s.map f).sum := by
    induction s generalizing b <;> simp_all [add_assoc]
  simp [hMul,sp,e]

lemma hg (i : ℕ) (q : HeisPoly K) (l : List ℕ) :
    hMul (hGen i) q l = if trimZeros l = l then D (fun t => q (trimZeros t)) i l else 0 := by
  simp [hm,hGen,ite_mul,sg l (fun t => q (trimZeros t)) i]

lemma tid (l : List ℕ) : trimZeros (trimZeros l) = trimZeros l := by
  induction l with
  | nil => rfl
  | cons b t ih => simp only [trimZeros]; split <;> simp_all [trimZeros]

lemma gc (i j : ℕ) (q : HeisPoly K) :
    hMul (hGen i) (hMul (hGen j) q) = hMul (hGen j) (hMul (hGen i) q) := by
  funext l
  simp only [hg, tid, if_true, dt (K:=K) q]
  rw [dc]

lemma gu (i : ℕ) : hMul (K:=K) (hGen i) hOne = hGen i := by
  have e (l : List ℕ) (n : ℕ) :
      D (fun t => hOne (K:=K) (trimZeros t)) n l =
        if trimZeros l = genExp n then 1 else 0 := by
    induction l generalizing n with
    | nil => simp [D, trimZeros, Ne.symm (ge n)]
    | cons a l ih =>
      cases n with
      | zero =>
        simp only [D,hOne,trimZeros,genExp]
        split_ifs <;> simp_all <;> omega
      | succ n =>
        cases a with
        | zero =>
          have z (t : List ℕ) : hOne (K:=K) (trimZeros (0::t)) = hOne (trimZeros t) := by
            simp [hOne,trimZeros]
          simp only [D,z,ih]
          simp only [trimZeros,genExp]
          split_ifs <;> simp_all [ge,Ne.symm (ge n)]
        | succ a => simp [D,hOne,trimZeros,dz,genExp]
  have t (n : ℕ) : trimZeros (genExp n) = genExp n := by
    induction n <;> simp_all [genExp,trimZeros,ge]
  funext l
  rw [hg,e]
  unfold hGen
  split
  · next h => rw [h]
  · next h =>
      have hn : l ≠ genExp i := by rintro rfl; exact h (t i)
      simp [hn]

abbrev P (K : Type) := List ℕ → K
def co (p : HeisPoly K) : P K := p

def back (p : P K) : HeisPoly K := p
lemma ca (p : HeisPoly K) (l : List ℕ) : co p l = p l := rfl
lemma ba (p : P K) (l : List ℕ) : back p l = p l := rfl

lemma hs (c : K) (p q : HeisPoly K) :
    co (hMul (hSmul c p) q) = c • co (hMul p q) := by
  funext l
  simp only [ca,hm,hSmul,Pi.smul_apply,smul_eq_mul,sp]
  split
  · induction subExps l <;> simp_all [mul_add,mul_assoc]
  · simp

noncomputable def G (i : ℕ) : P K →ₗ[K] P K where
  toFun q := co (hMul (hGen i) (back q))
  map_add' x y := by
    funext l
    simp only [ca,ba,hm,Pi.add_apply,sp]
    split
    · induction subExps l <;> simp_all [mul_add] <;> abel
    · simp
  map_smul' c x := by
    funext l
    simp only [ca,ba,hm,Pi.smul_apply,smul_eq_mul,sp,RingHom.id_apply]
    split
    · induction subExps l <;> simp_all [mul_add] <;> ring
    · simp

lemma sums (n : ℕ) (f : ℕ → HeisPoly K) :
    co (sumFinPoly n (fun j => f j.val)) = ∑ i ∈ range n, co (f i) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumFinPoly,sum_range_succ,← ih]
    rfl

noncomputable def A (i : ℕ) : P K →ₗ[K] P K := (((i+1 : ℕ) : K)⁻¹) • G i
def B (K : Type) [Field K] (m k : ℕ) := co (fpsPow (creationCoeff K) m k)
noncomputable def T (F : ℕ → P K →ₗ[K] P K) (p : ℕ → P K) (k : ℕ) :=
  ∑ i ∈ range k, F i (p (k-1-i))

lemma br (m k : ℕ) : B K (m+1) k = T A (B K m) k := by
  unfold B
  rw [fpsPow,fpsMul,sums k.succ (fun i => hMul (creationCoeff K i)
    (fpsPow (creationCoeff K) m (k-i))),sum_range_succ']
  have z (p : HeisPoly K) : co (hMul hZero p) = 0 := by
    funext l; simp [ca,ba,hm,hZero,sp]
  simp only [creationCoeff,z,add_zero,hs]
  apply sum_congr rfl
  intro i _
  rw [show k-(i+1) = k-1-i by omega]
  rfl

lemma ts (p : ℕ → P K) (k : ℕ) : T A (T G p) k = T G (T A p) k := by
  unfold T
  simp only [map_sum]
  have e (F : ℕ → ℕ → P K) :
      (∑ i ∈ range k, ∑ j ∈ range (k-1-i), F i j) =
      ∑ i ∈ range k, ∑ j ∈ range k, if i+j+1 < k then F i j else 0 := by
    apply sum_congr rfl
    intro i _
    rw [← sum_filter]
    congr 1
    ext j
    simp; omega
  rw [e,e,sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [add_comm j i,show k-1-j-1-i = k-1-i-1-j by omega]
  split
  · simp only [A,LinearMap.smul_apply,map_smul]
    exact congrArg (fun x : P K => (((j+1 : ℕ) : K)⁻¹) • x)
      (gc (K:=K) j i (p (k-1-i-1-j)))
  · rfl

lemma der (h : CharZeroK K) (m k : ℕ) :
    (k:K) • B K m k = (m:K) • T G (B K (m-1)) k := by
  induction m generalizing k with
  | zero =>
    cases k <;> simp [B,fpsPow,fpsOne,show co (hZero (K:=K)) = 0 from rfl]
  | succ m ih =>
    rw [br,Nat.succ_sub_one,Nat.cast_succ,add_smul,one_smul,add_comm]
    have eq : (m:K) • T G (B K m) k = (m:K) • T A (T G (B K (m-1))) k := by
      rw [ts]
      cases m with
      | zero => simp
      | succ m => simp only [Nat.succ_sub_one, funext (br (K:=K) m)]
    rw [eq]
    unfold T
    rw [smul_sum,smul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    have e : (k:K) = ((i+1:ℕ):K) + ((k-1-i:ℕ):K) := by
      rw [← Nat.cast_add,show i+1+(k-1-i) = k by simp at hi; omega]
    have hi' := ih (k-1-i)
    unfold T at hi'
    rw [e,add_smul,← map_smul (A i) (m:K),← hi']
    simp only [A,LinearMap.smul_apply, map_smul,smul_smul,mul_inv_cancel₀ (h i),one_smul]

lemma bz (m k : ℕ) (h : k < m) : B K m k = 0 := by
  induction m generalizing k with
  | zero => omega
  | succ m ih =>
    rw [br,T]
    apply sum_eq_zero
    intro i hi
    rw [ih _ (by simp at hi; omega),map_zero]

lemma fk (k : ℕ) :
    co (fkExpCoeff K k) = ∑ m ∈ range (k+1), ((factNat m : K)⁻¹) • B K m k := by
  unfold fkExpCoeff
  rw [sums _ (fun m => hSmul ((factNat m : K)⁻¹) (fpsPow (creationCoeff K) m k))]
  rfl

lemma fkder (h : CharZeroK K) (k : ℕ) :
    ((k+1:ℕ):K) • co (fkExpCoeff K (k+1)) =
      ∑ i ∈ range (k+1), G i (co (fkExpCoeff K (k-i))) := by
  rw [fk,smul_sum,sum_range_succ']
  have ez : B K 0 (k+1) = 0 := rfl
  rw [ez,smul_zero,smul_zero,add_zero]
  have e (m : ℕ) :
      ((k+1:ℕ):K) • (((factNat (m+1):K)⁻¹) • B K (m+1) (k+1)) =
      ((factNat m:K)⁻¹) • T G (B K m) (k+1) := by
    rw [smul_comm,der h,Nat.succ_sub_one,smul_smul,factNat,Nat.cast_mul,
      mul_inv_rev, mul_assoc,inv_mul_cancel₀ (h m),mul_one]
  simp only [e,T, Nat.add_sub_cancel,smul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [fk,map_sum]
  simp only [map_smul]
  symm
  apply sum_subset (range_mono (by omega))
  intro m _ hm
  simp at hm
  rw [bz _ _ (by omega),map_zero,smul_zero]

lemma sch (h : CharZeroK K) (k : ℕ) : fkExpCoeff K k = schurPoly K k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero =>
      funext l
      simp [fkExpCoeff,sumFinPoly,hAdd,hZero,hSmul,factNat,fpsPow,fpsOne,schurPoly]
    | succ k =>
      have e := fkder h k
      apply_fun (fun x => (((k+1:ℕ):K)⁻¹) • x) at e
      simp only [smul_smul,inv_mul_cancel₀ (h k),one_smul] at e
      rw [schurPoly]
      change co (fkExpCoeff K (k+1)) = (((k+1:ℕ):K)⁻¹) • co (sumFinPoly (k+1) (fun j => hMul (hGen j.val) (schurPoly K (k-j.val))))
      rw [e,sums _ (fun i => hMul (hGen i) (schurPoly K (k-i)))]
      congr 1
      apply sum_congr rfl
      intro i _
      rw [ih (k-i) (by omega)]
      rfl

lemma small (h : CharZeroK K) :
    schurPoly K 0 = hOne ∧
    schurPoly K 1 = hGen 0 ∧
    schurPoly K 2 = hSmul ((2 : Nat) : K)⁻¹ (hAdd (hMul (hGen 0) (hGen 0)) (hGen 1)) ∧
    schurPoly K 3 = hSmul ((6 : Nat) : K)⁻¹
      (hAdd (hAdd (hMul (hGen 0) (hMul (hGen 0) (hGen 0)))
        (hSmul ((3 : Nat) : K) (hMul (hGen 0) (hGen 1))))
        (hSmul ((2 : Nat) : K) (hGen 2))) := by
  have e (n : ℕ) : co (schurPoly K (n+1)) =
      (((n+1:ℕ):K)⁻¹) • ∑ i ∈ range (n+1), G i (co (schurPoly K (n-i))) := by
    rw [schurPoly, ← show co (sumFinPoly (n+1) (fun j => hMul (hGen j.val) (schurPoly K (n-j.val)))) =
      ∑ i ∈ range (n+1), G i (co (schurPoly K (n-i))) from
      sums (n+1) (fun i => hMul (hGen i) (schurPoly K (n-i)))]
    rfl
  have u (i : ℕ) : G i (co (schurPoly K 0)) = co (hGen i) := by
    rw [schurPoly]; exact congrArg co (gu (K:=K) i)
  have a : co (schurPoly K 1) = co (hGen 0) := by simpa [u] using e 0
  have b : co (schurPoly K 2) = ((2:ℕ):K)⁻¹ • (G 0 (co (hGen 0)) + co (hGen 1)) := by
    simpa [sum_range_succ,a,u] using e 1
  refine ⟨by rw [schurPoly],a,b,?_⟩
  have c : G 1 (co (hGen 0)) = G 0 (co (hGen (K:=K) 1)) := by
    change co (hMul (hGen 1) (hGen 0)) = co (hMul (hGen 0) (hGen 1))
    have hc := gc (K:=K) 1 0 hOne
    rw [gu,gu] at hc
    exact congrArg co hc
  change co (schurPoly K 3) = ((6:ℕ):K)⁻¹ •
    (G 0 (G 0 (co (hGen 0))) + ((3:ℕ):K) • G 0 (co (hGen 1)) + ((2:ℕ):K) • co (hGen 2))
  rw [e 2]
  have h2 := h 1
  have h3 := h 2
  norm_num [sum_range_succ,a,b,u,c,map_add,map_smul] at h2 h3 ⊢
  funext l
  simp only [Pi.smul_apply,Pi.add_apply,smul_eq_mul]
  have h6 : (6:K) ≠ 0 := by simpa using h 5
  field_simp
  <;> ring

lemma sf (n : ℕ) (f : Fin n → K) : sumFin n f = ∑ i, f i := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih => rw [sumFin,ih,Fin.sum_univ_castSucc]

variable (S : SelfDualConformalVA K)

lemma qpzero (C : ConformalVA K) (a : ℕ) (u : C.V.piece a) (hq : IsQuasiPrimary C a u)
    (j : ℕ) (hj : j+1 ≤ a) : iterL1 C a (j+1) hj u = C.V.zero _ := by
  induction j with
  | zero =>
    cases a with
    | zero => omega
    | succ a => exact hq
  | succ j ih =>
    rw [iterL1,ih]
    unfold virL1
    have e {b c : ℕ} (h : b = c) : (h ▸ C.V.zero b : C.V.piece c) = C.V.zero c := by
      subst c; rfl
    rw [e,C.mode_zero_right]

lemma qp (C : ConformalVA K) (a : ℕ) (u : C.V.piece a) (hq : IsQuasiPrimary C a u)
    (b c : ℕ) (f : LinFunctional C.V b) (w : C.V.piece c) :
    contragredientModeFun C a b c u f w = signPow K a * f.toFun (C.mode a c b u w) := by
  rw [contragredientModeFun,sf,sum_eq_single_of_mem 0 (mem_univ _)]
  · simp [factNat,iterL1]
  · rintro ⟨j,hj⟩ _ hn
    cases j with
    | zero => exact (hn rfl).elim
    | succ j => simp [qpzero C a u hq,C.mode_zero_left,f.map_zero]

lemma adj (b : ℕ) (v : S.toConformalVA.V.piece (b+1)) (x : S.toConformalVA.V.piece b) :
    (S.dualMap (b+1) v).toFun (S.toConformalVA.mode 2 b (b+1) S.toConformalVA.omega x) =
    (S.dualMap b (virL1 S.toConformalVA b v)).toFun x := by
  have e := qp S.toConformalVA 2 S.toConformalVA.omega S.toConformalVA.L1_omega (b+1) b (S.dualMap (b+1) v) x
  rw [S.dualMap_module_hom] at e
  simpa [signPow,virL1] using e.symm

lemma peel (C : ConformalVA K) (b j : ℕ) (x : C.V.piece b) :
    HEq (iterLm1 C.V C.mode C.omega b (j+1) x)
      (iterLm1 C.V C.mode C.omega (b+1) j (C.mode 2 b (b+1) C.omega x)) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have e {m n : ℕ} (h : m = n) {y : C.V.piece m} {z : C.V.piece n} (hy : HEq y z) :
        HEq (C.mode 2 m (m+1) C.omega y) (C.mode 2 n (n+1) C.omega z) := by
      subst n; cases hy; rfl
    exact e (by omega) ih

lemma transport (C : ConformalVA K) {m n : ℕ} (e : m = n) (x : C.V.piece m) :
    HEq x (e ▸ x : C.V.piece n) := by subst n; rfl

lemma pairing (a : ℕ) (u : S.toConformalVA.V.piece a) (j : ℕ) (hj : j ≤ a)
    (b : ℕ) (hb : b+j = a) (x : S.toConformalVA.V.piece b)
    (y : S.toConformalVA.V.piece a) (hy : HEq (iterLm1 S.toConformalVA.V S.toConformalVA.mode S.toConformalVA.omega b j x) y)
    (v : S.toConformalVA.V.piece b) (hv : HEq (iterL1 S.toConformalVA a j hj u) v) :
    (S.dualMap a u).toFun y = (S.dualMap b v).toFun x := by
  induction j generalizing b with
  | zero =>
    simp at hb
    subst b
    cases hy
    cases hv
    rfl
  | succ j ih =>
    have h : a-j = b+1 := by omega
    let z : S.toConformalVA.V.piece (b+1) := h ▸ iterL1 S.toConformalVA a j (by omega) u
    have hz : HEq (iterL1 S.toConformalVA a j (by omega) u) z := by
      exact (transport S.toConformalVA h _)
    rw [ih (by omega) (b+1) (by omega) (S.toConformalVA.mode 2 b (b+1) S.toConformalVA.omega x)
      ((peel S.toConformalVA b j x).symm.trans hy) z hz,adj]
    have ev : virL1 S.toConformalVA b z = v := by
      rw [iterL1] at hv
      have aux {m n : ℕ} (e : m = n) {s : S.toConformalVA.V.piece (m+1)} {t : S.toConformalVA.V.piece (n+1)}
          (he : HEq s t) : HEq (virL1 S.toConformalVA m s) (virL1 S.toConformalVA n t) := by
        subst n; cases he; rfl
      apply eq_of_heq
      refine HEq.trans (aux (by omega) ?_) hv
      exact hz.symm.trans (transport S.toConformalVA _ _)
    rw [ev]

lemma vac (a : ℕ) (u : S.toConformalVA.V.piece a) (j : ℕ) (hj : j ≤ a) (x : S.toConformalVA.V.piece (a-j)) :
    (S.dualMap a u).toFun (S.toConformalVA.mode (a-j) 0 a x S.toConformalVA.vac) =
      (factNat j : K)⁻¹ * (S.dualMap (a-j) (iterL1 S.toConformalVA a j hj u)).toFun x := by
  have h : a-j+j = a := by omega
  let y := iterLm1 S.toConformalVA.V S.toConformalVA.mode S.toConformalVA.omega (a-j) j x
  have e (b c : ℕ) (z : S.toConformalVA.V.piece b) (w : S.toConformalVA.V.piece c) (hc : b+j = c)
      (hw : HEq (iterLm1 S.toConformalVA.V S.toConformalVA.mode S.toConformalVA.omega b j z) w) :
      S.toConformalVA.mode b 0 c z S.toConformalVA.vac = S.toConformalVA.V.smul ((factNat j:K)⁻¹) w := by
    subst c; cases hw; exact S.toConformalVA.vac_translation b j z
  rw [e _ _ x (h ▸ y) h (transport S.toConformalVA h y),LinFunctional.map_smul,
    pairing S a u j hj _ h x _ (transport S.toConformalVA h y) _ HEq.rfl]

lemma part1 (a : ℕ) (u : S.toConformalVA.V.piece a) :
    contragredientModeFun S.toConformalVA a a 0 u (S.dualMap a u) S.toConformalVA.vac =
      signPow K a * sumFin (a+1) (fun j =>
        ((factNat j.val:K)⁻¹) * ((factNat j.val:K)⁻¹) *
        (S.dualMap (a-j.val) (iterL1 S.toConformalVA a j.val (Nat.le_of_lt_succ j.isLt) u)).toFun
          (iterL1 S.toConformalVA a j.val (Nat.le_of_lt_succ j.isLt) u)) := by
  rw [contragredientModeFun,sf,sf,mul_sum]
  apply sum_congr rfl
  intro j _
  rw [vac S a u j.val (Nat.le_of_lt_succ j.isLt)]
  ring

variable {r : ℕ} (L : EvenUnimodularLattice r)

lemma si (n : ℕ) (f : Fin n → ℤ) : sumFinInt n f = ∑ i, f i := by
  induction n with
  | zero => simp [sumFinInt]
  | succ n ih => rw [sumFinInt,ih,Fin.sum_univ_castSucc]

def W (i j : Fin r) :=
  if i.val < j.val then L.gram i j else if i = j then L.gram i i / 2 else 0

lemma ce (x y : Fin r → ℤ) :
    cocycleExp L x y = ∑ i, ∑ j, x i * W L i j * y j := by
  simp only [cocycleExp,si]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  unfold W
  simp only [← Fin.ext_iff]
  split_ifs <;> first | subst j; ring | ring

lemma sym (x y : Fin r → ℤ) :
    cocycleExp L x y + cocycleExp L y x = bilinearForm L.gram x y := by
  rw [ce,ce,sum_comm (f:=fun i j => y i * W L i j * x j)]
  simp only [bilinearForm,si,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  have e : W L i j + W L j i = L.gram i j := by
    unfold W
    rw [L.symm j i]
    have := L.even_diag i
    split_ifs <;> first | subst j; omega | omega
  rw [← e]; ring

lemma sgn (x y : ℤ) : intSignPow x * intSignPow y = intSignPow (x+y) := by
  unfold intSignPow
  split_ifs <;> norm_num <;> omega

lemma castsgn (x : ℤ) (hx : 0 ≤ x) : (intSignPow x : K) = signPow K x.toNat := by
  lift x to ℕ using hx
  simp only [Int.toNat_natCast]
  induction x with
  | zero => simp [intSignPow,signPow]
  | succ n ih =>
    rw [Nat.cast_succ,← sgn,Int.cast_mul,ih,signPow]
    simp [intSignPow]

lemma cc (x y z : Fin r → ℤ) :
    canonicalCocycle L x y * canonicalCocycle L (fun i => x i + y i) z =
    canonicalCocycle L x (fun i => y i + z i) * canonicalCocycle L y z := by
  unfold canonicalCocycle
  rw [sgn,sgn]
  congr 1
  simp only [ce,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

lemma diag (x : Fin r → ℤ) :
    bilinearForm L.gram x x % 2 = 0 ∧
    bilinearForm L.gram x x ≥ 0 ∧
    bilinearForm L.gram x (fun i => -x i) = -(2 * (bilinearForm L.gram x x / 2)) ∧
    canonicalCocycle L x (fun i => -x i) = intSignPow (bilinearForm L.gram x x / 2) := by
  have e := sym L x x
  have hn : bilinearForm L.gram x x ≥ 0 := by
    by_cases h : ∃ i, x i ≠ 0
    · exact (L.pos_def x h).le
    · push Not at h
      simp [bilinearForm,si,h]
  have en : bilinearForm L.gram x (fun i => -x i) = -bilinearForm L.gram x x := by
    simp [bilinearForm,si,sum_neg_distrib]
  have ec : cocycleExp L x (fun i => -x i) = -cocycleExp L x x := by
    simp [ce,sum_neg_distrib]
  refine ⟨by omega,hn,by omega,?_⟩
  rw [canonicalCocycle,ec]
  unfold intSignPow
  split_ifs <;> omega

def mat (i j : Fin 8) : ℤ :=
  if i = 0 ∨ j = 0 then
    if i = j then 2 else if i = 7 ∨ j = 7 then 1 else 0
  else if i = 7 ∨ j = 7 then if i = j then 4 else -2
  else if i = j then 2 else 1

def invM (i j : Fin 8) : ℤ :=
  if i = 0 ∨ j = 0 then
    if i = j then 4 else if i = 7 ∨ j = 7 then -7 else -2
  else if i = 7 ∨ j = 7 then if i = j then 14 else 4
  else if i = j then 2 else 1

lemma eight (f : Fin 8 → ℤ) :
    sumFinInt 8 f = 0 + f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 := rfl

set_option maxHeartbeats 1000000 in
lemma pos (x : Fin 8 → ℤ) (hx : ∃ i, x i ≠ 0) : bilinearForm mat x x > 0 := by
  let t := x 0 - 2*(x 1 + x 2 + x 3 + x 4 + x 5 + x 6) + 4*x 7
  have e : 4 * bilinearForm mat x x = (x 0)^2 + (x 0 + 2*x 1)^2 +
      (x 0 + 2*x 2)^2 + (x 0 + 2*x 3)^2 + (x 0 + 2*x 4)^2 +
      (x 0 + 2*x 5)^2 + (x 0 + 2*x 6)^2 + t^2 := by
    simp +decide [bilinearForm,eight,mat,t]
    <;> ring
  by_contra! h
  have z (a : ℤ) (ha : a^2 ≤ 0) : a = 0 := by nlinarith
  have h0 := sq_nonneg (x 0)
  have h1 := sq_nonneg (x 0 + 2*x 1)
  have h2 := sq_nonneg (x 0 + 2*x 2)
  have h3 := sq_nonneg (x 0 + 2*x 3)
  have h4 := sq_nonneg (x 0 + 2*x 4)
  have h5 := sq_nonneg (x 0 + 2*x 5)
  have h6 := sq_nonneg (x 0 + 2*x 6)
  have ht := sq_nonneg t
  have z0 := z (x 0) (by omega)
  have z1 := z (x 0 + 2*x 1) (by omega)
  have z2 := z (x 0 + 2*x 2) (by omega)
  have z3 := z (x 0 + 2*x 3) (by omega)
  have z4 := z (x 0 + 2*x 4) (by omega)
  have z5 := z (x 0 + 2*x 5) (by omega)
  have z6 := z (x 0 + 2*x 6) (by omega)
  have zt := z t (by omega)
  obtain ⟨i,hi⟩ := hx
  apply hi
  unfold t at zt
  fin_cases i
  · change x 0 = 0; omega
  · change x 1 = 0; omega
  · change x 2 = 0; omega
  · change x 3 = 0; omega
  · change x 4 = 0; omega
  · change x 5 = 0; omega
  · change x 6 = 0; omega
  · change x 7 = 0; omega

set_option maxRecDepth 4096 in
def lattice : EvenUnimodularLattice 8 where
  gram := mat
  gramInv := invM
  symm := by decide +kernel
  even_diag := by decide +kernel
  unimodular := by decide +kernel
  pos_def := pos

lemma witness : ∃ (L : EvenUnimodularLattice 8) (x : Fin 8 → ℤ),
    bilinearForm L.gram x x = 2 ∧ canonicalCocycle L x (fun i => -x i) = -1 := by
  refine ⟨lattice, fun i => if i = 0 then 1 else 0, ?_⟩
  decide +kernel

end Aux235

open Aux235

theorem OMA.solution : type_of% @OMA.S_mo_235020.main := by
  refine ⟨?_,?_,witness⟩
  · intro K _ _ S a u
    refine ⟨?_,part1 S a u,?_⟩
    · intro c w
      have e := S.dualMap_module_hom a a c u u w
      exact ⟨e,e.symm⟩
    · intro h
      have e := qp S.toConformalVA a u h a
      refine ⟨fun c w => e c (S.dualMap a u) w,?_⟩
      rw [e]
      have v := S.toConformalVA.vac_translation a 0 u
      simp only [Nat.add_zero,iterLm1,factNat,Nat.cast_one,inv_one] at v
      rw [v,LinFunctional.map_smul,one_mul]
  · intro K _ h r L
    refine ⟨?_,?_,Aux235.small h⟩
    · intro x y z
      refine ⟨?_,?_,?_,cc L x y z,?_⟩
      · unfold canonicalCocycle intSignPow
        split <;> simp
      · simp [canonicalCocycle,ce,intSignPow]
      · simp [canonicalCocycle,ce,intSignPow]
      · rw [canonicalCocycle,canonicalCocycle,sgn,Aux235.sym]
    · intro x k
      obtain ⟨a,b,c,d⟩ := Aux235.diag L x
      refine ⟨a,b,c,d,?_,?_⟩
      · funext i; simp [latticeVertexOpCoeff]
      · simp only [latticeVertexOpCoeff,d,sch h,castsgn (K:=K) (bilinearForm L.gram x x / 2) (by omega)]
