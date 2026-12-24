import OMAStatements.S_mo_239965
import Mathlib

open OMA.S_mo_239965
namespace Bundle
noncomputable section
variable {R : Type} [CommRing R] {r : ℕ} {c : Fin (r+1) → R}

lemma fs {n : ℕ} (f : Fin n → R) : finSum f = ∑ i, f i := by
  induction n with
  | zero => simp [finSum]
  | succ n ih => rw [finSum, ih, Fin.sum_univ_castSucc]

variable {A B S : CommRAlg R} {h : A.carrier}
def base (A : CommRAlg R) : R →+* A.carrier where
  toFun := A.algebraMap
  map_zero' := A.map_zero
  map_one' := A.map_one
  map_add' := A.map_add
  map_mul' := A.map_mul

def hom (p : RAlgHom A B) : A.carrier →+* B.carrier where
  toFun := p.toFun
  map_one' := p.map_one
  map_add' := p.map_add
  map_mul' := p.map_mul
  map_zero' := by simpa using p.map_add 0 0

@[simp] lemma comm (p : RAlgHom A B) (a : R) :
    hom p (A.algebraMap a) = B.algebraMap a := p.commutes a

def pack {T : Type} [CommRing T] (f : R →+* T) : CommRAlg R :=
  ⟨T, inferInstance, f, map_zero f, map_one f, map_add f, map_mul f⟩

def morph (f : A.carrier →+* B.carrier)
    (e : ∀ a, f (A.algebraMap a) = B.algebraMap a) : RAlgHom A B :=
  ⟨f, map_one f, map_add f, map_mul f, e⟩

def expn (A : CommRAlg R) (h : A.carrier) (a : Fin r → R) :=
  ∑ i, A.algebraMap (a i) * h ^ i.val

lemma extgen (bij : Function.Surjective (expn (r := r) A h))
    (p q : RAlgHom A B) (e : hom p h = hom q h) (x : A.carrier) :
    hom p x = hom q x := by
  obtain ⟨a,rfl⟩ := bij x
  simp [expn, e]

open Polynomial in
set_option maxHeartbeats 800000 in
lemma existsOne (hr : 1 ≤ r) (hc : c ⟨0, by omega⟩ = 1) :
    ∃ (A : CommRAlg R) (h : A.carrier) (push : A.carrier → R),
      IsProjBundleRing R r c A h ∧ IsFiberPushforward R r A h push := by
  suffices ∃ (A : CommRAlg R) (h : A.carrier),
      evalChernPoly c A h = 0 ∧ Function.Bijective (expn (r := r) A h) ∧
      ∀ (S : CommRAlg R) (s : S.carrier), evalChernPoly c S s = 0 →
        ∃ p : RAlgHom A S, hom p h = s by
    obtain ⟨A,h,rel,b,u⟩ := this
    let E := Equiv.ofBijective _ b
    let t : Fin r := ⟨r-1, by omega⟩
    refine ⟨A,h,fun x => E.symm x t,⟨rel,?_,?_⟩,?_,?_,?_⟩
    · intro S s hs
      obtain ⟨p,hp⟩ := u S s hs
      exact ⟨p,hp,fun q hq => extgen b.2 q p (hq.trans hp.symm)⟩
    · intro x
      simp only [fs]
      obtain ⟨a,ha⟩ := b.2 x
      exact ⟨a,ha.symm,fun d hd i => congrFun (b.1 (hd.symm.trans ha.symm)) i⟩
    · intro x y
      refine congrFun (g := E.symm x + E.symm y) ?_ t
      apply E.injective
      rw [E.apply_symm_apply]
      conv_lhs => rw [← E.apply_symm_apply x, ← E.apply_symm_apply y]
      change expn A h _ + expn A h _ = expn A h _
      simp [expn, A.map_add, add_mul, Finset.sum_add_distrib]
    · intro a x
      change E.symm _ t = (fun i => a * E.symm x i) t
      refine congrFun (g := fun i => a * E.symm x i) ?_ t
      apply E.injective
      rw [E.apply_symm_apply]
      conv_lhs => rw [← E.apply_symm_apply x]
      change A.algebraMap a * expn A h _ = expn A h _
      simp [expn, A.map_mul, mul_assoc, Finset.mul_sum]
    · intro k
      have e : E.symm (h ^ k.val) = fun i => if k = i then 1 else 0 := by
        apply E.injective
        rw [E.apply_symm_apply]
        change _ = expn A h _
        simp [expn, apply_ite A.algebraMap, A.map_zero, A.map_one]
      rw [e]
      simp [Fin.ext_iff,t]
  rcases subsingleton_or_nontrivial R with ht | ht
  · let A := pack (RingHom.id R)
    have : Subsingleton A.carrier := ht
    refine ⟨A,0,Subsingleton.elim _ _,⟨fun _ _ _ => Subsingleton.elim _ _,
      fun x => ⟨0,Subsingleton.elim _ _⟩⟩,?_⟩
    intro S s _
    have : Subsingleton S.carrier := subsingleton_of_zero_eq_one
      (S.map_zero.symm.trans ((congrArg S.algebraMap (Subsingleton.elim 0 1)).trans S.map_one))
    exact ⟨morph (base S) (fun _ => rfl), Subsingleton.elim _ _⟩
  let q := ∑ i : Fin r, C (c ⟨r-i.val, by omega⟩) * X ^ i.val
  have dq : q.natDegree < r := by
    apply lt_of_le_of_lt (b := r-1) _ (by omega)
    apply natDegree_sum_le_of_forall_le
    intro i _
    exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_X_pow]; omega)
  let f := X ^ r + q
  have mf : f.Monic := monic_X_pow_add (degree_le_natDegree.trans_lt (by exact_mod_cast dq))
  have df : f.natDegree = r := by
    unfold f
    rw [natDegree_add_eq_left_of_natDegree_lt (by rw [natDegree_X_pow]; exact dq),
      natDegree_X_pow]
  have ev (S : CommRAlg R) (s : S.carrier) :
      evalChernPoly c S s = f.eval₂ (base S) s := by
    rw [evalChernPoly, fs, Fin.sum_univ_castSucc]
    change c 0 = 1 at hc
    simp [f,q,eval₂_finsetSum, hc, base, S.map_one, add_comm]
  let A := pack (AdjoinRoot.of f)
  refine ⟨A,AdjoinRoot.root f,?_,?_,?_⟩
  · exact (ev A _).trans (AdjoinRoot.eval₂_root f)
  · let P := AdjoinRoot.powerBasis' mf
    have d : P.dim = r := df
    let b := P.basis.reindex (finCongr d)
    have e : expn (r := r) A (AdjoinRoot.root f) = b.equivFun.symm := by
      funext a
      rw [Module.Basis.equivFun_symm_apply]
      apply Finset.sum_congr rfl
      intro i _
      rw [Module.Basis.reindex_apply, P.basis_eq_pow, Algebra.smul_def]
      rfl
    rw [e]
    exact b.equivFun.symm.bijective
  · intro S s hs
    rw [ev] at hs
    exact ⟨morph (AdjoinRoot.lift (base S) s hs) (fun _ => AdjoinRoot.lift_of hs),
      AdjoinRoot.lift_root hs⟩

lemma biject (P : IsProjBundleRing R r c A h) :
    Function.Bijective (expn (r := r) A h) := by
  have H := P.basis_repr
  simp only [fs] at H
  constructor
  · intro a b e
    obtain ⟨d,_,u⟩ := H (expn A h a)
    exact (funext (u a rfl)).trans (funext (u b e)).symm
  · intro x
    obtain ⟨d,e,_⟩ := H x
    exact ⟨d,e.symm⟩

def restrict (A : CommRAlg R) (D : CommRAlg A.carrier) : CommRAlg R :=
  pack ((base D).comp (base A))

lemma transfer (p : RAlgHom A S) (s : S.carrier) :
    evalChernPoly (A.algebraMap ∘ c) (pack (hom p)) s = evalChernPoly c S s := by
  unfold evalChernPoly
  congr 1
  funext i
  exact congrArg (· * s ^ i.val) (p.commutes _)

def grid (B : CommRAlg R) (x y : B.carrier) (a : Fin r → Fin r → R) :=
  ∑ i, ∑ j, B.algebraMap (a i j) * x ^ i.val * y ^ j.val

lemma gridExt {x y : B.carrier} (b : Function.Surjective (grid (r := r) B x y))
    (p q : RAlgHom B S) (e : hom p x = hom q x) (f : hom p y = hom q y)
    (z : B.carrier) : hom p z = hom q z := by
  obtain ⟨a,rfl⟩ := b z
  simp [grid,e,f]

lemma move (p : RAlgHom A B) :
    hom p (evalChernPoly c A h) = evalChernPoly c B (hom p h) := by
  simp [evalChernPoly,fs]

set_option maxHeartbeats 1200000 in
lemma product (hr : 1 ≤ r) (hc : c ⟨0, by omega⟩ = 1)
    (P : IsProjBundleRing R r c A h) :
    ∃ (B : CommRAlg R) (x y : B.carrier) (p q : RAlgHom A B)
      (u v : B.carrier → A.carrier),
      IsRelProdRing R r c A h B x y p q ∧
      IsRelPushforward1 R r A B y p u ∧ IsRelPushforward2 R r A B x q v := by
  obtain ⟨D,x,v,T,V⟩ := existsOne (c := A.algebraMap ∘ c) hr
    (by rw [Function.comp_apply,hc,A.map_one])
  let B := restrict A D
  let q : RAlgHom A B := morph (base D) (fun _ => rfl)
  let y := hom q h
  have ey : evalChernPoly c B y = 0 := by
    exact (move (c := c) (h := h) q).symm.trans (by rw [P.chern_rel,map_zero])
  have ex : evalChernPoly c B x = 0 :=
    (transfer (c := c) q x).symm.trans T.chern_rel
  obtain ⟨p,hp,_⟩ := P.univ B x ex
  have lift (S : CommRAlg R) (s t : S.carrier)
      (es : evalChernPoly c S s = 0) (et : evalChernPoly c S t = 0) :
      ∃ w : RAlgHom B S, hom w x = s ∧ hom w y = t := by
    obtain ⟨g,hg,_⟩ := P.univ S t et
    obtain ⟨k,hk,_⟩ := T.univ (pack (hom g)) s ((transfer g s).trans es)
    exact ⟨morph (show B.carrier →+* S.carrier from @hom A.carrier _ D (pack (hom g)) k)
      (fun a => (k.commutes (A.algebraMap a)).trans (g.commutes a)),
      hk,(k.commutes h).trans hg⟩
  have gb : Function.Bijective (grid (r := r) B x y) := by
    have eq : grid (r := r) B x y =
        expn D x ∘ (fun a : Fin r → Fin r → R => fun i => expn A h (a i)) := by
      funext a
      unfold grid
      change _ = ∑ i, hom q (expn A h (a i)) * (show B.carrier from x) ^ i.val
      simp only [expn,map_sum,map_mul,comm,map_pow,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      exact mul_right_comm _ _ _
    rw [eq]
    apply (biject T).comp
    let E := Equiv.ofBijective _ (biject P)
    exact (Equiv.arrowCongr (Equiv.refl (Fin r)) E).bijective
  obtain ⟨w,wx,wy⟩ := lift B y x ey ex
  have wp (a : A.carrier) : hom w (hom p a) = hom q a := by
    let g : RAlgHom A B := morph ((hom w).comp (hom p))
      (fun z => by simp)
    exact extgen (biject P).2 g q ((congrArg (hom w) hp).trans wx) a
  refine ⟨B,x,y,p,q,v ∘ hom w,v,⟨hp,rfl,ex,ey,?_,?_⟩,⟨?_,?_,?_⟩,
    V.map_add,V.map_smul,V.push_pow⟩
  · intro S s t es et
    obtain ⟨g,e,f⟩ := lift S s t es et
    exact ⟨g,e,f,fun l a b => gridExt gb.2 l g (a.trans e.symm) (b.trans f.symm)⟩
  · intro z
    obtain ⟨a,e⟩ := gb.2 z
    simp only [fs]
    exact ⟨a,e.symm,fun b hb i j => congrFun (congrFun (gb.1 (hb.symm.trans e.symm)) i) j⟩
  · intro a b
    change v (hom w (a + b)) = _
    rw [map_add]
    exact V.map_add _ _
  · intro a b
    change v (hom w (hom p a * b)) = _
    rw [map_mul,wp]
    exact V.map_smul _ _
  · intro i
    change v (hom w (y ^ i.val)) = _
    rw [map_pow,wy]
    exact V.push_pow i

def coeff (c : Fin (r+1) → R) (n : ℕ) := if e : n ≤ r then c ⟨n,by omega⟩ else 0

lemma cf (n : ℕ) (e : n ≤ r) : coeff c n = c ⟨n,by omega⟩ := dif_pos e

def Q (A : CommRAlg R) (c : Fin (r+1) → R) (h : A.carrier) (n : ℕ) :=
  ∑ j ∈ Finset.range (n+1), A.algebraMap (coeff c (n-j)) * h ^ j

lemma qzero (hc : c ⟨0, by omega⟩ = 1) : Q A c h 0 = 1 := by
  simp only [Q, Nat.zero_add, Finset.range_one, Finset.sum_singleton, Nat.sub_zero,
    cf 0 (Nat.zero_le r), hc,A.map_one,pow_zero,mul_one]

lemma step (n : ℕ) :
    Q A c h (n+1) = h * Q A c h n + A.algebraMap (coeff c (n+1)) := by
  unfold Q
  rw [Finset.sum_range_succ',Finset.mul_sum]
  simp only [Nat.succ_sub_succ_eq_sub,Nat.sub_zero,pow_zero,mul_one]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

lemma qr : Q A c h r = evalChernPoly c A h := by
  unfold Q evalChernPoly
  rw [fs, ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  rw [cf _ (by omega)]

lemma qc (m : Fin r) : quotChernClass c A h m = Q A c h m.val := by
  unfold Q quotChernClass
  rw [fs, ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  rw [cf _ (by omega)]

lemma mq (p : RAlgHom A B) (n : ℕ) :
    hom p (Q A c h n) = Q B c (hom p h) n := by simp [Q]

def D (A : CommRAlg R) (c : Fin (r+1) → R) (x y : A.carrier) (n : ℕ) :=
  ∑ i ∈ Finset.range n, x ^ i * Q A c y (n-1-i)

lemma ds (x y : A.carrier) (n : ℕ) :
    D A c x y (n+1) = x * D A c x y n + Q A c y n := by
  unfold D
  rw [Finset.sum_range_succ',Finset.mul_sum]
  simp only [Nat.add_sub_cancel,Nat.sub_zero,pow_zero,one_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [show n-(i+1) = n-1-i by omega]
  ring

lemma ann (x y : A.carrier) (n : ℕ) :
    (x-y) * D A c x y n = Q A c x n - Q A c y n := by
  induction n with
  | zero => simp [D,Q]
  | succ n ih =>
    rw [ds,step,step,mul_add,mul_left_comm (x-y) x,ih]
    ring

lemma diag (x y : A.carrier) : relDiagClass c A x y = D A c x y r := by
  unfold relDiagClass D
  simp only [fs]
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  unfold Q
  rw [Finset.mul_sum]
  let m := r-1-i.val
  let f := fun j : ℕ => if j ≤ m then x ^ i.val *
    (A.algebraMap (coeff c (m-j)) * y ^ j) else 0
  trans ∑ j ∈ Finset.range r, f j
  · rw [← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro j _
    unfold f relDiagCoeff
    split_ifs with a b b
    · rw [show m-j.val = r-1-(i.val+j.val) by unfold m; omega, cf _ (by omega)]
      ring
    · unfold m at b
      omega
    · unfold m at b
      omega
    · rw [A.map_zero,zero_mul,zero_mul]
  · symm
    refine (Finset.sum_congr (s₂ := Finset.range (m+1)) rfl (g := f) ?_).trans ?_
    · intro j hj
      exact (if_pos (Nat.le_of_lt_succ (Finset.mem_range.mp hj))).symm
    · apply Finset.sum_subset (Finset.range_mono (by unfold m; omega))
      intro j _ hj
      simp only [Finset.mem_range] at hj
      exact if_neg (by omega)

lemma symD (x y : A.carrier) : relDiagClass c A x y = relDiagClass c A y x := by
  simp only [relDiagClass,fs]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have e : relDiagCoeff c j i = relDiagCoeff c i j := by
    unfold relDiagCoeff
    simp only [Nat.add_comm j.val i.val]
  rw [e,mul_right_comm]

def dual (A : CommRAlg R) (c : Fin (r+1) → R) (h : A.carrier) (i : Fin r) :=
  Q A c h (r-1-i.val)

lemma form (p : RAlgHom A B) {y : B.carrier} (e : p.toFun h = y) (x : B.carrier) :
    relDiagClass c B x y = ∑ i : Fin r, x ^ i.val * hom p (dual A c h i) := by
  change hom p h = y at e
  rw [diag,D, ← Fin.sum_univ_eq_sum_range]
  simp only [dual,mq,e]

def addH {M N : Type} [CommRing M] [CommRing N] {f : M → N}
    (a : ∀ x y, f (x+y) = f x + f y) : M →+ N where
  toFun := f
  map_add' := a
  map_zero' := by simpa using a 0 0

lemma sums {M N : Type} [CommRing M] [CommRing N] {f : M → N}
    (a : ∀ x y, f (x+y) = f x + f y) {ι : Type} (s : Finset ι) (g : ι → M) :
    f (∑ i ∈ s, g i) = ∑ i ∈ s, f (g i) := map_sum (addH a) _ _

variable {x y : B.carrier} {p q : RAlgHom A B}
  {u v : B.carrier → A.carrier} {l : A.carrier → R}

lemma shift (P : IsProjBundleRing R r c A h) (ep : p.toFun h = x)
    (eq : q.toFun h = y) {z : B.carrier} (hz : (x-y)*z = 0) (a : A.carrier) :
    hom p a * z = hom q a * z := by
  have E (n : ℕ) : x ^ n * z = y ^ n * z := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ,pow_succ,mul_assoc,sub_eq_zero.mp (by rwa [← sub_mul] : x*z-y*z=0),
        ← mul_assoc,mul_right_comm,ih]
      ring
  obtain ⟨b,rfl⟩ := (biject P).2 a
  change hom p h = x at ep
  change hom q h = y at eq
  simp only [expn,map_sum,map_mul,map_pow,comm,ep,eq,Finset.sum_mul,mul_assoc,E]

lemma proj (V : IsRelPushforward2 R r A B x q v) (a : A.carrier) (b : B.carrier) :
    v (hom q a * b) = a * v b := V.proj_formula a b

lemma normal (hr : 1 ≤ r) (hc : c ⟨0,by omega⟩ = 1) (eq : q.toFun h = y)
    (V : IsRelPushforward2 R r A B x q v) : v (relDiagClass c B x y) = 1 := by
  let t : Fin r := ⟨r-1,by omega⟩
  rw [form q eq,sums V.map_add,Finset.sum_eq_single t]
  · rw [mul_comm,proj V,V.push_pow,if_pos (show t.val = r-1 from rfl)]
    simp only [dual,show t.val = r-1 from rfl,Nat.sub_self,qzero hc,mul_one]
  · intro i _ ne
    rw [mul_comm,proj V,V.push_pow,if_neg (fun e => ne (Fin.ext e)),mul_zero]
  · simp

lemma compat (P : IsProjBundleRing R r c A h)
    (ep : p.toFun h = x) (L : IsFiberPushforward R r A h l)
    (V : IsRelPushforward2 R r A B x q v) (a : A.carrier) :
    v (hom p a) = A.algebraMap (l a) := by
  obtain ⟨b,rfl⟩ := (biject P).2 a
  change hom p h = x at ep
  change _ = base A _
  simp only [expn,map_sum,map_mul,map_pow,ep,comm,sums V.map_add,sums L.map_add,
    L.map_smul,L.push_pow]
  apply Finset.sum_congr rfl
  intro i _
  rw [← q.commutes,V.proj_formula,V.push_pow,apply_ite (base A),map_one,map_zero]
  rfl

lemma kernel (P : IsProjBundleRing R r c A h)
    (ep : p.toFun h = x) (eq : q.toFun h = y)
    (L : IsFiberPushforward R r A h l)
    (V : IsRelPushforward2 R r A B x q v)
    (a : A.carrier) (b : Fin r → A.carrier) :
    v (hom p a * (∑ i, hom p (b i) * y ^ i.val)) =
    expn A h (fun i => l (a * b i)) := by
  rw [Finset.mul_sum,sums V.map_add]
  apply Finset.sum_congr rfl
  intro i _
  have e : y ^ i.val = hom q (h ^ i.val) := by rw [map_pow,show hom q h = y from eq]
  rw [← mul_assoc,← map_mul,e,mul_comm,proj V,compat P ep L V,mul_comm]

lemma orth (P : IsProjBundleRing R r c A h)
    (ep : p.toFun h = x) (eq : q.toFun h = y)
    (L : IsFiberPushforward R r A h l)
    (V : IsRelPushforward2 R r A B x q v)
    (rep : ∀ a, v (hom p a * relDiagClass c B x y) = a) (i j : Fin r) :
    l (h ^ i.val * dual A c h j) = if i = j then 1 else 0 := by
  have e := rep (h ^ i.val)
  rw [symD,form p ep] at e
  simp_rw [mul_comm (y ^ _) (hom p _)] at e
  rw [kernel P ep eq L V] at e
  have f : expn A h (fun k : Fin r => if i = k then 1 else 0) = h ^ i.val := by
    simp [expn,apply_ite A.algebraMap,A.map_one,A.map_zero]
  exact congrFun ((biject P).1 (e.trans f.symm)) j

lemma separate (P : IsProjBundleRing R r c A h)
    (T : IsRelProdRing R r c A h B x y p q)
    (L : IsFiberPushforward R r A h l)
    (V : IsRelPushforward2 R r A B x q v)
    (o : ∀ i j : Fin r, l (h ^ i.val * dual A c h j) = if i = j then 1 else 0)
    {z w : B.carrier} (e : ∀ a, v (hom p a * z) = v (hom p a * w)) : z = w := by
  have rep (t : B.carrier) : ∃ b : Fin r → A.carrier,
      t = ∑ i, hom p (b i) * y ^ i.val := by
    obtain ⟨b,hb,_⟩ := T.kunneth_basis t
    refine ⟨fun i => expn A h (fun j => b j i),?_⟩
    simp only [fs] at hb
    rw [hb,Finset.sum_comm]
    simp only [expn,map_sum,map_mul,map_pow,comm,show hom p h = x from T.pr1_h,
      Finset.sum_mul]
  obtain ⟨b,rfl⟩ := rep z
  obtain ⟨d,rfl⟩ := rep w
  simp only [kernel P T.pr1_h T.pr2_h L V] at e
  have extract (a : Fin r → R) (j : Fin r) :
      l (dual A c h j * expn A h a) = a j := by
    unfold expn
    rw [Finset.mul_sum,sums L.map_add]
    simp_rw [mul_left_comm (dual A c h j) (A.algebraMap _) _,L.map_smul,
      mul_comm (dual A c h j) _,o]
    simp
  have bd : b = d := by
    funext i
    obtain ⟨s,hs⟩ := (biject P).2 (b i)
    obtain ⟨t,ht⟩ := (biject P).2 (d i)
    rw [← hs,← ht]
    congr 1
    funext j
    have H := congrFun ((biject P).1 (e (dual A c h j))) i
    simpa only [← hs,← ht,extract] using H
  rw [bd]

lemma derivAux (n : ℕ) :
    D A c h h n = ∑ j ∈ Finset.range n,
      ((j+1 : ℕ) : A.carrier) * A.algebraMap (coeff c (n-1-j)) * h ^ j := by
  induction n with
  | zero => simp [D]
  | succ n ih =>
    rw [ds,ih,Q,Finset.sum_range_succ',Finset.sum_range_succ']
    simp only [Nat.succ_sub_succ_eq_sub,Nat.sub_zero,pow_zero,
      Nat.cast_add,Nat.cast_one,zero_add,one_mul,mul_one,Finset.mul_sum]
    rw [← add_assoc,← Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [show n-(i+1) = n-1-i by omega]
    ring

lemma deriv : D A c h h r = chernPolyDeriv c A h := by
  rw [derivAux,← Fin.sum_univ_eq_sum_range,chernPolyDeriv,fs,
    ← Equiv.sum_comp (Fin.revPerm (n := r))]
  apply Finset.sum_congr rfl
  intro i _
  change (((i.rev.val+1 : ℕ) : A.carrier) * A.algebraMap (coeff c (r-1-i.rev.val)) *
    h ^ i.rev.val) = base A _ * _
  rw [show r-1-i.rev.val = i.val by simp only [Fin.val_rev]; omega,
      show i.rev.val+1 = r-i.val by simp only [Fin.val_rev]; omega,
      cf _ (by omega),map_mul,map_natCast]
  rw [show i.rev.val = r-1-i.val by simp only [Fin.val_rev]; omega]
  rfl

lemma pull (eq : q.toFun h = y)
    (L : IsFiberPushforward R r A h l)
    (o : ∀ i j : Fin r, l (h ^ i.val * dual A c h j) = if i = j then 1 else 0)
    (δ : RAlgHom B A) (a : δ.toFun x = h) (b : δ.toFun y = h) :
    hom δ (relDiagClass c B x y) = chernPolyDeriv c A h ∧
    l (hom δ (relDiagClass c B x y)) = r := by
  change hom δ x = h at a
  change hom δ y = h at b
  constructor
  · rw [diag,← deriv]
    simp only [D,map_sum,map_mul,map_pow,mq,a,b]
  · rw [form q eq]
    simp only [map_sum,map_mul,map_pow,dual,mq,show hom q h = y from eq,a,b]
    change l (∑ i : Fin r, h ^ i.val * dual A c h i) = _
    rw [sums L.map_add]
    simp [o]

end
end Bundle

open Bundle

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_239965.main := by
  intro R inst r hr c hc
  constructor
  · obtain ⟨A,h,l,P,L⟩ := existsOne hr hc
    obtain ⟨B,x,y,p,q,u,v,T,U,V⟩ := product hr hc P
    exact ⟨A,h,B,x,y,p,q,l,u,v,P,T,L,U,V⟩
  intro A h B x y p q l u v P T L U V
  let z := relDiagClass c B x y
  have E : (x-y)*z = 0 := by
    unfold z
    rw [diag,ann,qr,qr,T.chern_rel1,T.chern_rel2,sub_zero]
  have F := shift P T.pr1_h T.pr2_h E
  have rep (w : B.carrier) (e : (x-y)*w = 0) (n : v w = 1) (a : A.carrier) :
      v (hom p a * w) = a := by
    rw [shift P T.pr1_h T.pr2_h e,proj V,n,mul_one]
  have H := rep z E (normal hr hc T.pr2_h V)
  have U' : IsRelPushforward2 R r A B y p u := ⟨U.map_add,U.proj_formula,U.push_pow⟩
  have N : u z = 1 := (congrArg u (symD x y)).trans (normal hr hc T.pr1_h U')
  have O := orth P T.pr1_h T.pr2_h L V H
  refine ⟨?_,?_,?_,⟨?_,?_,?_,?_,?_⟩,?_,?_⟩
  · intro a
    rw [sub_mul]
    exact sub_eq_zero.mpr (F a)
  · intro a
    refine ⟨H a,?_⟩
    change u (hom q a * z) = a
    rw [← F,proj U',N,mul_one]
  · intro w hw
    apply separate P T L V O
    intro a
    refine Eq.trans ?_ (H a).symm
    rcases hw with k | ⟨e,n⟩
    · exact k a
    · exact rep w e n a
  · rw [qc]
    exact qzero hc
  · intro m hm
    rw [qc,qc]
    have e := step (A := A) (c := c) (h := h) (m.val-1)
    rw [Nat.sub_add_cancel hm,cf _ (by omega)] at e
    rw [e,add_sub_cancel_left]
  · rw [qc]
    have e := step (A := A) (c := c) (h := h) (r-1)
    rw [Nat.sub_add_cancel hr,cf _ (by omega),qr,P.chern_rel] at e
    exact e.symm
  · simp only [fs,qc]
    exact form q T.pr2_h x
  · simp only [fs,qc]
    change relDiagClass c B x y = _
    rw [symD,form p T.pr1_h]
    apply Finset.sum_congr rfl
    intro i _
    exact mul_comm _ _
  · intro i j
    rw [qc]
    exact O i j
  · exact pull T.pr2_h L O
