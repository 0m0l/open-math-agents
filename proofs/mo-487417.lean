import OMAStatements.S_mo_487417
import Mathlib
open OMA.S_mo_487417 Matrix Polynomial
open scoped Kronecker
noncomputable section
namespace Brauer
variable {k : Type} [Field k] {m n : ℕ}

abbrev Sq (k : Type) (n : ℕ) := Matrix (Fin n) (Fin n) k
lemma closed (h : IsAlgClosedField k) : IsAlgClosed k := by
  apply IsAlgClosed.of_exists_root
  intro p hp hi
  have he (f : ℕ → k) (n : ℕ) (x : k) :
      Poly.eval (List.ofFn fun i : Fin n => f i) x =
      ∑ i ∈ Finset.range n, f i * x ^ i := by
    induction n generalizing f with
    | zero => simp [Poly.eval]
    | succ n ih =>
      rw [List.ofFn_succ, Poly.eval, Finset.sum_range_succ']
      simp only [Fin.val_succ, Fin.val_zero, ih (fun i => f (i+1)), Finset.mul_sum,
        pow_succ, pow_zero, mul_one]
      rw [add_comm]
      congr 1
      apply Finset.sum_congr rfl
      intros
      ring
  have hn := natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible hi)
  obtain ⟨x,hx⟩ := h (List.ofFn fun i : Fin (p.natDegree+1) => p.coeff i)
    ⟨p.natDegree, hn, by simp [List.getD, -List.ofFn_succ, show p.coeff p.natDegree = 1 from hp]⟩
  exact ⟨x, by rw [he, ← eval_eq_sum_range' (Nat.lt_succ_self _)] at hx; exact hx⟩

lemma first [IsAlgClosed k] (M : Sq k n) (i : Fin n) :
    ∃ (P : (Sq k n)ˣ) (N : Sq k n), P.val * N = M * P.val ∧ ∀ j, j ≠ i → N j i = 0 := by
  let : Nonempty (Fin n) := ⟨i⟩
  obtain ⟨c,hc⟩ := Module.End.exists_eigenvalue M.mulVecLin
  obtain ⟨v,hv⟩ := hc.exists_hasEigenvector
  let u : Fin n → k := Pi.single i (1:k)
  let a := LinearEquiv.toSpanNonzeroSingleton k _ u (by
    intro e
    simpa [u] using congrFun e i)
  let b := LinearEquiv.toSpanNonzeroSingleton k _ v hv.2
  obtain ⟨g,hg⟩ := Submodule.exists_linearEquiv_restrict_eq (a.symm.trans b)
  have gu : g u = v := by
    have H := hg (a 1)
    rw [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply] at H
    simpa [a,b] using H.symm
  let P : (Sq k n)ˣ :=
    ⟨LinearMap.toMatrix' g.toLinearMap, LinearMap.toMatrix' g.symm.toLinearMap,
      by rw [← LinearMap.toMatrix'_comp]; simp,
      by rw [← LinearMap.toMatrix'_comp]; simp⟩
  have Pu : P.val *ᵥ u = v := (LinearMap.toMatrix'_mulVec _ _).trans gu
  refine ⟨P, P.inv * (M * P.val), by rw [← mul_assoc, P.val_inv, one_mul], ?_⟩
  have H : (P.inv * (M * P.val)) *ᵥ u = c • u := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, Pu, show M *ᵥ v = c • v from hv.apply_eq_smul,
      mulVec_smul, ← Pu, mulVec_mulVec, P.inv_val, one_mulVec]
  intro j hj
  simpa [u, mulVec_single_one, hj] using congrFun H j

def bl (A : Sq k m) (C : Matrix (Fin m) (Fin n) k) (B : Sq k n) : Sq k (m+n) :=
  reindexAlgEquiv k k finSumFinEquiv (fromBlocks A C 0 B)

lemma bl_eq (A : Sq k m) (C : Matrix (Fin m) (Fin n) k) (B : Sq k n) :
    bl A C B = of (matBlockUpper A C B) := by
  ext i j
  obtain ⟨i,rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨j,rfl⟩ := finSumFinEquiv.surjective j
  cases i <;> cases j <;>
    simp [bl, reindex_apply, matBlockUpper]

lemma splitBl (T : Sq k (1+n)) (h : ∀ i, i ≠ (finSumFinEquiv (Sum.inl (0 : Fin 1))) →
    T i (finSumFinEquiv (Sum.inl (0 : Fin 1))) = 0) :
    ∃ (A : Sq k 1) (C : Matrix (Fin 1) (Fin n) k) (B : Sq k n),
      T = bl A C B ∧ (T.IsUpperTriangular → B.IsUpperTriangular) := by
  let l : Fin 1 → Fin (1+n) := Fin.castAdd n
  let r : Fin n → Fin (1+n) := Fin.natAdd 1
  refine ⟨T.submatrix l l, T.submatrix l r, T.submatrix r r, ?_, ?_⟩
  · ext i j
    obtain ⟨i,rfl⟩ := finSumFinEquiv.surjective i
    obtain ⟨j,rfl⟩ := finSumFinEquiv.surjective j
    cases i <;> cases j <;> simp [bl, reindex_apply, l,r]
    rename_i i j
    fin_cases j
    exact h _ (by simp [Fin.ext_iff])
  · intro ht i j hij
    exact ht (show r j < r i by exact Nat.add_lt_add_left (show j.val < i.val from hij) 1)

lemma tri [IsAlgClosed k] : ∀ (M : Sq k n),
    ∃ P T : Sq k n, IsUnit P ∧ T.IsUpperTriangular ∧ P*T = M*P := by
  induction n with
  | zero =>
    intro M
    exact ⟨1,M,isUnit_one,fun {i} => Fin.elim0 i, by simp⟩
  | succ n ih =>
    rw [Nat.add_comm n 1]
    intro M
    obtain ⟨P,N,hN,h0⟩ := first M (finSumFinEquiv (Sum.inl (0 : Fin 1)))
    obtain ⟨A,C,B,rfl,_⟩ := splitBl N h0
    obtain ⟨Q,T,hQ,hT,e⟩ := ih B
    refine ⟨P.val * bl (1 : Sq k 1) 0 Q, bl A (C*Q) T, P.isUnit.mul ?_, ?_, ?_⟩
    · apply IsUnit.map
      rw [isUnit_iff_isUnit_det, det_fromBlocks_zero₂₁, det_one, one_mul]
      exact (isUnit_iff_isUnit_det _).mp hQ
    · rw [bl_eq]
      intro i j hj
      change j.val < i.val at hj
      simp only [of_apply, matBlockUpper]
      split
      · omega
      split
      · rfl
      exact hT (by simp only [id, Fin.lt_def]; omega)
    · rw [mul_assoc, ← mul_assoc M, ← hN, mul_assoc]
      unfold bl
      rw [← map_mul, ← map_mul]
      simp [fromBlocks_multiply, e]

variable {R : Type} [CommRing R]

def W (f : k → R) (L : GroupRingZ k) : R :=
  (L.map fun t => (t.2 : R) * f t.1).sum

omit [Field k] in
lemma wa (f : k → R) (L K : GroupRingZ k) :
    W f (GroupRingZ.add L K) = W f L + W f K := by simp [W, GroupRingZ.add]

lemma wm (f : k → R) (L K : GroupRingZ k) :
    W f (GroupRingZ.mul L K) = W (fun a => W (fun b => f (a*b)) K) L := by
  induction L with
  | nil => simp [GroupRingZ.mul, W]
  | cons t L ih =>
    change W f (GroupRingZ.add _ (GroupRingZ.mul L K)) = _
    rw [wa, ih]
    simp only [W, List.map_cons, List.sum_cons, List.map_map]
    congr 1
    clear ih
    induction K with
    | nil => simp
    | cons b K hk => simp_all only [List.map_cons, List.sum_cons, Function.comp_apply,
        Int.cast_mul, mul_add, mul_assoc]

lemma wm' (f : k → R) (hf : ∀ a b, f (a*b) = f a * f b) (L K : GroupRingZ k) :
    W f (GroupRingZ.mul L K) = W f L * W f K := by
  rw [wm]
  induction L with
  | nil => simp [W]
  | cons t L ih =>
    simp only [W, List.map_cons, List.sum_cons, add_mul] at *
    rw [ih, mul_assoc]
    congr 2
    clear ih
    induction K with
    | nil => simp
    | cons b K hk =>
      simp only [List.map_cons, List.sum_cons, mul_add, hf] at *
      rw [hk, mul_left_comm (b.2 : R)]

variable [DecidableEq k]
def delta (x a : k) : ℤ := if x = 0 then 0 else if a = x then 1 else 0

lemma coeff (x : k) (L : GroupRingZ k) : GroupRingZ.coeff L x = W (delta x) L := by
  unfold GroupRingZ.coeff
  split
  · subst x
    induction L <;> simp_all [W, delta]
  next hx =>
    suffices ∀ z : ℤ, L.foldl (fun acc p => if p.1 = x then acc + p.2 else acc) z =
        z + W (delta x) L by simpa using this 0
    intro z
    induction L generalizing z with
    | nil => simp [W]
    | cons t L ih =>
      rw [List.foldl_cons, ih]
      by_cases h : t.1 = x <;> simp [W, delta, h, hx, add_assoc]

lemma expand (f : k → R) (hf : f 0 = 0) (L : GroupRingZ k) (s : Finset k)
    (hs : ∀ t ∈ L, t.1 ∈ s) :
    W f L = ∑ x ∈ s, (GroupRingZ.coeff L x : R) * f x := by
  simp only [coeff]
  induction L with
  | nil => simp [W]
  | cons t L ih =>
    have ht := hs t (by simp)
    specialize ih fun u hu => hs u (by simp [hu])
    simp only [W, List.map_cons, List.sum_cons, Int.cast_add, add_mul,
      Finset.sum_add_distrib] at *
    rw [ih]
    congr 1
    rw [Finset.sum_eq_single_of_mem t.1 ht]
    · by_cases h : t.1 = 0 <;> simp [delta, h, hf]
    · intro b _ hb
      simp [delta, Ne.symm hb]

lemma respect (f : k → R) (hf : f 0 = 0) (L K : GroupRingZ k) (h : GroupRingZ.Eq L K) :
    W f L = W f K := by
  let s := ((L ++ K).map Prod.fst).toFinset
  rw [expand f hf L s (fun t ht => by simp [s]; exact Or.inl ⟨_,ht⟩),
      expand f hf K s (fun t ht => by simp [s]; exact Or.inr ⟨_,ht⟩)]
  simp_rw [show ∀ x, GroupRingZ.coeff L x = GroupRingZ.coeff K x from h]

lemma homW (f : k → R) (h0 : f 0 = 0) (h1 : f 1 = 1)
    (hm : ∀ x y, f (x*y) = f x * f y) : IsGRHom (W f) := by
  refine ⟨respect f h0, rfl, by simp [W,GroupRingZ.one,h1], wa f, ?_, wm' f hm⟩
  intro L
  induction L <;> simp_all [W,GroupRingZ.neg,add_comm]

lemma uniqueW (f : k → R) (h : f 0 = 0) (F : GroupRingZ k → R) (H : IsGRHom F)
    (hs : ∀ a, a ≠ 0 → F (GroupRingZ.single a) = f a) (L : GroupRingZ k) :
    F L = W f L := by
  have add := H.2.2.2.1
  have z : F [] = 0 := H.2.1
  have single (a : k) : F [(a,1)] = f a := by
    by_cases ha : a = 0
    · subst a
      rw [h, ← z]
      apply H.1
      intro x
      by_cases hx : x = 0 <;> simp [GroupRingZ.coeff,hx,Ne.symm]
    exact hs a ha
  have pair (a : k) (i j : ℤ) : F [(a,i+j)] = F [(a,i)] + F [(a,j)] := by
    rw [← add]
    apply H.1
    intro x
    by_cases hx : a = x <;> simp [GroupRingZ.coeff, GroupRingZ.add,hx]
  have val (a : k) (i : ℤ) : F [(a,i)] = (i:R) * f a := by
    induction i using Int.induction_on with
    | zero =>
      simpa using (show F [(a,0)] = 0 by
        rw [← z]; apply H.1; intro x; simp [GroupRingZ.coeff])
    | succ i ih => rw [pair, ih, single]; push_cast; ring
    | pred i ih =>
      have e := pair a (-↑i-1) 1
      rw [sub_add_cancel, ih, single] at e
      rw [eq_sub_of_add_eq e.symm]; push_cast; ring
  induction L with
  | nil => exact z
  | cons t L ih =>
    change F (GroupRingZ.add [t] L) = _
    rw [add, ih, val]
    simp [W]

omit [DecidableEq k] in
lemma fs (f : Fin n → k) : finSum f = ∑ i, f i := by
  induction n with
  | zero => simp [finSum]
  | succ n ih => rw [finSum, Fin.sum_univ_succ, ih]

section
omit [DecidableEq k]
lemma mm (A B : Mat k n) : of (matMul A B) = of A * of B := by
  ext
  simp [matMul,fs,Matrix.mul_apply]

lemma mo : of (matOne n : Mat k n) = 1 := by
  ext
  simp [matOne,Matrix.one_apply]

def G (M : GLMat k n) : (Sq k n)ˣ :=
  ⟨of M.val, of M.inv, by rw [← mm,M.mul_inv,mo], by rw [← mm,M.inv_mul,mo]⟩

def pack (U : (Sq k n)ˣ) : GLMat k n :=
  ⟨U.val,U.inv, by
    apply of.injective
    erw [mm,mo]
    exact U.val_inv, by
    apply of.injective
    erw [mm,mo]
    exact U.inv_val⟩

lemma pm (A : Mat k n) (r : ℕ) : of (matPow A r) = of A ^ r := by
  induction r with
  | zero => rw [matPow,mo,pow_zero]
  | succ r ih => rw [matPow,mm,ih,pow_succ']

lemma upper (T : Mat k n) : IsUpperTri T ↔ (of T).IsUpperTriangular :=
  ⟨fun h {_ _} e => h _ _ e,fun h _ _ e => h e⟩

lemma triangular [IsAlgClosed k] (M : GLMat k n) :
    ∃ T P : GLMat k n, (G T).val.IsUpperTriangular ∧
      (G P).val * (G T).val = (G M).val * (G P).val := by
  obtain ⟨P,T,hP,hT,e⟩ := tri (G M).val
  let U := hP.unit
  have et : (U⁻¹ * G M * U).val = T := by
    change U.inv * (G M).val * P = T
    rw [mul_assoc, ← e, ← mul_assoc, show U.inv * P = 1 from U.inv_val, one_mul]
  refine ⟨pack (U⁻¹ * G M * U),pack U,?_,?_⟩
  · change (U⁻¹ * G M * U).val.IsUpperTriangular
    rwa [et]
  · change P * (U⁻¹ * G M * U).val = _
    rw [et]
    exact e

def cl (M : GLMat k n) : GroupRingZ k :=
  (G M).val.charpoly.roots.toList.map (fun x => (x,1))

lemma wc (f : k → R) (M : GLMat k n) :
    W f (cl M) = ((G M).val.charpoly.roots.map f).sum := by
  simp [W,cl,Function.comp_def,← Multiset.sum_coe,← Multiset.map_coe]

lemma simChar (M T P : GLMat k n)
    (e : (G P).val * (G T).val = (G M).val * (G P).val) :
    (G M).val.charpoly = (G T).val.charpoly := by
  calc
    _ = ((G M).val * (G P).val * (G P).inv).charpoly := by rw [mul_assoc, Units.val_inv,mul_one]
    _ = _ := by rw [← e, charpoly_mul_comm, ← mul_assoc, Units.inv_val,one_mul]

lemma wt (f : k → R) (M T P : GLMat k n) (ht : (G T).val.IsUpperTriangular)
    (e : (G P).val * (G T).val = (G M).val * (G P).val) :
    W f (cl M) = ∑ i, f (T.val i i) := by
  have h := (G T).val.charpoly_monic.ne_zero
  rw [charpoly_of_isUpperTriangular _ ht] at h
  rw [wc,simChar M T P e,charpoly_of_isUpperTriangular _ ht,roots_prod _ _ h]
  simp only [roots_X_sub_C,Multiset.bind_singleton,Multiset.map_map,Finset.sum_map_val]
  rfl

def ident (k : Type) [Field k] (n : ℕ) := pack (1 : (Sq k n)ˣ)

lemma selfW (f : k → R) (M : GLMat k n) (ht : (G M).val.IsUpperTriangular) :
    W f (cl M) = ∑ i, f (M.val i i) :=
  wt f M M (ident k n) ht (show 1 * (G M).val = (G M).val * 1 by simp)

lemma up1 (M : Sq k 1) : M.IsUpperTriangular := by
  intro i j h
  exact False.elim ((lt_irrefl i) (Subsingleton.elim j i ▸ h : i < i))

lemma w1 (f : k → R) (M : GLMat k 1) : W f (cl M) = f (M.val 0 0) := by
  rw [selfW f M (up1 _), Fin.sum_univ_one]

omit [Field k] in
lemma wd (f : k → R) (d : Fin n → k) :
    W f (diagClass d) = ∑ i, f (d i) := by
  induction n with
  | zero => simp [W,diagClass,GroupRingZ.zero]
  | succ n ih =>
    rw [diagClass,wa,ih,Fin.sum_univ_succ]
    simp [W,GroupRingZ.single]

def kr (A : Sq k m) (B : Sq k n) : Sq k (m*n) :=
  reindexAlgEquiv k k finProdFinEquiv (A ⊗ₖ B)

lemma kr_eq (A : Sq k m) (B : Sq k n) : kr A B = of (matKron A B) := by
  ext i j
  have hn : 0 < n := Nat.pos_of_ne_zero (by intro h; subst n; simp at i; exact Fin.elim0 i)
  simp only [of_apply,matKron,dif_pos hn]
  rfl

lemma krmul (A C : Sq k m) (B D : Sq k n) : kr A B * kr C D = kr (A*C) (B*D) := by
  unfold kr
  rw [← map_mul, mul_kronecker_mul]

lemma krone : kr (1 : Sq k m) (1 : Sq k n) = 1 := by
  unfold kr
  rw [one_kronecker_one,map_one]

def kp (U : (Sq k m)ˣ) (V : (Sq k n)ˣ) : GLMat k (m*n) :=
  pack ⟨kr U.val V.val,kr U.inv V.inv,by rw [krmul,U.val_inv,V.val_inv,krone],
    by rw [krmul,U.inv_val,V.inv_val,krone]⟩

lemma krup {A : Sq k m} {B : Sq k n} (ha : A.IsUpperTriangular)
    (hb : B.IsUpperTriangular) : (kr A B).IsUpperTriangular := by
  intro i j h
  change j.val < i.val at h
  rw [kr_eq]
  simp only [of_apply,matKron]
  split
  · by_cases l : j.val / n < i.val / n
    · exact mul_eq_zero_of_left (ha (by exact l)) _
    · have eq := le_antisymm (Nat.div_le_div_right h.le) (le_of_not_gt l)
      have lt : j.val % n < i.val % n := by
        have h1 := Nat.mod_add_div i.val n
        have h2 := Nat.mod_add_div j.val n
        rw [eq] at h2
        omega
      exact mul_eq_zero_of_right _ (hb (by exact lt))
  · rfl

lemma wk [IsAlgClosed k] (f : k → R) (A : GLMat k m) (B : GLMat k n)
    (M : GLMat k (m*n)) (h : M.val = matKron A.val B.val) :
    W f (cl M) = W f (GroupRingZ.mul (cl A) (cl B)) := by
  obtain ⟨T,P,ht,e⟩ := triangular A
  obtain ⟨S,Q,hs,d⟩ := triangular B
  have hm : (G M).val = kr (G A).val (G B).val := by
    rw [kr_eq]; exact congrArg of h
  rw [wt f M (kp (G T) (G S)) (kp (G P) (G Q)) (krup ht hs) (by
        change kr (G P).val (G Q).val * kr (G T).val (G S).val = _ * kr (G P).val (G Q).val
        rw [hm,krmul,krmul,e,d]),wm,wt _ A T P ht e]
  simp_rw [wt _ B S Q hs d]
  rw [← Fintype.sum_prod_type', ← Equiv.sum_comp finProdFinEquiv]
  apply Finset.sum_congr rfl
  intro i _
  change f (kr (G T).val (G S).val (finProdFinEquiv i) (finProdFinEquiv i)) = _
  simp [kr,reindex_apply]
  rfl
end

lemma single (M : GLMat k 1) :
    GroupRingZ.Eq (cl M) (GroupRingZ.single (M.val 0 0)) := by
  intro x
  rw [coeff,coeff,w1]
  simp [W,GroupRingZ.single]

lemma invCl [IsAlgClosed k] : IsGRTraceInvariant (@cl k _) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro n B A M h x
    have e : (G M).val = (G B).inv * ((G A).val * (G B).val) := by
      change of M.val = _
      rw [h,mm,mm]
      rfl
    rw [coeff,coeff,wc,wc,simChar A M B (by rw [e,← mul_assoc,Units.val_inv,one_mul])]
  · intro m n A C B M h x
    have e : (G M).val = bl (G A).val (of C) (G B).val := by
      rw [bl_eq]; exact congrArg of h
    rw [coeff,coeff,wa,wc,wc,wc,e,bl,coe_reindexAlgEquiv,charpoly_reindex,
      charpoly_fromBlocks_zero₂₁,roots_mul (mul_ne_zero (charpoly_monic _).ne_zero
        (charpoly_monic _).ne_zero), Multiset.map_add,Multiset.sum_add]
  · intro m n A B M h x
    rw [coeff,coeff,wk _ A B M h]
  · intro I h
    have e := single I
    rw [h] at e
    simpa [matOne,GroupRingZ.single,GroupRingZ.one] using e

lemma existsTri [IsAlgClosed k] (M : GLMat k n) :
    ∃ T P : GLMat k n, IsUpperTri T.val ∧ matMul P.val T.val = matMul M.val P.val ∧
      GroupRingZ.Eq (cl M) (diagClass (fun i => T.val i i)) := by
  obtain ⟨T,P,ht,e⟩ := triangular M
  refine ⟨T,P,(upper _).mpr ht,of.injective ?_,?_⟩
  · rw [mm,mm]; exact e
  intro x
  rw [coeff,coeff,wd,wt _ M T P ht e]

lemma induced [IsAlgClosed k] {F : GroupRingZ k → R} (h : IsGRHom F) :
    IsTraceInvariant (fun M : GLMat k _ => F (cl M)) := by
  obtain ⟨a,b,c,d⟩ := invCl (k := k)
  exact ⟨fun B A M e => h.1 _ _ (a B A M e),
    fun A C B M e => (h.1 _ _ (b A C B M e)).trans (h.2.2.2.1 _ _),
    fun A B M e => (h.1 _ _ (c A B M e)).trans (h.2.2.2.2.2 _ _),
    fun I e => (h.1 _ _ (d I e)).trans h.2.2.1⟩

omit [DecidableEq k] in
lemma nzdiag (M : GLMat k n) (ht : (G M).val.IsUpperTriangular) (i : Fin n) :
    M.val i i ≠ 0 := by
  have h := (isUnit_iff_isUnit_det _).mp (G M).isUnit
  rw [det_of_isUpperTriangular ht, isUnit_iff_ne_zero, Finset.prod_ne_zero_iff] at h
  exact h i (Finset.mem_univ _)

def atom (x : k) (hx : x ≠ 0) : GLMat k 1 :=
  ⟨fun _ _ => x,fun _ _ => x⁻¹, by
    funext i j; simp [matMul,finSum,matOne,Subsingleton.elim i j,hx], by
    funext i j; simp [matMul,finSum,matOne,Subsingleton.elim i j,hx]⟩

def weight (f : ∀ {n}, GLMat k n → R) (x : k) : R :=
  if h : x = 0 then 0 else f (atom x h)

omit [DecidableEq k] in
lemma same {f : ∀ {n}, GLMat k n → R} (hf : IsTraceInvariant f)
    (M N : GLMat k n) (e : M.val = N.val) : f M = f N := by
  apply hf.1 (ident k n)
  apply of.injective
  rw [e,mm,mm]
  change of N.val = 1 * (of N.val * 1)
  simp

lemma hweight {f : ∀ {n}, GLMat k n → R} (hf : IsTraceInvariant f) :
    IsGRHom (W (weight f)) := by
  apply homW
  · simp [weight]
  · rw [weight,dif_neg one_ne_zero]
    apply hf.2.2.2
    funext i j
    simp [atom,matOne,Subsingleton.elim i j]
  · intro a b
    by_cases ha : a = 0
    · simp [ha,weight]
    by_cases hb : b = 0
    · simp [hb,weight]
    rw [weight,dif_neg (mul_ne_zero ha hb),weight,dif_neg ha,weight,dif_neg hb]
    apply hf.2.2.1 (m:=1) (n:=1)
    funext i j
    simp [matKron,atom]

lemma factorTri {f : ∀ {n}, GLMat k n → R} (hf : IsTraceInvariant f)
    [IsAlgClosed k] : ∀ (T : GLMat k n), (G T).val.IsUpperTriangular →
    W (weight f) (cl T) = f T := by
  have hi := induced (hweight hf)
  have base (T : GLMat k 1) : W (weight f) (cl T) = f T := by
    rw [w1,weight,dif_neg (nzdiag T (up1 _) 0)]
    apply same hf
    funext i j
    fin_cases i
    fin_cases j
    rfl
  induction n with
  | zero =>
    intro T _
    have z := hf.2.1 T (fun _ _ => 0) T T (by funext i; exact Fin.elim0 i)
    rw [selfW _ T (by intro i; exact Fin.elim0 i), Finset.univ_eq_empty,Finset.sum_empty]
    exact add_left_cancel ((add_zero (f T)).trans z)
  | succ n ih =>
    rw [Nat.add_comm n 1]
    intro T ht
    obtain ⟨A,C,B,e,hu⟩ := splitBl (G T).val (fun i hi =>
      ht (i := i) (j := finSumFinEquiv (Sum.inl (0 : Fin 1))) (by
        change 0 < i.val
        exact Nat.pos_of_ne_zero (fun e => hi (Fin.ext e))))
    have h := (isUnit_iff_isUnit_det _).mp (G T).isUnit
    rw [e,bl,coe_reindexAlgEquiv,det_reindex_self,det_fromBlocks_zero₂₁,
      isUnit_iff_ne_zero,mul_ne_zero_iff, ← isUnit_iff_ne_zero, ← isUnit_iff_ne_zero] at h
    let U := ((isUnit_iff_isUnit_det A).mpr h.1).unit
    let V := ((isUnit_iff_isUnit_det B).mpr h.2).unit
    have et : T.val = matBlockUpper (pack U).val C (pack V).val :=
      of.injective (e.trans (bl_eq A C B))
    exact (hi.2.1 _ _ _ _ et).trans ((congrArg₂ (· + ·) (base (pack U))
      (ih (pack V) (hu ht))).trans (hf.2.1 _ _ _ _ et).symm)

lemma factor [IsAlgClosed k] {f : ∀ {n}, GLMat k n → R} (hf : IsTraceInvariant f)
    (M : GLMat k n) : W (weight f) (cl M) = f M := by
  obtain ⟨T,P,ht,e⟩ := triangular M
  have hc : T.val = matMul P.inv (matMul M.val P.val) := by
    apply of.injective
    rw [mm,mm]
    change (G T).val = (G P).inv * ((G M).val * (G P).val)
    rw [← e, ← mul_assoc,Units.inv_val,one_mul]
  exact ((induced (hweight hf)).1 P M T hc).symm.trans
    ((factorTri hf T ht).trans (hf.1 P M T hc))

lemma unique {f : ∀ {n}, GLMat k n → R} (F : GroupRingZ k → R) (hf : IsGRHom F)
    (e : ∀ {n} (M : GLMat k n), F (cl M) = f M) :
    ∀ z, F z = W (weight f) z := by
  apply uniqueW _ (by simp [weight]) F hf
  intro a ha
  rw [weight,dif_neg ha,← e]
  exact (hf.1 _ _ (single (atom a ha))).symm

section
omit [DecidableEq k]
lemma diagpow {T : Sq k n} (h : T.IsUpperTriangular) (r : ℕ) (i : Fin n) :
    (T^r) i i = (T i i)^r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ,pow_succ,Matrix.mul_apply,Finset.sum_eq_single i,ih]
    · intro j _ hj
      rcases lt_or_gt_of_ne hj with l|l
      · rw [show (T^r) i j = 0 from h.pow r l,zero_mul]
      · rw [show T j i = 0 from h l,mul_zero]
    · simp

lemma powW (g : k →* R) (M T P : GLMat k n)
    (ht : (G T).val.IsUpperTriangular)
    (e : (G P).val * (G T).val = (G M).val * (G P).val)
    (r : ℕ) (Q : GLMat k n) (eq : Q.val = matPow M.val r) :
    W g (cl Q) = ∑ i, g (T.val i i) ^ r := by
  let S := pack (G T ^ r)
  have he : (G S).val = (G T).val ^ r := by
    change (G T ^ r).val = _
    exact map_pow (Units.coeHom (Sq k n)) _ _
  have hq : (G Q).val = (G M).val ^ r := (congrArg of eq).trans (pm _ _)
  rw [wt g Q S P (by rw [he]; exact ht.pow r) (by
    rw [he,hq]
    exact (show SemiconjBy (G P).val (G T).val (G M).val from e).pow_right r)]
  apply Finset.sum_congr rfl
  intro i _
  change g ((G S).val i i) = _
  rw [he,diagpow ht,map_pow]
  rfl

lemma power [IsAlgClosed k] (g : k →* R)
    (M : GLMat k n) (r : ℕ) (Q : GLMat k n) (eq : Q.val = matPow M.val r) :
    W g (cl Q) = W (fun x => g x ^ r) (cl M) := by
  obtain ⟨T,P,ht,e⟩ := triangular M
  rw [powW g M T P ht e r Q eq,wt _ M T P ht e]

lemma traceW [IsAlgClosed k] (M : GLMat k n) :
    W (id : k → k) (cl M) = matTrace M.val := by
  rw [wc,Multiset.map_id,← trace_eq_sum_roots_charpoly,matTrace,fs]
  rfl

lemma idW (g : k →* R) (I : GLMat k n) (h : I.val = matOne n) :
    W g (cl I) = (n:R) := by
  have e : (G I).val = 1 := (congrArg of h).trans mo
  rw [selfW g I (by rw [e]; intro i j hj; exact Matrix.one_apply_ne (ne_of_gt (show j < i from hj))),h]
  simp [matOne]

lemma idpow (I : GLMat k n) (h : I.val = matOne n) (r : ℕ) :
    matTrace (matPow I.val r) = (n:k) := by
  have e : matPow I.val r = matOne n := by
    apply of.injective
    rw [pm,h,mo,one_pow]
  rw [e,matTrace,fs]
  simp [matOne]

lemma fsR (f : Fin n → R) : finSumR f = ∑ i, f i := by
  induction n with
  | zero => simp [finSumR]
  | succ n ih => rw [finSumR,Fin.sum_univ_succ,ih]

lemma reduceW (s : R →+* k) (g : k → R) (h : ∀ a, s (g a) = a) (L : GroupRingZ k) :
    s (W g L) = W (id : k → k) L := by
  induction L with
  | nil => simp [W]
  | cons t L ih =>
    simp only [W,List.map_cons,List.sum_cons,map_add,map_mul,map_intCast,h,id_eq] at *
    rw [ih]

end

lemma lifts (p : ℕ) (hp : IsPrimeNat p) (s : R →+* k)
    (hl : ∀ x : k, x ≠ 0 → ∃ ξ : R, (IsPrimeToPRootOfUnity p ξ ∧ s ξ = x) ∧
      ∀ ξ' : R, IsPrimeToPRootOfUnity p ξ' → s ξ' = x → ξ' = ξ) :
    ∃ g : k →* R, g 0 = 0 ∧ (∀ x, s (g x) = x) ∧
      ∀ x, x ≠ 0 → IsPrimeToPRootOfUnity p (g x) := by
  let f (x : k) := if h : x = 0 then (0:R) else (hl x h).choose
  have z : f 0 = 0 := by simp [f]
  have rt (x : k) (hx : x ≠ 0) : IsPrimeToPRootOfUnity p (f x) := by
    rw [show f x = _ from dif_neg hx]
    exact (hl x hx).choose_spec.1.1
  have sf (x : k) : s (f x) = x := by
    by_cases hx : x = 0
    · rw [hx,z,map_zero]
    unfold f
    rw [dif_neg hx]
    exact (hl x hx).choose_spec.1.2
  have un (x : k) (hx : x ≠ 0) (y : R) (hy : IsPrimeToPRootOfUnity p y)
      (e : s y = x) : f x = y := by
    unfold f
    rw [dif_neg hx]
    exact ((hl x hx).choose_spec.2 y hy e).symm
  have one : f 1 = 1 := un 1 one_ne_zero 1 ⟨1,one_ne_zero,
    fun h => by have := Nat.le_of_dvd Nat.one_pos h; have := hp.1; omega,one_pow 1⟩ (map_one s)
  have mul (a b : k) : f (a*b) = f a * f b := by
    by_cases ha : a = 0
    · simp [ha,z]
    by_cases hb : b = 0
    · simp [hb,z]
    apply un _ (mul_ne_zero ha hb) _ _ (by rw [map_mul,sf,sf])
    obtain ⟨u,hu,pu,eu⟩ := rt a ha
    obtain ⟨v,hv,pv,ev⟩ := rt b hb
    refine ⟨u*v,mul_ne_zero hu hv,fun d => (hp.2 u v d).elim pu pv,?_⟩
    rw [mul_pow,pow_mul,eu,Nat.mul_comm,pow_mul,ev,one_pow,one_pow,one_mul]
  exact ⟨⟨⟨f,one⟩,mul⟩,z,sf,rt⟩

omit [Field k] in
lemma separate [NoZeroDivisors R] (g : k → R) (hg : Function.Injective g)
    (s : Finset k) (a : k → R) (h : ∀ m : ℕ, ∑ y ∈ s, a y * g y ^ m = 0) :
    ∀ x ∈ s, a x = 0 := by
  induction s using Finset.induction_on generalizing a with
  | empty => simp
  | @insert b s hb ih =>
    have H : ∀ m : ℕ, ∑ y ∈ s, (a y * (g y - g b)) * g y ^ m = 0 := by
      intro m
      have u := h (m+1)
      have v := h m
      rw [Finset.sum_insert hb] at u v
      calc
        _ = (∑ y ∈ s, a y * g y ^ (m+1)) - (∑ y ∈ s, a y * g y ^ m) * g b := by
          rw [Finset.sum_mul,← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intros
          rw [pow_succ]
          ring
        _ = 0 := by
          rw [eq_neg_of_add_eq_zero_right u,eq_neg_of_add_eq_zero_right v,pow_succ]
          ring
    have ha (x) (hx : x ∈ s) : a x = 0 := by
      exact (mul_eq_zero.mp (ih _ H x hx)).resolve_right
        (sub_ne_zero.mpr (hg.ne (by rintro rfl; contradiction)))
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl|hs
    · have u := h 0
      rw [Finset.sum_insert hb, Finset.sum_eq_zero (fun y hy => by rw [ha y hy,zero_mul])] at u
      simpa using u
    exact ha _ hs

lemma moments [CharZero R] [NoZeroDivisors R] (g : k →* R) (z : g 0 = 0)
    (hg : Function.Injective g) (L K : GroupRingZ k)
    (h : ∀ r : ℕ, W (fun x => g x ^ r) L = W (fun x => g x ^ r) K) :
    GroupRingZ.Eq L K := by
  intro x
  by_cases hx : x = 0
  · simp [GroupRingZ.coeff,hx]
  let s := insert x ((L ++ K).map Prod.fst).toFinset
  let a (y : k) := ((GroupRingZ.coeff L y : R) - (GroupRingZ.coeff K y : R)) * g y
  have ha : ∀ r : ℕ, ∑ y ∈ s, a y * g y ^ r = 0 := by
    intro r
    have H := h (r+1)
    have h0 : g 0 ^ (r+1) = 0 := by simp [z]
    rw [expand _ h0 L s (fun t ht => Finset.mem_insert_of_mem (by
          simp; exact Or.inl ⟨_,ht⟩)),
        expand _ h0 K s (fun t ht => Finset.mem_insert_of_mem (by
          simp; exact Or.inr ⟨_,ht⟩))] at H
    simpa only [a,mul_assoc,← pow_succ',sub_mul,Finset.sum_sub_distrib] using sub_eq_zero.mpr H
  have e := separate g hg s a ha x (Finset.mem_insert_self _ _)
  exact Int.cast_injective (α:=R) (sub_eq_zero.mp
    ((mul_eq_zero.mp e).resolve_right (by rw [← z]; exact hg.ne hx)))

lemma refineTrace [CharZero R] [NoZeroDivisors R] [IsAlgClosed k]
    (g : k →* R) (z : g 0 = 0) (hg : Function.Injective g)
    (M : GLMat k m) (N : GLMat k n) :
    GroupRingZ.Eq (cl M) (cl N) ↔
      ∀ r (Q : GLMat k m) (S : GLMat k n), Q.val = matPow M.val r →
        S.val = matPow N.val r → W g (cl Q) = W g (cl S) := by
  have pw {d} (T : GLMat k d) (r : ℕ) : (pack (G T ^ r)).val = matPow T.val r := by
    apply of.injective
    rw [pm]
    exact map_pow (Units.coeHom (Sq k d)) (G T) r
  have p0 {d} (T : GLMat k d) :
      W (fun x => g x ^ 0) (cl T) = W (fun x => if x = 0 then 0 else (1:R)) (cl T) := by
    obtain ⟨U,P,ht,e⟩ := triangular T
    rw [wt _ T U P ht e,wt _ T U P ht e]
    apply Finset.sum_congr rfl
    intro i _
    simp [nzdiag U ht i]
  constructor
  · intro h r Q S e d
    rw [power g M r Q e,power g N r S d]
    cases r with
    | zero => rw [p0,p0]; exact respect _ (by simp) _ _ h
    | succ r => exact respect _ (by simp [z]) _ _ h
  · intro h
    apply moments g z hg
    intro r
    have e := h r _ _ (pw M r) (pw N r)
    rwa [power g M r _ (pw M r),power g N r _ (pw N r)] at e

end Brauer

open Brauer

theorem OMA.solution : type_of% @OMA.S_mo_487417.main := by
  intro k _ _ hk A _ hA p hp pk star hs hl
  let : IsAlgClosed k := closed hk
  let : NoZeroDivisors A := ⟨fun {a b} => hA.1 a b⟩
  let : CharZero A := charZero_of_inj_zero (fun n e => Classical.byContradiction fun hn => hA.2 n hn e)
  let s : A →+* k :=
    { toFun := star
      map_one' := hs.2.1
      map_zero' := hs.1
      map_add' := hs.2.2.1
      map_mul' := hs.2.2.2 }
  obtain ⟨g,z,sg,rt⟩ := lifts p hp s hl
  have H := homW g z (map_one g) (map_mul g)
  refine ⟨@cl k _,fun M => W g (cl M), W g, W (id : k → k),
    invCl,single,fun M => existsTri M,?_,H,fun _ => rfl,induced H,?_,
    fun I => idW g I,?_,homW _ rfl rfl (fun _ _ => rfl),fun M => traceW M,
    reduceW s g sg,fun M N => refineTrace g z (Function.LeftInverse.injective sg) M N,?_⟩
  · intro R _ f hf
    exact ⟨W (weight f),⟨hweight hf,fun M => factor hf M⟩,fun F h e => unique F h e⟩
  · intro n M
    exact (reduceW s g sg (cl M)).trans (traceW M)
  · intro n M T P ht e
    have hu := (upper T.val).mp ht
    have he := congrArg of e
    rw [mm,mm] at he
    refine ⟨fun i => g (T.val i i),fun i => ⟨rt _ (nzdiag T hu i),sg _⟩,?_⟩
    intro r Q hq
    rw [fsR]
    exact powW g M T P hu he r Q hq
  · have eq (n : ℕ) : (ident k n).val = matOne n := of.injective mo.symm
    have ne : W g (cl (ident k 1)) ≠ W g (cl (ident k (p+1))) := by
      rw [idW g _ (eq 1),idW g _ (eq (p+1))]
      exact fun e => by have := Nat.cast_injective (R:=A) e; have := hp.1; omega
    refine ⟨ident k 1,ident k (p+1),eq _,eq _,?_,fun e => ne (H.1 _ _ e),ne⟩
    intro r
    rw [idpow _ (eq 1),idpow _ (eq (p+1))]
    simp [pk]
