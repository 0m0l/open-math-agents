import OMAStatements.S_mo_435987
import Mathlib

-- Problem: mo-435987
-- Upstream: https://mathoverflow.net/questions/435987
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_435987
open OMA.S_mo_435987 Module
noncomputable section

scoped instance cr (A : OMA.S_mo_435987.CommRing) : _root_.CommRing A.Carrier :=
  letI : Add A.Carrier := ⟨A.add⟩
  letI : Mul A.Carrier := ⟨A.mul⟩
  letI : Neg A.Carrier := ⟨A.neg⟩
  letI : Zero A.Carrier := ⟨A.zero⟩
  letI : One A.Carrier := ⟨A.one⟩
  CommRing.ofMinimalAxioms A.add_assoc A.zero_add
    (fun a => (A.add_comm _ _).trans (A.add_neg a)) A.mul_assoc A.mul_comm A.one_mul A.left_distrib

scoped instance fld (F : OMA.S_mo_435987.Field) : _root_.Field F.Carrier :=
  letI : DecidableEq F.Carrier := F.decEq
  letI : Inv F.Carrier := ⟨fun a => if a = F.zero then F.zero else F.inv a⟩
  Field.ofMinimalAxioms F.Carrier F.add_assoc F.zero_add
    (fun a => (F.add_comm _ _).trans (F.add_neg a)) F.mul_assoc F.mul_comm F.one_mul
    (fun a ha => by
      change F.mul a (if a = F.zero then F.zero else F.inv a) = F.one
      change a ≠ F.zero at ha
      rw [if_neg ha, F.mul_inv a ha])
    (by change (if F.zero = F.zero then F.zero else F.inv F.zero) = F.zero
        rw [if_pos rfl]) F.left_distrib ⟨_, _, F.zero_ne_one⟩

variable {A : OMA.S_mo_435987.CommRing} {F : OMA.S_mo_435987.Field} {p q r : ℕ}

def mx (M : Mat A p q) : Matrix (Fin p) (Fin q) A.Carrier := Matrix.of M

lemma sm (f : Fin p → A.Carrier) : sumFin A p f = ∑ i, f i := by
  induction p with
  | zero => simp [sumFin]; rfl
  | succ p ih =>
    rw [sumFin, Fin.sum_univ_succ, ih]
    rfl

lemma dt (M : Mat A p p) : det A M = (mx M).det := by
  induction p with
  | zero => rw [det, Matrix.det_isEmpty]; rfl
  | succ p ih =>
    rw [det, sm, Matrix.det_succ_row_zero]
    apply Finset.sum_congr rfl
    intro j _
    dsimp only
    erw [ih, neg_one_pow_eq_ite]
    simp only [Nat.even_iff]
    have hs : skipIdx j = j.succAbove := by
      funext i
      unfold skipIdx Fin.succAbove
      split <;> split <;> apply Fin.ext <;> simp [Fin.lt_def] at * <;> omega
    erw [hs]
    split <;> simp only [one_mul, neg_mul] <;> rfl

lemma cols {K : Type} [Field K] (M : Matrix (Fin p) (Fin q) K) (h : M.rank = r) :
    ∃ J : Fin r → Fin q, (M.submatrix id J).rank = r := by
  subst r
  rw [M.rank_eq_finrank_span_cols]
  obtain ⟨f,hf,hs,_⟩ := Submodule.exists_fun_fin_finrank_span_eq K (Set.range M.col)
  choose J hJ using hf
  refine ⟨J, ?_⟩
  rw [Matrix.rank_eq_finrank_span_cols, show (M.submatrix id J).col = f from funext hJ, hs]

lemma minor {K : Type} [Field K] (M : Matrix (Fin p) (Fin q) K) :
    ∃ (I : Fin M.rank → Fin p) (J : Fin M.rank → Fin q), (M.submatrix I J).det ≠ 0 := by
  obtain ⟨J,hJ⟩ := cols M rfl
  obtain ⟨I,hI⟩ := cols (M.submatrix id J).transpose (by rw [Matrix.rank_transpose,hJ])
  refine ⟨I,J,?_⟩
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det,
    ← Matrix.linearIndependent_cols_iff_isUnit, linearIndependent_iff_card_eq_finrank_span,
    Fintype.card_fin, Set.finrank, ← Matrix.rank_eq_finrank_span_cols]
  rw [← Matrix.rank_transpose] at hI
  exact hI.symm

lemma lc (B : Fin r → Fin p → F.Carrier) (c : Fin r → F.Carrier) :
    linComb F.toCommRing B c = ∑ i, c i • B i := by
  funext j
  rw [linComb, sm, Finset.sum_apply]
  rfl

lemma bas (V : Submodule F.Carrier (Fin p → F.Carrier)) (B : Fin r → Fin p → F.Carrier) :
    IsBasis F (· ∈ V) B ↔
      Submodule.span F.Carrier (Set.range B) = V ∧ finrank F.Carrier V = r := by
  have li : LinIndep F B ↔ LinearIndependent F.Carrier B := by
    rw [Fintype.linearIndependent_iff]
    unfold LinIndep
    simp only [lc]
    rfl
  rw [IsBasis, li, linearIndependent_iff_card_eq_finrank_span, Set.finrank, Fintype.card_fin]
  constructor
  · rintro ⟨hb,hr,hv⟩
    have e : Submodule.span F.Carrier (Set.range B) = V := by
      apply le_antisymm
      · exact Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact hb i)
      · intro x hx
        obtain ⟨c,hc⟩ := hv x hx
        rw [lc] at hc
        exact (Submodule.mem_span_range_iff_exists_fun _).mpr ⟨c,hc.symm⟩
    exact ⟨e, e ▸ hr.symm⟩
  · rintro ⟨rfl,hr⟩
    refine ⟨fun i => Submodule.subset_span (Set.mem_range_self i), hr.symm, ?_⟩
    intro x hx
    obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hx
    exact ⟨c, by rw [lc,hc]⟩

lemma cat (B : Fin q → Fin p → F.Carrier) (Z : Fin r → Fin p → F.Carrier) :
    Set.range (concatVecs (R := F.toCommRing) B Z) = Set.range B ∪ Set.range Z := by
  ext x
  constructor
  · rintro ⟨i,rfl⟩
    unfold concatVecs
    split
    · exact Or.inl ⟨_,rfl⟩
    · exact Or.inr ⟨_,rfl⟩
  · rintro (⟨i,rfl⟩|⟨i,rfl⟩)
    · exact ⟨i.castAdd r, by simp [concatVecs]⟩
    · exact ⟨i.natAdd q, by simp [concatVecs]⟩


lemma gen (V : Submodule F.Carrier (Fin p → F.Carrier)) :
    ∃ B : Fin (finrank F.Carrier V) → Fin p → F.Carrier,
      Submodule.span F.Carrier (Set.range B) = V := by
  have t := Submodule.exists_fun_fin_finrank_span_eq F.Carrier (V : Set (Fin p → F.Carrier))
  rw [Submodule.span_eq] at t
  obtain ⟨B,_,h,_⟩ := t
  exact ⟨B,h⟩

lemma extend (U V : Submodule F.Carrier (Fin p → F.Carrier)) (h : U ≤ V) (n : ℕ) :
    (∃ (d : ℕ) (B : Fin d → Fin p → F.Carrier) (Z : Fin n → Fin p → F.Carrier),
      IsBasis F (· ∈ U) B ∧ IsBasis F (· ∈ V) (concatVecs B Z)) ↔
      finrank F.Carrier U + n = finrank F.Carrier V := by
  simp only [bas, cat, Submodule.span_union]
  constructor
  · rintro ⟨d,B,Z,⟨_,rfl⟩,_,e⟩
    exact e.symm
  · intro hn
    obtain ⟨W,hw⟩ := U.exists_isCompl
    have hs : U ⊔ W ⊓ V = V := by rw [← sup_inf_assoc_of_le W h,hw.sup_eq_top,top_inf_eq]
    have hi : U ⊓ (W ⊓ V) = ⊥ := by rw [← inf_assoc,hw.inf_eq_bot,bot_inf_eq]
    have hd := Submodule.finrank_sup_add_finrank_inf_eq U (W ⊓ V)
    rw [hs,hi,finrank_bot,add_zero] at hd
    have he : n = finrank F.Carrier ↥(W ⊓ V) := by omega
    subst n
    obtain ⟨B,hB⟩ := gen U
    obtain ⟨Z,hZ⟩ := gen (W ⊓ V)
    exact ⟨_,B,Z,⟨hB,rfl⟩,by rw [hB,hZ,hs],hd⟩

lemma mv (M : Mat A p q) (x : Fin q → A.Carrier) :
    matVec M x = (mx M).mulVecLin x := by
  funext i
  rw [matVec,sm]
  rfl

lemma co (X : Mat F.toCommRing p q) (Y : Mat F.toCommRing r p)
    (hz : mx Y * mx X = 0) (n : ℕ) :
    HasCohomDim F X Y n ↔ (mx X).rank + (mx Y).rank + n = p := by
  have hi : ImSub F X = (· ∈ LinearMap.range (mx X).mulVecLin) := by
    funext v
    simp only [ImSub,mv,LinearMap.mem_range]
  have hk : KerSub F Y = (· ∈ LinearMap.ker (mx Y).mulVecLin) := by
    funext v
    rw [KerSub,mv,LinearMap.mem_ker]
    rfl
  have h : LinearMap.range (mx X).mulVecLin ≤ LinearMap.ker (mx Y).mulVecLin := by
    rw [LinearMap.range_le_ker_iff, ← Matrix.mulVecLin_mul,hz,Matrix.mulVecLin_zero]
  unfold HasCohomDim
  rw [hi,hk,extend _ _ h]
  have t := (mx Y).mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_pi,Fintype.card_fin] at t
  unfold Matrix.rank
  omega

def hom (s : OMA.S_mo_435987.RingHom A F.toCommRing) : A.Carrier →+* F.Carrier where
  toFun := s.toFun
  map_zero' := s.map_zero
  map_one' := s.map_one
  map_mul' := s.map_mul
  map_add' := s.map_add

lemma comp (s : OMA.S_mo_435987.RingHom A F.toCommRing)
    (X : Mat A p q) (Y : Mat A r p) (h : matMul Y X = fun _ _ => A.zero) :
    mx (mapMat s Y) * mx (mapMat s X) = 0 := by
  have e : mx Y * mx X = 0 := by
    ext i j
    have t := congrFun (congrFun h i) j
    unfold matMul at t
    rw [sm] at t
    exact t
  change (mx Y).map (hom s) * (mx X).map (hom s) = 0
  rw [← Matrix.map_mul,e]
  ext
  exact s.map_zero

lemma md (s : OMA.S_mo_435987.RingHom A F.toCommRing)
    (X : Mat A p q) (I : Fin r → Fin p) (J : Fin r → Fin q) :
    s.toFun (det A (subMat X I J)) = ((mx (mapMat s X)).submatrix I J).det := by
  rw [dt]
  exact (hom s).map_det (mx (subMat X I J))


lemma bound (X : Mat F.toCommRing p q) (Y : Mat F.toCommRing r p)
    (hz : mx Y * mx X = 0) : (mx X).rank + (mx Y).rank ≤ p := by
  have h : LinearMap.range (mx X).mulVecLin ≤ LinearMap.ker (mx Y).mulVecLin := by
    rw [LinearMap.range_le_ker_iff, ← Matrix.mulVecLin_mul,hz,Matrix.mulVecLin_zero]
  have e := Submodule.finrank_mono h
  have t := (mx Y).mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_pi,Fintype.card_fin] at t
  unfold Matrix.rank
  omega

lemma minorLe {K : Type} [Field K] (M : Matrix (Fin p) (Fin q) K)
    (I : Fin r → Fin p) (J : Fin r → Fin q) (h : (M.submatrix I J).det ≠ 0) : r ≤ M.rank := by
  have t := M.rank_submatrix_le I J
  rwa [Matrix.rank_of_det_ne_zero h,Fintype.card_fin] at t

lemma alt (f : Fin p → ℕ) :
    altSumInt p f = ∑ i, (-1 : ℤ)^i.val * f i := by
  induction p with
  | zero => simp [altSumInt]
  | succ p ih =>
    rw [altSumInt,Fin.sum_univ_castSucc]
    rw [ih]
    simp only [Fin.val_castSucc,Fin.val_last,neg_one_pow_eq_ite,Nat.even_iff]
    split <;> simp [Fin.last,sub_eq_add_neg]

lemma cancel (a b h d : Fin (p+1) → ℕ)
    (ha : a 0 = 0) (hb : b (Fin.last p) = 0)
    (hab : ∀ i : Fin p, a i.succ = b i.castSucc)
    (hd : ∀ i, a i + b i + h i = d i) :
    altSumInt (p+1) h = altSumInt (p+1) d := by
  have e : (∑ i, (-1 : ℤ)^i.val * a i) = -(∑ i, (-1 : ℤ)^i.val * b i) := by
    rw [Fin.sum_univ_succ,Fin.sum_univ_castSucc (fun i => (-1 : ℤ)^i.val * b i)]
    simp [ha,hb,hab,pow_succ,Finset.sum_neg_distrib]
  rw [alt,alt]
  simp only [← hd,Nat.cast_add,mul_add,Finset.sum_add_distrib,e,neg_add_cancel,zero_add]

lemma chain {L : ℕ} (K : BoundedFreeComplex A L) (i : Fin (L+1)) :
    matMul (outgoingDiff K i).2 (incomingDiff K i).2 = fun _ _ => A.zero := by
  rcases i with ⟨_|k,hk⟩
  · funext i j
    exact Fin.elim0 j
  · unfold outgoingDiff
    by_cases h : k + 1 < L
    · rw [dif_pos (show (⟨k+1,hk⟩ : Fin (L+1)).val < L from h)]
      exact K.comp_zero ⟨k,by omega⟩ (by assumption)
    · rw [dif_neg (show ¬ (⟨k+1,hk⟩ : Fin (L+1)).val < L from h)]
      funext i
      exact Fin.elim0 i

lemma adjacent {L : ℕ} (K : BoundedFreeComplex A L)
    (s : OMA.S_mo_435987.RingHom A F.toCommRing) (i : Fin L) :
    (mx (mapMat s (incomingDiff K i.succ).2)).rank =
    (mx (mapMat s (outgoingDiff K i.castSucc).2)).rank := by
  unfold outgoingDiff
  rw [dif_pos (show i.castSucc.val < L from i.isLt)]
  rfl

lemma lastRank {L : ℕ} (K : BoundedFreeComplex A L)
    (s : OMA.S_mo_435987.RingHom A F.toCommRing) :
    (mx (mapMat s (outgoingDiff K (Fin.last L)).2)).rank = 0 := by
  unfold outgoingDiff
  rw [dif_neg (show ¬ (Fin.last L).val < L from lt_irrefl L)]
  apply Nat.eq_zero_of_le_zero
  exact (Matrix.rank_le_card_height _).trans (by simp)

lemma firstRank {L : ℕ} (K : BoundedFreeComplex A L)
    (s : OMA.S_mo_435987.RingHom A F.toCommRing) :
    (mx (mapMat s (incomingDiff K 0).2)).rank = 0 := by
  apply Nat.eq_zero_of_le_zero
  exact (Matrix.rank_le_card_width _).trans (by rw [Fintype.card_fin]; exact le_rfl)


def pack (R : Type) [CommRing R] : OMA.S_mo_435987.CommRing where
  Carrier := R
  zero := 0
  one := 1
  add := (· + ·)
  mul := (· * ·)
  neg := Neg.neg
  add_assoc := add_assoc
  zero_add := zero_add
  add_neg := add_neg_cancel
  add_comm := add_comm
  mul_assoc := mul_assoc
  one_mul := one_mul
  mul_comm := mul_comm
  left_distrib := mul_add

def jump (F : OMA.S_mo_435987.Field) :
    BoundedFreeComplex (pack (Polynomial F.Carrier)) 1 where
  rank := fun _ => 1
  diff := fun _ _ _ => (-Polynomial.X : Polynomial F.Carrier)
  comp_zero := by intro i hi; omega

def ev (a : F.Carrier) :
    OMA.S_mo_435987.RingHom (pack (Polynomial F.Carrier)) F.toCommRing where
  toFun := Polynomial.evalRingHom a
  map_zero := map_zero (Polynomial.evalRingHom a)
  map_one := map_one (Polynomial.evalRingHom a)
  map_add := map_add (Polynomial.evalRingHom a)
  map_mul := map_mul (Polynomial.evalRingHom a)

lemma jumpRank (a : F.Carrier) (n : ℕ)
    (h : (a = F.zero ∧ n = 1) ∨ (a ≠ F.zero ∧ n = 0)) :
    (mx (mapMat (ev a) (outgoingDiff (jump F) 0).2)).rank + n = 1 := by
  let M : Matrix (Fin 1) (Fin 1) F.Carrier := Matrix.of fun _ _ => -a
  have e : mx (mapMat (ev a) ((jump F).diff 0)) = M := by
    ext i j
    change Polynomial.evalRingHom a (-Polynomial.X) = -a
    simp
  change (mx (mapMat (ev a) ((jump F).diff 0))).rank + n = 1
  rw [e]
  change M.rank + n = 1
  rcases h with ⟨ha,rfl⟩|⟨ha,rfl⟩
  · have z : M = 0 := by
      ext i j
      change -a = 0
      change a = 0 at ha
      rw [ha,neg_zero]
    rw [z,Matrix.rank_zero]
  · have t : M.det ≠ 0 := by
      rw [Matrix.det_fin_one]
      exact neg_ne_zero.mpr ha
    rw [Matrix.rank_of_det_ne_zero t,Fintype.card_fin]

lemma jumpDim (a : F.Carrier) (n : ℕ)
    (h : (a = F.zero ∧ n = 1) ∨ (a ≠ F.zero ∧ n = 0)) (i : Fin 2) :
    HasCohomDim F (mapMat (ev a) (incomingDiff (jump F) i).2)
      (mapMat (ev a) (outgoingDiff (jump F) i).2) n := by
  rw [co _ _ (comp _ _ _ (chain _ _))]
  have t := jumpRank a n h
  fin_cases i
  · erw [firstRank (jump F) (ev a),zero_add]
    exact t
  · have e := adjacent (jump F) (ev a) 0
    have l := lastRank (jump F) (ev a)
    change (mx (mapMat (ev a) (incomingDiff (jump F) (0 : Fin 1).succ).2)).rank +
      (mx (mapMat (ev a) (outgoingDiff (jump F) (Fin.last 1)).2)).rank + n = 1
    rw [e,l,add_zero]
    exact t

end
end OMA.Aux_mo_435987

open OMA.Aux_mo_435987 OMA.S_mo_435987

theorem OMA.solution : type_of% @OMA.S_mo_435987.main := by
  refine ⟨?_,?_,?_⟩
  · intro A q p r X Y hz F s
    have z := comp s X Y hz
    have b := bound _ _ z
    let M := mx (mapMat s X)
    let N := mx (mapMat s Y)
    change M.rank + N.rank ≤ p at b
    refine ⟨p - (M.rank + N.rank), Nat.sub_le _ _, (co _ _ z _).mpr (Nat.add_sub_of_le b), ?_, ?_⟩
    · intro n hn
      have t := (co _ _ z _).mp hn
      change M.rank + N.rank + n = p at t
      omega
    · intro m
      constructor
      · intro hm
        obtain ⟨I,J,u⟩ := minor M
        obtain ⟨K,L,v⟩ := minor N
        refine ⟨_,_,I,J,K,L,by omega,?_⟩
        rw [s.map_mul,md,md]
        exact mul_ne_zero u v
      · rintro ⟨i,j,I,J,K,L,h,t⟩
        rw [s.map_mul,md,md] at t
        have u := minorLe M I J (left_ne_zero_of_mul t)
        have v := minorLe N K L (right_ne_zero_of_mul t)
        omega
  · intro A L K F s
    let a := fun i => (mx (mapMat s (incomingDiff K i).2)).rank
    let b := fun i => (mx (mapMat s (outgoingDiff K i).2)).rank
    let h := fun i => K.rank i - (a i + b i)
    have z := fun i => comp s _ _ (chain K i)
    have e : ∀ i, a i + b i + h i = K.rank i :=
      fun i => Nat.add_sub_of_le (bound _ _ (z i))
    exact ⟨h,fun i => (co _ _ (z i) _).mpr (e i),
      cancel a b h K.rank (firstRank K s) (lastRank K s) (adjacent K s) e⟩
  · intro k
    exact ⟨_,jump k,ev,rfl,rfl,jumpDim _ _ (.inl ⟨rfl,rfl⟩) _,
      jumpDim _ _ (.inl ⟨rfl,rfl⟩) _,fun a ha =>
      ⟨jumpDim _ _ (.inr ⟨ha,rfl⟩) _,jumpDim _ _ (.inr ⟨ha,rfl⟩) _⟩⟩
