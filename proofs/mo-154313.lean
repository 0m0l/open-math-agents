import OMAStatements.S_mo_154313
import Mathlib

-- Problem: mo-154313
-- Upstream: https://mathoverflow.net/questions/154313
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_154313
open OMA.S_mo_154313
noncomputable section

abbrev R := AddMonoidAlgebra ℤ ℤ

lemma lext {x y : LaurentZ} (h : ∀ i, x.coeff i = y.coeff i) : x = y := by
  cases x; cases y; congr; exact funext h

lemma uext {x y : UPlusInt} (h : ∀ i, x.coeff i = y.coeff i) : x = y := by
  cases x; cases y; congr; exact funext h

def L (p : LaurentZ) : R := .ofCoeff (Finsupp.ofSupportFinite p.coeff (by
  obtain ⟨n,h⟩ := p.hasBound
  apply (Set.finite_Icc (-(n : ℤ)) n).subset
  intro i hi
  change p.coeff i ≠ 0 at hi
  have := mt (h i) hi
  exact ⟨by omega, by omega⟩))

lemma inj : Function.Injective L := fun _ _ h => lext fun i => congrArg (fun x : R => x.coeff i) h

lemma fs (n : ℕ) (f : ℤ → ℤ) :
    finSumInt n f = ∑ i ∈ Finset.Icc (-(n : ℤ)) n, f i := by
  induction n with
  | zero => simp [finSumInt]
  | succ n ih =>
    rw [finSumInt, ih, ← Finset.insert_Icc_add_one_left_eq_Icc (by omega : -((n+1 : ℕ) : ℤ) ≤ ↑(n+1 : ℕ)),
      Finset.sum_insert (by simp)]
    push_cast
    rw [show -((n : ℤ)+1)+1 = -n by ring,
      ← Finset.insert_Icc_right_eq_Icc_add_one (by omega : -(n : ℤ) ≤ n+1),
      Finset.sum_insert (by simp)]
    ring

lemma lm (p q : LaurentZ) : L (laurentMul p q) = L p * L q := by
  apply AddMonoidAlgebra.ext
  ext k
  let n := p.hasBound.choose
  have hs : (L p).coeff.support ⊆ Finset.Icc (-(n : ℤ)) n := by
    intro i hi
    have hn : p.coeff i ≠ 0 := Finsupp.mem_support_iff.mp hi
    have : ¬ i.natAbs > n := mt (p.hasBound.choose_spec i) hn
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  rw [AddMonoidAlgebra.coeff_mul_apply_left, Finsupp.sum_of_support_subset _ hs _ (by simp)]
  change finSumInt n (fun i => p.coeff i * q.coeff (k-i)) = _
  rw [fs]
  apply Finset.sum_congr rfl
  intro i _
  rw [sub_eq_neg_add]
  rfl

lemma la (p q : LaurentZ) : L (laurentAdd p q) = L p + L q := by
  apply AddMonoidAlgebra.ext; ext; rfl
lemma lz : L laurentZero = 0 := by apply AddMonoidAlgebra.ext; ext; rfl
def V (i : ℤ) : R := AddMonoidAlgebra.single i 1
lemma lv (i : ℤ) : L (vPow i) = V i := by
  apply AddMonoidAlgebra.ext
  ext j
  change (if j = i then (1 : ℤ) else 0) = (V i).coeff j
  simp [V, eq_comm]
lemma vv (i j : ℤ) : V i * V j = V (i+j) := by
  unfold V; rw [AddMonoidAlgebra.single_mul_single, one_mul]
lemma v0 : V 0 = 1 := rfl
lemma lo : L laurentOne = 1 := lv 0

def D := V 1 - V (-1)
lemma vd {i j : ℤ} (h : i ≠ j) : V i - V j ≠ 0 := by
  intro e
  have := congrArg (fun x : R => x.coeff i) (sub_eq_zero.mp e)
  simp [V, Ne.symm h] at this

lemma qi (n : ℕ) : D * L (qInt n) = V n - V (-n) := by
  induction n with
  | zero => simp [qInt,lz]
  | succ n ih =>
    rw [qInt, la, lm, lv, lv, mul_add, mul_left_comm D, ih]
    unfold D
    rw [sub_mul, mul_sub, vv, vv, vv, vv]
    push_cast
    change V (1 + (n : ℤ)) - V (-1 + n) + (V (-1 + n) - V (-1 + -↑n)) = _
    rw [add_comm 1, show -1 + -(n : ℤ) = -(n+1) by ring]
    ring

lemma qa (m n : ℕ) :
    L (qInt (m+n)) = V n * L (qInt m) + V (-m) * L (qInt n) := by
  apply mul_left_cancel₀ (show D ≠ 0 from vd (by decide))
  rw [qi, mul_add, mul_left_comm D, qi, mul_left_comm D, qi, mul_sub, mul_sub, vv, vv, vv, vv]
  push_cast
  rw [add_comm (n : ℤ) m, add_comm (n : ℤ) (-↑m), neg_add]
  ring

lemma fnz (n : ℕ) : L (qFact n) ≠ 0 := by
  induction n with
  | zero => rw [qFact,lo]; exact one_ne_zero
  | succ n ih =>
    rw [qFact,lm]
    apply mul_ne_zero _ ih
    intro h
    have := qi (n+1)
    rw [h,mul_zero] at this
    exact vd (by omega) this.symm

lemma ff (n : ℕ) : L (qFact (n+1)) = L (qInt (n+1)) * L (qFact n) := by rw [qFact,lm]

lemma qb (m n : ℕ) :
    L (qBinom m n) * L (qFact m) * L (qFact n) = L (qFact (m+n)) := by
  induction m, n using qBinom.induct with
  | case1 n => simp [qBinom,qFact,lo]
  | case2 m => simp [qBinom,qFact,lo]
  | case3 m n ih jh =>
    rw [qBinom,la,lm,lm,lv,lv]
    have a := congrArg (fun t => V (↑(n+1 : ℕ)) * L (qInt (m+1)) * t) ih
    have b := congrArg (fun t => V (-↑(m+1 : ℕ)) * L (qInt (n+1)) * t) jh
    rw [show m + (n+1) = m+1+n by omega] at a
    simp only [Nat.succ_eq_add_one]
    rw [← Nat.add_assoc (m+1) n 1, ff (m+1+n), Nat.add_assoc (m+1) n 1, qa (m+1) (n+1)]
    simp only [ff m, ff n] at a b ⊢
    linear_combination a + b

lemma ls (k : ℕ) (f : ℕ → LaurentZ) :
    L (finSumLaurent k f) = ∑ i ∈ Finset.range (k+1), L (f i) := by
  induction k with
  | zero => simp [finSumLaurent]
  | succ k ih => rw [finSumLaurent,la,ih,Finset.sum_range_succ _ (k+1)]

abbrev K := FractionRing R
def A : R →+* K := algebraMap R K
lemma ai : Function.Injective A := IsFractionRing.injective R K
lemma nz (n : ℕ) : A (L (qFact n)) ≠ 0 := by
  rw [← map_zero A, Ne, ai.eq_iff]
  exact fnz n

def P (x : UPlusInt) : PowerSeries K :=
  PowerSeries.mk fun i => A (L (x.coeff i)) / A (L (qFact i))

lemma pinj : Function.Injective P := by
  intro x y h
  apply uext
  intro i
  have e := congrArg (PowerSeries.coeff i) h
  simp only [P,PowerSeries.coeff_mk,div_left_inj' (nz i)] at e
  exact inj (ai e)

lemma pa (x y : UPlusInt) : P (uAdd x y) = P x + P y := by
  ext i
  simp [P,uAdd,la,add_div]

lemma po : P uOne = 1 := by
  ext i
  by_cases h : i = 0
  · subst i; simp [P,uOne,divPow,qFact,lo]
  · simp [P,uOne,divPow,h,lz]

lemma pm (x y : UPlusInt) : P (uMul x y) = P x * P y := by
  ext k
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => PowerSeries.coeff i (P x) * PowerSeries.coeff j (P y))]
  simp only [P,PowerSeries.coeff_mk,uMul,ls,map_sum,Finset.sum_div,lm,map_mul]
  apply Finset.sum_congr rfl
  intro i hi
  have e := congrArg A (qb i (k-i))
  rw [Nat.add_sub_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hi)),map_mul,map_mul] at e
  field_simp [nz]
  rw [← e]
  ring

lemma dp (m n : ℕ) (c : LaurentZ) :
    uMul (divPow m) (uSmul c (divPow n)) =
      uSmul (laurentMul (qBinom m n) c) (divPow (m+n)) := by
  apply uext
  intro k
  apply inj
  simp only [uMul,ls,lm,uSmul,divPow,apply_ite L,lo,lz]
  by_cases h : m ≤ k
  · rw [Finset.sum_eq_single_of_mem m (Finset.mem_range.mpr (by omega))]
    · by_cases e : k = m+n
      · subst k; simp
      · simp [e, show k-m ≠ n by omega]
    · intro i _ ne
      simp [ne]
  · rw [Finset.sum_eq_zero]
    · simp [show k ≠ m+n by omega]
    · intro i hi
      simp [show i ≠ m by have := Finset.mem_range.mp hi; omega]

lemma unitS (x : UPlusInt) : uSmul laurentOne x = x := by
  apply uext
  intro i
  apply inj
  simp [uSmul,lm,lo]

lemma gp (n : ℕ) : genEPow n = uSmul (qFact n) (divPow n) := by
  induction n with
  | zero => rw [genEPow,qFact,unitS]; rfl
  | succ n ih =>
    rw [genEPow,ih,genE,dp,add_comm 1]
    have h := qb 1 n
    rw [add_comm 1, ff 0, qFact, lo, qInt, la, lv, lm, qInt, lz,
      mul_zero,add_zero,show V (Int.ofNat 0) = 1 from v0,mul_one,mul_one] at h
    rw [inj ((lm _ _).trans h)]

lemma extendSum (f : ℤ → ℤ) (n m : ℕ) (h : n ≤ m)
    (hz : ∀ i : ℤ, i.natAbs > n → f i = 0) : finSumInt m f = finSumInt n f := by
  induction m, h using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    rw [finSumInt, ih, hz _ (by omega), hz (-↑(m+1 : ℕ)) (by omega), add_zero, add_zero]

lemma bm (p q : LaurentZ) :
    lBar (laurentMul p q) = laurentMul (lBar p) (lBar q) := by
  apply lext
  intro k
  let n := p.hasBound.choose
  let m := (lBar p).hasBound.choose
  let f := fun i => p.coeff i * q.coeff (-k-i)
  let g := fun i => (lBar p).coeff i * (lBar q).coeff (k-i)
  change finSumInt n f = finSumInt m g
  rw [← extendSum f n (max n m) (le_max_left ..) (fun i h => by
        dsimp [f]; rw [p.hasBound.choose_spec i h,zero_mul]),
      ← extendSum g m (max n m) (le_max_right ..) (fun i h => by
        dsimp only [g]; rw [(lBar p).hasBound.choose_spec i h,zero_mul])]
  generalize max n m = t
  have e (i : ℤ) : g i = f (-i) := by
    simp [g,f,lBar,sub_eq_add_neg,add_comm]
  induction t with
  | zero => simp [finSumInt,e]
  | succ t ih => rw [finSumInt,finSumInt,ih,e,e,neg_neg,add_right_comm]

lemma bs (m n : ℕ) : lBar (qBinom m n) = qBinom n m := by
  have bv (i : ℤ) : lBar (vPow i) = vPow (-i) := by
    apply lext; intro j; simp [lBar,vPow,neg_eq_iff_eq_neg]
  induction m, n using qBinom.induct with
  | case1 n => cases n <;> simp [qBinom,laurentOne,bv]
  | case2 m => simp [qBinom,laurentOne,bv]
  | case3 m n ih jh =>
    have ba (p q) : lBar (laurentAdd p q) = laurentAdd (lBar p) (lBar q) := rfl
    rw [qBinom,ba,bm,bm,bv,bv,neg_neg,ih,jh]
    conv => rhs; rw [qBinom]
    apply inj
    rw [la,la,add_comm]

lemma bi (m n : ℕ) : lBar (qBinom m n) = qBinom m n := by
  rw [bs]
  apply inj
  apply mul_right_cancel₀ (fnz n)
  apply mul_right_cancel₀ (fnz m)
  rw [qb,add_comm n,mul_right_comm,qb]

lemma bdp (n : ℕ) : uBar (divPow n) = divPow n := by
  apply uext
  intro i
  apply lext
  intro k
  by_cases h : i = n <;> simp [uBar,divPow,h,lBar,laurentZero,laurentOne,vPow]

lemma bum (x y : UPlusInt) : uBar (uMul x y) = uMul (uBar x) (uBar y) := by
  have bf (k) (f : ℕ → LaurentZ) :
      lBar (finSumLaurent k f) = finSumLaurent k (fun i => lBar (f i)) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [finSumLaurent,finSumLaurent,← ih]
      rfl
  apply uext
  intro k
  simp only [uBar,uMul,bf,bm,bi]

lemma cells (m n : ℕ) (w : List Bool) (h : w ∈ schubertCells m n) :
    countFalse w = n ∧ cellDim w ≤ m*n := by
  induction m,n using schubertCells.induct generalizing w with
  | case1 => simp [schubertCells] at h; subst w; simp [countFalse,cellDim]
  | case2 n ih =>
    rw [schubertCells,List.mem_map] at h
    obtain ⟨t,ht,rfl⟩ := h
    simpa [countFalse,cellDim] using ih t ht
  | case3 m ih =>
    rw [schubertCells,List.mem_map] at h
    obtain ⟨t,ht,rfl⟩ := h
    have := ih t ht
    simp at this
    simp [countFalse,cellDim,this]
  | case4 m n ih jh =>
    rw [schubertCells,List.mem_append,List.mem_map,List.mem_map] at h
    rcases h with ⟨t,ht,rfl⟩ | ⟨t,ht,rfl⟩
    · obtain ⟨a,b⟩ := ih t ht
      rw [countFalse,cellDim,a,Nat.succ_mul, Nat.add_comm (n+1)]
      exact ⟨rfl,Nat.add_le_add_right b _⟩
    · obtain ⟨a,b⟩ := jh t ht
      rw [countFalse,cellDim,a,Nat.mul_succ]
      exact ⟨rfl,b.trans (Nat.le_add_right _ _)⟩

def wt (m n : ℕ) (w : List Bool) : ℤ := 2 * (cellDim w : ℤ) - m * (n : ℤ)

lemma gl (m n : ℕ) :
    L (grassmannPoincare m n) = ((schubertCells m n).map (fun w => V (wt m n w))).sum := by
  unfold grassmannPoincare
  induction schubertCells m n with
  | nil => simp [sumLaurentList,lz]
  | cons w t ih =>
    rw [List.map_cons,sumLaurentList,la,ih,lv,List.map_cons,List.sum_cons]
    simp [wt,Int.ofNat_eq_natCast]

lemma shift (m n a b : ℕ) (c : Bool) (d : ℤ)
    (h : ∀ w ∈ schubertCells m n, wt a b (c::w) = d + wt m n w) :
    (((schubertCells m n).map (c :: ·)).map (fun w => V (wt a b w))).sum =
      V d * L (grassmannPoincare m n) := by
  rw [gl,List.map_map]
  generalize schubertCells m n = t at *
  induction t with
  | nil => simp
  | cons w t ih =>
    rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,mul_add,
      ih (fun u hu => h u (List.mem_cons_of_mem _ hu)),vv,Function.comp_apply,h w (by simp)]

lemma geom (m n : ℕ) : grassmannPoincare m n = qBinom m n := by
  apply inj
  induction m,n using schubertCells.induct with
  | case1 => simp [gl,schubertCells,wt,cellDim,qBinom,lo,v0]
  | case2 n ih =>
    rw [gl,schubertCells,shift 0 n 0 (n+1) false 0,ih,v0,one_mul,qBinom,qBinom]
    intro w _
    simp [wt,cellDim]
  | case3 m ih =>
    rw [gl,schubertCells,shift m 0 (m+1) 0 true 0,ih,v0,one_mul]
    · cases m <;> simp [qBinom]
    intro w hw
    simp [wt,cellDim,(cells m 0 w hw).1]
  | case4 m n ih jh =>
    rw [gl,schubertCells,List.map_append,List.sum_append,
      shift m (n+1) (m+1) (n+1) true ↑(n+1 : ℕ),
      shift (m+1) n (m+1) (n+1) false (-↑(m+1 : ℕ)),ih,jh]
    · conv => rhs; rw [qBinom,la,lm,lm,lv,lv]
    · intro w _
      simp only [wt,cellDim,Nat.cast_add,Nat.cast_one]
      ring
    · intro w hw
      simp only [wt,cellDim,(cells m (n+1) w hw).1,Nat.cast_add,Nat.cast_one]
      ring

lemma pos (m n : ℕ) (k : ℤ) : (qBinom m n).coeff k ≥ 0 := by
  rw [← geom,grassmannPoincare]
  induction schubertCells m n with
  | nil => exact le_rfl
  | cons w t ih =>
    rw [List.map_cons,sumLaurentList]
    exact add_nonneg (by simp [vPow]; split <;> omega) ih

lemma uniqueB (n : ℕ) (b : UPlusInt) (hb : uBar b = b)
    (hs : InSubLattice (uAdd b (uNeg (divPow n)))) : b = divPow n := by
  apply uext
  intro i
  apply lext
  have e (k : ℤ) (hk : k ≥ 0) : (b.coeff i).coeff k = ((divPow n).coeff i).coeff k := by
    have h := hs i k hk
    change (b.coeff i).coeff k + -((divPow n).coeff i).coeff k = 0 at h
    omega
  intro k
  by_cases hk : k ≥ 0
  · exact e k hk
  · rw [← hb, ← bdp n]
    exact e (-k) (by omega)

end
end OMA.Aux_mo_154313

open OMA.S_mo_154313 OMA.Aux_mo_154313

theorem OMA.solution : type_of% @OMA.S_mo_154313.main := by
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,gp⟩,⟨?_,?_,bum,?_,bdp⟩,
    ⟨?_,pos⟩,⟨fun m n w h => (cells m n w h).2,?_,geom,?_⟩⟩
  · intro x y z; apply pinj; simp only [pa,add_assoc]
  · intro x y; apply pinj; simp only [pa,add_comm]
  · intro x; apply uext; intro i; apply lext; intro k
    exact zero_add _
  · intro x; apply uext; intro i; apply lext; intro k
    exact neg_add_cancel _
  · intro x y z; apply pinj; simp only [pm,mul_assoc]
  · intro x y; apply pinj; simp only [pm,mul_comm]
  · intro x; apply pinj; rw [pm,po,one_mul]
  · intro x y z; apply pinj; simp only [pm,pa,mul_add]
  · intro m n
    have e : laurentMul (qBinom m n) laurentOne = qBinom m n := by
      apply inj; rw [lm,lo,mul_one]
    simpa only [unitS,e] using dp m n laurentOne
  · intro x; apply uext; intro i; apply lext; intro k; simp [uBar,lBar]
  · intro x y; rfl
  · intro c x; apply uext; intro i; exact bm _ _
  · intro n
    refine ⟨?_,bdp n,?_,fun b _ => uniqueB n b⟩
    · intro i k hk
      by_cases h : i = n <;> simp [divPow,h,laurentZero,laurentOne,vPow,ne_of_gt hk]
    · intro i k _
      exact add_neg_cancel _
  · intro m n; rw [geom,bi]
  · refine ⟨fun x => ⟨x.mult,x.hasBound⟩,fun x => ⟨x.coeff,x.hasBound⟩,
      fun _ => rfl,fun _ => rfl,fun _ _ => rfl,fun _ _ => rfl,?_,fun _ => rfl,fun _ => rfl⟩
    intro x y
    apply uext
    intro k
    simp only [k0Induct,uMul,geom]
