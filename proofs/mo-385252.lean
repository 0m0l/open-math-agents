import OMAStatements.S_mo_385252
import Mathlib.Tactic

open OMA.S_mo_385252
namespace WedgeProof
noncomputable section
variable {n d : ℕ}

lemma cs : ∀ (n : ℕ) (f : Fin n → ℂ), csum n f = ∑ i, f i
  | 0, f => by simp [csum]
  | n+1, f => by
    rw [csum, Fin.sum_univ_castSucc, cs n]
    rfl

lemma assoc (A B C : CMat n) :
    cmatMul (cmatMul A B) C = cmatMul A (cmatMul B C) := by
  funext i j
  simp only [cmatMul, cs, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

lemma ol (A : CMat n) : cmatMul (cmatOne n) A = A := by
  funext i j
  simp [cmatMul, cs, cmatOne, ite_mul]

lemma orr (A : CMat n) : cmatMul A (cmatOne n) = A := by
  funext i j
  simp [cmatMul, cs, cmatOne, mul_ite]

lemma aa (A : CMat n) : cmatAdjoint (cmatAdjoint A) = A := by
  funext i j
  simp [cmatAdjoint]

lemma ao : cmatAdjoint (cmatOne n) = cmatOne n := by
  funext i j
  simp [cmatAdjoint, cmatOne, eq_comm]

lemma am (A B : CMat n) :
    cmatAdjoint (cmatMul A B) = cmatMul (cmatAdjoint B) (cmatAdjoint A) := by
  funext i j
  simp [cmatAdjoint, cmatMul, cs, mul_comm]

def unitG (n : ℕ) : UnitaryGrp n :=
  ⟨cmatOne n, by rw [ao, ol], by rw [ao, ol]⟩

def invG (A : UnitaryGrp n) : UnitaryGrp n :=
  ⟨cmatAdjoint A.mat, by rw [aa, A.mul_adj], by rw [aa, A.adj_mul]⟩

def prodG (A B : UnitaryGrp n) : UnitaryGrp n :=
  ⟨cmatMul A.mat B.mat, by rw [am, assoc, ← assoc _ A.mat, A.adj_mul, ol, B.adj_mul],
    by rw [am, assoc, ← assoc B.mat, B.mul_adj, ol, A.mul_adj]⟩

def diag (f : Fin n → ℂ) : CMat n := fun i j => if i = j then f i else 0

lemma dl (f : Fin n → ℂ) (A : CMat n) (i j) :
    cmatMul (diag f) A i j = f i * A i j := by
  simp [cmatMul, cs, diag, ite_mul]

lemma dr (f : Fin n → ℂ) (A : CMat n) (i j) :
    cmatMul A (diag f) i j = A i j * f j := by
  simp [cmatMul, cs, diag, mul_ite]

def sgn (k i : Fin n) : ℂ := if i = k then -1 else 1

lemma sadj (k : Fin n) : cmatAdjoint (diag (sgn k)) = diag (sgn k) := by
  funext i j
  by_cases h : i = j <;> simp [cmatAdjoint, diag, sgn, h, Ne.symm, apply_ite (starRingEnd ℂ)]

def flipG (k : Fin n) : UnitaryGrp n := by
  have h : cmatMul (diag (sgn k)) (diag (sgn k)) = cmatOne n := by
    funext i j
    rw [dl]
    unfold diag sgn cmatOne
    split_ifs <;> simp_all
  exact ⟨diag (sgn k), by rw [sadj,h], by rw [sadj,h]⟩

def pm (e : Equiv.Perm (Fin n)) : CMat n := fun i j => if e i = j then 1 else 0

lemma pl (e : Equiv.Perm (Fin n)) (A : CMat n) (i j) :
    cmatMul (pm e) A i j = A (e i) j := by
  simp [cmatMul, cs, pm, ite_mul]

lemma padj (e : Equiv.Perm (Fin n)) :
    cmatAdjoint (pm e) = pm e.symm := by
  funext i j
  simp [pm, cmatAdjoint, Equiv.symm_apply_eq]
  by_cases h : e j = i
  · simp [h]
  · simp [h, Ne.symm h]

def permG (e : Equiv.Perm (Fin n)) : UnitaryGrp n := by
  refine ⟨pm e, ?_, ?_⟩ <;> rw [padj] <;> funext i j <;>
    rw [pl] <;> simp [pm, cmatOne]

lemma norm_of (z : ℂ) (h : starRingEnd ℂ z * z = 1) : Complex.normSq z = 1 := by
  exact Complex.ofReal_injective (by rw [Complex.normSq_eq_conj_mul_self, h, Complex.ofReal_one])

lemma scalar (hd : 1 ≤ d) (A : UnitaryGrp d) (h : ∃ z, A.mat = cmatScalar d z) :
    IsScalarUnitary A := by
  obtain ⟨z,hz⟩ := h
  refine ⟨z, norm_of z ?_, hz⟩
  let i : Fin d := ⟨0,hd⟩
  have t := congrFun (congrFun A.adj_mul i) i
  rw [hz] at t
  change cmatMul _ (diag (fun _ => z)) i i = _ at t
  rw [dr] at t
  simpa [cmatAdjoint, cmatScalar, cmatOne] using t

lemma central {A : UnitaryGrp d} (h : IsScalarUnitary A) : InCenter A := by
  obtain ⟨z,_,hz⟩ := h
  intro B
  rw [hz]
  change cmatMul (diag fun _ => z) _ = cmatMul _ (diag fun _ => z)
  funext i j
  rw [dl,dr,mul_comm]

def Linked (R : UnitaryGrp n → UnitaryGrp d) :=
  ∀ i j, ∃ U, (R U).mat i j ≠ 0

lemma commScalar (hd : 1 ≤ d) (R : UnitaryGrp n → UnitaryGrp d) (link : Linked R)
    (sep : ∀ i j : Fin d, i ≠ j → ∃ U f, (R U).mat = diag f ∧ f i ≠ f j)
    (M : CMat d) (h : ∀ U, cmatMul M (R U).mat = cmatMul (R U).mat M) :
    ∃ z, M = cmatScalar d z := by
  let k : Fin d := ⟨0,hd⟩
  have hm : M = diag (fun i => M i i) := by
    funext i j
    unfold diag
    split
    · subst j; rfl
    next hij =>
      obtain ⟨U,f,hf,hn⟩ := sep i j hij
      have t := congrFun (congrFun (h U) i) j
      rw [hf,dr,dl,mul_comm] at t
      exact (mul_eq_mul_right_iff.mp t).resolve_left hn.symm
  refine ⟨M k k, ?_⟩
  funext i j
  conv => lhs; rw [hm,diag]
  unfold cmatScalar
  split
  · obtain ⟨U,hu⟩ := link i k
    have t := h U
    rw [hm] at t
    have l := congrFun (congrFun t i) k
    rw [dl,dr,mul_comm ((R U).mat i k)] at l
    exact mul_right_cancel₀ hu l
  · rfl

lemma center (d : ℕ) (hd : 1 ≤ d) (A : UnitaryGrp d) : InCenter A ↔ IsScalarUnitary A := by
  refine ⟨fun h => scalar hd A (commScalar hd (fun U : UnitaryGrp d => U) ?_ ?_ A.mat h), central⟩
  · intro i j
    exact ⟨permG (Equiv.swap i j), by simp [permG, pm]⟩
  · intro i j hij
    exact ⟨flipG i, sgn i, rfl, by norm_num [sgn,hij.symm]⟩

lemma repFacts (n d : ℕ) (R : UnitaryRep n d) (hd : 1 ≤ d) (hs : HasScalarCommutant R) :
    (∀ g, InCentralizer R g ↔ IsScalarUnitary g) ∧
    (∀ A, InCenter A → IsScalarUnitary (R.toFun A)) ∧
    (∀ g, SameCoset R g g) ∧
    (∀ a b, SameCoset R a b → SameCoset R b a) ∧
    (∀ a b c, SameCoset R a b → SameCoset R b c → SameCoset R a c) ∧
    (∀ g, (∃ I : UnitaryGrp d, I.mat = cmatOne d ∧ SameCoset R I g) ↔ InImage R g) := by
  have hc : ∀ g, InCentralizer R g ↔ IsScalarUnitary g :=
    fun g => ⟨fun h => scalar hd g (hs g.mat h), fun h U => central h (R.toFun U)⟩
  have mp (A B) := R.map_mul A B (prodG A B) rfl
  have he : (R.toFun (unitG n)).mat = cmatOne d := by
    let T := R.toFun (unitG n)
    have t : cmatMul T.mat T.mat = T.mat := R.map_mul _ _ _ (ol _)
    have p := congrArg (cmatMul (cmatAdjoint T.mat)) t
    rw [← assoc, T.adj_mul, ol] at p
    exact p
  refine ⟨hc, ?_, ?_, ?_, ?_, ?_⟩
  · intro A h
    apply (hc _).mp
    intro B
    exact (mp A B).trans (R.map_mul B A (prodG A B) (h B).symm).symm
  · intro g
    exact ⟨unitG n, g.adj_mul.trans he.symm⟩
  · rintro a b ⟨U,h⟩
    refine ⟨invG U, ?_⟩
    have t : cmatMul (R.toFun U).mat (R.toFun (invG U)).mat = cmatOne d :=
      (R.map_mul _ _ (unitG n) U.mul_adj).trans he
    rw [← h] at t
    have q := congrArg (cmatMul (cmatMul (cmatAdjoint b.mat) a.mat)) t
    rw [← assoc, ← assoc, assoc (cmatAdjoint b.mat) a.mat, a.mul_adj, orr,
      b.adj_mul, ol, orr] at q
    exact q.symm
  · rintro a b c ⟨U,h⟩ ⟨V,k⟩
    refine ⟨prodG U V, ?_⟩
    rw [← mp, ← h, ← k, assoc, ← assoc b.mat, b.mul_adj, ol]
  · intro g
    constructor
    · rintro ⟨I,hi,U,h⟩
      rw [hi,ao,ol] at h
      exact ⟨U,h.symm⟩
    · rintro ⟨U,h⟩
      refine ⟨unitG d,rfl,U,?_⟩
      change cmatMul (cmatAdjoint (cmatOne d)) _ = _
      rw [ao,ol,h]

abbrev Pair (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}

lemma pairsum {T : Type} [AddCommMonoid T] (f : Fin n → Fin n → T) :
    (∑ p : Pair n, (f p.val.1 p.val.2 + f p.val.2 p.val.1)) + (∑ i, f i i) =
      ∑ i, ∑ j, f i j := by
  let g (p : Fin n × Fin n) :=
    if p.1 < p.2 then f p.1 p.2 + f p.2 p.1 else 0
  have t : ∑ p : Pair n, (f p.val.1 p.val.2 + f p.val.2 p.val.1) =
      ∑ p : Fin n × Fin n, g p := by
    rw [← Fintype.sum_subtype_add_sum_subtype (fun p : Fin n × Fin n => p.1 < p.2) g]
    have h : (∑ p : {p : Fin n × Fin n // ¬ p.1 < p.2}, g p) = 0 :=
      Finset.sum_eq_zero fun p _ => if_neg p.property
    rw [h,add_zero]
    exact Finset.sum_congr rfl fun p _ => (if_pos p.property).symm
  rw [t,Fintype.sum_prod_type]
  simp only [g, ite_add_zero, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => if i < j then f j i else 0)]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi : f i i = ∑ j, if j = i then f i j else 0 := by simp
  conv => lhs; rhs; rw [hi]
  simp only [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by
    split_ifs <;> first | omega | simp

lemma cardPair (n : ℕ) : Fintype.card (Pair n) = choose2 n := by
  have h := pairsum (n := n) (fun _ _ => (1 : ℕ))
  simp at h
  unfold choose2
  rw [Nat.mul_sub, Nat.mul_one]
  omega

def idx (n : ℕ) := (Fintype.equivFinOfCardEq (cardPair n)).symm

lemma big (n : ℕ) (hn : 4 ≤ n) : n < choose2 n := by
  unfold choose2
  have h := Nat.mul_le_mul_left n (show 3 ≤ n-1 by omega)
  omega

variable (E : Fin d ≃ Pair n)

def minor (A : CMat n) (i j k l : Fin n) :=
  A i k * A j l - A i l * A j k

def wed (A : CMat n) : CMat d := fun i j =>
  minor A (E i).1.1 (E i).1.2 (E j).1.1 (E j).1.2

lemma wm (A B : CMat n) :
    wed E (cmatMul A B) = cmatMul (wed E A) (wed E B) := by
  funext i j
  let a := (E i).1.1
  let b := (E i).1.2
  let c := (E j).1.1
  let e := (E j).1.2
  let f := fun k l => A a k * A b l * minor B k l c e
  have t := pairsum f
  have h : ∑ k, f k k = 0 := Finset.sum_eq_zero fun k _ => by simp [f,minor,mul_comm]
  rw [h,add_zero,← Equiv.sum_comp E] at t
  change minor (cmatMul A B) a b c e = csum d _
  rw [← show (∑ k, ∑ l, f k l) = csum d (fun r => wed E A i r * wed E B r j) from by
    rw [cs, ← t]
    exact Finset.sum_congr rfl fun r _ => by dsimp [f,a,b,c,e,wed,minor]; ring]
  simp only [minor, cmatMul, cs, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by
    dsimp [f,minor]; ring

lemma wa (A : CMat n) : wed E (cmatAdjoint A) = cmatAdjoint (wed E A) := by
  funext i j
  simp [wed, minor, cmatAdjoint, mul_comm]

lemma wd (f : Fin n → ℂ) :
    wed E (diag f) = diag (fun i => f (E i).1.1 * f (E i).1.2) := by
  funext i j
  have h := (E i).property
  have k := (E j).property
  by_cases hij : i = j
  · subst j
    simp [wed, minor, diag, h.ne]
  have ne : (E i).val ≠ (E j).val := fun e => hij (E.injective (Subtype.ext e))
  rw [Ne,Prod.ext_iff] at ne
  simp only [wed,minor,diag,if_neg hij]
  split_ifs <;> first | omega | simp_all

lemma wo : wed E (cmatOne n) = cmatOne d := by
  change wed E (diag fun _ => 1) = _
  rw [wd]
  simp only [one_mul]
  rfl

def rep : UnitaryRep n d where
  toFun U := ⟨wed E U.mat, by rw [← wa, ← wm, U.adj_mul, wo],
    by rw [← wa, ← wm, U.mul_adj, wo]⟩
  map_mul A B C h := (wm E A.mat B.mat).symm.trans (congrArg (wed E) h)

def signAt (k : Fin n) (i : Fin d) :=
  sgn k (E i).1.1 * sgn k (E i).1.2

lemma signMat (k : Fin n) : ((rep E).toFun (flipG k)).mat = diag (signAt E k) :=
  wd E (sgn k)

lemma signVal (k : Fin n) (i : Fin d) :
    signAt E k i = if (E i).1.1 = k ∨ (E i).1.2 = k then -1 else 1 := by
  have h := (E i).property
  unfold signAt sgn
  split_ifs <;> first | omega | norm_num

lemma signSep (i j : Fin d) (h : i ≠ j) :
    signAt E (E i).1.1 j = 1 ∨ signAt E (E i).1.2 j = 1 := by
  have hi := (E i).property
  have hj := (E j).property
  have ne : (E i).val ≠ (E j).val := fun e => h (E.injective (Subtype.ext e))
  rw [Ne,Prod.ext_iff] at ne
  rw [signVal,signVal]
  split_ifs <;> first | omega | simp

lemma linked : Linked (rep E).toFun := by
  intro i j
  let a := (E i).1.1
  let b := (E i).1.2
  let c := (E j).1.1
  let e := (E j).1.2
  have hab : a ≠ b := (E i).property.ne
  have hce : c ≠ e := (E j).property.ne
  let σ := Equiv.swap a c
  let τ := σ.trans (Equiv.swap (σ b) e)
  have hc : σ a = c := Equiv.swap_apply_left _ _
  have ha : τ a = c := by
    change Equiv.swap (σ b) e (σ a) = c
    rw [Equiv.swap_apply_of_ne_of_ne (σ.injective.ne hab) (by rwa [hc]),hc]
  have hb : τ b = e := Equiv.swap_apply_left _ _
  refine ⟨permG τ, ?_⟩
  change minor (pm τ) a b c e ≠ 0
  simp [minor,pm,ha,hb,hce]

lemma schur (hd : 1 ≤ d) : HasScalarCommutant (rep E) := by
  apply commScalar hd _ (linked E)
  intro i j hij
  rcases signSep E i j hij with h|h
  · refine ⟨_,_,signMat E (E i).1.1, ?_⟩
    rw [h,signVal]
    norm_num
  · refine ⟨_,_,signMat E (E i).1.2, ?_⟩
    rw [h,signVal]
    norm_num

lemma irrep (hd : 1 ≤ d) : IsIrrep (rep E) := by
  refine ⟨hd, ?_⟩
  intro W h
  obtain ⟨hz,ha,hm,hu⟩ := h
  have cut (k : Fin n) (v) (hv : W v) :
      W (fun j => (1 - signAt E k j) * v j) := by
    have t := hu (flipG k) v hv
    rw [signMat] at t
    convert ha _ _ hv (hm (-1) _ t) using 1
    funext j
    simp [cmatVec,diag,cs,ite_mul,sub_eq_add_neg]
    ring
  have iso (v) (hv : W v) (i : Fin d) (hi : v i ≠ 0) :
      W (fun j => if j = i then 1 else 0) := by
    have t := cut (E i).1.1 _ (cut (E i).1.2 v hv)
    convert hm (4 * v i)⁻¹ _ t using 1
    funext j
    by_cases h : j = i
    · subst j
      simp only [signVal,true_or,or_true,if_true]
      rw [show (1 - (-1 : ℂ)) * ((1 - -1) * v i) = 4 * v i by ring,
        inv_mul_cancel₀ (by simp [hi])]
    · rcases signSep E i j (Ne.symm h) with e|e <;> simp [e,h]
  by_cases z : ∀ v, W v → v = fun _ => 0
  · exact Or.inl z
  push Not at z
  obtain ⟨v,hv,hn⟩ := z
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
  have allI (j : Fin d) : W (fun k => if k = j then 1 else 0) := by
    obtain ⟨U,hU⟩ := linked E j i
    apply iso _ (hu U _ (iso v hv i hi))
    simpa [cmatVec,cs,mul_ite] using hU
  right
  intro u
  have s (S : Finset (Fin d)) : W (fun j => ∑ i ∈ S, u i * (if j = i then 1 else 0)) := by
    induction S using Finset.induction_on with
    | empty => simpa using hz
    | @insert a S h ih =>
      simp only [Finset.sum_insert h]
      exact ha _ _ (hm (u a) _ (allI a)) ih
  simpa [mul_ite] using s Finset.univ

lemma edge {A : CMat n} {f : Fin d → ℂ} (h : wed E A = diag f)
    (i j : Fin n) (hij : i < j) :
    minor A i j i j = f (E.symm ⟨(i,j),hij⟩) := by
  let r := E.symm ⟨(i,j),hij⟩
  have t := congrFun (congrFun h r) r
  simpa [wed,diag,r] using t

lemma zeroMinor {A : CMat n} {f : Fin d → ℂ} (h : wed E A = diag f)
    (a b i j : Fin n) (hi : a ≠ i) (hj : a ≠ j) :
    minor A a b i j = 0 := by
  have t (w x y z : Fin n) (u : w < x) (v : y < z) (ne : (w,x) ≠ (y,z)) :
      minor A w x y z = 0 := by
    let r : Pair n := ⟨(w,x),u⟩
    let s : Pair n := ⟨(y,z),v⟩
    have hrs : E.symm r ≠ E.symm s :=
      E.symm.injective.ne (fun e => ne (congrArg Subtype.val e))
    have l := congrFun (congrFun h (E.symm r)) (E.symm s)
    rw [diag, if_neg hrs] at l
    simpa [wed,r,s] using l
  rcases lt_trichotomy a b with hab|hab|hab
  · rcases lt_trichotomy i j with hij|hij|hij
    · exact t _ _ _ _ hab hij (by simp [hi])
    · simp [minor,hij]
    · have l := t _ _ _ _ hab hij (by simp [hj])
      unfold minor at *
      linear_combination -l
  · simp [minor,hab,mul_comm]
  · rcases lt_trichotomy i j with hij|hij|hij
    · have l := t _ _ _ _ hab hij (by simp [hj])
      unfold minor at *
      linear_combination -l
    · simp [minor,hij]
    · have l := t _ _ _ _ hab hij (by simp [hi])
      unfold minor at *
      linear_combination l

lemma third (hn : 4 ≤ n) (i j : Fin n) : ∃ k, k ≠ i ∧ k ≠ j := by
  let a : Fin n := ⟨0,by omega⟩
  let b : Fin n := ⟨1,by omega⟩
  let c : Fin n := ⟨2,by omega⟩
  by_contra! h
  have o (x) : x = i ∨ x = j := or_iff_not_imp_left.mpr (h x)
  have x := o a
  have y := o b
  have z := o c
  have ha : a.val = 0 := rfl
  have hb : b.val = 1 := rfl
  have hc : c.val = 2 := rfl
  omega

lemma liftDiag (hn : 4 ≤ n) {A : CMat n} {f : Fin d → ℂ}
    (h : wed E A = diag f) (hf : ∀ i, f i ≠ 0) :
    A = diag (fun i => A i i) ∧ ∀ i j (hij : i < j),
      A i i * A j j = f (E.symm ⟨(i,j),hij⟩) := by
  have nz (i j : Fin n) (hij : i ≠ j) : minor A i j i j ≠ 0 := by
    rcases hij.lt_or_gt with l|l
    · rw [edge E h i j l]; apply hf
    rw [show minor A i j i j = minor A j i j i by unfold minor; ring,edge E h j i l]
    apply hf
  have off (a i : Fin n) (hai : a ≠ i) : A a i = 0 := by
    obtain ⟨j,hja,hji⟩ := third hn a i
    have x := zeroMinor E h a j i j hai hja.symm
    have y := zeroMinor E h a i i j hai hja.symm
    apply (mul_eq_zero.mp (show A a i * minor A i j i j = 0 from ?_)).resolve_right (nz i j hji.symm)
    unfold minor at *
    linear_combination A i i * x - A j i * y
  constructor
  · funext i j
    by_cases h : i = j
    · simp [diag,h]
    · simp [diag,h,off i j h]
  · intro i j hij
    simpa [minor,off i j hij.ne] using edge E h i j hij

lemma ker (hn : 4 ≤ n) (U : UnitaryGrp n) :
    ((rep E).toFun U).mat = cmatOne d ↔
      U.mat = cmatOne n ∨ U.mat = cmatScalar n (-1) := by
  change wed E U.mat = diag (fun _ => 1) ↔ _
  constructor
  · intro h
    obtain ⟨hu,t⟩ := liftDiag E hn h (fun _ => one_ne_zero)
    let f := fun i => U.mat i i
    have p (i j) (ne : i ≠ j) : f i * f j = 1 := by
      rcases ne.lt_or_gt with l|l
      · exact t i j l
      rw [mul_comm]; exact t j i l
    let a : Fin n := ⟨0,by omega⟩
    have eq (i) : f i = f a := by
      obtain ⟨k,hi,ha⟩ := third hn i a
      exact mul_left_cancel₀ (left_ne_zero_of_mul_eq_one (p k i hi)) ((p k i hi).trans (p k a ha).symm)
    obtain ⟨k,hk,_⟩ := third hn a a
    have l := p k a hk
    rw [eq k] at l
    change U.mat = diag f at hu
    rw [hu,show f = (fun _ => f a) from funext eq]
    rcases mul_self_eq_one_iff.mp l with e|e
    · left; rw [e]; rfl
    · right; rw [e]; rfl
  · rintro (h|h)
    · rw [h, wo]; rfl
    · rw [h]
      change wed E (diag fun _ => -1) = _
      rw [wd]; simp

lemma conjPerm (σ : Equiv.Perm (Fin d)) (f : Fin d → ℂ) :
    cmatMul (cmatMul (pm σ) (diag f)) (cmatAdjoint (pm σ)) =
      diag (fun i => f (σ i)) := by
  rw [assoc,padj]
  funext i j
  rw [pl,dl]
  simp [pm,diag,mul_ite]

lemma outside (hn : 4 ≤ n) :
    (∃ g, ¬ InImage (rep E) g) ∧
    ∃ (g : UnitaryGrp d) (U : UnitaryGrp n), ¬ ∃ V,
      cmatMul (cmatMul g.mat ((rep E).toFun U).mat) (cmatAdjoint g.mat) =
        ((rep E).toFun V).mat := by
  let a : Fin n := ⟨0,by omega⟩
  let b : Fin n := ⟨1,by omega⟩
  let c : Fin n := ⟨2,by omega⟩
  let e : Fin n := ⟨3,by omega⟩
  have ab : a < b := by exact Nat.zero_lt_succ _
  have bc : b < c := by exact Nat.lt_succ_self _
  have ce : c < e := by exact Nat.lt_succ_self _
  let p := E.symm ⟨(a,b),ab⟩
  let q := E.symm ⟨(b,c),bc⟩
  let σ := Equiv.swap p q
  let f := fun i => signAt E a (σ i)
  have no : ¬ ∃ V : UnitaryGrp n, wed E V.mat = diag f := by
    rintro ⟨V,h⟩
    have nf (i) : f i ≠ 0 := by
      unfold f
      rw [signVal]
      split <;> simp
    obtain ⟨_,t⟩ := liftDiag E hn h nf
    have x := t a b ab
    have y := t c e ce
    have z := t a c (ab.trans bc)
    have w := t b e (bc.trans ce)
    have keep (i j : Fin n) (l : i < j) (u : (i,j) ≠ (a,b)) (v : (i,j) ≠ (b,c)) :
        σ (E.symm ⟨(i,j),l⟩) = E.symm ⟨(i,j),l⟩ :=
      Equiv.swap_apply_of_ne_of_ne (E.symm.injective.ne fun h => u (congrArg Subtype.val h))
        (E.symm.injective.ne fun h => v (congrArg Subtype.val h))
    have k1 := keep c e ce (by simp [(ab.trans bc).ne']) (by simp [bc.ne'])
    have k2 := keep a c (ab.trans bc) (by simp [bc.ne']) (by simp [ab.ne])
    have k3 := keep b e (bc.trans ce) (by simp [ab.ne']) (by simp [ce.ne'])
    have k0 : σ p = q := Equiv.swap_apply_left _ _
    change _ = f p at x
    unfold f at x y z w
    rw [k0] at x
    rw [k1] at y
    rw [k2] at z
    rw [k3] at w
    simp [q,signVal,ab.ne',(ab.trans bc).ne',((ab.trans bc).trans ce).ne'] at x y z w
    have l : (1 : ℂ) * 1 = -1 * 1 := by
      have m := congrArg₂ (· * ·) x y
      have r := congrArg₂ (· * ·) z w
      rw [← m, ← r]
      ring
    norm_num at l
  let g := permG σ
  let U := flipG a
  let R := (rep E).toFun U
  have h : cmatMul (cmatMul g.mat R.mat) (cmatAdjoint g.mat) = diag f := by
    unfold R U
    rw [signMat]
    exact conjPerm σ _
  constructor
  · refine ⟨prodG (prodG g R) (invG g), ?_⟩
    rintro ⟨V,hv⟩
    exact no ⟨V,hv.trans h⟩
  · refine ⟨g,U,?_⟩
    rintro ⟨V,hv⟩
    exact no ⟨V,hv.symm.trans h⟩

def six : Fin 6 ≃ Pair 4 :=
  Equiv.ofBijective
    ![⟨(0,1), by decide⟩,⟨(0,2), by decide⟩,⟨(1,2), by decide⟩,
      ⟨(0,3), by decide⟩,⟨(1,3), by decide⟩,⟨(2,3), by decide⟩]
    (by unfold Function.Bijective Function.Injective Function.Surjective; decide)

def bracket (A : CMat 4) (a b c d : Fin 4) :=
  minor A 0 1 a b * minor A 2 3 c d - minor A 0 2 a b * minor A 1 3 c d +
  minor A 1 2 a b * minor A 0 3 c d + minor A 0 3 a b * minor A 1 2 c d -
  minor A 1 3 a b * minor A 0 2 c d + minor A 2 3 a b * minor A 0 1 c d

lemma evalJ (A : CMat 4) (i j : Fin 6) :
    cmatMul (cmatMul (cmatTranspose (wed six A)) pfaffianJ6) (wed six A) i j =
      bracket A (six i).1.1 (six i).1.2 (six j).1.1 (six j).1.2 := by
  simp [cmatMul,cs,Fin.sum_univ_succ,cmatTranspose,pfaffianJ6]
  simp [wed, six, Equiv.ofBijective, bracket]
  ring

set_option maxHeartbeats 6000000 in
lemma pf (A : CMat 4) :
    cmatMul (cmatMul (cmatTranspose (wed six A)) pfaffianJ6) (wed six A) =
      fun i j => det4 A * pfaffianJ6 i j := by
  funext i j
  rw [evalJ]
  fin_cases i <;> fin_cases j <;>
    simp [bracket,minor,six,Equiv.ofBijective,pfaffianJ6,det4,det3] <;> ring

lemma tm (A B : CMat n) :
    cmatTranspose (cmatMul A B) = cmatMul (cmatTranspose B) (cmatTranspose A) := by
  funext i j
  simp [cmatTranspose,cmatMul,mul_comm]

lemma trOne : cmatTranspose (cmatOne n) = cmatOne n := by
  funext i j
  simp [cmatTranspose, cmatOne, eq_comm]

def trG (g : UnitaryGrp n) : UnitaryGrp n :=
  ⟨cmatTranspose g.mat, by
    change cmatMul (cmatTranspose (cmatAdjoint g.mat)) (cmatTranspose g.mat) = _
    rw [← tm, g.mul_adj,trOne], by
    change cmatMul (cmatTranspose g.mat) (cmatTranspose (cmatAdjoint g.mat)) = _
    rw [← tm, g.adj_mul,trOne]⟩

set_option maxHeartbeats 1500000 in
lemma ju : cmatMul (cmatAdjoint pfaffianJ6) pfaffianJ6 = cmatOne 6 := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp [cmatMul,cs,Fin.sum_univ_succ,cmatAdjoint,pfaffianJ6,cmatOne]

lemma wt (A : CMat 4) :
    wed six (cmatTranspose A) = cmatTranspose (wed six A) := by
  funext i j
  simp [wed,cmatTranspose,minor,mul_comm]

lemma cart (U : UnitaryGrp 4) :
    ∃ z, Complex.normSq z = 1 ∧ cartanMap6 ((rep six).toFun U) =
      fun i j => z * pfaffianJ6 i j := by
  let R := (rep six).toFun U
  let z := det4 (cmatTranspose U.mat)
  have p := pf (cmatTranspose U.mat)
  rw [wt] at p
  have t : cartanMap6 R = fun i j => z * pfaffianJ6 i j := p
  refine ⟨z, norm_of z ?_,t⟩
  have l : cmatMul (cmatAdjoint (cartanMap6 R)) (cartanMap6 R) = cmatOne 6 := by
    have q := (trG R).adj_mul
    change cmatMul (cmatAdjoint (cmatTranspose R.mat)) (cmatTranspose R.mat) = _ at q
    unfold cartanMap6
    rw [am,am,assoc,← assoc _ (cmatMul R.mat pfaffianJ6),assoc (cmatAdjoint pfaffianJ6),
        ← assoc (cmatAdjoint R.mat), R.adj_mul,ol,ju,ol,q]
  rw [t] at l
  have h := congrFun (congrFun l 0) 0
  simpa [cmatMul,cs,Fin.sum_univ_succ,cmatAdjoint,pfaffianJ6,cmatOne] using h

lemma descend (a b : UnitaryGrp 6) (h : SameCoset (rep six) a b) :
    ∃ z, Complex.normSq z = 1 ∧ cartanMap6 b = fun i j => z * cartanMap6 a i j := by
  obtain ⟨U,h⟩ := h
  obtain ⟨z,hz,t⟩ := cart U
  have hb := congrArg (cmatMul a.mat) h
  rw [← assoc, a.mul_adj, ol] at hb
  refine ⟨z,hz,?_⟩
  unfold cartanMap6 at *
  rw [hb,tm,assoc a.mat,assoc a.mat,← assoc _ (cmatTranspose _),t]
  funext i j
  simp only [cmatMul,cs,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

lemma distinct : ∃ a b : UnitaryGrp 6, ∀ z : ℂ,
    cartanMap6 b ≠ fun i j => z * cartanMap6 a i j := by
  refine ⟨unitG 6,flipG 0,?_⟩
  intro z h
  have a := congrFun (congrFun h 0) 5
  have b := congrFun (congrFun h 2) 3
  change cartanMap6 _ 0 5 = z * cartanMap6 _ 0 5 at a
  change cartanMap6 _ 2 3 = z * cartanMap6 _ 2 3 at b
  norm_num [cartanMap6,unitG,flipG,cmatTranspose,cmatMul,cs,Fin.sum_univ_succ,
    cmatOne,diag,sgn,pfaffianJ6] at a b
  grind

end
end WedgeProof

open WedgeProof

theorem OMA.solution : type_of% @OMA.S_mo_385252.main := by
  refine ⟨center, repFacts, ?_, ?_⟩
  · intro n hn
    have h := big n hn
    have hd : 1 ≤ choose2 n := by omega
    exact ⟨h, rep (idx n), irrep _ hd, schur _ hd, ker _ hn, outside _ hn⟩
  · exact ⟨rep six, irrep six (by decide), schur six (by decide), ker six (by decide),
      fun U => pf U.mat, descend, distinct⟩
