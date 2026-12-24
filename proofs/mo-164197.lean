import OMAStatements.S_mo_164197
import Mathlib

open OMA.S_mo_164197
namespace HH


lemma fs {n : ℕ} (f : Fin n → ℤ) : finSumInt f = ∑ i, f i := by
  induction n with
  | zero => simp [finSumInt]
  | succ n ih => rw [finSumInt, ih, Fin.sum_univ_castSucc]; rfl

variable (P : FinPoset)

lemma prodEq {f g : IncAlg P} (hf : IsIncElem P f) (hg : IsIncElem P g)
    (x z : Fin P.card) : incMul P f g x z = ∑ y, f x y * g y z := by
  unfold incMul
  rw [fs]
  apply Finset.sum_congr rfl
  intro y _
  cases h : P.le x y
  · simp [hf x y h]
  cases k : P.le y z
  · simp [hg y z k]
  simp

lemma closed (f g : IncAlg P) : IsIncElem P (incMul P f g) := by
  intro x z h
  unfold incMul
  rw [fs]
  apply Finset.sum_eq_zero
  intro y _
  split
  · rename_i e
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp e
    exact absurd (P.le_trans x y z a b) (by simp [h])
  rfl

lemma diag (f g : IncAlg P) (x : Fin P.card) :
    incMul P f g x x = f x x * g x x := by
  unfold incMul
  rw [fs, Fintype.sum_eq_single x]
  · simp [P.le_refl]
  intro y hy
  split
  · rename_i e
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp e
    exact (hy (P.le_antisymm y x b a)).elim
  rfl

lemma unitOk : IsIncElem P (incOne P) := by
  intro x y h
  exact if_neg (by rintro rfl; simp [P.le_refl] at h)

lemma ic (f : IncAlg P) (hf : IsIncElem P f) :
    InIncCommSubgrp P f ↔ incDiag P f = fun _ => 0 := by
  constructor
  · rintro ⟨l,hl,rfl⟩
    clear hf hl
    funext x
    induction l with
    | nil => rfl
    | cons p l ih =>
      change incComm P p.1 p.2 x x + _ = 0
      unfold incDiag at ih
      simp only [incComm, diag, mul_comm (p.1 x x), sub_self, zero_add]
      exact ih
  intro hd
  let a := fun i : Fin P.card => incBasis P i i
  let b := fun i : Fin P.card => fun x y => if x = i then f x y else 0
  have ha (i) : IsIncElem P (a i) := by
    intro x y e
    simp [a, incBasis]
    grind [FinPoset.le_refl]
  have hb (i) : IsIncElem P (b i) := by
    intro x y e
    simp [b, hf x y e]
  have row (i x y) : incComm P (a i) (b i) x y = b i x y := by
    have d : f i i = 0 := congrFun hd i
    unfold incComm
    rw [prodEq P (ha i) (hb i), prodEq P (hb i) (ha i),
      Fintype.sum_eq_single i, Fintype.sum_eq_single i]
    · by_cases e : x = i <;> simp [a,b,incBasis,e,P.le_refl,d]
    · intro j hj
      simp [a,incBasis,hj]
    · intro j hj
      simp [a,incBasis,hj]
  have aux (s : Finset (Fin P.card)) :
      InIncCommSubgrp P (∑ i ∈ s, b i) := by
    induction s using Finset.induction_on with
    | empty => rw [Finset.sum_empty]; exact ⟨[], by simp, rfl⟩
    | @insert i s hi ih =>
      obtain ⟨l,hl,el⟩ := ih
      rw [Finset.sum_insert hi, el, show b i = incComm P (a i) (b i) from
        (funext fun x => funext (row i x)).symm]
      refine ⟨(a i,b i)::l, ?_, rfl⟩
      intro p hp
      rcases List.mem_cons.mp hp with rfl | h
      · exact ⟨ha i,hb i⟩
      exact hl p h
  have e : (∑ i, b i) = f := by funext x y; simp [Finset.sum_apply,b]
  exact e ▸ aux Finset.univ

lemma monoV {n : ℕ} (v : Fin (n+1) → Fin P.card)
    (h : ∀ i : Fin n, P.le (v i.castSucc) (v i.succ) = true)
    (i j : Fin (n+1)) (e : i.val ≤ j.val) : P.le (v i) (v j) = true := by
  obtain ⟨j,hj⟩ := j
  induction j with
  | zero =>
    have : i = ⟨0,hj⟩ := Fin.ext (by simp at e; subst i; rfl)
    rw [this, P.le_refl]
  | succ j ih =>
    by_cases t : i.val = j+1
    · rw [show i = ⟨j+1,hj⟩ from Fin.ext t, P.le_refl]
    exact P.le_trans _ _ _ (ih (by omega) (by simp at e; simp; omega)) (h ⟨j,by omega⟩)

def constC (n : ℕ) (x : Fin P.card) : CyclicChain P n :=
  ⟨fun _ => x, fun _ => P.le_refl _, P.le_refl _⟩

lemma ceq {n} (c : CyclicChain P n) (i : Fin (n+1)) : c = constC P n (c.verts i) := by
  have h (j k : Fin (n+1)) : P.le (c.verts j) (c.verts k) = true :=
    P.le_trans _ _ _ (monoV P c.verts c.step_le j (Fin.last n) (by simp; omega))
      (P.le_trans _ _ _ c.wrap_le (monoV P c.verts c.step_le 0 k (by simp)))
  have e : c.verts = fun _ => c.verts i :=
    funext fun j => P.le_antisymm _ _ (h j i) (h i j)
  exact (by cases c; unfold constC; congr 1 : c = constC P n (c.verts i))

lemma sign (n : ℕ) : altSign (n+1) = -altSign n := by
  unfold altSign
  split_ifs <;> omega

lemma alt (n : ℕ) (a : ℤ) :
    (∑ i : Fin n, altSign i.val * a) = if n % 2 = 0 then 0 else a := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, ih]
    unfold altSign
    split_ifs <;> simp <;> omega

lemma bd (n : ℕ) (a : RelHHChain P (n+1)) (x : Fin P.card) :
    relHHBdry P n a (constC P n x) =
    if n % 2 = 0 then 0 else a (constC P (n+1) x) := by
  unfold relHHBdry
  simp only [fs, constC]
  rw [← show (n+2)%2 = n%2 by omega, ← alt]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  rw [Fintype.sum_eq_single x]
  · simp only [P.le_refl, ↓reduceDIte]
    congr 1
    unfold cyclicInsert
    congr 1
    funext j
    dsimp only
    split <;> first | rfl | split <;> rfl
  intro y hy
  by_cases h : P.le x y = true
  · have k : ¬ P.le y x = true := fun t => hy (P.le_antisymm _ _ t h)
    simp [h,k]
  simp [h]

lemma cancel (m : ℕ) (F : Fin (m+1) → Fin m → ℤ)
    (h : ∀ i j : Fin m, i ≤ j → F i.castSucc j = -F j.succ i) :
    (∑ i, ∑ j, F i j) = 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_succ]
    have e (i : Fin (m+1)) : F 0 i = -F i.succ 0 := h 0 i (Fin.zero_le _)
    have t := ih (fun i j => F i.succ j.succ) (fun i j hij => h i.succ j.succ (by simpa))
    simp_rw [e]
    rw [Finset.sum_neg_distrib]
    conv =>
      lhs; rhs; arg 2; ext i
      rw [Fin.sum_univ_succ]
    rw [Finset.sum_add_distrib, t]
    ring

lemma neExt {n} {a b : NerveSimplex P n} (e : ∀ j, a.verts j = b.verts j) : a = b := by
  cases a; cases b; congr 1; exact funext e

lemma sq (n : ℕ) (f : SimpCochain P n) :
    simpCobdry P (n+1) (simpCobdry P n f) = fun _ => 0 := by
  funext s
  simp only [simpCobdry,fs,Finset.mul_sum]
  apply cancel (n+2)
  intro i j h
  have e : nerveFace P n j (nerveFace P (n+1) i.castSucc s) =
      nerveFace P n i (nerveFace P (n+1) j.succ s) := by
    apply neExt
    intro k
    simp only [nerveFace, Fin.val_castSucc, Fin.val_succ]
    split_ifs <;> first | rfl | omega
  rw [e, Fin.val_castSucc, Fin.val_succ, sign]
  ring

def readC (n) (φ : RelHHCochain P n) : SimpCochain P n :=
  fun s => φ.eval s (s.verts 0) (s.verts (Fin.last n))

def writeC (n) (f : SimpCochain P n) : RelHHCochain P n where
  eval s u v := if u = s.verts 0 ∧ v = s.verts (Fin.last n) then f s else 0
  bimod s u v h := if_neg (by change u ≠ s.verts 0 ∨ v ≠ s.verts (Fin.last n) at h; tauto)

lemma wr (n) (φ : RelHHCochain P n) : writeC P n (readC P n φ) = φ := by
  have e : (writeC P n (readC P n φ)).eval = φ.eval := by
    funext s u v
    dsimp [writeC,readC]
    split
    · obtain ⟨rfl,rfl⟩ := ‹_ ∧ _›; rfl
    · apply Eq.symm
      apply φ.bimod
      change u ≠ s.verts 0 ∨ v ≠ s.verts (Fin.last n)
      tauto
  cases φ
  unfold writeC
  congr 1

lemma rd (n) (f : SimpCochain P n) : readC P n (writeC P n f) = f := by
  funext s
  simp [readC,writeC]

def mat (x y : Fin P.card) (a : ℤ) : IncAlg P :=
  fun u v => if u = x ∧ v = y then a else 0

lemma mm (x y z : Fin P.card) (a b : ℤ) (h : P.le x y = true) (k : P.le y z = true) :
    incMul P (mat P x y a) (mat P y z b) = mat P x z (a*b) := by
  funext u v
  unfold incMul
  rw [fs,Fintype.sum_eq_single y]
  · by_cases e : u = x <;> by_cases d : v = z <;> simp [mat,e,d,h,k]
  intro j hj
  simp [mat,hj]

lemma basis (x y : Fin P.card) (h : P.le x y = true) :
    incBasis P x y = mat P x y 1 := by
  funext u v
  simp [incBasis,mat,h]

lemma we (n) (f : SimpCochain P n) (s : NerveSimplex P (n+1)) (i : Fin (n+2)) :
    (writeC P n f).eval (nerveFace P n i s) =
      mat P (if 0 < i.val then s.verts 0 else s.verts ⟨1,by omega⟩)
        (if n < i.val then s.verts ⟨n,by omega⟩ else s.verts (Fin.last (n+1)))
        (f (nerveFace P n i s)) := by rfl

set_option maxHeartbeats 800000 in
lemma compat (n) (f : SimpCochain P n) (s : NerveSimplex P (n+1)) :
    (writeC P (n+1) (simpCobdry P n f)).eval s = hhCobdryEval P n (writeC P n f) s := by
  let x := s.verts 0
  let y := s.verts ⟨1, by omega⟩
  let z := s.verts ⟨n, by omega⟩
  let w := s.verts (Fin.last (n+1))
  have a : P.le x y = true := s.step_le 0
  have b : P.le z w = true := s.step_le (Fin.last n)
  have c : P.le x z = true := monoV P s.verts s.step_le 0 ⟨n,by omega⟩ (by simp)
  have d : P.le y w = true := monoV P s.verts s.step_le ⟨1,by omega⟩ (Fin.last _) (by simp)
  funext u v
  unfold hhCobdryEval
  erw [basis P _ _ a, basis P _ _ b, we, we]
  have mid (i : Fin n) :
      (writeC P n f).eval (nerveFace P n ⟨i.val+1,by omega⟩ s) =
      mat P x w (f (nerveFace P n ⟨i.val+1,by omega⟩ s)) := by
    rw [we]
    simp [show ¬ n < i.val+1 by omega,x,w]
  simp only [mid, lt_self_iff_false, Nat.not_lt_zero, Nat.zero_lt_succ, Nat.lt_succ_self,
    ↓reduceIte]
  erw [mm P x y w _ _ a d, mm P x z w _ _ c b]
  simp only [writeC, simpCobdry,fs,mat,one_mul,mul_one]
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ]
  by_cases h : u = s.verts 0 ∧ v = s.verts (Fin.last (n+1))
  · simp only [x,w,h,↓reduceIte,Fin.val_castSucc,Fin.val_succ,Fin.val_last,Fin.val_zero]
    change 1 * _ + _ + _ = _
    rw [one_mul]
    rfl
  simp [x,w,h]

abbrev S := NerveSimplex circlePoset
abbrev C := SimpCochain circlePoset

def pt (x : Fin 4) : S 0 := ⟨fun _ => x, fun i => Fin.elim0 i⟩
def edge (x y : Fin 4) (h : circlePoset.le x y = true) : S 1 :=
  ⟨![x,y], by intro i; fin_cases i; exact h⟩

lemma point (s : S 0) : s = pt (s.verts 0) := by
  apply neExt
  intro i
  fin_cases i
  rfl

lemma line (s : S 1) : s = edge (s.verts 0) (s.verts 1) (s.step_le 0) := by
  apply neExt
  intro i
  fin_cases i <;> rfl

lemma diff (f : C 0) (s : S 1) :
    simpCobdry circlePoset 0 f s = f (pt (s.verts 1)) - f (pt (s.verts 0)) := by
  change 0 + 1 * f (nerveFace _ 0 0 s) + -1 * f (nerveFace _ 0 1 s) = _
  rw [point (nerveFace _ 0 0 s), point (nerveFace _ 0 1 s)]
  change 0 + 1 * f (pt (s.verts 1)) + -1 * f (pt (s.verts 0)) = _
  ring

lemma loops (f : C 1) (h : simpCobdry circlePoset 1 f = fun _ => 0) (x : Fin 4) :
    f (edge x x (circlePoset.le_refl x)) = 0 := by
  let s : S 2 := ⟨fun _ => x, fun _ => circlePoset.le_refl x⟩
  have t := congrFun h s
  change 0 + 1 * f (nerveFace _ 1 0 s) + -1 * f (nerveFace _ 1 1 s) +
    1 * f (nerveFace _ 1 2 s) = 0 at t
  have e (i : Fin 3) : nerveFace _ 1 i s = edge x x (circlePoset.le_refl x) := by
    apply neExt
    intro j
    fin_cases i <;> fin_cases j <;> rfl
  simp only [e] at t
  omega

def wind (f : C 1) : ℤ :=
  f (edge 0 2 (by decide)) - f (edge 1 2 (by decide)) +
  f (edge 1 3 (by decide)) - f (edge 0 3 (by decide))

lemma wd (f : C 0) : wind (simpCobdry circlePoset 0 f) = 0 := by
  simp [wind,diff,edge]

lemma genW (k : ℤ) :
    ∃ f : C 1, simpCobdry circlePoset 1 f = (fun _ => 0) ∧ wind f = k := by
  refine ⟨fun s => if (s.verts 0).val = 0 ∧ (s.verts 1).val = 2 then k else 0, ?_, ?_⟩
  · funext s
    let x : Fin 4 := s.verts 0
    let y : Fin 4 := s.verts 1
    let z : Fin 4 := s.verts 2
    have a : circlePoset.le x y = true := s.step_le 0
    have b : circlePoset.le y z = true := s.step_le 1
    simp only [circlePoset,decide_eq_true_eq] at a b
    change 0 + 1 * (if y.val = 0 ∧ z.val = 2 then k else 0) +
      -1 * (if x.val = 0 ∧ z.val = 2 then k else 0) + 1 * (if x.val = 0 ∧ y.val = 2 then k else 0) = 0
    split_ifs <;> omega
  simp [wind,edge]

lemma exactW (f : C 1) (h : simpCobdry circlePoset 1 f = fun _ => 0)
    (t : wind f = 0) : ∃ g : C 0, simpCobdry circlePoset 0 g = f := by
  let a := f (edge 0 2 (by decide))
  let b := f (edge 1 2 (by decide))
  let c := f (edge 0 3 (by decide))
  let g : C 0 := fun s => ![(0 : ℤ),a-b,a,c] (s.verts 0)
  refine ⟨g, ?_⟩
  funext s
  rw [diff,line s]
  suffices ∀ x y : Fin 4, ∀ e : circlePoset.le x y = true,
      g (pt y) - g (pt x) = f (edge x y e) from this _ _ _
  intro x y e
  by_cases q : x = y
  · subst y; rw [loops f h,sub_self]
  unfold wind at t
  fin_cases x <;> fin_cases y <;> first | contradiction | (exfalso; revert e; decide) |
    (simp [g,pt,a,b,c] <;> omega)

lemma connected (f : C 0) (h : simpCobdry circlePoset 0 f = fun _ => 0) :
    ∃ c : ℤ, ∀ s, f s = c := by
  have t (x y : Fin 4) (e : circlePoset.le x y = true) : f (pt y) = f (pt x) := by
    have d := congrFun h (edge x y e)
    rw [diff] at d
    exact sub_eq_zero.mp d
  refine ⟨f (pt 0), fun s => ?_⟩
  rw [point s]
  suffices ∀ x : Fin 4, f (pt x) = f (pt 0) from this _
  intro x
  fin_cases x
  · rfl
  · exact (t 1 2 (by decide)).symm.trans (t 0 2 (by decide))
  · exact t 0 2 (by decide)
  exact t 0 3 (by decide)

variable (G : FinGrp)
abbrev R (G : FinGrp) := OMA.S_mo_164197.IsConj G

lemma reflR (x) : R G x x := by
  refine ⟨G.one, ?_⟩
  have t := G.inv_mul G.one
  rw [G.mul_one] at t
  rw [t,G.one_mul,G.mul_one]

lemma transR {x y z} (a : R G x y) (b : R G y z) : R G x z := by
  obtain ⟨i,rfl⟩ := a
  obtain ⟨j,rfl⟩ := b
  have t : G.inv (G.mul j i) = G.mul (G.inv i) (G.inv j) := by
    have e : G.mul (G.mul j i) (G.mul (G.inv i) (G.inv j)) = G.one := by
      rw [← G.mul_assoc, G.mul_assoc j, G.mul_inv,G.mul_one,G.mul_inv]
    calc
      _ = G.mul (G.inv (G.mul j i)) G.one := (G.mul_one _).symm
      _ = _ := by rw [← e, ← G.mul_assoc,G.inv_mul,G.one_mul]
  exact ⟨G.mul j i, by simp only [t,G.mul_assoc]⟩

lemma swapR (x y) : R G (G.mul x y) (G.mul y x) :=
  ⟨y, by rw [G.mul_assoc, G.mul_assoc, G.mul_inv,G.mul_one]⟩

lemma symR {x y} (a : R G x y) : R G y x := by
  obtain ⟨i,rfl⟩ := a
  have t := swapR G (G.mul i x) (G.inv i)
  rwa [← G.mul_assoc (G.inv i),G.inv_mul,G.one_mul] at t

lemma sameR {x y} (a : R G x y) : R G x = R G y :=
  funext fun _ => propext ⟨transR G (symR G a),transR G a⟩

open Classical in
lemma traceEq (a : GrpAlg G) (x) :
    conjClassSum G a x = ∑ y, if R G x y then a y else 0 := by
  unfold conjClassSum
  rw [fs]
  apply Finset.sum_congr rfl
  intro y _
  simp [R,OMA.S_mo_164197.IsConj,List.any_eq_true]
  split <;> simp_all

def delta (x : Fin G.card) (a : ℤ) : GrpAlg G := fun y => if y = x then a else 0

lemma expandG (a b : GrpAlg G) (x) :
    grpMul G a b x = ∑ i, ∑ j, delta G (G.mul i j) (a i*b j) x := by
  unfold grpMul
  rw [fs]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fintype.sum_eq_single (G.mul (G.inv i) x)]
  · simp [delta,← G.mul_assoc,G.mul_inv,G.one_mul]
  intro j hj
  apply if_neg
  rintro rfl
  simp [← G.mul_assoc,G.inv_mul,G.one_mul] at hj

open Classical in
lemma traceMul (a b : GrpAlg G) (x) :
    conjClassSum G (grpMul G a b) x =
      ∑ i, ∑ j, if R G x (G.mul i j) then a i*b j else 0 := by
  rw [traceEq]
  simp only [expandG, Finset.ite_sum_zero]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Fintype.sum_eq_single (G.mul i j)]
  · simp [delta]
  intro y hy
  simp [delta,hy]

lemma zeroTrace (a : GrpAlg G) (h : InGrpCommSubgrp G a) (x) : conjClassSum G a x = 0 := by
  classical
  obtain ⟨l,rfl⟩ := h
  induction l with
  | nil => simp [traceEq,grpListSum,grpZero]
  | cons p l ih =>
    have e : conjClassSum G (grpMul G p.1 p.2) x = conjClassSum G (grpMul G p.2 p.1) x := by
      rw [traceMul,traceMul,Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      have t : R G x (G.mul j i) ↔ R G x (G.mul i j) :=
        ⟨fun h => transR G h (swapR G j i), fun h => transR G h (swapR G i j)⟩
      simp only [t,mul_comm (p.1 j)]
    simp only [traceEq] at e ih ⊢
    have sub (y) (u v : ℤ) : (if R G x y then u-v else 0) =
        (if R G x y then u else 0) - (if R G x y then v else 0) := by split <;> simp
    simp only [List.map_cons,grpListSum,grpAdd,grpComm,ite_add_zero,sub,
      Finset.sum_add_distrib,Finset.sum_sub_distrib,e,ih,sub_self,add_zero]

lemma dd (x y : Fin G.card) (a b : ℤ) :
    grpMul G (delta G x a) (delta G y b) = delta G (G.mul x y) (a*b) := by
  funext z
  rw [expandG,Fintype.sum_eq_single x,Fintype.sum_eq_single y]
  · simp [delta]
  · intro j hj; simp [delta,hj]
  intro i hi; simp [delta,hi]

lemma transfer (x y : Fin G.card) (a : ℤ) (h : R G x y) :
    ∃ p : GrpAlg G × GrpAlg G, grpComm G p.1 p.2 = delta G x a - delta G y a := by
  obtain ⟨k,rfl⟩ := h
  refine ⟨(delta G (G.mul x (G.inv k)) a, delta G k 1), ?_⟩
  funext z
  simp only [grpComm,dd,Pi.sub_apply,G.mul_assoc,G.inv_mul,G.mul_one,one_mul,mul_one]

lemma fromTrace (a : GrpAlg G) (h : ∀ x, conjClassSum G a x = 0) : InGrpCommSubgrp G a := by
  classical
  let pick := fun (p : Fin G.card → Prop) (h : ∃ i, p i) => Classical.choose h
  let r := fun x => pick (R G x) ⟨x,reflR G x⟩
  have hr (x) : R G x (r x) := Classical.choose_spec (show ∃ i, R G x i from ⟨x,reflR G x⟩)
  have eq (x y) (e : R G x y) : r x = r y := by
    unfold r
    congr 1
    exact sameR G e
  have vanish : (∑ i, delta G (r i) (a i)) = 0 := by
    funext x
    simp only [Finset.sum_apply,Pi.zero_apply,delta]
    by_cases t : r x = x
    · apply Eq.trans _ (h x)
      rw [traceEq]
      apply Finset.sum_congr rfl
      intro i _
      have u : x = r i ↔ R G x i := by
        constructor
        · intro e; rw [e]; exact symR G (hr i)
        intro e; exact t.symm.trans (eq x i e)
      simp [u]
    apply Finset.sum_eq_zero
    intro i _
    exact if_neg (by rintro rfl; exact t (eq _ _ (symR G (hr i))))
  let b := fun i => delta G i (a i) - delta G (r i) (a i)
  have aux (s : Finset (Fin G.card)) : InGrpCommSubgrp G (∑ i ∈ s, b i) := by
    induction s using Finset.induction_on with
    | empty => rw [Finset.sum_empty]; exact ⟨[],rfl⟩
    | @insert i s hi ih =>
      obtain ⟨l,hl⟩ := ih
      obtain ⟨p,hp⟩ := transfer G i (r i) (a i) (hr i)
      rw [Finset.sum_insert hi,hl,show b i = _ from hp.symm]
      exact ⟨p::l,rfl⟩
  have e : (∑ i, b i) = a := by
    unfold b
    rw [Finset.sum_sub_distrib,vanish,sub_zero]
    funext x
    simp [Finset.sum_apply,delta]
  exact e ▸ aux Finset.univ

lemma zzero (z : Fin z2Grp.card → Fin z2Grp.card → ℤ) :
    grpHHBdry0 z2Grp z = fun _ => 0 := by
  funext x
  change Fin 2 at x
  fin_cases x
  · change 0 + (z (0 : Fin 2) (0 : Fin 2) - z (0 : Fin 2) (0 : Fin 2)) +
      (z (1 : Fin 2) (1 : Fin 2) - z (1 : Fin 2) (1 : Fin 2)) = 0
    ring
  change 0 + (z (0 : Fin 2) (1 : Fin 2) - z (1 : Fin 2) (0 : Fin 2)) +
    (z (1 : Fin 2) (0 : Fin 2) - z (0 : Fin 2) (1 : Fin 2)) = 0
  ring

lemma znon (b : Fin z2Grp.card → Fin z2Grp.card → Fin z2Grp.card → ℤ) :
    grpHHBdry1 z2Grp b ≠ fun _ _ => 1 := by
  intro e
  have t := congrFun (congrFun e (0 : Fin 2)) (1 : Fin 2)
  change Fin 2 → Fin 2 → Fin 2 → ℤ at b
  change 0 + b 0 0 1 + b 1 1 1 - (0 + b 0 0 1 + b 0 1 0) +
    (0 + b 0 1 0 + b 1 1 1) = 1 at t
  omega

end HH
open HH

set_option maxHeartbeats 1500000 in
theorem OMA.solution : type_of% @OMA.S_mo_164197.main := by
  refine ⟨?_, ?_, ?_, ⟨?_, ?_⟩, ?_, fun _ => zzero _, ⟨_,zzero _,znon⟩⟩
  · intro P
    refine ⟨unitOk P, fun f g _ _ => closed P f g, ?_, ?_, ic P, ?_⟩
    · intro f hf
      constructor
      · funext x z
        rw [prodEq P (unitOk P) hf]
        simp [incOne]
      funext x z
      rw [prodEq P hf (unitOk P)]
      simp [incOne]
    · intro f g h hf hg hh
      funext x z
      rw [prodEq P (closed P f g) hh,prodEq P hf (closed P g h)]
      simp only [prodEq P hf hg,prodEq P hg hh,Finset.sum_mul,Finset.mul_sum,mul_assoc]
      rw [Finset.sum_comm]
    intro d
    refine ⟨fun x y => if x = y then d x else 0, ?_, by funext x; simp [incDiag]⟩
    intro x y h
    exact if_neg (by rintro rfl; simp [P.le_refl] at h)
  · intro P
    refine ⟨?_, ?_, ?_⟩
    · intro n a
      funext c
      rw [ceq P c 0,bd,bd]
      split_ifs <;> first | rfl | omega
    · intro a
      funext c
      rw [ceq P c 0,bd]
      rfl
    intro n a h
    refine ⟨fun c => a (constC P (n+1) (c.verts 0)), ?_⟩
    funext c
    have t := congrFun h (constC P n (c.verts 0))
    rw [bd] at t
    rw [ceq P c 0,bd]
    dsimp only [constC] at t ⊢
    split_ifs at t ⊢ <;> first | rfl | exact t.symm | omega
  · intro P
    refine ⟨readC P,writeC P,fun n φ => writeC P _ (simpCobdry P n (readC P n φ)),
      ?_,wr P,rd P,fun _ _ => rd P _ _,sq P,?_⟩
    · intro n φ s
      exact (compat P n (readC P n φ) s).trans (by rw [wr])
    intro n φ
    simp only [rd,sq]
    funext s u v
    simp [writeC,incZero]
  · intro f
    refine ⟨connected f, ?_⟩
    rintro ⟨k,h⟩
    funext s
    rw [diff,h,h,sub_self]
  · refine ⟨wind, ?_,wd,genW,?_⟩
    · intro f g
      unfold wind
      ring
    intro f h
    refine ⟨exactW f h, ?_⟩
    rintro ⟨g,rfl⟩
    exact wd g
  intro G
  constructor
  · intro a g h e
    rw [traceEq,traceEq]
    apply Finset.sum_congr rfl
    intro i _
    have t : R G g i ↔ R G h i := by rw [sameR G e]
    split <;> split <;> first | rfl | tauto
  intro a
  exact ⟨zeroTrace G a,fromTrace G a⟩
