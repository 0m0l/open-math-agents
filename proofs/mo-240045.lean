import OMAStatements.S_mo_240045
import Mathlib

open OMA.S_mo_240045 Finset Equiv
open Function (update)
namespace Cub
variable {k E : Type*} [CommRing k] [Ring E] [Algebra k E] {n : ℕ}

variable {P M : Fin n → E → Prop} {t : E → k} {e : Fin n → E}
variable {J : E → Prop} {a b : E}

lemma subI (d : IsTwoSidedIdeal J) (u : J a) (v : J b) : J (a-b) := by
  rw [sub_eq_add_neg]
  exact d.1 _ _ u (d.2.1 _ v)

lemma bracket (d : IsTwoSidedIdeal J) (u : J a) (x : E) : J (comm a x) :=
  subI d (d.2.2.1 _ _ u) (d.2.2.2 _ _ u)

def Good (P M : Fin n → E → Prop) (A : Fin n → E) :=
  ∀ i, P i (A i) ∧ M i (A i)

variable (d : IsCubicDecomp P M) (l : IsTraceMap P M t)
include d in
lemma good (s : IsSplitting P M e) (f : Fin n → E) :
    Good P M (fun i => comm (e i) (f i)) := by
  intro i
  refine ⟨bracket (d i).1 (s i).1 _, ?_⟩
  have h := (d i).2.2.1 _ (bracket (d i).2 (s i).2 (f i))
  rwa [show -comm (1-e i) (f i) = comm (e i) (f i) by unfold OMA.S_mo_240045.comm; noncomm_ring] at h

def prodA (A : Fin n → E) := ((List.finRange n).map A).prod

lemma splitA (A : Fin n → E) (i : Fin n) :
    ∃ x y : E, ∀ z, prodA (update A i z) = x * z * y := by
  obtain ⟨u,v,h⟩ := List.append_of_mem (List.mem_finRange i)
  have hn := List.nodup_finRange n
  rw [h, List.nodup_append, List.nodup_cons] at hn
  refine ⟨(u.map A).prod, (v.map A).prod, fun z => ?_⟩
  have aux (w : List (Fin n)) (hw : i ∉ w) : w.map (update A i z) = w.map A :=
    List.map_congr_left fun j hj => Function.update_of_ne (by rintro rfl; contradiction) _ _
  simp [prodA,h,aux u (fun hi => hn.2.2 i hi i (by simp) rfl),aux v hn.2.1.1,mul_assoc]

include d in
lemma memA {A : Fin n → E} (h : Good P M A) (x : E) : ETr P M (x * prodA A) := by
  intro i
  obtain ⟨u,v,q⟩ := splitA A i
  specialize q (A i)
  rw [Function.update_eq_self] at q
  rw [q]
  exact ⟨(d i).1.2.2.2 _ _ ((d i).1.2.2.1 _ _ ((d i).1.2.2.2 _ _ (h i).1)),
    (d i).2.2.2.2 _ _ ((d i).2.2.2.1 _ _ ((d i).2.2.2.2 _ _ (h i).2))⟩

lemma ordered (e f : Fin n → E) (σ : Perm (Fin n)) (x : E) :
    orderedCommProd e f σ x = x * prodA (fun i => comm (e i) (f (σ i))) := by
  unfold orderedCommProd prodA
  induction List.finRange n generalizing x with
  | nil => simp
  | cons i w ih => simp [ih,mul_assoc]

lemma telesc (A : Fin n → E) (X : ℕ → E) :
    ∑ i, prodA (update A i (A i * X (i.val+1) - X i.val * A i)) =
    prodA A * X n - X 0 * prodA A := by
  induction n generalizing X with
  | zero => simp [prodA]
  | succ n ih =>
    have step (B : Fin (n+1) → E) : prodA B = B 0 * prodA (fun j => B j.succ) := by
      simp [prodA, List.finRange_succ, Function.comp_def]
    rw [Fin.sum_univ_succ, step, step A]
    have up (i : Fin n) (y : E) :
        prodA (update A i.succ y) = A 0 * prodA (update (fun j => A j.succ) i y) := by
      rw [step, Function.update_of_ne (Ne.symm (Fin.succ_ne_zero i))]
      congr 2
      funext j
      simp [Function.update_apply]
    simp only [up, Function.update_self, Function.update_of_ne (Fin.succ_ne_zero _),
      Fin.val_zero, Fin.val_succ, ← Finset.mul_sum]
    have q := ih (fun i => A i.succ) (fun j => X (j+1))
    rw [q]
    noncomm_ring


include d in
lemma stable (h : ETr P M a) (x : E) : ETr P M (a*x) ∧ ETr P M (x*a) :=
  ⟨fun i => ⟨(d i).1.2.2.1 _ _ (h i).1,(d i).2.2.2.1 _ _ (h i).2⟩,
   fun i => ⟨(d i).1.2.2.2 _ _ (h i).1,(d i).2.2.2.2 _ _ (h i).2⟩⟩

include d l in
lemma minus (u : ETr P M a) (v : ETr P M b) : t (a-b) = t a - t b := by
  have w : ETr P M (a-b) := fun i =>
    ⟨subI (d i).1 (u i).1 (v i).1,subI (d i).2 (u i).2 (v i).2⟩
  have q := l.1 _ _ w v
  rw [sub_add_cancel] at q
  exact eq_sub_of_add_eq q.symm

include d l in
lemma cyclic (u : ETr P M (a*b)) (v : ETr P M (b*a)) : t (a*b) = t (b*a) :=
  sub_eq_zero.mp ((minus d l u v).symm.trans (l.2.2 _ _ u v))

include d l in
lemma transport {A : Fin n → E} (h : Good P M A) (x : E) (X : ℕ → E) :
    ∑ i, t (x * prodA (update A i (A i * X (i.val+1) - X i.val * A i))) =
      t (X n * x * prodA A) - t (x * X 0 * prodA A) := by
  let B := fun i : Fin n => x * prodA (update A i (A i * X (i.val+1) - X i.val * A i))
  have hb (i) : ETr P M (B i) := by
    apply memA d
    intro j
    by_cases w : j = i
    · subst j
      rw [Function.update_self]
      exact ⟨subI (d i).1 ((d i).1.2.2.1 _ _ (h i).1) ((d i).1.2.2.2 _ _ (h i).1),
        subI (d i).2 ((d i).2.2.2.1 _ _ (h i).2) ((d i).2.2.2.2 _ _ (h i).2)⟩
    rw [Function.update_of_ne w]
    exact h j
  have z : ETr P M 0 := by simpa using memA d h 0
  have sm (s : Finset (Fin n)) :
      ETr P M (∑ i ∈ s, B i) ∧ t (∑ i ∈ s, B i) = ∑ i ∈ s, t (B i) := by
    induction s using Finset.induction_on with
    | empty => simp [z,show t 0 = 0 by simpa using l.2.1 0 0 z]
    | @insert i s hi ih =>
      rw [sum_insert hi,sum_insert hi,l.1 _ _ (hb i) ih.1, ih.2]
      exact ⟨fun j => ⟨(d j).1.1 _ _ (hb i j).1 (ih.1 j).1,
        (d j).2.1 _ _ (hb i j).2 (ih.1 j).2⟩,rfl⟩
  rw [← (sm univ).2]
  unfold B
  rw [← mul_sum,telesc,mul_sub,← mul_assoc,← mul_assoc]
  obtain ⟨u,v⟩ := stable d (memA d h x) (X n)
  rw [minus d l u (memA d h _), cyclic d l u v,← mul_assoc]

def wt (k : Type*) [CommRing k] (σ : Perm (Fin n)) : k := ((Perm.sign σ : ℤ) : k)

lemma negwt (σ : Perm (Fin n)) {i j : Fin n} (h : i ≠ j) :
    wt k (σ * swap i j) = -wt k σ := by
  simp [wt,Perm.sign_swap h]

lemma cancel (F : Perm (Fin n) → k) {i j : Fin n} (h : i ≠ j)
    (q : ∀ σ, F (σ * swap i j) = - F σ) : ∑ σ, F σ = 0 := by
  refine sum_involution (fun σ _ => σ * swap i j) ?_ ?_ (by simp) (by simp)
  · intro σ _
    rw [q,add_neg_cancel]
  · intro σ _ _ eq
    have := congrArg (fun τ : Perm (Fin n) => τ i) eq
    simp [h.symm] at this

def term (t : E → k) (x : E) (A : Fin n → E) (i : Fin n) (y : E) :=
  t (x * prodA (update A i (comm (A i) y)))

omit [Algebra k E] in
lemma vanish (t : E → k) (x : E) (A : Perm (Fin n) → Fin n → E)
    (w : Perm (Fin n) → k) (f : Fin n → E) {i j : Fin n} (h : i ≠ j)
    (hw : ∀ σ, w (σ * swap i j) = -w σ)
    (ha : ∀ σ p, p ≠ i → A (σ * swap i j) p = A σ p)
    (hc : ∀ σ, comm (A (σ * swap i j) i) (f (σ i)) = comm (A σ i) (f (σ j))) :
    ∑ σ, w σ * term t x (A σ) i (f (σ j)) = 0 := by
  apply cancel _ h
  intro σ
  rw [hw,neg_mul]
  simp only [term,Perm.mul_apply,swap_apply_right,hc]
  congr 5
  funext p
  by_cases hp : p = i
  · subst p; simp
  simp [hp,ha σ p hp]

lemma jac (a b c : E) (h : b*c = c*b) : comm (comm a b) c = comm (comm a c) b := by
  unfold OMA.S_mo_240045.comm
  noncomm_ring [h,show b*(c*a) = c*(b*a) by rw [← mul_assoc,h,mul_assoc]]

include d l in
lemma total (x : E) (A : Perm (Fin n) → Fin n → E)
    (w : Perm (Fin n) → k) (f : Fin n → E) (j : Fin n)
    (ha : ∀ σ, Good P M (A σ)) (hx : ∀ i, f i * x = x * f i) :
    ∑ i, ∑ σ, w σ * term t x (A σ) i (f (σ j)) = 0 := by
  rw [sum_comm]
  apply sum_eq_zero
  intro σ _
  rw [← mul_sum]
  have q := transport d l (ha σ) x (fun _ => f (σ j))
  rw [hx,sub_self] at q
  exact (congrArg (w σ * ·) q).trans (mul_zero _)

def D (e f : Fin n → E) (σ : Perm (Fin n)) (i : Fin n) := comm (e i) (f (σ i))

lemma updD (e f : Fin n → E) (σ : Perm (Fin n)) (i : Fin n) (y : E) :
    D e (update f (σ i) y) σ = update (D e f σ) i (comm (e i) y) := by
  funext j
  by_cases h : j = i <;> simp [D,h]

omit [Algebra k E] in
lemma res (e f : Fin n → E) (t : E → k) (x : E) :
    tateBeilinsonRes e t x f = ∑ σ, wt k σ * t (x * prodA (D e f σ)) := by
  simp only [tateBeilinsonRes,ordered,wt]
  rfl

include d l in
lemma independent (x : E) (f : Fin n → E) (hx : ∀ i, f i * x = x * f i)
    (hf : ∀ i j, f i * f j = f j * f i)
    {b : Fin n → E} (s : IsSplitting P M e) (u : IsSplitting P M b) :
    tateBeilinsonRes e t x f = tateBeilinsonRes b t x f := by
  suffices step : ∀ (v : Fin n → E), IsSplitting P M v → ∀ j,
      tateBeilinsonRes v t x f = tateBeilinsonRes (update v j (b j)) t x f by
    have aux (S : Finset (Fin n)) :
        tateBeilinsonRes e t x f = tateBeilinsonRes (fun i => if i ∈ S then b i else e i) t x f := by
      induction S using Finset.induction_on with
      | empty => simp
      | @insert j S hj ih =>
        rw [ih,step _ (by intro i; dsimp only; split; exact u i; exact s i) j]
        congr 1
        funext i
        by_cases h : i = j <;> simp [h]
    simpa using aux univ
  intro v sv j
  let A := fun σ => update (D v f σ) j (v j - b j)
  have ha (σ) : Good P M (A σ) := by
    intro i
    by_cases h : i = j
    · subst i
      simp only [A,Function.update_self]
      exact ⟨subI (d j).1 (sv j).1 (u j).1, by
        convert subI (d j).2 (u j).2 (sv j).2 using 1
        abel⟩
    simp only [A,Function.update_of_ne h]
    exact good d sv (fun p => f (σ p)) i
  have q := total d l x A (wt k) f j ha hx
  rw [sum_eq_single j] at q
  · rw [res,res,← sub_eq_zero,← sum_sub_distrib,← q]
    apply sum_congr rfl
    intro σ _
    rw [← mul_sub]
    congr 1
    obtain ⟨a,c,h⟩ := splitA (D v f σ) j
    have hh := h (D v f σ j)
    rw [Function.update_eq_self] at hh
    have eq : D (update v j (b j)) f σ = update (D v f σ) j (comm (b j) (f (σ j))) := by
      funext i
      by_cases w : i = j <;> simp [D,w]
    rw [← minus d l (a := x * prodA (D v f σ)) (b := x * prodA (D (update v j (b j)) f σ)) (memA d (good d sv (fun i => f (σ i))) x)
      (memA d (good d (e := update v j (b j)) (by
        intro i; by_cases w : i = j
        · subst i; simp; exact u j
        · rw [Function.update_of_ne w]; exact sv i) (fun i => f (σ i))) x)]
    simp only [term,A,Function.update_self,Function.update_idem,eq,hh,h]
    unfold D OMA.S_mo_240045.comm
    congr 1
    noncomm_ring
  · intro i _ ne
    apply vanish t x A (wt k) f ne (fun σ => negwt σ ne)
    · intro σ p hp
      by_cases w : p = j
      · simp [A,w]
      simp [A,w,D,swap_apply_of_ne_of_ne hp w]
    · intro σ
      simp only [A,Function.update_of_ne ne,D,Perm.mul_apply,swap_apply_left]
      exact jac _ _ _ (hf _ _)
  · simp

def W (k : Type*) [CommRing k] (r i : Fin n) (σ : Perm (Fin n)) :=
  if σ i = r then wt k σ else 0

def err (e f : Fin n → E) (t : E → k) (x g h : E) (r i j : Fin n) :=
  ∑ σ, W k r i σ * term t x (D e (update f r g) σ) j h

omit [Algebra k E] [CommRing k] in
lemma changeTerm (t : E → k) (x : E) (A B : Fin n → E) (i : Fin n) (y z : E)
    (ho : ∀ p, p ≠ i → A p = B p) (hc : comm (A i) y = comm (B i) z) :
    term t x A i y = term t x B i z := by
  unfold term
  rw [hc]
  congr 3
  funext p
  by_cases hp : p = i
  · subst p; simp
  simp [hp,ho p hp]

include d l in
lemma pair (s : IsSplitting P M e) (x g h : E) (f : Fin n → E)
    (hx : ∀ i, f i * x = x * f i) (hf : ∀ i j, f i * f j = f j * f i)
    (hg : ∀ i, f i * g = g * f i) (hh : ∀ i, f i * h = h * f i)
    (r i j : Fin n) (ne : i ≠ j) :
    err e f t x g h r i j = err e f t x h g r j i := by
  let A := fun σ : Perm (Fin n) => D e (fun p =>
    if p = σ i then g else if p = σ j then h else f p) σ
  have ha (σ) : Good P M (A σ) :=
    good d s (fun p => if σ p = σ i then g else if σ p = σ j then h else f (σ p))
  let F := fun p => ∑ σ, W k r i σ * term t x (A σ) p (f (σ j))
  have q : ∑ p, F p = 0 := total d l x A (W k r i) f j ha hx
  have zero (p) (pi : p ≠ i) (pj : p ≠ j) : F p = 0 := by
    apply vanish t x A (W k r i) f pj
    · intro σ
      unfold W
      rw [negwt σ pj,Perm.mul_apply,swap_apply_of_ne_of_ne pi.symm ne]
      split <;> simp
    · intro σ z zp
      by_cases zi : z = i
      · simp [A,D,zi]
      by_cases zj : z = j
      · simp [A,D,zj,ne.symm,swap_apply_of_ne_of_ne pi.symm ne,pi]
      simp [A,D,zi,zj,zp,swap_apply_of_ne_of_ne zp zj,swap_apply_of_ne_of_ne pi.symm ne]
    · intro σ
      simp [A,D,pi,pj,swap_apply_of_ne_of_ne pi.symm ne,ne.symm,pj.symm]
      exact jac _ _ _ (hf _ _)
  have both : F i + F j = 0 := by
    rw [← sum_pair ne]
    exact (sum_subset (subset_univ _) (fun p _ hp => zero p (by aesop) (by aesop))).trans q
  have first : err e f t x g h r i j = F j := by
    apply sum_congr rfl
    intro σ _
    by_cases w : σ i = r
    · subst r
      congr 1
      apply changeTerm
      · intro p hp
        by_cases u : p = i <;> simp [A,D,hp,u]
      · simp [A,D,ne.symm]
        exact jac _ _ _ (hh _)
    simp [W,w]
  have second : err e f t x h g r j i = -F i := by
    unfold err F
    rw [← sum_neg_distrib]
    apply Fintype.sum_equiv (Equiv.mulRight (swap i j))
    intro σ
    change W k r j σ * _ = -(W k r i (σ * swap i j) * _)
    simp only [W,negwt σ ne,Perm.mul_apply,swap_apply_left]
    by_cases w : σ j = r
    · subst r
      simp only [if_true,neg_mul,neg_neg]
      congr 1
      apply changeTerm
      · intro p hp
        by_cases u : p = j
        · simp [A,D,u,ne]
        simp [A,D,hp,u,swap_apply_of_ne_of_ne hp u]
      · simp [A,D,ne]
        exact jac _ _ _ (hg _)
    simp [w]
  rw [first,second]
  exact eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact both)

include d l in
lemma cut {A : Fin n → E} (ha : Good P M A) (x y : E) (i : Fin n) (hy : y*x=x*y) :
    t (x * prodA (update A i (y * A i))) =
      t (x*y*prodA A) + (∑ j, if j < i then term t x A j y else 0) ∧
    t (x * prodA (update A i (A i * y))) =
      t (x*y*prodA A) - ∑ j, if i < j then term t x A j y else 0 := by
  have z : ETr P M 0 := by simpa using memA d ha 0
  have tz : t 0 = 0 := by simpa using l.2.1 0 0 z
  have zz (j : Fin n) : t (x * prodA (update A j 0)) = 0 := by
    obtain ⟨a,b,q⟩ := splitA A j
    simp [q,tz]
  have neg : t (x * prodA (update A i (-(y*A i)))) =
      -t (x * prodA (update A i (y*A i))) := by
    have m : Good P M (update A i (y*A i)) := by
      intro j
      by_cases w : j = i
      · subst j; rw [Function.update_self]
        exact ⟨(d i).1.2.2.2 _ _ (ha i).1,(d i).2.2.2.2 _ _ (ha i).2⟩
      rw [Function.update_of_ne w]; exact ha j
    have q := l.2.1 (-1) _ (memA d m x)
    obtain ⟨a,b,p⟩ := splitA A i
    simpa [p] using q
  constructor
  · have q := transport d l ha x (fun p => if p ≤ i.val then y else 0)
    simp only [if_neg (not_le.mpr i.isLt),if_pos (Nat.zero_le _),zero_mul,tz,zero_sub] at q
    suffices w : (∑ j, if j < i then term t x A j y else 0) +
        (∑ j : Fin n, if j = i then -t (x * prodA (update A i (y*A i))) else 0) =
        -t (x*y*prodA A) by
      rw [sum_ite_eq' _ i, if_pos (mem_univ _)] at w
      rw [← sub_eq_add_neg, sub_eq_iff_eq_add,neg_add_eq_sub] at w
      exact (eq_sub_iff_add_eq'.mp w).symm
    rw [← q,← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    rcases lt_trichotomy j i with h|h|h
    · simp [h,h.ne,show j.val+1 ≤ i.val by omega,show j.val ≤ i.val by omega,term,OMA.S_mo_240045.comm]
    · subst j; simp [neg]
    · simp [h.not_gt,h.ne',show ¬ j.val+1 ≤ i.val by omega,show ¬ j.val ≤ i.val by omega,zz]
  · have q := transport d l ha x (fun p => if i.val < p then y else 0)
    simp only [if_pos i.isLt,if_neg (Nat.not_lt_zero _),mul_zero,zero_mul,tz,sub_zero,hy] at q
    suffices w : (∑ j, if i < j then term t x A j y else 0) +
        (∑ j : Fin n, if j = i then t (x * prodA (update A i (A i*y))) else 0) =
        t (x*y*prodA A) by
      simp only [sum_ite_eq',mem_univ,if_true] at w
      exact eq_sub_of_add_eq' w
    rw [← q,← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    rcases lt_trichotomy j i with h|h|h
    · simp [h.not_gt,h.ne,show ¬ i.val < j.val+1 by omega,show ¬ i.val < j.val by omega,zz]
    · subst j; simp
    · simp [h,h.ne',show i.val < j.val+1 by omega,show i.val < j.val by omega,term,OMA.S_mo_240045.comm]

include d l in
lemma leib (s : IsSplitting P M e) (x g h : E) (f : Fin n → E)
    (hx : ∀ i, f i * x = x * f i) (hf : ∀ i j, f i * f j = f j * f i)
    (hg : ∀ i, f i * g = g * f i) (hh : ∀ i, f i * h = h * f i)
    (gx : g*x=x*g) (hx' : h*x=x*h) (r : Fin n) :
    tateBeilinsonRes e t x (update f r (g*h)) =
      tateBeilinsonRes e t (x*g) (update f r h) + tateBeilinsonRes e t (x*h) (update f r g) := by
  let B := fun y => D e (update f r y)
  have ok (y σ) : Good P M (B y σ) := good d s (fun p => update f r y (σ p))
  have raw (σ : Perm (Fin n)) (i) (w : σ i = r) :
      t (x * prodA (B (g*h) σ)) - (t (x*g*prodA (B h σ)) + t (x*h*prodA (B g σ))) =
      (∑ j, if j < i then term t x (B h σ) j g else 0) -
      (∑ j, if i < j then term t x (B g σ) j h else 0) := by
    have left := (cut d l (ok h σ) x g i gx).1
    have right := (cut d l (ok g σ) x h i hx').2
    have m (y z : E) : Good P M (update (B y σ) i (z * B y σ i)) ∧
        Good P M (update (B y σ) i (B y σ i * z)) := by
      constructor <;> intro j <;> by_cases hj : j = i
      · subst j; rw [Function.update_self]
        exact ⟨(d i).1.2.2.2 _ _ (ok y σ i).1,(d i).2.2.2.2 _ _ (ok y σ i).2⟩
      · rw [Function.update_of_ne hj]; exact ok y σ j
      · subst j; rw [Function.update_self]
        exact ⟨(d i).1.2.2.1 _ _ (ok y σ i).1,(d i).2.2.2.1 _ _ (ok y σ i).2⟩
      · rw [Function.update_of_ne hj]; exact ok y σ j
    have eq : x * prodA (B (g*h) σ) =
        x * prodA (update (B h σ) i (g * B h σ i)) +
        x * prodA (update (B g σ) i (B g σ i * h)) := by
      obtain ⟨a,b,q⟩ := splitA (D e f σ) i
      simp only [B,← w,updD,Function.update_self,Function.update_idem,q]
      unfold OMA.S_mo_240045.comm
      noncomm_ring
    rw [eq,l.1 _ _ (memA d (m h g).1 x) (memA d (m g h).2 x),left,right]
    abel
  have expand (F : Perm (Fin n) → k) :
      ∑ σ, wt k σ * F σ = ∑ i, ∑ σ, W k r i σ * F σ := by
    rw [sum_comm (f := fun i σ => W k r i σ * F σ)]
    simp [W,← Equiv.eq_symm_apply]
  rw [res,res,res,← sub_eq_zero,← sum_add_distrib,← sum_sub_distrib]
  simp only [← mul_add,← mul_sub]
  rw [expand]
  have row (i : Fin n) :
      (∑ σ, W k r i σ * (t (x * prodA (B (g*h) σ)) -
        (t (x*g*prodA (B h σ)) + t (x*h*prodA (B g σ))))) =
      (∑ j, if j < i then err e f t x h g r i j else 0) -
      (∑ j, if i < j then err e f t x g h r i j else 0) := by
    simp only [err,ite_sum_zero]
    conv_rhs => lhs; rw [sum_comm]
    conv_rhs => rhs; rw [sum_comm]
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro σ _
    by_cases w : σ i = r
    · rw [raw σ i w,mul_sub,mul_sum,mul_sum]
      simp [B,mul_ite]
    simp [W,w]
  change (∑ i, ∑ σ, W k r i σ * (t (x * prodA (B (g*h) σ)) -
    (t (x*g*prodA (B h σ)) + t (x*h*prodA (B g σ))))) = 0
  simp only [row,sum_sub_distrib]
  rw [sub_eq_zero,sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  split
  · exact (pair d l s x g h f hx hf hg hh r i j (by omega)).symm
  rfl

lemma classicalOne {P M : Fin 1 → E → Prop} {e : Fin 1 → E}
    (d : IsCubicDecomp P M) (l : IsTraceMap P M t) (s : IsSplitting P M e)
    (f g a b c u : E) (fg : f*g=g*f) (pa : P 0 a) (mb : M 0 b) (fa : f=a+b)
    (_pc : P 0 c) (mu : M 0 u) (gc : g=c+u) :
    ETr P M (comm a c) ∧ t (comm a c) = tateBeilinsonRes e t f (fun _ => g) := by
  have p := (d 0).1
  have m := (d 0).2
  have lift (z : E) (hp : P 0 z) (hm : M 0 z) : ETr P M z := by
    intro i
    fin_cases i
    exact ⟨hp,hm⟩
  have au := lift _ (p.2.2.1 _ _ pa) (m.2.2.2 _ _ mu)
  have ua := lift _ (p.2.2.2 _ _ pa) (m.2.2.1 _ _ mu)
  have h : ETr P M (comm a c) := by
    apply lift _ (bracket p pa c)
    have eq : comm a c = -comm b g - comm a u := by
      have z : comm f g = 0 := sub_eq_zero.mpr fg
      rw [← sub_zero (comm a c),← z,fa,gc]
      unfold OMA.S_mo_240045.comm
      noncomm_ring
    rw [eq]
    exact subI m (m.2.1 _ (bracket m mb _)) (subI m (au 0).2 (ua 0).2)
  have ha : ETr P M (comm a u) := fun i =>
    ⟨subI (d i).1 (au i).1 (ua i).1,subI (d i).2 (au i).2 (ua i).2⟩
  have ag : comm a g = comm a c + comm a u := by
    rw [gc]; unfold OMA.S_mo_240045.comm; noncomm_ring
  have hag : ETr P M (comm a g) := by
    rw [ag]
    exact fun i => ⟨(d i).1.1 _ _ (h i).1 (ha i).1,(d i).2.1 _ _ (h i).2 (ha i).2⟩
  have diff : ETr P M (f*e 0-a) := by
    apply lift _ (subI p (p.2.2.2 _ _ (s 0).1) pa)
    rw [show f*e 0-a = b-f*(1-e 0) by rw [fa]; noncomm_ring]
    exact subI m mb (m.2.2.2 _ _ (s 0).2)
  obtain ⟨v,w⟩ := stable d diff g
  have hd : ETr P M (comm (f*e 0-a) g) := fun i =>
    ⟨subI (d i).1 (v i).1 (w i).1,subI (d i).2 (v i).2 (w i).2⟩
  refine ⟨h,?_⟩
  have eq : f * comm (e 0) g = comm (f*e 0-a) g + comm a g := by
    unfold OMA.S_mo_240045.comm
    noncomm_ring [show f*(g*e 0) = g*(f*e 0) by rw [← mul_assoc,fg,mul_assoc]]
  have one : tateBeilinsonRes e t f (fun _ => g) = t (f * comm (e 0) g) := by
    rw [tateBeilinsonRes,Fintype.sum_unique]
    simp [Subsingleton.elim (default : Perm (Fin 1)) 1,orderedCommProd,List.finRange_succ]
  rw [one,eq,l.1 _ _ hd hag,l.2.2 _ _ v w,ag,l.1 _ _ h ha,l.2.2 _ _ au ua,zero_add,add_zero]

end Cub
open Cub

theorem OMA.solution : type_of% @OMA.S_mo_240045.main := by
  intro k E _ _ _ m P M t K d l ck
  refine ⟨?_,?_,?_,?_⟩
  · intro e s x f σ
    rw [ordered]
    exact memA d (good d s (fun i => f (σ i))) x
  · intro e b s u x f kx kf
    exact independent d l x f (fun i => ck _ _ (kf i) kx)
      (fun i j => ck _ _ (kf i) (kf j)) s u
  · intro e s x f kx kf
    have mem (v : Fin (m+1) → E) (σ : Perm (Fin (m+1))) (y : E) :
        ETr P M (y * prodA (D e v σ)) := memA d (good d s (fun i => v (σ i))) y
    refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
    · intro y
      rw [res,res,res,← sum_add_distrib]
      apply sum_congr rfl
      intro σ _
      rw [add_mul,l.1 _ _ (mem f σ x) (mem f σ y),mul_add]
    · intro c
      rw [res,res,mul_sum]
      apply sum_congr rfl
      intro σ _
      rw [smul_mul_assoc,l.2.1 c _ (mem f σ x),mul_left_comm]
    · intro r g h
      rw [res,res,res,← sum_add_distrib]
      apply sum_congr rfl
      intro σ _
      rw [← mul_add,← l.1 _ _ (mem (update f r g) σ x) (mem (update f r h) σ x)]
      obtain ⟨i,rfl⟩ := σ.surjective r
      obtain ⟨a,b,q⟩ := splitA (D e f σ) i
      simp only [updD,q]
      congr 2
      unfold OMA.S_mo_240045.comm
      noncomm_ring
    · intro r c g
      rw [res,res,mul_sum]
      apply sum_congr rfl
      intro σ _
      rw [mul_left_comm c,← l.2.1 c _ (mem (update f r g) σ x)]
      obtain ⟨i,rfl⟩ := σ.surjective r
      obtain ⟨a,b,q⟩ := splitA (D e f σ) i
      simp only [updD,q,OMA.S_mo_240045.comm,mul_smul_comm,smul_mul_assoc,← smul_sub]
    · intro a b ne eq
      rw [res]
      refine sum_involution (fun σ _ => swap a b * σ) ?_ ?_ (by simp) (by simp)
      · intro σ _
        have same : D e f (swap a b * σ) = D e f σ := by
          funext i
          by_cases ha : σ i = a
          · simp [D,ha,eq]
          by_cases hb : σ i = b
          · simp [D,hb,eq]
          simp [D,swap_apply_of_ne_of_ne ha hb]
        simp [same,wt,Perm.sign_swap ne]
      · intro σ _ _ h
        have q := mul_right_cancel (h.trans (one_mul σ).symm)
        have u := congrArg (fun τ : Perm (Fin (m+1)) => τ a) q
        simp [ne.symm] at u
    · intro r c hc
      rw [res]
      apply sum_eq_zero
      intro σ _
      obtain ⟨i,rfl⟩ := σ.surjective r
      obtain ⟨a,b,q⟩ := splitA (D e f σ) i
      specialize q (D e f σ i)
      rw [Function.update_eq_self] at q
      have z : ETr P M 0 := by simpa using mem f σ 0
      have tz : t 0 = 0 := by simpa using l.2.1 0 0 z
      rw [q]
      simp [D,hc,OMA.S_mo_240045.comm,Algebra.commutes c (e i),tz]
    · intro r g h kg kh
      exact leib d l s x g h f (fun i => ck _ _ (kf i) kx)
        (fun i j => ck _ _ (kf i) (kf j)) (fun i => ck _ _ (kf i) kg)
        (fun i => ck _ _ (kf i) kh) (ck _ _ kg kx) (ck _ _ kh kx) r
  · intro P' M' t' e d' l' s f g a b c u kf kg pa mb fa pc mu gc
    obtain ⟨h,q⟩ := classicalOne d' l' s f g a b c u (ck _ _ kf kg) pa mb fa pc mu gc
    exact ⟨h,congrArg (2 * ·) q,fun _ => q⟩
