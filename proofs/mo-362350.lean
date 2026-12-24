import OMAStatements.S_mo_362350
import Mathlib
open OMA.S_mo_362350
namespace Nak
noncomputable section
instance (X : QSpace) : Zero X.Carrier := ⟨X.zero⟩
instance (X : QSpace) : Add X.Carrier := ⟨X.add⟩
instance (X : QSpace) : Neg X.Carrier := ⟨X.neg⟩
instance (X : QSpace) : AddCommGroup X.Carrier where
  add := X.add
  zero := X.zero
  neg := X.neg
  add_assoc := X.add_assoc
  zero_add := X.zero_add
  add_zero := X.add_zero
  add_comm := X.add_comm
  neg_add_cancel x := (X.add_comm ..).trans (X.add_neg x)
  nsmul := nsmulRec
  zsmul := zsmulRec
instance (X : QSpace) : Module ℚ X.Carrier where
  smul := X.smul
  smul_add := X.smul_add
  add_smul := X.add_smul
  one_smul := X.one_smul
  mul_smul := X.mul_smul
  zero_smul x := by
    have h := X.add_smul 0 0 x
    rw [add_zero] at h
    exact add_left_cancel (show X.smul 0 x + X.smul 0 x = X.smul 0 x + 0 from h.symm.trans (add_zero _).symm)
  smul_zero a := by
    have h := X.smul_add a X.zero X.zero
    rw [X.add_zero] at h
    exact add_left_cancel (show X.smul a X.zero + X.smul a X.zero = X.smul a X.zero + 0 from h.symm.trans (add_zero _).symm)

variable {X Y Z : QSpace}
abbrev L (X Y : QSpace) := X.Carrier →ₗ[ℚ] Y.Carrier
abbrev E (X Y : QSpace) := X.Carrier ≃ₗ[ℚ] Y.Carrier
def lin (f : QLin X Y) : L X Y := ⟨⟨f.toFun,f.map_add⟩,f.map_smul⟩
def ql (f : L X Y) : QLin X Y := ⟨f,f.map_add,f.map_smul⟩
def eqv (f : QIso X Y) : E X Y :=
  { lin ⟨f.toFun,f.map_add,f.map_smul⟩ with
    invFun := f.invFun
    left_inv := f.left_inv
    right_inv := f.right_inv }
def qi (f : E X Y) : QIso X Y := ⟨f,f.symm,f.map_add,f.map_smul,f.left_inv,f.right_inv⟩
abbrev idE (X : QSpace) : E X X := LinearEquiv.refl ℚ _
variable {Q : Quiver} {V W T S : Fin Q.numVerts → QSpace}
  {k l : Fin Q.numVerts} (r : FramedRep Q V W)
abbrev U (Q : Quiver) (V W : Fin Q.numVerts → QSpace) (k : Fin Q.numVerts) := USpace Q V W k
lemma nl (h : DirEdge Q.numEdges) : Q.out h ≠ Q.inV h := by
  rcases h with ⟨e,_|_⟩
  exact Q.no_loop e
  exact (Q.no_loop e).symm
lemma ne (h : IncEdge Q k) : Q.out h.val ≠ k := fun p => nl (Q := Q) h.val (p.trans h.property.symm)

lemma nd (Q : Quiver) (k : Fin Q.numVerts) : (incEdges Q k).Nodup := by
  apply List.Nodup.filterMap
  · intro a b c h g
    simp only [Option.mem_def] at h g
    split at h <;> simp_all
    obtain ⟨_,g⟩ := g
    exact congrArg Subtype.val (h.trans g.symm)
  rw [allDirEdges,List.nodup_flatMap]
  refine ⟨by simp, List.nodup_finRange _ |>.imp ?_⟩
  intro a b hab x hx hy
  simp at hx hy
  grind

lemma full (Q : Quiver) (k : Fin Q.numVerts) :
    (incEdges Q k).toFinset = Finset.univ := by
  ext h
  simp only [Finset.mem_univ, iff_true,List.mem_toFinset, incEdges,List.mem_filterMap]
  refine ⟨h.val,?_,by simp [h.property]⟩
  rcases h with ⟨⟨e,_|_⟩,p⟩ <;> simp [allDirEdges]

def tr {m : ℕ} (V : Fin m → QSpace) {i j : Fin m} (p : i = j) : E (V i) (V j) :=
  by subst j; exact idE _
def F (k : Fin Q.numVerts) (h : IncEdge Q k) : L (V (Q.out h.val)) (V k) :=
  (tr V h.property).toLinearMap.comp (lin (r.B h.val))
def G (k : Fin Q.numVerts) (h : IncEdge Q k) : L (V k) (V (Q.out h.val)) where
  toFun := bMapCoord Q r k h
  map_add' := by
    rcases h with ⟨⟨e,b⟩,p⟩; subst k; cases b; exact (r.B (e,true)).map_add; exact (r.B (e,false)).map_add
  map_smul' := by
    rcases h with ⟨⟨e,b⟩,p⟩; subst k; cases b; exact (r.B (e,true)).map_smul; exact (r.B (e,false)).map_smul
def A (k : Fin Q.numVerts) : L (U Q V W k) (V k) where
  toFun u := (∑ h : IncEdge Q k, DirEdge.eps h.val • F r k h (u.1 h)) + lin (r.i k) u.2
  map_add' x y := by
    change (∑ h : IncEdge Q k, DirEdge.eps h.val • F r k h (x.1 h + y.1 h)) + lin (r.i k) (x.2 + y.2) = _
    simp only [map_add,smul_add,Finset.sum_add_distrib]
    abel
  map_smul' a x := by
    change (∑ h : IncEdge Q k, DirEdge.eps h.val • F r k h (a • x.1 h)) + lin (r.i k) (a • x.2) = a • _
    simp only [map_smul,smul_add,Finset.smul_sum,smul_comm (DirEdge.eps _) a]
def B (k : Fin Q.numVerts) : L (V k) (U Q V W k) where
  toFun := bMap Q r k
  map_add' x y := Prod.ext (funext fun h => (G r k h).map_add x y) ((r.j k).map_add x y)
  map_smul' a x := Prod.ext (funext fun h => (G r k h).map_smul a x) ((r.j k).map_smul a x)

lemma ft (h : IncEdge Q k) (x : (V (Q.out h.val)).Carrier) :
    qTransport V h.property ((r.B h.val).toFun x) = F r k h x := by
  rcases h with ⟨h,p⟩; subst k; rfl
lemma ae (k : Fin Q.numVerts) (u : (U Q V W k).Carrier) :
    aMap Q r k u = A r k u := by
  let f := fun h : IncEdge Q k => DirEdge.eps h.val • F r k h (u.1 h)
  have aux (s : List (IncEdge Q k)) :
      s.foldr (fun h acc => (V k).add (aMapTerm Q r k h (u.1 h)) acc) (V k).zero =
      (s.map f).sum := by
    induction s with
    | nil => rfl
    | cons h s ih =>
      rw [List.foldr_cons,ih,List.map_cons,List.sum_cons,aMapTerm,ft]; rfl
  unfold aMap
  rw [aux,← List.sum_toFinset _ (nd Q k),full]
  rfl
def I (W : Fin Q.numVerts → QSpace) (h : IncEdge Q k) :
    L (V (Q.out h.val)) (U Q V W k) where
  toFun := injEdge Q V W k h
  map_add' x y := by
    refine Prod.ext (funext fun j => ?_) ((W k).zero_add _).symm
    by_cases p : j = h
    · subst j
      change _ = (injEdge Q V W k h x).1 h + (injEdge Q V W k h y).1 h
      simp [injEdge,qTransport]
    · exact (show (injEdge Q V W k h _).1 j = (V _).add ((injEdge Q V W k h x).1 j) ((injEdge Q V W k h y).1 j) from by simp [injEdge,p,QSpace.zero_add])
  map_smul' a x := by
    refine Prod.ext (funext fun j => ?_) (smul_zero a).symm
    by_cases p : j = h
    · subst j
      change _ = a • (injEdge Q V W k h x).1 h
      simp [injEdge,qTransport]
    · change (injEdge Q V W k h _).1 j = (V _).smul a ((injEdge Q V W k h x).1 j)
      simp only [injEdge,dif_neg p]; exact (smul_zero a).symm
def J (V : Fin Q.numVerts → QSpace) (k : Fin Q.numVerts) : L (W k) (U Q V W k) where
  toFun := injFraming Q V W k
  map_add' _ _ := Prod.ext (funext fun _ => ((V _).zero_add _).symm) rfl
  map_smul' a _ := Prod.ext (funext fun _ => (smul_zero a).symm) rfl
def P (W : Fin Q.numVerts → QSpace) (h : IncEdge Q k) :
    L (U Q V W k) (V (Q.out h.val)) := ⟨⟨fun u => u.1 h,by intros; rfl⟩,by intros; rfl⟩
def R (V : Fin Q.numVerts → QSpace) (k : Fin Q.numVerts) :
    L (U Q V W k) (W k) := ⟨⟨fun u => u.2,by intros; rfl⟩,by intros; rfl⟩

lemma pi (h : IncEdge Q k) (x : (V (Q.out h.val)).Carrier) :
    P W h (I W h x) = x := by change (injEdge Q V W k h x).1 h = _; simp [injEdge,qTransport]
lemma pn (h j : IncEdge Q k) (p : j ≠ h) (x : (V (Q.out h.val)).Carrier) :
    P W j (I W h x) = 0 := by change (injEdge Q V W k h x).1 j = _; simp only [injEdge,dif_neg p]; rfl
lemma ue {u v : (U Q V W k).Carrier} (a : ∀ j, P W j u = P W j v) (b : R V k u = R V k v) : u = v :=
  Prod.ext (funext a) b
lemma expandU (u : (U Q V W k).Carrier) :
    u = (∑ h : IncEdge Q k, I W h (P W h u)) + J V k (R V k u) := by
  apply ue
  · intro j
    rw [map_add,map_sum,Finset.sum_eq_single j,pi]
    · exact ((V _).add_zero _).symm
    · exact fun h _ p => pn h j (Ne.symm p) _
    · simp
  · rw [map_add,map_sum,Finset.sum_eq_zero (f := fun h : IncEdge Q k => R V k (I W h (P W h u))) (fun _ _ => rfl),zero_add]; rfl
lemma ai (h : IncEdge Q k) (x : (V (Q.out h.val)).Carrier) :
    A r k (I W h x) = DirEdge.eps h.val • F r k h x := by
  change (∑ j : IncEdge Q k, DirEdge.eps j.val • F r k j (P W j (I W h x))) + lin (r.i k) 0 = _
  rw [map_zero,add_zero,Finset.sum_eq_single h,pi]
  · intro j _ p; rw [pn h j p,map_zero,smul_zero]
  · simp
lemma aj (w : (W k).Carrier) : A r k (J V k w) = lin (r.i k) w := by
  change (∑ j : IncEdge Q k, DirEdge.eps j.val • F r k j 0) + lin (r.i k) w = _
  simp
lemma pb (h : IncEdge Q k) (x : (V k).Carrier) : P W h (B r k x) = G r k h x := rfl
lemma rb (x : (V k).Carrier) : R V k (B r k x) = lin (r.j k) x := rfl
lemma eps (h : DirEdge Q.numEdges) (x : X.Carrier) :
    DirEdge.eps h • DirEdge.eps h • x = x := by rcases h with ⟨e,_|_⟩ <;> simp [DirEdge.eps]

abbrev Off (Q : Quiver) (k : Fin Q.numVerts) (V T : Fin Q.numVerts → QSpace) :=
  ∀ i, i ≠ k → E (V i) (T i)
variable {s : FramedRep Q T W} {z : Fin Q.numVerts → ℚ}
def D (d : Off Q k V T) (g : E (W k) (W k)) : E (U Q V W k) (U Q T W k) where
  toFun u := (fun h => d _ (ne h) (u.1 h), g u.2)
  invFun u := (fun h => (d _ (ne h)).symm (u.1 h), g.symm u.2)
  left_inv _ := Prod.ext (funext fun h => (d _ (ne h)).left_inv _) (g.left_inv _)
  right_inv _ := Prod.ext (funext fun h => (d _ (ne h)).right_inv _) (g.right_inv _)
  map_add' _ _ := Prod.ext (funext fun h => (d _ (ne h)).map_add _ _) (g.map_add _ _)
  map_smul' a _ := Prod.ext (funext fun h => (d _ (ne h)).map_smul a _) (g.map_smul a _)
lemma di (d : Off Q k V T) (g : E (W k) (W k)) (h : IncEdge Q k) (x : (V (Q.out h.val)).Carrier) :
    D d g (I W h x) = I W h (d _ (ne h) x) := by
  refine Prod.ext (funext fun j => ?_) (map_zero g)
  change d _ (ne j) (P W j (I W h x)) = P W j (I W h (d _ (ne h) x))
  by_cases p : j = h
  · subst j; rw [pi,pi]
  · rw [pn h j p,pn h j p,map_zero]
lemma dj (d : Off Q k V T) (g : E (W k) (W k)) (x : (W k).Carrier) :
    D d g (J V k x) = J T k (g x) :=
  Prod.ext (funext fun h => map_zero (d _ (ne h))) rfl

abbrev H (W : Fin Q.numVerts → QSpace) (d : Off Q k V T) := D d (idE (W k))
structure Away (k : Fin Q.numVerts) (s : FramedRep Q T W) (d : Off Q k V T) : Prop where
  edge : ∀ h (o : Q.out h ≠ k) (i : Q.inV h ≠ k) x,
    d _ i (lin (r.B h) x) = lin (s.B h) (d _ o x)
  fi : ∀ l (p : l ≠ k) x, d l p (lin (r.i l) x) = lin (s.i l) x
  fj : ∀ l (p : l ≠ k) x, lin (r.j l) x = lin (s.j l) (d l p x)
structure Step (k : Fin Q.numVerts) (z : Fin Q.numVerts → ℚ) (s : FramedRep Q T W)
    (d : Off Q k V T) (c : L (T k) (U Q V W k)) : Prop extends Away r k s d where
  inj : Function.Injective c
  ker : ∀ u, A r k u = 0 ↔ ∃ x, c x = u
  b : ∀ x, B s k x = H W d (c x)
  a : ∀ u, c (A s k (H W d u)) = (-z k) • u + B r k (A r k u)

variable {r}
lemma unpack (a : IsReflectionStep Q k z r s) :
    ∃ d c, Step r k z s d c := by
  obtain ⟨d,c,m,n,b,j,f,i,e,y,w⟩ := a
  let t : Off Q k V T := fun l p => eqv (d l p)
  refine ⟨t,lin c,⟨⟨e,y,w⟩,fun {_ _} => m _ _,?_,?_,?_⟩⟩
  · intro u; rw [← ae]; exact n u
  · intro x; exact Prod.ext (funext fun h => b h (ne h) x) (j x)
  · have f₁ (h : IncEdge Q k) (x : (V (Q.out h.val)).Carrier) :
        lin c (A s k (H W t (I W h x))) =
          (-z k) • I W h x + B r k (A r k (I W h x)) := by
      unfold H
      rw [di,ai,map_smul]
      specialize f h (ne h) x
      rw [ft,ae] at f
      exact (congrArg (fun v : (U Q V W k).Carrier => DirEdge.eps h.val • v) f).trans (eps _ _)
    have f₂ (x : (W k).Carrier) :
        lin c (A s k (H W t (J V k x))) =
          (-z k) • J V k x + B r k (A r k (J V k x)) := by
      unfold H; rw [dj,aj]; specialize i x; rw [ae] at i; exact i
    intro u
    rw [expandU u]
    simp only [map_add,map_sum,f₁,f₂,smul_add,Finset.smul_sum,Finset.sum_add_distrib]
    abel
variable {d : Off Q k V T} {c : L (T k) (U Q V W k)}
lemma pack (a : Step r k z s d c) : IsReflectionStep Q k z r s := by
  refine ⟨fun l p => qi (d l p),ql c,fun _ _ h => a.inj h,?_,?_,?_,?_,?_,
    a.edge,a.fi,a.fj⟩
  · intro u; rw [ae]; exact a.ker u
  · intro h p x; exact congrArg (P W h) (a.b x)
  · intro x; exact congrArg (R T k) (a.b x)
  · intro h p x
    rw [ft,ae]
    have m := a.a (I W h x)
    unfold H at m
    rw [di,ai,map_smul] at m
    exact (eps _ _).symm.trans (congrArg (fun v : (U Q V W k).Carrier => DirEdge.eps h.val • v) m)
  · intro x; rw [ae]
    have m := a.a (J V k x)
    unfold H at m
    rw [dj,aj] at m
    exact m

def MM (r : FramedRep Q V W) (z : Fin Q.numVerts → ℚ) :=
  ∀ k x, A r k (B r k x) = z k • x
lemma mm : SatisfiesMomentMap Q r z ↔ MM r z := by
  unfold SatisfiesMomentMap momentMap MM
  simp only [ae]; rfl

lemma diag (a : Step r k z s d c) (h : IncEdge Q k) (x : (V (Q.out h.val)).Carrier) :
    DirEdge.eps h.val • G s k h (F s k h (d _ (ne h) x)) =
    d _ (ne h) (-(z k • x) + DirEdge.eps h.val • G r k h (F r k h x)) := by
  have m := a.b (A s k (H W d (I W h x)))
  rw [a.a] at m
  unfold H at m
  rw [di,ai,ai] at m
  have n := congrArg (P W h) m
  change P W h (B s k _) = d _ (ne h) (P W h ((-z k) • I W h x + B r k (DirEdge.eps h.val • F r k h x))) at n
  rw [pb,map_add,map_smul,map_smul,pi,pb,map_smul,neg_smul] at n
  exact n

def term (r : FramedRep Q V W) (h : IncEdge Q k) (x : (V k).Carrier) :=
  DirEdge.eps h.val • F r k h (G r k h x)
lemma neighbor (a : Step r k z s d c) (p : l ≠ k) (h : IncEdge Q l) (x : (V l).Carrier) :
    term s h (d l p x) = d l p (term r h x + if Q.out h.val = k then z k • x else 0) := by
  rcases h with ⟨⟨e,b⟩,q⟩; subst l
  split
  next v =>
    dsimp at v
    subst k
    cases b
    · have m := diag a ⟨(e,true),rfl⟩ x
      have n := congrArg Neg.neg m
      simp only [DirEdge.eps,neg_smul,one_smul,map_add,map_neg,neg_add_rev,neg_neg] at n
      simp only [term,DirEdge.eps,one_smul,map_add]
      exact n
    · have m := diag a ⟨(e,false),rfl⟩ x
      have n := congrArg Neg.neg m
      simp only [DirEdge.eps,one_smul,map_add,map_neg,neg_add_rev,neg_neg] at n
      simp only [term,DirEdge.eps,neg_smul,one_smul,map_add,map_neg]
      exact n
  next v =>
    rw [add_zero]
    cases b
    · exact (congrArg (fun y => (1:ℚ) • lin (s.B (e,false)) y) (a.edge (e,true) p v x).symm).trans
        ((congrArg (fun y => (1:ℚ) • y) (a.edge (e,false) v p _).symm).trans (map_smul (d _ p) _ _).symm)
    · exact (congrArg (fun y => (-1:ℚ) • lin (s.B (e,true)) y) (a.edge (e,false) p v x).symm).trans
        ((congrArg (fun y => (-1:ℚ) • y) (a.edge (e,true) v p _).symm).trans (map_smul (d _ p) _ _).symm)

lemma count (Q : Quiver) (k l : Fin Q.numVerts) :
    (Finset.univ.filter (fun h : IncEdge Q l => Q.out h.val = k)).card = adjCount Q l k := by
  unfold adjCount
  rw [← List.toFinset_card_of_nodup ((nd Q k).filter _),List.toFinset_filter,full]
  simp only [decide_eq_true_eq]
  have rev {i j : Fin Q.numVerts} (h : IncEdge Q i) (p : Q.out h.val = j) :
      Q.inV (DirEdge.opp h.val) = j ∧ Q.out (DirEdge.opp h.val) = i := by
    rcases h with ⟨⟨e,_|_⟩,q⟩ <;> exact ⟨p,q⟩
  apply Finset.card_bij (fun h p => (⟨DirEdge.opp h.val,(rev h (Finset.mem_filter.mp p).2).1⟩ : IncEdge Q k))
  · intro h p; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(rev h (Finset.mem_filter.mp p).2).2⟩
  · intro h _ j _ e
    apply Subtype.ext
    have m := congrArg Subtype.val e
    simpa [DirEdge.opp] using congrArg DirEdge.opp m
  · intro h p
    have m := rev h (Finset.mem_filter.mp p).2
    exact ⟨⟨_,m.1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,m.2⟩,Subtype.ext (by simp [DirEdge.opp])⟩

lemma preserve (a : Step r k z s d c) (m : MM r z) : MM s (weylReflectParam Q k z) := by
  intro l x
  by_cases p : l = k
  · subst l
    apply a.inj
    rw [a.b,a.a,(a.ker _).mpr ⟨x,rfl⟩,map_zero,add_zero,map_smul,weylReflectParam,if_pos rfl]
  obtain ⟨y,rfl⟩ := (d l p).surjective x
  have sum (V : Fin Q.numVerts → QSpace) (r : FramedRep Q V W) (x : (V l).Carrier) :
      A r l (B r l x) = (∑ h : IncEdge Q l, term r h x) + lin (r.i l) (lin (r.j l) x) := rfl
  have u := m l y
  rw [sum] at u
  rw [sum,← a.fj l p,← a.fi l p]
  simp only [neighbor a p,← map_sum,← map_add,Finset.sum_add_distrib]
  rw [← Finset.sum_filter,Finset.sum_const,count,add_right_comm,u,weylReflectParam,if_neg p,
    add_smul,mul_smul,Nat.cast_smul_eq_nsmul,map_add,map_smul,map_nsmul,map_smul]

def space (M : Type) [AddCommGroup M] [Module ℚ M] : QSpace :=
  ⟨M,0,(· + ·),Neg.neg,(· • ·),add_assoc,zero_add,add_zero,add_comm,add_neg_cancel,
   smul_add,add_smul,mul_smul,one_smul ℚ⟩
def castE (p : X = Y) : E X Y := by subst Y; exact idE _
def temp (V : Fin Q.numVerts → QSpace) (k : Fin Q.numVerts) (X : QSpace) :=
  fun i => if i = k then X else V i
set_option maxHeartbeats 1000000 in
lemma realize (r : FramedRep Q V W) (k : Fin Q.numVerts) (X : QSpace)
    (f : L (U Q V W k) X) (g : L X (U Q V W k)) :
    ∃ (T : Fin Q.numVerts → QSpace) (s : FramedRep Q T W) (d : Off Q k V T) (e : E (T k) X),
      Away r k s d ∧ (∀ x, B s k x = H W d (g (e x))) ∧
        ∀ u, e (A s k (H W d u)) = f u := by
  let T := temp V k X
  let d : Off Q k V T := fun i p => castE (by simp [T,temp,p])
  let e : E (T k) X := castE (by simp [T,temp])
  let edge := fun h : DirEdge Q.numEdges =>
    if i : Q.inV h = k then
      ql (((tr T i).symm.trans (idE _)).toLinearMap.comp (e.symm.toLinearMap.comp
        (DirEdge.eps h • (f.comp ((I W (Q:=Q) (V:=V) ⟨h,i⟩).comp (d _ (ne ⟨h,i⟩)).symm.toLinearMap)))))
    else if o : Q.out h = k then
      have p : Q.inV (DirEdge.opp h) = k := by rcases h with ⟨b,_|_⟩ <;> exact o
      have q : Q.out (DirEdge.opp h) = Q.inV h := by rcases h with ⟨b,_|_⟩ <;> rfl
      ql ((d _ i).toLinearMap.comp ((tr V q).toLinearMap.comp
        ((P W ⟨_,p⟩).comp (g.comp (((tr T o).trans e).toLinearMap)))))
    else ql ((d _ i).toLinearMap.comp ((lin (r.B h)).comp (d _ o).symm.toLinearMap))
  let s : FramedRep Q T W := {
    B := edge
    i := fun l => if p : l = k then by
        subst l; exact ql (e.symm.toLinearMap.comp (f.comp (J V k)))
      else ql ((d l p).toLinearMap.comp (lin (r.i l)))
    j := fun l => if p : l = k then by
        subst l; exact ql ((R V k).comp (g.comp e.toLinearMap))
      else ql ((lin (r.j l)).comp (d l p).symm.toLinearMap) }
  refine ⟨T,s,d,e,⟨?_,?_,?_⟩,?_,?_⟩
  · intro h o i x; simp [s,edge,i,o,lin,ql]
  · intro l p x; simp [s,p,lin,ql]
  · intro l p x; simp [s,p,lin,ql]
  · intro x
    apply ue
    · intro h; rw [pb]
      change G s k h x = d _ (ne h) (P W h (g (e x)))
      rcases h with ⟨⟨b,a⟩,p⟩; subst k
      cases a
      · change (edge (b,true)).toFun x = _
        dsimp only [edge]; rw [dif_neg (show Q.inV (b,true) ≠ Q.inV (b,false) from Q.no_loop b),dif_pos (show Q.out (b,true) = Q.inV (b,false) from rfl)]; rfl
      · change (edge (b,false)).toFun x = _
        dsimp only [edge]; rw [dif_neg (show Q.inV (b,false) ≠ Q.inV (b,true) from (Q.no_loop b).symm),dif_pos (show Q.out (b,false) = Q.inV (b,true) from rfl)]; rfl
    · rw [rb]; simp [s,lin,ql]; rfl
  · have one (h : IncEdge Q k) (x : (V (Q.out h.val)).Carrier) :
        e (A s k (H W d (I W h x))) = f (I W h x) := by
      unfold H; rw [di,ai,map_smul]
      rcases h with ⟨h,p⟩; subst k
      change DirEdge.eps h • e ((edge h).toFun (d _ (nl (Q:=Q) h) x)) = _
      dsimp only [edge]; rw [dif_pos rfl]
      change DirEdge.eps h • e (e.symm (DirEdge.eps h • f (I W ⟨h,rfl⟩ ((d _ (nl (Q:=Q) h)).symm (d _ (nl (Q:=Q) h) x))))) = _
      rw [LinearEquiv.symm_apply_apply,LinearEquiv.apply_symm_apply,eps]
    have two (x : (W k).Carrier) : e (A s k (H W d (J V k x))) = f (J V k x) := by
      unfold H; rw [dj,aj]; simp [s,lin,ql,idE]
    intro u; rw [expandU u]; simp only [map_add,map_sum,one,two]

lemma existsStep (m : MM r z) (k : Fin Q.numVerts) :
    ∃ (T : Fin Q.numVerts → QSpace) (s : FramedRep Q T W),
    IsReflectionStep Q k z r s ∧ Nonempty (E (T k) (space (LinearMap.ker (A r k)))) := by
  let K := LinearMap.ker (A r k)
  let f : L (U Q V W k) (U Q V W k) := (-z k) • LinearMap.id + (B r k).comp (A r k)
  have ok (u) : f u ∈ K := by
    change A r k ((-z k) • u + B r k (A r k u)) = 0
    rw [map_add,map_smul,m,neg_smul,neg_add_cancel]
  let X := space K
  let g : L X (U Q V W k) := ⟨⟨fun x => x.val,by intros; rfl⟩,by intros; rfl⟩
  let b : L (U Q V W k) X :=
    ⟨⟨fun u => ⟨f u,ok u⟩,fun x y => Subtype.ext (f.map_add x y)⟩,fun a x => Subtype.ext (f.map_smul a x)⟩
  obtain ⟨T,s,d,e,h,j,i⟩ := realize r k X b g
  refine ⟨T,s,pack (d:=d) (c:=g.comp e.toLinearMap) ⟨h,?_,?_,j,?_⟩,⟨e⟩⟩
  · intro x y p; exact e.injective (Subtype.ext p)
  · intro u; constructor
    · intro p
      obtain ⟨x,hx⟩ := e.surjective (⟨u,p⟩ : K)
      exact ⟨x,congrArg g hx⟩
    · rintro ⟨x,rfl⟩; exact (e x).property
  · intro u; exact congrArg g (i u)

abbrev Fam (Q : Quiver) (V T : Fin Q.numVerts → QSpace) := ∀ i, E (V i) (T i)
abbrev off (p : Fam Q V T) (k : Fin Q.numVerts) : Off Q k V T := fun i _ => p i
structure Rel (r : FramedRep Q V W) (s : FramedRep Q T W) (p : Fam Q V T)
    (g : Fam Q W W) (t : ℚ) : Prop where
  edge : ∀ h x, lin (s.B h) (p _ x) = t • p _ (lin (r.B h) x)
  fi : ∀ i x, lin (s.i i) (g i x) = t • p i (lin (r.i i) x)
  fj : ∀ i x, lin (s.j i) (p i x) = t • g i (lin (r.j i) x)
variable {p : Fam Q V T} {g : Fam Q W W} {t : ℚ}
abbrev liftU (p : Fam Q V T) (g : Fam Q W W) (k : Fin Q.numVerts) := D (off p k) (g k)
lemma Rel.b (h : Rel r s p g t) (k : Fin Q.numVerts) (x : (V k).Carrier) :
    B s k (p k x) = t • liftU p g k (B r k x) := by
  refine Prod.ext (funext fun j => ?_) (h.fj k x)
  rcases j with ⟨⟨b,a⟩,q⟩; subst k; cases a
  · exact h.edge (b,true) x
  · exact h.edge (b,false) x
lemma Rel.a (h : Rel r s p g t) (k : Fin Q.numVerts) (u : (U Q V W k).Carrier) :
    A s k (liftU p g k u) = t • p k (A r k u) := by
  have one (j : IncEdge Q k) (x : (V (Q.out j.val)).Carrier) :
      A s k (liftU p g k (I W j x)) = t • p k (A r k (I W j x)) := by
    unfold liftU; rw [di,ai,ai,map_smul,smul_comm t]
    rcases j with ⟨j,q⟩; subst k
    exact congrArg (fun y => DirEdge.eps j • y) (h.edge j x)
  have two (x : (W k).Carrier) :
      A s k (liftU p g k (J V k x)) = t • p k (A r k (J V k x)) := by
    unfold liftU; rw [dj,aj,aj]; exact h.fi k x
  rw [expandU u]
  simp only [map_add,map_sum,one,two,smul_add,Finset.smul_sum]
abbrev sc (t : ℚ) (z : Fin Q.numVerts → ℚ) := fun i => (t*t)*z i
lemma Rel.mm (h : Rel r s p g t) (m : MM r z) : MM s (sc (Q:=Q) t z) := by
  intro i x
  obtain ⟨y,rfl⟩ := (p i).surjective x
  rw [h.b,map_smul,h.a,m,map_smul]; unfold sc; rw [mul_smul,mul_smul]

variable {V₂ T₂ : Fin Q.numVerts → QSpace} {r₂ : FramedRep Q V₂ W} {s₂ : FramedRep Q T₂ W}
set_option maxHeartbeats 800000 in
lemma moveStep (a : Step r k z s d c) {p : Fam Q V V₂} {q : Fam Q T T₂}
    (h : Rel r r₂ p g t) (j : Rel s s₂ q g t) (ht : t ≠ 0) :
    IsReflectionStep Q k (sc (Q:=Q) t z) r₂ s₂ := by
  let f : Off Q k V₂ T₂ := fun i u => (p i).symm.trans ((d i u).trans (q i))
  have fe (i) (u : i ≠ k) x : f i u (p i x) = q i (d i u x) := by simp [f]
  let b : L (T₂ k) (U Q V₂ W k) :=
    t • ((liftU p g k).toLinearMap.comp (c.comp (q k).symm.toLinearMap))
  have be (x) : b (q k x) = t • liftU p g k (c x) := by simp [b]
  have de (u) : H W f (liftU p g k u) = liftU q g k (H W d u) :=
    Prod.ext (funext fun i => fe _ (ne i) _) rfl
  apply pack (d:=f) (c:=b)
  refine ⟨⟨?_,?_,?_⟩,?_,?_,?_,?_⟩
  · intro l o i x
    obtain ⟨y,rfl⟩ := (p _).surjective x
    rw [fe,j.edge,h.edge,map_smul,fe,a.edge l o i]
  · intro l i x
    obtain ⟨y,rfl⟩ := (g l).surjective x
    rw [h.fi,map_smul,fe,j.fi,a.fi l i]
  · intro l i x
    obtain ⟨y,rfl⟩ := (p l).surjective x
    rw [fe,j.fj,h.fj,a.fj l i]
  · intro x y
    obtain ⟨u,rfl⟩ := (q k).surjective x
    obtain ⟨v,rfl⟩ := (q k).surjective y
    rw [be,be]
    exact fun m => congrArg (q k) (a.inj ((liftU p g k).injective (smul_right_injective _ ht m)))
  · intro u
    obtain ⟨v,rfl⟩ := (liftU p g k).surjective u
    rw [h.a,smul_eq_zero,or_iff_right ht,LinearEquiv.map_eq_zero_iff,a.ker]
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨q k (t⁻¹ • x),by rw [be,map_smul,map_smul,smul_inv_smul₀ ht]⟩
    · rintro ⟨x,hx⟩
      obtain ⟨y,rfl⟩ := (q k).surjective x
      rw [be] at hx
      exact ⟨t • y,(liftU p g k).injective (by rw [map_smul,map_smul,hx])⟩
  · intro x
    obtain ⟨y,rfl⟩ := (q k).surjective x
    rw [be,map_smul,de,j.b,a.b]
  · intro u
    obtain ⟨v,rfl⟩ := (liftU p g k).surjective u
    rw [de,j.a,map_smul,be,a.a,h.a,map_smul,h.b]
    simp only [sc,map_add,map_smul,map_neg,smul_add,neg_smul,smul_neg,mul_smul]

abbrev GG (r : FramedRep Q V W) (s : FramedRep Q T W) := Nonempty (GaugeIso r s)
abbrev ids (Q : Quiver) (V : Fin Q.numVerts → QSpace) : Fam Q V V := fun _ => idE _
lemma gauge (a : GG r s) : ∃ p, Rel r s p (ids Q W) 1 := by
  obtain ⟨a⟩ := a
  refine ⟨fun i => eqv (a.φ i),⟨?_,?_,?_⟩⟩
  · intro l x; rw [one_smul]; exact (a.comm_B l x).symm
  · intro l x; rw [one_smul]; exact (a.comm_i l x).symm
  · intro l x; rw [one_smul]; exact (a.comm_j l x).symm
lemma gg (a : Rel r s p (ids Q W) 1) : GG r s := by
  refine ⟨⟨fun i => qi (p i),?_,?_,?_⟩⟩
  · intro l x; exact ((a.edge l x).trans (one_smul _ _)).symm
  · intro l x; exact ((a.fi l x).trans (one_smul _ _)).symm
  · intro l x; exact ((a.fj l x).trans (one_smul _ _)).symm
lemma reflG (r : FramedRep Q V W) : GG r r :=
  ⟨⟨fun _ => qi (idE _),fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl⟩⟩
lemma symG (a : GG r s) : GG s r := by
  obtain ⟨p,h⟩ := gauge a
  apply gg (p:=fun i => (p i).symm)
  constructor
  · intro l x; obtain ⟨y,rfl⟩ := (p _).surjective x
    simp [h.edge]
  · intro l x
    have e := h.fi l x
    change lin (s.i l) x = 1 • _ at e
    simp [e]
  · intro l x; obtain ⟨y,rfl⟩ := (p _).surjective x
    simp [h.fj,ids,idE]
lemma transG (a : GG r s) (b : GG s s₂) : GG r s₂ := by
  obtain ⟨a⟩ := a; obtain ⟨b⟩ := b
  refine ⟨⟨fun i => qi ((eqv (a.φ i)).trans (eqv (b.φ i))),?_,?_,?_⟩⟩
  · intro l x; exact (congrArg (b.φ _).toFun (a.comm_B l x)).trans (b.comm_B l _)
  · intro l x; exact (congrArg (b.φ _).toFun (a.comm_i l x)).trans (b.comm_i l _)
  · intro l x; exact (a.comm_j l x).trans (b.comm_j l _)
lemma changeIn (a : IsReflectionStep Q k z r s) (b : GG r r₂) :
    IsReflectionStep Q k z r₂ s := by
  obtain ⟨d,c,m⟩ := unpack a
  obtain ⟨p,h⟩ := gauge b
  obtain ⟨q,j⟩ := gauge (reflG s)
  have w : sc (Q:=Q) 1 z = z := by funext l; simp [sc]
  rw [← w]; exact moveStep m h j one_ne_zero

lemma localG (w : Away r k s (off p k))
    (ha : ∀ u, p k (A r k u) = A s k (H W (off p k) u))
    (hb : ∀ x, B s k (p k x) = H W (off p k) (B r k x)) : GG r s := by
  refine ⟨⟨fun i => qi (p i),?_,?_,?_⟩⟩
  · intro h x
    by_cases i : Q.inV h = k
    · subst k
      specialize ha (I W ⟨h,rfl⟩ x)
      unfold H at ha
      rw [di,ai,ai,map_smul] at ha
      exact (eps (X:=T _) h _).symm.trans ((congrArg (fun y => DirEdge.eps h • y) ha).trans (eps h _))
    by_cases o : Q.out h = k
    · subst k
      rcases h with ⟨e,_|_⟩
      · exact (congrArg (P W ⟨(e,true),rfl⟩) (hb x)).symm
      · exact (congrArg (P W ⟨(e,false),rfl⟩) (hb x)).symm
    exact w.edge h o i x
  · intro l x
    by_cases m : l = k
    · subst l; specialize ha (J V k x); unfold H at ha; rw [dj,aj,aj] at ha; exact ha
    exact w.fi l m x
  · intro l x
    by_cases m : l = k
    · subst l; exact (congrArg (R T k) (hb x)).symm
    exact w.fj l m x

lemma sameKer {a : L X Z} {b : L Y Z} (i : Function.Injective a) (j : Function.Injective b)
    (m : ∀ u, (∃ x, a x = u) ↔ ∃ y, b y = u) : ∃ e : E X Y, ∀ x, b (e x) = a x := by
  choose f hf using fun x => (m (a x)).mp ⟨x,rfl⟩
  choose g hg using fun y => (m (b y)).mpr ⟨y,rfl⟩
  exact ⟨{ toFun := f
           invFun := g
           left_inv := fun x => i ((hg _).trans (hf _))
           right_inv := fun y => j ((hf _).trans (hg _))
           map_add' := by intros; apply j; simp [hf]
           map_smul' := by intros; apply j; simp [hf] },hf⟩
lemma unique (a : IsReflectionStep Q k z r s) (b : IsReflectionStep Q k z r s₂) : GG s s₂ := by
  obtain ⟨d,c,a⟩ := unpack a
  obtain ⟨f,u,b⟩ := unpack b
  obtain ⟨e,he⟩ := sameKer a.inj b.inj (fun v => (a.ker v).symm.trans (b.ker v))
  let p : Fam Q T T₂ := fun l => if h : l = k then by subst l; exact e
    else (d l h).symm.trans (f l h)
  have pe : p k = e := by simp [p]
  have pf (l) (h : l ≠ k) x : p l (d l h x) = f l h x := by simp [p,h]
  have pu (v) : H W (off p k) (H W d v) = H W f v :=
    Prod.ext (funext fun j => pf _ (ne j) _) rfl
  apply localG (p:=p) (k:=k)
  · constructor
    · intro l o i x; obtain ⟨y,rfl⟩ := (d _ o).surjective x
      unfold off; rw [pf,← a.edge l o i,pf,b.edge l o i]
    · intro l i x; unfold off; rw [← a.fi l i,pf,b.fi l i]
    · intro l i x; obtain ⟨y,rfl⟩ := (d l i).surjective x
      unfold off; rw [pf,← a.fj l i,← b.fj l i]
  · intro v; obtain ⟨x,rfl⟩ := (H W d).surjective v
    apply b.inj; rw [pe,he,pu,a.a,b.a]
  · intro x; rw [pe,b.b,he,a.b,pu]

lemma inverse (a : Step r k z s d c) (m : MM r z) (n : z k ≠ 0) :
    IsReflectionStep Q k (weylReflectParam Q k z) s r := by
  let f : Off Q k T V := fun i h => (d i h).symm
  let b := (H W d).toLinearMap.comp (B r k)
  have be (x) : b x = H W d (B r k x) := rfl
  have inv (v) : H W f (H W d v) = v := (H W d).left_inv v
  apply pack (d:=f) (c:=b)
  refine ⟨⟨?_,?_,?_⟩,?_,?_,?_,?_⟩
  · intro l o i x; obtain ⟨y,rfl⟩ := (d _ o).surjective x
    unfold f; rw [← a.edge l o i,LinearEquiv.symm_apply_apply,LinearEquiv.symm_apply_apply]
  · intro l i x; unfold f; rw [← a.fi l i,LinearEquiv.symm_apply_apply]
  · intro l i x; obtain ⟨y,rfl⟩ := (d _ i).surjective x
    unfold f; rw [LinearEquiv.symm_apply_apply,a.fj l i]
  · intro x y h
    have e := congrArg (A r k) ((H W d).injective (show H W d (B r k x) = H W d (B r k y) from h))
    rw [m,m] at e; exact smul_right_injective _ n e
  · intro v; obtain ⟨u,rfl⟩ := (H W d).surjective v
    rw [← c.map_eq_zero_iff a.inj,a.a]
    constructor
    · intro h
      rw [neg_smul,neg_add_eq_zero] at h
      exact ⟨(z k)⁻¹ • A r k u,by rw [be,map_smul,h.symm,inv_smul_smul₀ n]⟩
    · rintro ⟨x,h⟩; rw [be] at h
      have e := (H W d).injective h
      rw [← e,m,map_smul,neg_smul,neg_add_cancel]
  · intro x; rw [be,inv]
  · intro v; obtain ⟨u,rfl⟩ := (H W d).surjective v
    rw [inv,be,a.b,a.a,weylReflectParam,if_pos rfl,neg_neg,map_add,map_smul,neg_smul]
    abel
abbrev Obj (Q : Quiver) (W : Fin Q.numVerts → QSpace) := Σ V, FramedRep Q V W
variable {x y w : Obj Q W} {σ τ : List (Fin Q.numVerts)}
lemma keep (h : IsReflectionStep Q k z r s) (m : MM r z) : MM s (weylReflectParam Q k z) := by
  obtain ⟨_,_,a⟩ := unpack h; exact preserve a m
lemma existWord (x : Obj Q W) (m : MM x.2 z) (σ : List (Fin Q.numVerts)) :
    ∃ y : Obj Q W, ReflectedByWord Q W σ z x y ∧ MM y.2 (weylWordAct Q σ z) := by
  induction σ generalizing x z with
  | nil => exact ⟨x,.nil _ _ _ (reflG _),m⟩
  | cons k σ ih =>
    obtain ⟨T,s,a,_⟩ := existsStep m k
    obtain ⟨y,b,n⟩ := ih (x:=⟨T,s⟩) (keep a m)
    exact ⟨y,.cons _ _ _ _ ⟨T,s⟩ _ a b,n⟩
lemma uniqueWord (h : ReflectedByWord Q W σ z x y) {v : Obj Q W}
    (b : GG x.2 v.2) (j : ReflectedByWord Q W σ z v w) : GG y.2 w.2 := by
  induction h generalizing v w with
  | nil _ _ _ a =>
    cases j with
    | nil _ _ _ u => exact transG (transG (symG a) b) u
  | cons _ _ _ _ _ _ a _ ih =>
    cases j with
    | cons _ _ _ _ _ _ u l => exact ih (unique (changeIn a b) u) l

lemma appendStep (h : ReflectedByWord Q W σ z x y)
    (a : IsReflectionStep Q k (weylWordAct Q σ z) y.2 w.2) :
    ReflectedByWord Q W (σ ++ [k]) z x w := by
  induction h with
  | nil _ x y b =>
    exact .cons _ _ _ _ w _ (changeIn a (symG b)) (.nil _ _ _ (reflG _))
  | cons _ _ _ _ y _ b _ ih => exact .cons _ _ _ _ y _ b (ih a)
lemma cancelWord (Q : Quiver) (z : Fin Q.numVerts → ℚ) (σ : List (Fin Q.numVerts)) :
    weylWordAct Q σ.reverse (weylWordAct Q σ z) = z := by
  have app (σ τ : List (Fin Q.numVerts)) (z) :
      weylWordAct Q (σ ++ τ) z = weylWordAct Q τ (weylWordAct Q σ z) := by
    induction σ generalizing z with
    | nil => rfl
    | cons _ _ ih => exact ih _
  induction σ generalizing z with
  | nil => rfl
  | cons k σ ih =>
    rw [List.reverse_cons,app]
    simp only [weylWordAct,ih]
    funext l
    by_cases h : l = k <;> simp [weylReflectParam,h]
lemma reverseWord (h : ReflectedByWord Q W σ z x y) (m : MM x.2 z) (v : ValidWord Q z σ) :
    ReflectedByWord Q W σ.reverse (weylWordAct Q σ z) y x := by
  induction h with
  | nil _ _ _ a => exact .nil _ _ _ (symG a)
  | cons k σ z x y w a _ ih =>
    rw [ValidWord] at v
    rw [List.reverse_cons,weylWordAct]
    apply appendStep (ih (keep a m) v.2)
    rw [cancelWord]
    obtain ⟨_,_,b⟩ := unpack a
    exact inverse b m v.1

abbrev Act (Q : Quiver) (W : Fin Q.numVerts → QSpace) :=
  ∀ {V}, FramedRep Q V W → FramedRep Q V W
def Acts (f : Act Q W) (g : Fam Q W W) (t : ℚ) :=
  ∀ {V} (r : FramedRep Q V W), Rel r (f r) (ids Q V) g t
lemma actG {f : Act Q W} (a : Acts (Q:=Q) f g t) (b : GG r s) : GG (f r) (f s) := by
  obtain ⟨p,h⟩ := gauge b
  apply gg (p:=p)
  constructor
  · intro l x
    have e (V) (r : FramedRep Q V W) (v) : lin ((f r).B l) v = t • lin (r.B l) v :=
      (a r).edge l v
    rw [e,e,h.edge,map_smul,one_smul,one_smul]
  · intro l x
    obtain ⟨y,rfl⟩ := (g l).surjective x
    change lin ((f s).i l) (g l y) = _
    have m : lin (s.i l) y = (1:ℚ) • p l (lin (r.i l) y) := h.fi l y
    rw [(a s).fi,(a r).fi,m,one_smul,one_smul]
    exact (map_smul (p l) t _).symm
  · intro l x
    have e (V) (r : FramedRep Q V W) (v) : lin ((f r).j l) v = t • g l (lin (r.j l) v) :=
      (a r).fj l v
    rw [e,e,h.fj,one_smul,one_smul]; rfl
def actObj (f : Act Q W) (x : Obj Q W) : Obj Q W := ⟨_,f x.2⟩
lemma actWord {f : Act Q W} (a : Acts (Q:=Q) f g t) (ht : t ≠ 0)
    (h : ReflectedByWord Q W σ z x y) :
    ReflectedByWord Q W σ (sc (Q:=Q) t z) (actObj (Q:=Q) f x) (actObj (Q:=Q) f y) := by
  induction h with
  | nil _ _ _ b => exact .nil _ _ _ (actG a b)
  | cons k σ z x y w b _ ih =>
    obtain ⟨d,c,m⟩ := unpack b
    refine .cons _ _ _ _ (actObj (Q:=Q) f y) _ (moveStep m (a _) (a _) ht) ?_
    have e : weylReflectParam Q k (sc (Q:=Q) t z) = sc (Q:=Q) t (weylReflectParam Q k z) := by
      funext l; simp only [weylReflectParam,sc]; split <;> ring
    rw [e]; exact ih
lemma actBoth {f : Act Q W} (a : Acts (Q:=Q) f g t) (ht : t ≠ 0)
    (r : FramedRep Q V W) (s : FramedRep Q T W) (z : Fin Q.numVerts → ℚ) (σ) :
    (SatisfiesMomentMap Q r z → SatisfiesMomentMap Q (f r) (sc (Q:=Q) t z)) ∧
    (ReflectedByWord Q W σ z ⟨V,r⟩ ⟨T,s⟩ →
      ReflectedByWord Q W σ (sc (Q:=Q) t z) ⟨V,f r⟩ ⟨T,f s⟩) :=
  ⟨fun m => mm.mpr ((a r).mm (mm.mp m)),fun h => actWord a ht h⟩
lemma framing (g : FramingAuto Q W) :
    Acts (Q:=Q) (fun r => framingAct g r) (fun i => eqv (g i)) 1 := by
  intro V r
  constructor
  · intro l x; rw [one_smul]; rfl
  · intro l x; rw [one_smul]; exact congrArg (r.i l).toFun ((g l).left_inv x)
  · intro l x; rw [one_smul]; rfl
lemma scale (Q : Quiver) (W : Fin Q.numVerts → QSpace) (t : ℚ) :
    Acts (Q:=Q) (fun r => scaleAct t r) (ids Q W) t :=
  fun _ => ⟨fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl⟩
def scalar (X : QSpace) (ht : t ≠ 0) : E X X where
  toFun x := t • x
  invFun x := t⁻¹ • x
  left_inv := inv_smul_smul₀ ht
  right_inv := smul_inv_smul₀ ht
  map_add' := smul_add t
  map_smul' a x := smul_comm t a x
lemma asym (Q : Quiver) (W : Fin Q.numVerts → QSpace) (ht : t ≠ 0) :
    Acts (Q:=Q) (fun r => asymScaleAct t r) (fun i => scalar (W i) ht) t :=
  fun r => ⟨fun _ _ => rfl,fun i x => (r.i i).map_smul t x,fun i x => mul_smul t t (lin (r.j i) x)⟩

abbrev v2 : Fin a2Quiver.numVerts → QSpace := fun _ => ratSpace
def w2 : Fin a2Quiver.numVerts → QSpace := fun i => if i.val = 0 then rat2Space else ratSpace
abbrev k0 : Fin a2Quiver.numVerts := ⟨0,by decide⟩
abbrev k1 : Fin a2Quiver.numVerts := ⟨1,by decide⟩
def proj : QLin rat2Space ratSpace := ⟨fun x => x.1,by intros; rfl,by intros; rfl⟩
def sect : QLin ratSpace rat2Space :=
  ⟨fun x => (x,0),fun _ _ => Prod.ext rfl (zero_add _).symm,
    fun _ _ => Prod.ext rfl (mul_zero _).symm⟩
def ex : FramedRep a2Quiver v2 w2 where
  B _ := ql 0
  i l := by
    rcases l with ⟨_|_|i,p⟩
    · exact proj
    · exact ql LinearMap.id
    · change i + 2 < 2 at p
      omega
  j l := by
    rcases l with ⟨_|_|i,p⟩
    · exact sect
    · exact ql LinearMap.id
    · change i + 2 < 2 at p
      omega
lemma ax2 (l : Fin a2Quiver.numVerts) (u : (U a2Quiver v2 w2 l).Carrier) :
    A ex l u = lin (ex.i l) u.2 := by
  have zero (h : IncEdge a2Quiver l) (x) : F ex l h x = 0 :=
    (tr v2 h.property).map_zero
  change (∑ h : IncEdge a2Quiver l, DirEdge.eps h.val • F ex l h (u.1 h)) + _ = _
  simp [zero]
lemma mx : MM ex (fun _ => 1) := by
  intro l x; rw [ax2,one_smul]
  change Fin 2 at l
  fin_cases l <;> rfl
abbrev h0 : IncEdge a2Quiver k0 := ⟨(⟨0,by decide⟩,true),rfl⟩
lemma only0 (h : IncEdge a2Quiver k0) : h = h0 := by
  rcases h with ⟨⟨⟨i,p⟩,b⟩,q⟩
  change i < 1 at p
  have : i = 0 := by omega
  subst i; cases b
  · cases q
  · rfl
abbrev K2 := LinearMap.ker (A ex k0)
def kerIso : E (space K2) rat2Space where
  toFun x := (x.val.1 h0,x.val.2.2)
  invFun x := ⟨(fun _ => x.1,(0,x.2)),by apply LinearMap.mem_ker.mpr; exact ax2 k0 _⟩
  left_inv x := by
    have m := x.property
    change A ex k0 x.val = 0 at m
    rw [ax2] at m
    apply Subtype.ext
    refine Prod.ext (funext fun h => ?_) (Prod.ext m.symm rfl)
    rw [only0 h]
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end
end Nak
open Nak OMA.S_mo_362350

theorem OMA.solution : type_of% @OMA.S_mo_362350.main := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · intro Q V W r z σ m
    obtain ⟨⟨T,s⟩,a,b⟩ := existWord (Q:=Q) (W:=W) ⟨V,r⟩ (mm.mp m) σ
    exact ⟨T,s,a,mm.mpr b⟩
  · intro Q V T V' T' W r s r' s' z σ h a b
    exact uniqueWord a h b
  · intro Q V T W r s g z σ
    have e : sc (Q:=Q) 1 z = z := by funext l; simp [sc]
    have h := actBoth (framing g) one_ne_zero r s z σ
    rw [e] at h
    exact h
  · intro Q V T W r s t ht z σ
    exact actBoth (scale Q W t) ht r s z σ
  · intro Q V T W r s t ht z σ
    exact actBoth (asym Q W ht) ht r s z σ
  · intro Q V T W r s z σ m v h
    exact reverseWord h (mm.mp m) v
  · obtain ⟨T,s,a,⟨e⟩⟩ := existsStep mx k0
    exact ⟨ex,T,s,mm.mpr mx,.cons _ _ _ _ ⟨T,s⟩ _ a (.nil _ _ _ (reflG s)),
      mm.mpr (keep a mx),by decide,by
        have h : adjCount a2Quiver k1 k0 = 1 := by decide +kernel
        change (1:ℚ) + (adjCount a2Quiver k1 k0 : ℚ) * 1 = 2
        rw [h]; norm_num,⟨qi (e.trans kerIso)⟩⟩
