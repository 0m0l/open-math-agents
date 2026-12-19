import OMAStatements.S_mo_208045
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

open OMA.S_mo_208045 Finset
namespace PlusProof
noncomputable section


variable {G H : Type} [Group G] [Group H]

lemma gc {S : G → Prop} {D : Subgroup' H} (f : G →* H)
    (h : ∀ x, S x → D.mem (f x)) {x} (hx : GenClosure S x) : D.mem (f x) := by
  induction hx with
  | of h' => exact h _ h'
  | one => rw [map_one]; exact D.one_mem
  | mul _ _ a b => rw [map_mul]; exact D.mul_mem a b
  | inv _ a => rw [map_inv]; exact D.inv_mem a

lemma gc' {S : G → Prop} {D : Subgroup' G}
    (h : ∀ x, S x → D.mem x) {x} (hx : GenClosure S x) : D.mem x :=
  gc (D := D) (MonoidHom.id G) h hx

lemma gen {A B : Subgroup' G} {a b} (ha : A.mem a) (hb : B.mem b) :
    (commSubgroup A B).mem (a*b*a⁻¹*b⁻¹) :=
  GenClosure.of ⟨a,b,ha,hb,rfl⟩

lemma cm {A B : Subgroup' G} {C D : Subgroup' H} (f : G →* H)
    (h : ∀ x, A.mem x → C.mem (f x)) (k : ∀ x, B.mem x → D.mem (f x))
    {x} (hx : (commSubgroup A B).mem x) : (commSubgroup C D).mem (f x) := by
  refine gc f ?_ hx
  rintro _ ⟨a,b,ha,hb,rfl⟩
  simp only [map_mul,map_inv]
  exact gen (h _ ha) (k _ hb)

lemma incl (A : Subgroup' G) (h : IsPerfect A) (x) (hx : A.mem x) :
    (perfectRadical G).mem x := GenClosure.of ⟨A,h,hx⟩

lemma perf (G : Type) [Group G] : IsPerfect (perfectRadical G) := by
  intro x hx
  refine gc' ?_ hx
  rintro y ⟨A,h,k⟩
  exact cm (MonoidHom.id G) (C := perfectRadical G) (D := perfectRadical G)
    (incl A h) (incl A h) (h y k)

def proj (G : Type) [Group G] : G →* QuillenPi1 G where
  toFun := Quotient.mk _
  map_one' := rfl
  map_mul' _ _ := rfl

lemma sur (q : QuillenPi1 G) : ∃ a : G, proj G a = q :=
  Quotient.exists_rep q

lemma ker (x : G) : proj G x = 1 ↔ (perfectRadical G).mem x := by
  rw [eq_comm]
  change Quotient.mk (cosetSetoid (perfectRadical G)) (1 : G) = Quotient.mk _ x ↔ _
  rw [Quotient.eq]
  change (perfectRadical G).mem (1⁻¹ * x) ↔ _
  simp

def pre (f : G →* H) (A : Subgroup' H) : Subgroup' G where
  mem x := A.mem (f x)
  one_mem := by rw [map_one]; exact A.one_mem
  mul_mem := by intro a b ha hb; rw [map_mul]; exact A.mul_mem ha hb
  inv_mem := by intro a ha; rw [map_inv]; exact A.inv_mem ha

def img (f : G →* H) (A : Subgroup' G) : Subgroup' H where
  mem y := ∃ x, A.mem x ∧ f x = y
  one_mem := ⟨1,A.one_mem,map_one f⟩
  mul_mem := by
    rintro _ _ ⟨x,h,rfl⟩ ⟨y,k,rfl⟩
    exact ⟨_,A.mul_mem h k,map_mul f x y⟩
  inv_mem := by
    rintro _ ⟨x,h,rfl⟩
    exact ⟨_,A.inv_mem h,map_inv f x⟩

lemma hypo (q : QuillenPi1 G) (hq : (perfectRadical _).mem q) : q = 1 := by
  let A := perfectRadical (QuillenPi1 G)
  let B := pre (proj G) A
  have sub : ∀ x, (perfectRadical G).mem x → B.mem x := by
    intro x h
    change A.mem (proj G x)
    rw [(ker x).mpr h]
    exact A.one_mem
  have pb : IsPerfect B := by
    intro x hx
    have aux : (img (proj G) (derivedSubgroup B)).mem (proj G x) := by
      refine gc' ?_ (perf _ _ (show A.mem (proj G x) from hx))
      rintro _ ⟨a,b,ha,hb,rfl⟩
      obtain ⟨u,rfl⟩ := sur a
      obtain ⟨v,rfl⟩ := sur b
      exact ⟨_,gen (A := B) (B := B) (a := u) (b := v) ha hb, by simp⟩
    obtain ⟨y,hy,e⟩ := aux
    have z := (ker (y⁻¹*x)).mp (by simp [e])
    have w : (derivedSubgroup B).mem (y⁻¹*x) :=
      cm (MonoidHom.id G) (C := B) (D := B) sub sub (perf G _ z)
    simpa using (derivedSubgroup B).mul_mem hy w
  obtain ⟨x,rfl⟩ := sur q
  exact (ker x).mpr (incl B pb x hq)

lemma abnil (h : ∀ a b : G, a*b = b*a) : IsNilpotentGroup G := by
  refine ⟨1, fun x hx => ?_⟩
  rw [lowerCentralSeries] at hx
  change GenClosure _ x at hx
  induction hx with
  | of u => obtain ⟨a,b,_,_,rfl⟩ := u; rw [h a b]; simp [mul_assoc]
  | one => rfl
  | mul _ _ a b => simp [a,b]
  | inv _ a => simp [a]

lemma nil (h : IsNilpotentGroup G) :
    (∀ x, (perfectRadical G).mem x → x = 1) ∧ IsNilpotentGroup (QuillenPi1 G) := by
  obtain ⟨n,h⟩ := h
  constructor
  · intro x hx
    apply h
    clear h
    induction n generalizing x with
    | zero => trivial
    | succ n ih =>
      rw [lowerCentralSeries]
      exact cm (MonoidHom.id G) (C := topSubgroup G) (D := lowerCentralSeries G n)
        (fun _ _ => trivial) ih (perf G x hx)
  · refine ⟨n, fun q hq => ?_⟩
    have hh : (img (proj G) (lowerCentralSeries G n)).mem q := by
      clear h
      induction n generalizing q with
      | zero => obtain ⟨x,rfl⟩ := sur q; exact ⟨x,trivial,rfl⟩
      | succ n ih =>
        rw [lowerCentralSeries] at hq ⊢
        refine gc' ?_ hq
        rintro _ ⟨a,b,_,hb,rfl⟩
        obtain ⟨u,rfl⟩ := sur a
        obtain ⟨v,hv,rfl⟩ := ih b hb
        exact ⟨_,gen (A := topSubgroup G) (a := u) trivial hv, by simp⟩
    obtain ⟨x,hx,rfl⟩ := hh
    rw [h x hx,map_one]

section Actions
variable {M : Type} [AddCommGroup M] (α : AddActionGroup G M)

lemma ag {S : M → Prop} {D : AddSubgroup' M}
    (h : ∀ x, S x → D.mem x) {x} (hx : AddGenClosure S x) : D.mem x := by
  induction hx with
  | of u => exact h _ u
  | zero => exact D.zero_mem
  | add _ _ u v => exact D.add_mem u v
  | neg _ u => exact D.neg_mem u

lemma diff (n : ℕ) (g : G) {m} (h : (modLCS α n).mem m) :
    (modLCS α (n+1)).mem (α.act g m - m) := by
  rw [modLCS]
  exact AddGenClosure.of ⟨g,m,h,rfl⟩

lemma trivialAct (h : ∀ g m, α.act g m = m) : IsNilpotentAction α := by
  refine ⟨1, fun m hm => ?_⟩
  rw [modLCS] at hm
  change AddGenClosure _ m at hm
  induction hm with
  | of u => obtain ⟨g,x,_,rfl⟩ := u; simp [h]
  | zero => rfl
  | add _ _ a b => simp [a,b]
  | neg _ a => simp [a]

lemma filt : IsNilpotentAction α ↔ HasCentralFiltration α := by
  constructor
  · rintro ⟨c,h⟩
    have d : ∀ k m, (modLCS α (k+1)).mem m → (modLCS α k).mem m := by
      intro k
      induction k with
      | zero => exact fun _ _ => trivial
      | succ k ih =>
        intro m hm
        rw [modLCS] at hm
        refine ag ?_ hm
        rintro _ ⟨g,x,hx,rfl⟩
        exact diff α _ g (ih x hx)
    refine ⟨c,fun i => modLCS α i.val,fun _ => trivial,h,fun k _ => d k,?_,
      fun k _ g _ => diff α k g⟩
    intro i g m hm
    simpa using (modLCS α i.val).add_mem (d _ _ (diff α i.val g hm)) hm
  · rintro ⟨c,F,h,z,_,_,s⟩
    have e : ∀ k (hk : k ≤ c) m, (modLCS α k).mem m →
        (F ⟨k,Nat.lt_succ_of_le hk⟩).mem m := by
      intro k
      induction k with
      | zero => exact fun _ m _ => h m
      | succ k ih =>
        intro hk m hm
        rw [modLCS] at hm
        refine ag ?_ hm
        rintro _ ⟨g,x,hx,rfl⟩
        exact s k hk g x (ih (by omega) x hx)
    exact ⟨c,fun m hm => z m (e c le_rfl m hm)⟩

lemma rigid (hp : IsPerfect (topSubgroup G)) :
    IsNilpotentAction α ↔ ∀ g m, α.act g m = m := by
  refine ⟨?_,trivialAct α⟩
  rintro ⟨n,h⟩ g m
  apply sub_eq_zero.mp
  apply h
  clear h
  induction n generalizing g m with
  | zero => trivial
  | succ n ih =>
    let D := modLCS α (n+1)
    have u := hp g trivial
    change GenClosure _ g at u
    induction u generalizing m with
    | one => rw [α.act_one,sub_self]; exact D.zero_mem
    | @mul a b _ _ ha hb =>
      rw [α.act_mul]
      simpa using D.add_mem (ha (α.act b m)) (hb m)
    | @inv a _ ha =>
      have t := D.neg_mem (ha (α.act a⁻¹ m))
      rwa [← α.act_mul,mul_inv_cancel,α.act_one,neg_sub] at t
    | of u =>
      obtain ⟨a,b,_,_,rfl⟩ := u
      let x := α.act (a⁻¹*b⁻¹) m
      have e : α.act b (α.act a x) = m := by
        simp [x,← α.act_mul,α.act_one]
      let f : G → M →+ M := fun y => AddMonoidHom.mk' (α.act y) (α.act_add y)
      have t := D.add_mem (diff α n a (ih b x)) (D.neg_mem (diff α n b (ih a x)))
      have sub (y : G) (v w : M) : α.act y (v-w) = α.act y v - α.act y w :=
        map_sub (f y) v w
      rw [sub,sub] at t
      have eq : α.act (a*b*a⁻¹*b⁻¹) m - m =
          (α.act a (α.act b x) - α.act a x - (α.act b x - x)) +
          -(α.act b (α.act a x) - α.act b x - (α.act a x - x)) := by
        rw [e, mul_assoc (a*b),α.act_mul,α.act_mul a b]
        dsimp only [x]
        abel
      rwa [eq]
end Actions

section Chains
variable {X Y M : Type} [AddCommGroup M]

def mk (l : List (ℤ × X)) : FreeAb X := Quotient.mk _ l
def unitC (x : X) := mk [(1,x)]

lemma mk_cons (k : ℤ) (x : X) (l : List (ℤ × X)) :
    mk ((k,x)::l) = k • unitC x + mk l := by
  have t : ∀ n : ℕ, (n : ℤ) • unitC x = mk [(n,x)] := by
    intro n
    induction n with
    | zero =>
      rw [Nat.cast_zero,zero_smul]
      apply Quotient.sound
      intro y
      simp [evalChain]
    | succ n ih =>
      rw [Nat.cast_succ,add_smul,ih,one_smul]
      apply Quotient.sound
      intro y
      by_cases h : y = x <;> simp [evalChain,h]
  have z : k • unitC x = mk [(k,x)] := by
    cases k with
    | ofNat n => exact t n
    | negSucc n =>
      rw [Int.negSucc_eq,neg_smul,← Nat.cast_succ,t]
      rfl
  rw [z]
  rfl

lemma chain_ind {P : FreeAb X → Prop} (z : P 0)
    (a : ∀ x y, P x → P y → P (x+y)) (s : ∀ k : ℤ, ∀ x, P x → P (k • x))
    (u : ∀ x, P (unitC x)) (c : FreeAb X) : P c := by
  refine Quotient.inductionOn c ?_
  intro l
  change P (mk l)
  induction l with
  | nil => exact z
  | cons p l ih =>
    obtain ⟨k,x⟩ := p
    rw [mk_cons]
    exact a _ _ (s k _ (u x)) ih

def extC (f : X → List (ℤ × Y)) : FreeAb X →+ FreeAb Y :=
  AddMonoidHom.mk' (freeAbExtend f) (by
    intro x y
    refine Quotient.inductionOn₂ x y ?_
    intro l r
    change mk (listExtend f (l ++ r)) = mk (listExtend f l ++ listExtend f r)
    congr 1
    induction l with
    | nil => rfl
    | cons p l ih => obtain ⟨k,x⟩ := p; simp [listExtend,ih])

lemma ext_u (f : X → List (ℤ × Y)) (x : X) : extC f (unitC x) = mk (f x) := by
  change mk (listExtend f [(1,x)]) = _
  simp [listExtend]

def liftC (f : X → FreeAb Y) : FreeAb X →+ FreeAb Y :=
  extC (fun x => Quotient.out (f x))

lemma lift_u (f : X → FreeAb Y) (x : X) : liftC f (unitC x) = f x := by
  rw [liftC,ext_u]
  exact Quotient.out_eq _

def D (n : ℕ) : BarChain G (n+1) →+ BarChain G n := extC (barBoundaryList n)
def F (f : G → H) (n : ℕ) : BarChain G n →+ BarChain H n :=
  extC (fun t => [(1,fun i => f (t i))])

omit [Group G] [Group H] in
lemma F_u (f : G → H) (n : ℕ) (t : Fin n → G) :
    F f n (unitC t) = unitC (fun i => f (t i)) := ext_u _ _

lemma D_u (n : ℕ) (t : Fin (n+1) → G) :
    D n (unitC t) = mk (barBoundaryList n t) := ext_u _ _

def pairC (x y : G) := unitC (![x,y] : Fin 2 → G)
def single (x : G) := unitC (fun _ : Fin 1 => x)

lemma D_pair (x y : G) : D 1 (pairC x y) = single x - single (x*y) + single y := by
  rw [pairC,D_u]
  have e (i : Fin 3) : barFace 1 i (![x,y] : Fin 2 → G) =
      fun _ => ![y,x*y,x] i := by
    funext j
    fin_cases i <;> fin_cases j <;> rfl
  simp only [barBoundaryList,barBoundaryList.go,e]
  change mk [(1,fun _ : Fin 1 => x),(-1,fun _ : Fin 1 => x*y),(1,fun _ : Fin 1 => y)] = _
  rw [mk_cons,mk_cons,one_smul,neg_one_smul]
  unfold single unitC
  abel

lemma D_three (x y z : G) :
    D 2 (unitC (![x,y,z] : Fin 3 → G)) =
      -pairC x y + (pairC x (y*z) + (-pairC (x*y) z + pairC y z)) := by
  rw [D_u]
  have e (i : Fin 4) : barFace 2 i (![x,y,z] : Fin 3 → G) =
      ![![y,z],![x*y,z],![x,y*z],![x,y]] i := by
    funext j
    fin_cases i <;> fin_cases j <;> rfl
  simp only [barBoundaryList,barBoundaryList.go,e]
  change mk [(-1,![x,y]),(1,![x,y*z]),(-1,![x*y,z]),(1,![y,z])] = _
  rw [mk_cons,mk_cons,mk_cons,one_smul,neg_one_smul,neg_one_smul]
  rfl
end Chains

abbrev P (G : Type) [Group G] := SubgroupCarrier (perfectRadical G)

lemma perfectP : IsPerfect (topSubgroup (P G)) := by
  let f : P G →* G := ⟨⟨fun x => x.val,rfl⟩,fun _ _ => rfl⟩
  intro x _
  have hx : (img f (derivedSubgroup (topSubgroup (P G)))).mem x.val := by
    refine gc' ?_ (perf G _ x.property)
    rintro _ ⟨a,b,ha,hb,rfl⟩
    exact ⟨_,gen (A := topSubgroup (P G)) (B := topSubgroup (P G))
      (a := ⟨a,ha⟩) (b := ⟨b,hb⟩) trivial trivial,rfl⟩
  obtain ⟨y,h,e⟩ := hx
  exact (Subtype.ext (show y.val = x.val from e) : y = x) ▸ h

lemma H1 (hp : IsPerfect (topSubgroup G)) (x : GroupHomology G 1) : x = 0 := by
  let B := (D (G := G) 1).range
  let f := QuotientAddGroup.mk' B
  have mul (a b : G) : f (single (a*b)) = f (single a) + f (single b) := by
    have t : f (D 1 (pairC a b)) = 0 :=
      (QuotientAddGroup.eq_zero_iff _).mpr ⟨_,rfl⟩
    rw [D_pair,map_add,map_sub] at t
    exact sub_eq_zero.mp (by rw [← neg_eq_zero,← t]; abel)
  have one : f (single (1 : G)) = 0 := by
    simpa using (mul 1 1).symm
  have inv (a : G) : f (single a⁻¹) = -f (single a) := by
    apply eq_neg_of_add_eq_zero_left
    rw [← mul,inv_mul_cancel,one]
  have zero (c : BarChain G 1) : f c = 0 := by
    refine chain_ind (P := fun c => f c = 0) (map_zero f) ?_ ?_ ?_ c
    · intro a b ha hb; simp [ha,hb]
    · intro k a ha; simp [ha]
    · intro t
      rw [show t = fun _ => t 0 from funext fun i => congrArg t (Subsingleton.elim _ _)]
      change f (single (t 0)) = 0
      suffices ∀ a : G, f (single a) = 0 from this _
      intro a
      have u := hp a trivial
      change GenClosure _ a at u
      induction u with
      | one => exact one
      | of h => obtain ⟨b,d,_,_,rfl⟩ := h; simp only [mul,inv]; abel
      | mul _ _ h k => rw [mul,h,k,zero_add]
      | inv _ h => rw [inv,h,neg_zero]
  refine Quotient.inductionOn x ?_
  intro c
  apply Quotient.sound
  change c.val - 0 ∈ B
  rw [sub_zero]
  exact (QuotientAddGroup.eq_zero_iff _).mp (zero _)

section Prism
variable {n : ℕ}

def getN (t : Fin n → G) (j : ℕ) := if h : j < n then t ⟨j,h⟩ else 1

def face (n j : ℕ) (t : Fin (n+1) → G) (l : Fin n) : G :=
  if l.val+1 < j then getN t l.val
  else if l.val+1 = j then getN t l.val * getN t (l.val+1)
  else getN t (l.val+1)

lemma face_eq (t : Fin (n+1) → G) (i : Fin (n+2)) :
    barFace n i t = face n i.val t := by
  funext l
  unfold barFace face getN
  split_ifs <;> first | rfl | omega | (congr 2 <;> apply Fin.ext <;> dsimp <;> omega)

lemma Du (t : Fin (n+1) → G) :
    D n (unitC t) = ∑ j ∈ range (n+2), signInt j • unitC (face n j t) := by
  rw [D_u]
  suffices ∀ k (h : k ≤ n+2), mk (barBoundaryList.go n t k h) =
      ∑ j ∈ range k, signInt j • unitC (face n j t) from this _ _
  intro k h
  induction k with
  | zero => rw [sum_range_zero]; rfl
  | succ k ih => rw [barBoundaryList.go,mk_cons,ih,face_eq,sum_range_succ,add_comm]

def C (p a : G) := p*a*p⁻¹

def ins (p : G) (i : ℕ) (t : Fin n → G) (l : Fin (n+1)) :=
  if l.val < i then C p (getN t l.val) else if l.val = i then p else getN t (l.val-1)

lemma gi (p : G) (i : ℕ) (t : Fin n → G) (k : ℕ) (h : k < n+1) :
    getN (ins p i t) k =
      if k < i then C p (getN t k) else if k = i then p else getN t (k-1) := by
  rw [getN,dif_pos h]; rfl

lemma gf (t : Fin (n+1) → G) (j k : ℕ) (h : k < n) :
    getN (face n j t) k =
      if k+1 < j then getN t k else if k+1 = j then getN t k * getN t (k+1)
      else getN t (k+1) := by
  rw [getN,dif_pos h]; rfl

lemma left (p : G) (t : Fin (n+1) → G) (i j : ℕ) (hi : i ≤ n) (h : j ≤ i) :
    face (n+1) j (ins p (i+1) t) = ins p i (face n j t) := by
  funext l
  rw [face,gi _ _ _ _ (by omega),gi _ _ _ _ (by omega),ins]
  split_ifs <;> try omega
  all_goals first | rfl | rw [gf _ _ _ (by omega)]
  all_goals split_ifs <;> first | rfl | omega | (solve | simp [C,mul_assoc]) | (congr 1; omega)

lemma right (p : G) (t : Fin (n+1) → G) (i j : ℕ) (h : i < j) (hj : j ≤ n+1) :
    face (n+1) (j+1) (ins p i t) = ins p i (face n j t) := by
  funext l
  rw [face,gi _ _ _ _ (by omega),gi _ _ _ _ (by omega),ins]
  split_ifs <;> try omega
  all_goals first | rfl | rw [gf _ _ _ (by omega)]
  all_goals split_ifs <;> first | rfl | omega | (congr 2; omega)

lemma middle (p : G) (t : Fin n → G) (i : ℕ) (_hi : i < n) :
    face n (i+1) (ins p i t) = face n (i+1) (ins p (i+1) t) := by
  funext l
  simp only [face,gi _ _ _ l.val (by omega : l.val < n+1),
    gi _ _ _ (l.val+1) (by omega : l.val+1 < n+1)]
  split_ifs <;> first | rfl | omega | simp [C,mul_assoc]

lemma startF (p : G) (t : Fin n → G) : face n 0 (ins p 0 t) = t := by
  funext l
  simp [face,getN,ins,l.isLt]

lemma endF (p : G) (t : Fin n → G) :
    face n (n+1) (ins p n t) = fun k => C p (t k) := by
  funext l
  rw [face,if_pos (by omega),gi _ _ _ _ (by omega),if_pos l.isLt,getN,dif_pos l.isLt]

variable {M : Type} [AddCommGroup M]
lemma cut (f : ℕ → M) (k : ℕ) (hk : k ≤ n) :
    ∑ i ∈ range (n+1), f i = f k + ∑ i ∈ range n, if i < k then f i else f (i+1) := by
  induction n with
  | zero => obtain rfl : k = 0 := (by omega); simp
  | succ n ih =>
    by_cases h : k = n+1
    · subst k
      rw [sum_range_succ,add_comm]
      congr 1
      exact sum_congr rfl fun i hi => (if_pos (mem_range.mp hi)).symm
    rw [sum_range_succ,ih (by omega),sum_range_succ,if_neg (by omega),add_assoc]

lemma grid (k : ℕ) (A B : ℕ → ℕ → M)
    (l : ∀ i j, i < k → j ≤ i → A (i+1) j = -B i j)
    (r : ∀ i j, i < j → j ≤ k → A i (j+1) = -B i j)
    (d : ∀ i, i < k → A i (i+1) = -A (i+1) (i+1)) :
    (∑ i ∈ range (k+1), ∑ j ∈ range (k+2), A i j) +
      (∑ j ∈ range (k+1), ∑ i ∈ range k, B i j) = A 0 0 + A k (k+1) := by
  let R (i j : ℕ) := if j < i then A i j else if j = i then 0 else A i (j+1)
  have row (i : ℕ) (hi : i ∈ range (k+1)) :
      ∑ j ∈ range (k+2), A i j = (A i i + A i (i+1)) + ∑ j ∈ range (k+1), R i j := by
    rw [cut (A i) i (by have := mem_range.mp hi; omega),add_assoc]
    congr 1
    conv => rhs; lhs; rw [← sum_ite_eq' (range (k+1)) i (fun j => A i (j+1)) |>.trans (if_pos hi)]
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    unfold R
    by_cases h : j = i
    · subst j; simp
    simp [h]
  have col (j : ℕ) (hj : j ∈ range (k+1)) :
      ∑ i ∈ range (k+1), R i j = -∑ i ∈ range k, B i j := by
    have hj' := mem_range.mp hj
    rw [cut (fun i => R i j) j (by omega),show R j j = 0 by simp [R],zero_add,
      ← sum_neg_distrib]
    apply sum_congr rfl
    intro i hi
    by_cases h : i < j
    · rw [if_pos h]
      simp only [R,if_neg (by omega : ¬ j < i),if_neg (by omega : j ≠ i)]
      exact r i j h (by omega)
    rw [if_neg h]
    unfold R
    rw [if_pos (by omega)]
    exact l i j (mem_range.mp hi) (by omega)
  rw [sum_congr rfl row,sum_add_distrib,sum_comm (f := R),sum_congr rfl col,
    sum_neg_distrib,neg_add_cancel_right]
  rw [sum_add_distrib,sum_range_succ' (fun i => A i i),sum_range_succ (fun i => A i (i+1)),
    sum_congr (s₁ := range k) (f := fun i => A i (i+1)) rfl
      (fun i hi => d i (mem_range.mp hi)),sum_neg_distrib]
  abel

lemma sign_next (i : ℕ) : signInt (i+1) = -signInt i := by
  unfold signInt
  split_ifs <;> omega

lemma sign_sq (i : ℕ) : signInt i * signInt i = 1 := by
  unfold signInt
  split <;> rfl

def S (p : G) (n : ℕ) : BarChain G n →+ BarChain G (n+1) :=
  liftC (fun t => ∑ i ∈ range (n+1), signInt i • unitC (ins p i t))

lemma Su (p : G) (t : Fin n → G) :
    S p n (unitC t) = ∑ i ∈ range (n+1), signInt i • unitC (ins p i t) := lift_u _ _

lemma prism (p : G) (t : Fin (n+1) → G) :
    D (n+1) (S p (n+1) (unitC t)) + S p n (D n (unitC t)) =
      unitC t - F (C p) (n+1) (unitC t) := by
  let A (i j : ℕ) := (signInt i * signInt j) • unitC (face (n+1) j (ins p i t))
  let B (i j : ℕ) := (signInt j * signInt i) • unitC (ins p i (face n j t))
  have h := grid (n+1) A B (by
    intro i j hi hj
    dsimp [A,B]
    rw [left p t i j (by omega) hj,sign_next,neg_mul,neg_smul,mul_comm]) (by
    intro i j hi hj
    dsimp [A,B]
    rw [right p t i j hi hj,sign_next,mul_neg,neg_smul,mul_comm]) (by
    intro i hi
    dsimp [A]
    rw [middle p t i hi, sign_sq,sign_next,mul_neg,sign_sq,neg_smul])
  simp only [Su,Du,map_sum,map_zsmul,Finset.smul_sum,smul_smul,F_u]
  refine h.trans ?_
  unfold A
  rw [startF,endF,sign_sq,sign_next (n+1),mul_neg,sign_sq,neg_smul,one_smul,one_smul,sub_eq_add_neg]

lemma homot (p : G) (c : BarChain G (n+1)) :
    D (n+1) (S p (n+1) c) + S p n (D n c) = c - F (C p) (n+1) c := by
  induction c using chain_ind with
  | z => simp
  | a x y hx hy => simp only [map_add]; rw [add_add_add_comm,hx,hy]; abel
  | s k x hx => rw [map_zsmul,map_zsmul,map_zsmul,map_zsmul,← smul_add,hx,smul_sub,map_zsmul]
  | u t => exact prism p t

lemma inner (p : G) (c : BarCycle G n) :
    IsBarBoundary n (F (C p) n c.val - c.val) := by
  cases n with
  | zero =>
    have e : ∀ x : BarChain G 0, F (C p) 0 x = x := by
      intro x
      induction x using chain_ind with
      | z => exact map_zero _
      | a _ _ h k => rw [map_add,h,k]
      | s _ _ h => rw [map_zsmul,h]
      | u t => rw [F_u]; exact congrArg unitC (Subsingleton.elim _ _)
    rw [e,sub_self]
    exact ⟨0,rfl⟩
  | succ n =>
    have h := homot p c.val
    rw [show D n c.val = 0 from c.property,map_zero,add_zero] at h
    refine ⟨-S p (n+1) c.val,?_⟩
    change D (n+1) _ = _
    rw [map_neg,h,neg_sub]
end Prism

lemma actInner (n : ℕ) (g : G) (p : P G) (h : conjOnPerfectRadical g = C p)
    (x : GroupHomology (P G) n) : (conjHomologyAction G n).act g x = x := by
  refine Quotient.inductionOn x ?_
  intro c
  apply Quotient.sound
  change IsBarBoundary n (F (conjOnPerfectRadical g) n c.val - c.val)
  rw [h]
  exact inner p c

lemma sufficient (hn : IsNilpotentGroup (QuillenPi1 G))
    (h : ∀ g : G, ∃ p : G, (perfectRadical G).mem p ∧
      ∀ a : G, (perfectRadical G).mem a → g*a*g⁻¹ = p*a*p⁻¹) :
    (∀ n g x, (conjHomologyAction G n).act g x = x) ∧ IsNilpotentBGPlus G := by
  have t (n : ℕ) (g : G) : ∀ x, (conjHomologyAction G n).act g x = x := by
    obtain ⟨p,hp,e⟩ := h g
    exact actInner n g ⟨p,hp⟩ (funext fun a => Subtype.ext (e _ a.property))
  exact ⟨t,hn,fun n => trivialAct _ (t n)⟩

section Example
open Matrix MatrixGroups
abbrev V := Fin 2 → ℚ
abbrev L := SpecialLinearGroup (Fin 2) ℚ

lemma slperfect : IsPerfect (topSubgroup L) := by
  let B := derivedSubgroup (topSubgroup L)
  let T : Subgroup L := ⟨⟨⟨B.mem,B.mul_mem⟩,B.one_mem⟩,B.inv_mem⟩
  have ht : commutator L ≤ T := by
    rw [commutator_eq_closure,Subgroup.closure_le]
    rintro _ ⟨a,b,rfl⟩
    rw [commutatorElement_def]
    exact gen (A := topSubgroup L) (B := topSubgroup L) trivial trivial
  have e : commutator L = ⊤ :=
    SL2.commutator_eq_top (a := (2 : ℚ)) (by norm_num) (by norm_num)
  rw [e] at ht
  exact fun a _ => ht (Subgroup.mem_top a)

def lin (s : ℚˣ) (A : L) (v : V) : V := s.val • (A.val *ᵥ v)

lemma comp (s t : ℚˣ) (A B : L) (v : V) :
    lin (s*t) (A*B) v = lin s A (lin t B v) := by
  simp [lin,mulVec_smul,mulVec_mulVec,smul_smul]

lemma lid (v : V) : lin 1 1 v = v := by simp [lin]
lemma ladd (s : ℚˣ) (A : L) (v w : V) :
    lin s A (v+w) = lin s A v + lin s A w := by simp [lin,mulVec_add,smul_add]
lemma lzero (s : ℚˣ) (A : L) : lin s A 0 = 0 := by simp [lin]

structure E where
  s : ℚˣ
  a : L
  v : V

instance eOne : One E := ⟨ ⟨1,1,0⟩⟩
instance eMul : Mul E := ⟨fun x y => ⟨x.s*y.s,x.a*y.a,x.v + lin x.s x.a y.v⟩⟩
instance eInv : Inv E := ⟨fun x => ⟨x.s⁻¹,x.a⁻¹,-lin x.s⁻¹ x.a⁻¹ x.v⟩⟩
lemma emul (x y : E) : x*y = ⟨x.s*y.s,x.a*y.a,x.v + lin x.s x.a y.v⟩ := rfl
lemma eone : (1 : E) = ⟨1,1,0⟩ := rfl
lemma einv (x : E) : x⁻¹ = ⟨x.s⁻¹,x.a⁻¹,-lin x.s⁻¹ x.a⁻¹ x.v⟩ := rfl

instance : Group E where
  mul_assoc x y z := by simp [emul,mul_assoc,comp,ladd,add_assoc]
  one_mul x := by simp [emul,eone,lid]
  mul_one x := by simp [emul,eone,lzero]
  inv_mul_cancel x := by simp [emul,eone,einv]

def scale : E →* ℚˣ where
  toFun := E.s
  map_one' := rfl
  map_mul' _ _ := rfl

def rot : L →* E where
  toFun A := ⟨1,A,0⟩
  map_one' := rfl
  map_mul' A B := by
    change E.mk 1 _ 0 = E.mk (1*1) _ (0 + lin 1 A 0)
    simp [lzero]

def tr (v : V) : E := ⟨1,1,v⟩
def dil (s : ℚˣ) : E := ⟨s,1,0⟩

lemma tr_add (v w : V) : tr v * tr w = tr (v+w) := by
  change E.mk (1*1) (1*1) (v + lin 1 1 w) = _
  simp [lid,tr]

lemma scaleP (x : P E) : x.val.s = 1 := by
  have hx := perf E _ x.property
  change GenClosure _ x.val at hx
  suffices ∀ y : E, (derivedSubgroup (perfectRadical E)).mem y → scale y = 1 from this _ hx
  intro y h
  change GenClosure _ y at h
  induction h with
  | of u => obtain ⟨a,b,_,_,rfl⟩ := u; simp [mul_assoc]
  | one => exact map_one _
  | mul _ _ a b => rw [map_mul,a,b,mul_one]
  | inv _ a => rw [map_inv,a,inv_one]

lemma qrot (A : L) : proj E (rot A) = 1 := by
  let B := img rot (topSubgroup L)
  have hp : IsPerfect B := by
    rintro _ ⟨a,h,rfl⟩
    have h' : ∀ a, (topSubgroup L).mem a → B.mem (rot a) := fun a k => ⟨a,k,rfl⟩
    exact cm rot h' h' (slperfect a h)
  exact (ker _).mpr (incl B hp _ ⟨A,trivial,rfl⟩)

lemma qtr (v : V) : proj E (tr v) = 1 := by
  let A : L := ⟨-(1 : Matrix (Fin 2) (Fin 2) ℚ),by simp [Matrix.det_neg]⟩
  let w := (2 : ℚ)⁻¹ • v
  have neg : lin 1 A w = -w := by
    simp [lin,A,neg_mulVec]
  have e : rot A * tr w = tr (-w) * rot A := by
    change E.mk (1*1) (A*1) (0+lin 1 A w) = E.mk (1*1) (1*A) (-w+lin 1 1 0)
    simp [neg,lzero]
  have t := congrArg (proj E) e
  rw [map_mul,map_mul,qrot,one_mul,mul_one] at t
  have vv : v = w+w := by
    rw [← two_smul ℚ w]
    simp [w,smul_smul]
  rw [vv,← tr_add,map_mul]
  conv => lhs; lhs; rw [t]
  rw [← map_mul,tr_add,neg_add_cancel]
  exact map_one (proj E)

lemma abex (x y : QuillenPi1 E) : x*y = y*x := by
  have e (a : E) : proj E a = proj E (dil a.s) := by
    have d : tr a.v * rot a.a * dil a.s = a := by
      change tr a.v * E.mk 1 a.a 0 * dil a.s = a
      simp [emul,tr,dil,lzero]
    exact (congrArg (proj E) d).symm.trans (by simp only [map_mul,qtr,qrot,one_mul])
  obtain ⟨a,rfl⟩ := sur x
  obtain ⟨b,rfl⟩ := sur y
  rw [e a,e b,← map_mul,← map_mul]
  simp [emul,dil,lzero,mul_comm a.s b.s]

def T (v : V) : P E := ⟨tr v,(ker _).mp (qtr v)⟩

def area (v w : V) : ℚ := v 0 * w 1 - v 1 * w 0

lemma invariant (A : L) (v w : V) :
    area (lin 1 A v) (lin 1 A w) = area v w := by
  have h := A.property
  change Matrix.det A.val = 1 at h
  rw [det_fin_two] at h
  calc
    _ = (A.val 0 0 * A.val 1 1 - A.val 0 1 * A.val 1 0) * area v w := by
      simp [lin,area,mulVec,dotProduct,Fin.sum_univ_two]
      ring
    _ = _ := by rw [h,one_mul]

def vec (x : P E) := x.val.v
def op (x : P E) := lin 1 x.val.a

lemma vecmul (x y : P E) : vec (x*y) = vec x + op x (vec y) := by
  change x.val.v + lin x.val.s x.val.a y.val.v = _
  rw [scaleP]; rfl

lemma opmul (x y : P E) (v : V) : op (x*y) v = op x (op y v) := by
  unfold op
  rw [← comp,one_mul]
  rfl

def areaC (x y : P E) := area (vec x) (op x (vec y))

lemma cocycle (x y z : P E) :
    -areaC x y + (areaC x (y*z) + (-areaC (x*y) z + areaC y z)) = 0 := by
  have addL (a b c : V) : area (a+b) c = area a c + area b c := by simp [area]; ring
  have addR (a b c : V) : area a (b+c) = area a b + area a c := by simp [area]; ring
  have keep (v w) : area (op x v) (op x w) = area v w := invariant _ _ _
  have add (v w) : op x (v+w) = op x v + op x w := ladd _ _ _ _
  unfold areaC
  rw [vecmul,vecmul,opmul,add,addL,addR,keep]
  ring

def two : ℚˣ := Units.mk0 2 (by norm_num)
def g := dil two

lemma cvec (x : P E) : vec (conjOnPerfectRadical g x) = (2 : ℚ) • vec x := by
  change (g * x.val * g⁻¹).v = _
  simp [g,dil,emul,einv,lin,vec,two]

lemma cop (x : P E) : op (conjOnPerfectRadical g x) = op x := by
  change lin 1 (g * x.val * g⁻¹).a = _
  simp [g,dil,emul,einv,op]

lemma scaleC (x y : P E) :
    areaC (conjOnPerfectRadical g x) (conjOnPerfectRadical g y) = 4 * areaC x y := by
  unfold areaC
  rw [cvec,cvec,cop]
  have h (v : V) : op x ((2 : ℚ) • v) = (2 : ℚ) • op x v := by
    simp [op,lin,mulVec_smul]
  rw [h]
  simp [area]
  ring

section Eval
variable {X : Type}
def value (f : X → ℚ) : List (ℤ × X) → ℚ
  | [] => 0
  | (k,x)::xs => k • f x + value f xs

lemma value_sum (f : X → ℚ) (l : List (ℤ × X)) (U : Finset X)
    (h : ∀ p ∈ l, p.2 ∈ U) :
    value f l = ∑ x ∈ U, evalChain l x • f x := by
  classical
  induction l with
  | nil => simp [value,evalChain]
  | cons p l ih =>
    obtain ⟨k,y⟩ := p
    have hy : y ∈ U := h (k,y) (by simp)
    rw [value,ih (fun q hq => h q (List.mem_cons_of_mem _ hq))]
    simp only [evalChain,add_smul,sum_add_distrib,ite_smul,zero_smul]
    simp [hy]

def evaluate (f : X → ℚ) : FreeAb X →+ ℚ :=
  AddMonoidHom.mk' (Quotient.lift (value f) (by
    classical
    intro l r e
    let U := (l.map Prod.snd ++ r.map Prod.snd).toFinset
    rw [value_sum f l U (fun p hp => List.mem_toFinset.mpr
      (List.mem_append_left _ (List.mem_map_of_mem hp))),
      value_sum f r U (fun p hp => List.mem_toFinset.mpr
      (List.mem_append_right _ (List.mem_map_of_mem hp)))]
    exact sum_congr rfl fun x _ => by rw [e x])) (by
      intro a b
      refine Quotient.inductionOn₂ a b ?_
      intro l r
      change value f (l ++ r) = value f l + value f r
      induction l with
      | nil => simp [value]
      | cons p l ih => obtain ⟨k,x⟩ := p; simp [value,ih,add_assoc])

lemma eval_u (f : X → ℚ) (x : X) : evaluate f (unitC x) = f x := by
  change value f [(1,x)] = f x
  simp [value]
end Eval

def measureC : BarChain (P E) 2 →+ ℚ := evaluate (fun t => areaC (t 0) (t 1))

lemma measure_pair (x y : P E) : measureC (pairC x y) = areaC x y := by
  rw [measureC,pairC,eval_u]
  rfl

lemma kills (b : BarChain (P E) 3) : measureC (D 2 b) = 0 := by
  induction b using chain_ind with
  | z => simp
  | a _ _ h k => rw [map_add,map_add,h,k,zero_add]
  | s _ _ h => rw [map_zsmul,map_zsmul,h,smul_zero]
  | u t =>
    have e : t = ![t 0,t 1,t 2] := by funext i; fin_cases i <;> rfl
    rw [e,D_three]
    simp only [map_add,map_neg,measure_pair,cocycle]

lemma scales (b : BarChain (P E) 2) :
    measureC (F (conjOnPerfectRadical g) 2 b) = 4 * measureC b := by
  induction b using chain_ind with
  | z => simp
  | a _ _ h k => rw [map_add,map_add,h,k,map_add,mul_add]
  | s _ _ h => rw [map_zsmul,map_zsmul,h,map_zsmul]; simp [mul_left_comm]
  | u t => rw [F_u,measureC,eval_u,eval_u]; exact scaleC _ _

def measureH : GroupHomology (P E) 2 →+ ℚ :=
  AddMonoidHom.mk' (Quotient.lift (fun c : BarCycle (P E) 2 => measureC c.val) (by
    rintro x y ⟨b,hb⟩
    apply sub_eq_zero.mp
    rw [← map_sub,← hb]
    exact kills b)) (by
      intro x y
      refine Quotient.inductionOn₂ x y ?_
      intro a b
      exact map_add measureC a.val b.val)

lemma scalesH (x : GroupHomology (P E) 2) :
    measureH ((conjHomologyAction E 2).act g x) = 4 * measureH x := by
  refine Quotient.inductionOn x ?_
  intro c
  exact scales c.val

lemma witness : ∃ x : GroupHomology (P E) 2, measureH x ≠ 0 := by
  let a := T ![1,0]
  let b := T ![0,1]
  have e : a*b = b*a := by
    apply Subtype.ext
    change tr _ * tr _ = tr _ * tr _
    rw [tr_add,tr_add,add_comm]
  have hc : IsBarCycle 2 (pairC a b - pairC b a) := by
    change D 1 (pairC a b - pairC b a) = 0
    rw [map_sub,D_pair,D_pair,e]
    abel
  refine ⟨Quotient.mk _ ⟨_,hc⟩,?_⟩
  change measureC (pairC a b - pairC b a) ≠ 0
  rw [map_sub,measure_pair,measure_pair]
  change area ![1,0] (lin 1 1 ![0,1]) - area ![0,1] (lin 1 1 ![1,0]) ≠ 0
  norm_num [lid,area]

lemma bad : ¬ IsNilpotentAction (conjHomologyAction E 2) := by
  rintro ⟨n,h⟩
  have t : ∃ x, (modLCS (conjHomologyAction E 2) n).mem x ∧ measureH x ≠ 0 := by
    clear h
    induction n with
    | zero => obtain ⟨x,hx⟩ := witness; exact ⟨x,trivial,hx⟩
    | succ n ih =>
      obtain ⟨x,hx,e⟩ := ih
      refine ⟨_,diff _ n g hx,?_⟩
      rw [map_sub,scalesH]
      have hh : 4 * measureH x - measureH x = 3 * measureH x := by ring
      rw [hh]
      exact mul_ne_zero (by norm_num) e
  obtain ⟨x,hx,e⟩ := t
  exact e (by rw [h _ hx,map_zero])
end Example
end
end PlusProof

open PlusProof

theorem OMA.solution : type_of% @OMA.S_mo_208045.main := by
  refine ⟨?_,?_,?_,⟨?_,?_⟩,?_,?_,?_⟩
  · intro G _
    exact ⟨perf G,incl,hypo⟩
  · intro G _
    exact ⟨fun n p hp => actInner n p ⟨p,hp⟩ rfl,H1 perfectP⟩
  · intro Q _ M _ α
    exact filt α
  · intro G _ h
    obtain ⟨z,t⟩ := nil h
    refine ⟨z,(sufficient t ?_).2⟩
    intro g
    refine ⟨1,(perfectRadical G).one_mem,?_⟩
    intro a ha
    simp [z a ha]
  · intro G _ h
    have allP (x : G) := incl (topSubgroup G) h x trivial
    have z (q : QuillenPi1 G) : q = 1 := by
      obtain ⟨x,rfl⟩ := sur q
      exact (ker x).mpr (allP x)
    exact ⟨z,(sufficient ⟨0,fun q _ => z q⟩ (fun g => ⟨g,allP g,fun _ _ => rfl⟩)).2⟩
  · intro G _ h t
    exact sufficient h t
  · intro G _ h M _ α
    exact rigid α h
  · exact ⟨E,inferInstance,abex,abnil abex,bad,fun h => bad (h.2 2)⟩
