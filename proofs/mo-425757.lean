import OMAStatements.S_mo_425757
import Mathlib

open OMA.S_mo_425757
namespace H425
abbrev e := piW2 0 0
def S (i : Bool) := if i then s1W2 else s0W2
abbrev m := mulW2
abbrev l := lenW2
abbrev d := detValW2
abbrev iv := invW2

lemma ma (x y z : W2) : m (m x y) z = m x (m y z) := by
  rcases x with ⟨_|_,a,b⟩ <;> rcases y with ⟨_|_,c,f⟩ <;>
    rcases z with ⟨_|_,g,h⟩ <;> simp [m,mulW2,add_assoc]

lemma me (x : W2) : m x e = x := by
  rcases x with ⟨_|_,a,b⟩ <;> simp [m,mulW2,e,piW2]
lemma em (x : W2) : m e x = x := by
  rcases x with ⟨_|_,a,b⟩ <;> simp [m,mulW2,e,piW2]
lemma im (x : W2) : m (iv x) x = e ∧ m x (iv x) = e := by
  rcases x with ⟨_|_,a,b⟩ <;> simp [m,mulW2,iv,invW2,e,piW2]
lemma mi (x y : W2) : iv (m x y) = m (iv y) (iv x) := by
  rcases x with ⟨_|_,a,b⟩ <;> rcases y with ⟨_|_,c,f⟩ <;>
    simp [m,mulW2,iv,invW2]
lemma dm (x y : W2) : d (m x y) = d x + d y := by
  rcases x with ⟨_|_,a,b⟩ <;> rcases y with ⟨_|_,c,f⟩ <;>
    simp [m,mulW2,d,detValW2] <;> omega
lemma il (x : W2) : l (iv x) = l x ∧ d (iv x) = -d x := by
  rcases x with ⟨_|_,a,b⟩ <;> simp [iv,invW2,l,lenW2,d,detValW2] <;> omega
lemma lm (x y : W2) : l (m x y) ≤ l x + l y := by
  rcases x with ⟨_|_,a,b⟩ <;> rcases y with ⟨_|_,c,f⟩ <;>
    simp [m,mulW2,l,lenW2] <;> omega
lemma ss (i : Bool) (x : W2) : m (S i) (m (S i) x) = x := by
  rw [← ma, show m (S i) (S i) = e by cases i <;> rfl, em]
lemma sl (i : Bool) : l (S i) = 1 := by cases i <;> rfl
lemma sd (i : Bool) : d (S i) = 0 := by cases i <;> rfl
lemma si (i : Bool) : iv (S i) = S i := by cases i <;> rfl
lemma step (i : Bool) (x : W2) :
    l (m (S i) x) = l x + 1 ∨ l x = l (m (S i) x) + 1 := by
  cases i <;> rcases x with ⟨_|_,a,b⟩ <;>
    simp [S,s1W2,s0W2,m,mulW2,l,lenW2] <;> omega
lemma desc (x : W2) (i : Bool) (h : l x = l (m (S i) x) + 1) :
    l x ≠ 0 ∧ (l (m s1W2 x) < l x ↔ i = true) ∧ l (m (S i) x) < l x := by
  cases i <;> rcases x with ⟨_|_,a,b⟩ <;>
    simp [S,s1W2,s0W2,m,mulW2,l,lenW2] at * <;> omega
lemma ind {P : W2 → Prop} (z : ∀ x, l x = 0 → P x)
    (s : ∀ i x, l (m (S i) x) = l x + 1 → P x → P (m (S i) x)) (w : W2) : P w := by
  by_cases h : l w = 0
  · exact z w h
  have ex : ∃ i, l w = l (m (S i) w) + 1 := by
    rw [Bool.exists_bool]
    rcases w with ⟨_|_,a,b⟩ <;>
      simp [S,s1W2,s0W2,m,mulW2,l,lenW2] at * <;> omega
  obtain ⟨i,hi⟩ := ex
  have lt : l (m (S i) w) < l w := by omega
  simpa only [ss] using s i (m (S i) w) (by rwa [ss]) (ind z s (m (S i) w))
termination_by l w

def flipS (z : W2) (i : Bool) := if z.1 then !i else i
lemma conjS (z : W2) (hz : l z = 0) (i : Bool) :
    m z (S i) = m (S (flipS z i)) z := by
  cases i <;> rcases z with ⟨_|_,a,b⟩ <;>
    simp [flipS,S,s1W2,s0W2,m,mulW2,l,lenW2] at * <;> omega
lemma zl (z : W2) (hz : l z = 0) (x : W2) : l (m z x) = l x := by
  have a := lm z x
  have b := lm (iv z) (m z x)
  rw [← ma,(im z).1,em,(il z).1] at b
  omega

noncomputable section
variable {R : Type} [CommRing R] (q r : R)
abbrev V (R : Type) [CommRing R] := W2 →₀ R
abbrev E (R : Type) [CommRing R] := Module.End R (V R)
def b (x : W2) : V R := Finsupp.single x 1
def Z (z : W2) : E R := Finsupp.linearCombination R (fun x => b (m z x))
def G (i : Bool) : E R := Finsupp.linearCombination R (fun x =>
  if l (m (S i) x) < l x then (q-1) • b x + q • b (m (S i) x) else b (m (S i) x))
lemma zb (z x : W2) : Z z (b x : V R) = b (m z x) := by
  simp [Z,b]
lemma gb (i : Bool) (x : W2) : G q i (b x) =
    if l (m (S i) x) < l x then (q-1) • b x + q • b (m (S i) x) else b (m (S i) x) := by
  simp [G,b]
lemma extE {f g : E R} (h : ∀ x, f (b x) = g (b x)) : f = g := by
  apply Finsupp.lhom_ext'
  intro x
  apply LinearMap.ext_ring
  exact h x
lemma gg (i : Bool) : G q i * G q i = (q-1) • G q i + q • (1 : E R) := by
  apply extE
  intro x
  simp only [Module.End.mul_apply,LinearMap.add_apply,LinearMap.smul_apply,Module.End.one_apply]
  rw [gb]
  split
  · rw [map_add,map_smul,map_smul,gb,gb,ss,if_pos (by omega),if_neg (by omega)]
  · rw [gb,ss,if_pos (by have := step i x; omega)]
lemma zg (z : W2) (hz : l z = 0) (i : Bool) :
    Z z * G q i = G q (flipS z i) * Z z := by
  apply extE
  intro x
  rw [Module.End.mul_apply,Module.End.mul_apply,zb,gb,gb,← ma,← conjS z hz i,ma,zl z hz,zl z hz]
  split <;> simp only [map_add,map_smul,zb]

def T (w : W2) : E R :=
  if l w = 0 then Z w
  else if _ : l (m s1W2 w) < l w then G q true * T (m s1W2 w)
  else if _ : l (m s0W2 w) < l w then G q false * T (m s0W2 w)
  else 1
termination_by l w

lemma tz (z : W2) (h : l z = 0) : T q z = Z z := by rw [T,if_pos h]
lemma te : T q e = 1 := by
  rw [tz q e rfl]
  apply extE
  intro x
  rw [zb,em,Module.End.one_apply]
lemma ts (i : Bool) (x : W2) (h : l (m (S i) x) = l x + 1) :
    T q (m (S i) x) = G q i * T q x := by
  obtain ⟨a,c,f⟩ := desc _ i (by rw [ss]; exact h : l (m (S i) x) = l (m (S i) (m (S i) x)) + 1)
  rw [T,if_neg a]
  cases i <;> simp only [S,Bool.false_eq_true,↓reduceIte] at f c ⊢
  · rw [dif_neg (mt c.mp (by decide)),dif_pos f]
    change G q false * T q (m (S false) (m (S false) x)) = _
    rw [ss]
  · rw [dif_pos f]
    change G q true * T q (m (S true) (m (S true) x)) = _
    rw [ss]
lemma tg (i : Bool) : T q (S i) = G q i := by
  simpa only [me,te,mul_one] using ts q i e (by rw [me,sl]; rfl)
lemma gt (i : Bool) (x : W2) : G q i * T q x =
    if l (m (S i) x) < l x then (q-1) • T q x + q • T q (m (S i) x)
    else T q (m (S i) x) := by
  rcases step i x with h|h
  · rw [if_neg (by omega),ts q i x h]
  · have a := ts q i (m (S i) x) (by rwa [ss])
    rw [ss] at a
    rw [if_pos (by omega),a,← mul_assoc,gg,add_mul,smul_mul_assoc,smul_mul_assoc,one_mul]
lemma zt (z : W2) (hz : l z = 0) (x : W2) : Z z * T q x = T q (m z x) := by
  induction x using ind with
  | z x hx =>
    rw [tz q x hx,tz q _ ((zl z hz x).trans hx)]
    apply extE
    intro y
    rw [Module.End.mul_apply,zb,zb,zb,ma]
  | s i x h ih =>
    rw [ts q i x h,← mul_assoc,zg q z hz,mul_assoc,ih,← ma,conjS z hz,ma]
    exact (ts q _ _ (by rw [← ma,← conjS z hz,ma,zl z hz,zl z hz,h])).symm
lemma tb (w : W2) : T q w (b e) = b w := by
  induction w using ind with
  | z x h => rw [tz q x h,zb,me]
  | s i x h ih => rw [ts q i x h,Module.End.mul_apply,ih,gb,if_neg (by omega)]

abbrev L (R : Type) := List (W2 × R)
def A (i : Bool) (v : L R) := v.flatMap (fun wc =>
  if l (m (S i) wc.1) < l wc.1 then
    [(wc.1,wc.2*(q-1)),(m (S i) wc.1,wc.2*q)] else [(m (S i) wc.1,wc.2)])
def J (i : Bool) : L R := [(S i,r),(e,-(r*(q-1)))]

lemma bs (i : Bool) (x : W2) (h : l (m (S i) x) = l x + 1) (v : L R) :
    heckeMulBasis q (m (S i) x) v = A q i (heckeMulBasis q x v) := by
  obtain ⟨a,c,f⟩ := desc _ i (by rw [ss]; exact h : l (m (S i) x) = l (m (S i) (m (S i) x)) + 1)
  have k := ss i x
  rw [heckeMulBasis]
  cases i <;> simp only [S,Bool.false_eq_true,↓reduceIte,l,m] at a c f k ⊢
  · rw [if_neg a,dif_neg (mt c.mp (by decide)),dif_pos f,k]; rfl
  · rw [if_neg a,dif_pos f,k]; rfl

lemma js (i : Bool) (x : W2) (h : l (m (S i) x) = l x + 1) :
    invBasis q r (m (S i) x) = heckeMul q (invBasis q r x) (J q r i) := by
  obtain ⟨a,c,f⟩ := desc _ i (by rw [ss]; exact h : l (m (S i) x) = l (m (S i) (m (S i) x)) + 1)
  have k := ss i x
  rw [invBasis]
  cases i <;> simp only [S,Bool.false_eq_true,↓reduceIte,l,m] at a c f k ⊢
  · rw [if_neg a,dif_neg (mt c.mp (by decide)),dif_pos f,k]; rfl
  · rw [if_neg a,dif_pos f,k]; rfl

def F (v : L R) : E R := (v.map fun p => p.2 • T q p.1).sum
lemma fc (x : W2) (a : R) (v : L R) : F q ((x,a)::v) = a • T q x + F q v := by
  simp [F]
lemma fo (x : W2) : F q [(x,1)] = T q x := by simp [F]
lemma fa (v u : L R) : F q (v ++ u) = F q v + F q u := by simp [F]
lemma fg (i : Bool) (v : L R) : F q (A q i v) = G q i * F q v := by
  induction v with
  | nil => simp [F,A]
  | cons p v ih =>
    obtain ⟨x,a⟩ := p
    unfold A at *
    rw [List.flatMap_cons,fa,ih,fc,mul_add,mul_smul_comm,gt]
    dsimp only
    split <;> simp [F,smul_add,mul_smul]
lemma fb (x : W2) (v : L R) : F q (heckeMulBasis q x v) = T q x * F q v := by
  induction x using ind with
  | z x h =>
    rw [heckeMulBasis,if_pos (show lenW2 x = 0 from h),tz q x h]
    induction v with
    | nil => simp [F]
    | cons p v ih =>
      obtain ⟨y,a⟩ := p
      rw [List.map_cons,fc,ih,fc,mul_add,mul_smul_comm,zt q x h]
  | s i x h ih => rw [bs q i x h,fg,ih,ts q i x h,mul_assoc]
lemma fm (v u : L R) : F q (heckeMul q v u) = F q v * F q u := by
  have scale (a : R) (t : L R) :
      F q (t.map fun p => (p.1,a*p.2)) = a • F q t := by
    induction t with
    | nil => simp [F]
    | cons p t ih =>
      obtain ⟨x,c⟩ := p
      rw [List.map_cons,fc,ih,fc,smul_add,mul_smul]
  unfold heckeMul
  induction v with
  | nil => simp [F]
  | cons p v ih =>
    obtain ⟨x,a⟩ := p
    rw [List.flatMap_cons,fa,ih,scale,fb,fc,add_mul,smul_mul_assoc]
lemma ev (v : L R) (u : W2) : heckeEval v u = (F q v (b e)) u := by
  induction v with
  | nil => simp [heckeEval,F]
  | cons p v ih =>
    obtain ⟨x,a⟩ := p
    rw [fc,LinearMap.add_apply,LinearMap.smul_apply,tb,Finsupp.add_apply,← ih]
    simp [heckeEval,b,Finsupp.single_apply,eq_comm]
lemma eqv {v u : L R} (h : F q v = F q u) : heckeEval v = heckeEval u := by
  funext x
  rw [ev q v,ev q u,h]

lemma addT (x y : W2) (h : l (m x y) = l x + l y) :
    T q x * T q y = T q (m x y) := by
  induction x using ind with
  | z x hx => rw [tz q x hx,zt q x hx]
  | s i x hx ih =>
    rw [ma] at h
    have := lm x y
    have := step i (m x y)
    rw [ts q i x hx,mul_assoc,ih (by omega),ma,ts q i _ (by omega)]

lemma gj (i : Bool) (h : q*r = 1) :
    G q i * F q (J q r i) = 1 ∧ F q (J q r i) * G q i = 1 := by
  have hr : r*q = 1 := by rwa [mul_comm]
  simp only [J,fc,tg,te,show F q [] = 0 by simp [F],add_zero]
  constructor <;>
    simp only [mul_add,add_mul,mul_smul_comm,smul_mul_assoc,gg,one_mul,mul_one,
      smul_add,← mul_smul,hr,one_smul] <;>
    rw [add_comm _ (1 : E R),add_assoc,← add_smul,add_neg_cancel,zero_smul,add_zero]

def I (x : W2) := F q (invBasis q r x)
lemma ii (h : q*r = 1) (x : W2) :
    T q x * I q r x = 1 ∧ I q r x * T q x = 1 := by
  unfold I
  induction x using ind with
  | z x hx =>
    rw [invBasis,if_pos (show lenW2 x = 0 from hx),fo]
    change T q x * T q (iv x) = 1 ∧ T q (iv x) * T q x = 1
    rw [addT q x _ (by rw [(im x).2,hx,(il x).1,hx]; rfl),
      addT q (iv x) _ (by rw [(im x).1,hx,(il x).1,hx]; rfl),
      (im x).1,(im x).2,te]
    exact ⟨rfl,rfl⟩
  | s i x hx ih =>
    rw [ts q i x hx,js q r i x hx,fm]
    constructor
    · rw [mul_assoc,← mul_assoc (T q x),ih.1,one_mul,(gj q r i h).1]
    · rw [mul_assoc,← mul_assoc (F q (J q r i)),(gj q r i h).2,one_mul,ih.2]

lemma singleB (x y : W2) (a : R) (h : l (m x y) = l x + l y) :
    heckeMulBasis q x [(y,a)] = [(m x y,a)] := by
  induction x using ind with
  | z x hx => rw [heckeMulBasis,if_pos (show lenW2 x = 0 from hx)]; rfl
  | s i x hx ih =>
    rw [ma] at h
    have := lm x y
    have := step i (m x y)
    rw [bs q i x hx,ih (by omega),ma]
    simp [A,show ¬ l (m (S i) (m x y)) < l (m x y) by omega]

lemma ba (x : W2) (v u : L R) :
    heckeMulBasis q x (v ++ u) = heckeMulBasis q x v ++ heckeMulBasis q x u := by
  induction x using ind with
  | z x hx => rw [heckeMulBasis,if_pos (show lenW2 x = 0 from hx)]
              rw [heckeMulBasis,if_pos (show lenW2 x = 0 from hx)]
              rw [heckeMulBasis,if_pos (show lenW2 x = 0 from hx),List.map_append]
  | s i x hx ih => simp only [bs q i x hx,ih,A,List.flatMap_append]

lemma bound (x y : W2) (a : R) (p : W2 × R) (hp : p ∈ heckeMulBasis q x [(y,a)]) :
    l p.1 ≤ l x + l y ∧ d p.1 = d x + d y := by
  induction x using ind generalizing p with
  | z x hx =>
    rw [heckeMulBasis,if_pos (show lenW2 x = 0 from hx)] at hp
    simp only [List.map_cons,List.map_nil,List.mem_singleton] at hp
    subst p
    exact ⟨lm x y,dm x y⟩
  | s i x hx ih =>
    rw [bs q i x hx,A,List.mem_flatMap] at hp
    obtain ⟨t,ht,htp⟩ := hp
    obtain ⟨u,v⟩ := ih t ht
    have k := lm (S i) t.1
    rw [sl] at k
    rw [dm,sd,zero_add]
    split at htp <;> simp at htp
    · rcases htp with rfl|rfl
      · exact ⟨by dsimp; omega,v⟩
      · exact ⟨by dsimp; omega,by dsimp; rw [dm,sd,zero_add,v]⟩
    · subst p
      exact ⟨by dsimp; omega,by dsimp; rw [dm,sd,zero_add,v]⟩

lemma lead (x : W2) : ∃ t : L R,
    invBasis q r x = (iv x,r ^ l x)::t ∧
    ∀ p ∈ t, l p.1 < l x ∧ d p.1 = -d x := by
  induction x using ind with
  | z x hx =>
    refine ⟨[],?_,by simp⟩
    rw [invBasis,if_pos (show lenW2 x = 0 from hx),hx,pow_zero]
  | s i x hx ih =>
    obtain ⟨t,ht,bt⟩ := ih
    have hl : l (m (iv x) (S i)) = l (iv x) + l (S i) := by
      rw [← si i,← mi,(il _).1,(il _).1,(il _).1,sl,hx]
    have he (y : W2) (c : R) : heckeMulBasis q y [(e,c)] = [(y,c)] := by
      rw [singleB q y e c (by rw [me]; rfl),me]
    have bj (y : W2) : heckeMulBasis q y (J q r i) =
        heckeMulBasis q y [(S i,r)] ++ [(y,-(r*(q-1)))] :=
      (ba q y [(S i,r)] [(e,-(r*(q-1)))]).trans (by rw [he])
    rw [js q r i x hx,ht,heckeMul,List.flatMap_cons]
    dsimp only
    rw [bj,singleB q _ _ _ hl,mi,si,hx,pow_succ]
    simp only [List.cons_append,List.nil_append,List.map_cons,List.map_nil]
    refine ⟨_,rfl,?_⟩
    rw [dm,sd,zero_add]
    intro p hp
    rcases List.mem_cons.mp hp with rfl|hp
    · exact ⟨by dsimp; rw [(il x).1]; omega,(il x).2⟩
    obtain ⟨a,ha,hp⟩ := List.mem_flatMap.mp hp
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hp
    obtain ⟨al,ad⟩ := bt a ha
    dsimp only
    rw [bj] at hu
    rcases List.mem_append.mp hu with hu|hu
    · obtain ⟨ul,ud⟩ := bound q _ _ _ _ hu
      rw [sl] at ul
      rw [sd,add_zero,ad] at ud
      exact ⟨by omega,ud⟩
    · rw [List.mem_singleton] at hu
      subst u
      exact ⟨by dsimp; omega,ad⟩

lemma zeroEv (t : L R) (u : W2) (h : ∀ p ∈ t, u ≠ p.1) : heckeEval t u = 0 := by
  unfold heckeEval
  induction t with
  | nil => simp
  | cons p t ih =>
    simp only [List.map_cons,List.sum_cons,if_neg (h p (by simp)),zero_add]
    exact ih fun a ha => h a (by simp [ha])
lemma support (x u : W2) (h : heckeEval (invBasis q r x) u ≠ 0) :
    l u ≤ l x ∧ d u = -d x := by
  obtain ⟨t,ht,bt⟩ := lead q r x
  rw [ht] at h
  by_contra hn
  apply h
  apply zeroEv
  intro p hp he
  subst u
  apply hn
  rcases List.mem_cons.mp hp with rfl|hp
  · exact ⟨(il x).1.le,(il x).2⟩
  · exact ⟨(bt p hp).1.le,(bt p hp).2⟩
lemma topC (x : W2) : heckeEval (invBasis q r x) (iv x) = r ^ l x := by
  obtain ⟨t,ht,bt⟩ := lead q r x
  have z := zeroEv t (iv x) (by
    intro p hp he
    have k := (bt p hp).1
    rw [← he,(il x).1] at k
    exact lt_irrefl _ k)
  rw [ht]
  simp [heckeEval] at z ⊢
  exact z

lemma dom (a b c f : ℤ) (h : b ≤ a) (k : f ≤ c) :
    T q (piW2 a b) * T q (piW2 c f) = T q (piW2 (a+c) (b+f)) := by
  apply addT
  simp [l,m,lenW2,mulW2,piW2]
  omega

lemma commD (a b c f : ℤ) (h : b ≤ a) (k : f ≤ c) :
    T q (piW2 a b) * T q (piW2 c f) = T q (piW2 c f) * T q (piW2 a b) := by
  rw [dom q _ _ _ _ h k,dom q _ _ _ _ k h,add_comm a,add_comm b]

lemma cancel {M : Type} [Monoid M] {x y a b : M} (h : a*b = 1)
    (k : x*a = y*a) : x = y := by
  simpa only [mul_assoc,h,mul_one] using congrArg (· * b) k

lemma swap {M : Type} [Monoid M] {a b c : M} (h : a*b = 1 ∧ b*a = 1)
    (k : a*c = c*a) : b*c = c*b := by
  apply cancel h.1
  rw [mul_assoc,← k,← mul_assoc,h.2,one_mul,mul_assoc,h.2,mul_one]

lemma frac {M : Type} [Monoid M] {a b c d u v : M}
    (hb : b*u = 1 ∧ u*b = 1) (hd : d*v = 1 ∧ v*d = 1)
    (k : b*d = d*b) (j : a*d = c*b) : a*u = c*v := by
  apply cancel (show b*d*(v*u) = 1 by rw [mul_assoc,← mul_assoc d,hd.1,one_mul,hb.1])
  calc
    a*u*(b*d) = a*d := by rw [mul_assoc,← mul_assoc u,hb.2,one_mul]
    _ = c*v*(b*d) := by rw [k,mul_assoc,← mul_assoc v,hd.2,one_mul,j]

lemma prodF {M : Type} [Monoid M] {a b c d u v w : M}
    (hb : b*u = 1 ∧ u*b = 1) (hd : d*v = 1 ∧ v*d = 1)
    (k : b*d = d*b) (j : b*c = c*b) (hw : b*d*w = 1) :
    a*u*(c*v) = a*c*w := by
  have t : u*v = w := by
    calc
      u*v = u*v*(b*d*w) := by rw [hw,mul_one]
      _ = w := by rw [k,← mul_assoc,← mul_assoc, mul_assoc u v d,hd.2,mul_one,hb.2,one_mul]
  rw [← mul_assoc,mul_assoc a,swap hb j,← mul_assoc,mul_assoc,t]

lemma fund (h : q*r = 1) : invBasis q r (piW2 1 0) =
    [(piW2 (-1) 0,r),(omInvW2,-(1-r))] := by
  have k : r*(q-1) = 1-r := by rw [mul_sub,mul_comm r q,h,mul_one]
  change invBasis q r (m (S true) omW2) = _
  rw [js q r true omW2 rfl,invBasis,if_pos (by decide)]
  simp only [heckeMul,List.flatMap_cons,List.flatMap_nil,List.append_nil]
  rw [heckeMulBasis,if_pos (by decide)]
  simp only [J,List.map_cons,List.map_nil,one_mul,k]
  rfl

lemma bad (h : q*r = 1) (c : R) :
    heckeEval (heckeMul q [(piW2 1 0,1)] [(piW2 (-1) 0,r),(s1W2,-c)]) s1W2 = 1-r := by
  change heckeEval (heckeMul q [(m (S true) omW2,1)] _) _ = _
  simp only [heckeMul,List.flatMap_cons,List.flatMap_nil,List.append_nil]
  rw [bs q true omW2 rfl,heckeMulBasis,if_pos (by decide)]
  have k : r*(q-1) = 1-r := by rw [mul_sub,mul_comm r q,h,mul_one]
  norm_num [A,heckeEval,m,mulW2,S,s1W2,omW2,piW2,l,lenW2,k]

lemma domSum (n : ℕ) (f g : Fin n → ℤ) :
    domLenSum n (fun i => f i + g i) = domLenSum n f + domLenSum n g := by
  induction n with
  | zero => simp [domLenSum]
  | succ n ih =>
    have aux (k : ℕ) (a b : Fin k → ℤ) :
        (List.ofFn fun i => a i + b i).sum = (List.ofFn a).sum + (List.ofFn b).sum := by
      induction k with
      | zero => simp
      | succ k ihk =>
        simp only [List.ofFn_succ,List.sum_cons]
        rw [ihk (fun i => a i.succ) (fun i => b i.succ)]
        omega
    simp only [domLenSum]
    rw [ih (fun i => f i.succ) (fun i => g i.succ)]
    simp only [add_sub_add_comm]
    rw [aux n (fun i => f 0 - f i.succ) (fun i => g 0 - g i.succ)]
    omega

lemma powInv {B : Type} [Monoid B] {x y : B} (h : x*y = 1) (n : ℕ) :
    x^n*y^n = 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ,pow_succ' y,mul_assoc,← mul_assoc x,h,one_mul,ih]

lemma wordInv (B : Type) [Ring B] (p t : B) (g : ℕ → B) (o u : B)
    (cp : ∀ x, p*x = x*p) (ct : ∀ x, t*x = x*t) (pt : p*t = 1)
    (ou : o*u = 1) (uo : u*o = 1)
    (gg' : ∀ i, g i*g i = (p-1)*g i+p) (w : List ℕ) (k : ℤ) :
    heckeWordProd g o u w k * heckeWordInv p t g o u w k = 1 ∧
    heckeWordInv p t g o u w k * heckeWordProd g o u w k = 1 := by
  have fold (v : List ℕ) (x : B) :
      v.foldl (fun a i => a*g i) x = x * v.foldl (fun a i => a*g i) 1 := by
    induction v generalizing x with
    | nil => simp
    | cons i v ih =>
      rw [List.foldl_cons,List.foldl_cons,one_mul,ih (x*g i),ih (g i),mul_assoc]
  induction w with
  | nil =>
    cases k <;> simp [heckeWordProd,heckeWordInv,powInv ou,powInv uo]
  | cons i v ih =>
    have f : heckeWordProd g o u (i::v) k = g i * heckeWordProd g o u v k := by
      cases k <;> simp only [heckeWordProd,List.foldl_cons,one_mul,fold v (g i),mul_assoc]
    have j : heckeWordInv p t g o u (i::v) k =
        heckeWordInv p t g o u v k * (t*(g i-(p-1))) := by
      simp [heckeWordInv,List.reverse_cons]
    have a : (g i-(p-1))*g i = p := by rw [sub_mul,gg']; abel
    have b' : g i*(g i-(p-1)) = p := by
      rw [mul_sub,gg',mul_sub,← cp (g i),sub_mul,one_mul,mul_one]; abel
    rw [f,j,mul_assoc,← mul_assoc (heckeWordProd g o u v k),ih.1,one_mul,
      mul_assoc (heckeWordInv p t g o u v k),← mul_assoc (t * _),mul_assoc t,a,ct p,pt,
      one_mul,ih.2,← mul_assoc,← ct (g i),mul_assoc,b',ct,pt]
    exact ⟨rfl,rfl⟩

lemma quad (i : Bool) : heckeEval (heckeMul q [(S i,1)] [(S i,1)]) =
    heckeEval [(S i,q-1),(e,q)] := by
  apply eqv q
  rw [fm,fo,tg,gg,fc,fc,tg,te]
  simp [F]
lemma shift (i : Bool) :
    heckeEval (heckeMul q (heckeMul q [(omW2,1)] [(S i,1)]) [(omInvW2,1)]) =
      heckeEval [(S (!i),1)] := by
  apply eqv q
  rw [fm,fm,fo,fo,fo,fo,tg,tg,tz q omW2 rfl,zg q omW2 rfl,mul_assoc,zt q omW2 rfl]
  rw [show m omW2 omInvW2 = e by rfl,te,mul_one]
  rfl
end
end H425
open H425
set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_425757.main := by
  refine ⟨?_,?_,?_,?_,domSum,wordInv⟩
  · intro R _ q
    refine ⟨quad q true,quad q false,shift q true,shift q false,?_⟩
    intro x y h
    apply eqv q
    rw [fm,fo,fo,fo,addT q x y h]
  · intro R _ q r h
    refine ⟨?_,support q r,topC q r⟩
    intro x
    constructor <;> apply eqv q <;> rw [fm,fo,fo]
    · exact (ii q r h x).1.trans (te q).symm
    · exact (ii q r h x).2.trans (te q).symm
  · intro R _ q r h
    refine ⟨?_,?_,?_⟩
    · intro a b c f ha hc
      apply eqv q
      rw [fm,fo,fo,fo,dom q a b c f ha hc]
    · intro a b c f x y z w ha hc hx hz h1 h2
      apply eqv q
      rw [fm,fm,fo,fo]
      apply frac (ii q r h (piW2 c f)) (ii q r h (piW2 z w)) (commD q _ _ _ _ hc hz)
      rw [dom q _ _ _ _ ha hz,dom q _ _ _ _ hx hc,
        show a+z = x+c by omega,show b+w = y+f by omega]
    · intro a b c f x y z w ha hc hx hz
      apply eqv q
      simp only [fm,fo]
      rw [← dom q _ _ _ _ ha hx]
      apply prodF (ii q r h (piW2 c f)) (ii q r h (piW2 z w))
        (commD q _ _ _ _ hc hz) (commD q _ _ _ _ hc hx)
      rw [dom q _ _ _ _ hc hz]
      exact (ii q r h _).1
  · intro R _ q r h
    refine ⟨congrArg heckeEval (fund q r h),?_,bad q r h,?_⟩
    · rw [← fund q r h]
      apply eqv q
      rw [fm,fo,fo]
      exact (ii q r h _).1.trans (te q).symm
    · intro hn c he
      have k := congrFun he s1W2
      rw [bad q r h c] at k
      simp [heckeEval,s1W2,piW2] at k
      apply hn
      rwa [← sub_eq_zero.mp k,mul_one] at h
