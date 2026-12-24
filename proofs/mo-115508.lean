import OMAStatements.S_mo_115508

open OMA.S_mo_115508
namespace Proof
universe w u v
variable {k : Type w} [CommRing k]
set_option maxHeartbeats 4000000 in
lemma valid (V : ModuleCat.{w} k) (p : V) (d : V →ₗ[k] V)
    (P : ℤ → V →ₗ[k] V)
    (pr : ∀ n m x, P n (P m x) = if n = m then P m x else 0)
    (dec : ∀ x, ∃ S : Finset ℤ, ∑ n ∈ S, P n x = x)
    (sq : ∀ x, d (d x) = 0)
    (dg : ∀ n x, P n x = x → P (n+1) (d x) = d x)
    (dp : d p = 0) (pp : P 0 p = p) :
    (triangle V p d P).Valid := by
  constructor
  · intro X Y n m x
    cases X <;> cases Y <;> simp [triangle, degreeZero, pr] <;> split_ifs <;> simp_all
  · intro X Y x
    cases X <;> cases Y
    all_goals first | exact dec x | exact ⟨{0}, by simp [triangle, degreeZero]⟩
  · intro X Y x
    cases X <;> cases Y <;> simp [triangle, sq]
  · intro X Y n x hx
    cases X <;> cases Y <;> simp [DgData.InDegree, triangle] at * <;> exact dg n x hx
  · intro X
    cases X <;> simp [DgData.InDegree, triangle, degreeZero]
  · intro X
    cases X <;> simp [triangle]
  · intro X Y f
    cases X <;> cases Y <;> simp [triangle, triangleComp, triangleId, triangleHom]
  · intro X Y f
    cases X <;> cases Y <;> simp [triangle, triangleComp, triangleId, triangleHom]
  · intro W X Y Z f g h
    cases W <;> cases X <;> cases Y <;> cases Z <;>
      simp [triangle, triangleComp, triangleHom, smul_smul, mul_assoc, mul_comm, mul_left_comm]
  · intro X Y Z f f' g
    cases X <;> cases Y <;> cases Z <;>
      simp [triangle, triangleComp, triangleHom, mul_add, add_smul, smul_add]
  · intro X Y Z f g g'
    cases X <;> cases Y <;> cases Z <;>
      simp [triangle, triangleComp, triangleHom, add_mul, add_smul, smul_add]
  · intro X Y Z r f g
    cases X <;> cases Y <;> cases Z <;>
      simp [triangle, triangleComp, triangleHom, smul_eq_mul, smul_smul, mul_assoc, mul_comm, mul_left_comm]
  · intro X Y Z r f g
    cases X <;> cases Y <;> cases Z <;>
      simp [triangle, triangleComp, triangleHom, smul_eq_mul, smul_smul, mul_assoc, mul_comm, mul_left_comm]
  · intro X Y Z n m f g hf hg
    cases X <;> cases Y <;> cases Z <;>
      simp only [DgData.InDegree, triangle, triangleComp, triangleHom, degreeZero, map_zero, map_smul] at hf hg ⊢
    all_goals
      by_cases hn : n = 0 <;> by_cases hm : m = 0 <;>
        simp only [hn, hm, if_true, if_false, zero_add, add_zero, LinearMap.id_apply, LinearMap.zero_apply] at hf hg ⊢
    all_goals try rw [← hf]
    all_goals try rw [← hg]
    all_goals simp only [pr, if_true, pp, map_smul, zero_smul, smul_zero, zero_mul, mul_zero, map_zero]
  · intro X Y Z m f g hg
    cases X <;> cases Y <;> cases Z <;>
      simp [DgData.InDegree, triangle, triangleComp, triangleHom, degreeZero, dp] at hg ⊢
    all_goals by_cases hm : m = 0 <;> simp [hm] at hg ⊢ <;> simp [← hg]

lemma cv : (chain k).Valid := by
  apply valid
  · intro n m x
    unfold degreeZero
    split_ifs <;> simp_all
  · exact fun x => ⟨{0}, by simp [degreeZero]⟩
  · simp
  · simp
  · simp
  · simp [degreeZero]

lemma rv : (resolution k).Valid := by
  apply valid
  · intro n m x
    simp [resProj]
    split_ifs <;> simp_all <;> omega
  · intro x
    exact ⟨{0,-1}, by simp [resProj]⟩
  · simp [resD]
  · intro n x hx
    by_cases hn : n = -1
    · simp [hn, resProj, resD]
    · have h : resD x = 0 := by
        rw [← hx]
        by_cases hz : n = 0
        · subst n; rfl
        · simp [resProj, hn, hz]
      rw [h, map_zero]
  · simp [resD]
  · simp [resProj]

variable {V W : ModuleCat.{w} k}

def liftHom (L : V →ₗ[k] W) : (X Y : Vertex) → triangleHom V X Y →ₗ[k] triangleHom W X Y
  | .zero, .two => L
  | .zero, .zero | .zero, .one | .one, .one | .one, .two | .two, .two
  | .one, .zero | .two, .zero | .two, .one => LinearMap.id

set_option maxHeartbeats 1000000 in
def liftMap {p : V} {q : W} {d : V →ₗ[k] V} {e : W →ₗ[k] W}
    {P : ℤ → V →ₗ[k] V} {Q : ℤ → W →ₗ[k] W}
    (L : V →ₗ[k] W) (hp : L p = q) (hd : ∀ x, L (d x) = e (L x))
    (hP : ∀ n x, L (P n x) = Q n (L x)) :
    DgMap (triangle V p d P) (triangle W q e Q) where
  obj := id
  hom := liftHom L
  map_id X := by cases X <;> rfl
  map_comp X Y Z f g := by
    cases X <;> cases Y <;> cases Z <;>
      simp [triangle, triangleComp, liftHom, hp]
  map_d X Y f := by cases X <;> cases Y <;> first | rfl | exact hd f
  map_proj X Y n f := by cases X <;> cases Y <;> first | rfl | exact hP n f

def aug : DgMap (resolution k) (chain k) :=
  liftMap (LinearMap.fst k k (k × k)) rfl (fun _ => rfl) (by
    intro n x
    simp [degreeZero, resProj]
    split_ifs <;> rfl)

def inc : DgMap (chain k) (resolution k) :=
  liftMap (LinearMap.toSpanSingleton k _ ((1,0,0) : k × k × k))
    (by simp) (by intro x; simp [resD]; rfl) (by
      intro n x
      simp [degreeZero, resProj]
      split_ifs <;> simp <;> rfl)

def ht : ResHom k →ₗ[k] ResHom k where
  toFun x := (0,0,x.2.1)
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

def homot : (X Y : Vertex) → (resolution k).Hom X Y →ₗ[k] (resolution k).Hom X Y
  | .zero, .two => ht
  | _, _ => 0

lemma retract : HomRetract (chain k) (resolution k) aug inc := by
  refine ⟨fun _ => rfl, ?_, homot, ?_, ?_⟩
  · intro X Y x
    cases X <;> cases Y <;> first | rfl | apply heq_of_eq; simp [aug, inc, liftMap, liftHom]
    exact mul_one (M := k) x
  · intro X Y n x hx
    rw [← hx]
    cases X <;> cases Y <;> simp [DgData.InDegree, homot, triangle, resolution, ht, resProj]
    split_ifs <;> simp_all <;> first | rfl | omega
  · intro X Y x
    cases X <;> cases Y <;>
      simp [aug, inc, liftMap, liftHom, homot, resolution, triangle, ht, resD]
    all_goals try exact sub_self x
    change (x : k × k × k) - x.1 • ((1,0,0) : k × k × k) = (0,x.2)
    ext <;> simp


variable {B : DgData.{w,u,v} k}

lemma degree (F : DgMap (resolution k) B) {X Y : Vertex} {n : ℤ}
    (x : (resolution k).Hom X Y) (hx : (resolution k).InDegree n x) :
    B.InDegree n (F.hom X Y x) := by
  unfold DgData.InDegree
  rw [← F.map_proj, hx]

lemma closed (F : DgMap (resolution k) B) {X Y : Vertex}
    (x : (resolution k).Hom X Y) (hx : (resolution k).d X Y x = 0) :
    B.d _ _ (F.hom X Y x) = 0 := by
  rw [← F.map_d, hx, map_zero]

def extract (F : DgMap (resolution k) B) : CoherentDiagram B where
  X := F.obj
  a := F.hom _ _ arrowA
  b := F.hom _ _ arrowB
  c := F.hom _ _ arrowC
  h := F.hom _ _ arrowH
  deg_a := degree F _ rfl
  deg_b := degree F _ rfl
  deg_c := degree F _ rfl
  deg_h := degree F _ rfl
  closed_a := closed F _ rfl
  closed_b := closed F _ rfl
  closed_c := closed F _ rfl
  dh := by
    rw [← F.map_d, ← F.map_comp, ← map_sub]
    congr 1
    change ((0,1,0) : k × k × k) = (1 * (1 : k)) • ((1,0,0) : k × k × k) - (1,-1,0)
    simp [Prod.mk_sub_mk]


variable (T : CoherentDiagram B)

def long : ResHom k →ₗ[k] B.Hom (T.X .zero) (T.X .two) where
  toFun x := x.1 • B.comp T.a T.b + x.2.1 • (B.comp T.a T.b - T.c) + x.2.2 • T.h
  map_add' x y := by simp [add_smul]; abel
  map_smul' r x := by simp [smul_add, smul_smul]

def send : (X Y : Vertex) → triangleHom (ResHom k) X Y →ₗ[k] B.Hom (T.X X) (T.X Y)
  | .zero, .two => long T
  | .zero, .one => LinearMap.toSpanSingleton k _ T.a
  | .one, .two => LinearMap.toSpanSingleton k _ T.b
  | .zero, .zero => LinearMap.toSpanSingleton k _ (B.idn _)
  | .one, .one => LinearMap.toSpanSingleton k _ (B.idn _)
  | .two, .two => LinearMap.toSpanSingleton k _ (B.idn _)
  | _, _ => 0

variable (hB : B.Valid)
include hB

lemma zc {X Y Z : B.Obj} (g : B.Hom Y Z) : B.comp (0 : B.Hom X Y) g = 0 := by
  simpa using hB.smul_comp X Y Z 0 0 g

lemma cz {X Y Z : B.Obj} (f : B.Hom X Y) : B.comp f (0 : B.Hom Y Z) = 0 := by
  simpa using hB.comp_smul X Y Z 0 f 0

lemma proj {X Y : B.Obj} {m : ℤ} {x : B.Hom X Y} (hx : B.InDegree m x) (n : ℤ) :
    B.proj X Y n x = if n = m then x else 0 := by
  simpa only [show B.proj X Y m x = x from hx] using hB.project X Y n m x

set_option maxHeartbeats 500000 in
lemma sc (X Y Z : Vertex) (f : (resolution k).Hom X Y) (g : (resolution k).Hom Y Z) :
    send T X Z ((resolution k).comp f g) = B.comp (send T X Y f) (send T Y Z g) := by
    have l (X Y : Vertex) (r : k) (x : (resolution k).Hom X Y) :
        send T X Y (r • x) = B.comp (r • B.idn (T.X X)) (send T X Y x) := by
      rw [map_smul, hB.smul_comp, hB.id_comp]
    have r (X Y : Vertex) (x : (resolution k).Hom X Y) (s : k) :
        send T X Y (s • x) = B.comp (send T X Y x) (s • B.idn (T.X Y)) := by
      rw [map_smul, hB.comp_smul, hB.comp_id]
    have z (X Y Z : Vertex) (g : (resolution k).Hom Y Z) :
        send T X Z 0 = B.comp (0 : B.Hom (T.X X) (T.X Y)) (send T Y Z g) := by
      rw [map_zero, zc hB]
    have w (X Y Z : Vertex) (f : (resolution k).Hom X Y) :
        send T X Z 0 = B.comp (send T X Y f) (0 : B.Hom (T.X Y) (T.X Z)) := by
      rw [map_zero, cz hB]
    cases X <;> cases Y <;> cases Z
    · exact r .zero .zero f g
    · change send T .zero .one ((show k from g) * (show k from f)) = _
      rw [mul_comm]
      exact l .zero .one f g
    · exact l .zero .two f g
    · exact w .zero .one .zero f
    · exact r .zero .one f g
    · change long T (((show k from g) * (show k from f)) • ((1,0,0) : k × k × k)) =
        B.comp ((show k from f) • T.a) ((show k from g) • T.b)
      rw [map_smul, hB.comp_smul, hB.smul_comp, smul_smul]
      simp [long]
    · exact w .zero .two .zero f
    · exact w .zero .two .one f
    · exact r .zero .two f g
    · exact z .one .zero .zero g
    · exact z .one .zero .one g
    · exact z .one .zero .two g
    · exact w .one .one .zero f
    · exact r .one .one f g
    · change send T .one .two ((show k from g) * (show k from f)) = _
      rw [mul_comm]
      exact l .one .two f g
    · exact w .one .two .zero f
    · exact w .one .two .one f
    · exact r .one .two f g
    · exact z .two .zero .zero g
    · exact z .two .zero .one g
    · exact z .two .zero .two g
    · exact z .two .one .zero g
    · exact z .two .one .one g
    · exact z .two .one .two g
    · exact w .two .two .zero f
    · exact w .two .two .one f
    · exact r .two .two f g

lemma sd (X Y : Vertex) (f : (resolution k).Hom X Y) :
    send T X Y ((resolution k).d X Y f) = B.d _ _ (send T X Y f) := by
    have hc : B.d _ _ (B.comp T.a T.b) = 0 := by
      rw [hB.leibniz _ _ _ _ _ _ T.deg_b, T.closed_a, T.closed_b, zc hB, cz hB]
      simp
    have aux {U V : B.Obj} {y : B.Hom U V} (hy : B.d _ _ y = 0) (r : k) :
        (0 : k) • y = B.d _ _ (r • y) := by rw [map_smul, hy, zero_smul, smul_zero]
    cases X <;> cases Y
    · exact aux (hB.id_closed _) f
    · exact aux (T.closed_a) f
    · change long T (resD f) = B.d _ _ (long T f)
      simp [long, resD, T.closed_c, T.dh, hc]
    · exact (map_zero (B.d _ _)).symm
    · exact aux (hB.id_closed _) f
    · exact aux (T.closed_b) f
    · exact (map_zero (B.d _ _)).symm
    · exact (map_zero (B.d _ _)).symm
    · exact aux (hB.id_closed _) f

lemma sp (X Y : Vertex) (n : ℤ) (f : (resolution k).Hom X Y) :
    send T X Y ((resolution k).proj X Y n f) = B.proj _ _ n (send T X Y f) := by
    have hc : B.InDegree 0 (B.comp T.a T.b) := hB.comp_degree _ _ _ 0 0 _ _ T.deg_a T.deg_b
    have aux {U V : B.Obj} {y : B.Hom U V} (hy : B.InDegree 0 y) (r : k) :
        (degreeZero (ModuleCat.of k k) n r) • y = B.proj _ _ n (r • y) := by
      rw [map_smul, proj hB hy]
      unfold degreeZero
      split <;> simp
    cases X <;> cases Y
    · exact aux (hB.id_degree _) f
    · exact aux (T.deg_a) f
    · change long T (resProj n f) = B.proj _ _ n (long T f)
      by_cases hn : n = 0
      · subst n
        simp [long, resProj, proj hB hc, proj hB T.deg_c, proj hB T.deg_h]
      · by_cases hm : n = -1 <;>
          simp [long, resProj, proj hB hc, proj hB T.deg_c, proj hB T.deg_h, hn, hm]
    · exact (map_zero (B.proj _ _ n)).symm
    · exact aux (hB.id_degree _) f
    · exact aux (T.deg_b) f
    · exact (map_zero (B.proj _ _ n)).symm
    · exact (map_zero (B.proj _ _ n)).symm
    · exact aux (hB.id_degree _) f

def build (hB : B.Valid) : DgMap (resolution k) B where
  obj := T.X
  hom := send T
  map_id X := by cases X <;> exact one_smul k (B.idn _)
  map_comp := sc T hB
  map_d := sd T hB
  map_proj := sp T hB


omit hB
lemma scalar {M : ModuleCat.{v} k} (L : k →ₗ[k] M) (x : k) :
    x • L 1 = L x := by rw [← map_smul, smul_eq_mul, mul_one]

lemma expand {M : ModuleCat.{v} k} (L : (k × k × k) →ₗ[k] M) (x : k × k × k) :
    x.1 • L (1,0,0) + x.2.1 • (L (1,0,0) - L (1,-1,0)) + x.2.2 • L (0,0,1) = L x := by
  rw [← map_sub, ← map_smul, ← map_smul, ← map_smul, ← map_add, ← map_add]
  congr 1
  ext <;> simp

lemma same (F G : DgMap (resolution k) B) (ho : F.obj = G.obj)
    (hh : HEq F.hom G.hom) : F = G := by
  cases F
  cases G
  cases ho
  cases hh
  rfl

include hB
set_option maxHeartbeats 800000 in
lemma left (F : DgMap (resolution k) B) : build (extract F) hB = F := by
  have he : send (extract F) = F.hom := by
    funext X Y
    apply LinearMap.ext
    intro x
    cases X <;> cases Y
    · exact (congrArg (fun y => (show k from x) • y) (F.map_id .zero).symm).trans
        (scalar (M := B.Hom _ _) (F.hom .zero .zero) x)
    · exact scalar (M := B.Hom _ _) (F.hom .zero .one) x
    case one.zero =>
      rw [show x = 0 from Subsingleton.elim _ _]
      exact (map_zero (F.hom .one .zero)).symm
    case two.zero =>
      rw [show x = 0 from Subsingleton.elim _ _]
      exact (map_zero (F.hom .two .zero)).symm
    case two.one =>
      rw [show x = 0 from Subsingleton.elim _ _]
      exact (map_zero (F.hom .two .one)).symm
    case one.one =>
      exact (congrArg (fun y => (show k from x) • y) (F.map_id .one).symm).trans
        (scalar (M := B.Hom _ _) (F.hom .one .one) x)
    case one.two => exact scalar (M := B.Hom _ _) (F.hom .one .two) x
    case two.two =>
      exact (congrArg (fun y => (show k from x) • y) (F.map_id .two).symm).trans
        (scalar (M := B.Hom _ _) (F.hom .two .two) x)
    have hc : (resolution k).comp arrowA arrowB = ((1,0,0) : k × k × k) := by
      change ((1 : k) * 1) • ((1,0,0) : k × k × k) = _
      simp
    have hcomp := F.map_comp .zero .one .two arrowA arrowB
    rw [hc] at hcomp
    change long (extract F) x = _
    simp only [long, extract, ← hcomp]
    exact expand (M := B.Hom _ _) (F.hom .zero .two) x
  exact same _ _ rfl (heq_of_eq he)

omit hB in
lemma diagramEq (S : CoherentDiagram B) (ho : S.X = T.X)
    (a : HEq S.a T.a) (b : HEq S.b T.b) (c : HEq S.c T.c) (h : HEq S.h T.h) : S = T := by
  cases S
  cases T
  cases ho
  cases a
  cases b
  cases c
  cases h
  rfl

lemma right : extract (build T hB) = T := by
  have ha : send T .zero .one arrowA = T.a := one_smul k _
  have hb : send T .one .two arrowB = T.b := one_smul k _
  have hc : send T .zero .two arrowC = T.c := by
    change long T ((1,-1,0) : k × k × k) = _
    simp [long]
  have hh : send T .zero .two arrowH = T.h := by
    change long T ((0,0,1) : k × k × k) = _
    simp [long]
  exact diagramEq T _ rfl (heq_of_eq ha) (heq_of_eq hb) (heq_of_eq hc) (heq_of_eq hh)


end Proof

open Proof

theorem OMA.solution : type_of% @OMA.S_mo_115508.main := by
  intro k _
  refine ⟨cv, rv, ⟨aug, inc, fun _ => rfl, fun _ => rfl, HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl, retract⟩, ?_⟩
  intro B hB
  refine ⟨⟨extract, fun T => build T hB, left hB, fun T => right T hB⟩, ?_⟩
  intro F
  exact ⟨rfl, HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl⟩
