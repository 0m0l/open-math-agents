import OMAStatements.S_mo_471563
import Mathlib

-- Problem: mo-471563
-- Upstream: https://mathoverflow.net/questions/471563
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_471563
namespace OMA.Aux_mo_471563
variable {R : CRing} {G : Grp} (M : GModule R G)
instance : Zero M.carrier := ⟨M.zero⟩
instance : Add M.carrier := ⟨M.add⟩
instance : Neg M.carrier := ⟨M.neg⟩
instance : AddCommGroup M.carrier where
  add := M.add
  zero := M.zero
  neg := M.neg
  add_assoc := M.add_assoc
  add_comm := M.add_comm
  zero_add := M.zero_add
  add_zero := fun a => (M.add_comm _ _).trans (M.zero_add a)
  neg_add_cancel := M.add_left_neg
  nsmul := nsmulRec
  zsmul := zsmulRec

lemma plus (a b : M.carrier) : M.add a b = a + b := rfl
lemma minus (a : M.carrier) : M.neg a = -a := rfl
lemma z : M.zero = 0 := rfl
lemma diff (a b : M.carrier) : M.sub a b = a - b := rfl

def act (g : G.carrier) : M.carrier →+ M.carrier :=
  AddMonoidHom.mk' _ (M.smulG_add g)

lemma action (g : G.carrier) (x : M.carrier) : M.smulG g x = act M g x := rfl
lemma comp (g h : G.carrier) (x : M.carrier) :
    act M g (act M h x) = act M (G.mul g h) x := (M.smulG_mul g h x).symm

lemma complex :
    (∀ m g h, d1 M (d0 M m) g h = M.zero) ∧
    (∀ f g h k, d2 M (d1 M f) g h k = M.zero) := by
  constructor
  · intro m g h
    simp only [d1, d0, diff, plus, action, map_sub, comp, z]
    abel
  · intro f g h k
    simp only [d2, d1, diff, plus, action, map_add, map_sub, comp, G.mul_assoc, z]
    abel

variable {V W T : GModule R G}
lemma fixed (v : Z0 M) (g : G.carrier) : M.smulG g v.val = v.val :=
  sub_eq_zero.mp (show M.smulG g v.val - v.val = 0 from v.property g)

lemma coc (a : Z1 M) (g h : G.carrier) :
    a.val (G.mul g h) = M.add (M.smulG g (a.val h)) (a.val g) := by
  have e := a.property g h
  simp only [d1, diff, plus, z] at e
  rw [plus, eq_comm, ← sub_eq_zero, add_comm, add_sub_assoc, add_comm, e]

def mapped (F : V.carrier →+ T.carrier)
    (e : ∀ g x, T.smulG g (F x) = F (V.smulG g x)) (a : Z2 V) : Z2 T :=
  ⟨fun g h => F (a.val g h), by
    intro g h k
    have p := congrArg F (a.property g h k)
    simp only [d2, diff, plus, z, map_sub, map_add, map_zero, e] at p ⊢
    exact p⟩

def induced (F : V.carrier →+ T.carrier)
    (e : ∀ g x, T.smulG g (F x) = F (V.smulG g x)) : H2 V → H2 T :=
  Quot.lift (fun a => Quot.mk _ (mapped F e a)) (by
    intro a b hab
    obtain ⟨f,hf⟩ := hab
    apply Quot.sound
    refine ⟨fun g => F (f g), ?_⟩
    intro g h
    have p := congrArg F (hf g h)
    simp only [mapped, d1, diff, plus, map_sub, map_add, e] at p ⊢
    exact p)

variable (P : GBiPairing V W T)
def left (v : V.carrier) : W.carrier →+ T.carrier :=
  AddMonoidHom.mk' _ (P.pair_add_right v)
def right (w : W.carrier) : V.carrier →+ T.carrier :=
  AddMonoidHom.mk' (fun v => P.pair v w) (fun a b => P.pair_add_left a b w)

lemma eqL (v : Z0 V) (g : G.carrier) (x : W.carrier) :
    T.smulG g (left P v.val x) = left P v.val (W.smulG g x) := by
  exact (P.pair_smulG g _ _).trans (congrArg (fun y => P.pair y _) (fixed V v g))
lemma eqR (w : Z0 W) (g : G.carrier) (x : V.carrier) :
    T.smulG g (right P w.val x) = right P w.val (V.smulG g x) := by
  exact (P.pair_smulG g _ _).trans (congrArg (P.pair _) (fixed W w g))

def middle (a : Z1 V) (b : Z1 W) : Z2 T :=
  ⟨cup1Cochain P a.val b.val, by
    intro g h k
    simp only [d2, cup1Cochain, P.pair_smulG, coc V a g h, coc W b h k,
      W.smulG_add, W.smulG_mul, P.pair_add_left, P.pair_add_right]
    simp only [diff, plus, z]
    abel⟩

lemma boundL (v : V.carrier) (b : Z1 W) (g h : G.carrier) :
    P.pair (d0 V v g) (W.smulG g (b.val h)) =
      d1 T (fun i => P.pair v (b.val i)) g h := by
  rw [d0, diff, show ∀ x y w, P.pair (x - y) w = P.pair x w - P.pair y w from
    fun x y w => map_sub (right P w) x y]
  simp only [d1, P.pair_smulG, coc W b g h, P.pair_add_right]
  simp only [diff, plus]
  abel

lemma boundR (a : Z1 V) (w : W.carrier) (g h : G.carrier) :
    P.pair (a.val g) (W.smulG g (d0 W w h)) =
      d1 T (fun i => -P.pair (a.val i) (W.smulG i w)) g h := by
  have hn (x : T.carrier) : T.smulG g (-x) = -T.smulG g x := map_neg (act T g) x
  have hs (x y : W.carrier) : W.smulG g (x - y) = W.smulG g x - W.smulG g y :=
    map_sub (act W g) x y
  simp only [d1, d0, hn, P.pair_smulG, coc V a g h, P.pair_add_left, W.smulG_mul]
  rw [diff, hs, show ∀ x y, P.pair (a.val g) (x - y) = P.pair (a.val g) x - P.pair (a.val g) y
    from fun x y => map_sub (left P _) x y]
  simp only [diff, plus]
  abel

def prodMap : H1 V → H1 W → H2 T :=
  Quot.lift₂ (fun a b => Quot.mk (Cohom2 T) (middle P a b)) (by
    intro a b c e
    obtain ⟨w, hw⟩ := e
    apply Quot.sound
    refine ⟨fun i => -P.pair (a.val i) (W.smulG i w), ?_⟩
    intro g h
    rw [← boundR, ← hw h]
    exact (map_sub (left P (a.val g)) _ _).symm.trans
      (congrArg (left P (a.val g)) (map_sub (act W g) (b.val h) (c.val h)).symm)) (by
    intro a c b e
    obtain ⟨v,hv⟩ := e
    apply Quot.sound
    refine ⟨fun i => P.pair v (b.val i), ?_⟩
    intro g h
    rw [← boundL, ← hv g]
    exact (map_sub (right P (W.smulG g (b.val h))) (a.val g) (c.val g)).symm)

lemma triv (d : ℕ) (u : Fin d → R.carrier) :
    ∀ g, d0 (trivFreeMod R G d) u g = (trivFreeMod R G d).zero := by
  intro g
  exact sub_self (G := (trivFreeMod R G d).carrier) u

lemma generate (d : ℕ) (Q : GBiPairing V W (powMod d M))
    (base : ∀ (u : Fin d → R.carrier) (a : Z2 M) (b : Z2 (powMod d M)),
      (∀ g h i, b.val g h i = M.smulR (u i) (a.val g h)) →
      InCupSpan Q (Quot.mk (Cohom2 _) b)) (c : H2 (powMod d M)) : InCupSpan Q c := by
  refine Quot.inductionOn c ?_
  intro f
  have step (s : Finset (Fin d)) : ∃ b : Z2 (powMod d M),
      InCupSpan Q (Quot.mk (Cohom2 _) b) ∧
      ∀ g h i, b.val g h i = if i ∈ s then f.val g h i else M.zero := by
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨zeroZ2 _, .zero, ?_⟩
      intro g h i
      rw [if_neg (Finset.notMem_empty i)]
      rfl
    | @insert j s hj ih =>
      obtain ⟨b,hb,eb⟩ := ih
      let u := fun i : Fin d => if i = j then R.one else R.zero
      let a : Z2 M := ⟨fun g h => f.val g h j, fun g h k =>
        congrFun (f.property g h k) j⟩
      let v : Z0 (trivFreeMod R G d) := ⟨u, triv d u⟩
      let L := leftFreePairing R G d M
      let t := mapped _ (eqL L v) a
      refine ⟨addZ2 _ t b, .add (base u a t (fun _ _ _ => rfl)) hb, ?_⟩
      intro g h i
      change M.add (M.smulR (u i) (f.val g h j)) (b.val g h i) = _
      rw [eb]
      by_cases e : i = j
      · subst i
        simp only [u, if_pos rfl, M.smulR_one, if_neg hj, Finset.mem_insert_self, ↓reduceIte]
        exact (M.add_comm _ _).trans (M.zero_add _)
      · have hz (x : M.carrier) : M.smulR R.zero x = M.zero := by
          have p := M.add_smulR R.zero R.zero x
          rw [R.zero_add, plus] at p
          exact (add_left_cancel (show M.smulR R.zero x + 0 =
            M.smulR R.zero x + M.smulR R.zero x by rw [add_zero]; exact p)).symm
        simp [u, e, hz, M.zero_add]
  obtain ⟨b,hb,eb⟩ := step Finset.univ
  have E : b = f := Subtype.ext (funext fun g => funext fun h => funext fun i => by
    simpa using eb g h i)
  exact E ▸ hb

lemma addRespect (a b c : Z2 M) (e : Cohom2 M a b) :
    Cohom2 M (addZ2 M a c) (addZ2 M b c) := by
  obtain ⟨f,hf⟩ := e
  refine ⟨f, ?_⟩
  intro g h
  rw [← hf]
  simp only [addZ2, diff, plus]
  abel

lemma addNull (a b : Z2 M) (ha : Quot.mk (Cohom2 M) a = zeroH2 M)
    (hb : Quot.mk (Cohom2 M) b = zeroH2 M) :
    Quot.mk (Cohom2 M) (addZ2 M a b) = zeroH2 M := by
  let F : H2 M → H2 M := Quot.lift (fun t => Quot.mk (Cohom2 M) (addZ2 M t b))
    (fun x y e => Quot.sound (addRespect M x y b e))
  refine (congrArg F ha).trans ?_
  have e : addZ2 M (zeroZ2 M) b = b :=
    Subtype.ext (funext fun g => funext fun h => M.zero_add _)
  exact (congrArg (Quot.mk (Cohom2 M)) e).trans hb

lemma scalarNull (r : R.carrier) (a : Z2 M) (ha : Quot.mk (Cohom2 M) a = zeroH2 M) :
    Quot.mk (Cohom2 M) (smulZ2 M r a) = zeroH2 M := by
  let F : M.carrier →+ M.carrier := AddMonoidHom.mk' _ (M.smulR_add r)
  have e : ∀ g x, M.smulG g (F x) = F (M.smulG g x) := fun g => M.smulG_smulR g r
  refine (congrArg (induced F e) ha).trans ?_
  exact congrArg (Quot.mk (Cohom2 M)) (show mapped F e (zeroZ2 M) = zeroZ2 M from
    Subtype.ext (funext fun _ => funext fun _ => map_zero F))

lemma represent (a : Z2 M) (f : G.carrier → G.carrier → M.carrier) (e : a.val = f) :
    ∃ h : ∀ g h k, d2 M f g h k = M.zero,
      Quot.mk (Cohom2 M) a = Quot.mk (Cohom2 M) ⟨f,h⟩ := by
  subst f
  exact ⟨a.property,rfl⟩

lemma vanish (hv : ∀ v : Z0 V, v.val = V.zero) (hw : ∀ w : Z0 W, w.val = W.zero)
    (h1 : (∀ a : Z1 V, ∃ v, ∀ g, a.val g = d0 V v g) ∨
          (∀ b : Z1 W, ∃ w, ∀ g, b.val g = d0 W w g))
    (c : H2 T) (hc : InCupSpan P c) : c = zeroH2 T := by
  induction hc with
  | zero => rfl
  | of_cup0 v b h =>
    apply congrArg (Quot.mk (Cohom2 T))
    apply Subtype.ext
    funext g i
    change P.pair v.val (b.val g i) = T.zero
    rw [hv]
    exact map_zero (right P _)
  | of_cup2 a w h =>
    apply congrArg (Quot.mk (Cohom2 T))
    apply Subtype.ext
    funext g i
    change P.pair (a.val g i) (W.smulG (G.mul g i) w.val) = T.zero
    rw [fixed W w, hw]
    exact map_zero (left P _)
  | of_cup1 a b h =>
    apply Quot.sound
    rcases h1 with hl | hr
    · obtain ⟨v,e⟩ := hl a
      refine ⟨fun i => P.pair v (b.val i), ?_⟩
      intro g i
      change P.pair (a.val g) (W.smulG g (b.val i)) - 0 = _
      rw [sub_zero, e, boundL]
    · obtain ⟨w,e⟩ := hr b
      refine ⟨fun i => -P.pair (a.val i) (W.smulG i w), ?_⟩
      intro g i
      change P.pair (a.val g) (W.smulG g (b.val i)) - 0 = _
      rw [sub_zero, e, boundR]
  | add _ _ ha hb => exact addNull T _ _ ha hb
  | smul r _ ha => exact scalarNull T r _ ha

end OMA.Aux_mo_471563

open OMA.Aux_mo_471563

theorem OMA.solution : type_of% @OMA.S_mo_471563.main := by
  refine ⟨fun _ _ M => complex M, ?_, ?_, ?_, fun _ _ _ _ _ P => vanish P⟩
  · intro R G V W T P
    refine ⟨⟨fun v => induced _ (eqL P v), ?_⟩, ⟨prodMap P, ?_⟩,
      ⟨fun a w => induced _ (eqR P w) a, ?_⟩⟩
    · intro v b
      exact ⟨(mapped _ (eqL P v) b).property, rfl⟩
    · intro a b
      exact ⟨(middle P a b).property, rfl⟩
    · intro a w
      apply represent T (mapped _ (eqR P w) a)
      funext g h
      unfold cup2Cochain
      rw [fixed W w]
      rfl
  · intro R G d W
    apply generate W d
    intro u a b e
    let v : Z0 (trivFreeMod R G d) := ⟨u, triv d u⟩
    let L := leftFreePairing R G d W
    have E : b = mapped _ (eqL L v) a :=
      Subtype.ext (funext fun g => funext fun h => funext (e g h))
    rw [E]
    exact InCupSpan.of_cup0 v a (mapped _ (eqL L v) a).property
  · intro R G d V
    apply generate V d
    intro u a b e
    let w : Z0 (trivFreeMod R G d) := ⟨u, triv d u⟩
    let L := rightFreePairing R G d V
    have E : b = mapped _ (eqR L w) a :=
      Subtype.ext (funext fun g => funext fun h => funext (e g h))
    rw [E]
    exact InCupSpan.of_cup2 a w (mapped _ (eqR L w) a).property
