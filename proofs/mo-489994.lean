import OMAStatements.S_mo_489994
import Mathlib

-- Problem: mo-489994
-- Upstream: https://mathoverflow.net/questions/489994
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_489994
open OMA.S_mo_489994
variable {G A B E : Type} {gG : GroupData G} {a : AbGroup A} {b : AbGroup B}
  {e : AbGroup E} {M : GMod gG a} {N : GMod gG b} {P : GMod gG e}

abbrev ag (u : AbGroup A) : AddCommGroup A where
  add := u.add
  zero := u.zero
  neg := u.neg
  add_assoc := u.add_assoc
  zero_add := u.zero_add
  add_zero := u.add_zero
  neg_add_cancel := u.neg_add_cancel
  add_comm := u.add_comm
  nsmul := @nsmulRec A ⟨u.zero⟩ ⟨u.add⟩
  zsmul := @zsmulRec A ⟨u.zero⟩ ⟨u.add⟩ ⟨u.neg⟩ (@nsmulRec A ⟨u.zero⟩ ⟨u.add⟩)

theorem transfer {X Y : Type} {r : X → X → Prop} {s : Y → Y → Prop}
    (f : X → Y) (g : Y → X) (l : ∀ x, g (f x) = x) (t : ∀ y, f (g y) = y)
    (h : ∀ x z, r x z ↔ s (f x) (f z)) :
    ∃ F : Quot r → Quot s, IsBijection F ∧ ∀ x, F (Quot.mk r x) = Quot.mk s (f x) := by
  let F := Quot.map f (fun x z => (h x z).mp)
  let H := Quot.map g (show ∀ x z, s x z → r (g x) (g z) by
    intro x z
    rw [h, t, t]
    exact id)
  refine ⟨F, ⟨?_, ?_⟩, fun _ => rfl⟩
  · have L : Function.LeftInverse H F := by
      intro q
      induction q using Quot.ind with
      | _ x => exact congrArg (Quot.mk r) (l x)
    exact fun _ _ h => L.injective h
  · intro q
    induction q using Quot.ind with
    | _ y => exact ⟨Quot.mk r (g y), congrArg (Quot.mk s) (t y)⟩

variable (C : GChainComplex gG) (M)
abbrev Z (n : ℕ) := {f : GHom (C.mod n) M // isCocycle C M n f}

def up (n : ℕ) (u : Z M C n) : GChainMap C (emComplex M n) where
  f k := {
    toFun := fun x h => u.val.toFun (h ▸ x)
    map_add := by intro x y; funext h; subst k; exact u.val.map_add x y
    map_act := by intro g x; funext h; subst k; exact u.val.map_act g x }
  comm := by intro k x; funext h; subst k; exact (u.property x).symm

def down (n : ℕ) (v : GChainMap C (emComplex M n)) : Z M C n :=
  ⟨{ toFun := fun x => (v.f n).toFun x rfl
     map_add := fun x y => congrFun ((v.f n).map_add x y) rfl
     map_act := fun g x => congrFun ((v.f n).map_act g x) rfl },
   fun x => (congrFun (v.comm n x) rfl).symm⟩

theorem rel (n : ℕ) (u v : Z M C n) :
    cohomRel C M n u v ↔ GChainHomotopic (up M C n u) (up M C n v) := by
  cases n with
  | zero =>
    constructor
    · intro h
      refine ⟨fun k => { toFun := fun _ p => False.elim (Nat.succ_ne_zero k p)
                         map_add := by intro x y; funext p; cases p
                         map_act := by intro g x; funext p; cases p }, ?_, ?_⟩
      · intro x
        funext p
        change a.add (u.val.toFun x) (a.neg (v.val.toFun x)) = a.zero
        rw [h x, a.add_comm, a.neg_add_cancel]
      · intro k x; funext p; cases p
    · rintro ⟨_, h, _⟩ x
      let _ := ag a
      exact sub_eq_zero.mp (show u.val.toFun x - v.val.toFun x = 0 from congrFun (h x) rfl)
  | succ n =>
    constructor
    · rintro ⟨w, hw⟩
      refine ⟨fun k => { toFun := fun x p => w.toFun ((Nat.succ.inj p) ▸ x)
                         map_add := by intro x y; funext p; obtain rfl := Nat.succ.inj p; exact w.map_add x y
                         map_act := by intro g x; funext p; obtain rfl := Nat.succ.inj p; exact w.map_act g x },
        ?_, ?_⟩
      · intro x; funext p; cases p
      intro k x; funext p; obtain rfl := Nat.succ.inj p
      exact (hw x).trans (a.zero_add _).symm
    · rintro ⟨w, _, hw⟩
      refine ⟨{ toFun := fun x => (w n).toFun x rfl
                map_add := fun x y => congrFun ((w n).map_add x y) rfl
                map_act := fun g x => congrFun ((w n).map_act g x) rfl }, fun x => ?_⟩
      exact (congrFun (hw n x) rfl).trans (a.zero_add _)

abbrev Cross := {c : G → A // isCrossedHom M c}
def sec (c : Cross M) : SemidirectSection M where
  toFun g := (c.val g,g)
  is_section _ := rfl
  map_mul g h := Prod.ext (c.property g h) rfl

def cr (s : SemidirectSection M) : Cross M :=
  ⟨fun g => (s.toFun g).1, by
    intro g h
    have H := congrArg Prod.fst (s.map_mul g h)
    simp only [semidirectMul, s.is_section] at H
    exact H⟩

theorem sr (c d : Cross M) : cohom1Rel M c d ↔ sectionConjRel M (sec M c) (sec M d) := by
  let _ := ag a
  have inv : gG.inv gG.one = gG.one := (gG.mul_one _).symm.trans (gG.inv_mul_cancel _)
  apply exists_congr
  intro x
  apply forall_congr'
  intro g
  have neg : M.act g (-x) = -M.act g x := by
    let L : A →+ A := AddMonoidHom.mk' (M.act g) (M.act_add g)
    exact map_neg L x
  simp only [sec, semidirectMul, semidirectInv, inv, M.act_one, gG.one_mul, gG.mul_one,
    Prod.mk.injEq, and_true]
  change c.val g - d.val g = M.act g x - x ↔ d.val g = x + c.val g + M.act g (-x)
  rw [neg]
  rw [sub_eq_iff_eq_add, add_comm _ (d.val g), ← sub_eq_iff_eq_add, eq_comm]
  abel

variable {M C}
def comp (f : GHom N P) (g : GHom M N) : GHom M P where
  toFun x := f.toFun (g.toFun x)
  map_add x y := by rw [g.map_add, f.map_add]
  map_act g' x := by rw [g.map_act, f.map_act]

theorem mz (f : GHom M N) : f.toFun a.zero = b.zero := by
  let _ := ag a
  let _ := ag b
  exact map_zero (AddMonoidHom.mk' f.toFun f.map_add)

theorem ms (f : GHom M N) (x y : A) :
    f.toFun (a.add x (a.neg y)) = b.add (f.toFun x) (b.neg (f.toFun y)) := by
  let _ := ag a
  let _ := ag b
  exact map_sub (AddMonoidHom.mk' f.toFun f.map_add) x y

def diff (f g : GHom M N) : GHom M N where
  toFun x := b.add (f.toFun x) (b.neg (g.toFun x))
  map_add x y := by
    let _ := ag b
    rw [f.map_add, g.map_add]
    change (f.toFun x + f.toFun y) - (g.toFun x + g.toFun y) =
      (f.toFun x - g.toFun x) + (f.toFun y - g.toFun y)
    abel
  map_act k x := by
    let _ := ag b
    rw [f.map_act, g.map_act]
    exact (map_sub (AddMonoidHom.mk' (N.act k) (N.act_add k)) _ _).symm

def nul (M : GMod gG a) (N : GMod gG b) : GHom M N where
  toFun _ := b.zero
  map_add _ _ := (b.zero_add _).symm
  map_act k _ := by
    let _ := ag b
    exact (map_zero (AddMonoidHom.mk' (N.act k) (N.act_add k))).symm

theorem exactQ {n : ℕ} (u v : Z M C n) :
    Quot.mk (cohomRel C M n) u = Quot.mk _ v → cohomRel C M n u v := by
  let _ := ag a
  have R : ∀ x, cohomRel C M n x x := by
    cases n with
    | zero => exact fun _ _ => rfl
    | succ k =>
      intro x
      exact ⟨nul _ _, fun y => sub_self (x.val.toFun y)⟩
  have T : ∀ x y z, cohomRel C M n x z → cohomRel C M n y z → cohomRel C M n x y := by
    cases n with
    | zero => exact fun _ _ _ h j t => (h t).trans (j t).symm
    | succ k =>
      rintro x y z ⟨f,h⟩ ⟨g,j⟩
      refine ⟨diff f g, fun t => ?_⟩
      dsimp only [diff]
      rw [← h, ← j]
      exact (sub_sub_sub_cancel_right (x.val.toFun t) (y.val.toFun t) (z.val.toFun t)).symm
  let S : Setoid (Z M C n) := ⟨cohomRel C M n, R, fun {x y} h => T y x y (R y) h,
    fun {x y z} h j => T x z y h (T z y z (R z) j)⟩
  exact @Quotient.exact _ S u v

theorem acyc {n : ℕ} (h : ∀ x y : TwistedCohom C M (n+1), x = y)
    (f : GHom (C.mod (n+1)) M) (hf : isCocycle C M (n+1) f) :
    ∃ g : GHom (C.mod n) M, ∀ x, f.toFun x = g.toFun ((C.d n).toFun x) := by
  obtain ⟨g,H⟩ := exactQ (C := C) (M := M) (n := n+1) ⟨f,hf⟩ ⟨nul _ _,fun _ => rfl⟩ (h _ _)
  let _ := ag a
  exact ⟨g,fun x => (sub_zero (f.toFun x)).symm.trans (H x)⟩

variable (s : ShortExactGMod M P N)

theorem factor {D : Type} {d : AbGroup D} {L : GMod gG d} (f : GHom L P)
    (h : ∀ x, s.q.toFun (f.toFun x) = b.zero) :
    ∃ g : GHom L M, ∀ x, s.ι.toFun (g.toFun x) = f.toFun x := by
  choose g H using fun x => (s.exact _).mp (h x)
  exact ⟨{ toFun := g
           map_add := by intro x y; apply s.ι_inj; rw [s.ι.map_add, H, H, H, f.map_add]
           map_act := by intro k x; apply s.ι_inj; rw [s.ι.map_act, H, H, f.map_act] }, H⟩

variable {n : ℕ}
def link (u : Z N C n) (v : Z M C (n+1)) :=
  ∃ f : GHom (C.mod n) P, (∀ x, s.q.toFun (f.toFun x) = u.val.toFun x) ∧
    ∀ x, s.ι.toFun (v.val.toFun x) = f.toFun ((C.d n).toFun x)

theorem qi (x : A) : s.q.toFun (s.ι.toFun x) = b.zero := (s.exact _).mpr ⟨x,rfl⟩

theorem adjust (lift : ∀ k (f : GHom (C.mod k) N),
    ∃ g : GHom (C.mod k) P, ∀ x, s.q.toFun (g.toFun x) = f.toFun x)
    (u v : Z N C n) (h : cohomRel C N n u v) :
    ∃ w : GHom (C.mod n) P, isCocycle C P n w ∧
      ∀ x, s.q.toFun (w.toFun x) = b.add (u.val.toFun x) (b.neg (v.val.toFun x)) := by
  let _ := ag b
  cases n with
  | zero =>
    refine ⟨nul _ _, fun _ => rfl, fun x => ?_⟩
    rw [h x]
    exact (mz s.q).trans (sub_self (v.val.toFun x)).symm
  | succ k =>
    obtain ⟨f,H⟩ := h
    obtain ⟨g,J⟩ := lift k f
    refine ⟨comp g (C.d k), ?_, fun x => (J _).trans (H x).symm⟩
    intro x
    dsimp only [comp]
    rw [C.d_comp_d, mz]

theorem compareLink (lift : ∀ k (f : GHom (C.mod k) N),
    ∃ g : GHom (C.mod k) P, ∀ x, s.q.toFun (g.toFun x) = f.toFun x)
    (tr : ∀ x y : TwistedCohom C P n, x = y)
    {u v : Z N C n} {i j : Z M C (n+1)} (hi : link s u i) (hj : link s v j) :
    cohomRel C N n u v ↔ cohomRel C M (n+1) i j := by
  let _ := ag e
  let _ := ag b
  obtain ⟨f,F,I⟩ := hi
  obtain ⟨g,H,J⟩ := hj
  constructor
  · intro h
    obtain ⟨w,W,Q⟩ := adjust s lift u v h
    obtain ⟨r,R⟩ := factor s (diff (diff f g) w) (by
      intro x
      dsimp only [diff]
      rw [ms, ms, F, H, Q]
      exact sub_self _)
    refine ⟨r, fun x => s.ι_inj _ _ ?_⟩
    rw [ms, I, J, R]
    dsimp only [diff]
    rw [W x]
    exact (sub_zero _).symm
  · rintro ⟨r,R⟩
    let w := diff (diff f g) (comp s.ι r)
    have W : isCocycle C P n w := by
      intro x
      dsimp only [w,diff,comp]
      rw [← R, ms, I, J]
      exact sub_self _
    have Q (x) : b.add (u.val.toFun x) (b.neg (v.val.toFun x)) = s.q.toFun (w.toFun x) := by
      dsimp only [w,diff,comp]
      rw [ms, ms, F, H, qi]
      exact (sub_zero _).symm
    clear I J R F H
    revert u v Q
    generalize w = w' at W ⊢
    intro u v Q
    cases n with
    | zero =>
      have t := exactQ (C := C) (M := P) (n := 0) ⟨w',W⟩ ⟨nul _ _,fun _ => rfl⟩ (tr _ _)
      intro x
      apply sub_eq_zero.mp
      exact (Q x).trans ((congrArg s.q.toFun (t x)).trans (mz s.q))
    | succ k =>
      obtain ⟨l,L⟩ := acyc tr w' W
      exact ⟨comp s.q l, fun x => (Q x).trans (congrArg s.q.toFun (L x))⟩

theorem ontoLink (tr : ∀ x y : TwistedCohom C P (n+1), x = y)
    (v : Z M C (n+1)) : ∃ u : Z N C n, link s u v := by
  obtain ⟨f,H⟩ := acyc tr (comp s.ι v.val) (by
    intro x; dsimp only [comp]; rw [v.property x,mz])
  refine ⟨⟨comp s.q f, ?_⟩, f, fun _ => rfl, H⟩
  intro x
  dsimp only [comp]
  rw [← H]
  exact qi s _

theorem makeLink (lift : ∀ k (f : GHom (C.mod k) N),
    ∃ g : GHom (C.mod k) P, ∀ x, s.q.toFun (g.toFun x) = f.toFun x)
    (u : Z N C n) : ∃ v : Z M C (n+1), link s u v := by
  obtain ⟨f,H⟩ := lift n u.val
  obtain ⟨g,J⟩ := factor s (comp f (C.d n)) (fun x => (H _).trans (u.property x))
  refine ⟨⟨g, ?_⟩, f,H,J⟩
  intro x
  apply s.ι_inj
  rw [J, mz]
  dsimp only [comp]
  rw [C.d_comp_d, mz]

abbrev V (L : GMod z2Group intAb) (k : ℕ) := GHom (z2FreeRes.mod k) L

def gen : ℤ × ℤ := (1,0)

variable {L : GMod z2Group intAb} {k : ℕ}

theorem uniqueV (f g : V L k) (h : f.toFun gen = g.toFun gen) :
    ∀ x, f.toFun x = g.toFun x := by
  let F : ℤ × ℤ →+ ℤ := AddMonoidHom.mk' f.toFun f.map_add
  let H : ℤ × ℤ →+ ℤ := AddMonoidHom.mk' g.toFun g.map_add
  have t : F (0,1) = H (0,1) :=
    (f.map_act true gen).trans ((congrArg (L.act true) h).trans (g.map_act true gen).symm)
  rintro ⟨x,y⟩
  change F (x,y) = H (x,y)
  have p : (x,y) = x • gen + y • ((0,1) : ℤ × ℤ) := by
    ext <;> simp [gen]
  change F gen = H gen at h
  rw [p, map_add, map_add, map_zsmul, map_zsmul, map_zsmul, map_zsmul, h, t]

theorem single (D : ∀ f : V L (k+1),
    f.toFun ((z2FreeRes.d (k+1)).toFun gen) = 2 * f.toFun gen) :
    ∀ x y : TwistedCohom z2FreeRes L (k+1), x = y := by
  intro x y
  induction x using Quot.ind with
  | _ u =>
    induction y using Quot.ind with
    | _ v =>
      have zero (w : Z L z2FreeRes (k+1)) : w.val.toFun gen = 0 := by
        have h : 2 * w.val.toFun gen = 0 := (D w.val).symm.trans (w.property gen)
        omega
      apply Quot.sound
      refine ⟨nul _ _,fun x => ?_⟩
      change u.val.toFun x - v.val.toFun x = 0
      exact sub_eq_zero.mpr (uniqueV u.val v.val ((zero u).trans (zero v).symm) x)

theorem double (D : ∀ f : V L k,
    f.toFun ((z2FreeRes.d k).toFun gen) = 2 * f.toFun gen)
    (mk : ∀ i : ℤ, ∃ f : V L k, f.toFun gen = i)
    (one : ∃ f : Z L z2FreeRes (k+1), f.val.toFun gen = 1) :
    ∃ x y : TwistedCohom z2FreeRes L (k+1), x ≠ y ∧ ∀ z, z = x ∨ z = y := by
  obtain ⟨v,hv⟩ := one
  let u : Z L z2FreeRes (k+1) := ⟨nul _ _, fun _ => rfl⟩
  have hu : u.val.toFun gen = 0 := rfl
  refine ⟨Quot.mk _ u, Quot.mk _ v, ?_, ?_⟩
  · intro h
    obtain ⟨f,H⟩ := exactQ u v h
    have t : u.val.toFun gen - v.val.toFun gen = 2 * f.toFun gen := (H gen).trans (D f)
    omega
  · intro z
    induction z using Quot.ind with
    | _ w =>
      have suff (r : Z L z2FreeRes (k+1)) (h : w.val.toFun gen % 2 = r.val.toFun gen % 2) :
          Quot.mk (cohomRel z2FreeRes L (k+1)) w = Quot.mk _ r := by
        obtain ⟨f,H⟩ := mk ((w.val.toFun gen - r.val.toFun gen) / 2)
        apply Quot.sound
        refine ⟨f, uniqueV (diff w.val r.val) (comp f (z2FreeRes.d k)) ?_⟩
        change w.val.toFun gen - r.val.toFun gen = f.toFun ((z2FreeRes.d k).toFun gen)
        rw [D, H]
        omega
      by_cases h : w.val.toFun gen % 2 = 0
      · exact Or.inl (suff u (by omega))
      · exact Or.inr (suff v (by omega))

theorem plusD (f : V z2TrivMod k) : f.toFun (1,1) = 2 * f.toFun gen := by
  have t : f.toFun (1,1) = f.toFun gen + f.toFun (0,1) := f.map_add gen (0,1)
  have h : f.toFun (0,1) = f.toFun gen := f.map_act true gen
  rw [t,h,two_mul]

theorem minusD (f : V z2SignMod k) : f.toFun (1,-1) = 2 * f.toFun gen := by
  have t : f.toFun (1,-1) = f.toFun gen - f.toFun (0,1) := ms f gen (0,1)
  have h : f.toFun (0,1) = -f.toFun gen := f.map_act true gen
  rw [t,h,sub_neg_eq_add,two_mul]

def plusV (k : ℕ) (i : ℤ) : V z2TrivMod k where
  toFun p := (p.1 + p.2) * i
  map_add p q := by
    change (p.1 + q.1 + (p.2 + q.2)) * i = (p.1 + p.2) * i + (q.1 + q.2) * i
    ring
  map_act g p := by cases g; rfl; exact congrArg (· * i) (add_comm p.2 p.1)

def minusV (k : ℕ) (i : ℤ) : V z2SignMod k where
  toFun p := (p.1 - p.2) * i
  map_add p q := by
    change (p.1 + q.1 - (p.2 + q.2)) * i = (p.1 - p.2) * i + (q.1 - q.2) * i
    ring
  map_act g p := by
    cases g
    · rfl
    · change (p.2 - p.1) * i = -((p.1 - p.2) * i)
      ring

end OMA.Aux_mo_489994

open OMA.S_mo_489994 OMA.Aux_mo_489994

theorem OMA.solution : type_of% @OMA.S_mo_489994.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro G gG A a C M n
    have right (v : GChainMap C (emComplex M n)) : up M C n (down M C n v) = v := by
      have h : (up M C n (down M C n v)).f = v.f := by
        funext k
        have t : ((up M C n (down M C n v)).f k).toFun = (v.f k).toFun := by
          funext x p
          subst k
          rfl
        exact GHom.mk.injEq .. |>.mpr t
      cases v
      exact GChainMap.mk.injEq .. |>.mpr h
    obtain ⟨F,H,J⟩ := transfer (up M C n) (down M C n) (fun _ => rfl) right (rel M C n)
    exact ⟨F,H, fun u => ⟨_, J u, fun _ => rfl⟩⟩
  · intro G gG A a M
    have right (v : SemidirectSection M) : sec M (cr M v) = v := by
      have h : (sec M (cr M v)).toFun = v.toFun :=
        funext fun g => Prod.ext rfl (v.is_section g).symm
      cases v
      exact SemidirectSection.mk.injEq .. |>.mpr h
    obtain ⟨F,H,J⟩ := transfer (sec M) (cr M) (fun _ => rfl) right (sr M)
    exact ⟨F,H, fun u => ⟨_, J u, fun _ => rfl⟩⟩
  · intro G gG A E B a e b M P N s C n lift tr tr'
    choose f H using makeLink (n := n) s lift
    have R (u v : Z N C n) := compareLink s lift tr (H u) (H v)
    let F := Quot.map f (fun u v => (R u v).mp)
    refine ⟨F, ⟨?_, ?_⟩, ?_⟩
    · intro x y
      induction x using Quot.ind with
      | _ u =>
        induction y using Quot.ind with
        | _ v => exact fun h => Quot.sound ((R u v).mpr (exactQ (f u) (f v) h))
    · intro y
      induction y using Quot.ind with
      | _ v =>
        obtain ⟨u,J⟩ := ontoLink s tr' v
        exact ⟨Quot.mk _ u, Quot.sound ((compareLink s lift tr (H u) J).mp (exactQ u u rfl))⟩
    · intro u
      obtain ⟨g,J⟩ := H u
      exact ⟨f u,g,rfl,J⟩
  · refine ⟨double (k := 0) (L := z2SignMod) (fun f => minusD f) ?_ ?_,
      single (k := 0) (L := z2TrivMod) (fun f => plusD f),
      single (k := 1) (L := z2SignMod) (fun f => minusD f),
      double (k := 1) (L := z2TrivMod) (fun f => plusD f) ?_ ?_⟩
    · exact fun i => ⟨minusV 0 i, one_mul i⟩
    · refine ⟨⟨minusV 1 1, ?_⟩, rfl⟩
      intro x
      change (x.1 + x.2 - (x.1 + x.2)) * (1 : ℤ) = 0
      ring
    · exact fun i => ⟨plusV 1 i, one_mul i⟩
    · refine ⟨⟨plusV 2 1, ?_⟩, rfl⟩
      intro x
      change (x.1 - x.2 + (x.2 - x.1)) * (1 : ℤ) = 0
      ring
