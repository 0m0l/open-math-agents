import OMAStatements.S_mo_235186
import Mathlib

open OMA.S_mo_235186

namespace DieudonneProof

scoped instance group (A : AbGrp) : AddCommGroup A.Carrier where
  zero := A.zero
  add := A.add
  neg := A.neg
  add_assoc := A.add_assoc
  add_comm := A.add_comm
  zero_add := A.zero_add
  add_zero x := (A.add_comm _ _).trans (A.zero_add _)
  neg_add_cancel := A.add_left_neg
  nsmul := A.nsmul
  nsmul_zero := fun x => rfl
  nsmul_succ n x := A.add_comm x _
  zsmul := @zsmulRec _ ⟨A.zero⟩ ⟨A.add⟩ ⟨A.neg⟩ A.nsmul
  zsmul_succ' n x := A.add_comm x _

variable {A B C M L : AbGrp}

def hom (f : AbHom A B) : A.Carrier →+ B.Carrier :=
  AddMonoidHom.mk' f.toFun f.map_add

def tors (A : AbGrp) (k : ℕ) : AddSubgroup A.Carrier where
  carrier := {x | k • x = 0}
  zero_mem' := smul_zero k
  add_mem' {x y} hx hy := by
    change k • x = 0 at hx
    change k • y = 0 at hy
    change k • (x + y) = 0
    rw [smul_add, hx, hy, zero_add]
  neg_mem' {x} hx := by
    change k • x = 0 at hx
    change k • (-x) = 0
    rw [smul_neg, hx, neg_zero]

lemma four (c : SymCocycle2 A M) (x y u v : A.Carrier) :
    c.f (x + u) (y + v) + (c.f x u + c.f y v) =
    c.f (x + y) (u + v) + (c.f x y + c.f u v) := by
  have H (a b d : A.Carrier) :
      c.f b d + c.f a (b + d) = c.f (a + b) d + c.f a b := c.cocycle a b d
  have h₁ := H (x + u) y v
  have h₂ := H (x + y) u v
  have h₃ := H x u y
  have h₄ := H x y u
  rw [add_right_comm x u y] at h₁
  rw [c.sym u y, add_comm u y] at h₃
  grind

variable {k p : ℕ}

def DivBy (A : AbGrp) (k : ℕ) := Function.Surjective fun x : A.Carrier => k • x
def Killed (M : AbGrp) (k : ℕ) := ∀ x : M.Carrier, k • x = 0

lemma divPow (G : PDivisibleGroup p) (n : ℕ) : DivBy G.G (p ^ n) := by
  intro x
  induction n generalizing x with
  | zero => exact ⟨x, by simp⟩
  | succ n ih =>
    obtain ⟨y, hy⟩ := G.divisible x
    obtain ⟨z, hz⟩ := ih y
    refine ⟨z, ?_⟩
    change p ^ (n + 1) • z = x
    rw [pow_succ', mul_smul, show p ^ n • z = y from hz]
    exact hy

lemma vanish (d : DivBy A k) (t : Killed M k) (f : A.Carrier →+ M.Carrier)
    (x : A.Carrier) : f x = 0 := by
  obtain ⟨y, rfl⟩ := d x
  rw [map_nsmul, t]

def Prim (k : ℕ) (c : SymCocycle2 A M) (h : A.Carrier → M.Carrier) :=
  ∀ x y, h x + h y - h (x + y) = c.f (k • x) (k • y)

lemma normal (c : SymCocycle2 A M) (x : A.Carrier) : c.f 0 x = 0 := c.norm_zero x

lemma primitive (t : Killed M k) (c : SymCocycle2 A M) :
    ∃ h, Prim k c h := by
  have aux (n : ℕ) : ∃ h : A.Carrier → M.Carrier, ∀ x y,
      h x + h y - h (x + y) = c.f (n • x) (n • y) - n • c.f x y := by
    induction n with
    | zero => exact ⟨fun _ => 0, by simp [normal]⟩
    | succ n ih =>
      obtain ⟨h, hh⟩ := ih
      refine ⟨fun x => h x - c.f (n • x) x, fun x y => ?_⟩
      simp only [succ_nsmul, smul_add]
      have h₁ := four c (n • x) (n • y) x y
      have h₂ := hh x y
      grind
  obtain ⟨h, hh⟩ := aux k
  exact ⟨h, fun x y => by rw [hh, t, sub_zero]⟩

lemma uniq {l : ℕ} (d : DivBy A l) (t : Killed M l) {c : SymCocycle2 A M}
    {h j} (hh : Prim k c h) (hj : Prim k c j) (x : A.Carrier) : h x = j x := by
  apply sub_eq_zero.mp
  refine vanish d t (AddMonoidHom.mk' (fun a => h a - j a) ?_) x
  intro a b
  have e := (hh a b).trans (hj a b).symm
  grind

lemma tk (x : tors A k) : k • (x : A.Carrier) = 0 := x.property

noncomputable def valC (t : Killed M k) (c : SymCocycle2 A M) :
    tors A k →+ M.Carrier :=
  AddMonoidHom.mk' (fun x => (primitive t c).choose x.val) (by
    intro x y
    have e := (primitive t c).choose_spec x.val y.val
    rw [tk, tk, normal] at e
    exact (sub_eq_zero.mp e).symm)

abbrev E (A M : AbGrp) := cohomExt1AbGrp A M

noncomputable def ev (d : DivBy A k) (t : Killed M k) :
    (E A M).Carrier →+ (tors A k →+ M.Carrier) :=
  AddMonoidHom.mk' (Quot.lift (valC (A := A) t) (by
    intro c b rel
    obtain ⟨u, h0, hu⟩ := rel
    let j := (primitive t b).choose
    have hj : Prim k b j := (primitive t b).choose_spec
    have hl : Prim k c (fun x => j x + u (k • x)) := by
      intro x y
      have h := hu (k • x) (k • y)
      change c.f _ _ + -b.f _ _ = u _ + u _ + -u (k • x + k • y) at h
      simp only [smul_add]
      have h' := hj x y
      grind
    apply AddMonoidHom.ext
    intro x
    change (primitive t c).choose x.val = j x.val
    rw [uniq d t (primitive t c).choose_spec hl, tk, show u 0 = 0 from h0, add_zero])) (by
      intro a b
      refine Quot.inductionOn a fun c => Quot.inductionOn b fun e => ?_
      let h := (primitive t c).choose
      let j := (primitive t e).choose
      have h₁ : Prim k c h := (primitive t c).choose_spec
      have h₂ : Prim k e j := (primitive t e).choose_spec
      have h₃ : Prim k (symCocycle2Add A M c e) (fun x => h x + j x) := by
        intro x y
        change _ = c.f _ _ + e.f _ _
        rw [← h₁ x y, ← h₂ x y]
        grind
      exact AddMonoidHom.ext fun x => uniq d t (primitive t _).choose_spec h₃ x.val)

lemma evalPrim (d : DivBy A k) (t : Killed M k) {c : SymCocycle2 A M} {h}
    (hh : Prim k c h) (x : tors A k) :
    ev d t (cohomExt1Mk c) x = h x.val :=
  uniq d t (primitive t c).choose_spec hh x.val

lemma ev_inj (d : DivBy A k) (t : Killed M k) : Function.Injective (ev d t) := by
  apply (injective_iff_map_eq_zero _).2
  intro q
  refine Quot.inductionOn q fun c hc => ?_
  change ev d t (cohomExt1Mk c) = 0 at hc
  obtain ⟨h, hh⟩ := primitive t c
  have hz (x : tors A k) : h x.val = 0 := by
    rw [← evalPrim d t hh, hc]
    rfl
  have dd := d
  choose s hs using dd
  change ∀ x, k • s x = x at hs
  have he (x : A.Carrier) : h (s (k • x)) = h x := by
    have h₁ := hh (s (k • x) - x) x
    have h₂ : k • (s (k • x) - x) = 0 := by rw [smul_sub, hs, sub_self]
    have h₃ : h (s (k • x) - x) = 0 := hz ⟨_, h₂⟩
    rw [h₂, normal, h₃, zero_add, sub_add_cancel] at h₁
    exact (sub_eq_zero.mp h₁).symm
  refine Quot.sound ⟨fun x => h (s x), hz ⟨s 0, hs 0⟩, fun x y => ?_⟩
  change c.f x y + - (0 : M.Carrier) = h (s x) + h (s y) + -h (s (x + y))
  have e := he (s x + s y)
  rw [smul_add, hs, hs] at e
  have a := hh (s x) (s y)
  rw [hs, hs] at a
  rw [e, neg_zero, add_zero, ← sub_eq_add_neg, a]

lemma ev_surj (d : DivBy A k) (t : Killed M k) : Function.Surjective (ev d t) := by
  intro u
  have dd := d
  choose s hs using dd
  change ∀ x, k • s x = x at hs
  let r (x : A.Carrier) : tors A k :=
    ⟨x - s (k • x), by change k • (x - s (k • x)) = 0; rw [smul_sub, hs, sub_self]⟩
  let h (x : A.Carrier) := u (r x) - u (r 0)
  let F (a b : A.Carrier) := h (s a) + h (s b) - h (s a + s b)
  have he (x y : A.Carrier) : h x + h y - h (x + y) = F (k • x) (k • y) := by
    have e : r x + r y - r (x + y) =
        r (s (k • x)) + r (s (k • y)) - r (s (k • x) + s (k • y)) := by
      apply Subtype.ext
      simp only [AddSubgroup.coe_sub, AddSubgroup.coe_add, r, smul_add, hs]
      grind
    have ee := congrArg u e
    simp only [map_sub, map_add] at ee
    unfold F h
    grind
  have hn : h 0 = 0 := sub_self _
  let c : SymCocycle2 A M := {
    f := F
    sym := by
      intro x y
      unfold F
      rw [add_comm (s x), add_comm (h (s x))]
    norm_zero := by
      intro a
      obtain ⟨x, rfl⟩ := d a
      have e := he 0 x
      rw [hn, zero_add, zero_add, sub_self, smul_zero] at e
      exact e.symm
    cocycle := by
      intro a b z
      obtain ⟨x, rfl⟩ := d a
      obtain ⟨y, rfl⟩ := d b
      obtain ⟨w, rfl⟩ := d z
      change F (k • y) (k • w) + F (k • x) (k • y + k • w) =
        F (k • x + k • y) (k • w) + F (k • x) (k • y)
      rw [← smul_add, ← smul_add, ← he, ← he, ← he, ← he, add_assoc x y w]
      grind }
  refine ⟨cohomExt1Mk c, AddMonoidHom.ext fun x => ?_⟩
  rw [evalPrim d t (c := c) (h := h) he]
  have e : r x.val - r 0 = x := by
    apply Subtype.ext
    simp only [AddSubgroup.coe_sub, r, tk, smul_zero]
    grind
  exact (map_sub u _ _).symm.trans (congrArg u e)

def res (f : AbHom A B) (k : ℕ) : tors A k →+ tors B k :=
  AddMonoidHom.mk' (fun x => ⟨hom f x.val, by
    change k • hom f x.val = 0
    rw [← map_nsmul, tk, map_zero]⟩)
    (fun x y => Subtype.ext (map_add (hom f) x.val y.val))

lemma pull (da : DivBy A k) (db : DivBy B k) (t : Killed M k) (f : AbHom A B)
    (q : (E B M).Carrier) (x : tors A k) :
    ev da t ((cohomExt1Pullback f M).toFun q) x = ev db t q (res f k x) := by
  refine Quot.inductionOn q fun c => ?_
  obtain ⟨h, hh⟩ := primitive t c
  let b : SymCocycle2 A M := {
    f := fun x y => c.f (hom f x) (hom f y)
    sym := fun _ _ => c.sym _ _
    norm_zero := fun x => by change c.f (hom f 0) _ = 0; rw [map_zero, normal]
    cocycle := by
      intro x y z
      change M.add _ (c.f _ (hom f (y + z))) = M.add (c.f (hom f (x + y)) _) _
      rw [map_add, map_add]
      exact c.cocycle _ _ _ }
  have hb : Prim k b (fun x => h (hom f x)) := by
    intro x y
    simp only [b, map_add, map_nsmul]
    exact hh _ _
  exact (evalPrim da t hb x).trans (evalPrim db t hh (res f k x)).symm

lemma exactT (da : DivBy A k) (f : AbHom A B) (g : AbHom B C)
    (ex : IsShortExact f g) :
    Function.Surjective (res g k) ∧
    ∀ x : tors B k, res g k x = 0 ↔ ∃ y, res f k y = x := by
  obtain ⟨i, s, e⟩ := ex
  change Function.Injective (hom f) at i
  change ∀ x, hom g x = 0 ↔ ∃ y, hom f y = x at e
  constructor
  · intro x
    obtain ⟨b, hb⟩ := s x.val
    change hom g b = x.val at hb
    obtain ⟨a, ha⟩ := (e (k • b)).mp (by rw [map_nsmul, hb, tk])
    obtain ⟨z, rfl⟩ := da a
    refine ⟨⟨b - hom f z, ?_⟩, ?_⟩
    · change k • (b - hom f z) = 0
      rw [smul_sub, ← map_nsmul, ha, sub_self]
    · apply Subtype.ext
      change hom g (b - hom f z) = x.val
      rw [map_sub, hb, (e _).mpr ⟨z, rfl⟩, sub_zero]
  · intro x
    constructor
    · intro h
      obtain ⟨a, ha⟩ := (e x.val).mp (congrArg Subtype.val h)
      refine ⟨⟨a, ?_⟩, Subtype.ext ha⟩
      change k • a = 0
      apply i
      rw [map_nsmul, ha, tk, map_zero]
    · rintro ⟨y, rfl⟩
      exact Subtype.ext ((e _).mpr ⟨y.val, rfl⟩)

lemma exactE (da : DivBy A k) (db : DivBy B k) (dc : DivBy C k)
    (f : AbHom A B) (g : AbHom B C) (ex : IsShortExact f g) (t : Killed M k) :
    Function.Injective (cohomExt1Pullback g M).toFun ∧
    ∀ y : (E B M).Carrier, (cohomExt1Pullback f M).toFun y = 0 ↔
      ∃ x, (cohomExt1Pullback g M).toFun x = y := by
  obtain ⟨s,e⟩ := exactT da f g ex
  constructor
  · intro x y he
    apply ev_inj dc t
    apply AddMonoidHom.ext
    intro z
    obtain ⟨b, rfl⟩ := s z
    rw [← pull db dc t, ← pull db dc t, he]
  · intro y
    constructor
    · intro h
      let u := ev db t y
      have lift (x z : tors B k) (eq : res g k x = res g k z) : u x = u z := by
        obtain ⟨a, ha⟩ := (e (x - z)).mp (by rw [map_sub, eq, sub_self])
        apply sub_eq_zero.mp
        rw [← map_sub, ← ha]
        unfold u
        rw [← pull da db t, h, map_zero]
        rfl
      choose j hj using s
      let v : tors C k →+ M.Carrier := AddMonoidHom.mk' (fun c => u (j c)) (by
        intro a b
        rw [← map_add]
        apply lift
        rw [map_add, hj, hj, hj])
      obtain ⟨x, hx⟩ := ev_surj dc t v
      refine ⟨x, ev_inj db t (AddMonoidHom.ext fun z => ?_)⟩
      rw [pull db dc t, hx]
      exact lift _ z (hj _)
    · rintro ⟨x, rfl⟩
      apply ev_inj da t
      apply AddMonoidHom.ext
      intro z
      rw [pull da db t, pull db dc t, (e _).mpr ⟨z, rfl⟩, map_zero, map_zero]
      rfl

lemma zkill (hk : 0 < k) : Killed (zmodAbGrp k hk) k := by
  intro x
  have aux (n : ℕ) : ((zmodAbGrp k hk).nsmul n x : Fin k).val =
      (n * (x : Fin k).val) % k := by
    induction n with
    | zero => simp [AbGrp.nsmul, zmodAbGrp]
    | succ n ih =>
      change (x.val + ((zmodAbGrp k hk).nsmul n x : Fin k).val) % k = _
      rw [ih, Nat.add_mod_mod, Nat.succ_mul, Nat.add_comm]
  exact Fin.ext ((aux k).trans (Nat.mul_mod_right _ _))

abbrev Z (hp : 0 < p) (n : ℕ) := zmodAbGrp (p ^ n) (Nat.pow_pos hp)

def levelMap (G : PDivisibleGroup p) (n : ℕ) :
    (dieudonneAbGrp p G).Carrier →+ (E G.G (Z G.p_pos n)).Carrier :=
  AddMonoidHom.mk' (fun x => DieudonneMod.level x n) (fun _ _ => rfl)

lemma dext {G : PDivisibleGroup p} {x y : DieudonneMod p G}
    (h : ∀ n, x.level n = y.level n) : x = y := by
  have e := funext h
  cases x
  cases y
  cases e
  rfl

lemma fvLevel (d : DivBy A k) (t : Killed M k) (f g : AbHom A A)
    (h : ∀ x, g.toFun (f.toFun x) = A.nsmul p x) (q : (E A M).Carrier) :
    (cohomExt1Pullback f M).toFun ((cohomExt1Pullback g M).toFun q) = p • q := by
  apply ev_inj d t
  apply AddMonoidHom.ext
  intro x
  have e : res g k (res f k x) = p • x := Subtype.ext (h x.val)
  rw [pull d d t, pull d d t, e, map_nsmul, map_nsmul]
  rfl

lemma fv (G : PDivisibleGroup p) (x : (dieudonneAbGrp p G).Carrier) :
    (dieudonneFrob p G).toFun ((dieudonneVersch p G).toFun x) =
      (dieudonneAbGrp p G).nsmul p x ∧
    (dieudonneVersch p G).toFun ((dieudonneFrob p G).toFun x) =
      (dieudonneAbGrp p G).nsmul p x := by
  constructor
  · apply dext
    intro n
    exact (fvLevel (divPow G n) (zkill (Nat.pow_pos G.p_pos)) G.Frob G.Versch
      G.versch_frob (DieudonneMod.level x n)).trans (map_nsmul (levelMap G n) p x).symm
  · apply dext
    intro n
    exact (fvLevel (divPow G n) (zkill (Nat.pow_pos G.p_pos)) G.Versch G.Frob
      G.frob_versch (DieudonneMod.level x n)).trans (map_nsmul (levelMap G n) p x).symm

lemma idPull (q : (E A M).Carrier) :
    (cohomExt1Pullback (abHomId A) M).toFun q = q :=
  Quot.inductionOn q fun _ => rfl

abbrev Q (hp : 0 < p) := qpModZpAbGrp p hp

def point (hp : 0 < p) (a i : ℕ) : (Q hp).Carrier := Quot.mk (qpRel p) (a, i)

lemma pointMul (hp : 0 < p) (m a i : ℕ) :
    m • point hp a i = point hp (m * a) i := by
  induction m with
  | zero =>
    rw [zero_smul]
    apply Quot.sound
    change 0 * p ^ i % p ^ (0 + i) = 0 * a * p ^ 0 % p ^ (0 + i)
    simp
  | succ m ih =>
    rw [succ_nsmul, ih]
    apply Quot.sound
    change ((m * a * p ^ i + a * p ^ i) * p ^ i) % p ^ (i + i + i) =
      ((m + 1) * a * p ^ (i + i)) % p ^ (i + i + i)
    rw [pow_add p i i]
    congr 1
    ring

lemma pointZero (hp : 0 < p) (a i : ℕ) : point hp a i = 0 ↔ p ^ i ∣ a := by
  have well : ∀ x y, qpRel p x y → (p ^ x.2 ∣ x.1) = (p ^ y.2 ∣ y.1) := by
    intro x y h
    unfold qpRel at h
    have e : x.1 % p ^ x.2 * p ^ y.2 = y.1 % p ^ y.2 * p ^ x.2 := by
      rw [← Nat.mul_mod_mul_right, ← Nat.mul_mod_mul_right, ← pow_add, ← pow_add,
        add_comm y.2 x.2]
      exact h
    have u := congrArg (fun z : ℕ => z = 0) e
    simpa [Nat.dvd_iff_mod_eq_zero, hp.ne'] using u
  let test : (Q hp).Carrier → Prop := Quot.lift (fun x => p ^ x.2 ∣ x.1) well
  constructor
  · intro h
    change test (point hp a i)
    rw [h]
    exact dvd_zero _
  · intro h
    apply Quot.sound
    change a * p ^ 0 % p ^ (i + 0) = 0 * p ^ i % p ^ (i + 0)
    simp [Nat.mod_eq_zero_of_dvd h]

def gen (hp : 0 < p) (n : ℕ) : tors (Q hp) (p ^ n) :=
  ⟨point hp 1 n, by
    change p ^ n • point hp 1 n = 0
    rw [pointMul, mul_one, pointZero]⟩

lemma genMul (hp : 0 < p) (n m : ℕ) :
    (↑(m • gen hp n) : (Q hp).Carrier) = point hp m n := by
  change m • point hp 1 n = _
  rw [pointMul, mul_one]

lemma spans (hp : 0 < p) (n : ℕ) (x : tors (Q hp) (p ^ n)) :
    ∃ m : ℕ, m • gen hp n = x := by
  obtain ⟨x, hx⟩ := x
  change p ^ n • x = 0 at hx
  obtain ⟨⟨a,i⟩, rfl⟩ := Quot.exists_rep x
  change p ^ n • point hp a i = 0 at hx
  rw [pointMul, pointZero] at hx
  obtain ⟨m, hm⟩ := hx
  refine ⟨m, Subtype.ext ?_⟩
  rw [genMul]
  apply Quot.sound
  change m * p ^ i % p ^ (n + i) = a * p ^ n % p ^ (n + i)
  rw [mul_comm m, mul_comm a, hm]

lemma genEq (hp : 0 < p) (n : ℕ) (t : Killed M (p ^ n)) (y : M.Carrier)
    (a b : ℕ) (h : a • gen hp n = b • gen hp n) : a • y = b • y := by
  have aux (r s : ℕ) (le : s ≤ r) (e : r • gen hp n = s • gen hp n) :
      r • y = s • y := by
    have hz : (r - s) • gen hp n = 0 := by rw [sub_nsmul _ le, e, add_neg_cancel]
    have hd := (pointZero hp (r - s) n).mp ((genMul hp n _).symm.trans
      (congrArg Subtype.val hz))
    obtain ⟨l, hl⟩ := hd
    apply sub_eq_zero.mp
    rw [sub_eq_add_neg, ← sub_nsmul _ le, hl, mul_comm, mul_smul, t, smul_zero]
  rcases le_total b a with h' | h'
  · exact aux a b h' h
  · exact (aux b a h' h.symm).symm

lemma genBij (hp : 0 < p) (n : ℕ) (t : Killed M (p ^ n)) :
    Function.Bijective (fun u : tors (Q hp) (p ^ n) →+ M.Carrier => u (gen hp n)) := by
  constructor
  · intro u v h
    apply AddMonoidHom.ext
    intro x
    obtain ⟨m, rfl⟩ := spans hp n x
    rw [map_nsmul, map_nsmul, show u _ = v _ from h]
  · intro y
    choose j hj using spans hp n
    refine ⟨AddMonoidHom.mk' (fun x => j x • y) ?_, ?_⟩
    · intro a b
      rw [← add_smul]
      apply genEq hp n t
      rw [add_smul, hj, hj, hj]
    · change j (gen hp n) • y = y
      exact (genEq hp n t y _ 1 ((hj _).trans (one_smul _ _).symm)).trans (one_smul _ _)

lemma qdiv (hp : 0 < p) (n : ℕ) : DivBy (Q hp) (p ^ n) :=
  divPow (qpModZpPDiv p hp) n

noncomputable def iso (hp : 0 < p) (n : ℕ) :
    (E (Q hp) (Z hp n)).Carrier ≃+ (Z hp n).Carrier :=
  let t : Killed (Z hp n) (p ^ n) := zkill _
  let u := ev (qdiv hp n) t
  AddEquiv.ofBijective (AddMonoidHom.mk' (fun q => u q (gen hp n))
    (fun x y => by rw [map_add]; rfl))
    ((genBij hp n t).comp (show Function.Bijective u from
      ⟨ev_inj _ _, ev_surj _ _⟩))

lemma push {l : ℕ} (d : DivBy A k) (t : Killed M k) (d' : DivBy A l)
    (t' : Killed L l) (f : AbHom L M) (x : tors A k) (y : tors A l)
    (hl : l = k * p) (e : p • y.val = x.val) (q : (E A L).Carrier) :
    ev d t ((cohomExt1Pushforward A f).toFun q) x = f.toFun (ev d' t' q y) := by
  refine Quot.inductionOn q fun c => ?_
  obtain ⟨h, hh⟩ := primitive t' c
  let b : SymCocycle2 A M := {
    f := fun a b => hom f (c.f a b)
    sym := fun a b => congrArg (hom f) (c.sym a b)
    norm_zero := fun a => by rw [c.norm_zero]; exact map_zero (hom f)
    cocycle := by
      intro a b z
      change hom f _ + hom f _ = hom f _ + hom f _
      rw [← map_add, ← map_add]
      exact congrArg (hom f) (c.cocycle a b z) }
  obtain ⟨j, hj⟩ := primitive t b
  have hb : Prim l b (fun a => hom f (h a)) := by
    intro a z
    simp only [b, ← map_add, ← map_sub]
    exact congrArg (hom f) (hh a z)
  have hb' : Prim l b (fun a => j (p • a)) := by
    intro a z
    simp only [smul_add, hl, mul_smul]
    exact hj _ _
  have he := uniq d t hb' hb y.val
  change j (p • y.val) = f.toFun (h y.val) at he
  rw [e] at he
  exact (evalPrim d t hj x).trans (he.trans (congrArg f.toFun (evalPrim d' t' hh y).symm))

lemma step (hp : 0 < p) (n : ℕ) (q : (E (Q hp) (Z hp (n+1))).Carrier) :
    iso hp n ((cohomExt1Pushforward (Q hp) (zmodStepProj p hp n)).toFun q) =
      (zmodStepProj p hp n).toFun (iso hp (n+1) q) := by
  have e : p • (gen hp (n+1)).val = (gen hp n).val := by
    change p • point hp 1 (n+1) = point hp 1 n
    rw [pointMul, mul_one]
    apply Quot.sound
    change p * p ^ n % p ^ (n + 1 + n) = 1 * p ^ (n+1) % p ^ (n + 1 + n)
    rw [pow_succ', one_mul]
  exact push (qdiv hp n) (zkill _) (qdiv hp (n+1)) (zkill _) (zmodStepProj p hp n)
    (gen hp n) (gen hp (n+1)) (pow_succ p n) e q

def ab {A B : AbGrp} (f : A.Carrier ≃+ B.Carrier) : AbHom A B :=
  ⟨f, map_add f⟩

lemma pext {hp : 0 < p} {x y : PadicInt p hp} (h : ∀ n, x.seq n = y.seq n) :
    x = y := by
  have e := funext h
  cases x
  cases y
  cases e
  rfl

noncomputable def limIso (G : PDivisibleGroup p)
    (u : ∀ n, (E G.G (Z G.p_pos n)).Carrier ≃+ (Z G.p_pos n).Carrier)
    (hu : ∀ n q, u n ((cohomExt1Pushforward G.G (zmodStepProj p G.p_pos n)).toFun q) =
      (zmodStepProj p G.p_pos n).toFun (u (n+1) q)) :
    (dieudonneAbGrp p G).Carrier ≃+ (padicIntAbGrp p G.p_pos).Carrier where
  toFun x := ⟨fun n => u n (DieudonneMod.level x n), fun n => by
    exact (hu n (DieudonneMod.level x (n+1))).symm.trans
      (congrArg (u n) (DieudonneMod.compat x n))⟩
  invFun y := ⟨fun n => (u n).symm (PadicInt.seq y n), fun n => by
    apply (u n).injective
    rw [hu, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
    exact PadicInt.compat y n⟩
  left_inv x := dext fun n => (u n).symm_apply_apply _
  right_inv y := pext fun n => (u n).apply_symm_apply _
  map_add' x y := pext fun n => map_add (u n) (levelMap G n x) (levelMap G n y)

lemma nonzeroP (hp : 0 < p) (h : 2 ≤ p) :
    ∃ z : PadicInt p hp, z ≠ (padicIntAbGrp p hp).zero := by
  let z : PadicInt p hp := ⟨fun n => ⟨1 % p ^ n, Nat.mod_lt _ (Nat.pow_pos hp)⟩,
    fun n => Fin.ext (Nat.mod_mod_of_dvd _ (pow_dvd_pow p (Nat.le_succ n)))⟩
  refine ⟨z, fun e => ?_⟩
  have he := congrArg (fun a : PadicInt p hp => (a.seq 1 : Fin (p ^ 1)).val) e
  change 1 % p ^ 1 = 0 at he
  rw [pow_one, Nat.mod_eq_of_lt h] at he
  contradiction

end DieudonneProof

open DieudonneProof

theorem OMA.solution : type_of% @OMA.S_mo_235186.main := by
  refine ⟨?_, fun _ G x => fv G x, ?_, ?_⟩
  · intro p G M n t f x
    exact vanish (divPow G n) (M := M) t (hom f) x
  · intro p A B C f g ex _ M n t
    exact exactE (divPow A n) (divPow B n) (divPow C n) f g ex (M := M) t
  · intro p hp
    let h : 0 < p := by omega
    refine ⟨?_, ?_, ?_, nonzeroP h hp⟩
    · intro n
      let u := iso h n
      exact ⟨ab u, ab u.symm, u.symm_apply_apply, u.apply_symm_apply⟩
    · let G := qpModZpPDiv p h
      let u := limIso G (iso h) (step h)
      have hi (x : DieudonneMod p G) : (dieudonneFrob p G).toFun x = x :=
        dext fun n => idPull (A := Q h) (M := Z h n) (x.level n)
      exact ⟨ab u, ab u.symm, u.symm_apply_apply, u.apply_symm_apply, hi,
        fun x => (hi ((dieudonneVersch p G).toFun x)).symm.trans (fv G x).1⟩
    · let G := muPInftyPDiv p h
      let u := limIso G (iso h) (step h)
      have hi (x : DieudonneMod p G) : (dieudonneVersch p G).toFun x = x :=
        dext fun n => idPull (A := Q h) (M := Z h n) (x.level n)
      exact ⟨ab u, ab u.symm, u.symm_apply_apply, u.apply_symm_apply,
        fun x => (hi ((dieudonneFrob p G).toFun x)).symm.trans (fv G x).2, hi⟩
