import OMAStatements.S_mo_480751
import Mathlib

-- Problem: mo-480751
-- Upstream: https://mathoverflow.net/questions/480751
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_480751
namespace OMA.Aux_mo_480751

variable {A B : AbGroup}

lemma mz (f : AbHom A B) : f.toFun A.zero = B.zero :=
  (kerGroup f).zero.property

lemma diff (f : AbHom A B) (x y : A.carrier) :
    f.toFun (A.add (A.neg x) y) = B.zero ↔ f.toFun x = f.toFun y := by
  rw [f.map_add]
  have e := f.map_add (A.neg x) x
  rw [A.add_left_neg, mz] at e
  constructor
  · intro h
    have t := congrArg (B.add (B.neg (f.toFun (A.neg x)))) (e.symm.trans h.symm)
    rwa [← B.add_assoc, ← B.add_assoc, B.add_left_neg, B.zero_add, B.zero_add] at t
  · intro h
    exact (by rw [← h, ← e])

lemma inj (f : AbHom A B) :
    IsInjective f ↔ ∀ x, f.toFun x = B.zero → x = A.zero := by
  constructor
  · exact fun h x hx => h x _ (hx.trans (mz f).symm)
  · intro h x y e
    have t := congrArg (A.add x) (h _ ((diff f x y).mpr e))
    rw [← A.add_assoc, A.add_comm x (A.neg x), A.add_left_neg, A.zero_add,
      A.add_comm, A.zero_add] at t
    exact t.symm

lemma iso (f : AbHom A B) (hi : IsInjective f) (hs : IsSurjective f) :
    Nonempty (AbIso A B) := by
  choose g hg using hs
  refine ⟨⟨f, ⟨g, ?_⟩, fun x => hi _ _ (hg _), hg⟩⟩
  intro x y
  apply hi
  rw [hg, f.map_add, hg, hg]

variable (D : EHPFreudenthalData)

abbrev H (x : D.piTarget.carrier) : ℤ := D.h.toFun x

lemma hadd (x y) : H D (D.piTarget.add x y) = H D x + H D y := D.h.map_add x y

abbrev W (k : ℤ) := D.P.toFun k
lemma hp (k : ℤ) : H D (W D k) = 2*k := by
  have step (n : ℤ) : H D (W D (n+1)) = H D (W D n) + 2 := by
    exact (congrArg (H D) (D.P.map_add n (1 : ℤ))).trans ((hadd D _ _).trans (congrArg (H D (W D n) + ·) (show H D (W D 1) = 2 from D.hopf_whitehead)))
  induction k using Int.induction_on with
  | zero =>
    rw [mul_zero]
    exact (congrArg D.h.toFun (mz D.P)).trans (mz D.h)
  | succ n ih => rw [step, ih]; omega
  | pred n ih =>
    have t := step (-(n : ℤ)-1)
    rw [sub_add_cancel, ih] at t
    omega

lemma zeroiff : IsZeroHom D.E ↔ IsInjective D.h := by
  rw [inj]
  constructor
  · intro h x hx
    obtain ⟨u, rfl⟩ := (D.ehp_exact x).mp hx
    exact h u
  · exact fun h u => h _ ((D.ehp_exact _).mpr ⟨u,rfl⟩)

def inc : AbHom (kerGroup D.h) D.piStable :=
  ⟨fun x => D.stab.toFun x.val, fun x y => D.stab.map_add x.val y.val⟩

lemma ii : IsInjective (inc D) := by
  rw [inj]
  rintro ⟨x,hx⟩ e
  obtain ⟨k,rfl⟩ := (D.stab_ker x).mp e
  change H D (W D k) = 0 at hx
  rw [hp] at hx
  have hk : k = 0 := by omega
  subst k
  exact Subtype.ext (mz D.P)

lemma iz : IsZeroHom D.E ↔ IsZeroHom (inc D) := by
  rw [zeroiff, inj]
  constructor
  · intro h x
    change D.stab.toFun x.val = _
    rw [h _ x.property, mz]
  · intro h x hx
    exact congrArg Subtype.val ((ii D) ⟨x,hx⟩ _ ((h _).trans (mz (inc D)).symm))

lemma fiber (x y) (e : D.stab.toFun x = D.stab.toFun y) :
    H D x % 2 = H D y % 2 := by
  obtain ⟨k,hk⟩ := (D.stab_ker _).mp ((diff D.stab x y).mpr e)
  have t := hp D k
  unfold W at t
  rw [hk, hadd] at t
  have s := hadd D (D.piTarget.neg x) x
  rw [D.piTarget.add_left_neg, show H D D.piTarget.zero = 0 from mz D.h] at s
  omega

lemma liftEven (x) (k : ℤ) (e : H D x = 2*k) :
    ∃ a, (inc D).toFun a = D.stab.toFun x := by
  refine ⟨⟨D.piTarget.add (D.P.toFun (-k)) x, ?_⟩, ?_⟩
  · change H D _ = 0
    rw [hadd, hp D (-k), e]
    omega
  · change D.stab.toFun (D.piTarget.add _ _) = _
    rw [D.stab.map_add, (D.stab_ker _).mpr ⟨-k,rfl⟩, D.piStable.zero_add]

abbrev F := zModGroup 2 (by decide)

def bitVal (x : ℤ) : Fin 2 := ⟨(x % 2).toNat, by omega⟩

def parity : AbHom intGroup F where
  toFun := bitVal
  map_add := by
    intro (x : ℤ) (y : ℤ)
    apply Fin.ext
    change ((x + y) % 2).toNat = ((x % 2).toNat + (y % 2).toNat) % 2
    omega

lemma exactOne (ho : HasHopfInvOne D) :
    ∃ p : AbHom D.piStable F, IsShortExact _ _ _ (inc D) p := by
  choose g hg using D.stab_surj
  let f := fun y => parity.toFun (D.h.toFun (g y))
  have ev (x) : f (D.stab.toFun x) = parity.toFun (D.h.toFun x) := by
    apply Fin.ext
    change (H D (g _) % 2).toNat = (H D x % 2).toNat
    rw [fiber D _ x (hg _)]
  have add (a b) : f (D.piStable.add a b) = F.add (f a) (f b) := by
    obtain ⟨x,rfl⟩ := D.stab_surj a
    obtain ⟨y,rfl⟩ := D.stab_surj b
    rw [← D.stab.map_add, ev, ev, ev, D.h.map_add, parity.map_add]
  refine ⟨⟨f,add⟩, ii D, ?_, ?_⟩
  · obtain ⟨x,hx⟩ := ho
    intro b
    change Fin 2 at b
    fin_cases b
    · exact ⟨_, mz (show AbHom D.piStable F from ⟨f,add⟩)⟩
    · refine ⟨D.stab.toFun x, ?_⟩
      change f _ = _
      rw [ev, hx]
      rfl
  · intro b
    obtain ⟨x,rfl⟩ := D.stab_surj b
    change f _ = _ ↔ _
    rw [ev]
    constructor
    · intro e
      have t := congrArg (fun a : Fin 2 => a.val) e
      change (H D x % 2).toNat = 0 at t
      exact liftEven D x (H D x / 2) (by omega)
    · rintro ⟨a,ha⟩
      rw [← ev, ← ha]
      change f (D.stab.toFun a.val) = _
      rw [ev, a.property, mz]

lemma stableOne (p : AbHom D.piStable F) (s : IsShortExact _ _ _ (inc D) p) :
    IsZeroHom D.E ↔ Nonempty (AbIso D.piStable F) := by
  rw [iz]
  have eqv : IsZeroHom (inc D) ↔ IsInjective p := by
    rw [inj]
    constructor
    · intro h x hx
      obtain ⟨a,rfl⟩ := (s.2.2 x).mp hx
      exact h a
    · exact fun h a => h _ ((s.2.2 _).mpr ⟨a,rfl⟩)
  rw [eqv]
  refine ⟨fun h => iso p h s.2.1, ?_⟩
  rintro ⟨i⟩
  let e : D.piStable.carrier ≃ Fin 2 :=
    ⟨i.toHom.toFun, i.invHom.toFun, i.left_inv, i.right_inv⟩
  let _ : Finite D.piStable.carrier := Finite.of_injective _ e.injective
  exact Function.Surjective.injective_of_finite e (f := p.toFun) s.2.1

lemma stableTwo (ht : HasHopfInvTwoOnly D) :
    Nonempty (AbIso (kerGroup D.h) D.piStable) ∧
    (IsZeroHom D.E ↔ IsTrivialGroup D.piStable) := by
  have sur : IsSurjective (inc D) := by
    intro b
    obtain ⟨x,rfl⟩ := D.stab_surj b
    obtain ⟨k,hk⟩ := ht x
    exact liftEven D x k hk
  refine ⟨iso _ (ii D) sur, (iz D).trans ⟨?_,fun h a => h _⟩⟩
  intro h b
  obtain ⟨a,rfl⟩ := sur b
  exact h a

lemma targetTwo (ht : HasHopfInvTwoOnly D) (z : IsZeroHom D.E) :
    Nonempty (AbIso D.piTarget intGroup) := by
  have hi : IsInjective D.P := by
    intro (x : ℤ) (y : ℤ) e
    have t := hp D x
    change W D x = W D y at e
    rw [e, hp] at t
    change (x : ℤ) = y
    omega
  have hs : IsSurjective D.P := by
    intro x
    obtain ⟨k,hk⟩ := ht x
    exact ⟨k,(zeroiff D).mp z _ _ ((hp D k).trans hk.symm)⟩
  obtain ⟨i⟩ := iso D.P hi hs
  exact ⟨⟨i.invHom,i.toHom,i.right_inv,i.left_inv⟩⟩

lemma targetOne (ho : HasHopfInvOne D) (z : IsZeroHom D.E) :
    Nonempty (AbIso D.piTarget intGroup) := by
  apply iso D.h ((zeroiff D).mp z)
  intro (k : ℤ)
  obtain ⟨x,hx⟩ := ho
  change H D x = 1 at hx
  by_cases e : k % 2 = 0
  · exact ⟨W D (k/2), (hp D _).trans (by omega)⟩
  · refine ⟨D.piTarget.add (W D (k/2)) x, ?_⟩
    change H D _ = k
    rw [hadd, hp, hx]
    omega

lemma bound {d : ℕ} {hd : 0 < d} (q : AbHom A (zModGroup d hd))
    (s : IsSurjective q) (i : AbIso A F) : d ≤ 2 := by
  let f : Fin 2 → Fin d := fun a => q.toFun (i.invHom.toFun a)
  have sur : Function.Surjective f := by
    intro b
    obtain ⟨a,rfl⟩ := s b
    exact ⟨i.toHom.toFun a, congrArg q.toFun (i.left_inv a)⟩
  simpa using Fintype.card_le_of_surjective f sur

lemma small {d : ℕ} {hd : 0 < d} (q : AbHom A (zModGroup d hd))
    (s : IsSurjective q) (t : IsTrivialGroup A) (h : 2 ≤ d) : False := by
  obtain ⟨a,ha⟩ := s (⟨1,by omega⟩ : Fin d)
  rw [t a, mz] at ha
  exact Nat.zero_ne_one (congrArg (fun x : Fin d => x.val) ha)

lemma mn (f : AbHom A B) (x) : f.toFun (A.neg x) = B.neg (f.toFun x) := by
  have t := f.map_add (A.neg x) x
  rw [A.add_left_neg, mz] at t
  have u := congrArg (fun y => B.add y (B.neg (f.toFun x))) t
  rw [B.zero_add, B.add_assoc, B.add_comm (f.toFun x), B.add_left_neg,
    B.add_comm, B.zero_add] at u
  exact u.symm

variable (q : AbHom A F)

def pull : AbGroup where
  carrier := {x : intGroup.carrier × A.carrier // parity.toFun x.1 = q.toFun x.2}
  zero := ⟨(intGroup.zero,A.zero),(mz parity).trans (mz q).symm⟩
  add x y := ⟨(intGroup.add x.val.1 y.val.1,A.add x.val.2 y.val.2), by
    dsimp only
    rw [parity.map_add,q.map_add,x.property,y.property]⟩
  neg x := ⟨(intGroup.neg x.val.1,A.neg x.val.2), by
    dsimp only
    rw [mn,mn,x.property]⟩
  add_assoc x y z := Subtype.ext (Prod.ext (intGroup.add_assoc _ _ _) (A.add_assoc _ _ _))
  zero_add x := Subtype.ext (Prod.ext (intGroup.zero_add _) (A.zero_add _))
  add_comm x y := Subtype.ext (Prod.ext (intGroup.add_comm _ _) (A.add_comm _ _))
  add_left_neg x := Subtype.ext (Prod.ext (intGroup.add_left_neg _) (A.add_left_neg _))

def fstH : AbHom (pull q) intGroup := ⟨fun x => x.val.1, fun _ _ => rfl⟩

lemma evenBit (n : ℤ) : bitVal n = (0 : Fin 2) ↔ n = 2*(n/2) := by
  rw [Fin.ext_iff]
  change (n%2).toNat = 0 ↔ _
  omega

def twice (n : ℤ) : (pull q).carrier :=
  ⟨(2*n,A.zero), ((evenBit (2*n)).mpr (by omega)).trans (mz q).symm⟩

lemma bitSurj (a : Fin 2) : ∃ n : ℤ, bitVal n = a := by
  fin_cases a
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩

def model : EHPFreudenthalData where
  piUnstable := kerGroup (fstH q)
  piTarget := pull q
  piStable := A
  E := ⟨fun x => x.val, fun _ _ => rfl⟩
  h := fstH q
  P := ⟨twice q, by
    intro (x : ℤ) (y : ℤ)
    apply Subtype.ext
    apply Prod.ext
    · exact mul_add (2 : ℤ) x y
    · exact (A.zero_add _).symm⟩
  stab := ⟨fun x => x.val.2, fun _ _ => rfl⟩
  ehp_exact x := by
    constructor
    · exact fun h => ⟨⟨x,h⟩,rfl⟩
    · rintro ⟨u,rfl⟩
      exact u.property
  stab_surj := by
    intro a
    obtain ⟨n,h⟩ := bitSurj (q.toFun a)
    exact ⟨⟨(n,a),h⟩,rfl⟩
  stab_ker := by
    rintro ⟨⟨n,a⟩,h⟩
    change a = A.zero ↔ _
    constructor
    · rintro rfl
      change ℤ at n
      refine ⟨n/2,Subtype.ext (Prod.ext ?_ rfl)⟩
      exact ((evenBit n).mp (h.trans (mz q))).symm
    · rintro ⟨k,hk⟩
      exact (congrArg (fun x : (pull q).carrier => x.val.2) hk).symm
  hopf_whitehead := rfl

def ident (A : AbGroup) : AbHom A A := ⟨id, fun _ _ => rfl⟩

lemma reflIso (A : AbGroup) : Nonempty (AbIso A A) :=
  ⟨⟨ident A,ident A,fun _ => rfl,fun _ => rfl⟩⟩

def cyclic (d : ℕ) (hd : 2 ≤ d) (he : 2 ∣ d) :
    AbHom (zModGroup d (by omega)) F where
  toFun := fun (x : Fin d) => (⟨x.val % 2, by omega⟩ : Fin 2)
  map_add := by
    intro (x : Fin d) (y : Fin d)
    apply Fin.ext
    change (x.val + y.val) % d % 2 = (x.val % 2 + y.val % 2) % 2
    rw [Nat.mod_mod_of_dvd _ he]
    exact Nat.add_mod _ _ _

lemma hasOne (d : ℕ) (hd : 2 ≤ d) (he : 2 ∣ d) :
    HasHopfInvOne (model (cyclic d hd he)) :=
  ⟨⟨((1 : ℤ),(⟨1,by omega⟩ : Fin d)),rfl⟩,rfl⟩

lemma largeOne (d : ℕ) (hd : 2 ≤ d) (he : 2 ∣ d) (h : 2 < d) :
    ¬ IsZeroHom (model (cyclic d hd he)).E := by
  intro z
  obtain ⟨p,s⟩ := exactOne _ (hasOne d hd he)
  obtain ⟨i⟩ := (stableOne _ p s).mp z
  exact (Nat.not_le.mpr h) (bound (ident (zModGroup d (by omega))) (fun x => ⟨x,rfl⟩) i)

def trivialMap (A : AbGroup) : AbHom A F :=
  ⟨fun _ => F.zero,fun _ _ => (F.zero_add _).symm⟩

lemma hasTwo (A : AbGroup) : HasHopfInvTwoOnly (model (trivialMap A)) := by
  rintro ⟨⟨n,a⟩,h⟩
  change ℤ at n
  exact ⟨n/2,(evenBit n).mp h⟩

end OMA.Aux_mo_480751

open OMA.Aux_mo_480751

theorem OMA.solution : type_of% @OMA.S_mo_480751.main := by
  refine ⟨fun D => ⟨zeroiff D, ?_, ?_⟩, by omega, ?_⟩
  · intro ht
    obtain ⟨i,e⟩ := stableTwo D ht
    exact ⟨i,e,targetTwo D ht,fun _ hd q s z => small q s (e.mp z) hd⟩
  · intro ho
    obtain ⟨p,s⟩ := exactOne D ho
    have e := stableOne D p s
    refine ⟨⟨_,_,s⟩,e,targetOne D ho,?_⟩
    intro d hd q sur z
    obtain ⟨i⟩ := e.mp z
    have := bound q sur i
    omega
  · let A := zModGroup 1 (by decide)
    let B := zModGroup 3 (by decide)
    have t : IsTrivialGroup A := by
      intro (x : Fin 1)
      exact Subsingleton.elim x (0 : Fin 1)
    have ho := hasOne 2 (by decide) (by decide)
    obtain ⟨p,s⟩ := exactOne _ ho
    refine ⟨model (cyclic 2 (by decide) (by decide)),
      model (cyclic 24 (by decide) (by decide)), model (trivialMap A),
      model (cyclic 240 (by decide) (by decide)), model (trivialMap B),
      ⟨ho,reflIso F,(stableOne _ p s).mpr (reflIso F)⟩,
      ⟨hasOne _ _ _,reflIso _,largeOne _ _ _ (by decide)⟩,
      ⟨hasTwo A,t,(stableTwo _ (hasTwo A)).2.mpr t⟩,
      ⟨hasOne _ _ _,reflIso _,largeOne _ _ _ (by decide)⟩,
      ⟨hasTwo B,reflIso B,?_⟩⟩
    intro z
    exact small (ident (zModGroup 3 (by decide))) (fun x => ⟨x,rfl⟩)
      ((stableTwo _ (hasTwo B)).2.mp z) (by decide)
