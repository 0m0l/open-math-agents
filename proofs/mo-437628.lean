import OMAStatements.S_mo_437628
import Mathlib

-- Problem: mo-437628
-- Upstream: https://mathoverflow.net/questions/437628
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_437628
open OMA.S_mo_437628

section
variable {C : Cat} {A B D E : C.Obj} {u : C.Hom A B} {f : C.Hom A D}

def same (P Q : Pushout u f) : CatIso P.pt Q.pt where
  hom := P.desc Q.inl Q.inr Q.comm
  inv := Q.desc P.inl P.inr P.comm
  inv_hom := by apply P.desc_uniq <;> simp [C.comp_assoc, Pushout.desc_inl, Pushout.desc_inr, C.id_comp]
  hom_inv := by apply Q.desc_uniq <;> simp [C.comp_assoc, Pushout.desc_inl, Pushout.desc_inr, C.id_comp]

def paste (P : Pushout u f) (g : C.Hom D E) (Q : Pushout P.inr g) :
    Pushout u (C.comp g f) where
  pt := Q.pt
  inl := C.comp Q.inl P.inl
  inr := Q.inr
  comm := by rw [C.comp_assoc, P.comm, ← C.comp_assoc, Q.comm, C.comp_assoc]
  desc a b w := Q.desc (P.desc a (C.comp b g) (by rw [C.comp_assoc]; exact w)) b
    (by rw [P.desc_inr])
  desc_inl a b w := by rw [← C.comp_assoc, Q.desc_inl, P.desc_inl]
  desc_inr a b w := by rw [Q.desc_inr]
  desc_uniq a b h k := by
    apply Q.desc_uniq _ _ _ k
    apply P.desc_uniq
    · simpa only [C.comp_assoc] using h
    · rw [C.comp_assoc, C.comp_assoc, Q.comm, ← C.comp_assoc, ← C.comp_assoc, k]

def transportPO (P : Pushout u f) (i : CatIso P.pt E) : Pushout u f where
  pt := E
  inl := C.comp i.hom P.inl
  inr := C.comp i.hom P.inr
  comm := by rw [C.comp_assoc, C.comp_assoc, P.comm]
  desc a b w := C.comp (P.desc a b w) i.inv
  desc_inl a b w := by rw [C.comp_assoc, ← C.comp_assoc i.inv, i.inv_hom, C.id_comp, P.desc_inl]
  desc_inr a b w := by rw [C.comp_assoc, ← C.comp_assoc i.inv, i.inv_hom, C.id_comp, P.desc_inr]
  desc_uniq a b h k := by
    have e : C.comp a i.hom = C.comp b i.hom := by
      apply P.desc_uniq <;> rw [C.comp_assoc, C.comp_assoc] <;> assumption
    simpa only [C.comp_assoc, i.hom_inv, C.comp_id] using congrArg (fun z => C.comp z i.inv) e

def adjust {g : C.Hom A D} (h : f = g) (P : Pushout u f) : Pushout u g where
  pt := P.pt
  inl := P.inl
  inr := P.inr
  comm := by rw [← h, P.comm]
  desc a b w := P.desc a b (by rw [h]; exact w)
  desc_inl a b w := P.desc_inl _ _ _
  desc_inr a b w := P.desc_inr _ _ _
  desc_uniq := P.desc_uniq
end

section
variable (C : PushoutCat) (T : AugmentedPushoutFunctor C) {A B D : C.Obj}
  (u : C.Hom A B)

theorem base (f : C.Hom A D) : Nonempty (CatIso (C := C.toCat)
    (C.pushout (relTHHUnit T u) f).pt (relTHH T (C.pushout u f).inr)) := by
  let P := transportPO (C.pushout (T.map u) (T.map f)) (T.preservesPushout u f)
  let Q := relTHHPushout T (C.pushout u f).inr
  have aux (a : C.Hom (T.obj D) (T.obj (C.pushout u f).pt))
      (h : a = P.inr) (q : Pushout a (T.aug D)) :
      Nonempty (CatIso (C := C.toCat) (C.pushout (relTHHUnit T u) f).pt q.pt) := by
    subst a
    exact ⟨same (paste (relTHHPushout T u) f (C.pushout (relTHHUnit T u) f))
      (adjust (T.aug_nat f) (paste P (T.aug D) q))⟩
  exact aux _ (T.preservesPushout_inr u f).symm Q

def transPO (v : C.Hom B D) :
    Pushout (C := C.toCat) (relTHHMap T u v) (relTHHAug T u) where
  pt := relTHH T v
  inl := (relTHHPushout T (C.comp v u)).desc
    (relTHHPushout T v).inl (C.comp (relTHHPushout T v).inr u)
    (by rw [T.map_comp, ← C.comp_assoc, (relTHHPushout T v).comm,
      C.comp_assoc, T.aug_nat, C.comp_assoc])
  inr := (relTHHPushout T v).inr
  comm := by
    apply (relTHHPushout T u).desc_uniq <;>
      simp only [relTHHMap, relTHHAug, C.comp_assoc, Pushout.desc_inl, Pushout.desc_inr]
    rw [← C.comp_assoc, Pushout.desc_inl, (relTHHPushout T v).comm]
  desc a b w := (relTHHPushout T v).desc
    (C.comp a (relTHHPushout T (C.comp v u)).inl) b (by
      have h := congrArg (fun z => C.comp z (relTHHPushout T u).inl) w
      simpa only [relTHHMap, relTHHAug, C.comp_assoc, Pushout.desc_inl] using h)
  desc_inl a b w := by
    apply (relTHHPushout T (C.comp v u)).desc_uniq
    · simp only [C.comp_assoc, Pushout.desc_inl]
    · rw [C.comp_assoc, Pushout.desc_inr, ← C.comp_assoc, Pushout.desc_inr]
      have h := congrArg (fun z => C.comp z (relTHHPushout T u).inr) w.symm
      simpa only [relTHHMap, relTHHAug, C.comp_assoc, Pushout.desc_inr] using h
  desc_inr a b w := by rw [Pushout.desc_inr]
  desc_uniq a b h k := by
    apply (relTHHPushout T v).desc_uniq _ _ _ k
    simpa only [C.comp_assoc, Pushout.desc_inl] using
      congrArg (fun z => C.comp z (relTHHPushout T (C.comp v u)).inl) h
end

section
variable {R : CommRingData} (M : GradedAlg R) {d : Nat}

theorem cancel (x y z : M.deg d) (h : M.add x z = M.add y z) : x = y := by
  have e := congrArg (fun t => M.add t (M.neg z)) h
  rwa [M.add_assoc, M.add_assoc, M.add_neg, M.add_comm x, M.add_comm y,
    M.zero_add, M.zero_add] at e

theorem diff (x y : M.deg d) (h : M.add x (M.neg y) = M.zero d) : x = y :=
  cancel M x y _ (h.trans (M.add_neg y).symm)

theorem sz (r : R.carrier) : M.smul r (M.zero d) = M.zero d := by
  apply cancel M _ _ (M.smul r (M.zero d))
  rw [← M.smul_add, M.zero_add, M.zero_add]

theorem zs (x : M.deg d) : M.smul R.zero x = M.zero d := by
  apply cancel M _ _ (M.smul R.zero x)
  rw [← M.add_smul, R.zero_add, M.zero_add]

theorem combine (x y z : M.deg d) (h : M.add x (M.neg y) = z) :
    x = M.add y z := by
  rw [← h, M.add_comm y, M.add_assoc, M.add_comm (M.neg y), M.add_neg,
    M.add_comm, M.zero_add]

theorem rdiff (x y : R.carrier) (h : R.add x (R.neg y) = R.zero) : x = y := by
  have e := congrArg (fun t => R.add t y) h
  rwa [R.add_assoc, R.add_comm (R.neg y), R.add_neg, R.add_comm, R.zero_add, R.zero_add] at e
end

theorem algebra :
    (∀ (R : CommRingData) (pi : R.carrier) (M : GradedAlg R)
      (B : BocksteinBokstedtData R pi M),
      IsPiSeparatedRing R pi →
      IsPiSeparatedMod M pi →
      (∀ n : Nat, ∀ x : M.deg (2 * n + 1), x = M.zero (2 * n + 1)) ∧
      (∀ n : Nat, ∀ x y : M.deg (2 * n), M.smul pi x = M.smul pi y → x = y) ∧
      (∀ n : Nat, ∀ y : B.K.deg (2 * n), ∃ x : M.deg (2 * n), B.q (2 * n) x = y) ∧
      (∃ uLift : M.deg 2, B.q 2 uLift = B.u ∧
        (∀ n : Nat, ∀ r s : R.carrier,
          M.smul r (powDeg2 M uLift n) = M.smul s (powDeg2 M uLift n) → r = s) ∧
        (∀ n : Nat, ∀ x : M.deg (2 * n), ∀ m : Nat,
          ∃ r : R.carrier, ∃ y : M.deg (2 * n),
            x = M.add (M.smul r (powDeg2 M uLift n)) (M.smul (ringPow R pi m) y)) ∧
        (PiCompleteLift B →
          ∀ n : Nat, ∀ x : M.deg (2 * n), ∃ r : R.carrier, x = M.smul r (powDeg2 M uLift n)))) := by
  intro R p M B hr hm
  have odd (n : Nat) (x : M.deg (2*n+1)) : x = M.zero _ := by
    apply hm
    intro m
    induction m generalizing x with
    | zero => exact ⟨x, (M.one_smul x).symm⟩
    | succ m ih =>
      obtain ⟨y, rfl⟩ := (B.exact_q_pi _ x).mp (B.K_odd_zero n _)
      obtain ⟨z, hz⟩ := ih y
      exact ⟨z, by rw [hz, ringPow, M.mul_smul]⟩
  have inj (n : Nat) (x y : M.deg (2*n)) (h : M.smul p x = M.smul p y) : x = y := by
    apply diff
    have e : M.smul p (M.add x (M.neg y)) = M.zero _ := by
      rw [M.smul_add, h, ← M.smul_add, M.add_neg, sz]
    obtain ⟨z, hz⟩ := (B.exact_pi_bdry _ _).mp e
    rw [← hz, B.K_odd_zero n z, B.bdry_zero]
  have sur (n : Nat) (y : B.K.deg (2*n)) : ∃ x, B.q _ x = y := by
    cases n with
    | zero => exact B.q0_surj y
    | succ n => exact (B.exact_bdry_q (2*n+1) y).mp (odd n _)
  obtain ⟨u, hu⟩ := sur 1 B.u
  refine ⟨odd, inj, sur, u, hu, ?_⟩
  have qp (n : Nat) : B.q _ (powDeg2 M u n) = powDeg2 B.K B.u n := by
    induction n with
    | zero => exact B.q_one
    | succ n ih => exact (B.q_mul (2*n) 2 (powDeg2 M u n) u).trans (congrArg₂ (fun a b => B.K.mul (i := 2*n) (j := 2) a b) ih hu)
  constructor
  · intro n r s e
    apply rdiff
    have ker (a : R.carrier) (ha : M.smul a (powDeg2 M u n) = M.zero _) :
        a = R.zero := by
      apply hr
      intro m
      induction m generalizing a with
      | zero => exact ⟨a, (R.one_mul a).symm⟩
      | succ m ih =>
        have h := congrArg (B.q _) ha
        rw [B.q_smul, qp, B.q_zero] at h
        obtain ⟨b, rfl⟩ := B.K_even_free n a h
        rw [M.mul_smul] at ha
        obtain ⟨c, hc⟩ := ih b (inj n _ _ (ha.trans (sz M p).symm))
        exact ⟨c, by rw [hc, ringPow, R.mul_assoc]⟩
    apply ker
    rw [M.add_smul, e, ← M.add_smul, R.add_neg, zs]
  have approx (n : Nat) (x : M.deg (2*n)) :
      ∃ c : Nat → R.carrier, ∀ m, ∃ y,
        x = M.add (M.smul (piPartialSum R p c m) (powDeg2 M u n))
          (M.smul (ringPow R p m) y) := by
    have step (z : M.deg (2*n)) : ∃ a : R.carrier, ∃ y,
        z = M.add (M.smul a (powDeg2 M u n)) (M.smul p y) := by
      obtain ⟨a, ha⟩ := B.K_even_gen n (B.q _ z)
      have h : B.q _ (M.smul a (powDeg2 M u n)) = B.q _ z := by
        rw [B.q_smul, qp, ← ha]
      obtain ⟨y, hy⟩ := (B.exact_q_pi _ (M.add z (M.neg (M.smul a (powDeg2 M u n))))).mp
        (by rw [B.q_add, ← h, ← B.q_add, M.add_neg, B.q_zero])
      exact ⟨a, y, combine M _ _ _ hy⟩
    choose a next using step
    choose b hb using next
    let z : Nat → M.deg (2*n) := Nat.rec x (fun _ t => b t)
    refine ⟨fun i => a (z i), fun m => ⟨z m, ?_⟩⟩
    induction m with
    | zero => rw [piPartialSum, ringPow, zs, M.one_smul, M.zero_add]; rfl
    | succ m ih =>
      refine ih.trans ?_
      rw [piPartialSum, M.add_smul, M.add_assoc, ringPow, R.mul_comm p,
        R.mul_comm (a _), M.mul_smul, M.mul_smul, ← M.smul_add]
      exact congrArg (fun t => M.add _ (M.smul _ t)) (hb (z m))
  constructor
  · intro n x m
    obtain ⟨c, h⟩ := approx n x
    exact ⟨_, h m⟩
  intro L n x
  obtain ⟨c, h⟩ := approx n x
  refine ⟨L.piSum c, diff M _ _ (hm _ _ ?_)⟩
  intro m
  obtain ⟨y, hy⟩ := h m
  obtain ⟨t, ht⟩ := L.piSum_approx c m
  let w := M.smul t (powDeg2 M u n)
  refine ⟨M.add y (M.neg w), ?_⟩
  apply cancel M _ _ (M.smul (L.piSum c) (powDeg2 M u n))
  rw [M.add_assoc, M.add_comm (M.neg _), M.add_neg, M.add_comm x, M.zero_add,
    ht, M.add_smul, M.mul_smul, M.add_comm (M.smul _ (M.add _ _)), M.add_assoc,
    ← M.smul_add]
  have hw : M.add w (M.add y (M.neg w)) = y := by
    rw [M.add_comm y, ← M.add_assoc, M.add_neg, M.zero_add]
  change x = M.add _ (M.smul _ (M.add w (M.add y (M.neg w))))
  rw [hw]
  exact hy

def logicCat : Cat where
  Obj := Prop
  Hom a b := PLift (a → b)
  id _ := ⟨id⟩
  comp g f := ⟨g.down ∘ f.down⟩
  id_comp _ := rfl
  comp_id _ := rfl
  comp_assoc _ _ _ := rfl

def logicPO : PushoutCat where
  toCat := logicCat
  pushout {a b d} _ _ :=
    { pt := b ∨ d
      inl := ⟨Or.inl⟩
      inr := ⟨Or.inr⟩
      comm := rfl
      desc := fun g h _ => ⟨Or.rec g.down h.down⟩
      desc_inl := fun _ _ _ => rfl
      desc_inr := fun _ _ _ => rfl
      desc_uniq := fun a b _ _ => by cases a; cases b; rfl }

def bottom : AugmentedPushoutFunctor logicPO where
  obj _ := False
  map _ := ⟨False.elim⟩
  map_id _ := rfl
  map_comp _ _ := rfl
  aug _ := ⟨False.elim⟩
  aug_nat _ := rfl
  preservesPushout _ _ := ⟨⟨Or.rec id id⟩, ⟨False.elim⟩, rfl, rfl⟩
  preservesPushout_inl _ _ := rfl
  preservesPushout_inr _ _ := rfl

noncomputable section
open PowerSeries
abbrev S := PowerSeries ℤ

def ringS : CommRingData where
  carrier := S
  zero := 0
  one := 1
  add := (· + ·)
  neg := (-·)
  mul := (· * ·)
  add_assoc := add_assoc
  zero_add := zero_add
  add_comm := add_comm
  add_neg := add_neg_cancel
  mul_assoc := mul_assoc
  one_mul := one_mul
  mul_comm := mul_comm
  left_distrib := mul_add

def evenAlg {A : Type} [CommRing A] (f : S →+* A) : GradedAlg ringS where
  deg d := {x : A // d % 2 = 1 → x = 0}
  zero _ := ⟨0, fun _ => rfl⟩
  add x y := ⟨x.val + y.val, fun h => by rw [x.property h, y.property h, add_zero]⟩
  neg x := ⟨-x.val, fun h => by rw [x.property h, neg_zero]⟩
  smul r x := ⟨f r * x.val, fun h => by rw [x.property h, mul_zero]⟩
  add_assoc _ _ _ := Subtype.ext (add_assoc _ _ _)
  zero_add _ := Subtype.ext (zero_add _)
  add_comm _ _ := Subtype.ext (add_comm _ _)
  add_neg _ := Subtype.ext (add_neg_cancel _)
  one_smul x := Subtype.ext (show f 1 * x.val = x.val by rw [map_one, one_mul])
  mul_smul r s x := Subtype.ext (show f ((show S from r) * (show S from s)) * x.val = f r * (f s * x.val) by
    rw [map_mul, mul_assoc])
  smul_add _ _ _ := Subtype.ext (mul_add _ _ _)
  add_smul r s x := Subtype.ext (show f ((show S from r) + (show S from s)) * x.val = f r * x.val + f s * x.val by
    rw [map_add, add_mul])
  one := ⟨1, by simp⟩
  mul {i j} x y := ⟨x.val * y.val, by
    intro h
    by_cases hi : i % 2 = 1
    · rw [x.property hi, zero_mul]
    · rw [y.property (by omega), mul_zero]⟩
  smul_mul _ _ _ := Subtype.ext (mul_assoc _ _ _)

abbrev sourceAlg := evenAlg (RingHom.id S)
abbrev targetAlg := evenAlg (constantCoeff : S →+* ℤ)
def gen : targetAlg.deg 2 := ⟨1, by simp⟩

theorem gen_pow (n : Nat) : (powDeg2 targetAlg gen n).val = (1 : ℤ) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (powDeg2 targetAlg gen n).val * (1 : ℤ) = 1
    rw [ih, one_mul]

def liftCoeff {d : Nat} (y : targetAlg.deg d) : sourceAlg.deg d :=
  ⟨C y.val, fun h => by rw [y.property h, map_zero]⟩

theorem residue (n : Nat) (y : targetAlg.deg (2*n)) :
    y = targetAlg.smul (C y.val) (powDeg2 targetAlg gen n) := by
  apply Subtype.ext
  change y.val = constantCoeff (C y.val) * (powDeg2 targetAlg gen n).val
  rw [constantCoeff_C, gen_pow, mul_one]

def dataS : BocksteinBokstedtData ringS (X : S) sourceAlg where
  K := targetAlg
  q _ x := ⟨constantCoeff x.val, fun h => by rw [x.property h, map_zero]⟩
  q_zero _ := Subtype.ext (map_zero constantCoeff)
  q_add _ _ _ := Subtype.ext (map_add constantCoeff _ _)
  q_smul _ _ _ := Subtype.ext (map_mul constantCoeff _ _)
  q_one := Subtype.ext (map_one constantCoeff)
  q_mul _ _ _ _ := Subtype.ext (map_mul constantCoeff _ _)
  bdry d _ := sourceAlg.zero d
  bdry_zero _ := rfl
  exact_q_pi d x := by
    constructor
    · intro h
      have e : constantCoeff x.val = 0 := congrArg Subtype.val h
      obtain ⟨y, hy⟩ := X_dvd_iff.mpr e
      refine ⟨⟨y, fun hd => ?_⟩, Subtype.ext hy⟩
      exact (mul_eq_zero.mp (hy.symm.trans (x.property hd))).resolve_left X_ne_zero
    · rintro ⟨y, rfl⟩
      exact Subtype.ext (X_dvd_iff.mp (show (X : S) ∣ X * y.val from dvd_mul_right _ _))
  exact_bdry_q d y := by
    exact iff_of_true rfl ⟨liftCoeff y, Subtype.ext (constantCoeff_C _)⟩
  exact_pi_bdry d x := by
    constructor
    · intro h
      have e : (X : S) * x.val = 0 := congrArg Subtype.val h
      exact ⟨targetAlg.zero _, Subtype.ext ((mul_eq_zero.mp e).resolve_left X_ne_zero).symm⟩
    · rintro ⟨y, rfl⟩
      exact sz sourceAlg _
  q0_surj y := ⟨liftCoeff y, Subtype.ext (constantCoeff_C _)⟩
  K_odd_zero n y := Subtype.ext (y.property (by omega))
  u := gen
  K_even_gen n y := ⟨C y.val, residue n y⟩
  K_even_free n r h := by
    have e : constantCoeff (show S from r) * (powDeg2 targetAlg gen n).val = 0 :=
      congrArg Subtype.val h
    rw [gen_pow, mul_one] at e
    exact X_dvd_iff.mpr e

theorem xp (m : Nat) : ringPow ringS (X : S) m = (X : S) ^ m := by
  induction m with
  | zero => exact (pow_zero (X : S)).symm
  | succ m ih =>
    change (X : S) * (show S from ringPow ringS (X : S) m) = (X : S) ^ (m+1)
    rw [ih, pow_succ']

theorem sepS : IsPiSeparatedRing ringS (X : S) := by
  intro r h
  change (show S from r) = 0
  ext n
  obtain ⟨s, hs⟩ := h (n+1)
  rw [xp] at hs
  rw [map_zero]
  exact X_pow_dvd_iff.mp (show (X : S) ^ (n+1) ∣ (show S from r) from ⟨s, hs⟩) n (by omega)

theorem sepM : IsPiSeparatedMod sourceAlg (X : S) := by
  intro d x h
  apply Subtype.ext
  apply sepS x.val
  intro m
  obtain ⟨y, hy⟩ := h m
  exact ⟨y.val, congrArg Subtype.val hy⟩

def series (c : Nat → ringS.carrier) : S :=
  mk fun k => coeff k (show S from piPartialSum ringS (X : S) c (k+1))

def completeS : PiCompleteLift dataS where
  piSum := series
  piSum_approx c m := by
    rw [xp]
    let a (n : Nat) : S := piPartialSum ringS (X : S) c n
    have dv : (X : S)^m ∣ series c - a m := by
      apply X_pow_dvd_iff.mpr
      intro k hk
      rw [map_sub, sub_eq_zero, series, coeff_mk]
      change coeff k (a (k+1)) = coeff k (a m)
      induction m, hk using Nat.le_induction with
      | base => rfl
      | succ n hn ih =>
        have e : a (n+1) = a n + (show S from c n) * X^n := by
          change a n + (show S from c n) * (show S from ringPow ringS (X : S) n) = _
          rw [xp]
        rw [e, map_add, X_pow_dvd_iff.mp (dvd_mul_left ((X : S)^n) (show S from c n)) k hn,
          add_zero, ih]
    obtain ⟨t, ht⟩ := dv
    exact ⟨t, (sub_eq_iff_eq_add.mp ht).trans (add_comm _ _)⟩
  resLift _ y := C y.val
  resLift_spec := residue
  divPi d x h := Classical.indefiniteDescription _ ((dataS.exact_q_pi d x).mp h)
end
end OMA.Aux_mo_437628

open OMA.S_mo_437628 OMA.Aux_mo_437628 in
theorem OMA.solution : type_of% @OMA.S_mo_437628.main := by
  refine ⟨fun C T _ _ _ u f => base C T u f, ?_, algebra, ?_, ?_⟩
  · intro C T A B E u v
    exact ⟨same (C.pushout _ _) (transPO C T u v)⟩
  · refine ⟨logicPO, bottom, False, True, ⟨False.elim⟩, ?_⟩
    rintro ⟨i⟩
    exact Or.elim (i.inv.down True.intro) id id
  · exact ⟨ringS, (PowerSeries.X : S), sourceAlg, dataS, PowerSeries.X_ne_zero,
      sepS, sepM, ⟨completeS⟩⟩
