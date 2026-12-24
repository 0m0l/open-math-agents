import OMAStatements.S_mo_498866
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_498866
instance abZero (G : AbGroup) : Zero G.Carrier := ⟨G.zero⟩
instance abAdd (G : AbGroup) : Add G.Carrier := ⟨G.add⟩
instance abNeg (G : AbGroup) : Neg G.Carrier := ⟨G.neg⟩

instance abACG (G : AbGroup) : AddCommGroup G.Carrier where
  add_assoc := G.add_assoc
  zero_add := G.zero_add
  add_zero := G.add_zero
  neg_add_cancel := G.add_left_neg
  add_comm := G.add_comm
  nsmul := nsmulRec
  zsmul := zsmulRec

theorem ag_add (G : AbGroup) (x y : G.Carrier) : G.add x y = x + y := rfl
theorem ag_neg (G : AbGroup) (x : G.Carrier) : G.neg x = -x := rfl
theorem ag_zero (G : AbGroup) : G.zero = 0 := rfl

theorem ah_add {G H : AbGroup} (f : AbHom G H) (x y : G.Carrier) :
    f.toFun (x + y) = f.toFun x + f.toFun y := f.map_add x y
theorem ah_neg {G H : AbGroup} (f : AbHom G H) (x : G.Carrier) :
    f.toFun (-x) = -f.toFun x := f.map_neg x
theorem ah_zero {G H : AbGroup} (f : AbHom G H) : f.toFun 0 = 0 := f.map_zero
theorem ah_sub {G H : AbGroup} (f : AbHom G H) (x y : G.Carrier) :
    f.toFun (x - y) = f.toFun x - f.toFun y := by
  rw [sub_eq_add_neg, ah_add, ah_neg, ← sub_eq_add_neg]

def trF (F : Int → AbGroup) {a b : Int} (h : a = b) (x : (F a).Carrier) : (F b).Carrier :=
  @Eq.rec Int a (fun x _ => (F x).Carrier) x b h

theorem trF_add (F : Int → AbGroup) {a b : Int} (h : a = b) (x y : (F a).Carrier) :
    trF F h (x + y) = trF F h x + trF F h y := by subst h; rfl
theorem trF_neg (F : Int → AbGroup) {a b : Int} (h : a = b) (x : (F a).Carrier) :
    trF F h (-x) = -trF F h x := by subst h; rfl
theorem trF_zero (F : Int → AbGroup) {a b : Int} (h : a = b) :
    trF F h (0 : (F a).Carrier) = 0 := by subst h; rfl
theorem trF_sub (F : Int → AbGroup) {a b : Int} (h : a = b) (x y : (F a).Carrier) :
    trF F h (x - y) = trF F h x - trF F h y := by subst h; rfl
theorem trF_hom (F G : Int → AbGroup) (φ : ∀ n, AbHom (F n) (G n)) {a b : Int} (h : a = b)
    (x : (F a).Carrier) : (φ b).toFun (trF F h x) = trF G h ((φ a).toFun x) := by subst h; rfl
theorem trF_trans (F : Int → AbGroup) {a b c : Int} (h1 : a = b) (h2 : b = c) (x : (F a).Carrier) :
    trF F h2 (trF F h1 x) = trF F (h1.trans h2) x := by subst h1; subst h2; rfl
theorem trF_rfl (F : Int → AbGroup) {a : Int} (h : a = a) (x : (F a).Carrier) :
    trF F h x = x := rfl
theorem trF_d (A : CochainComplex) {a b : Int} (h : a = b) (x : (A.obj a).Carrier) :
    (A.d b).toFun (trF A.obj h x) = trF A.obj (congrArg (· + 1) h) ((A.d a).toFun x) := by
  subst h; rfl
theorem trF_shift (A : CochainComplex) {a b : Int} (h : a = b) (x : (A.obj (a + 1)).Carrier) :
    trF (fun n => A.obj (n + 1)) h x = trF A.obj (congrArg (· + 1) h) x := by subst h; rfl
theorem trF_tot {A B C : CochainComplex} (ses : ShortExactComplex A B C) {a b : Int} (h : a = b)
    (p : ((totComplex ses).obj a).Carrier) :
    trF (totComplex ses).obj h p = (trF (fun n => A.obj (n + 1)) h p.1, trF B.obj h p.2) := by
  subst h; rfl

def Bd (A : CochainComplex) (n : Int) (z : (A.obj n).Carrier) : Prop :=
  ∃ w, trF A.obj (Int.sub_add_cancel n 1) ((A.d (n - 1)).toFun w) = z

theorem Bd_of (A : CochainComplex) {m n : Int} (h : m + 1 = n) (w : (A.obj m).Carrier) :
    Bd A n (trF A.obj h ((A.d m).toFun w)) := by
  have hm : m = n - 1 := by omega
  refine ⟨trF A.obj hm w, ?_⟩
  rw [trF_d, trF_trans]

theorem Bd_iff (A : CochainComplex) {m n : Int} (h : m + 1 = n) (z : (A.obj n).Carrier) :
    Bd A n z ↔ ∃ w : (A.obj m).Carrier, trF A.obj h ((A.d m).toFun w) = z := by
  constructor
  · rintro ⟨w, rfl⟩
    have hm : n - 1 = m := by omega
    refine ⟨trF A.obj hm w, ?_⟩
    rw [trF_d, trF_trans]
  · rintro ⟨w, rfl⟩
    exact Bd_of A h w

theorem Bd_zero (A : CochainComplex) (n : Int) : Bd A n 0 :=
  ⟨0, by rw [ah_zero, trF_zero]⟩

theorem Bd_add (A : CochainComplex) (n : Int) (x y : (A.obj n).Carrier) (hx : Bd A n x)
    (hy : Bd A n y) : Bd A n (x + y) := by
  obtain ⟨w1, rfl⟩ := hx
  obtain ⟨w2, rfl⟩ := hy
  exact ⟨w1 + w2, by rw [ah_add, trF_add]⟩

theorem Bd_neg (A : CochainComplex) (n : Int) (x : (A.obj n).Carrier) (hx : Bd A n x) :
    Bd A n (-x) := by
  obtain ⟨w1, rfl⟩ := hx
  exact ⟨-w1, by rw [ah_neg, trF_neg]⟩

theorem Bd_sub (A : CochainComplex) (n : Int) (x y : (A.obj n).Carrier) (hx : Bd A n x)
    (hy : Bd A n y) : Bd A n (x - y) := by
  rw [sub_eq_add_neg]; exact Bd_add A n _ _ hx (Bd_neg A n _ hy)

theorem Bd_map {A B : CochainComplex} (φ : CochainMap A B) (n : Int) (x : (A.obj n).Carrier)
    (hx : Bd A n x) : Bd B n ((φ.f n).toFun x) := by
  obtain ⟨w, rfl⟩ := hx
  refine ⟨(φ.f (n - 1)).toFun w, ?_⟩
  rw [φ.comm, trF_hom A.obj B.obj φ.f]

theorem rel_iff (A : CochainComplex) (n : Int) (x y : Cocycle A n) :
    CohomRel A n x y ↔ Bd A n (x.1 - y.1) := Iff.rfl

theorem rel_equiv (A : CochainComplex) (n : Int) : Equivalence (CohomRel A n) where
  refl x := by rw [rel_iff, sub_self]; exact Bd_zero A n
  symm := by
    intro x y h
    rw [rel_iff] at *
    have := Bd_neg A n _ h
    rwa [neg_sub] at this
  trans := by
    intro x y z h1 h2
    rw [rel_iff] at *
    have := Bd_add A n _ _ h1 h2
    rwa [sub_add_sub_cancel] at this

theorem cohom_eq (A : CochainComplex) (n : Int) (x y : Cocycle A n) :
    (Quot.mk _ x : Cohom A n) = Quot.mk _ y ↔ Bd A n (x.1 - y.1) := by
  constructor
  · intro h
    have := Quot.eqvGen_exact h
    exact ((rel_equiv A n).eqvGen_iff).mp this
  · intro h
    exact Quot.sound h

theorem cohom_zero_iff (A : CochainComplex) (n : Int) (x : Cocycle A n) :
    (Quot.mk _ x : Cohom A n) = cohomZero A n ↔ Bd A n x.1 := by
  refine (cohom_eq A n x _).trans ?_
  change Bd A n (x.1 - 0) ↔ _
  rw [sub_zero]

def cohomMap {A B : CochainComplex} (φ : CochainMap A B) (n : Int) : Cohom A n → Cohom B n :=
  Quot.lift (fun x => Quot.mk _ (cocycleMap φ n x)) (by
    intro x y h
    refine (cohom_eq B n _ _).mpr ?_
    have := Bd_map φ n (x.1 - y.1) h
    rwa [ah_sub] at this)

theorem cocycle_ext {A : CochainComplex} {n : Int} (x y : Cocycle A n) (h : x.1 = y.1) : x = y :=
  Subtype.ext h

section totsec
variable {A B C : CochainComplex} (ses : ShortExactComplex A B C)

theorem tot_d (n : Int) (p : ((totComplex ses).obj n).Carrier) :
    ((totComplex ses).d n).toFun p =
      (-(A.d (n + 1)).toFun p.1, (ses.f.f (n + 1)).toFun p.1 + (B.d n).toFun p.2) := rfl

theorem tot_fst_sub (n : Int) (p q : ((totComplex ses).obj n).Carrier) : (p - q).1 = p.1 - q.1 := rfl
theorem tot_snd_sub (n : Int) (p q : ((totComplex ses).obj n).Carrier) : (p - q).2 = p.2 - q.2 := rfl
theorem tot_zero (n : Int) : (0 : ((totComplex ses).obj n).Carrier) = (0, 0) := rfl
theorem tot_ext (n : Int) (p q : ((totComplex ses).obj n).Carrier) (h1 : p.1 = q.1) (h2 : p.2 = q.2) :
    p = q := Prod.ext h1 h2

theorem gf_zero (n : Int) (a : (A.obj n).Carrier) :
    (ses.g.f n).toFun ((ses.f.f n).toFun a) = 0 := (ses.exact_B n _).mpr ⟨a, rfl⟩

theorem f_eq_zero (n : Int) (a : (A.obj n).Carrier) (h : (ses.f.f n).toFun a = 0) : a = 0 :=
  ses.f_inj n (h.trans (ah_zero _).symm)

theorem tot_cocycle (n : Int) (p : ((totComplex ses).obj n).Carrier)
    (h : ((totComplex ses).d n).toFun p = 0) :
    (A.d (n + 1)).toFun p.1 = 0 ∧ (ses.f.f (n + 1)).toFun p.1 + (B.d n).toFun p.2 = 0 := by
  rw [tot_d] at h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  exact ⟨neg_eq_zero.mp h1, h2⟩

theorem part1_surj (n : Int) : Function.Surjective (cohomMap (totToC ses) n) := by
  intro c
  induction c using Quot.ind with
  | mk x =>
  obtain ⟨b, hb⟩ := ses.g_surj n x.1
  have hdb : (ses.g.f (n + 1)).toFun ((B.d n).toFun b) = 0 := by
    rw [← ses.g.comm, hb, x.2]; rfl
  obtain ⟨a', ha'⟩ := (ses.exact_B (n + 1) _).mp hdb
  have hda' : (A.d (n + 1)).toFun a' = 0 := by
    apply f_eq_zero ses
    rw [← ses.f.comm, ha', B.d_sq]; rfl
  refine ⟨Quot.mk _ ⟨((-a' : (A.obj (n + 1)).Carrier), b), ?_⟩, ?_⟩
  · apply tot_ext
    · show -(A.d (n + 1)).toFun (-a') = 0
      rw [ah_neg, hda', neg_zero, neg_zero]
    · show (ses.f.f (n + 1)).toFun (-a') + (B.d n).toFun b = 0
      rw [ah_neg, ha', neg_add_cancel]
  · show (Quot.mk _ _ : Cohom C n) = Quot.mk _ x
    congr 1
    exact Subtype.ext hb

theorem part1_inj (n : Int) : Function.Injective (cohomMap (totToC ses) n) := by
  intro s1 s2
  induction s1 using Quot.ind with
  | mk t1 =>
  induction s2 using Quot.ind with
  | mk t2 =>
  intro h
  have h' := (cohom_eq C n _ _).mp h
  refine (cohom_eq _ n _ _).mpr ?_
  change Bd C n ((ses.g.f n).toFun t1.1.2 - (ses.g.f n).toFun t2.1.2) at h'
  rw [← ah_sub] at h'
  have hz1 := tot_cocycle ses n t1.1 t1.2
  have hz2 := tot_cocycle ses n t2.1 t2.2
  obtain ⟨wc, hwc⟩ := h'
  obtain ⟨wb, rfl⟩ := ses.g_surj (n - 1) wc
  have hH : n - 1 + 1 = n := Int.sub_add_cancel n 1
  have hgam : (ses.g.f n).toFun ((t1.1.2 - t2.1.2) - trF B.obj hH ((B.d (n - 1)).toFun wb)) = 0 := by
    rw [ah_sub, trF_hom B.obj C.obj ses.g.f, ← ses.g.comm]
    rw [sub_eq_zero]; exact hwc.symm
  obtain ⟨γ, hγ⟩ := (ses.exact_B n _).mp hgam
  refine ⟨((trF A.obj hH.symm γ, wb) : ((totComplex ses).obj (n - 1)).Carrier), ?_⟩
  rw [trF_tot]
  apply tot_ext
  · rw [tot_fst_sub]
    show trF (fun k => A.obj (k + 1)) hH (-(A.d (n - 1 + 1)).toFun (trF A.obj hH.symm γ)) = t1.1.1 - t2.1.1
    rw [trF_shift, trF_neg, trF_d, trF_trans, trF_rfl]
    -- f(α + dγ) = 0
    have key : (ses.f.f (n + 1)).toFun ((t1.1.1 - t2.1.1) + (A.d n).toFun γ) = 0 := by
      rw [ah_add, ah_sub, ← ses.f.comm, hγ]
      rw [ah_sub, ah_sub, trF_d, B.d_sq]
      have e1 := hz1.2
      have e2 := hz2.2
      have : trF B.obj (congrArg (· + 1) hH) (0 : (B.obj (n - 1 + 1 + 1)).Carrier) = 0 := trF_zero _ _
      change _ + (_ - _ - trF B.obj (congrArg (· + 1) hH) (0 : (B.obj (n - 1 + 1 + 1)).Carrier)) = 0
      rw [this, sub_zero]
      rw [eq_neg_of_add_eq_zero_left e1, eq_neg_of_add_eq_zero_left e2]
      abel
    have := f_eq_zero ses _ _ key
    rw [← sub_eq_zero]
    rw [show -(A.d n).toFun γ - (t1.1.1 - t2.1.1) = -((t1.1.1 - t2.1.1) + (A.d n).toFun γ) by abel,
      this, neg_zero]
  · rw [tot_snd_sub]
    show trF B.obj hH ((ses.f.f (n - 1 + 1)).toFun (trF A.obj hH.symm γ) + (B.d (n - 1)).toFun wb) =
      t1.1.2 - t2.1.2
    rw [trF_add, trF_hom A.obj B.obj ses.f.f, trF_trans, trF_rfl, hγ]
    abel

theorem part1 (n : Int) : Function.Bijective (cohomMap (totToC ses) n) :=
  ⟨part1_inj ses n, part1_surj ses n⟩

end totsec

section lessec
variable {A B C : CochainComplex} (ses : ShortExactComplex A B C)

def jMap : CochainMap B (totComplex ses) where
  f n :=
    { toFun := fun b => ((0 : (A.obj (n + 1)).Carrier), b)
      map_zero := rfl
      map_add := fun x y => Prod.ext (zero_add (0 : (A.obj (n + 1)).Carrier)).symm rfl
      map_neg := fun x => Prod.ext (neg_zero (G := (A.obj (n + 1)).Carrier)).symm rfl }
  comm n x := by
    apply Prod.ext
    · show -(A.d (n + 1)).toFun 0 = 0
      rw [ah_zero, neg_zero]
    · show (ses.f.f (n + 1)).toFun 0 + (B.d n).toFun x = (B.d n).toFun x
      rw [ah_zero, zero_add]

def qMap (n : Int) : Cohom (totComplex ses) n → Cohom A (n + 1) :=
  Quot.lift (fun t => (Quot.mk _ ⟨t.1.1, (tot_cocycle ses n t.1 t.2).1⟩ : Cohom A (n + 1))) (by
    intro t t' h
    refine (cohom_eq A (n + 1) _ _).mpr ?_
    obtain ⟨w, hw⟩ := h
    have hw' : trF (totComplex ses).obj (Int.sub_add_cancel n 1) (((totComplex ses).d (n - 1)).toFun w)
        = t.1 - t'.1 := hw
    have h1 := congrArg Prod.fst hw'
    rw [trF_tot] at h1
    change trF (fun k => A.obj (k + 1)) _ (-(A.d (n - 1 + 1)).toFun w.1) = t.1.1 - t'.1.1 at h1
    change Bd A (n + 1) (t.1.1 - t'.1.1)
    rw [← h1, trF_shift, ← ah_neg]
    exact Bd_of A _ _)

theorem part2 :
    ∃ (Hf : ∀ n, Cohom A n → Cohom B n)
      (Hg : ∀ n, Cohom B n → Cohom C n)
      (j : ∀ n, Cohom B n → Cohom (totComplex ses) n)
      (q : ∀ n, Cohom (totComplex ses) n → Cohom A (n + 1))
      (p : ∀ n, Cohom (totComplex ses) n → Cohom C n),
      (∀ n, Function.Bijective (p n)) ∧
      (∀ n (x : Cocycle A n), Hf n (Quot.mk _ x) = Quot.mk _ (cocycleMap ses.f n x)) ∧
      (∀ n (y : Cocycle B n), Hg n (Quot.mk _ y) = Quot.mk _ (cocycleMap ses.g n y)) ∧
      (∀ n b, p n (j n b) = Hg n b) ∧
      (∀ n b, j n b = cohomZero (totComplex ses) n ↔ ∃ a, Hf n a = b) ∧
      (∀ n t, q n t = cohomZero A (n + 1) ↔ ∃ b, j n b = t) ∧
      (∀ n a, Hf (n + 1) a = cohomZero B (n + 1) ↔ ∃ t, q n t = a) := by
  refine ⟨cohomMap ses.f, cohomMap ses.g, cohomMap (jMap ses), qMap ses, cohomMap (totToC ses),
    part1 ses, fun _ _ => rfl, fun _ _ => rfl, ?_, ?_, ?_, ?_⟩
  · intro n b
    induction b using Quot.ind
    rfl
  · intro n b
    induction b using Quot.ind with
    | mk y =>
    have hH : n - 1 + 1 = n := Int.sub_add_cancel n 1
    refine (cohom_zero_iff _ n _).trans ⟨?_, ?_⟩
    · rintro ⟨w, hw⟩
      have h1 := congrArg Prod.fst hw
      have h2 := congrArg Prod.snd hw
      rw [trF_tot] at h1 h2
      change trF (fun k => A.obj (k + 1)) hH (-(A.d (n - 1 + 1)).toFun w.1) = 0 at h1
      change trF B.obj hH ((ses.f.f (n - 1 + 1)).toFun w.1 + (B.d (n - 1)).toFun w.2) = y.1 at h2
      rw [trF_shift, trF_neg, ← trF_d A hH, neg_eq_zero] at h1
      refine ⟨Quot.mk _ ⟨trF A.obj hH w.1, h1⟩, ?_⟩
      refine (cohom_eq B n _ _).mpr ?_
      change Bd B n ((ses.f.f n).toFun (trF A.obj hH w.1) - y.1)
      rw [← h2, trF_add, trF_hom A.obj B.obj ses.f.f, sub_add_cancel_left, ← trF_neg, ← ah_neg]
      exact ⟨_, rfl⟩
    · rintro ⟨a, ha⟩
      induction a using Quot.ind with
      | mk x =>
      have := (cohom_eq B n _ _).mp ha
      obtain ⟨wb, hwb⟩ := this
      change _ = (ses.f.f n).toFun x.1 - y.1 at hwb
      refine ⟨((trF A.obj hH.symm x.1, -wb) : ((totComplex ses).obj (n - 1)).Carrier), ?_⟩
      rw [trF_tot]
      apply Prod.ext
      · show trF (fun k => A.obj (k + 1)) hH (-(A.d (n - 1 + 1)).toFun (trF A.obj hH.symm x.1)) = 0
        rw [trF_shift, trF_neg, trF_d, trF_trans, trF_rfl, x.2]
        exact neg_zero
      · show trF B.obj hH ((ses.f.f (n - 1 + 1)).toFun (trF A.obj hH.symm x.1) + (B.d (n - 1)).toFun (-wb)) = y.1
        rw [trF_add, trF_hom A.obj B.obj ses.f.f, trF_trans, trF_rfl, ah_neg, trF_neg, hwb]
        abel
  · intro n t
    induction t using Quot.ind with
    | mk z =>
    have hz := tot_cocycle ses n z.1 z.2
    have hH : n - 1 + 1 = n := Int.sub_add_cancel n 1
    constructor
    · intro h
      have h' := (cohom_zero_iff A (n + 1) _).mp h
      obtain ⟨wa, hwa⟩ := (Bd_iff A (m := n) rfl _).mp h'
      rw [trF_rfl] at hwa
      change (A.d n).toFun wa = z.1.1 at hwa
      have hb : (B.d n).toFun (z.1.2 + (ses.f.f n).toFun wa) = 0 := by
        rw [ah_add, ses.f.comm, hwa]; exact (add_comm _ _).trans hz.2
      refine ⟨Quot.mk _ ⟨z.1.2 + (ses.f.f n).toFun wa, hb⟩, ?_⟩
      refine (cohom_eq _ n _ _).mpr ?_
      refine ⟨((trF A.obj hH.symm wa, 0) : ((totComplex ses).obj (n - 1)).Carrier), ?_⟩
      rw [trF_tot]
      apply Prod.ext
      · show trF (fun k => A.obj (k + 1)) hH (-(A.d (n - 1 + 1)).toFun (trF A.obj hH.symm wa)) =
          0 - z.1.1
        rw [trF_shift, trF_neg, trF_d, trF_trans, trF_rfl, hwa]
        abel
      · show trF B.obj hH ((ses.f.f (n - 1 + 1)).toFun (trF A.obj hH.symm wa) +
          (B.d (n - 1)).toFun 0) = (z.1.2 + (ses.f.f n).toFun wa) - z.1.2
        rw [trF_add, trF_hom A.obj B.obj ses.f.f, trF_trans, trF_rfl, ah_zero, trF_zero]
        abel
    · rintro ⟨b, hb⟩
      rw [← hb]
      induction b using Quot.ind
      rfl
  · intro n a
    induction a using Quot.ind with
    | mk x =>
    constructor
    · intro h
      have h' := (cohom_zero_iff B (n + 1) _).mp h
      obtain ⟨wb, hwb⟩ := (Bd_iff B (m := n) rfl _).mp h'
      rw [trF_rfl] at hwb
      change (B.d n).toFun wb = (ses.f.f (n + 1)).toFun x.1 at hwb
      refine ⟨Quot.mk _ ⟨((x.1, -wb) : ((totComplex ses).obj n).Carrier), ?_⟩, rfl⟩
      apply Prod.ext
      · show -(A.d (n + 1)).toFun x.1 = 0
        rw [x.2]; exact neg_zero
      · show (ses.f.f (n + 1)).toFun x.1 + (B.d n).toFun (-wb) = 0
        rw [ah_neg, hwb]; abel
    · rintro ⟨t, ht⟩
      induction t using Quot.ind with
      | mk z =>
      rw [← ht]
      have hz := tot_cocycle ses n z.1 z.2
      refine (cohom_zero_iff B (n + 1) _).mpr ?_
      refine (Bd_iff B (m := n) rfl _).mpr ⟨-z.1.2, ?_⟩
      rw [trF_rfl, ah_neg]
      change _ = (ses.f.f (n + 1)).toFun z.1.1
      rw [eq_neg_of_add_eq_zero_left hz.2]

end lessec

theorem rm_smul_zero {R : CommRingStruct} (E : RModule R) (r : R.Carrier) : E.smul r E.zero = E.zero := by
  have h := E.smul_add r E.zero E.zero
  rw [E.zero_add] at h
  have h' := congrArg (fun t => E.add (E.neg (E.smul r E.zero)) t) h
  rw [E.add_left_neg, ← E.add_assoc, E.add_left_neg, E.zero_add] at h'
  exact h'.symm

theorem rm_swap {R : CommRingStruct} (E : RModule R) (r s : R.Carrier) (x : E.Carrier) :
    E.smul r (E.smul s x) = E.smul s (E.smul r x) := by
  rw [← E.mul_smul, R.mul_comm, E.mul_smul]

theorem prod_cons {R : CommRingStruct} (n : Nat) (u : R.Carrier) (f : Fin n → R.Carrier) :
    ringFinProd R (n + 1) (Fin.cons u f) = R.mul u (ringFinProd R n f) := rfl

theorem gamma_zero_of {R : CommRingStruct} (I : Ideal R) (E : RModule R) (x : E.Carrier)
    (h : ∀ f : Fin 0 → R.Carrier, (∀ j, I.mem (f j)) → E.smul (ringFinProd R 0 f) x = E.zero) :
    x = E.zero := by
  have := h Fin.elim0 (fun j => Fin.elim0 j)
  simp only [ringFinProd] at this
  rwa [E.one_smul] at this

theorem torsion_key {R : CommRingStruct} (I₁ I₂ : Ideal R) (E : RModule R) :
    ∀ N a b (x : E.Carrier), a + b = N →
      (∀ f : Fin a → R.Carrier, (∀ j, I₁.mem (f j)) → E.smul (ringFinProd R a f) x = E.zero) →
      (∀ g : Fin b → R.Carrier, (∀ j, I₂.mem (g j)) → E.smul (ringFinProd R b g) x = E.zero) →
      ∀ h : Fin N → R.Carrier, (∀ j, (idealSum I₁ I₂).mem (h j)) →
        E.smul (ringFinProd R N h) x = E.zero := by
  intro N
  induction N with
  | zero =>
    intro a b x hab ha _ h _
    have : a = 0 := by omega
    subst this
    rw [gamma_zero_of I₁ E x ha, rm_smul_zero]
  | succ N ih =>
    intro a b x hab ha hb h hh
    rcases Nat.eq_zero_or_pos a with h0 | ha0
    · subst h0
      rw [gamma_zero_of I₁ E x ha, rm_smul_zero]
    rcases Nat.eq_zero_or_pos b with h0 | hb0
    · subst h0
      rw [gamma_zero_of I₂ E x hb, rm_smul_zero]
    obtain ⟨u, v, hu, hv, huv⟩ := hh 0
    show E.smul (R.mul (h 0) (ringFinProd R N (fun i => h i.succ))) x = E.zero
    rw [R.mul_comm, E.mul_smul, huv, E.add_smul, E.smul_add]
    have hth : ∀ j : Fin N, (idealSum I₁ I₂).mem (h j.succ) := fun j => hh j.succ
    obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
    obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
    have e1 : E.smul (ringFinProd R N (fun i => h i.succ)) (E.smul u x) = E.zero := by
      apply ih a' (b' + 1) (E.smul u x) (by omega) _ _ _ hth
      · intro f hf
        rw [← E.mul_smul, R.mul_comm, ← prod_cons]
        apply ha
        intro j
        refine Fin.cases ?_ (fun i => ?_) j
        · simpa using hu
        · simpa using hf i
      · intro g hg
        rw [rm_swap, hb g hg, rm_smul_zero]
    have e2 : E.smul (ringFinProd R N (fun i => h i.succ)) (E.smul v x) = E.zero := by
      apply ih (a' + 1) b' (E.smul v x) (by omega) _ _ _ hth
      · intro f hf
        rw [rm_swap, ha f hf, rm_smul_zero]
      · intro g hg
        rw [← E.mul_smul, R.mul_comm, ← prod_cons]
        apply hb
        intro j
        refine Fin.cases ?_ (fun i => ?_) j
        · simpa using hv
        · simpa using hg i
    rw [e1, e2, E.zero_add]

theorem part3 (R : CommRingStruct) (I₁ I₂ : Ideal R) (E : RModule R) :
      (∀ x : (gammaMod (idealInter I₁ I₂) E).Carrier,
        InGamma I₁ (gammaMod (idealInter I₁ I₂) E) x ↔ InGamma I₁ E x.1) ∧
      (∀ x : (gammaMod (idealInter I₁ I₂) E).Carrier,
        InGamma (idealSum I₁ I₂) (gammaMod (idealInter I₁ I₂) E) x ↔ InGamma (idealSum I₁ I₂) E x.1) ∧
      (∀ x : E.Carrier, InGamma (idealSum I₁ I₂) E x ↔ InGamma I₁ E x ∧ InGamma I₂ E x) := by
  refine ⟨fun x => ⟨fun ⟨k, hk⟩ => ⟨k, fun f hf => congrArg Subtype.val (hk f hf)⟩,
      fun ⟨k, hk⟩ => ⟨k, fun f hf => Subtype.ext (hk f hf)⟩⟩,
    fun x => ⟨fun ⟨k, hk⟩ => ⟨k, fun f hf => congrArg Subtype.val (hk f hf)⟩,
      fun ⟨k, hk⟩ => ⟨k, fun f hf => Subtype.ext (hk f hf)⟩⟩, fun x => ⟨?_, ?_⟩⟩
  · rintro ⟨k, hk⟩
    exact ⟨⟨k, fun f hf => hk f (fun j => ⟨f j, R.zero, hf j, I₂.zero_mem, (R.add_zero _).symm⟩)⟩,
      ⟨k, fun f hf => hk f (fun j => ⟨R.zero, f j, I₁.zero_mem, hf j, (R.zero_add _).symm⟩)⟩⟩
  · rintro ⟨⟨k1, h1⟩, ⟨k2, h2⟩⟩
    exact ⟨k1 + k2, torsion_key I₁ I₂ E (k1 + k2) k1 k2 x rfl h1 h2⟩

theorem prod_ones (k : Nat) : ringFinProd intRing k (fun _ => intRing.one) = intRing.one := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show intRing.mul intRing.one (ringFinProd intRing k (fun _ => intRing.one)) = intRing.one
    rw [ih]; rfl

theorem part5 :
    (InGamma (multIdeal 2) zMod6 ⟨3, by omega⟩ ∧
      InGamma (multIdeal 3) zMod6 ⟨2, by omega⟩ ∧
      (∀ x : zMod6.Carrier,
        InGamma (idealSum (multIdeal 2) (multIdeal 3)) zMod6 x ↔ x = zMod6.zero)) := by
  refine ⟨⟨1, fun f hf => ?_⟩, ⟨1, fun f hf => ?_⟩, fun x => ⟨?_, ?_⟩⟩
  · obtain ⟨m, hm⟩ := hf 0
    apply Fin.ext
    show Int.toNat ((Int.mul (f 0) 1 * ((3 : Nat) : Int)) % 6) = 0
    rw [hm]
    have : (Int.mul (2 * m) 1 * ((3 : Nat) : Int)) % 6 = 0 := by
      show ((2 * m) * 1 * 3) % 6 = 0
      omega
    rw [this]; rfl
  · obtain ⟨m, hm⟩ := hf 0
    apply Fin.ext
    show Int.toNat ((Int.mul (f 0) 1 * ((2 : Nat) : Int)) % 6) = 0
    rw [hm]
    have : (Int.mul (3 * m) 1 * ((2 : Nat) : Int)) % 6 = 0 := by
      show ((3 * m) * 1 * 2) % 6 = 0
      omega
    rw [this]; rfl
  · rintro ⟨k, hk⟩
    have := hk (fun _ => intRing.one) (fun _ => ⟨2 * (-1), 3 * 1, ⟨-1, rfl⟩, ⟨1, rfl⟩, rfl⟩)
    rw [prod_ones, zMod6.one_smul] at this
    exact this
  · rintro rfl
    exact ⟨0, fun f _ => zMod6.one_smul _⟩

abbrev GZ (c : Prop) [d : Decidable c] : AbGroup := @ite AbGroup c d intAbGroup zeroAbGroup

def toZ (c : Prop) : [d : Decidable c] → (GZ c).Carrier → Int
  | isTrue _ => fun x => x
  | isFalse _ => fun _ => 0

def ofZ (c : Prop) : [d : Decidable c] → Int → (GZ c).Carrier
  | isTrue _ => fun z => z
  | isFalse _ => fun _ => ()

def homZ (c c' : Prop) [Decidable c] [Decidable c'] : AbHom (GZ c) (GZ c') where
  toFun x := ofZ c' (toZ c x)
  map_zero := by
    rename_i d d'
    cases d <;> cases d' <;> rfl
  map_add x y := by
    rename_i d d'
    cases d <;> cases d' <;> first | rfl | exact Int.add_zero 0 |>.symm
  map_neg x := by
    rename_i d d'
    cases d <;> cases d' <;> first | rfl | exact Int.neg_zero.symm

theorem homZ_inj (c c' : Prop) [d : Decidable c] [d' : Decidable c'] (h : c → c') :
    Function.Injective (homZ c c').toFun := by
  intro x y hxy
  cases d with
  | isTrue hc =>
    cases d' with
    | isTrue _ => exact hxy
    | isFalse hc' => exact absurd (h hc) hc'
  | isFalse _ => rfl

theorem homZ_surj (c c' : Prop) [d : Decidable c] [d' : Decidable c'] (h : c' → c) :
    Function.Surjective (homZ c c').toFun := by
  intro y
  cases d' with
  | isTrue hc' =>
    cases d with
    | isTrue _ => exact ⟨y, rfl⟩
    | isFalse hc => exact absurd (h hc') hc
  | isFalse _ => exact ⟨(GZ c).zero, rfl⟩

theorem homZ_exact (cA cB cC : Prop) [dA : Decidable cA] [dB : Decidable cB] [dC : Decidable cC]
    (h1 : cA → cB) (h2 : cC → cB) (h3 : cA → ¬ cC) (h4 : cB → cA ∨ cC) (b : (GZ cB).Carrier) :
    (homZ cB cC).toFun b = (GZ cC).zero ↔ ∃ a : (GZ cA).Carrier, (homZ cA cB).toFun a = b := by
  cases dB with
  | isFalse hB =>
    cases dC with
    | isTrue hC => exact absurd (h2 hC) hB
    | isFalse _ => exact ⟨fun _ => ⟨(GZ cA).zero, rfl⟩, fun _ => rfl⟩
  | isTrue hB =>
    cases dC with
    | isTrue hC =>
      cases dA with
      | isTrue hA => exact absurd hC (h3 hA)
      | isFalse _ =>
        constructor
        · intro hb; exact ⟨(), hb.symm⟩
        · rintro ⟨_, hb⟩; exact hb.symm
    | isFalse hC =>
      cases dA with
      | isTrue _ => exact ⟨fun _ => ⟨b, rfl⟩, fun _ => rfl⟩
      | isFalse hA => exact absurd (h4 hB) (by tauto)

def sesF : CochainMap witA witB where
  f n := homZ (n = 1) (n = 0 ∨ n = 1)
  comm n x := by
    by_cases h : n = 0
    · subst h; rfl
    · have hd : witB.d n = abZeroHom _ _ := by
        simp only [witB, dif_neg h]
      rw [hd]
      exact ((homZ (n + 1 = 1) (n + 1 = 0 ∨ n + 1 = 1)).map_zero).symm

def sesG : CochainMap witB witC where
  f n := homZ (n = 0 ∨ n = 1) (n = 0)
  comm n x := by
    by_cases h : n = 0
    · subst h; rfl
    · have hd : witB.d n = abZeroHom _ _ := by
        simp only [witB, dif_neg h]
      show _ = (homZ (n + 1 = 0 ∨ n + 1 = 1) (n + 1 = 0)).toFun ((witB.d n).toFun x)
      rw [hd]
      exact ((homZ (n + 1 = 0 ∨ n + 1 = 1) (n + 1 = 0)).map_zero).symm

def witSes : ShortExactComplex witA witB witC where
  f := sesF
  g := sesG
  f_inj n := homZ_inj _ _ (fun h => Or.inr h)
  g_surj n := homZ_surj _ _ (fun h => Or.inl h)
  exact_B n b := homZ_exact (n = 1) (n = 0 ∨ n = 1) (n = 0) (fun h => Or.inr h) (fun h => Or.inl h)
    (by omega) (by omega) b

theorem part4 : ∃ (ses : ShortExactComplex witA witB witC) (a : Cohom witA 1) (c : Cohom witC 0),
      a ≠ cohomZero witA 1 ∧
      c ≠ cohomZero witC 0 ∧
      (∀ b : Cohom witB 1, b = cohomZero witB 1) := by
  refine ⟨witSes, Quot.mk _ ⟨(show (witA.obj 1).Carrier from (1 : Int)), rfl⟩,
    Quot.mk _ ⟨(show (witC.obj 0).Carrier from (1 : Int)), rfl⟩, ?_, ?_, ?_⟩
  · intro h
    obtain ⟨w, hw⟩ := (cohom_zero_iff _ _ _).mp h
    have h0 : trF witA.obj (Int.sub_add_cancel 1 1) ((witA.d (1 - 1)).toFun w) = 0 := trF_zero _ _
    exact Int.zero_ne_one (h0.symm.trans hw)
  · intro h
    obtain ⟨w, hw⟩ := (cohom_zero_iff _ _ _).mp h
    have h0 : trF witC.obj (Int.sub_add_cancel 0 1) ((witC.d (0 - 1)).toFun w) = 0 := trF_zero _ _
    exact Int.zero_ne_one (h0.symm.trans hw)
  · intro b
    induction b using Quot.ind with
    | mk y =>
    refine (cohom_zero_iff _ _ _).mpr ⟨(show (witB.obj (1 - 1)).Carrier from (y.1 : Int)), ?_⟩
    rfl

end OMA.S_mo_498866

theorem OMA.solution : type_of% @OMA.S_mo_498866.main :=
  ⟨fun ses n => ⟨OMA.S_mo_498866.cohomMap (OMA.S_mo_498866.totToC ses) n, fun _ => rfl,
      OMA.S_mo_498866.part1 ses n⟩,
    fun ses => OMA.S_mo_498866.part2 ses, OMA.S_mo_498866.part3, OMA.S_mo_498866.part4,
    OMA.S_mo_498866.part5⟩
