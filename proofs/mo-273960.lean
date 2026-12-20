import OMAStatements.S_mo_273960
import Mathlib

-- Problem: mo-273960
-- Upstream: https://mathoverflow.net/questions/273960
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_273960
namespace OMA.Aux_mo_273960

variable {G S A B : Type} [Group G] [Group S] [AddCommGroup A] [AddCommGroup B]

lemma vanish (h : IsPerfect G) (f : G → A) (hf : ∀ x y, f (x*y) = f x + f y)
    (g : G) : f g = 0 := by
  have h1 : f 1 = 0 := by simpa using hf 1 1
  have hi (x : G) : f x⁻¹ = -f x := by
    apply eq_neg_of_add_eq_zero_left
    rw [← hf, inv_mul_cancel, h1]
  induction h g with
  | one => exact h1
  | comm x y => simp only [hf, hi]; abel
  | mul _ _ ih jh => rw [hf, ih, jh, add_zero]
  | inv _ ih => rw [hi, ih, neg_zero]

lemma perfect (G : Type) [Group G] : IsPerfect G ↔
    ∀ (A : Type) [AddCommGroup A] (f : G → A),
      (∀ x y, f (x*y) = f x + f y) → ∀ g, f g = 0 := by
  refine ⟨fun h _ _ => vanish h, fun h g => ?_⟩
  let K : Subgroup G := {
    carrier := {x | InCommSubgroup x}
    one_mem' := .one
    mul_mem' := fun a b => .mul a b
    inv_mem' := fun a => .inv a }
  have le : commutator G ≤ K := by
    rw [commutator_eq_closure, Subgroup.closure_le]
    rintro _ ⟨x,y,rfl⟩
    exact InCommSubgroup.comm x y
  apply le
  rw [← Abelianization.ker_of]
  exact h (Additive (Abelianization G)) (fun x => Additive.ofMul (Abelianization.of x))
    (fun x y => congrArg Additive.ofMul (map_mul Abelianization.of x y)) g

variable (e : CentralExtension A S G)

lemma iz : e.ι 0 = 1 := by simpa using (e.ι_add 0 0).symm
lemma piI (a : A) : e.π (e.ι a) = 1 := (e.exact _).2 ⟨a,rfl⟩

noncomputable def liftG (x : G) := (e.π_surj x).choose
lemma pl (x : G) : e.π (liftG e x) = x := (e.π_surj x).choose_spec

variable (r : G → S) (hr : ∀ x, e.π (r x) = x)
include hr in
lemma decomp (s : S) : ∃ a, e.ι a * r (e.π s) = s := by
  obtain ⟨a,ha⟩ := (e.exact (s * (r (e.π s))⁻¹)).1 (by simp [hr])
  exact ⟨a, by rw [ha, inv_mul_cancel_right]⟩

noncomputable def coord (s : S) := (decomp e r hr s).choose
lemma recov (s : S) : e.ι (coord e r hr s) * r (e.π s) = s :=
  (decomp e r hr s).choose_spec

lemma coord_eq {s : S} {a : A} (h : e.ι a * r (e.π s) = s) : coord e r hr s = a :=
  e.ι_inj (mul_right_cancel ((recov e r hr s).trans h.symm))

lemma combine (a b : A) (x y : S) :
    e.ι (a+b) * (x*y) = (e.ι a*x)*(e.ι b*y) := by
  rw [e.ι_add, mul_assoc, ← mul_assoc (e.ι b), e.central b x, mul_assoc, mul_assoc]

noncomputable def factor (x y : G) := coord e (liftG e) (pl e) (liftG e x * liftG e y)
lemma fac (x y : G) :
    e.ι (factor e x y) * liftG e (x*y) = liftG e x * liftG e y := by
  simpa only [map_mul, pl, factor] using recov e (liftG e) (pl e) (liftG e x * liftG e y)

lemma coc (x y z : G) :
    factor e y z - factor e (x*y) z + factor e x (y*z) - factor e x y = 0 := by
  have h : factor e y z + factor e x (y*z) = factor e x y + factor e (x*y) z := by
    apply e.ι_inj
    apply mul_right_cancel (b := liftG e (x*y*z))
    rw [e.ι_add, e.ι_add, mul_assoc, mul_assoc (e.ι (factor e x y)), fac,
      mul_assoc x, fac, ← mul_assoc, e.central, mul_assoc, fac, ← mul_assoc (e.ι _), fac, mul_assoc]
  rw [sub_add_eq_add_sub, h]
  abel

noncomputable def transMap : (A →+ B) →+ cocycle2Subgroup G B where
  toFun f := ⟨fun x y => f (factor e x y), fun x y z => by
    simpa only [map_sub, map_add, map_zero] using congrArg f (coc e x y z)⟩
  map_zero' := rfl
  map_add' _ _ := rfl

lemma transBij (hs : IsSuperperfect S) :
    Function.Bijective ((QuotientAddGroup.mk' (coboundary2Subgroup G B)).comp
      (transMap e)) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro f hf
    obtain ⟨b,hb⟩ := (QuotientAddGroup.eq_zero_iff (N := coboundary2Subgroup G B)
      (transMap e f)).mp hf
    change ∀ x y, f (factor e x y) = b x + b y - b (x*y) at hb
    let d := coord e (liftG e) (pl e)
    have hd (s t : S) : d (s*t) = d s + d t + factor e (e.π s) (e.π t) := by
      apply coord_eq
      rw [map_mul, e.ι_add, mul_assoc, fac, combine]
      unfold d
      rw [recov, recov]
    have hv := vanish hs.1 (fun s => f (d s) + b (e.π s)) (by
      intro s t
      rw [hd, map_add, map_add, hb, map_mul]
      abel)
    ext a
    have ha : d (e.ι a * liftG e 1) = a := by
      apply coord_eq
      rw [map_mul, piI, pl, one_mul]
    have hz := hv (e.ι 0 * liftG e 1)
    have h := hv (e.ι a * liftG e 1)
    rw [ha, map_mul, piI, pl, one_mul] at h
    have h0 : d (e.ι 0 * liftG e 1) = 0 := by
      apply coord_eq
      rw [map_mul, piI, pl, one_mul]
    rw [h0, map_zero, zero_add, map_mul, piI, pl, one_mul] at hz
    rw [hz, add_zero] at h
    exact h
  · intro q
    obtain ⟨c,rfl⟩ := QuotientAddGroup.mk'_surjective (coboundary2Subgroup G B) q
    let p : cocycle2Subgroup S B := ⟨fun s t => c.val (e.π s) (e.π t),
      fun x y z => by simpa only [map_mul] using c.property (e.π x) (e.π y) (e.π z)⟩
    obtain ⟨b,hb⟩ := hs.2 B p
    change ∀ s t, c.val (e.π s) (e.π t) = b s + b t - b (s*t) at hb
    have shift (a : A) (s : S) : b (e.ι a * s) = b (e.ι a) - b 1 + b s := by
      have h := hb (e.ι a) s
      rw [piI, show (1 : G) = e.π 1 from (map_one _).symm, hb 1 s, one_mul] at h
      have k := eq_sub_iff_add_eq.mp h
      have j : b (e.ι a * s) = b (e.ι a) + b s - (b 1 + b s - b s) := eq_sub_iff_add_eq.mpr ((add_comm _ _).trans k)
      rw [j]
      abel
    let f : A →+ B := {
      toFun := fun a => b 1 - b (e.ι a)
      map_zero' := by rw [iz, sub_self]
      map_add' := fun a d => by rw [e.ι_add, shift]; abel }
    refine ⟨f, ?_⟩
    change QuotientAddGroup.mk' _ (transMap e f) = QuotientAddGroup.mk' _ c
    rw [← sub_eq_zero, ← map_sub]
    apply (QuotientAddGroup.eq_zero_iff _).2
    refine ⟨fun x => -b (liftG e x), fun x y => ?_⟩
    change b 1 - b (e.ι (factor e x y)) - c.val x y = _
    have h := hb (liftG e x) (liftG e y)
    rw [pl, pl, ← fac, shift] at h
    rw [h]
    simp only [sub_neg_eq_add]
    abel

lemma split (hs : IsSuperperfect G) : ∃ s : G →* S, ∀ x, e.π (s x) = x := by
  obtain ⟨b,hb⟩ := hs.2 A ⟨factor e, coc e⟩
  change ∀ x y, factor e x y = b x + b y - b (x*y) at hb
  let s := fun x => e.ι (-b x) * liftG e x
  have hm (x y) : s (x*y) = s x * s y := by
    unfold s
    rw [← combine, ← fac, ← mul_assoc, ← e.ι_add, hb,
      show -b x + -b y + (b x + b y - b (x*y)) = -b (x*y) by abel]
  refine ⟨{ toFun := s, map_one' := ?_, map_mul' := hm }, ?_⟩
  · simpa using (hm 1 1).symm
  · intro x
    change e.π (e.ι (-b x) * liftG e x) = x
    rw [map_mul, piI, pl, one_mul]

lemma retract (p : A →+ B) (i : B →+ A) (hi : ∀ x, p (i x) = x) :
    Nonempty (A ≃+ B × p.ker) ∧ ((∃ v : B, v ≠ 0) → ∃ w : A, w ≠ 0) := by
  constructor
  · refine ⟨{
      toFun := fun a => (p a, ⟨a - i (p a), by rw [AddMonoidHom.mem_ker, map_sub, hi, sub_self]⟩)
      invFun := fun z => i z.1 + z.2.val
      left_inv := fun a => by dsimp; abel
      right_inv := ?_
      map_add' := ?_ }⟩
    · rintro ⟨b,⟨a,ha⟩⟩
      change p a = 0 at ha
      apply Prod.ext
      · simp [hi, ha]
      · apply Subtype.ext
        simp [hi, ha]
    · intro a b
      apply Prod.ext
      · exact map_add p a b
      · apply Subtype.ext
        change a + b - i (p (a+b)) = (a - i (p a)) + (b - i (p b))
        rw [map_add, map_add, add_sub_add_comm]
  · rintro ⟨v,hv⟩
    exact ⟨i v, fun h => hv (by rw [← hi v, h, map_zero])⟩

end OMA.Aux_mo_273960
open OMA.Aux_mo_273960

theorem OMA.solution : type_of% @OMA.S_mo_273960.main := by
  refine ⟨perfect, ?_, ?_, ?_⟩
  · intro A S E B _ _ _ _ hs e
    exact ⟨(AddEquiv.ofBijective _ (transBij (B := B) e hs)).symm⟩
  · intro A T S _ _ _ hs e
    obtain ⟨s,h⟩ := split e hs
    let d := coord e s h
    have hd (x y : T) : d (x*y) = d x + d y := by
      apply coord_eq
      rw [map_mul, map_mul, combine]
      unfold d
      rw [recov, recov]
    have di (a : A) (x : S) : d (e.ι a * s x) = a := by
      apply coord_eq
      rw [map_mul, piI, h, one_mul]
    refine ⟨⟨s,h,?_⟩, ⟨?_⟩, ?_, ?_⟩
    · intro t ht
      ext x
      have hz := vanish hs.1 (fun y => d (t y)) (by
        intro a b
        rw [map_mul, hd]) x
      have k := recov e s h (t x)
      change e.ι (d (t x)) * s (e.π (t x)) = t x at k
      rw [hz, iz, one_mul, ht] at k
      exact k.symm
    · exact {
        toFun := fun x => (Multiplicative.ofAdd (d x), e.π x)
        invFun := fun z => e.ι z.1.toAdd * s z.2
        left_inv := recov e s h
        right_inv := by
          rintro ⟨a,x⟩
          simp only [di, map_mul, piI, h, one_mul]
          rfl
        map_mul' := fun x y => Prod.ext (congrArg Multiplicative.ofAdd (hd x y)) (map_mul e.π x y) }
    · rintro ⟨a,ha⟩ hp
      exact ha ((di a 1).symm.trans (vanish hp d hd _))
    · intro F
      let := F.instAddCommGroup T
      let := F.instAddCommGroup S
      apply retract (F.map e.π) (F.map s)
      intro x
      rw [← F.map_comp, show e.π.comp s = MonoidHom.id S from MonoidHom.ext h, F.map_id]
  · unfold Function.Surjective
    decide
