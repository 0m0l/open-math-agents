import OMAStatements.S_mo_238528
import Mathlib

-- Problem: mo-238528
-- Upstream: https://mathoverflow.net/questions/238528
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_238528
open OMA.S_mo_238528

variable {A B : Type} [AddCommGroup A] [AddCommGroup B]

lemma az {f : A → B} (h : ∀ x y, f (x + y) = f x + f y) : f 0 = 0 :=
  map_zero (AddMonoidHom.mk' f h)

lemma an {f : A → B} (h : ∀ x y, f (x + y) = f x + f y) (x : A) :
    f (-x) = -f x :=
  map_neg (AddMonoidHom.mk' f h) x

lemma asub {f : A → B} (h : ∀ x y, f (x + y) = f x + f y) (x y : A) :
    f (x - y) = f x - f y :=
  map_sub (AddMonoidHom.mk' f h) x y

variable {C : Nat → Type} [∀ p, AddCommGroup (C p)] {δ : ∀ p, C p → C (p+1)}

def relSet (h : IsCochainComplex C δ) (p : Nat) : Setoid (Cocycle δ p) where
  r := CohomRel δ p
  iseqv := by
    constructor
    · intro x
      exact ⟨0, by rw [sub_self, az (h.1 p)]⟩
    · rintro x y ⟨u, hu⟩
      exact ⟨-u, by rw [an (h.1 p), ← hu, neg_sub]⟩
    · rintro x y z ⟨u, hu⟩ ⟨v, hv⟩
      exact ⟨u+v, by rw [h.1, ← hu, ← hv, sub_add_sub_cancel]⟩

lemma eqRel (h : IsCochainComplex C δ) {p : Nat} {x y : Cocycle δ p}
    (e : cohomClass x = cohomClass y) : CohomRel δ p x y :=
  @Quotient.exact _ (relSet h p) x y e

def plus (h : IsCochainComplex C δ) (p : Nat) : Cohom δ p → Cohom δ p → Cohom δ p :=
  Quot.lift₂ (fun x y : Cocycle δ p =>
    cohomClass (δ := δ) (p := p) ⟨x.1 + y.1, by rw [h.1, x.2, y.2, add_zero]⟩)
    (by
      rintro x y z ⟨u, hu⟩
      apply Quot.sound
      exact ⟨u, by change x.1 + y.1 - (x.1 + z.1) = _; rw [← hu]; abel⟩)
    (by
      rintro x y z ⟨u, hu⟩
      apply Quot.sound
      exact ⟨u, by change x.1 + z.1 - (y.1 + z.1) = _; rw [← hu]; abel⟩)

def minus (h : IsCochainComplex C δ) (p : Nat) : Cohom δ p → Cohom δ p :=
  Quot.lift (fun x : Cocycle δ p =>
    cohomClass (δ := δ) (p := p) ⟨-x.1, by rw [an (h.1 _), x.2, neg_zero]⟩)
    (by
      rintro x y ⟨u, hu⟩
      apply Quot.sound
      exact ⟨-u, by change -x.1 - -y.1 = _; rw [an (h.1 p), ← hu]; abel⟩)

def zclass (h : IsCochainComplex C δ) (p : Nat) : Cohom δ p :=
  cohomClass ⟨0, az (h.1 _)⟩

def induced {C' : Nat → Type} [∀ p, AddCommGroup (C' p)]
    {δ' : ∀ p, C' p → C' (p+1)} {f : ∀ p, C p → C' p}
    (hf : IsCochainMap δ δ' f) (p : Nat) : Cohom δ p → Cohom δ' p :=
  Quot.lift (fun x : Cocycle δ p => cohomClass (δ := δ') (p := p)
    ⟨f (p+1) x.1, by rw [hf.2, x.2, az (hf.1 _)]⟩)
    (by
      rintro x y ⟨u, hu⟩
      apply Quot.sound
      refine ⟨f p u, ?_⟩
      change f (p+1) x.1 - f (p+1) y.1 = _
      rw [hf.2, ← hu, asub (hf.1 _)])

lemma comm (D Φ : A → A) (k : Nat) (hd : ∀ s t, D (s+t) = D s + D t) (s : A) :
    endoDeriv D (k+1) (endoDeriv D k Φ) s = curv D (Φ s) - Φ (curv D s) := by
  unfold endoDeriv signAct curv
  split_ifs <;> first | omega | (simp only [asub hd, an hd]; abel)

end OMA.Aux_mo_238528

open OMA.S_mo_238528 OMA.Aux_mo_238528

theorem OMA.solution : type_of% @OMA.S_mo_238528.main := by
  refine ⟨?_, ?_, ⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro Ω E _ _ d H a D hm hd
    refine ⟨fun s t => by simp only [curv, hd.1], ?_, Iff.rfl, fun _ => rfl, ?_⟩
    · intro p α s ha
      unfold curv
      rw [hd.2 p α s ha, hd.1, hd.2 _ _ _ (hm.2.1 p α ha), hm.1, hm.2.2]
      unfold signAct
      split_ifs <;> first | omega | (simp only [an hd.1, hd.2 p α (D s) ha, signAct]; split_ifs; first | omega | abel)
    · rintro g i ⟨hg, hi, ig, gi, ga, ia⟩
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
      · intro s t
        simp only [gaugeConj, hg, hi, hd.1]
      · intro p α s ha
        unfold gaugeConj
        rw [ga, hd.2 p α _ ha, hi, ia, ig]
        unfold signAct
        split <;> simp only [an hi, ia]
      · intro s
        simp only [curv, gaugeConj, gi]
      · intro s
        simp only [gaugeConj, gi]
  · intro C inst δ h
    refine ⟨plus h, zclass h, minus h, ?_, ?_, ?_, ?_, ?_⟩
    · intro p x y z
      refine Quot.induction_on₃ x y z fun a b c => ?_
      apply congrArg (cohomClass (δ := δ) (p := p))
      exact Subtype.ext (add_assoc a.1 b.1 c.1)
    · intro p x y
      refine Quot.induction_on₂ x y fun a b => ?_
      apply congrArg (cohomClass (δ := δ) (p := p))
      exact Subtype.ext (add_comm a.1 b.1)
    · intro p x
      refine Quot.inductionOn x fun a => ?_
      constructor
      · apply congrArg (cohomClass (δ := δ) (p := p))
        exact Subtype.ext (zero_add a.1)
      · apply congrArg (cohomClass (δ := δ) (p := p))
        exact Subtype.ext (neg_add_cancel a.1)
    · intro p x
      unfold zclass
      constructor
      · intro e
        simpa [CohomRel] using eqRel h e
      · intro e
        apply Quot.sound
        simpa [CohomRel] using e
    · intro C' inst' δ' h' f g hf hg
      refine ⟨induced hf, induced hg, fun _ _ _ => rfl, fun _ _ _ => rfl, ?_⟩
      rintro ⟨k, hk⟩ p q
      refine Quot.inductionOn q fun x => ?_
      apply Quot.sound
      refine ⟨k p x.1 - k p 0, ?_⟩
      change f (p+1) x.1 - g (p+1) x.1 = _
      have e := hk p 0
      rw [az (hf.1 _), az (hg.1 _), az (h.1 _), sub_self] at e
      rw [hk, x.2, asub (h'.1 p), eq_neg_of_add_eq_zero_left e.symm]
      abel
  · intro E _ P Q hp hq
    refine ⟨?_, fun hz => ⟨fun _ => hq, fun _ => hz⟩⟩
    intro s
    simp only [curv, hp, hq]
    abel
  · let E := ℤ × ℤ × ℤ
    let P : E → E := fun x => (x.2.1, 0, 0)
    let Q : E → E := fun x => (0, x.1, 0)
    have hq : ∀ s t, Q (s+t) = Q s + Q t := by
      intro s t
      rfl
    have hc : IsCochainComplex (fun _ => E) (fun _ => Q) :=
      ⟨fun _ => hq, fun _ _ => rfl⟩
    refine ⟨E, inferInstance, P, Q, ?_, hq, fun _ => rfl, fun _ => rfl,
      ⟨(1,0,0), by decide⟩, ⟨(0,0,1), rfl⟩, ⟨(0,0,0), rfl⟩, ?_⟩
    · intro s t
      rfl
    · intro e
      obtain ⟨u, hu⟩ := eqRel hc e
      have bad := congrArg (fun x : E => x.2.2) hu
      exact one_ne_zero (α := ℤ) bad
  · intro E _ D Φ k hd _ s
    exact comm D Φ k hd s
  · rintro Ω E _ _ a D Φ k hd _ ⟨w, hw⟩ ha s
    rw [comm D Φ k hd, hw, hw, ha, sub_self]
  · refine ⟨ℤ, ℤ, inferInstance, inferInstance, (· * ·), id, fun _ _ => rfl,
      ⟨1, fun s => (one_mul s).symm⟩, ⟨1, one_ne_zero⟩, ?_⟩
    intro Φ k _ _ s
    rw [comm id Φ k (fun _ _ => rfl)]
    exact sub_self _
  · intro E _ D hd
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro s hs
      change D (curv D s) = 0
      rw [hs, az hd]
    · intro S hi hz s hs
      exact ⟨hz s hs, hz _ (hi s hs)⟩
    · have well : ∀ x y, CurvImgRel D x y →
          curvQuotMk D (D x) = curvQuotMk D (D y) := by
        rintro x y ⟨u, hu⟩
        apply Quot.sound
        exact ⟨D u, by rw [← asub hd, hu]; rfl⟩
      refine ⟨Quot.lift (fun x => curvQuotMk D (D x)) well, fun _ => rfl, ?_⟩
      intro q
      refine Quot.inductionOn q fun x => ?_
      change curvQuotMk D (curv D x) = curvQuotMk D 0
      apply Quot.sound
      exact ⟨x, sub_zero _⟩
    · intro G _ f hf hz
      have well : ∀ x y, CurvImgRel D x y → f x = f y := by
        rintro x y ⟨u, hu⟩
        apply sub_eq_zero.mp
        rw [← asub hf, hu, hz]
      refine ⟨Quot.lift f well, fun _ => rfl, ?_⟩
      intro g hg q
      exact Quot.inductionOn q hg
