import OMAStatements.S_mo_378313
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.Algebra.MonoidAlgebra.Support
import Mathlib.Tactic

open OMA.S_mo_378313
open AddMonoidAlgebra

namespace OMA.GluingProof

variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
variable (D : AffineGluingDatum A B C) (O : Set (PrimeSpec C))

private theorem relEquiv : Equivalence (GluingRel D O) := by
  constructor
  · intro x
    cases x <;> rfl
  · intro x y h
    cases x <;> cases y
    · exact h.symm
    · exact h
    · exact h
    · exact h.symm
  · intro x y z h k
    cases x <;> cases y <;> cases z <;> simp only [GluingRel] at h k ⊢
    all_goals first | exact h.trans k | (cases h; exact k) | (cases k; exact h) | skip
    · rcases h with ⟨r, hr, ha, hb⟩
      rcases k with ⟨s, hs, hc, hd⟩
      have e := D.β_open.1 (hb.trans hd.symm)
      subst s
      exact ha.symm.trans hc
    · rcases h with ⟨r, hr, ha, hb⟩
      rcases k with ⟨s, hs, hc, hd⟩
      have e := D.α_open.1 (ha.trans hc.symm)
      subst s
      exact hb.symm.trans hd

private theorem eqRel {x y : PrimeSpec A ⊕ PrimeSpec B} :
    Quot.mk (GluingRel D O) x = Quot.mk (GluingRel D O) y ↔ GluingRel D O x y :=
  ⟨fun h => (relEquiv D O).eqvGen_iff.mp (Quot.eqvGen_exact h), Quot.sound⟩

private theorem ll {p q : PrimeSpec A} :
    glueInl D O p = glueInl D O q ↔ p = q := eqRel D O

private theorem lr {p : PrimeSpec A} {q : PrimeSpec B} :
    glueInl D O p = glueInr D O q ↔
      ∃ r ∈ O, specMap D.α r = p ∧ specMap D.β r = q := eqRel D O

private theorem joined (r : PrimeSpec C) (hr : r ∈ O) :
    glueInl D O (specMap D.α r) = glueInr D O (specMap D.β r) :=
  (lr D O).2 ⟨r, hr, rfl, rfl⟩

private theorem openInter {R : Type} [CommRing R] {S T : Set (PrimeSpec R)}
    (hs : IsZariskiOpen S) (ht : IsZariskiOpen T) : IsZariskiOpen (S ∩ T) := by
  intro p hp
  obtain ⟨a, ha, ha'⟩ := hs p hp.1
  obtain ⟨b, hb, hb'⟩ := ht p hp.2
  refine ⟨a * b, fun h => (p.2.mem_or_mem h).elim ha hb, ?_⟩
  intro q hq
  exact ⟨ha' (fun h => hq (q.1.mul_mem_right b h)), hb' (fun h => hq (q.1.mul_mem_left a h))⟩

private theorem openGen {R : Type} [CommRing R] {S : Set (PrimeSpec R)}
    (hs : IsZariskiOpen S) {p q : PrimeSpec R} (h : p.1 ≤ q.1) (hq : q ∈ S) : p ∈ S := by
  obtain ⟨a, ha, ha'⟩ := hs q hq
  exact ha' (fun hp => ha (h hp))

private theorem openDist (f : C) : IsZariskiOpen (distOpen f) :=
  fun _ h => ⟨f, h, fun _ h' => h'⟩

private theorem fiber (f : C) (r : PrimeSpec C) (y : GluedSpace D (distOpen f)) :
    glueProj D f y = glueInl D Set.univ (specMap D.α r) ↔
      y = glueInl D (distOpen f) (specMap D.α r) ∨
      y = glueInr D (distOpen f) (specMap D.β r) := by
  constructor
  · refine Quot.inductionOn y ?_
    intro z h
    cases z with
    | inl p =>
      have e := (ll D Set.univ).1 h
      subst p
      exact Or.inl rfl
    | inr q =>
      obtain ⟨s, _, hα, hβ⟩ := (lr D Set.univ).1 h.symm
      have e := D.α_open.1 hα
      subst s
      subst q
      exact Or.inr rfl
  · rintro (rfl | rfl)
    · rfl
    · exact (joined D Set.univ r (Set.mem_univ _)).symm

private theorem distinct (f : C) (r : PrimeSpec C) (hr : f ∈ r.1) :
    glueInl D (distOpen f) (specMap D.α r) ≠ glueInr D (distOpen f) (specMap D.β r) := by
  intro h
  obtain ⟨s, hs, ha, _⟩ := (lr D (distOpen f)).1 h
  have e := D.α_open.1 ha
  subst s
  exact hs hr

private theorem proj_unique (f : C) (x : GluedSpace D Set.univ)
    (hx : ¬ ∃ r : PrimeSpec C, f ∈ r.1 ∧ glueInl D Set.univ (specMap D.α r) = x) :
    ∃! y, glueProj D f y = x := by
  revert hx
  refine Quot.inductionOn x ?_
  intro z hx
  refine ⟨Quot.mk _ z, rfl, ?_⟩
  intro y
  refine Quot.inductionOn y ?_
  intro w h
  apply (eqRel D (distOpen f)).2
  have h' := (eqRel D Set.univ).1 h
  cases w <;> cases z
  · exact h'
  · obtain ⟨r, _, ha, hb⟩ := h'
    refine ⟨r, ?_, ha, hb⟩
    exact fun hf => hx ⟨r, hf, (lr D Set.univ).2 ⟨r, Set.mem_univ _, rfl, hb⟩⟩
  · obtain ⟨r, _, ha, hb⟩ := h'
    refine ⟨r, ?_, ha, hb⟩
    exact fun hf => hx ⟨r, hf, congrArg (glueInl D Set.univ) ha⟩
  · exact h'

private theorem openLeft (f : C) :
    IsGluedOpen D (distOpen f) (Set.range (glueInl D (distOpen f))) := by
  constructor
  · intro p _
    refine ⟨1, ?_, fun q _ => ⟨q, rfl⟩⟩
    exact p.2.one_notMem
  · have e : glueInr D (distOpen f) ⁻¹' Set.range (glueInl D (distOpen f)) =
        specMap D.β '' distOpen f := by
      ext q
      constructor
      · rintro ⟨p, hp⟩
        obtain ⟨r, hr, _, hβ⟩ := (lr D (distOpen f)).1 hp
        exact ⟨r, hr, hβ⟩
      · rintro ⟨r, hr, rfl⟩
        exact ⟨_, joined D (distOpen f) r hr⟩
    rw [e]
    exact D.β_open.2.1 _ (openDist f)

private theorem openRight (f : C) :
    IsGluedOpen D (distOpen f) (Set.range (glueInr D (distOpen f))) := by
  constructor
  · have e : glueInl D (distOpen f) ⁻¹' Set.range (glueInr D (distOpen f)) =
        specMap D.α '' distOpen f := by
      ext p
      constructor
      · rintro ⟨q, hq⟩
        obtain ⟨r, hr, hα, _⟩ := (lr D (distOpen f)).1 hq.symm
        exact ⟨r, hr, hα⟩
      · rintro ⟨r, hr, rfl⟩
        exact ⟨_, (joined D (distOpen f) r hr).symm⟩
    rw [e]
    exact D.α_open.2.1 _ (openDist f)
  · intro q _
    exact ⟨1, q.2.one_notMem, fun p _ => ⟨p, rfl⟩⟩

private theorem obstruction (f : C) (r : PrimeSpec C) (p : PrimeSpec A) (q : PrimeSpec B)
    (hr : f ∈ r.1) (hp : ∀ t, specMap D.α t ≠ p) (hq : ∀ t, specMap D.β t ≠ q)
    (ha : (specMap D.α r).1 ≤ p.1) (hb : (specMap D.β r).1 ≤ q.1)
    (s : GluedSpace D Set.univ → GluedSpace D (distOpen f))
    (hs : IsGluedContinuous D Set.univ (distOpen f) s)
    (hsp : ∀ x, glueProj D f (s x) = x) : False := by
  have pl : s (glueInl D Set.univ p) = glueInl D (distOpen f) p := by
    apply (proj_unique D f (glueInl D Set.univ p) (by
      rintro ⟨t, _, ht⟩
      exact hp t ((ll D Set.univ).1 ht))).unique (hsp _) rfl
  have pr : s (glueInr D Set.univ q) = glueInr D (distOpen f) q := by
    apply (proj_unique D f (glueInr D Set.univ q) (by
      rintro ⟨t, _, ht⟩
      obtain ⟨u, _, _, hu⟩ := (lr D Set.univ).1 ht
      exact hq u hu)).unique (hsp _) rfl
  have ml := openGen ((hs _ (openLeft D f)).1) ha
    (show s (glueInl D Set.univ p) ∈ Set.range (glueInl D (distOpen f)) from ⟨p, pl.symm⟩)
  have mr := openGen ((hs _ (openRight D f)).2) hb
    (show s (glueInr D Set.univ q) ∈ Set.range (glueInr D (distOpen f)) from ⟨q, pr.symm⟩)
  change s (glueInr D Set.univ (specMap D.β r)) ∈ Set.range (glueInr D (distOpen f)) at mr
  rw [← joined D Set.univ r (Set.mem_univ _)] at mr
  change s (glueInl D Set.univ (specMap D.α r)) ∈ Set.range (glueInl D (distOpen f)) at ml
  rcases (fiber D f r _).1 (hsp _) with h | h
  · rw [h] at mr
    obtain ⟨q', hq'⟩ := mr
    have e := (lr D (distOpen f)).1 hq'.symm
    obtain ⟨t, ht, ht', _⟩ := e
    exact distinct D f r hr (by simpa [D.α_open.1 ht'] using joined D (distOpen f) t ht)
  · rw [h] at ml
    obtain ⟨p', hp'⟩ := ml
    obtain ⟨t, ht, _, ht'⟩ := (lr D (distOpen f)).1 hp'
    exact distinct D f r hr (by simpa [D.β_open.1 ht'] using joined D (distOpen f) t ht)

private theorem openUnion {R : Type} [CommRing R] {S T : Set (PrimeSpec R)}
    (hs : IsZariskiOpen S) (ht : IsZariskiOpen T) : IsZariskiOpen (S ∪ T) := by
  intro p hp
  rcases hp with hp | hp
  · obtain ⟨a, ha, h⟩ := hs p hp
    exact ⟨a, ha, fun q hq => Or.inl (h hq)⟩
  · obtain ⟨a, ha, h⟩ := ht p hp
    exact ⟨a, ha, fun q hq => Or.inr (h hq)⟩

private abbrev Good (f : C) (φ : A →+* C) : Set (PrimeSpec A) :=
  {p | ¬ ∃ r : PrimeSpec C, f ∈ r.1 ∧ specMap φ r = p}

private theorem sectionRight (f : C) (ho : IsZariskiOpen (Good f D.α)) :
    ∃ s : GluedSpace D Set.univ → GluedSpace D (distOpen f),
      IsGluedContinuous D Set.univ (distOpen f) s ∧
      (∀ x, glueProj D f (s x) = x) ∧
      (∀ r : PrimeSpec C, f ∈ r.1 →
        s (glueInl D Set.univ (specMap D.α r)) = glueInr D (distOpen f) (specMap D.β r)) := by
  classical
  let L := glueInl D (distOpen f)
  let R := glueInr D (distOpen f)
  let a (p : PrimeSpec A) := if h : ∃ r, specMap D.α r = p then R (specMap D.β h.choose) else L p
  have bridge (r : PrimeSpec C) : a (specMap D.α r) = R (specMap D.β r) := by
    let h : ∃ t, specMap D.α t = specMap D.α r := ⟨r, rfl⟩
    have e := D.α_open.1 h.choose_spec
    change (if h : ∃ t, specMap D.α t = specMap D.α r then _ else _) = _
    rw [dif_pos h, e]
  have good (p : PrimeSpec A) (hp : p ∈ Good f D.α) : a p = L p := by
    dsimp [a]
    split
    · rename_i h
      exact ((lr D (distOpen f)).2
        ⟨h.choose, fun hf => hp ⟨h.choose, hf, h.choose_spec⟩, h.choose_spec, rfl⟩).symm
    · rfl
  let s : GluedSpace D Set.univ → GluedSpace D (distOpen f) :=
    Quot.lift (Sum.elim a R) (by
      intro x y h
      cases x <;> cases y
      · exact congrArg a h
      · obtain ⟨r, _, rfl, rfl⟩ := h
        exact bridge r
      · obtain ⟨r, _, rfl, rfl⟩ := h
        exact (bridge r).symm
      · exact congrArg R h)
  refine ⟨s, ?_, ?_, fun r _ => bridge r⟩
  · intro S hS
    refine ⟨?_, hS.2⟩
    change IsZariskiOpen (a ⁻¹' S)
    have e : a ⁻¹' S = (Good f D.α ∩ L ⁻¹' S) ∪
        specMap D.α '' (specMap D.β ⁻¹' (R ⁻¹' S)) := by
      ext p
      constructor
      · intro hp
        by_cases hg : p ∈ Good f D.α
        · change a p ∈ S at hp
          rw [good p hg] at hp
          exact Or.inl ⟨hg, hp⟩
        · have hn : ∃ r : PrimeSpec C, f ∈ r.1 ∧ specMap D.α r = p := by
            exact Classical.not_not.mp hg
          obtain ⟨r, _, rfl⟩ := hn
          change a (specMap D.α r) ∈ S at hp
          rw [bridge] at hp
          exact Or.inr ⟨r, hp, rfl⟩
      · rintro (⟨hg, hp⟩ | ⟨r, hr, rfl⟩)
        · change a p ∈ S
          rw [good p hg]
          exact hp
        · change a (specMap D.α r) ∈ S
          rw [bridge]
          exact hr
    rw [e]
    exact openUnion (openInter ho hS.1) (D.α_open.2.1 _ (D.β_open.2.2 _ hS.2))
  · intro x
    refine Quot.inductionOn x ?_
    intro z
    cases z with
    | inl p =>
      change glueProj D f (a p) = glueInl D Set.univ p
      by_cases h : ∃ r, specMap D.α r = p
      · obtain ⟨r, rfl⟩ := h
        rw [bridge]
        exact (joined D Set.univ r (Set.mem_univ _)).symm
      · rw [good p (fun ⟨r, _, e⟩ => h ⟨r, e⟩)]
        rfl
    | inr q => rfl

private def flipDatum : AffineGluingDatum B A C := ⟨D.β, D.α, D.β_open, D.α_open⟩

private def flipSpace : GluedSpace D O → GluedSpace (flipDatum D) O :=
  Quot.lift (fun x => Quot.mk _ x.swap) (by
    intro x y h
    apply Quot.sound
    cases x <;> cases y
    · exact h
    · obtain ⟨r, hr, ha, hb⟩ := h
      exact ⟨r, hr, hb, ha⟩
    · obtain ⟨r, hr, ha, hb⟩ := h
      exact ⟨r, hr, hb, ha⟩
    · exact h)

private theorem sectionLeft (f : C) (ho : IsZariskiOpen (Good f D.β)) :
    ∃ s : GluedSpace D Set.univ → GluedSpace D (distOpen f),
      IsGluedContinuous D Set.univ (distOpen f) s ∧
      (∀ x, glueProj D f (s x) = x) ∧
      (∀ r : PrimeSpec C, f ∈ r.1 →
        s (glueInl D Set.univ (specMap D.α r)) = glueInl D (distOpen f) (specMap D.α r)) := by
  obtain ⟨s, hc, hp, hr⟩ := sectionRight (flipDatum D) f ho
  refine ⟨fun x => flipSpace (flipDatum D) (distOpen f) (s (flipSpace D Set.univ x)), ?_, ?_, ?_⟩
  · intro S hS
    have h := hc (flipSpace (flipDatum D) (distOpen f) ⁻¹' S) ⟨hS.2, hS.1⟩
    exact ⟨h.2, h.1⟩
  · intro x
    have e (y : GluedSpace (flipDatum D) (distOpen f)) :
        glueProj D f (flipSpace (flipDatum D) (distOpen f) y) =
          flipSpace (flipDatum D) Set.univ (glueProj (flipDatum D) f y) := by
      refine Quot.inductionOn y ?_
      intro z
      cases z <;> rfl
    rw [e, hp]
    refine Quot.inductionOn x ?_
    intro z
    cases z <;> rfl
  · intro r hf
    rw [joined D Set.univ r (Set.mem_univ _)]
    exact congrArg (flipSpace (flipDatum D) (distOpen f)) (hr r hf)

variable {K : Type} [Field K]

private abbrev Exp := ℤ × ℤ

private def Respects (T : Exp → Prop) (p : Laurent2 K) : Prop :=
  ∀ a, p.coeff a ≠ 0 → T a

private theorem respectsZero (T : Exp → Prop) : Respects T (0 : Laurent2 K) := by
  intro a ha
  exact (ha (by simp)).elim

private theorem respectsAdd {T : Exp → Prop} {p q : Laurent2 K}
    (hp : Respects T p) (hq : Respects T q) : Respects T (p + q) := by
  intro a ha
  by_cases h : p.coeff a = 0
  · exact hq a (by simpa [coeff_add, h] using ha)
  · exact hp a h

private theorem respectsNeg {T : Exp → Prop} {p : Laurent2 K}
    (hp : Respects T p) : Respects T (-p) :=
  fun a h => hp a (by simpa [coeff_neg] using h)

private theorem mulSupport (p q : Laurent2 K) (c : Exp) (h : (p * q).coeff c ≠ 0) :
    ∃ a b : Exp, p.coeff a ≠ 0 ∧ q.coeff b ≠ 0 ∧ a + b = c := by
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.mem_add.1
    (support_coeff_mul_subset p q (Finsupp.mem_support_iff.2 h))
  exact ⟨a, b, Finsupp.mem_support_iff.1 ha, Finsupp.mem_support_iff.1 hb, hab⟩

private theorem respectsMul {S T U : Exp → Prop} {p q : Laurent2 K}
    (hp : Respects S p) (hq : Respects T q)
    (h : ∀ a b, S a → T b → U (a + b)) : Respects U (p * q) := by
  intro c hc
  obtain ⟨a, b, ha, hb, rfl⟩ := mulSupport p q c hc
  exact h a b (hp a ha) (hq b hb)

private theorem monomRespects {T : Exp → Prop} {i j : ℤ} (h : T (i, j)) :
    Respects T (monom2 K i j) := by
  intro a ha
  by_cases e : (i, j) = a
  · exact e ▸ h
  · exact (ha (by simp [monom2, coeff_single, e])).elim

private def supportedRing (T : Exp → Prop) (h0 : T 0)
    (hadd : ∀ a b, T a → T b → T (a + b)) : Subring (Laurent2 K) where
  carrier := {p | Respects T p}
  zero_mem' := respectsZero T
  one_mem' := monomRespects h0
  add_mem' := respectsAdd
  neg_mem' := respectsNeg
  mul_mem' hp hq := respectsMul hp hq hadd

private abbrev polyExp (a : Exp) := 0 ≤ a.1 ∧ 0 ≤ a.2
private abbrev locXExp (a : Exp) := 0 ≤ a.2
private abbrev locYExp (a : Exp) := 0 ≤ a.1
private abbrev schwedeExp (a : Exp) := 0 ≤ a.1 ∧ (a.1 = 0 → 0 ≤ a.2)

private def polyRing (K : Type) [Field K] : Subring (Laurent2 K) :=
  supportedRing polyExp (by simp [polyExp]) (by
    rintro ⟨a,b⟩ ⟨c,d⟩ ⟨ha,hb⟩ ⟨hc,hd⟩
    exact ⟨add_nonneg ha hc, add_nonneg hb hd⟩)

private def locXRing (K : Type) [Field K] : Subring (Laurent2 K) :=
  supportedRing locXExp (by simp [locXExp]) (fun _ _ => add_nonneg)

private def locYRing (K : Type) [Field K] : Subring (Laurent2 K) :=
  supportedRing locYExp (by simp [locYExp]) (fun _ _ => add_nonneg)

private def schwedeRing (K : Type) [Field K] : Subring (Laurent2 K) :=
  supportedRing schwedeExp (by simp [schwedeExp]) (by
    rintro ⟨a,b⟩ ⟨c,d⟩ ⟨ha,hb⟩ ⟨hc,hd⟩
    refine ⟨add_nonneg ha hc, fun h => ?_⟩
    change a + c = 0 at h
    exact add_nonneg (hb (by omega)) (hd (by omega)))

private theorem ringCarrier (T : Exp → Prop) (p : Laurent2 K) :
    Respects T p ↔ ∀ i j, p.coeff (i, j) ≠ 0 → T (i, j) :=
  ⟨fun h i j => h (i,j), fun h a => h a.1 a.2⟩

private noncomputable def mask (T : Exp → Prop) (p : Laurent2 K) : Laurent2 K := by
  classical
  exact ofCoeff (p.coeff.filter T)

private theorem maskCoeff (T : Exp → Prop) [DecidablePred T] (p : Laurent2 K) (a : Exp) :
    (mask T p).coeff a = if T a then p.coeff a else 0 := by
  unfold mask
  rw [coeff_ofCoeff, Finsupp.filter_apply]
  split <;> simp_all

private theorem maskDecomp (T : Exp → Prop) (p : Laurent2 K) :
    mask T p + mask (fun a => ¬ T a) p = p := by
  classical
  apply coeff_injective
  ext a
  by_cases h : T a <;> simp [coeff_add, maskCoeff, h]

private theorem maskRespects (T : Exp → Prop) (p : Laurent2 K) {U : Exp → Prop}
    (h : Respects U p) : Respects (fun a => T a ∧ U a) (mask T p) := by
  classical
  intro a ha
  by_cases ht : T a
  · exact ⟨ht, h a (by simpa [maskCoeff, ht] using ha)⟩
  · exact (ha (by simp [maskCoeff, ht])).elim

private noncomputable def maskHom (R : Subring (Laurent2 K)) (T U : Exp → Prop)
    (hR : ∀ p ∈ R, Respects U p) (h0 : T 0)
    (hadd : ∀ a b, U a → U b → (T (a + b) ↔ T a ∧ T b)) :
    R →+* Laurent2 K where
  toFun p := mask T p
  map_zero' := by
    classical
    apply coeff_injective
    ext a
    by_cases h : T a <;> simp [maskCoeff, h]
  map_one' := by
    classical
    apply coeff_injective
    ext a
    change (mask T (1 : Laurent2 K)).coeff a = (1 : Laurent2 K).coeff a
    by_cases h : T a
    · simp [maskCoeff, h]
    · have ha : (0 : Exp) ≠ a := fun e => h (e ▸ h0)
      simp [maskCoeff, h, one_def, coeff_single, ha]
  map_add' p q := by
    classical
    apply coeff_injective
    ext a
    change (mask T ((p : Laurent2 K) + (q : Laurent2 K))).coeff a =
      (mask T (p : Laurent2 K) + mask T (q : Laurent2 K)).coeff a
    by_cases h : T a <;> simp [coeff_add, maskCoeff, h]
  map_mul' p q := by
    classical
    let pp := mask T (p : Laurent2 K)
    let pn := mask (fun a => ¬ T a) (p : Laurent2 K)
    let qp := mask T (q : Laurent2 K)
    let qn := mask (fun a => ¬ T a) (q : Laurent2 K)
    have hpp := maskRespects T _ (hR p p.property)
    have hpn := maskRespects (fun a => ¬ T a) _ (hR p p.property)
    have hqp := maskRespects T _ (hR q q.property)
    have hqn := maskRespects (fun a => ¬ T a) _ (hR q q.property)
    have h₁ : Respects T (pp * qp) :=
      respectsMul hpp hqp (fun a b ha hb => (hadd a b ha.2 hb.2).2 ⟨ha.1, hb.1⟩)
    have h₂ : Respects (fun a => ¬ T a) (pn * qp) :=
      respectsMul hpn hqp (fun a b ha hb ht => ha.1 ((hadd a b ha.2 hb.2).1 ht).1)
    have h₃ : Respects (fun a => ¬ T a) (pp * qn) :=
      respectsMul hpp hqn (fun a b ha hb ht => hb.1 ((hadd a b ha.2 hb.2).1 ht).2)
    have h₄ : Respects (fun a => ¬ T a) (pn * qn) :=
      respectsMul hpn hqn (fun a b ha hb ht => ha.1 ((hadd a b ha.2 hb.2).1 ht).1)
    change mask T ((p : Laurent2 K) * (q : Laurent2 K)) = pp * qp
    rw [← maskDecomp T (p : Laurent2 K), ← maskDecomp T (q : Laurent2 K)]
    change mask T ((pp + pn) * (qp + qn)) = pp * qp
    apply coeff_injective
    ext a
    by_cases h : T a
    · have z₂ : (pn * qp).coeff a = 0 := by by_contra hn; exact h₂ a hn h
      have z₃ : (pp * qn).coeff a = 0 := by by_contra hn; exact h₃ a hn h
      have z₄ : (pn * qn).coeff a = 0 := by by_contra hn; exact h₄ a hn h
      simp [maskCoeff, h, add_mul, mul_add, coeff_add, z₂, z₃, z₄]
    · have z₁ : (pp * qp).coeff a = 0 := by by_contra hn; exact h (h₁ a hn)
      simp [maskCoeff, h, z₁]

private noncomputable def yEval : polyRing K →+* Laurent2 K :=
  maskHom (polyRing K) (fun a => a.2 = 0) polyExp (fun _ h => h) rfl (by
    rintro ⟨a,b⟩ ⟨c,d⟩ ⟨ha,hb⟩ ⟨hc,hd⟩
    change b + d = 0 ↔ b = 0 ∧ d = 0
    omega)

private noncomputable def originEval : schwedeRing K →+* Laurent2 K :=
  maskHom (schwedeRing K) (fun a => a = 0) schwedeExp (fun _ h => h) rfl (by
    rintro ⟨a,b⟩ ⟨c,d⟩ ⟨ha,hb⟩ ⟨hc,hd⟩
    constructor
    · intro h
      have e₁ : a + c = 0 := congrArg Prod.fst h
      have e₂ : b + d = 0 := congrArg Prod.snd h
      have za : a = 0 := by omega
      have zc : c = 0 := by omega
      have eb := hb za
      have ed := hd zc
      exact ⟨Prod.ext za (show b = 0 by omega), Prod.ext zc (show d = 0 by omega)⟩
    · rintro ⟨h, k⟩
      rw [h, k, add_zero])

private noncomputable def xA : polyRing K :=
  ⟨monom2 K 1 0, monomRespects (by decide : polyExp (1,0))⟩

private noncomputable def yA : polyRing K :=
  ⟨monom2 K 0 1, monomRespects (by decide : polyExp (0,1))⟩

private noncomputable def incl : polyRing K →+* schwedeRing K :=
  Subring.inclusion (fun _ hp a ha => ⟨(hp a ha).1, fun _ => (hp a ha).2⟩)

private noncomputable def seq (n : ℕ) : schwedeRing K :=
  ⟨monom2 K 1 (-(n : ℤ)), monomRespects (by
    change 0 ≤ (1 : ℤ) ∧ ((1 : ℤ) = 0 → 0 ≤ -(n : ℤ))
    omega)⟩

private theorem yPow (n : ℕ) :
    (incl (yA : polyRing K)) ^ n * seq n = incl xA := by
  apply Subtype.ext
  change monom2 K 0 1 ^ n * monom2 K 1 (-(n : ℤ)) = monom2 K 1 0
  simp [monom2, single_pow, single_mul_single, Prod.smul_mk, Prod.mk_add_mk]

private theorem monomIndex {i j : ℤ} {a : Exp} (h : (monom2 K i j).coeff a ≠ 0) :
    (i,j) = a :=
  monomRespects (T := fun b => (i,j) = b) rfl a h

private theorem invertX (p : Laurent2 K) : ∃ n : ℕ, monom2 K (n : ℤ) 0 * p ∈ schwedeRing K := by
  let n := p.coeff.support.sup (fun a => Int.toNat (1 - a.1))
  refine ⟨n, ?_⟩
  intro c hc
  obtain ⟨a, b, ha, hb, rfl⟩ := mulSupport _ _ _ hc
  obtain rfl := monomIndex ha
  have hn : Int.toNat (1 - b.1) ≤ n := Finset.le_sup (f := fun a => Int.toNat (1 - a.1)) (Finsupp.mem_support_iff.2 hb)
  change 0 ≤ (n : ℤ) + b.1 ∧ ((n : ℤ) + b.1 = 0 → 0 ≤ 0 + b.2)
  omega

private theorem strictSpan (n : ℕ) :
    (seq (n + 1) : schwedeRing K) ∉ Ideal.span {r | ∃ k ≤ n, r = seq k} := by
  let T (a : Exp) := 1 ≤ a.1 ∧ (a.1 = 1 → -(n : ℤ) ≤ a.2)
  let I : Ideal (schwedeRing K) :=
    { carrier := {r | Respects T (r : Laurent2 K)}
      zero_mem' := respectsZero T
      add_mem' := respectsAdd
      smul_mem' := fun r p hp => respectsMul r.property hp (by
        rintro ⟨a,b⟩ ⟨c,d⟩ ⟨ha,hb⟩ ⟨hc,hd⟩
        change 1 ≤ a + c ∧ (a + c = 1 → -(n : ℤ) ≤ b + d)
        refine ⟨by omega, fun h => ?_⟩
        have eb := hb (by omega)
        have ed := hd (by omega)
        omega) }
  have leI : Ideal.span {r : schwedeRing K | ∃ k ≤ n, r = seq k} ≤ I := by
    apply Ideal.span_le.2
    rintro _ ⟨k, hk, rfl⟩
    exact monomRespects (by change 1 ≤ (1 : ℤ) ∧ ((1 : ℤ) = 1 → -(n : ℤ) ≤ -(k : ℤ)); omega)
  intro h
  have hit := (show Respects T (monom2 K 1 (-((n + 1 : ℕ) : ℤ))) from leI h)
    (1, -((n + 1 : ℕ) : ℤ)) (by simp [monom2, coeff_single])
  have e := hit.2 rfl
  change -(n : ℤ) ≤ -((n + 1 : ℕ) : ℤ) at e
  omega

private theorem xNotQ : (xA : polyRing K) ∉ RingHom.ker yEval := by
  intro h
  have e := congrArg (fun p : Laurent2 K => p.coeff (1,0)) (RingHom.mem_ker.1 h)
  change (mask (fun a => a.2 = 0) (monom2 K 1 0)).coeff (1,0) = _ at e
  simp [maskCoeff, monom2, coeff_single] at e

private theorem yInQ : (yA : polyRing K) ∈ RingHom.ker yEval := by
  apply RingHom.mem_ker.2
  apply coeff_injective
  ext a
  change (mask (fun a => a.2 = 0) (monom2 K 0 1)).coeff a = _
  rw [maskCoeff]
  split
  · rename_i h
    have e : ((0,1) : Exp) ≠ a := by rintro rfl; norm_num at h
    simp [monom2, coeff_single, e]
  · simp

private theorem primeImage :
    ∃ q m : PrimeSpec (polyRing K), q.1 ≤ m.1 ∧
      (¬ ∃ P : PrimeSpec (schwedeRing K), specMap incl P = q) ∧
      (∃ M : PrimeSpec (schwedeRing K), specMap incl M = m) ∧
      ¬ IsZariskiOpen (Set.range (specMap (incl (K := K)))) := by
  let M : PrimeSpec (schwedeRing K) := ⟨RingHom.ker originEval, RingHom.ker_isPrime originEval⟩
  let q : PrimeSpec (polyRing K) := ⟨RingHom.ker yEval, RingHom.ker_isPrime yEval⟩
  have hqm : q.1 ≤ (specMap incl M).1 := by
    intro p hp
    have e := congrArg (fun t : Laurent2 K => t.coeff (0,0)) (RingHom.mem_ker.1 hp)
    change (mask (fun a => a.2 = 0) (p : Laurent2 K)).coeff (0 : Exp) = _ at e
    have hz : (p : Laurent2 K).coeff 0 = 0 := by simpa [maskCoeff] using e
    change originEval (incl p) = 0
    apply coeff_injective
    ext a
    change (mask (fun a => a = 0) (p : Laurent2 K)).coeff a = _
    by_cases h : a = 0
    · subst a
      simpa [maskCoeff] using hz
    · simp [maskCoeff, h]
  have noQ : ¬ ∃ P : PrimeSpec (schwedeRing K), specMap incl P = q := by
    rintro ⟨P, hP⟩
    have hy : incl yA ∈ P.1 :=
      show yA ∈ (specMap incl P).1 from hP.symm ▸ yInQ
    have hx : incl xA ∈ P.1 := by
      have e := yPow (K := K) 1
      rw [pow_one] at e
      exact e ▸ P.1.mul_mem_right (seq 1) hy
    exact xNotQ (hP ▸ (show xA ∈ (specMap incl P).1 from hx))
  exact ⟨q, specMap incl M, hqm, noQ, ⟨M, rfl⟩,
    fun h => noQ (openGen h hqm ⟨M, rfl⟩)⟩

private theorem stalk (p q : polyRing K) (hq : (q : Laurent2 K).coeff (0,0) ≠ 0) :
    xA * q ≠ yA * p := by
  intro h
  have e := congrArg (fun t : polyRing K => (t : Laurent2 K).coeff (1,0)) h
  change (monom2 K 1 0 * (q : Laurent2 K)).coeff (1,0) =
    (monom2 K 0 1 * (p : Laurent2 K)).coeff (1,0) at e
  have hy : (monom2 K 0 1 * (p : Laurent2 K)).coeff (1,0) = 0 := by
    by_contra hn
    obtain ⟨a,b,ha,hb,hab⟩ := mulSupport _ _ _ hn
    obtain rfl := monomIndex ha
    have hpos := (p.property b hb).2
    have hneg : 1 + b.2 = 0 := congrArg Prod.snd hab
    omega
  rw [hy] at e
  rw [monom2, coeff_mul, coeff_single, Finsupp.sum_single_index] at e
  · apply hq
    change (q : Laurent2 K).coeff 0 = 0
    simpa [Prod.mk_add_mk, Prod.mk.injEq, Finsupp.sum_ite_eq'] using e
  · simp

end OMA.GluingProof

open OMA.GluingProof

theorem OMA.solution : type_of% @OMA.S_mo_378313.main := by
  constructor
  · intro A B C _ _ _ D f
    refine ⟨fun S hS => hS, ?_, proj_unique D f, ?_, ?_,
      sectionRight D f, sectionLeft D f, ?_⟩
    · intro x
      exact Quot.inductionOn x (fun z => ⟨Quot.mk _ z, rfl⟩)
    · exact fun r hr => ⟨distinct D f r hr, fiber D f r⟩
    · intro P Q _ hf h O₁ O₂ ho₁ ho₂ hP₁ hP₂
      have ha := openGen ho₁.1 (show (specMap D.α Q).1 ≤ (specMap D.α P).1 from
        fun _ hm => h hm) hP₁
      have hb := openGen ho₂.2 (show (specMap D.β Q).1 ≤ (specMap D.β P).1 from
        fun _ hm => h hm) hP₂
      change glueInr D (distOpen f) (specMap D.β Q) ∈ O₂ at hb
      rw [← joined D (distOpen f) Q hf] at hb
      exact ⟨_, ha, hb⟩
    · intro r p q hr hp hq ha hb
      rintro ⟨s, hs, hsp⟩
      exact obstruction D f r p q hr hp hq ha hb s hs hsp
  · intro K _
    refine ⟨polyRing K, locXRing K, locYRing K, schwedeRing K,
      Set.ext (ringCarrier polyExp), Set.ext (ringCarrier locXExp),
      Set.ext (ringCarrier locYExp), Set.ext (ringCarrier schwedeExp), ?_,
      invertX, ⟨incl, fun _ => rfl, primeImage, xA, yA, rfl, rfl,
        fun n => ⟨seq n, yPow n⟩, stalk⟩, ⟨seq, fun _ => rfl, strictSpan⟩⟩
    intro p
    constructor
    · rintro ⟨hr, hc⟩ a ha
      exact ⟨(hr a ha).1, hc a ha⟩
    · intro h
      exact ⟨fun a ha => ⟨(h a ha).1, fun _ => (h a ha).2⟩, fun a ha => (h a ha).2⟩
