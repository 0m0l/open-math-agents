import OMAStatements.S_mo_378313
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.Algebra.Group.UniqueProds.Basic
import Mathlib.Tactic

open OMA.S_mo_378313

namespace OMA.P_mo_378313

section Gluing
variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
variable {D : AffineGluingDatum A B C} {O : Set (PrimeSpec C)} {f : C}

theorem exactRel {a b} (h : Quot.mk (GluingRel D O) a = Quot.mk (GluingRel D O) b) :
    GluingRel D O a b := by
  have ha := D.α_open.1
  have hb := D.β_open.1
  let S : Setoid (PrimeSpec A ⊕ PrimeSpec B) :=
    ⟨GluingRel D O, fun x => by cases x <;> rfl,
      fun {x y} h => by cases x <;> cases y <;> simp_all [GluingRel],
      fun {x y z} h h' => by cases x <;> cases y <;> cases z <;>
        simp only [GluingRel] at * <;> grind⟩
  exact Quotient.exact (s := S) h

@[simp] theorem ll (p p' : PrimeSpec A) :
    glueInl D O p = glueInl D O p' ↔ p = p' :=
  ⟨fun h => exactRel h, congrArg _⟩

@[simp] theorem rr (q q' : PrimeSpec B) :
    glueInr D O q = glueInr D O q' ↔ q = q' :=
  ⟨fun h => exactRel h, congrArg _⟩

@[simp] theorem lr (p : PrimeSpec A) (q : PrimeSpec B) :
    glueInl D O p = glueInr D O q ↔ ∃ r ∈ O, specMap D.α r = p ∧ specMap D.β r = q :=
  ⟨fun h => exactRel h, fun h => Quot.sound h⟩

@[simp] theorem rl (q : PrimeSpec B) (p : PrimeSpec A) :
    glueInr D O q = glueInl D O p ↔ ∃ r ∈ O, specMap D.α r = p ∧ specMap D.β r = q := by
  rw [eq_comm, lr]

@[simp] theorem pl (p : PrimeSpec A) :
    glueProj D f (glueInl D (distOpen f) p) = glueInl D Set.univ p := rfl

@[simp] theorem pr (q : PrimeSpec B) :
    glueProj D f (glueInr D (distOpen f) q) = glueInr D Set.univ q := rfl

theorem casesG (x : GluedSpace D O) :
    (∃ p, x = glueInl D O p) ∨ (∃ q, x = glueInr D O q) := by
  induction x using Quot.ind with | _ x => cases x <;> first | exact Or.inl ⟨_, rfl⟩ | exact Or.inr ⟨_, rfl⟩

theorem interOpen {R : Type} [CommRing R] {S T : Set (PrimeSpec R)}
    (hS : IsZariskiOpen S) (hT : IsZariskiOpen T) : IsZariskiOpen (S ∩ T) := by
  rintro p ⟨hp, hq⟩
  obtain ⟨s, hs, Hs⟩ := hS p hp
  obtain ⟨t, ht, Ht⟩ := hT p hq
  refine ⟨s * t, fun h => (p.2.mem_or_mem h).elim hs ht, fun q h => ⟨Hs ?_, Ht ?_⟩⟩
  · exact fun hs => h (q.1.mul_mem_right t hs)
  · exact fun ht => h (q.1.mul_mem_left s ht)

theorem projOpen {S : Set (GluedSpace D (distOpen f))} (h : IsGluedOpen D _ S) :
    IsGluedOpen D _ (glueProj D f '' S) := by
  have go {R T : Type} [CommRing R] [CommRing T] (a : R →+* C) (b : T →+* C)
      (ha : IsSpecOpenImmersion a) (hb : IsSpecOpenImmersion b)
      {U : Set (PrimeSpec R)} {V : Set (PrimeSpec T)} (hu : IsZariskiOpen U) (hv : IsZariskiOpen V) :
      IsZariskiOpen (U ∪ (specMap a '' (specMap b ⁻¹' V))) := by
    rintro p (hp | hp)
    · obtain ⟨s, hs, H⟩ := hu p hp; exact ⟨s, hs, fun _ hx => Or.inl (H hx)⟩
    · obtain ⟨s, hs, H⟩ := ha.2.1 _ (hb.2.2 _ hv) p hp
      exact ⟨s, hs, fun _ hx => Or.inr (H hx)⟩
  constructor
  · convert go D.α D.β D.α_open D.β_open h.1 h.2 using 1
    ext p
    simp only [Set.mem_preimage, Set.mem_image, Set.mem_union, pl, pr]
    constructor
    · rintro ⟨y, hy, he⟩
      rcases casesG y with ⟨a, rfl⟩ | ⟨b, rfl⟩ <;> simp only [pl, pr, lr, rl, ll, rr, Set.mem_univ, true_and] at he
      · exact Or.inl (he ▸ hy)
      · obtain ⟨r, ha, hb⟩ := he; exact Or.inr ⟨r, hb ▸ hy, ha⟩
    · rintro (hp | ⟨r, hr, rfl⟩)
      · exact ⟨_, hp, rfl⟩
      · exact ⟨_, hr, by simp only [pl, pr, lr, rl, Set.mem_univ, true_and]; exact ⟨r, rfl, rfl⟩⟩
  · convert go D.β D.α D.β_open D.α_open h.2 h.1 using 1
    ext q
    simp only [Set.mem_preimage, Set.mem_image, Set.mem_union, pl, pr]
    constructor
    · rintro ⟨y, hy, he⟩
      rcases casesG y with ⟨a, rfl⟩ | ⟨b, rfl⟩ <;> simp only [pl, pr, lr, rl, ll, rr, Set.mem_univ, true_and] at he
      · obtain ⟨r, ha, hb⟩ := he; exact Or.inr ⟨r, ha ▸ hy, hb⟩
      · exact Or.inl (he ▸ hy)
    · rintro (hq | ⟨r, hr, rfl⟩)
      · exact ⟨_, hq, rfl⟩
      · exact ⟨_, hr, by simp only [pl, pr, lr, rl, Set.mem_univ, true_and]; exact ⟨r, rfl, rfl⟩⟩

theorem gener {R : Type} [CommRing R] {p q : PrimeSpec R} {U : Set (PrimeSpec R)}
    (hU : IsZariskiOpen U) (h : p.1 ≤ q.1) (hq : q ∈ U) : p ∈ U := by
  obtain ⟨s, hs, H⟩ := hU q hq
  exact H (fun hp => hs (h hp))

theorem sectionOf {T : Set (GluedSpace D (distOpen f))} (ho : IsGluedOpen D _ T)
    (hu : ∀ x, ∃! y, y ∈ T ∧ glueProj D f y = x) :
    ∃ s, IsGluedContinuous D Set.univ (distOpen f) s ∧ (∀ x, glueProj D f (s x) = x) ∧
      ∀ y ∈ T, s (glueProj D f y) = y := by
  classical
  choose s hs hi using hu
  refine ⟨s, ?_, fun x => (hs x).2, fun y hy => (hi _ y ⟨hy, rfl⟩).symm⟩
  intro S hS
  have he : s ⁻¹' S = glueProj D f '' (T ∩ S) := by
    ext x
    exact ⟨fun hx => ⟨s x, ⟨(hs x).1, hx⟩, (hs x).2⟩,
      fun ⟨y, ⟨hy, hy'⟩, h⟩ => show s x ∈ S from hi x y ⟨hy, h⟩ ▸ hy'⟩
  rw [he]
  exact projOpen ⟨interOpen ho.1 hS.1, interOpen ho.2 hS.2⟩

theorem chartOpen :
    IsGluedOpen D (distOpen f) (Set.range (glueInl D (distOpen f))) ∧
    IsGluedOpen D (distOpen f) (Set.range (glueInr D (distOpen f))) := by
  have hu {R : Type} [CommRing R] : IsZariskiOpen (Set.univ : Set (PrimeSpec R)) :=
    fun p _ => ⟨1, p.2.one_notMem, fun _ _ => trivial⟩
  have hd : IsZariskiOpen (distOpen f) := fun p hp => ⟨f, hp, fun _ a => a⟩
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · convert hu using 1; ext p; simp
  · convert D.β_open.2.1 _ hd using 1
    ext q; simp; grind
  · convert D.α_open.2.1 _ hd using 1
    ext p; simp; grind
  · convert hu using 1; ext q; simp

theorem badCross {r t : PrimeSpec C} (hr : f ∈ r.1)
    (h : specMap D.α t = specMap D.α r ∨ specMap D.β t = specMap D.β r) :
    t ∉ distOpen f := by
  rcases h with h | h
  · rw [D.α_open.1 h]; exact fun hn => hn hr
  · rw [D.β_open.1 h]; exact fun hn => hn hr

end Gluing


open AddMonoidAlgebra

section Algebra
variable {K : Type} [Field K]

theorem prodCoeff {p q : Laurent2 K} {m : ℤ × ℤ} (h : (p * q).coeff m ≠ 0) :
    ∃ a b, p.coeff a ≠ 0 ∧ q.coeff b ≠ 0 ∧ a + b = m := by
  rw [coeff_mul, Finsupp.sum] at h
  obtain ⟨a, ha, h'⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [Finsupp.sum] at h'
  obtain ⟨b, hb, h''⟩ := Finset.exists_ne_zero_of_sum_ne_zero h'
  exact ⟨a, b, Finsupp.mem_support_iff.mp ha, Finsupp.mem_support_iff.mp hb, by split at h'' <;> simp_all⟩

def suppRing (P : ℤ × ℤ → Prop) (h0 : P 0) (ha : ∀ a b, P a → P b → P (a + b)) :
    Subring (Laurent2 K) where
  carrier := {p | ∀ a, p.coeff a ≠ 0 → P a}
  zero_mem' := by simp
  one_mem' := by
    intro a h
    change (Finsupp.single (0 : ℤ × ℤ) (1 : K)) a ≠ 0 at h
    exact (Finsupp.single_apply_ne_zero.mp h).1.symm ▸ h0
  add_mem' {p q} hp hq := by
    intro a h
    change p.coeff a + q.coeff a ≠ 0 at h
    by_cases h' : p.coeff a = 0
    · exact hq a (by simpa [h'] using h)
    · exact hp a h'
  neg_mem' {p} hp := by
    intro a h
    exact hp a (by simpa using h)
  mul_mem' {p q} hp hq := by
    intro m h
    obtain ⟨a, b, hp', hq', rfl⟩ := prodCoeff h
    exact ha a b (hp a hp') (hq b hq')

theorem monoSupp {i j : ℤ} {P : ℤ × ℤ → Prop} (h : P (i,j)) :
    ∀ a, (monom2 K i j).coeff a ≠ 0 → P a := by
  intro a ha
  change (Finsupp.single (i,j) (1 : K)) a ≠ 0 at ha
  exact (Finsupp.single_apply_ne_zero.mp ha).1.symm ▸ h

@[simp] theorem monoShift (i j a b : ℤ) (p : Laurent2 K) :
    (monom2 K i j * p).coeff (a,b) = p.coeff (a-i,b-j) := by
  unfold monom2
  convert (coeff_single_mul_add p (1 : K) (i,j) (a-i,b-j)).trans (one_mul _) using 2 <;>
    ext <;> simp <;> omega

theorem monoPow (n : ℕ) :
    monom2 K 0 1 ^ n * monom2 K 1 (-(n : ℤ)) = monom2 K 1 0 := by
  have h : ∀ m : ℕ, monom2 K 0 1 ^ m = monom2 K 0 (m : ℤ) := by
    intro m; induction m with
    | zero => rfl
    | succ m hm => simp [pow_succ, hm, monom2]
  rw [h]
  simp [monom2]

noncomputable def faceMap {P : ℤ × ℤ → Prop} {h0 ha}
    (E : ℤ × ℤ → Prop) [DecidablePred E] (e0 : E 0)
    (he : ∀ a b, P a → P b → (E (a+b) ↔ E a ∧ E b)) :
    suppRing (K := K) P h0 ha →+* Laurent2 K where
  toFun p := ofCoeff (p.val.coeff.filter E)
  map_one' := by
    change ofCoeff ((1 : Laurent2 K).coeff.filter E) = 1
    simp [one_def, coeff_single, Finsupp.filter_single_of_pos E e0]
  map_zero' := by change ofCoeff ((0 : Laurent2 K).coeff.filter E) = 0; simp [Finsupp.filter_zero]
  map_add' p q := by
    apply coeff_injective; apply Finsupp.ext; intro m
    change (if E m then p.val.coeff m + q.val.coeff m else 0) =
      (if E m then p.val.coeff m else 0) + (if E m then q.val.coeff m else 0)
    split <;> simp
  map_mul' p q := by
    apply coeff_injective; apply Finsupp.ext; intro m
    change (if E m then (p.val * q.val).coeff m else 0) =
      (ofCoeff (p.val.coeff.filter E) * ofCoeff (q.val.coeff.filter E)).coeff m
    simp only [coeff_mul, coeff_ofCoeff]
    simp_rw [Finsupp.sum_filter_index, Finsupp.support_filter, Finset.sum_filter, Finsupp.sum]
    by_cases hm : E m <;> simp only [hm, if_true, if_false]
    · apply Finset.sum_congr rfl; intro a ha'
      by_cases ea : E a <;> simp only [ea, if_true, if_false]
      · apply Finset.sum_congr rfl; intro b hb'
        have hab := he a b (p.2 a (Finsupp.mem_support_iff.mp ha')) (q.2 b (Finsupp.mem_support_iff.mp hb'))
        by_cases h : a+b=m <;> simp_all
      · apply Finset.sum_eq_zero; intro b hb'
        have hab := he a b (p.2 a (Finsupp.mem_support_iff.mp ha')) (q.2 b (Finsupp.mem_support_iff.mp hb'))
        by_cases h : a+b=m <;> simp_all
    · symm
      apply Finset.sum_eq_zero; intro a ha'
      by_cases ea : E a <;> simp only [ea, if_true, if_false]
      apply Finset.sum_eq_zero; intro b hb'
      have hab := he a b (p.2 a (Finsupp.mem_support_iff.mp ha')) (q.2 b (Finsupp.mem_support_iff.mp hb'))
      by_cases h : a+b=m <;> simp_all

end Algebra

end OMA.P_mo_378313

open OMA.P_mo_378313 AddMonoidAlgebra

theorem OMA.solution : type_of% @OMA.S_mo_378313.main := by
  classical
  constructor
  · intro A B C _ _ _ D f
    let l := glueInl D (distOpen f)
    let v := glueInr D (distOpen f)
    let L := glueInl D Set.univ
    let V := glueInr D Set.univ
    let π := glueProj D f
    have hsur : Function.Surjective π := by
      intro x; rcases casesG x with ⟨p, rfl⟩ | ⟨q, rfl⟩
      · exact ⟨l p, rfl⟩
      · exact ⟨v q, rfl⟩
    have hlr (r : PrimeSpec C) : L (specMap D.α r) = V (specMap D.β r) :=
      (lr ..).2 ⟨r, trivial, rfl, rfl⟩
    have hbad (r : PrimeSpec C) (hr : f ∈ r.1) : l (specMap D.α r) ≠ v (specMap D.β r) := by
      intro h
      obtain ⟨t, ht, ha, hb⟩ := (lr ..).1 h
      exact badCross hr (Or.inl ha) ht
    have hsplit (r : PrimeSpec C) (y) :
        π y = L (specMap D.α r) ↔ y = l (specMap D.α r) ∨ y = v (specMap D.β r) := by
      rcases casesG y with ⟨p, rfl⟩ | ⟨q, rfl⟩
      · change L p = _ ↔ _
        simp only [L, l, v, ll, lr]
        exact ⟨Or.inl, fun h => h.elim id (fun ⟨t, ht, ha, hb⟩ => ha.symm.trans (congrArg (specMap D.α) (D.β_open.1 hb)))⟩
      · change V q = _ ↔ _
        simp only [V, L, l, v, rl, rr, Set.mem_univ, true_and]
        exact ⟨fun ⟨t, ha, hb⟩ => Or.inr (hb.symm.trans (congrArg (specMap D.β) (D.α_open.1 ha))),
          fun h => h.elim (fun ⟨t, _, ha, hb⟩ => ⟨t, ha, hb⟩) (fun h => ⟨r, rfl, h.symm⟩)⟩
    have hsingle (x) (hx : ¬ ∃ r : PrimeSpec C, f ∈ r.1 ∧ L (specMap D.α r) = x) :
        ∃! y, π y = x := by
      obtain ⟨y, hy⟩ := hsur x
      refine ⟨y, hy, fun z hz => ?_⟩
      have h := hz.trans hy.symm
      rcases casesG z with ⟨p, rfl⟩ | ⟨q, rfl⟩ <;>
        rcases casesG y with ⟨p', rfl⟩ | ⟨q', rfl⟩ <;> simp only [π, pl, pr, lr, rl, ll, rr, Set.mem_univ, true_and] at h ⊢
      · exact h
      · obtain ⟨r, rfl, rfl⟩ := h
        exact ⟨r, fun hr => hx ⟨r, hr, hz⟩, rfl, rfl⟩
      · obtain ⟨r, rfl, rfl⟩ := h
        exact ⟨r, fun hr => hx ⟨r, hr, hy⟩, rfl, rfl⟩
      · exact h
    have hs (T : Set (GluedSpace D (distOpen f))) (hT : IsGluedOpen D _ T)
        (hcover : ∀ x, ∃ y ∈ T, π y = x)
        (hsel : ∀ r : PrimeSpec C, f ∈ r.1 → ¬ (l (specMap D.α r) ∈ T ∧ v (specMap D.β r) ∈ T)) :=
      sectionOf hT (show ∀ x, ∃! y, y ∈ T ∧ π y = x from by
        intro x
        obtain ⟨y, hy, hp⟩ := hcover x
        refine ⟨y, ⟨hy, hp⟩, fun z ⟨hz, hq⟩ => ?_⟩
        by_cases h : ∃ r : PrimeSpec C, f ∈ r.1 ∧ L (specMap D.α r) = x
        · obtain ⟨r, hr, rfl⟩ := h
          rcases (hsplit r y).1 hp with rfl | rfl <;> rcases (hsplit r z).1 hq with rfl | rfl
          all_goals first | rfl | exact (hsel r hr ⟨by assumption, by assumption⟩).elim
        · obtain ⟨w, _, hw⟩ := hsingle x h
          exact (hw z hq).trans (hw y hp).symm)
    have hu {R : Type} [CommRing R] : IsZariskiOpen (Set.univ : Set (PrimeSpec R)) :=
      fun p _ => ⟨1, p.2.one_notMem, fun _ _ => trivial⟩
    refine ⟨fun S h => h, hsur, hsingle, fun r h => ⟨hbad r h, hsplit r⟩, ?_, ?_, ?_, ?_⟩
    · intro P Q _ hQ hPQ O₁ O₂ ho₁ ho₂ hp₁ hp₂
      refine ⟨l (specMap D.α Q), gener ho₁.1 (fun _ h => hPQ h) hp₁, ?_⟩
      rw [show l (specMap D.α Q) = v (specMap D.β Q) from (lr ..).2 ⟨Q, hQ, rfl, rfl⟩]
      exact gener ho₂.2 (fun _ h => hPQ h) hp₂
    · intro hgood
      let T : Set (GluedSpace D (distOpen f)) := {y | ¬ ∃ r : PrimeSpec C, f ∈ r.1 ∧ l (specMap D.α r) = y}
      have hv (q) : v q ∈ T := by
        rintro ⟨r, hr, h⟩
        obtain ⟨t, ht, ha, _⟩ := (lr ..).1 h
        exact badCross hr (Or.inl ha) ht
      have hT : IsGluedOpen D _ T := by
        constructor
        · simpa [T, l] using hgood
        · convert hu using 1; ext q; exact iff_true_intro (hv q)
      obtain ⟨s, hc, hp, hmem⟩ := hs T hT (by
        intro x
        rcases casesG x with ⟨p, rfl⟩ | ⟨q, rfl⟩
        · by_cases h : l p ∈ T
          · exact ⟨l p, h, rfl⟩
          · obtain ⟨r, hr, he⟩ := not_not.mp h
            exact ⟨v (specMap D.β r), hv _, (hlr r).symm.trans (congrArg π he)⟩
        · exact ⟨v q, hv q, rfl⟩) (fun r hr h => h.1 ⟨r, hr, rfl⟩)
      exact ⟨s, hc, hp, fun r _ => (congrArg s (hlr r)).trans (hmem _ (hv _))⟩
    · intro hgood
      let T : Set (GluedSpace D (distOpen f)) := {y | ¬ ∃ r : PrimeSpec C, f ∈ r.1 ∧ v (specMap D.β r) = y}
      have hl (p) : l p ∈ T := by
        rintro ⟨r, hr, h⟩
        obtain ⟨t, ht, _, hb⟩ := (rl ..).1 h
        exact badCross hr (Or.inr hb) ht
      have hT : IsGluedOpen D _ T := by
        constructor
        · convert hu using 1; ext p; exact iff_true_intro (hl p)
        · simpa [T, v] using hgood
      obtain ⟨s, hc, hp, hmem⟩ := hs T hT (by
        intro x
        rcases casesG x with ⟨p, rfl⟩ | ⟨q, rfl⟩
        · exact ⟨l p, hl p, rfl⟩
        · by_cases h : v q ∈ T
          · exact ⟨v q, h, rfl⟩
          · obtain ⟨r, hr, he⟩ := not_not.mp h
            exact ⟨l (specMap D.α r), hl _, (hlr r).trans (congrArg π he)⟩) (fun r hr h => h.2 ⟨r, hr, rfl⟩)
      exact ⟨s, hc, hp, fun r _ => hmem _ (hl _)⟩
    · rintro r p q hr hp hq ha hb ⟨s, hc, hsec⟩
      have hp' : s (L p) = l p := by
        have h := hsec (L p)
        rcases casesG (s (L p)) with ⟨a, e⟩ | ⟨b, e⟩ <;> rw [e] at h ⊢
        · simpa [π, L, l] using h
        · have ⟨t, _, ht, _⟩ := (rl ..).1 h; exact (hp t ht).elim
      have hq' : s (V q) = v q := by
        have h := hsec (V q)
        rcases casesG (s (V q)) with ⟨a, e⟩ | ⟨b, e⟩ <;> rw [e] at h ⊢
        · have ⟨t, _, _, ht⟩ := (lr ..).1 h; exact (hq t ht).elim
        · simpa [π, V, v] using h
      have gl : s (L (specMap D.α r)) ∈ Set.range l :=
        gener (hc _ chartOpen.1).1 ha (show s (L p) ∈ Set.range l by rw [hp']; exact ⟨p, rfl⟩)
      have gv : s (L (specMap D.α r)) ∈ Set.range v := by
        rw [hlr]
        exact gener (hc _ chartOpen.2).2 hb (show s (V q) ∈ Set.range v by rw [hq']; exact ⟨q, rfl⟩)
      rcases (hsplit r _).1 (hsec _) with e | e
      · obtain ⟨q', h⟩ := gv
        obtain ⟨t, ht, ha', _⟩ := (rl ..).1 (h.trans e)
        exact badCross hr (Or.inl ha') ht
      · obtain ⟨p', h⟩ := gl
        obtain ⟨t, ht, _, hb'⟩ := (lr ..).1 (h.trans e)
        exact badCross hr (Or.inr hb') ht
  · intro K _
    let PA : ℤ × ℤ → Prop := fun a => 0 ≤ a.1 ∧ 0 ≤ a.2
    let PR : ℤ × ℤ → Prop := fun a => 0 ≤ a.1 ∧ (a.1 = 0 → 0 ≤ a.2)
    let A := suppRing (K := K) PA (by decide) (by simp [PA]; omega)
    let C := suppRing (K := K) (fun a => 0 ≤ a.2) (by decide) (by simp; omega)
    let Ay := suppRing (K := K) (fun a => 0 ≤ a.1) (by decide) (by simp; omega)
    let R := suppRing (K := K) PR (by decide) (by simp [PR]; omega)
    let incl : A →+* R := Subring.inclusion (fun _ h a ha => by have := h a ha; exact ⟨this.1, fun _ => this.2⟩)
    let x : A := ⟨monom2 K 1 0, monoSupp (by decide : PA (1,0))⟩
    let y : A := ⟨monom2 K 0 1, monoSupp (by decide : PA (0,1))⟩
    let seq : ℕ → R := fun n => ⟨monom2 K 1 (-(n : ℤ)), monoSupp (by simp [PR])⟩
    have hpow (n : ℕ) : incl y ^ n * seq n = incl x := Subtype.ext (monoPow n)
    have hA : (A : Set (Laurent2 K)) = polyCarrier K := by ext p; change (∀ a, _ → PA a) ↔ _; simp [PA, polyCarrier, Prod.forall]
    have hC : (C : Set (Laurent2 K)) = locXCarrier K := by ext p; change (∀ a : ℤ × ℤ, _ → 0 ≤ a.2) ↔ _; simp [locXCarrier, Prod.forall]
    have hAy : (Ay : Set (Laurent2 K)) = locYCarrier K := by ext p; change (∀ a : ℤ × ℤ, _ → 0 ≤ a.1) ↔ _; simp [locYCarrier, Prod.forall]
    have hR : (R : Set (Laurent2 K)) = schwedeCarrier K := by ext p; change (∀ a, _ → PR a) ↔ _; simp [PR, schwedeCarrier, Prod.forall]
    refine ⟨A, C, Ay, R, hA, hC, hAy, hR, ?_, ?_, ⟨incl, fun _ => rfl, ?_, ⟨x, y, rfl, rfl, fun n => ⟨seq n, hpow n⟩, ?_⟩⟩, ⟨seq, fun _ => rfl, ?_⟩⟩
    · intro p
      change ((∀ a, _ → PR a) ∧ (∀ a : ℤ × ℤ, _ → 0 ≤ a.2)) ↔ (∀ a, _ → PA a)
      exact ⟨fun ⟨hr, hc⟩ a h => ⟨(hr a h).1, hc a h⟩,
        fun ha => ⟨fun a h => ⟨(ha a h).1, fun _ => (ha a h).2⟩, fun a h => (ha a h).2⟩⟩
    · intro p
      let n := p.coeff.support.sup (fun a => (-a.1).toNat)
      refine ⟨n+1, ?_⟩
      rintro ⟨i,j⟩ h
      rw [monoShift] at h
      have hn : (-(i - ((n + 1 : ℕ) : ℤ))).toNat ≤ n :=
        Finset.le_sup (f := fun a : ℤ × ℤ => (-a.1).toNat) (Finsupp.mem_support_iff.mpr h)
      change 0 ≤ i ∧ (i = 0 → 0 ≤ j)
      omega
    · letI : IsDomain (Laurent2 K) :=
        (curryRingEquiv : Laurent2 K ≃+* AddMonoidAlgebra (AddMonoidAlgebra K ℤ) ℤ).toMulEquiv.isDomain _
      let fy : A →+* Laurent2 K := faceMap (fun a => a.2 = 0) rfl (by
        intro a b ha hb; change PA a at ha; change PA b at hb; simp [PA] at ha hb; change a.2 + b.2 = 0 ↔ _; omega)
      let fm : R →+* Laurent2 K := faceMap (fun a => a = 0) rfl (by
        rintro ⟨i,j⟩ ⟨k,l⟩ ha hb
        change PR (i,j) at ha; change PR (k,l) at hb
        simp [PR, Prod.ext_iff] at *; omega)
      let qy : PrimeSpec A := ⟨RingHom.ker fy, RingHom.ker_isPrime fy⟩
      let M : PrimeSpec R := ⟨RingHom.ker fm, RingHom.ker_isPrime fm⟩
      let mxy := specMap incl M
      have hle : qy.1 ≤ mxy.1 := by
        intro a h
        change fy a = 0 at h
        change fm (incl a) = 0
        apply coeff_injective; apply Finsupp.ext; intro m
        change (if m = 0 then a.val.coeff m else 0) = 0
        split
        · subst m
          exact congrArg (fun p : Laurent2 K => p.coeff (0,0)) h
        · rfl
      have hym : y ∈ qy.1 := by
        change ofCoeff ((monom2 K 0 1).coeff.filter (fun a => a.2 = 0)) = 0
        simp [monom2, coeff_single]
      have hxm : x ∉ qy.1 := by
        change ofCoeff ((monom2 K 1 0).coeff.filter (fun a => a.2 = 0)) ≠ 0
        simp [monom2, coeff_single, Finsupp.filter_single_of_pos]
      have hmiss : ¬ ∃ P : PrimeSpec R, specMap incl P = qy := by
        rintro ⟨P, hP⟩
        have hy : incl y ∈ P.1 := by change y ∈ (specMap incl P).1; rwa [hP]
        have hx : incl x ∈ P.1 := hpow 1 ▸ (show incl y ^ 1 * seq 1 ∈ P.1 by
          simpa using P.1.mul_mem_right (seq 1) hy)
        apply hxm; rw [← hP]; exact hx
      exact ⟨qy, mxy, hle, hmiss, ⟨M, rfl⟩, fun ho => hmiss (gener ho hle ⟨M, rfl⟩)⟩
    · intro p q h he
      have h' := congrArg (fun z : A => z.val.coeff (1,0)) he
      change (monom2 K 1 0 * q.val).coeff (1,0) = (monom2 K 0 1 * p.val).coeff (1,0) at h'
      rw [monoShift, monoShift] at h'
      exact (p.2 (1,-1) (h' ▸ h)).2.not_gt (by decide)
    · intro n hn
      have hz : ∀ i t : ℤ, i = 0 ∨ (i = 1 ∧ t < -(n : ℤ)) →
          (seq (n+1)).val.coeff (i,t) = 0 := by
        refine Submodule.span_induction
          (p := fun (a : R) _ => ∀ i t : ℤ, i = 0 ∨ (i = 1 ∧ t < -(n : ℤ)) → a.val.coeff (i,t) = 0) ?_ ?_ ?_ ?_ hn
        · intro a ha
          obtain ⟨k, hk, rfl⟩ := ha
          intro i t ht
          by_contra hc
          have he := Finsupp.single_apply_ne_zero.mp hc
          have hi := congrArg Prod.fst he.1
          have hj := congrArg Prod.snd he.1
          dsimp at hi hj; omega
        · simp
        · intro a b ha hb h₁ h₂ i t h
          change a.val.coeff _ + b.val.coeff _ = 0
          simp [h₁ i t h, h₂ i t h]
        · intro a b hb ih i t ht
          by_contra hc
          obtain ⟨⟨j,k⟩, ⟨l,m⟩, ha', hb', he⟩ := prodCoeff hc
          have hA' : PR (j,k) := a.2 _ ha'
          have hB' : PR (l,m) := b.2 _ hb'
          have h₁ := congrArg Prod.fst he
          have h₂ := congrArg Prod.snd he
          dsimp [PR] at hA' hB' h₁ h₂
          exact hb' (ih l m (by omega))
      have h := hz 1 (-((n+1 : ℕ) : ℤ)) (by omega)
      simpa [seq, monom2, coeff_single] using h
