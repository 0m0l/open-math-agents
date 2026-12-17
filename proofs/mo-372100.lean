import OMAStatements.S_mo_372100

namespace OMA.S_mo_372100

open Set Function Topology
open scoped unitInterval

private theorem mk_eq {X : Type*} {s : Set X} {x y : X} :
    mk s x = mk s y ↔ x = y ∨ x ∈ s ∧ y ∈ s :=
  Quotient.eq

private theorem mk_base {X : Type*} {s : Set X} {x y : X} (hy : y ∈ s) :
    mk s x = mk s y ↔ x ∈ s := by
  rw [mk_eq]
  exact ⟨fun h => h.elim (fun e => e ▸ hy) And.left, fun hx => Or.inr ⟨hx, hy⟩⟩

private theorem mk_quot {X : Type*} [TopologicalSpace X] (s : Set X) :
    IsQuotientMap (mk s) :=
  isQuotientMap_quotient_mk'

/-- A collapse of a compact closed subset is a proper quotient map. -/
private theorem mk_proper {X : Type*} [TopologicalSpace X] {s : Set X}
    (hc : IsClosed s) (hk : IsCompact s) : IsProperMap (mk s) := by
  have hq := mk_quot s
  refine isProperMap_iff_isClosedMap_and_compact_fibers.mpr ⟨hq.continuous, ?_, ?_⟩
  · intro t ht
    apply hq.isClosed_preimage.mp
    by_cases h : (s ∩ t).Nonempty
    · obtain ⟨y, hys, hyt⟩ := h
      have he : mk s ⁻¹' (mk s '' t) = t ∪ s := by
        ext x
        constructor
        · rintro ⟨z, hzt, hz⟩
          rcases mk_eq.mp hz with rfl | hz
          · exact Or.inl hzt
          · exact Or.inr hz.2
        · rintro (hxt | hxs)
          · exact ⟨x, hxt, rfl⟩
          · exact ⟨y, hyt, mk_eq.mpr (Or.inr ⟨hys, hxs⟩)⟩
      rw [he]
      exact ht.union hc
    · have he : mk s ⁻¹' (mk s '' t) = t := by
        ext x
        constructor
        · rintro ⟨z, hzt, hz⟩
          rcases mk_eq.mp hz with rfl | hz
          · exact hzt
          · exact (h ⟨z, hz.1, hzt⟩).elim
        · intro hxt
          exact ⟨x, hxt, rfl⟩
      rw [he]
      exact ht
  · intro q
    obtain ⟨x, rfl⟩ := hq.surjective q
    by_cases hxs : x ∈ s
    · convert hk using 1
      ext y
      exact mk_base hxs
    · convert isCompact_singleton (x := x) using 1
      ext y
      simp [mk_eq, hxs]

private theorem cone_base {A : Type*} (a x : A) (r : I) :
    coneMk a x r = conePt a ↔ x = a ∨ r = 0 :=
  mk_base (Or.inl rfl)

private theorem join_base {A B : Type*} (a : A) (b : B) (x : A) (y : B) (p : Rim) :
    joinMk a b x y p = joinPt a b ↔ x = a ∨ y = b ∨ p.val.1 = 0 ∨ p.val.2 = 0 :=
  mk_base (Or.inl rfl)

private theorem cone_proper {A : Type*} [TopologicalSpace A] [CompactSpace A] [T2Space A]
    (a : A) : IsProperMap (mk (coneBad a)) := by
  have hc : IsClosed (coneBad a) :=
    (isClosed_eq continuous_fst continuous_const).union
      (isClosed_eq continuous_snd continuous_const)
  exact mk_proper hc hc.isCompact

private theorem rim_closed : IsClosed rimSet :=
  (isClosed_eq continuous_fst continuous_const).union
    (isClosed_eq continuous_snd continuous_const)

private instance : CompactSpace Rim := isCompact_iff_compactSpace.mp rim_closed.isCompact

private theorem joinBad_closed {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [T2Space A] [T2Space B] (a : A) (b : B) : IsClosed (joinBad a b) := by
  have hp : Continuous (fun x : (A × B) × Rim => x.2.val) :=
    continuous_subtype_val.comp continuous_snd
  exact (isClosed_eq continuous_fst.fst continuous_const).union <|
    (isClosed_eq continuous_fst.snd continuous_const).union <|
      (isClosed_eq hp.fst continuous_const).union
        (isClosed_eq hp.snd continuous_const)

private theorem join_proper {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [CompactSpace A] [CompactSpace B] [T2Space A] [T2Space B] (a : A) (b : B) :
    IsProperMap (mk (joinBad a b)) :=
  mk_proper (joinBad_closed a b) (joinBad_closed a b).isCompact

private abbrev Raw (A B : Type) := (A × B) × (I × Rim)

private def leftMap {A B : Type} (a : A) (b : B) (z : Raw A B) : Cone (joinPt a b) :=
  coneMk (joinPt a b) (joinMk a b z.1.1 z.1.2 z.2.2) z.2.1

private def rightMap {A B : Type} (a : A) (b : B) (z : Raw A B) :
    Smash (conePt a) (conePt b) :=
  smashMk (conePt a) (conePt b)
    (coneMk a z.1.1 (z.2.1 * z.2.2.val.1)) (coneMk b z.1.2 (z.2.1 * z.2.2.val.2))

private theorem quotient_of_proper {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} (hp : IsProperMap f) (hs : Surjective f) : IsQuotientMap f :=
  hp.isClosedMap.isQuotientMap hp.continuous hs

private theorem compact_quot {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace X] [T2Space Y] {f : X → Y} (hc : Continuous f) (hs : Surjective f) :
    IsQuotientMap f :=
  hc.isClosedMap.isQuotientMap hc hs

private theorem left_quot {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    [CompactSpace A] [CompactSpace B] [T2Space A] [T2Space B] (a : A) (b : B) :
    IsQuotientMap (leftMap a b) := by
  let perm : Raw A B → ((A × B) × Rim) × I := fun z => ((z.1, z.2.2), z.2.1)
  have hperm : IsQuotientMap perm := compact_quot (by dsimp [perm]; fun_prop) (by
    rintro ⟨⟨p, e⟩, r⟩
    exact ⟨(p, r, e), rfl⟩)
  have hprod := quotient_of_proper ((join_proper a b).prodMap (isProperMap_id (X := I)))
    ((mk_quot (joinBad a b)).surjective.prodMap surjective_id)
  exact (mk_quot (coneBad (joinPt a b))).comp (hprod.comp hperm)

private def radial (z : I × Rim) : I × I := (z.1 * z.2.val.1, z.1 * z.2.val.2)

private theorem radial_cont : Continuous radial := by
  have hp : Continuous (fun z : I × Rim => z.2.val) :=
    continuous_subtype_val.comp continuous_snd
  exact (continuous_fst.mul hp.fst).prodMk (continuous_fst.mul hp.snd)

private theorem radial_surj : Surjective radial := by
  rintro ⟨s, t⟩
  let m : I := max s t
  by_cases hz : m = 0
  · have hs : s = 0 := le_antisymm ((le_max_left s t).trans_eq hz) s.prop.1
    have ht : t = 0 := le_antisymm ((le_max_right s t).trans_eq hz) t.prop.1
    subst s
    subst t
    exact ⟨(0, rimTop), by simp [radial]⟩
  let d (u : I) (h : u ≤ m) : I := ⟨(u : ℝ) / m, unitInterval.div_mem u.prop.1 m.prop.1 h⟩
  let u := d s (le_max_left s t)
  let v := d t (le_max_right s t)
  have hm : (m : ℝ) ≠ 0 := unitInterval.coe_ne_zero.mpr hz
  have hd (x : I) (hx : x ≤ m) : m * d x hx = x := by
    apply Subtype.ext
    change (m : ℝ) * ((x : ℝ) / m) = (x : ℝ)
    field_simp
  have hr : (u, v) ∈ rimSet := by
    rcases le_total s t with h | h
    · right
      apply Subtype.ext
      change (t : ℝ) / m = 1
      have hmt : m = t := max_eq_right h
      rw [← hmt, div_self hm]
    · left
      apply Subtype.ext
      change (s : ℝ) / m = 1
      have hms : m = s := max_eq_left h
      rw [← hms, div_self hm]
  exact ⟨(m, ⟨(u, v), hr⟩), Prod.ext (hd s (le_max_left s t)) (hd t (le_max_right s t))⟩

private theorem radial_max (z : I × Rim) : max (radial z).1 (radial z).2 = z.1 := by
  rcases z.2.prop with h | h
  · simp only [radial, h, mul_one]
    exact max_eq_left unitInterval.mul_le_left
  · simp only [radial, h, mul_one]
    exact max_eq_right unitInterval.mul_le_left

private theorem radial_inj {z w : I × Rim} (hz : z.1 ≠ 0) (h : radial z = radial w) :
    z = w := by
  have hr : z.1 = w.1 := by rw [← radial_max z, ← radial_max w, h]
  have hr' : (z.1 : ℝ) ≠ 0 := unitInterval.coe_ne_zero.mpr hz
  have cancel (s t : I) (e : z.1 * s = w.1 * t) : s = t := by
    rw [← hr] at e
    apply Subtype.ext
    exact (mul_right_inj' hr').mp (congrArg Subtype.val e)
  exact Prod.ext hr (Subtype.ext (Prod.ext (cancel _ _ (congrArg Prod.fst h))
    (cancel _ _ (congrArg Prod.snd h))))

private theorem right_quot {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    [CompactSpace A] [CompactSpace B] [T2Space A] [T2Space B] (a : A) (b : B) :
    IsQuotientMap (rightMap a b) := by
  let perm : Raw A B → (A × I) × (B × I) :=
    fun z => ((z.1.1, (radial z.2).1), (z.1.2, (radial z.2).2))
  have hp : Continuous (fun z : Raw A B => radial z.2) := radial_cont.comp continuous_snd
  have hperm : IsQuotientMap perm := compact_quot
    ((continuous_fst.fst.prodMk hp.fst).prodMk (continuous_fst.snd.prodMk hp.snd)) (by
      rintro ⟨⟨x, s⟩, ⟨y, t⟩⟩
      obtain ⟨q, hq⟩ := radial_surj (s, t)
      exact ⟨((x, y), q), by simp [perm, hq]⟩)
  have hprod := quotient_of_proper ((cone_proper a).prodMap (cone_proper b))
    ((mk_quot (coneBad a)).surjective.prodMap (mk_quot (coneBad b)).surjective)
  exact (mk_quot (smashBad (conePt a) (conePt b))).comp (hprod.comp hperm)

private def bad {A B : Type} (a : A) (b : B) (z : Raw A B) : Prop :=
  z.1.1 = a ∨ z.1.2 = b ∨ z.2.2.val.1 = 0 ∨ z.2.2.val.2 = 0 ∨ z.2.1 = 0

private theorem left_base {A B : Type} (a : A) (b : B) (z : Raw A B) :
    leftMap a b z = conePt (joinPt a b) ↔ bad a b z := by
  simp only [leftMap, cone_base, join_base, bad]
  tauto

private theorem mul_zero_iff (u v : I) : u * v = 0 ↔ u = 0 ∨ v = 0 := by
  constructor
  · intro h
    have h' : (u : ℝ) * (v : ℝ) = 0 := congrArg Subtype.val h
    rcases mul_eq_zero.mp h' with hu | hv
    · exact Or.inl (Subtype.ext hu)
    · exact Or.inr (Subtype.ext hv)
  · rintro (rfl | rfl) <;> simp

private theorem right_base {A B : Type} (a : A) (b : B) (z : Raw A B) :
    rightMap a b z = smashMk (conePt a) (conePt b) (conePt a) (conePt b) ↔ bad a b z := by
  unfold rightMap smashMk
  rw [mk_base (s := smashBad (conePt a) (conePt b)) (Or.inl rfl)]
  change (_ = conePt a ∨ _ = conePt b) ↔ _
  simp only [cone_base, mul_zero_iff, bad]
  tauto

private theorem fiber_eq {X Y : Type*} {f : X → Y} {P : X → Prop} {b : Y}
    (hb : ∀ x, f x = b ↔ P x)
    (hi : ∀ ⦃x y⦄, ¬ P x → f x = f y → x = y) (x y : X) :
    f x = f y ↔ x = y ∨ P x ∧ P y := by
  constructor
  · intro e
    by_cases hx : P x
    · exact Or.inr ⟨hx, (hb y).mp (e.symm.trans ((hb x).mpr hx))⟩
    · exact Or.inl (hi hx e)
  · rintro (rfl | ⟨hx, hy⟩)
    · rfl
    · exact ((hb x).mpr hx).trans ((hb y).mpr hy).symm

private theorem left_inj {A B : Type} {a : A} {b : B} {z w : Raw A B}
    (hn : ¬ bad a b z) (e : leftMap a b z = leftMap a b w) : z = w := by
  have hzb : leftMap a b z ≠ conePt (joinPt a b) := (left_base a b z).not.mpr hn
  unfold leftMap coneMk at e
  rcases mk_eq.mp e with he | he
  · have hjoin := congrArg Prod.fst he
    change joinMk a b z.1.1 z.1.2 z.2.2 = joinMk a b w.1.1 w.1.2 w.2.2 at hjoin
    unfold joinMk at hjoin
    rcases mk_eq.mp hjoin with hj | hj
    · obtain ⟨hxy, hp⟩ := Prod.mk.inj hj
      exact Prod.ext hxy (Prod.ext (congrArg Prod.snd he) hp)
    · exact (hn (by
        have hzj := hj.1
        change z.1.1 = a ∨ z.1.2 = b ∨ z.2.2.val.1 = 0 ∨ z.2.2.val.2 = 0 at hzj
        unfold bad
        tauto)).elim
  · exact (hzb ((left_base a b z).mpr (by
      have hc := he.1
      change joinMk a b z.1.1 z.1.2 z.2.2 = joinPt a b ∨ z.2.1 = 0 at hc
      rw [join_base] at hc
      unfold bad
      tauto))).elim

private theorem right_inj {A B : Type} {a : A} {b : B} {z w : Raw A B}
    (hn : ¬ bad a b z) (e : rightMap a b z = rightMap a b w) : z = w := by
  have hz (h : z.2.1 = 0) : False := hn (Or.inr (Or.inr (Or.inr (Or.inr h))))
  have ha : coneMk a z.1.1 (radial z.2).1 ≠ conePt a := by
    simp only [ne_eq, cone_base]
    change ¬ (z.1.1 = a ∨ z.2.1 * z.2.2.val.1 = 0)
    rw [mul_zero_iff]
    unfold bad at hn
    tauto
  have hb : coneMk b z.1.2 (radial z.2).2 ≠ conePt b := by
    simp only [ne_eq, cone_base]
    change ¬ (z.1.2 = b ∨ z.2.1 * z.2.2.val.2 = 0)
    rw [mul_zero_iff]
    unfold bad at hn
    tauto
  unfold rightMap smashMk at e
  rcases mk_eq.mp e with he | he
  · have h₁ := congrArg Prod.fst he
    have h₂ := congrArg Prod.snd he
    change mk (coneBad a) (z.1.1, (radial z.2).1) =
      mk (coneBad a) (w.1.1, (radial w.2).1) at h₁
    change mk (coneBad b) (z.1.2, (radial z.2).2) =
      mk (coneBad b) (w.1.2, (radial w.2).2) at h₂
    have e₁ := (mk_eq.mp h₁).resolve_right (fun h => ha ((cone_base _ _ _).mpr h.1))
    have e₂ := (mk_eq.mp h₂).resolve_right (fun h => hb ((cone_base _ _ _).mpr h.1))
    obtain ⟨hx, hs⟩ := Prod.mk.inj e₁
    obtain ⟨hy, ht⟩ := Prod.mk.inj e₂
    exact Prod.ext (Prod.ext hx hy) (radial_inj hz (Prod.ext hs ht))
  · exact (he.1.elim ha hb).elim

/-- Two quotient maps with the same fibres realize the same quotient topology. -/
private theorem quotient_compare {X Y Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {f : X → Y} {g : X → Z} (hf : IsQuotientMap f) (hg : IsQuotientMap g)
    (h : ∀ x y, f x = f y ↔ g x = g y) :
    ∃ e : Y ≃ₜ Z, ∀ x, e (f x) = g x := by
  let F : C(X, Y) := ⟨f, hf.continuous⟩
  let G : C(X, Z) := ⟨g, hg.continuous⟩
  have hF : IsQuotientMap F := hf
  have hfact : FactorsThrough G F := fun _ _ eq => (h _ _).mp eq
  let E := hF.lift G hfact
  have he (x : X) : E (f x) = g x :=
    DFunLike.congr_fun (hF.lift_comp G hfact) x
  have hquot : IsQuotientMap E := hf.of_comp_isQuotientMap (by
    convert hg using 1
    exact funext he)
  have hinj : Injective E := by
    intro y y' heq
    obtain ⟨x, rfl⟩ := hf.surjective y
    obtain ⟨x', rfl⟩ := hf.surjective y'
    exact (h x x').mpr ((he x).symm.trans (heq.trans (he x')))
  exact ⟨(isHomeomorph_iff_isQuotientMap_injective.mpr ⟨hquot, hinj⟩).homeomorph E, he⟩

private theorem coneIn_pt {A : Type*} (a : A) : coneIn a a = conePt a :=
  Quotient.sound (Or.inr ⟨Or.inl rfl, Or.inl rfl⟩)

private theorem coneIn_cont {A : Type*} [TopologicalSpace A] (a : A) :
    Continuous (coneIn a) :=
  (mk_quot (coneBad a)).continuous.comp (continuous_id.prodMk continuous_const)

private theorem smashMap_cont {A B C D : Type*}
    [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C] [TopologicalSpace D]
    {a : A} {b : B} {c : C} {d : D} {f : A → C} {g : B → D}
    (hf : f a = c) (hg : g b = d) (hfc : Continuous f) (hgc : Continuous g) :
    Continuous (smashMap f g hf hg) :=
  (mk_quot (smashBad a b)).continuous_iff.mpr
    ((mk_quot (smashBad c d)).continuous.comp (hfc.prodMap hgc))

private abbrev EdgeRaw (A B : Type) := (A × B) × I

private def leftChart {A B : Type} (a : A) (b : B) (p : EdgeRaw A B) :
    Smash (conePt a) b :=
  smashMk (conePt a) b (coneMk a p.1.1 p.2) p.1.2

private def rightChart {A B : Type} (a : A) (b : B) (p : EdgeRaw A B) :
    Smash a (conePt b) :=
  smashMk a (conePt b) p.1.1 (coneMk b p.1.2 p.2)

private theorem leftChart_quot {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    [CompactSpace A] [CompactSpace B] [T2Space A] [T2Space B] (a : A) (b : B) :
    IsQuotientMap (leftChart a b) := by
  let perm : EdgeRaw A B → (A × I) × B := fun p => ((p.1.1, p.2), p.1.2)
  have hperm : IsQuotientMap perm := compact_quot (by dsimp [perm]; fun_prop)
    (by rintro ⟨⟨x, s⟩, y⟩; exact ⟨((x, y), s), rfl⟩)
  have hprod := quotient_of_proper ((cone_proper a).prodMap (isProperMap_id (X := B)))
    ((mk_quot (coneBad a)).surjective.prodMap surjective_id)
  exact (mk_quot (smashBad (conePt a) b)).comp (hprod.comp hperm)

private theorem rightChart_quot {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    [CompactSpace A] [CompactSpace B] [T2Space A] [T2Space B] (a : A) (b : B) :
    IsQuotientMap (rightChart a b) := by
  let perm : EdgeRaw A B → A × (B × I) := fun p => (p.1.1, (p.1.2, p.2))
  have hperm : IsQuotientMap perm := compact_quot (by dsimp [perm]; fun_prop)
    (by rintro ⟨x, y, s⟩; exact ⟨((x, y), s), rfl⟩)
  have hprod := quotient_of_proper ((isProperMap_id (X := A)).prodMap (cone_proper b))
    (surjective_id.prodMap (mk_quot (coneBad b)).surjective)
  exact (mk_quot (smashBad a (conePt b))).comp (hprod.comp hperm)

private def edgeBad {A B : Type} (a : A) (b : B) (p : EdgeRaw A B) : Prop :=
  p.1.1 = a ∨ p.1.2 = b ∨ p.2 = 0

private theorem leftChart_fiber {A B : Type} (a : A) (b : B) (p q : EdgeRaw A B) :
    leftChart a b p = leftChart a b q ↔ p = q ∨ edgeBad a b p ∧ edgeBad a b q := by
  apply fiber_eq (b := smashPt (conePt a) b)
  · intro z
    change mk (smashBad (conePt a) b) (coneMk a z.1.1 z.2, z.1.2) =
      mk (smashBad (conePt a) b) (conePt a, b) ↔ _
    rw [mk_base (s := smashBad (conePt a) b) (Or.inl rfl)]
    change (coneMk a z.1.1 z.2 = conePt a ∨ z.1.2 = b) ↔ _
    rw [cone_base]
    unfold edgeBad
    tauto
  · intro z w hn h
    change mk (smashBad (conePt a) b) (coneMk a z.1.1 z.2, z.1.2) =
      mk (smashBad (conePt a) b) (coneMk a w.1.1 w.2, w.1.2) at h
    rcases mk_eq.mp h with h | h
    · have he := congrArg Prod.fst h
      change mk (coneBad a) (z.1.1, z.2) = mk (coneBad a) (w.1.1, w.2) at he
      rcases mk_eq.mp he with he | he
      · obtain ⟨hx, ht⟩ := Prod.mk.inj he
        obtain ⟨_, hy⟩ := Prod.mk.inj h
        exact Prod.ext (Prod.ext hx hy) ht
      · have hz : z.1.1 = a ∨ z.2 = 0 := he.1
        unfold edgeBad at hn
        tauto
    · have hz : coneMk a z.1.1 z.2 = conePt a ∨ z.1.2 = b := h.1
      rw [cone_base] at hz
      unfold edgeBad at hn
      tauto

private theorem rightChart_fiber {A B : Type} (a : A) (b : B) (p q : EdgeRaw A B) :
    rightChart a b p = rightChart a b q ↔ p = q ∨ edgeBad a b p ∧ edgeBad a b q := by
  apply fiber_eq (b := smashPt a (conePt b))
  · intro z
    change mk (smashBad a (conePt b)) (z.1.1, coneMk b z.1.2 z.2) =
      mk (smashBad a (conePt b)) (a, conePt b) ↔ _
    rw [mk_base (s := smashBad a (conePt b)) (Or.inl rfl)]
    change (z.1.1 = a ∨ coneMk b z.1.2 z.2 = conePt b) ↔ _
    rw [cone_base]
    rfl
  · intro z w hn h
    change mk (smashBad a (conePt b)) (z.1.1, coneMk b z.1.2 z.2) =
      mk (smashBad a (conePt b)) (w.1.1, coneMk b w.1.2 w.2) at h
    rcases mk_eq.mp h with h | h
    · have he := congrArg Prod.snd h
      change mk (coneBad b) (z.1.2, z.2) = mk (coneBad b) (w.1.2, w.2) at he
      rcases mk_eq.mp he with he | he
      · obtain ⟨hy, ht⟩ := Prod.mk.inj he
        obtain ⟨hx, _⟩ := Prod.mk.inj h
        exact Prod.ext (Prod.ext hx hy) ht
      · have hz : z.1.2 = b ∨ z.2 = 0 := he.1
        exact (hn (Or.inr hz)).elim
    · have hz : z.1.1 = a ∨ coneMk b z.1.2 z.2 = conePt b := h.1
      rw [cone_base] at hz
      exact (hn hz).elim

private theorem edge_join_cont {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    (a : A) (b : B) {edge : I → Rim} (he : Continuous edge) :
    Continuous (fun p : EdgeRaw A B => joinMk a b p.1.1 p.1.2 (edge p.2)) :=
  (mk_quot (joinBad a b)).continuous.comp (continuous_fst.prodMk (he.comp continuous_snd))

private theorem edge_descends {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    {E : Type} [TopologicalSpace E] (a : A) (b : B) {chart : EdgeRaw A B → E}
    (hq : IsQuotientMap chart)
    (hfib : ∀ p q, chart p = chart q ↔ p = q ∨ edgeBad a b p ∧ edgeBad a b q)
    {edge : I → Rim} (hc : Continuous edge)
    (hb : ∀ p : EdgeRaw A B, edgeBad a b p →
      joinMk a b p.1.1 p.1.2 (edge p.2) = joinPt a b) :
    ∃ f : C(E, Join a b), ∀ p : EdgeRaw A B,
      f (chart p) = joinMk a b p.1.1 p.1.2 (edge p.2) := by
  let g : C(EdgeRaw A B, Join a b) := ⟨_, edge_join_cont a b hc⟩
  have hf : FactorsThrough g chart := by
    intro p q h
    rcases (hfib p q).mp h with rfl | ⟨hp, hq⟩
    · rfl
    · exact (hb p hp).trans (hb q hq).symm
  let Q : C(EdgeRaw A B, E) := ⟨chart, hq.continuous⟩
  have hQ : IsQuotientMap Q := hq
  exact ⟨hQ.lift g hf, fun p => DFunLike.congr_fun (hQ.lift_comp g hf) p⟩

private theorem reduced_pushout {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    [CompactSpace A] [CompactSpace B] [T2Space A] [T2Space B] (a : A) (b : B) :
    ∃ (i : Smash (conePt a) b → Join a b) (k : Smash a (conePt b) → Join a b),
      IsPointedPushout (smashPt a b) (smashPt (conePt a) b) (smashPt a (conePt b))
        (joinPt a b) (intoLeft a b) (intoRight a b) i k ∧
      (∀ x y s, i (leftChart a b ((x, y), s)) = joinMk a b x y (topEdge s)) ∧
      (∀ x y t, k (rightChart a b ((x, y), t)) = joinMk a b x y (rightEdge t)) := by
  classical
  obtain ⟨i, hi⟩ := edge_descends a b (leftChart_quot a b) (leftChart_fiber a b)
    (edge := topEdge) ((continuous_id.prodMk continuous_const).subtype_mk _)
    (by
      intro p h
      apply (join_base _ _ _ _ _).mpr
      change p.1.1 = a ∨ p.1.2 = b ∨ p.2 = 0 ∨ (1 : I) = 0
      unfold edgeBad at h
      tauto)
  obtain ⟨k, hk⟩ := edge_descends a b (rightChart_quot a b) (rightChart_fiber a b)
    (edge := rightEdge) ((continuous_const.prodMk continuous_id).subtype_mk _)
    (by
      intro p h
      apply (join_base _ _ _ _ _).mpr
      change p.1.1 = a ∨ p.1.2 = b ∨ (1 : I) = 0 ∨ p.2 = 0
      unfold edgeBad at h
      tauto)
  have hip : i (smashPt (conePt a) b) = joinPt a b :=
    (hi ((a, b), 0)).trans ((join_base _ _ _ _ _).mpr (Or.inl rfl))
  have hkp : k (smashPt a (conePt b)) = joinPt a b :=
    (hk ((a, b), 0)).trans ((join_base _ _ _ _ _).mpr (Or.inl rfl))
  refine ⟨i, k, ⟨smashMap_cont _ _ (coneIn_cont a) continuous_id,
    smashMap_cont _ _ continuous_id (coneIn_cont b), i.continuous, k.continuous,
    ?_, ?_, hip, hkp, ?_, ?_⟩, fun x y s => hi ((x, y), s), fun x y t => hk ((x, y), t)⟩
  · exact congrArg (fun c => smashMk (conePt a) b c b) (coneIn_pt a)
  · exact congrArg (fun c => smashMk a (conePt b) a c) (coneIn_pt b)
  · intro z
    obtain ⟨⟨x, y⟩, rfl⟩ := (mk_quot (smashBad a b)).surjective z
    exact (hi ((x, y), 1)).trans (hk ((x, y), 1)).symm
  · intro W _ w u v hu hv hup hvp huv
    let X := (A × B) × Rim
    let S : Set X := {p | p.2.val.2 = 1}
    let T : Set X := {p | p.2.val.1 = 1}
    let U (p : X) := u (leftChart a b (p.1, p.2.val.1))
    let V (p : X) := v (rightChart a b (p.1, p.2.val.2))
    have hp : Continuous (fun p : X => p.2.val) := continuous_subtype_val.comp continuous_snd
    have hS : IsClosed S := isClosed_eq hp.snd continuous_const
    have hT : IsClosed T := isClosed_eq hp.fst continuous_const
    have hST : Sᶜ ⊆ T := fun p h => p.2.prop.resolve_right h
    have hUV (p : X) (hs : p ∈ S) (ht : p ∈ T) : U p = V p := by
      change p.2.val.2 = 1 at hs
      change p.2.val.1 = 1 at ht
      change u (leftChart a b (p.1, p.2.val.1)) = v (rightChart a b (p.1, p.2.val.2))
      rw [ht, hs]
      exact huv (smashMk a b p.1.1 p.1.2)
    let F : C(X, W) := ⟨S.piecewise U V, by
      apply Continuous.piecewise _
        (hu.comp ((leftChart_quot a b).continuous.comp (continuous_fst.prodMk hp.fst)))
        (hv.comp ((rightChart_quot a b).continuous.comp (continuous_fst.prodMk hp.snd)))
      intro p h
      apply hUV p
      · simpa only [hS.closure_eq] using (frontier_subset_closure h : p ∈ closure S)
      · have h' : p ∈ frontier Sᶜ := by simpa only [frontier_compl] using h
        exact closure_minimal hST hT (frontier_subset_closure h')⟩
    have hTop (p : X) (hs : p ∈ S) : F p = U p := piecewise_eq_of_mem S U V hs
    have hRight (p : X) (ht : p ∈ T) : F p = V p := by
      by_cases hs : p ∈ S
      · exact (hTop p hs).trans (hUV p hs ht)
      · exact piecewise_eq_of_notMem S U V hs
    have hFbad (p : X) (hb : p ∈ joinBad a b) : F p = w := by
      rcases p.2.prop with ht | hs
      · rw [hRight p ht]
        have hbad : edgeBad a b (p.1, p.2.val.2) := by
          change p.1.1 = a ∨ p.1.2 = b ∨ p.2.val.1 = 0 ∨ p.2.val.2 = 0 at hb
          have hn : p.2.val.1 ≠ 0 := by rw [ht]; exact one_ne_zero
          unfold edgeBad
          tauto
        have he := (rightChart_fiber a b (p.1, p.2.val.2) ((a, b), 0)).mpr
          (Or.inr ⟨hbad, Or.inl rfl⟩)
        exact (congrArg v he).trans hvp
      · rw [hTop p hs]
        have hbad : edgeBad a b (p.1, p.2.val.1) := by
          change p.1.1 = a ∨ p.1.2 = b ∨ p.2.val.1 = 0 ∨ p.2.val.2 = 0 at hb
          have hn : p.2.val.2 ≠ 0 := by rw [hs]; exact one_ne_zero
          unfold edgeBad
          tauto
        have he := (leftChart_fiber a b (p.1, p.2.val.1) ((a, b), 0)).mpr
          (Or.inr ⟨hbad, Or.inl rfl⟩)
        exact (congrArg u he).trans hup
    have hfact : FactorsThrough F (mk (joinBad a b)) := by
      intro p q h
      rcases mk_eq.mp h with rfl | ⟨hp, hq⟩
      · rfl
      · exact (hFbad p hp).trans (hFbad q hq).symm
    let Q : C(X, Join a b) := ⟨mk (joinBad a b), (mk_quot (joinBad a b)).continuous⟩
    have q : IsQuotientMap Q := mk_quot (joinBad a b)
    let l := q.lift F hfact
    have hl (p : X) : l (mk (joinBad a b) p) = F p :=
      DFunLike.congr_fun (q.lift_comp F hfact) p
    have hli (x : Smash (conePt a) b) : l (i x) = u x := by
      obtain ⟨p, rfl⟩ := (leftChart_quot a b).surjective x
      exact (congrArg l (hi p)).trans ((hl (p.1, topEdge p.2)).trans (hTop _ rfl))
    have hlk (y : Smash a (conePt b)) : l (k y) = v y := by
      obtain ⟨p, rfl⟩ := (rightChart_quot a b).surjective y
      exact (congrArg l (hk p)).trans ((hl (p.1, rightEdge p.2)).trans (hRight _ rfl))
    refine ⟨l, ⟨l.continuous, ?_, hli, hlk⟩, ?_⟩
    · exact (congrArg l hip.symm).trans ((hli _).trans hup)
    · rintro m ⟨_, _, hmi, hmk⟩
      funext z
      obtain ⟨⟨⟨x, y⟩, p⟩, rfl⟩ := q.surjective z
      change m (joinMk a b x y p) = l (joinMk a b x y p)
      rcases p.prop with ht | hs
      · have he : p = rightEdge p.val.2 := Subtype.ext (Prod.ext ht rfl)
        rw [he, ← hk ((x, y), p.val.2), hmk, hlk]
      · have he : p = topEdge p.val.1 := Subtype.ext (Prod.ext rfl hs)
        rw [he, ← hi ((x, y), p.val.1), hmi, hli]

private def lineValue (p : Fin 3 × I) : ℝ :=
  if p.1 = 0 then 0 else if p.1 = 1 then p.2.val else -p.2.val

private theorem lineValue_cont : Continuous lineValue := by
  apply continuous_prod_of_discrete_left.mpr
  intro i
  by_cases h₀ : i = 0
  · simpa [lineValue, h₀] using (continuous_const : Continuous (fun _ : I => (0 : ℝ)))
  · by_cases h₁ : i = 1
    · simpa [lineValue, h₀, h₁] using (continuous_subtype_val : Continuous (Subtype.val : I → ℝ))
    · simp only [lineValue, h₀, h₁, if_false]
      exact (continuous_subtype_val : Continuous (Subtype.val : I → ℝ)).neg

private theorem lineValue_base (p : Fin 3 × I) :
    lineValue p = 0 ↔ p.1 = 0 ∨ p.2 = 0 := by
  have hz : (p.2 : ℝ) = 0 ↔ p.2 = 0 := not_iff_not.mp unitInterval.coe_ne_zero
  by_cases h₀ : p.1 = 0
  · simp [lineValue, h₀]
  · by_cases h₁ : p.1 = 1 <;> simp [lineValue, h₀, h₁, hz]

private theorem fin_three {i : Fin 3} (h₀ : i ≠ 0) (h₁ : i ≠ 1) : i = 2 := by
  fin_cases i <;> simp_all

private theorem lineValue_inj {p q : Fin 3 × I} (hp : ¬ (p.1 = 0 ∨ p.2 = 0))
    (e : lineValue p = lineValue q) : p = q := by
  have hq : ¬ (q.1 = 0 ∨ q.2 = 0) := fun h =>
    hp ((lineValue_base p).mp (e.trans ((lineValue_base q).mpr h)))
  have h₀ : p.1 ≠ 0 := fun h => hp (Or.inl h)
  have h₀' : q.1 ≠ 0 := fun h => hq (Or.inl h)
  have ph : 0 < (p.2 : ℝ) :=
    lt_of_le_of_ne p.2.prop.1 (unitInterval.coe_ne_zero.mpr (fun h => hp (Or.inr h))).symm
  have qh : 0 < (q.2 : ℝ) :=
    lt_of_le_of_ne q.2.prop.1 (unitInterval.coe_ne_zero.mpr (fun h => hq (Or.inr h))).symm
  by_cases h₁ : p.1 = 1 <;> by_cases h₁' : q.1 = 1
  · exact Prod.ext (h₁.trans h₁'.symm)
      (Subtype.ext (by simpa [lineValue, h₀, h₀', h₁, h₁'] using e))
  · simp [lineValue, h₀', h₁, h₁'] at e
    linarith
  · simp [lineValue, h₀, h₁, h₁'] at e
    linarith
  · have h := (fin_three h₀ h₁).trans (fin_three h₀' h₁').symm
    exact Prod.ext h (Subtype.ext (by simpa [lineValue, h₀, h₀', h₁, h₁'] using e))

/-- The two surviving rays of the reduced cone lie on opposite sides of zero. -/
private theorem reduced_embeds_in_line :
    ∃ f : C(Cone (0 : Fin 3), ℝ), Injective f := by
  let s := coneBad (0 : Fin 3)
  let q : C(Fin 3 × I, Cone (0 : Fin 3)) := ⟨mk s, (mk_quot s).continuous⟩
  let g : C(Fin 3 × I, ℝ) := ⟨lineValue, lineValue_cont⟩
  have hq : IsQuotientMap q := mk_quot s
  have hker (p q' : Fin 3 × I) : q p = q q' ↔ g p = g q' :=
    mk_eq.trans (fiber_eq lineValue_base (fun _ _ => lineValue_inj) p q').symm
  have hf : FactorsThrough g q := fun p q' h => (hker p q').mp h
  let f := hq.lift g hf
  have hcomp (p : Fin 3 × I) : f (q p) = g p :=
    DFunLike.congr_fun (hq.lift_comp g hf) p
  refine ⟨f, ?_⟩
  intro x y h
  obtain ⟨p, rfl⟩ := hq.surjective x
  obtain ⟨r, rfl⟩ := hq.surjective y
  exact (hker p r).mpr ((hcomp p).symm.trans (h.trans (hcomp r)))

/-- Three rays with a common endpoint cannot inject continuously into a line. -/
private theorem ordinary_cannot_embed (f : C(OrdinaryCone (Fin 3), ℝ))
    (hf : Injective f) : False := by
  let ray (i : Fin 3) (r : I) : OrdinaryCone (Fin 3) := mk ordinaryBad (i, r)
  let c := f (ray 0 0)
  let tip (i : Fin 3) := f (ray i 1)
  have hzero (i : Fin 3) : f (ray i 0) = c := by
    apply congrArg f
    exact mk_eq.mpr (Or.inr ⟨rfl, rfl⟩)
  have hn : (1 : I) ≠ 0 := unitInterval.coe_ne_zero.mp (by norm_num)
  have htip {i j : Fin 3} (r : I) (h : tip i = f (ray j r)) : i = j := by
    have he := hf h
    change mk ordinaryBad (i, (1 : I)) = mk ordinaryBad (j, r) at he
    rcases mk_eq.mp he with hp | hp
    · exact congrArg Prod.fst hp
    · exact (hn hp.1).elim
  have hc (i : Fin 3) : tip i ≠ c := by
    intro e
    have he := hf e
    change mk ordinaryBad (i, (1 : I)) = mk ordinaryBad ((0 : Fin 3), (0 : I)) at he
    rcases mk_eq.mp he with hp | hp
    · exact hn (congrArg Prod.snd hp)
    · exact hn hp.1
  have hbetween {i j : Fin 3} (hne : i ≠ j)
      (h : tip i ∈ Icc c (tip j) ∨ tip i ∈ Icc (tip j) c) : False := by
    have hcont : Continuous (fun r : I => f (ray j r)) :=
      f.continuous.comp ((mk_quot ordinaryBad).continuous.comp
        (continuous_const.prodMk continuous_id))
    have hs := (isPreconnected_range hcont).ordConnected
    have hz : c ∈ range (fun r : I => f (ray j r)) := ⟨0, hzero j⟩
    have ht : tip j ∈ range (fun r : I => f (ray j r)) := ⟨1, rfl⟩
    have hmem := h.elim (fun hh => hs.out hz ht hh) (fun hh => hs.out ht hz hh)
    obtain ⟨r, hr⟩ := hmem
    exact hne (htip r hr.symm)
  have opposite {i j : Fin 3} (hij : i ≠ j) :
      (tip i < c ∧ c < tip j) ∨ (tip j < c ∧ c < tip i) := by
    rcases lt_or_gt_of_ne (hc i) with hi | hi <;> rcases lt_or_gt_of_ne (hc j) with hj | hj
    · rcases le_total (tip i) (tip j) with h | h
      · exact (hbetween hij.symm (Or.inr ⟨h, hj.le⟩)).elim
      · exact (hbetween hij (Or.inr ⟨h, hi.le⟩)).elim
    · exact Or.inl ⟨hi, hj⟩
    · exact Or.inr ⟨hj, hi⟩
    · rcases le_total (tip i) (tip j) with h | h
      · exact (hbetween hij (Or.inl ⟨hi.le, h⟩)).elim
      · exact (hbetween hij.symm (Or.inl ⟨hj.le, h⟩)).elim
  have h01 := opposite (by decide : (0 : Fin 3) ≠ 1)
  have h02 := opposite (by decide : (0 : Fin 3) ≠ 2)
  have h12 := opposite (by decide : (1 : Fin 3) ≠ 2)
  rcases h01 with h01 | h01 <;> rcases h02 with h02 | h02 <;>
    rcases h12 with h12 | h12 <;> linarith [h01.1, h01.2, h02.1, h02.2, h12.1, h12.2]

private theorem cone_comparison :
    ¬ Nonempty (OrdinaryCone (Fin 3) ≃ₜ Cone (0 : Fin 3)) := by
  rintro ⟨h⟩
  obtain ⟨f, hf⟩ := reduced_embeds_in_line
  let g : C(OrdinaryCone (Fin 3), ℝ) := ⟨f ∘ h, f.continuous.comp h.continuous⟩
  exact ordinary_cannot_embed g (hf.comp h.injective)

private theorem coneIn_embedding {A : Type*} [TopologicalSpace A] [CompactSpace A]
    (a : A) (ha : IsClosed ({a} : Set A)) : IsEmbedding (coneIn a) := by
  have hb : IsClosed (coneBad a) :=
    (ha.preimage continuous_fst).union ((isClosed_singleton (x := (0 : I))).preimage continuous_snd)
  have hi : Injective (coneIn a) := by
    intro x y h
    have h' : mk (coneBad a) (x, (1 : I)) = mk (coneBad a) (y, (1 : I)) := h
    rcases mk_eq.mp h' with he | ⟨hx, hy⟩
    · exact congrArg Prod.fst he
    · have h₁ : x = a ∨ (1 : I) = 0 := hx
      have h₂ : y = a ∨ (1 : I) = 0 := hy
      exact (h₁.resolve_right one_ne_zero).trans (h₂.resolve_right one_ne_zero).symm
  have hc : IsClosedMap (coneIn a) := by
    intro t ht
    have he : (fun x : A => (x, (1 : I))) '' t = t ×ˢ {(1 : I)} := by
      ext z
      rcases z with ⟨x, r⟩
      constructor
      · rintro ⟨y, hy, h⟩
        obtain ⟨rfl, hr⟩ := Prod.mk.inj h
        exact ⟨hy, hr.symm⟩
      · rintro ⟨hx, hr⟩
        exact ⟨x, hx, Prod.ext rfl hr.symm⟩
    change IsClosed ((mk (coneBad a) ∘ fun x : A => (x, (1 : I))) '' t)
    rw [image_comp, he]
    exact (mk_proper hb hb.isCompact).isClosedMap _ (ht.prod isClosed_singleton)
  refine ⟨⟨?_⟩, hi⟩
  apply TopologicalSpace.ext
  funext t
  apply propext
  change IsOpen t ↔ ∃ u, IsOpen u ∧ coneIn a ⁻¹' u = t
  constructor
  · intro ht
    refine ⟨(coneIn a '' tᶜ)ᶜ, (hc _ ht.isClosed_compl).isOpen_compl, ?_⟩
    rw [preimage_compl, preimage_image_eq _ hi, compl_compl]
  · rintro ⟨u, hu, rfl⟩
    exact (coneIn_cont a).isOpen_preimage _ hu

private theorem joinPt_closed {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    [T2Space A] [T2Space B] (a : A) (b : B) :
    IsClosed ({joinPt a b} : Set (Join a b)) := by
  apply (mk_quot (joinBad a b)).isClosed_preimage.mp
  have he : mk (joinBad a b) ⁻¹' {joinPt a b} = joinBad a b := by
    ext p
    exact mk_base (s := joinBad a b) (Or.inl rfl)
  rw [he]
  exact joinBad_closed a b

private theorem reducedConeJoin {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    [CompactSpace A] [CompactSpace B] [T2Space A] [T2Space B] (a : A) (b : B) :
    ReducedConeJoin a b := by
  obtain ⟨i, k, hpush, hi, hk⟩ := reduced_pushout a b
  obtain ⟨e, he⟩ := quotient_compare (left_quot a b) (right_quot a b)
    (fun z w => (fiber_eq (left_base a b) (fun _ _ => left_inj) z w).trans
      (fiber_eq (right_base a b) (fun _ _ => right_inj) z w).symm)
  have he' (x : A) (y : B) (p : Rim) (r : I) :
      e (coneMk (joinPt a b) (joinMk a b x y p) r) =
        smashMk (conePt a) (conePt b)
          (coneMk a x (r * p.val.1)) (coneMk b y (r * p.val.2)) :=
    he ((x, y), r, p)
  let radialBase := e ∘ coneIn (joinPt a b)
  have : CompactSpace (Join a b) := by
    constructor
    rw [← (mk_quot (joinBad a b)).surjective.range_eq, ← image_univ]
    exact isCompact_univ.image (mk_quot (joinBad a b)).continuous
  have hp : e (conePt (joinPt a b)) = smashPt (conePt a) (conePt b) := by
    simpa only [zero_mul, conePt, joinPt, smashPt] using he' a b rimTop 0
  have hrp : radialBase (joinPt a b) = smashPt (conePt a) (conePt b) :=
    (congrArg e (coneIn_pt (joinPt a b))).trans hp
  have hrl (z) : radialBase (i z) = leftToSmash a b z := by
    obtain ⟨⟨⟨x, y⟩, s⟩, rfl⟩ := (leftChart_quot a b).surjective z
    rw [hi x y s]
    change e (coneMk (joinPt a b) (joinMk a b x y (topEdge s)) 1) =
      smashMk (conePt a) (conePt b) (coneMk a x s) (coneIn b y)
    simpa only [topEdge, one_mul, coneIn] using he' x y (topEdge s) 1
  have hrr (z) : radialBase (k z) = rightToSmash a b z := by
    obtain ⟨⟨⟨x, y⟩, t⟩, rfl⟩ := (rightChart_quot a b).surjective z
    rw [hk x y t]
    change e (coneMk (joinPt a b) (joinMk a b x y (rightEdge t)) 1) =
      smashMk (conePt a) (conePt b) (coneIn a x) (coneMk b y t)
    simpa only [rightEdge, one_mul, coneIn] using he' x y (rightEdge t) 1
  have hrEmb : IsEmbedding radialBase :=
    e.isEmbedding.comp (coneIn_embedding _ (joinPt_closed a b))
  have hpl : leftToSmash a b (smashPt (conePt a) b) = smashPt (conePt a) (conePt b) :=
    congrArg (fun c => smashMk (conePt a) (conePt b) (conePt a) c) (coneIn_pt b)
  have hpr : rightToSmash a b (smashPt a (conePt b)) = smashPt (conePt a) (conePt b) :=
    congrArg (fun c => smashMk (conePt a) (conePt b) c (conePt b)) (coneIn_pt a)
  have hcomm (z : Smash a b) :
      leftToSmash a b (intoLeft a b z) = rightToSmash a b (intoRight a b z) :=
    (hrl _).symm.trans ((congrArg radialBase (hpush.commutes z)).trans (hrr _))
  obtain ⟨j, hj, huniq⟩ := hpush.universal (smashPt (conePt a) (conePt b))
    (leftToSmash a b) (rightToSmash a b)
    (smashMap_cont _ _ continuous_id (coneIn_cont b))
    (smashMap_cont _ _ (coneIn_cont a) continuous_id) hpl hpr hcomm
  have hEq : radialBase = j := huniq radialBase ⟨hrEmb.continuous, hrp, hrl, hrr⟩
  exact ⟨i, k, j, e, hpush, hi, hk, hEq ▸ hrEmb, hj.2.1, hj.2.2.1, hj.2.2.2,
    congrFun hEq, hp, he'⟩

private theorem cone_unit_eq (z : Cone ()) : z = conePt () := by
  obtain ⟨⟨⟨⟩, r⟩, rfl⟩ := (mk_quot (coneBad ())).surjective z
  exact (cone_base () () r).mpr (Or.inl rfl)

private def unit_product {A : Type} [TopologicalSpace A] (a : A) :
    Cone a × Cone () ≃ₜ Cone a where
  toFun := Prod.fst
  invFun x := (x, conePt ())
  left_inv z := Prod.ext rfl (cone_unit_eq z.2).symm
  right_inv _ := rfl
  continuous_toFun := continuous_fst
  continuous_invFun := continuous_id.prodMk continuous_const

private theorem singleton_cartesian {A : Type} [TopologicalSpace A] (a : A) :
    SingletonCartesianJoin a := by
  refine ⟨⟨((coneIn_cont a).comp continuous_fst).prodMk continuous_snd,
    continuous_fst.prodMk ((coneIn_cont ()).comp continuous_snd),
    continuous_fst, (coneIn_cont a).comp continuous_fst, ?_, ?_, rfl, coneIn_pt a,
    fun _ => rfl, ?_⟩, ⟨unit_product a⟩⟩
  · exact Prod.ext (coneIn_pt a) rfl
  · exact Prod.ext rfl (coneIn_pt ())
  · intro W _ w u v hu hv hup hvp huv
    let g (z : Cone a) := u (z, ())
    refine ⟨g, ⟨hu.comp (continuous_id.prodMk continuous_const), hup, ?_, ?_⟩, ?_⟩
    · rintro ⟨x, ⟨⟩⟩
      rfl
    · rintro ⟨x, y⟩
      have hy : y = coneIn () () := (cone_unit_eq y).trans (coneIn_pt ()).symm
      rw [hy]
      exact huv (x, ())
    · rintro f ⟨_, _, hf, _⟩
      funext x
      exact hf (x, ())

/-- Map the three rays of a tripod into the double reduced cone. -/
private theorem tripod_in_double_cone :
    ∃ f : C(OrdinaryCone (Fin 3), Cone (conePt (0 : Fin 3))), Injective f := by
  let height (i : Fin 3) : I := ⟨((i.val : ℝ) + 1) / 3, by
    constructor
    · positivity
    · have hn : i.val ≤ 2 := by omega
      have hi : (i.val : ℝ) ≤ 2 := by exact_mod_cast hn
      linarith⟩
  have height_ne (i : Fin 3) : height i ≠ 0 :=
    unitInterval.coe_ne_zero.mp (by change ((i.val : ℝ) + 1) / 3 ≠ 0; positivity)
  let g (i : Fin 3) := coneMk (0 : Fin 3) (1 : Fin 3) (height i)
  have hg (i : Fin 3) : g i ≠ conePt (0 : Fin 3) := by
    intro he
    exact ((cone_base _ _ _).mp he).elim (by decide) (height_ne i)
  have hgi : Injective g := by
    intro i j h
    change mk (coneBad (0 : Fin 3)) (1, height i) = mk (coneBad (0 : Fin 3)) (1, height j) at h
    rcases mk_eq.mp h with he | ⟨he, _⟩
    · have hr := congrArg (fun p : Fin 3 × I => (p.2 : ℝ)) he
      change ((i.val : ℝ) + 1) / 3 = ((j.val : ℝ) + 1) / 3 at hr
      have hh : (i.val : ℝ) = j.val := by linarith
      exact Fin.ext (by exact_mod_cast hh)
    · change (1 : Fin 3) = 0 ∨ height i = 0 at he
      exact (he.elim (by decide) (height_ne i)).elim
  let F : C(Fin 3 × I, Cone (conePt (0 : Fin 3))) :=
    ⟨fun p => coneMk (conePt (0 : Fin 3)) (g p.1) p.2,
      (mk_quot (coneBad (conePt (0 : Fin 3)))).continuous.comp
        ((continuous_of_discreteTopology (f := g)).prodMap continuous_id)⟩
  let Q : C(Fin 3 × I, OrdinaryCone (Fin 3)) :=
    ⟨mk ordinaryBad, (mk_quot ordinaryBad).continuous⟩
  have hQ : IsQuotientMap Q := mk_quot ordinaryBad
  have hker (x y : Fin 3 × I) : Q x = Q y ↔ F x = F y := by
    constructor
    · intro e
      rcases mk_eq.mp e with rfl | ⟨hx, hy⟩
      · rfl
      · exact mk_eq.mpr (Or.inr ⟨Or.inr hx, Or.inr hy⟩)
    · intro e
      change mk (coneBad (conePt (0 : Fin 3))) (g x.1, x.2) =
        mk (coneBad (conePt (0 : Fin 3))) (g y.1, y.2) at e
      apply mk_eq.mpr
      rcases mk_eq.mp e with he | ⟨hx, hy⟩
      · obtain ⟨hh, ht⟩ := Prod.mk.inj he
        exact Or.inl (Prod.ext (hgi hh) ht)
      · exact Or.inr ⟨hx.resolve_left (hg x.1), hy.resolve_left (hg y.1)⟩
  have hf : FactorsThrough F Q := fun x y h => (hker x y).mp h
  let f := hQ.lift F hf
  have hcomp (p : Fin 3 × I) : f (Q p) = F p :=
    DFunLike.congr_fun (hQ.lift_comp F hf) p
  refine ⟨f, ?_⟩
  intro x y h
  obtain ⟨p, rfl⟩ := hQ.surjective x
  obtain ⟨q, rfl⟩ := hQ.surjective y
  exact (hker p q).mpr ((hcomp p).symm.trans (h.trans (hcomp q)))

private theorem double_cone_comparison :
    ¬ Nonempty (Cone (conePt (0 : Fin 3)) ≃ₜ Cone (0 : Fin 3)) := by
  rintro ⟨h⟩
  obtain ⟨f, hf⟩ := reduced_embeds_in_line
  obtain ⟨i, hi⟩ := tripod_in_double_cone
  let g : C(OrdinaryCone (Fin 3), ℝ) :=
    ⟨fun z => f (h (i z)), f.continuous.comp (h.continuous.comp i.continuous)⟩
  exact ordinary_cannot_embed g (hf.comp (h.injective.comp hi))

end OMA.S_mo_372100

open OMA.S_mo_372100

theorem OMA.solution : type_of% @OMA.S_mo_372100.main := by
  refine ⟨fun a b => reducedConeJoin a b, fun a => singleton_cartesian a,
    double_cone_comparison, ?_, cone_comparison⟩
  rintro ⟨h⟩
  exact double_cone_comparison ⟨h.trans (unit_product (0 : Fin 3))⟩
