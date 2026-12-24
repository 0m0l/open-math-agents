import OMAReductions.R_mo_105613_R1_H2_R1

/-!
# Reconstructing disconnected binary relations from the vertex deck

Credit: @Cameron-Lyons
MathOverflow https://mathoverflow.net/questions/105613, disconnected
case in @Genovia35's reduction. This is Kelly's counting and component
argument. See also Wentao Li's undirected Lean proof (Apache-2.0,
PALOMAR-2026-11-14-000007) and its adaptation in
proofs/ReconstructionConjecture.reconstruction_conjecture.R1.H2.R1.H1.lean.

Here the tests are arbitrary finite relations with no nonconstant
edge-invariant predicate. A largest test that embeds has closed image
since an edge leaving the image would extend the test by one vertex.
We cancel matched copies of this test recursively. Neither acyclicity
nor irreflexivity is needed.
-/

open OMA.S_mo_105613

namespace DirectedKelly

variable {U V W X : Type} {F : U → U → Prop} {A : V → V → Prop} {B : W → W → Prop}
  {C : X → X → Prop}

instance finiteEmb [Finite U] [Finite V] : Finite (F ↪r A) :=
  Finite.of_injective _ RelEmbedding.coe_fn_injective

/-- An edge-invariant predicate on a connected test must be constant. -/
def Connected (F : U → U → Prop) : Prop :=
  Nonempty U ∧ ∀ p : U → Prop, (∀ x y, F x y → (p x ↔ p y)) → ∀ x y, p x ↔ p y

lemma count_iso (F : U → U → Prop) (e : A ≃r B) :
    Nat.card (F ↪r A) = Nat.card (F ↪r B) := by
  apply Nat.card_congr
  exact {
    toFun := fun f => f.trans e.toRelEmbedding
    invFun := fun f => f.trans e.symm.toRelEmbedding
    left_inv := fun f => RelEmbedding.ext fun x => e.symm_apply_apply (f x)
    right_inv := fun f => RelEmbedding.ext fun x => e.apply_symm_apply (f x) }

lemma count_sub (F : U → U → Prop) (A : V → V → Prop) (P : V → Prop) :
    Nat.card (F ↪r Subrel A P) = Nat.card {f : F ↪r A // ∀ u, P (f u)} := by
  apply Nat.card_congr
  exact {
    toFun := fun f => ⟨f.trans (Subrel.relEmbedding A P), fun u => (f u).2⟩
    invFun := fun f => RelEmbedding.codRestrict {v | P v} f.1 f.2
    left_inv := fun _ => RelEmbedding.ext fun _ => rfl
    right_inv := fun _ => Subtype.ext (RelEmbedding.ext fun _ => rfl) }

/-- Count pairs of an embedding and a missed vertex in two orders. -/
lemma kelly [Finite U] [Fintype V] (F : U → U → Prop) (A : V → V → Prop) :
    ∑ v, Nat.card (F ↪r deleteVertex A v) =
      Nat.card (F ↪r A) * (Nat.card V - Nat.card U) := by
  classical
  let := Fintype.ofFinite (F ↪r A)
  have cards (f : F ↪r A) : Nat.card {v : V // v ∉ Set.range f} =
      Nat.card V - Nat.card U := by
    change (Set.range f)ᶜ.ncard = _
    rw [Set.ncard_compl, Set.ncard_range_of_injective f.injective]
  let e : (Σ v : V, {f : F ↪r A // ∀ u, f u ≠ v}) ≃
      (Σ f : F ↪r A, {v : V // v ∉ Set.range f}) :=
    { toFun := fun ⟨v, f, h⟩ => ⟨f, v, fun ⟨u, hu⟩ => h u hu⟩
      invFun := fun ⟨f, v, h⟩ => ⟨v, f, fun u hu => h ⟨u, hu⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h := Nat.card_congr e
  rw [Nat.card_sigma, Nat.card_sigma] at h
  refine Eq.trans (Finset.sum_congr rfl (fun v _ => count_sub F A (fun w => w ≠ v))) ?_
  rw [h]
  simp_rw [cards]
  rw [Finset.sum_const, smul_eq_mul, Finset.card_univ, ← Nat.card_eq_fintype_card]

/-- If the test does not fit strictly inside the host, a connected test
cannot embed in a host with a nonconstant edge-invariant predicate. -/
lemma too_large [Finite V] (hA : ¬ Connected A) (hF : Connected F)
    (h : Nat.card V ≤ Nat.card U) : Nat.card (F ↪r A) = 0 := by
  have : IsEmpty (F ↪r A) := by
    constructor
    intro e
    have onto := ((Nat.bijective_iff_injective_and_card e).mpr
      ⟨e.injective, (Nat.card_le_card_of_injective e e.injective).antisymm h⟩).2
    apply hA
    refine ⟨hF.1.map e, ?_⟩
    intro p hp x y
    obtain ⟨u, rfl⟩ := onto x
    obtain ⟨v, rfl⟩ := onto y
    exact hF.2 (fun i => p (e i)) (fun i j hij => hp _ _ (e.map_rel_iff.mpr hij)) u v
  exact Nat.card_of_isEmpty

def Agree (A : V → V → Prop) (B : W → W → Prop) : Prop :=
  ∀ (U : Type) [Finite U] (F : U → U → Prop), Connected F →
    Nat.card (F ↪r A) = Nat.card (F ↪r B)

lemma agree_deck {n : ℕ} {A B : Fin n → Fin n → Prop} (hd : HaveSameDeck A B)
    (ha : ¬ Connected A) (hb : ¬ Connected B) : Agree A B := by
  intro U _ F hF
  by_cases h : Nat.card U < Nat.card (Fin n)
  · obtain ⟨σ, hσ⟩ := hd
    have eq : ∑ v, Nat.card (F ↪r deleteVertex A v) =
        ∑ v, Nat.card (F ↪r deleteVertex B v) := by
      apply Fintype.sum_equiv σ
      intro v
      obtain ⟨e, he⟩ := hσ v
      exact count_iso F (A:=deleteVertex A v) (B:=deleteVertex B (σ v))
        { toEquiv := e, map_rel_iff' := fun {x y} => (he x y).symm }
    rw [kelly, kelly] at eq
    exact Nat.eq_of_mul_eq_mul_right (Nat.sub_pos_of_lt h) eq
  · rw [too_large ha hF (le_of_not_gt h), too_large hb hF (le_of_not_gt h)]

/-- A test is maximal if no larger connected relation embeds. -/
def MaxTest (A : V → V → Prop) (k : ℕ) : Prop :=
  ∀ (T : Type) [Finite T] (D : T → T → Prop), Connected D →
    (D ↪r A) → Nat.card T ≤ k

lemma Agree.embeds [Finite U] [Finite V] (agree : Agree A B) (conn : Connected F)
    (e : F ↪r A) : Nonempty (F ↪r B) := by
  have h : 0 < Nat.card (F ↪r A) := Nat.card_pos_iff.mpr ⟨⟨e⟩, inferInstance⟩
  rw [agree U F conn] at h
  exact (Nat.card_pos_iff.mp h).1

lemma largest [Finite V] (a : V) : ∃ (X : Type) (_ : Finite X) (C : X → X → Prop),
    Connected C ∧ Nonempty (C ↪r A) ∧ MaxTest A (Nat.card X) := by
  let S := {k : ℕ | ∃ (T : Type) (_ : Finite T) (D : T → T → Prop),
    Connected D ∧ Nonempty (D ↪r A) ∧ Nat.card T = k}
  have hs : S.Nonempty := by
    let D : Unit → Unit → Prop := fun _ _ => A a a
    have hc : Connected D :=
      ⟨inferInstance, fun p _ x y => by rw [Subsingleton.elim x y]⟩
    let e : D ↪r A := ⟨⟨fun _ => a, fun _ _ _ => Subsingleton.elim _ _⟩, Iff.rfl⟩
    exact ⟨_, Unit, inferInstance, D, hc, ⟨e⟩, rfl⟩
  have bound : BddAbove S := by
    refine ⟨Nat.card V, ?_⟩
    rintro _ ⟨T, _, D, _, ⟨e⟩, rfl⟩
    exact Nat.card_le_card_of_injective e e.injective
  obtain ⟨X, fin, C, hc, he, hcard⟩ := Nat.sSup_mem hs bound
  refine ⟨X, fin, C, hc, he, ?_⟩
  intro T ft D hd e
  rw [hcard]
  exact le_csSup bound ⟨T, ft, D, hd, ⟨e⟩, rfl⟩

def Closed (e : C ↪r A) : Prop :=
  ∀ v w, A v w → (v ∈ Set.range e ↔ w ∈ Set.range e)

lemma no_cross [Finite X] (hc : Connected C) (mx : MaxTest A (Nat.card X))
    (e : C ↪r A) (x : X) (y : V) (hy : y ∉ Set.range e) :
    ¬ A (e x) y ∧ ¬ A y (e x) := by
  suffices h : A (e x) y ∨ A y (e x) → False from
    ⟨fun t => h (.inl t), fun t => h (.inr t)⟩
  intro edge
  let f : Option X → V := fun u => Option.elim u y e
  have inj : Function.Injective f := by
    rintro (_ | u) (_ | v) h
    · rfl
    · exact (hy ⟨v, h.symm⟩).elim
    · exact (hy ⟨u, h⟩).elim
    · exact congrArg some (e.injective h)
  let D := fun u v : Option X => A (f u) (f v)
  have cd : Connected D := by
    refine ⟨⟨none⟩, ?_⟩
    intro p hp
    have key (i : Option X) : p i ↔ p (some x) := by
      cases i with
      | none =>
        rcases edge with edge | edge
        · exact (hp (some x) none edge).symm
        · exact hp none (some x) edge
      | some j =>
        exact hc.2 (fun z => p (some z))
          (fun u v h => hp (some u) (some v) (e.map_rel_iff.mpr h)) j x
    exact fun i j => (key i).trans (key j).symm
  have h := mx (Option X) D cd ⟨⟨f, inj⟩, Iff.rfl⟩
  simp at h

lemma closed_max [Finite X] (hc : Connected C) (mx : MaxTest A (Nat.card X))
    (e : C ↪r A) : Closed e := by
  intro v w hvw
  constructor
  · rintro ⟨x, rfl⟩
    exact by_contradiction fun h => (no_cross hc mx e x w h).1 hvw
  · rintro ⟨x, rfl⟩
    exact by_contradiction fun h => (no_cross hc mx e x v h).2 hvw

abbrev Rest (e : C ↪r A) := {v : V // v ∉ Set.range e}

abbrev remainder (e : C ↪r A) : Rest e → Rest e → Prop :=
  Subrel A (fun v => v ∉ Set.range e)

/-- Connected tests land wholly inside a closed copy or wholly outside it. -/
lemma split_count [Finite U] [Finite V] [Finite X] (hF : Connected F)
    (e : C ↪r A) (cl : Closed e) :
    Nat.card (F ↪r A) = Nat.card (F ↪r C) + Nat.card (F ↪r remainder e) := by
  classical
  let P := fun f : F ↪r A => ∀ u, f u ∈ Set.range e
  let Q := fun f : F ↪r A => ∀ u, f u ∉ Set.range e
  obtain ⟨u⟩ := hF.1
  have cover (f : F ↪r A) : P f ∨ Q f := by
    have hp := hF.2 (fun i => f i ∈ Set.range e)
      (fun i j hij => cl _ _ (f.map_rel_iff.mpr hij))
    by_cases h : f u ∈ Set.range e
    · exact Or.inl fun i => (hp u i).mp h
    · exact Or.inr fun i hi => h ((hp i u).mp hi)
  have disj : Disjoint P Q := fun _ h₁ h₂ f hf => h₂ f hf u (h₁ f hf u)
  let r := RelEmbedding.codRestrict (Set.range e) e (fun x => ⟨x, rfl⟩)
  have surj : Function.Surjective r := by
    rintro ⟨v, x, rfl⟩
    exact ⟨x, rfl⟩
  have front : Nat.card (F ↪r C) = Nat.card {f // P f} := by
    rw [count_iso F (RelIso.ofSurjective r surj), count_sub]
  have back : Nat.card (F ↪r remainder e) = Nat.card {f // Q f} :=
    count_sub F A (fun v => v ∉ Set.range e)
  rw [front, back, ← Nat.card_sum]
  exact Nat.card_congr ((Equiv.subtypeUnivEquiv cover).symm.trans (subtypeOrEquiv P Q disj))

noncomputable def halves (e : C ↪r A) : X ⊕ Rest e ≃ V := by
  classical
  exact (Equiv.sumCongr (Equiv.ofInjective e e.injective) (Equiv.refl (Rest e))).trans
    (Equiv.sumCompl (fun v => v ∈ Set.range e))

lemma card_rest [Finite V] [Finite X] (e : C ↪r A) :
    Nat.card X + Nat.card (Rest e) = Nat.card V := by
  rw [← Nat.card_sum]
  exact Nat.card_congr (halves e)

lemma glue (e : C ↪r A) (g : C ↪r B) (ce : Closed e) (cg : Closed g)
    (r : Isomorphic (remainder e) (remainder g)) : Isomorphic A B := by
  obtain ⟨i, hi⟩ := r
  let j := Equiv.sumCongr (Equiv.refl X) i
  refine ⟨(halves e).symm.trans (j.trans (halves g)), ?_⟩
  intro v w
  obtain ⟨x, rfl⟩ := (halves e).surjective v
  obtain ⟨y, rfl⟩ := (halves e).surjective w
  simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
  cases x with
  | inl x =>
    cases y with
    | inl y =>
      change A (e x) (e y) ↔ B (g x) (g y)
      exact e.map_rel_iff.trans g.map_rel_iff.symm
    | inr y =>
      change A (e x) y.val ↔ B (g x) (i y).val
      exact ⟨fun h => (y.2 ((ce _ _ h).mp ⟨x, rfl⟩)).elim,
        fun h => ((i y).2 ((cg _ _ h).mp ⟨x, rfl⟩)).elim⟩
  | inr x =>
    cases y with
    | inl y =>
      change A x.val (e y) ↔ B (i x).val (g y)
      exact ⟨fun h => (x.2 ((ce _ _ h).mpr ⟨y, rfl⟩)).elim,
        fun h => ((i x).2 ((cg _ _ h).mpr ⟨y, rfl⟩)).elim⟩
    | inr y => exact hi x y

/-- Equality of all connected test counts determines any finite relation. -/
lemma determine (n : ℕ) : ∀ {V W : Type} [Finite V] [Finite W]
    {A : V → V → Prop} {B : W → W → Prop},
    Nat.card V = n → Nat.card W = n → Agree A B → Isomorphic A B := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V W _ _ A B hv hw h
    cases isEmpty_or_nonempty V with
    | inl empty =>
      have : IsEmpty W := Finite.card_eq_zero_iff.mp
        (hw.trans (hv.symm.trans Nat.card_of_isEmpty))
      exact ⟨Equiv.equivOfIsEmpty _ _, fun v => isEmptyElim v⟩
    | inr non =>
      obtain ⟨a⟩ := non
      obtain ⟨X, fin, C, hc, ⟨e⟩, mx⟩ := largest (A:=A) a
      have rev : Agree B A := fun T _ D d => (h T D d).symm
      have mx' : MaxTest B (Nat.card X) := by
        intro T _ D d f
        obtain ⟨f'⟩ := rev.embeds d f
        exact mx _ D d f'
      obtain ⟨g⟩ := h.embeds hc e
      have ce := closed_max hc mx e
      have cg := closed_max hc mx' g
      apply glue e g ce cg
      have cv := (card_rest e).trans hv
      have cw := (card_rest g).trans hw
      have pos : 0 < Nat.card X := Nat.card_pos_iff.mpr ⟨hc.1, fin⟩
      refine ih (Nat.card (Rest e)) (by omega) rfl (by omega) ?_
      intro U _ F hF
      have eq := h U F hF
      rw [split_count hF e ce, split_count hF g cg] at eq
      exact Nat.add_left_cancel eq

lemma cut (h : ∃ S : Set V, S.Nonempty ∧ Sᶜ.Nonempty ∧
    ∀ u ∈ S, ∀ w ∉ S, ¬ A u w ∧ ¬ A w u) : ¬ Connected A := by
  obtain ⟨S, ⟨x, hx⟩, ⟨y, hy⟩, sep⟩ := h
  intro hc
  apply hy
  refine (hc.2 (fun z => z ∈ S) ?_ x y).mp hx
  intro u v huv
  exact ⟨fun hu => by_contradiction fun hv => (sep u hu v hv).1 huv,
    fun hv => by_contradiction fun hu => (sep v hv u hu).2 huv⟩

end DirectedKelly

open DirectedKelly in
theorem OMA.solution : OMA.R_mo_105613_R1_H2_R1.H1 := by
  intro n _ A B _ _ _ _ _ _ ha hb hd
  exact determine n (Nat.card_fin n) (Nat.card_fin n) (agree_deck hd (cut ha) (cut hb))
