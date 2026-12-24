import OMAStatements.S_wp_algebraically_closed

/-!
# Symmetry and the ordered obstruction to Podewski's conjecture

The symmetric case is the theorem of Krupiński, Tanović and Wagner,
*Around Podewski's conjecture* (arXiv:1201.5709, Section 2). In a minimal
field the generic type is the cofinite type; symmetry of its generic pairs
is commutation of the two cofinite quantifiers on definable relations.

The bridge below works directly on the field, without passing to a monster
model. A cofinite fiber is detected by two additive translates. An
asymmetric relation then yields a definable strict order with cofinite upper
cones. Such an order makes the field countable. The two steps are the
symmetric-field theorem and exclusion of the resulting ordered case.
-/

namespace OMA.R_wp_algebraically_closed_R1

open FirstOrder FirstOrder.Language Filter
open OMA.S_wp_algebraically_closed (IsMinimalField)

/-- The symmetric case: cofinite quantifiers commute on definable relations. -/
def H1 : Prop := ∀ (K : Type) [Field K] [Ring.CompatibleRing K] [CharZero K] [Infinite K],
  IsMinimalField K →
  (∀ r : K → K → Prop, (Set.univ : Set K).Definable₂ ring {p | r p.1 p.2} →
    ((∀ᶠ x in cofinite, ∀ᶠ y in cofinite, r x y) ↔
    (∀ᶠ y in cofinite, ∀ᶠ x in cofinite, r x y))) → IsAlgClosed K

/-- The ordered case: a countable minimal field has no definable strict order
with cofinite strict upper cones. This is a model-theoretic order, not a field order. -/
def H2 : Prop := ∀ (K : Type) [Field K] [Ring.CompatibleRing K] [CharZero K] [Infinite K],
  Countable K → IsMinimalField K →
  ∀ r : K → K → Prop, (Set.univ : Set K).Definable₂ ring {p | r p.1 p.2} →
    (∀ x, ¬ r x x) → (∀ ⦃x y z⦄, r x y → r y z → r x z) →
    (∀ x, ∀ᶠ y in cofinite, r x y) → False

section Definability

variable {K : Type} [Field K] [Ring.CompatibleRing K] {ι : Type}

lemma def_proj (i : ι) : (Set.univ : Set K).DefinableFun ring (fun v : ι → K => v i) :=
  Set.DefinableFun.proj ring

lemma un_pullback {s : Set K} (hs : (Set.univ : Set K).Definable₁ ring s)
    {f : (ι → K) → K} (hf : (Set.univ : Set K).DefinableFun ring f) :
    (Set.univ : Set K).Definable ring {v | f v ∈ s} := by
  exact hs.preimage_map (F := fun v (_ : Fin 1) => f v) (fun _ => hf)

lemma bin_pullback {r : K → K → Prop} (hr : (Set.univ : Set K).Definable₂ ring {p | r p.1 p.2})
    {f g : (ι → K) → K} (hf : (Set.univ : Set K).DefinableFun ring f)
    (hg : (Set.univ : Set K).DefinableFun ring g) :
    (Set.univ : Set K).Definable ring {v | r (f v) (g v)} := by
  have hm : (Set.univ : Set K).DefinableMap ring (fun v => ![f v, g v]) := by
    intro i
    fin_cases i
    · exact hf
    · exact hg
  exact hr.preimage_map hm

lemma def_flip {r : K → K → Prop} (hr : (Set.univ : Set K).Definable₂ ring {p | r p.1 p.2}) :
    (Set.univ : Set K).Definable₂ ring {p | r p.2 p.1} := by
  exact bin_pullback hr (def_proj (1 : Fin 2)) (def_proj 0)

lemma def_row {r : K → K → Prop} (hr : (Set.univ : Set K).Definable₂ ring {p | r p.1 p.2})
    (x : K) : (Set.univ : Set K).Definable₁ ring {y | r x y} := by
  exact bin_pullback hr (FirstOrder.Language.definableFun_const ring (Fin 1) (Set.mem_univ x))
    (def_proj (0 : Fin 1))

lemma def_all_scalar {P : (ι → K) → K → Prop}
    (h : (Set.univ : Set K).Definable ring
      {v : ι ⊕ Unit → K | P (v ∘ Sum.inl) (v (Sum.inr ()))}) :
    (Set.univ : Set K).Definable ring {v | ∀ x, P v x} := by
  convert h.forall_of_finite using 1
  ext v
  simp only [Set.mem_ofPred_eq, Sum.elim_comp_inl, Sum.elim_inr]
  exact ⟨fun h u => h (u ()), fun h x => h (fun _ => x)⟩

lemma def_ex_scalar {P : (ι → K) → K → Prop}
    (h : (Set.univ : Set K).Definable ring
      {v : ι ⊕ Unit → K | P (v ∘ Sum.inl) (v (Sum.inr ()))}) :
    (Set.univ : Set K).Definable ring {v | ∃ x, P v x} := by
  convert h.exists_of_finite using 1
  ext v
  simp only [Set.mem_ofPred_eq, Sum.elim_comp_inl, Sum.elim_inr]
  exact ⟨fun ⟨x, hx⟩ => ⟨fun _ => x, hx⟩, fun ⟨u, hu⟩ => ⟨u (), hu⟩⟩

lemma def_coord_sub (i j : ι) :
    (Set.univ : Set K).DefinableFun ring (fun v : ι → K => v i - v j) := by
  convert ((Term.var i + -(Term.var j) : ring.Term ι).definableFun_realize (M := K)).of_empty using 1
  funext v
  simp only [Ring.realize_add, Ring.realize_neg, Term.realize_var, sub_eq_add_neg]

variable [Infinite K]

lemma cofinite_iff_two_translates (hm : IsMinimalField K) {s : Set K}
    (hs : (Set.univ : Set K).Definable₁ ring s) :
    sᶜ.Finite ↔ ∃ a : K, ∀ t, t ∈ s ∨ t - a ∈ s := by
  classical
  constructor
  · intro h
    have hd := (h.prod h).image (fun p : K × K => p.1 - p.2)
    obtain ⟨a, ha⟩ := (Set.infinite_univ.sdiff hd).nonempty
    refine ⟨a, fun t => ?_⟩
    by_contra! ht
    exact ha.2 ⟨(t, t - a), ⟨ht.1, ht.2⟩, by dsimp; abel⟩
  · rintro ⟨a, ha⟩
    rcases hm s hs with hf | hf
    · have hi : Function.Injective (fun t : K => t - a) := by
        intro x y h
        simpa only [sub_add_cancel] using congrArg (· + a) h
      have hp := hf.preimage hi.injOn
      exact (Set.infinite_univ ((hf.union hp).subset (fun t _ => ha t))).elim
    · exact hf

lemma def_cofinite_rows (hm : IsMinimalField K) {r : K → K → Prop}
    (hr : (Set.univ : Set K).Definable₂ ring {p | r p.1 p.2}) :
    (Set.univ : Set K).Definable₁ ring {x | ∀ᶠ y in cofinite, r x y} := by
  change (Set.univ : Set K).Definable ring {v : Fin 1 → K | ∀ᶠ y in cofinite, r (v 0) y}
  let i : (Fin 1 ⊕ Unit) ⊕ Unit := .inl (.inl 0)
  let j : (Fin 1 ⊕ Unit) ⊕ Unit := .inl (.inr ())
  let k : (Fin 1 ⊕ Unit) ⊕ Unit := .inr ()
  have hd : (Set.univ : Set K).Definable ring {v | r (v i) (v k) ∨ r (v i) (v k - v j)} :=
    (bin_pullback hr (def_proj i) (def_proj k)).union
      (bin_pullback hr (def_proj i) (def_coord_sub k j))
  have ha : (Set.univ : Set K).Definable ring
      {v : Fin 1 ⊕ Unit → K | ∀ t, r (v (.inl 0)) t ∨ r (v (.inl 0)) (t - v (.inr ()))} :=
    def_all_scalar (P := fun (v : Fin 1 ⊕ Unit → K) t =>
      r (v (.inl 0)) t ∨ r (v (.inl 0)) (t - v (.inr ()))) hd
  have he : (Set.univ : Set K).Definable ring
      {v : Fin 1 → K | ∃ a, ∀ t, r (v 0) t ∨ r (v 0) (t - a)} :=
    def_ex_scalar (P := fun v a => ∀ t, r (v 0) t ∨ r (v 0) (t - a)) ha
  convert he using 1
  ext v
  exact eventually_cofinite.trans (cofinite_iff_two_translates hm (def_row hr (v 0)))

/-- Trim the relation to a cofinite domain on which every row is cofinite and
all columns are finite. Nesting of rows then makes it transitive. -/
lemma order_of_asymmetric (hm : IsMinimalField K) {r : K → K → Prop}
    (hr : (Set.univ : Set K).Definable₂ ring {p | r p.1 p.2})
    (hrow : ∀ᶠ x in cofinite, ∀ᶠ y in cofinite, r x y)
    (hcol : ¬ ∀ᶠ y in cofinite, ∀ᶠ x in cofinite, r x y) :
    ∃ q : K → K → Prop, (Set.univ : Set K).Definable₂ ring {p | q p.1 p.2} ∧
      (∀ x, ¬ q x x) ∧ (∀ ⦃x y z⦄, q x y → q y z → q x z) ∧ (∀ x, ∀ᶠ y in cofinite, q x y) := by
  classical
  let A : Set K := {x | ∀ᶠ y in cofinite, r x y}
  let B : Set K := {y | ∀ᶠ x in cofinite, r x y}
  let C := A \ B
  have hflip : (Set.univ : Set K).Definable₂ ring {p | r p.2 p.1} := def_flip hr
  have hBd : (Set.univ : Set K).Definable₁ ring B := def_cofinite_rows hm hflip
  have hCd : (Set.univ : Set K).Definable₁ ring C :=
    (def_cofinite_rows hm hr).inter hBd.compl
  have hB : B.Finite := (hm B hBd).resolve_right hcol
  have hC : ∀ᶠ x in cofinite, x ∈ C := hrow.and hB.eventually_cofinite_notMem
  have hc (y : K) (hy : y ∈ C) : {x | r x y}.Finite :=
    (hm {x | r x y} (def_row (r := fun x y => r y x) hflip y)).resolve_right hy.2
  let a : K → K → Prop := fun x y => x ∈ C ∧ y ∈ C ∧ r x y ∧ ¬ r y x
  have had : (Set.univ : Set K).Definable₂ ring {p | a p.1 p.2} :=
    (un_pullback hCd (def_proj (0 : Fin 2))).inter ((un_pullback hCd (def_proj (1 : Fin 2))).inter
      (hr.inter hflip.compl))
  have harow (x : K) (hx : x ∈ C) : ∀ᶠ y in cofinite, a x y := by
    filter_upwards [hC, hx.1, (hc x hx).eventually_cofinite_notMem] with y hy hxy hyx
    exact ⟨hx, hy, hxy, hyx⟩
  have hacol (y : K) : {x | a x y}.Finite := by
    by_cases hy : y ∈ C
    · exact (hc y hy).subset (fun _ h => h.2.2.1)
    · exact Set.finite_empty.subset (fun _ h => (hy h.2.1).elim)
  let q : K → K → Prop := fun x y => a x y ∧ ∀ t, a y t → a x t
  have hqd : (Set.univ : Set K).Definable₂ ring {p | q p.1 p.2} := by
    have h₁ : (Set.univ : Set K).Definable ring
        {v : Fin 2 ⊕ Unit → K | a (v (.inl 1)) (v (.inr ()))} :=
      bin_pullback had (def_proj (.inl 1 : Fin 2 ⊕ Unit)) (def_proj (.inr () : Fin 2 ⊕ Unit))
    have h₂ : (Set.univ : Set K).Definable ring
        {v : Fin 2 ⊕ Unit → K | a (v (.inl 0)) (v (.inr ()))} :=
      bin_pullback had (def_proj (.inl 0 : Fin 2 ⊕ Unit)) (def_proj (.inr () : Fin 2 ⊕ Unit))
    have h := def_all_scalar (P := fun (v : Fin 2 → K) t => a (v 1) t → a (v 0) t)
      (by simpa only [Function.comp_apply, Set.compl_ofPred, Set.ofPred_or, imp_iff_not_or]
          using h₁.compl.union h₂)
    exact had.inter h
  have hqrow (x : K) (hx : x ∈ C) : ∀ᶠ y in cofinite, q x y := by
    have hT : {t | ¬ a x t}.Finite := eventually_cofinite.mp (harow x hx)
    have hU := hT.biUnion (fun t _ => hacol t)
    filter_upwards [harow x hx, hU.eventually_cofinite_notMem] with y hy hny
    refine ⟨hy, fun t hyt => ?_⟩
    by_contra ht
    exact hny (Set.mem_iUnion₂.mpr ⟨t, ht, hyt⟩)
  -- Put each point of the finite exceptional set below all of C.
  refine ⟨fun x y => y ∈ C ∧ (x ∉ C ∨ q x y), ?_, ?_, ?_, ?_⟩
  · exact (un_pullback hCd (def_proj (1 : Fin 2))).inter
      ((un_pullback hCd (def_proj (0 : Fin 2))).compl.union hqd)
  · rintro x ⟨hx, hnx | h⟩
    · exact hnx hx
    · exact h.1.2.2.2 h.1.2.2.1
  · rintro x y z ⟨hy, hnx | hxy⟩ ⟨hz, hny | hyz⟩
    · exact (hny hy).elim
    · exact ⟨hz, Or.inl hnx⟩
    · exact (hny hy).elim
    · exact ⟨hz, Or.inr ⟨hxy.2 z hyz.1, fun t ht => hxy.2 t (hyz.2 t ht)⟩⟩
  · intro x
    by_cases hx : x ∈ C
    · exact hC.and ((hqrow x hx).mono fun _ h => Or.inr h)
    · exact hC.mono fun _ h => ⟨h, Or.inl hx⟩

end Definability

/-- An increasing sequence meets every upper cone. Its finite strict lower
cones therefore cover the underlying type. -/
lemma countable_of_cofinite_order {α : Type} [Infinite α] [Nonempty α] {r : α → α → Prop}
    (hi : ∀ x, ¬ r x x) (ht : ∀ ⦃x y z⦄, r x y → r y z → r x z)
    (hc : ∀ x, ∀ᶠ y in cofinite, r x y) : Countable α := by
  classical
  choose f hf using fun x => (hc x).exists
  let u : ℕ → α := Nat.rec (Classical.choice inferInstance) (fun _ x => f x)
  have hu {m n : ℕ} (h : m < n) : r (u m) (u n) := by
    induction n with
    | zero => omega
    | succ n ih =>
      rcases Nat.lt_succ_iff_lt_or_eq.mp h with h | rfl
      · exact ht (ih h) (hf (u n))
      · exact hf (u m)
  have hinj : Function.Injective u := by
    intro m n h
    rcases lt_trichotomy m n with hm | he | hn
    · exact (hi _ (h ▸ hu hm)).elim
    · exact he
    · exact (hi _ (h ▸ hu hn)).elim
  have hfin (n : ℕ) : {x | r x (u n)}.Finite :=
    (eventually_cofinite.mp (hc (u n))).subset fun x hx h => hi x (ht hx h)
  have hcover : (Set.univ : Set α) = ⋃ n, {x | r x (u n)} := by
    symm
    apply Set.eq_univ_iff_forall.mpr
    intro x
    by_contra! h
    apply (Set.infinite_range_of_injective hinj)
    apply (eventually_cofinite.mp (hc x)).subset
    rintro _ ⟨n, rfl⟩ hr
    exact h (Set.mem_iUnion.mpr ⟨n, hr⟩)
  rw [← Set.countable_univ_iff, hcover]
  exact Set.countable_iUnion fun n => (hfin n).countable

theorem main : H1 → H2 → type_of% @OMA.S_wp_algebraically_closed.main := by
  intro hsym horder K _ _ _ _ hm
  have no_asym {r : K → K → Prop} (hr : (Set.univ : Set K).Definable₂ ring {p | r p.1 p.2})
      (hp : ∀ᶠ x in cofinite, ∀ᶠ y in cofinite, r x y)
      (hn : ¬ ∀ᶠ y in cofinite, ∀ᶠ x in cofinite, r x y) : False := by
    obtain ⟨q, hd, hi, ht, hc⟩ := order_of_asymmetric hm hr hp hn
    exact horder K (countable_of_cofinite_order hi ht hc) hm q hd hi ht hc
  refine hsym K hm fun r hr => ⟨?_, ?_⟩
  · intro hp
    by_contra hn
    exact no_asym hr hp hn
  · intro hp
    by_contra hn
    exact no_asym (def_flip hr) hp hn

end OMA.R_wp_algebraically_closed_R1
