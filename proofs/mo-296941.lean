import OMAStatements.S_mo_296941

open OMA.S_mo_296941 Polynomial Filter
open scoped Classical

namespace NumberTest

variable {n : ℕ}

theorem away (q : A[X]) (hq : q ≠ 0) : ∀ᶠ x in cofinite, q.eval x ≠ 0 := by
  refine eventually_cofinite.mpr (q.roots.toFinset.finite_toSet.subset ?_)
  intro x hx
  exact Multiset.mem_toFinset.mpr ((mem_roots hq).mpr (not_not.mp hx))

theorem regular (r : R) :
    ∀ᶠ x in cofinite, r.denom.eval₂ (RingHom.id A) x ≠ 0 := by
  simpa using away r.denom (RatFunc.denom_ne_zero r)

theorem agree (r : R) : ∀ᶠ x in cofinite, atPoint x r = 0 ↔ r = 0 := by
  by_cases h : r = 0
  · simp [h, atPoint]
  filter_upwards [regular r, away r.num (RatFunc.num_ne_zero h)] with x hd hn
  simp [atPoint, RatFunc.eval, h, show r.denom.eval x ≠ 0 by simpa using hd, hn]

theorem specialize (r : R) (q : A[X][X]) :
    ∀ᶠ x in cofinite, atPoint x ((q.map (algebraMap A[X] R)).eval r) =
      (q.map (evalRingHom x)).eval (atPoint x r) := by
  induction q using Polynomial.induction_on with
  | C a => simp [atPoint]
  | add q s iq is =>
    filter_upwards [iq, is, regular ((q.map (algebraMap A[X] R)).eval r),
      regular ((s.map (algebraMap A[X] R)).eval r)] with x hq hs hr ht
    simp only [Polynomial.map_add, eval_add]
    unfold atPoint at *
    rw [RatFunc.eval_add _ _ hr ht, hq, hs]
  | monomial n a ih =>
    rw [pow_succ, ← mul_assoc]
    filter_upwards [ih, regular r,
      regular (((C a * X ^ n).map (algebraMap A[X] R)).eval r)] with x h hr hs
    simp only [Polynomial.map_mul, Polynomial.map_X, eval_mul, eval_X] at h hs ⊢
    unfold atPoint at *
    rw [RatFunc.eval_mul _ _ hs hr, h]

theorem stable (p : Data n) (i : Fin n) :
    ∀ᶠ x in cofinite, fiber p x i = 0 ↔ gen p i = 0 := by
  by_cases h : poly p i = 0
  · simp [fiber, gen, h]
  have hg : gen p i ≠ 0 :=
    (Polynomial.map_ne_zero_iff (RatFunc.algebraMap_injective A)).mpr h
  filter_upwards [away _ (leadingCoeff_ne_zero.mpr h)] with x hx
  refine iff_of_false (fun he => hx ?_) hg
  have hc := congrArg (fun q : A[X] => q.coeff (poly p i).natDegree) he
  simp only [fiber, coeff_map, coeff_zero] at hc
  exact hc

theorem finite_bad (p : Data n) : ∃ E, Valid p E := by
  have h : ∀ᶠ x in cofinite, (∀ i, fiber p x i = 0 ↔ gen p i = 0) ∧
      ∀ r ∈ zeros (gen p), ∀ i, (fiber p x i).eval (atPoint x r) = 0 ↔
        (gen p i).eval r = 0 := by
    refine (eventually_all.mpr (stable p)).and ((eventually_all_finset _).mpr ?_)
    intro r _
    apply eventually_all.mpr
    intro i
    filter_upwards [specialize r (poly p i), agree ((gen p i).eval r)] with x he ha
    exact (congrArg (· = 0) he.symm).to_iff.trans ha
  have hf := eventually_cofinite.mp h
  refine ⟨hf.toFinset, fun x hx => Classical.byContradiction fun hn => ?_⟩
  exact hx (hf.mem_toFinset.mpr hn)

theorem root {F : Type} [Field F] {q : Fin n → F[X]} {i : Fin n} {y : F}
    (hi : q i ≠ 0) (hy : (q i).eval y = 0) : y ∈ zeros q :=
  Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Multiset.mem_toFinset.mpr
    ((mem_roots hi).mpr hy)⟩

theorem plain {F : Type} [Field F] (q : Fin n → F[X]) (y : F) (hy : y ∉ zeros q) :
    (fun i => (q i).eval y = 0) = (fun i => q i = 0) := by
  ext i
  constructor
  · intro h
    exact Classical.byContradiction fun he => hy (root he h)
  · intro he
    simp [he]

theorem checkFiber (K : FieldIn) (q : Fin n → A[X]) (b : (Fin n → Prop) → Prop) :
    test q (· ∈ K) b ↔ ∃ y ∈ K, b (fun i => (q i).eval y = 0) := by
  constructor
  · rintro (hb | ⟨y, _, hy, hb⟩)
    · have h : (Set.range (fun j : ℕ => (j : A))).Infinite :=
        Set.infinite_range_of_injective Nat.cast_injective
      obtain ⟨_, ⟨j, rfl⟩, hj⟩ := h.exists_notMem_finset (zeros q)
      exact ⟨_, K.natCast_mem j, (plain q _ hj).symm ▸ hb⟩
    · exact ⟨y, hy, hb⟩
  · rintro ⟨y, hy, hb⟩
    by_cases hz : y ∈ zeros q
    · exact .inr ⟨y, hz, hy, hb⟩
    · rw [plain q y hz] at hb
      exact .inl hb

theorem eval_closed {K : FieldIn} {x : A} (hx : x ∈ K) (q : A[X])
    (h : ∀ a ∈ listedCoeffs q, a ∈ K) : q.eval x ∈ K := by
  rw [eval_eq_sum_range]
  exact K.sum_mem fun i hi => K.mul_mem (h _ (Finset.mem_image_of_mem _ hi)) (pow_mem hx i)

theorem at_closed {K : FieldIn} {x : A} {r : R} (hx : x ∈ K) (hr : overField K r) :
    atPoint x r ∈ K := by
  simp only [atPoint, RatFunc.eval, eval₂_id]
  exact K.div_mem (eval_closed hx r.num (fun a h => hr a (Finset.mem_union_left _ h)))
    (eval_closed hx r.denom (fun a h => hr a (Finset.mem_union_right _ h)))

theorem iff_counter {p : Data n} (hh : Hilbert p) {E : Finset A} (he : Valid p E)
    (b : (Fin n → Prop) → Prop) (K : FieldIn) (hk : FiniteDimensional ℚ K) :
    counter p E b K ↔ ∀ x ∈ K, ∃ y ∈ K, b (fun i => (fiber p x i).eval y = 0) := by
  constructor
  · rintro ⟨hg, hs⟩ x hx
    apply (checkFiber K _ _).mp
    by_cases h : x ∈ E
    · exact hs x h hx
    obtain ⟨hz, hr⟩ := he x h
    rcases hg with hb | ⟨r, hrg, hK, hb⟩
    · left
      rwa [show (fun i => fiber p x i = 0) = (fun i => gen p i = 0) from
        funext fun i => propext (hz i)]
    · apply (checkFiber K _ _).mpr
      refine ⟨_, at_closed hx hK, ?_⟩
      rwa [show (fun i => (fiber p x i).eval (atPoint x r) = 0) =
        (fun i => (gen p i).eval r = 0) from funext fun i => propext (hr r hrg i)]
  · intro h
    refine ⟨?_, fun x _ hx => (checkFiber K _ _).mpr (h x hx)⟩
    obtain ⟨x, hx, hxe, lift⟩ := hh K hk E
    obtain ⟨y, hy, hb⟩ := h x hx
    obtain ⟨hz, hr⟩ := he x hxe
    by_cases hit : ∃ i, gen p i ≠ 0 ∧ (fiber p x i).eval y = 0
    · obtain ⟨i, hi, him⟩ := hit
      obtain ⟨r, hK, hzero, rfl⟩ := lift i hi y hy him
      have hrg : r ∈ zeros (gen p) := root hi hzero
      refine Or.inr ⟨r, hrg, hK, ?_⟩
      rwa [← show (fun j => (fiber p x j).eval (atPoint x r) = 0) =
        (fun j => (gen p j).eval r = 0) from funext fun j => propext (hr r hrg j)]
    · left
      have heq : (fun i => (fiber p x i).eval y = 0) = (fun i => gen p i = 0) := by
        ext i
        constructor
        · exact fun hz => Classical.byContradiction fun hi => hit ⟨i, hi, hz⟩
        · intro hi
          simp [(hz i).mpr hi]
      rwa [← heq]

theorem descend (p : Data n) (E : Finset A) (b : (Fin n → Prop) → Prop)
    (K : FieldIn) (hk : counter p E b K) :
    ∃ C ∈ (pool p E).powerset, counter p E b (IntermediateField.adjoin ℚ (C : Set A)) := by
  let S := (pool p E).filter (· ∈ K)
  let L := IntermediateField.adjoin ℚ (S : Set A)
  have sub : L ≤ K := IntermediateField.adjoin_le_iff.mpr fun _ h => (Finset.mem_filter.mp h).2
  have keep (x : A) (hx : x ∈ pool p E) (h : x ∈ K) : x ∈ L :=
    IntermediateField.subset_adjoin ℚ (S : Set A) (Finset.mem_filter.mpr ⟨hx, h⟩)
  refine ⟨S, Finset.mem_powerset.mpr (Finset.filter_subset _ _), ?_, ?_⟩
  · rcases hk.1 with h | ⟨r, hr, hK, hb⟩
    · exact .inl h
    · refine Or.inr ⟨r, hr, ?_, hb⟩
      intro a ha
      apply keep _ _ (hK a ha)
      exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨r, hr, ha⟩))
  · intro x hx hK
    rcases hk.2 x hx (sub hK) with h | ⟨y, hy, hyK, hb⟩
    · exact .inl h
    · refine Or.inr ⟨y, hy, keep y ?_ hyK, hb⟩
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨x, hx, hy⟩)

end NumberTest

open NumberTest

theorem OMA.solution : type_of% @OMA.S_mo_296941.main := by
  intro n p hh
  refine ⟨finite_bad p, ?_⟩
  intro E he b
  constructor
  · intro h C _ hc
    let K := IntermediateField.adjoin ℚ (C : Set A)
    have : Algebra.IsAlgebraic ℚ A := by
      have aux {a b : Algebra ℚ A} (h : @Algebra.IsAlgebraic ℚ A _ _ a) :
          @Algebra.IsAlgebraic ℚ A _ _ b := Subsingleton.elim a b ▸ h
      exact aux (AlgebraicClosure.isAlgebraic ℚ)
    have hk : FiniteDimensional ℚ K :=
      IntermediateField.finiteDimensional_adjoin (S := (C : Set A))
        fun a _ => (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) a).isIntegral
    obtain ⟨x, hx, hn⟩ := h K hk
    obtain ⟨y, hy, hb⟩ := (iff_counter hh he b K hk).mp hc x hx
    exact hn y hy hb
  · intro h K hk
    by_contra hn
    push Not at hn
    obtain ⟨C, hC, hc⟩ := descend p E b K ((iff_counter hh he b K hk).mpr hn)
    exact h C hC hc
