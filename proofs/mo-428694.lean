import OMAStatements.S_mo_428694

-- Adapted from the Apache-2.0 open batch PR #187088 by xor2k.

/-!
The counterexample is the closure of the graph of a Boolean marking on a
rectangular group. Multiplication ignores the marks on the two inputs and
returns the marked or unmarked graph point over the rectangular group product.
The graph is a proper dense minimal ideal.

A polynomial of degree `d ≥ 2` has constant projection to the coordinates of
modulus `d`. Its marked locus is therefore a finite union of clopen sets.
-/

open Filter Set Topology
open OMA.S_mo_428694

namespace PolytopologicalCounterexample

private abbrev Index := OnePoint ℕ
private abbrev GroupCoord := (k : ℕ) → ℕ → ZMod (k + 2)
private abbrev Rect := Index × GroupCoord × Index

private def firstOne (k n : ℕ) : Set (ℕ → ZMod (k + 2)) :=
  (fun v => v n) ⁻¹' {1} ∩ ⋂ m ∈ Finset.range n, (fun v => v m) ⁻¹' {0}

private lemma mem_firstOne {k n : ℕ} {v : ℕ → ZMod (k + 2)} :
    v ∈ firstOne k n ↔ v n = 1 ∧ ∀ m < n, v m = 0 := by
  simp [firstOne]

private lemma firstOne_clopen (k n : ℕ) : IsClopen (firstOne k n) :=
  ((isClopen_discrete _).preimage (continuous_apply n)).inter
    (isClopen_biInter_finset fun m _ => (isClopen_discrete _).preimage (continuous_apply m))

private lemma firstOne_unique (k : ℕ) (v : ℕ → ZMod (k + 2)) :
    ({n | v ∈ firstOne k n} : Set ℕ).Subsingleton := by
  let : Fact (1 < k + 2) := ⟨by omega⟩
  intro n hn m hm
  obtain ⟨hn₁, hn₀⟩ := mem_firstOne.mp hn
  obtain ⟨hm₁, hm₀⟩ := mem_firstOne.mp hm
  rcases lt_trichotomy n m with h | h | h
  · exact (one_ne_zero (hn₁.symm.trans (hm₀ n h))).elim
  · exact h
  · exact (one_ne_zero (hm₁.symm.trans (hn₀ m h))).elim

/-- At diagonal index `n`, mark group coordinates that start with `n` zeros
followed by a `1` in every factor with modulus at most `n + 2`. -/
private def marks (n : ℕ) : Set Rect :=
  {(n : Index)} ×ˢ ((⋂ k ∈ Finset.range (n + 1), (fun g : GroupCoord => g k) ⁻¹' firstOne k n)
    ×ˢ {(n : Index)})

private lemma mem_marks {b : Rect} {n : ℕ} :
    b ∈ marks n ↔ b.1 = (n : Index) ∧ (∀ k ≤ n, b.2.1 k ∈ firstOne k n) ∧
      b.2.2 = (n : Index) := by
  simp [marks]

private lemma index_clopen (n : ℕ) : IsClopen ({(n : Index)} : Set Index) := by
  refine ⟨isClosed_singleton, ?_⟩
  simpa only [image_singleton] using
    (OnePoint.isOpen_image_coe.mpr (isOpen_discrete ({n} : Set ℕ)))

private lemma marks_clopen (n : ℕ) : IsClopen (marks n) :=
  (index_clopen n).prod ((isClopen_biInter_finset fun k _ =>
    (firstOne_clopen k n).preimage (continuous_apply k)).prod (index_clopen n))

private noncomputable def tagged (b : Rect) : Rect × Bool :=
  (b, (⋃ n, marks n).boolIndicator b)

private abbrev Carrier := ↥(closure (range tagged))

private lemma continuous_base : Continuous (fun x : Carrier => x.val.1) :=
  continuous_fst.comp continuous_subtype_val

private noncomputable def graph (b : Rect) : Carrier :=
  ⟨tagged b, subset_closure (mem_range_self b)⟩

private abbrev base (x : Carrier) : Rect := x.val.1

@[simp] private lemma base_graph (b : Rect) : base (graph b) = b := rfl

private noncomputable instance : Semigroup Carrier where
  mul x y := graph ((base x).1, (base x).2.1 + (base y).2.1, (base y).2.2)
  mul_assoc x y z :=
    congrArg (fun g => graph ((base x).1, g, (base z).2.2))
      (add_assoc (base x).2.1 (base y).2.1 (base z).2.1)

@[simp] private lemma base_mul (x y : Carrier) :
    base (x * y) = ((base x).1, (base x).2.1 + (base y).2.1, (base y).2.2) := rfl

private lemma mul_mem_graph (x y : Carrier) : x * y ∈ range graph :=
  mem_range_self _

private instance : CompactSpace Carrier := isCompact_iff_compactSpace.mp isClosed_closure.isCompact

private instance : Nonempty Carrier := ⟨graph (OnePoint.infty, 0, OnePoint.infty)⟩

private lemma continuous_graph_of_finite_marks {Y : Type*} [TopologicalSpace Y]
    {f : Y → Rect} (hf : Continuous f) {s : Set ℕ} (hs : s.Finite)
    (h : ∀ x n, f x ∈ marks n → n ∈ s) : Continuous (fun x => graph (f x)) := by
  refine (hf.prodMk ?_).subtype_mk _
  change Continuous (f ⁻¹' (⋃ n, marks n)).boolIndicator
  rw [continuous_boolIndicator_iff_isClopen]
  have he : f ⁻¹' (⋃ n, marks n) = ⋃ n ∈ s, f ⁻¹' marks n := by
    ext x
    simp only [mem_preimage, mem_iUnion]
    exact ⟨fun ⟨n, hn⟩ => ⟨n, h x n hn, hn⟩, fun ⟨n, _, hn⟩ => ⟨n, hn⟩⟩
  rw [he]
  exact hs.isClopen_biUnion (fun n _ => (marks_clopen n).preimage hf)

private lemma finite_index_fiber (i : Index) : ({n : ℕ | i = (n : Index)} : Set ℕ).Finite :=
  Set.Subsingleton.finite (fun _ hn _ hm => OnePoint.coe_injective (hn.symm.trans hm))

/-- The factor of modulus `k + 2` kills the variable part of the group
coordinate of every word with `k + 2` occurrences of the variable. -/
private lemma nsmul_add_coord (k : ℕ) (g c : GroupCoord) :
    ((k + 2) • g + c) k = c k := by
  funext m
  change (k + 2) • g k m + c k m = c k m
  rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul, zero_add]

private lemma finite_marks_of_nsmul {Y : Type*} {f : Y → Rect} (k : ℕ)
    (g : Y → GroupCoord) (c : GroupCoord)
    (hf : ∀ x, (f x).2.1 = (k + 2) • g x + c) :
    ∃ s : Set ℕ, s.Finite ∧ ∀ x n, f x ∈ marks n → n ∈ s := by
  refine ⟨Iio k ∪ {n | c k ∈ firstOne k n},
    (finite_Iio k).union (firstOne_unique k (c k)).finite, ?_⟩
  intro x n hn
  by_cases h : n < k
  · exact Or.inl h
  · apply Or.inr
    have hc := (mem_marks.mp hn).2.1 k (Nat.le_of_not_gt h)
    rwa [hf x, nsmul_add_coord] at hc

private def leftIndex (a : Option Carrier) (x : Carrier) : Index :=
  a.elim (base x).1 (fun y => (base y).1)

private def rightIndex (a : Option Carrier) (x : Carrier) : Index :=
  a.elim (base x).2.2 (fun y => (base y).2.2)

private def weight (a : Option Carrier) : GroupCoord :=
  a.elim 0 (fun y => (base y).2.1)

private def lastCoeff (a : Option Carrier) : List (Option Carrier) → Option Carrier
  | [] => a
  | b :: bs => lastCoeff b bs

private def constCoord (a b : Option Carrier) (bs : List (Option Carrier)) : GroupCoord :=
  weight a + ((b :: bs).map weight).sum

private def polyBase (a b : Option Carrier) (bs : List (Option Carrier))
    (x : Carrier) : Rect :=
  (leftIndex a x, (bs.length + 1) • (base x).2.1 + constCoord a b bs,
    rightIndex (lastCoeff b bs) x)

private lemma base_mulOpts (a b : Option Carrier) (x : Carrier) :
    base (mulOptRight (mulOptLeft a x) b) =
      (leftIndex a x, (base x).2.1 + (weight a + weight b), rightIndex b x) := by
  cases a <;> cases b <;>
    simp [mulOptLeft, mulOptRight, leftIndex, rightIndex, weight, add_comm, add_left_comm]

private lemma base_polyMap (a b : Option Carrier) (bs : List (Option Carrier)) (x : Carrier) :
    base (polyMap a b bs x) = polyBase a b bs x := by
  induction bs generalizing a b with
  | nil => simpa [polyMap, polyBase, lastCoeff, constCoord] using base_mulOpts a b x
  | cons c cs ih =>
    rw [polyMap, ih]
    simp only [polyBase, constCoord, lastCoeff, leftIndex, weight, Option.elim_some,
      base_mulOpts, List.length_cons, List.map_cons, List.sum_cons]
    congr 2
    simp only [succ_nsmul]
    abel

private lemma continuous_polyBase (a b : Option Carrier) (bs : List (Option Carrier)) :
    Continuous (polyBase a b bs) := by
  have ha : Continuous (leftIndex a) := by
    cases a
    · exact continuous_base.fst
    · exact continuous_const
  have hb : Continuous (rightIndex (lastCoeff b bs)) := by
    cases lastCoeff b bs
    · exact continuous_base.snd.snd
    · exact continuous_const
  exact ha.prodMk (((continuous_base.snd.fst.nsmul _).add continuous_const).prodMk hb)

private lemma polyMap_mem_graph (a b : Option Carrier) (bs : List (Option Carrier))
    (x : Carrier) (h : ¬ (a = none ∧ b = none ∧ bs = [])) :
    polyMap a b bs x ∈ range graph := by
  induction bs generalizing a b with
  | nil =>
    cases a with
    | none =>
      cases b with
      | none => exact (h ⟨rfl, rfl, rfl⟩).elim
      | some b => exact mul_mem_graph x b
    | some a =>
      cases b with
      | none => exact mul_mem_graph a x
      | some b => exact mul_mem_graph (a * x) b
  | cons c cs ih => exact ih _ _ (by simp)

private lemma isPolytopological : IsPolytopologicalSemigroup Carrier := by
  intro a b bs
  by_cases h : a = none ∧ b = none ∧ bs = []
  · rcases h with ⟨rfl, rfl, rfl⟩
    exact continuous_id
  rw [show polyMap a b bs = fun x => graph (polyBase a b bs x) by
    funext x
    rw [← base_polyMap]
    obtain ⟨v, hv⟩ := polyMap_mem_graph a b bs x h
    rw [← hv, base_graph]]
  cases bs with
  | nil =>
    cases a with
    | none =>
      cases b with
      | none => exact (h ⟨rfl, rfl, rfl⟩).elim
      | some b =>
        apply continuous_graph_of_finite_marks (continuous_polyBase _ _ _)
          (finite_index_fiber (base b).2.2)
        intro x n hn
        exact (mem_marks.mp hn).2.2
    | some a =>
      apply continuous_graph_of_finite_marks (continuous_polyBase _ _ _)
        (finite_index_fiber (base a).1)
      intro x n hn
      exact (mem_marks.mp hn).1
  | cons c cs =>
    obtain ⟨s, hs, hm⟩ := finite_marks_of_nsmul (f := polyBase a b (c :: cs))
      cs.length (fun x => (base x).2.1) (constCoord a b (c :: cs)) (fun _ => rfl)
    exact continuous_graph_of_finite_marks (continuous_polyBase _ _ _) hs hm

private def spike (n : ℕ) : GroupCoord :=
  fun _ m => if m = n then 1 else 0

private def diagonal (n : ℕ) : Rect := ((n : Index), spike n, (n : Index))

private lemma tagged_diagonal (n : ℕ) : tagged (diagonal n) = (diagonal n, true) := by
  refine Prod.ext rfl ((mem_iff_boolIndicator _ _).mp ?_)
  refine mem_iUnion.mpr ⟨n, mem_marks.mpr ⟨rfl, ?_, rfl⟩⟩
  intro k _
  refine mem_firstOne.mpr ⟨by simp [diagonal, spike], ?_⟩
  intro m hm
  simp [diagonal, spike, hm.ne]

private lemma tagged_not_closed : ¬ IsClosed (range tagged) := by
  intro h
  let bInf : Rect := (OnePoint.infty, 0, OnePoint.infty)
  have hi : Tendsto (fun n : ℕ => (n : Index)) cofinite (𝓝 OnePoint.infty) := by
    simpa only [coclosedCompact_eq_cocompact, cocompact_eq_cofinite] using
      (OnePoint.tendsto_coe_infty (X := ℕ))
  have hg : Tendsto spike cofinite (𝓝 (0 : GroupCoord)) := by
    apply tendsto_pi_nhds.mpr
    intro k
    apply tendsto_pi_nhds.mpr
    intro m
    refine tendsto_const_nhds.congr' ?_
    have hne : ∀ᶠ n : ℕ in cofinite, m ≠ n := by
      simp [eventually_cofinite]
    filter_upwards [hne] with n hn
    simp [spike, hn]
  have hd : Tendsto diagonal cofinite (𝓝 bInf) := hi.prodMk_nhds (hg.prodMk_nhds hi)
  have ht : Tendsto (tagged ∘ diagonal) cofinite (𝓝 (bInf, true)) :=
    (hd.prodMk_nhds tendsto_const_nhds).congr' (Eventually.of_forall fun n =>
      (tagged_diagonal n).symm)
  have hl : (bInf, true) ∈ closure (range tagged) :=
    mem_closure_of_tendsto ht (Eventually.of_forall fun n => mem_range_self (diagonal n))
  rw [h.closure_eq] at hl
  obtain ⟨b, hb⟩ := hl
  have he : b = bInf := congrArg Prod.fst hb
  have hbit : (⋃ n, marks n).boolIndicator bInf = true := by
    exact he ▸ congrArg Prod.snd hb
  obtain ⟨n, hn⟩ := mem_iUnion.mp ((mem_iff_boolIndicator _ _).mpr hbit)
  exact OnePoint.infty_ne_coe n (mem_marks.mp hn).1

private lemma graph_not_closed : ¬ IsClosed (range graph) := by
  intro h
  apply tagged_not_closed
  change IsClosed (range ((Subtype.val : Carrier → Rect × Bool) ∘ graph))
  rw [range_comp]
  exact (h.isCompact.image continuous_subtype_val).isClosed

private lemma graph_minimal : IsMinimalIdeal (range graph) := by
  refine ⟨⟨⟨_, mem_range_self (OnePoint.infty, 0, OnePoint.infty)⟩, ?_⟩, ?_⟩
  · intro x _ y
    exact ⟨mul_mem_graph _ _, mul_mem_graph _ _⟩
  · rintro I hI _ ⟨⟨i, g, j⟩, rfl⟩
    obtain ⟨x, hx⟩ := hI.1
    let l := graph (i, g - (base x).2.1, OnePoint.infty)
    let r := graph (OnePoint.infty, 0, j)
    have hprod : l * x * r = graph (i, g, j) := by
      change graph ((base (l * x)).1, (base (l * x)).2.1 + (base r).2.1,
        (base r).2.2) = graph (i, g, j)
      simp [l, r]
    rw [← hprod]
    exact (hI.2 (l * x) (hI.2 x hx l).2 r).1

end PolytopologicalCounterexample

open PolytopologicalCounterexample in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_428694.main) := by
  intro h
  exact graph_not_closed (h Carrier isPolytopological (range graph) graph_minimal)
