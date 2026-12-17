import OMAStatements.S_mo_362051

open Set Filter
open scoped Topology unitInterval

namespace OMA.S_mo_362051

/-!
This addresses the third question in MathOverflow 362051. Let `X` be the Rips
complex compactified by its Gromov boundary `Z`, and let `A` be the closed set
chosen in the original proof. The homotopy images in Proposition 2.6 give closed
sets and homotopies. Corollary 1.4 also requires their intersections with the
Rips complex to be subcomplexes and imposes a combinatorial neighborhood condition.

For a fixed combinatorial radius, the word distances between vertices of nearby
simplices have a uniform bound. The Rips parameter bounds simplex diameters.
Neighborhoods of a point `z` in `Z` are described by Gromov product thresholds.
The products `(z | v)` and `(z | w)` differ by at most the distance between
`v` and `w`, up to a fixed error for a boundary extension with hyperbolicity
error. A simplex meeting a smaller neighborhood has a vertex above the higher
threshold. Every vertex of a nearby simplex then exceeds the lower threshold,
so that simplex lies in the prescribed neighborhood. Finite word metric balls
and the bound on simplex diameters give local finiteness in the Rips complex.

For `j = 0, 1`, the same homotopy `H` takes the inclusion of pairs
`(X, B_{j+1}) → (X, B_j)` to the time-one map. That map has image in `B₂`
and hence factors through `(X, X)` as a map of pairs. Homotopy invariance of
relative Čech cohomology then gives `b₀ = b₁ = 0`. The Lean proof constructs
the closed sets and establishes the track and image inclusions used in this
cohomological argument.
-/

section Construction

variable {X ι : Type*} [TopologicalSpace X]
variable {Z A : Set X} {cell : ι → Set X} {near : ι → ι → Prop} {H : C(I × X, X)}

private theorem near_at_boundary {V : Type*} {vertices : ι → Set V}
    {overlap : X → V → ℝ} (gromov : GromovNeighborhoods Z cell near vertices overlap) :
    NearAtBoundary Z cell near := by
  obtain ⟨L, hL⟩ := gromov.boundedVariation
  intro z hz U hU hzU
  obtain ⟨r, hr⟩ := gromov.controlsCells z hz U hU hzU
  obtain ⟨W, hW, hzW, hw⟩ := gromov.detectsVertex z hz (r + L)
  refine ⟨W, hW, hzW, ?_⟩
  rintro p ⟨i, j, hij, hpi, hpj⟩
  constructor
  · intro hpW
    obtain ⟨v, hv, hvHigh⟩ := hw i ⟨p.1, hpi, hpW⟩
    refine hr j ?_ hpj
    intro w hwj
    have h := (abs_le.mp (hL z hz i j hij v hv w hwj)).2
    linarith
  · intro hpW
    obtain ⟨w, hwj, hwHigh⟩ := hw j ⟨p.2, hpj, hpW⟩
    refine hr i ?_ hpi
    intro v hvi
    have h := (abs_le.mp (hL z hz i j hij v hvi w hwj)).1
    linarith

private def enlarge (cell : ι → Set X) (near : ι → ι → Prop) (K : Set X) : Set X :=
  {x | ∃ y ∈ K, (y, x) ∈ diagonal X ∪ closure (cellPairs cell near)}

private theorem subset_enlarge (K : Set X) : K ⊆ enlarge cell near K :=
  fun x hx => ⟨x, hx, Or.inl rfl⟩

private theorem enlarge_closed [CompactSpace X] [T2Space X] {K : Set X}
    (hK : IsClosed K) :
    IsClosed (enlarge cell near K) := by
  have heq : enlarge cell near K =
      Prod.snd '' ((K ×ˢ univ) ∩ (diagonal X ∪ closure (cellPairs cell near))) := by
    ext x
    constructor
    · rintro ⟨y, hy, hr⟩
      exact ⟨(y, x), ⟨⟨hy, trivial⟩, hr⟩, rfl⟩
    · rintro ⟨⟨y, x⟩, ⟨⟨hy, _⟩, hr⟩, rfl⟩
      exact ⟨y, hy, hr⟩
  rw [heq]
  exact (((hK.prod isClosed_univ).inter
    (isClosed_diagonal.union isClosed_closure)).isCompact.image continuous_snd).isClosed

private theorem at_boundary [T2Space X] (hnear : NearAtBoundary Z cell near) (p : X × X)
    (hp : p ∈ closure (cellPairs cell near)) (hz : p.1 ∈ Z ∨ p.2 ∈ Z) :
    p.1 = p.2 := by
  by_contra hne
  obtain ⟨U, W, hU, hW, hpU, hpW, hd⟩ := t2_separation hne
  rcases hz with hz | hz
  · obtain ⟨V, hV, hpV, hv⟩ := hnear p.1 hz U hU hpU
    obtain ⟨q, hq, hpair⟩ :=
      mem_closure_iff_nhds.mp hp _ ((hV.prod hW).mem_nhds ⟨hpV, hpW⟩)
    exact Set.disjoint_left.mp hd ((hv q hpair).1 hq.1) hq.2
  · obtain ⟨V, hV, hpV, hv⟩ := hnear p.2 hz W hW hpW
    obtain ⟨q, hq, hpair⟩ :=
      mem_closure_iff_nhds.mp hp _ ((hU.prod hV).mem_nhds ⟨hpU, hpV⟩)
    exact Set.disjoint_left.mp hd hq.1 ((hv q hpair).2 hq.2)

private theorem enlarge_boundary [T2Space X] (hnear : NearAtBoundary Z cell near) (K : Set X) :
    enlarge cell near K ∩ Z = K ∩ Z := by
  ext x
  constructor
  · rintro ⟨⟨y, hy, hr⟩, hx⟩
    have heq : y = x := hr.elim (fun e => e) (fun e => at_boundary hnear _ e (Or.inr hx))
    exact ⟨heq ▸ hy, hx⟩
  · exact fun h => ⟨subset_enlarge K h.1, h.2⟩

private theorem pairs_exact_inside (data : RipsData Z cell near) {p : X × X}
    (hp₁ : p.1 ∉ Z) (hp₂ : p.2 ∉ Z) (hp : p ∈ closure (cellPairs cell near)) :
    p ∈ cellPairs cell near := by
  obtain ⟨U, hU, hpu, hUf⟩ := data.locallyFinite p.1 hp₁
  obtain ⟨V, hV, hpv, hVf⟩ := data.locallyFinite p.2 hp₂
  let S := ({i | (cell i ∩ U).Nonempty} ×ˢ {j | (cell j ∩ V).Nonempty}) ∩
    {k : ι × ι | near k.1 k.2}
  let T := ⋃ k ∈ S, cell k.1 ×ˢ cell k.2
  have hSf : S.Finite := (hUf.prod hVf).subset inter_subset_left
  have hT : IsClosed T := hSf.isClosed_biUnion fun _ _ =>
    (data.closedCell _).prod (data.closedCell _)
  have hpt : p ∈ T := by
    by_contra hnot
    have hN : (U ×ˢ V) \ T ∈ 𝓝 p := ((hU.prod hV).sdiff hT).mem_nhds ⟨⟨hpu, hpv⟩, hnot⟩
    obtain ⟨q, hqN, hq⟩ := mem_closure_iff_nhds.mp hp _ hN
    obtain ⟨i, j, hn, hi, hj⟩ := hq
    apply hqN.2
    apply mem_iUnion₂.mpr
    exact ⟨(i, j), ⟨⟨⟨q.1, hi, hqN.1.1⟩, ⟨q.2, hj, hqN.1.2⟩⟩, hn⟩, hi, hj⟩
  obtain ⟨k, hk, hkp⟩ := mem_iUnion₂.mp hpt
  exact ⟨k.1, k.2, hk.2, hkp.1, hkp.2⟩

private theorem enlargement_is_cell_union [T2Space X] (data : RipsData Z cell near)
    (hnear : NearAtBoundary Z cell near) (K : Set X) :
    IsCellUnion cell (enlarge cell near K \ Z) := by
  refine ⟨{j | ∃ i, near i j ∧ (cell i ∩ K).Nonempty}, ?_⟩
  ext x
  constructor
  · rintro ⟨⟨y, hy, hr⟩, hx⟩
    have help (i j : ι) (hij : near i j) (hyi : y ∈ cell i) (hxj : x ∈ cell j) :
        x ∈ ⋃ j ∈ {j | ∃ i, near i j ∧ (cell i ∩ K).Nonempty}, cell j :=
      mem_iUnion₂.mpr ⟨j, ⟨i, hij, ⟨y, hyi, hy⟩⟩, hxj⟩
    rcases hr with hd | hr
    · have hd' : y = x := hd
      obtain ⟨i, hxi⟩ := data.interiorCovered x hx
      exact help i i (data.nearRefl i) (hd' ▸ hxi) hxi
    · have hy' : y ∉ Z := by
        intro hyz
        have hyx : y = x := at_boundary hnear (y, x) hr (Or.inl hyz)
        exact hx (hyx ▸ hyz)
      obtain ⟨i, j, hn, hi, hj⟩ := pairs_exact_inside data hy' hx hr
      exact help i j hn hi hj
  · intro hx
    obtain ⟨j, ⟨i, hnear, ⟨y, hyi, hyK⟩⟩, hxj⟩ := mem_iUnion₂.mp hx
    exact ⟨⟨y, hyK, Or.inr (subset_closure ⟨i, j, hnear, hyi, hxj⟩)⟩,
      data.cellInInterior j hxj⟩

omit [TopologicalSpace X] in
private theorem cell_union_to_subcomplex {S : Set X} (h : IsCellUnion cell S) :
    IsCellSubcomplex cell S := by
  obtain ⟨J, hJ⟩ := h
  refine ⟨{i | cell i ⊆ S}, ?_, fun i j hj hij => hij.trans hj⟩
  apply Subset.antisymm
  · intro x hx
    rw [hJ] at hx
    obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.mp hx
    refine mem_iUnion₂.mpr ⟨j, ?_, hxj⟩
    intro y hy
    rw [hJ]
    exact mem_iUnion₂.mpr ⟨j, hj, hy⟩
  · intro x hx
    obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.mp hx
    exact hj hxj

private theorem trace_closed [CompactSpace X] [T2Space X] {K : Set X} (hK : IsClosed K) :
    IsClosed (pushTrace H K) :=
  ((isCompact_univ.prod hK.isCompact).image H.continuous).isClosed

private theorem end_closed [CompactSpace X] [T2Space X] : IsClosed (endImage H) :=
  (isCompact_univ.image (H.continuous.comp (continuous_const.prodMk continuous_id))).isClosed

private theorem end_boundary (hAZ : A ⊆ Z) (hH : PushesOff H Z A) :
    endImage H ∩ Z = A := by
  ext x
  constructor
  · rintro ⟨⟨y, _, rfl⟩, hy⟩
    by_cases hya : y ∈ A
    · simpa only [hH.fixesA 1 y hya] using hya
    · exact False.elim (hH.leavesBoundary 1 (by norm_num) y hya hy)
  · intro hx
    exact ⟨⟨x, trivial, hH.fixesA 1 x hx⟩, hAZ hx⟩

private theorem trace_boundary (hAZ : A ⊆ Z) (hH : PushesOff H Z A)
    {K : Set X} (hK : K ∩ Z = A) :
    pushTrace H K ∩ Z = A := by
  ext x
  constructor
  · rintro ⟨⟨⟨t, y⟩, ⟨_, hy⟩, rfl⟩, hyz⟩
    by_cases ht : t = 0
    · subst t
      rw [hH.startsAtId y] at hyz ⊢
      exact hK ▸ ⟨hy, hyz⟩
    · by_cases hya : y ∈ A
      · simpa only [hH.fixesA t y hya] using hya
      · exact False.elim (hH.leavesBoundary t ht y hya hyz)
  · intro hx
    have hxK : x ∈ K := (show x ∈ K ∩ Z from hK.symm ▸ hx).1
    exact ⟨⟨(0, x), ⟨trivial, hxK⟩, hH.startsAtId x⟩, hAZ hx⟩

private theorem subset_trace (hH : PushesOff H Z A) (K : Set X) :
    K ⊆ pushTrace H K :=
  fun x hx => ⟨(0, x), ⟨trivial, hx⟩, hH.startsAtId x⟩

private theorem construct [CompactSpace X] [T2Space X] (hAZ : A ⊆ Z)
    (data : RipsData Z cell near) (hnear : NearAtBoundary Z cell near) (hH : PushesOff H Z A) :
    Nonempty (ClosedSets Z A cell near H) := by
  let B₂ := enlarge cell near (endImage H)
  let B₁ := enlarge cell near (pushTrace H B₂)
  let B₀ := enlarge cell near (pushTrace H B₁)
  have hc₂ : IsClosed B₂ := enlarge_closed end_closed
  have hc₁ : IsClosed B₁ := enlarge_closed (trace_closed hc₂)
  have hc₀ : IsClosed B₀ := enlarge_closed (trace_closed hc₁)
  have hb₂ : B₂ ∩ Z = A := (enlarge_boundary hnear _).trans (end_boundary hAZ hH)
  have hb₁ : B₁ ∩ Z = A := (enlarge_boundary hnear _).trans (trace_boundary hAZ hH hb₂)
  have hb₀ : B₀ ∩ Z = A := (enlarge_boundary hnear _).trans (trace_boundary hAZ hH hb₁)
  refine ⟨⟨B₀, B₁, B₂, hc₀, hc₁, hc₂,
    (subset_trace hH B₁).trans (subset_enlarge _), (subset_trace hH B₂).trans (subset_enlarge _),
    hb₀, hb₁, hb₂, cell_union_to_subcomplex (enlargement_is_cell_union data hnear _),
    cell_union_to_subcomplex (enlargement_is_cell_union data hnear _),
    cell_union_to_subcomplex (enlargement_is_cell_union data hnear _),
    subset_enlarge _, subset_enlarge _, subset_enlarge _,
    ?_⟩⟩
  rintro i j hij ⟨y, hyi, hyB⟩ x hxj
  exact ⟨y, subset_trace hH _ hyB, Or.inr (subset_closure ⟨i, j, hij, hyi, hxj⟩)⟩

end Construction

private theorem vertex_nonpos {n : ℤ} (hn : n ≤ 0) : lineVertex n ≤ 0 := by
  unfold lineVertex
  exact div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hn) (by positivity)

private theorem vertex_at_least_half {n : ℤ} (hn : 1 ≤ n) : (1 / 2 : ℝ) ≤ lineVertex n := by
  have hn' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hpos : 0 < 1 + |(n : ℝ)| := by positivity
  unfold lineVertex
  apply (le_div_iff₀ hpos).2
  rw [abs_of_nonneg (show (0 : ℝ) ≤ n by linarith)]
  linarith

private theorem edge_truncated (i : ℤ × Bool) (hx : (1 / 4 : ℝ) ∈ lineCell i) :
    (1 / 2 : ℝ) ∈ lineCell i := by
  obtain ⟨n, b⟩ := i
  cases b with
  | false =>
    simp only [lineCell, Bool.false_eq_true, if_false, mem_singleton_iff] at hx
    by_cases hn : n ≤ 0
    · linarith [vertex_nonpos hn]
    · have hpos : 1 ≤ n := by omega
      linarith [vertex_at_least_half hpos]
  | true =>
    have hx' : lineVertex n ≤ (1 / 4 : ℝ) ∧ (1 / 4 : ℝ) ≤ lineVertex (n + 1) := by
      simpa [lineCell] using hx
    have hn : n = 0 := by
      by_contra hne
      obtain hneg | hpos : n + 1 ≤ 0 ∨ 1 ≤ n := by omega
      · linarith [vertex_nonpos hneg]
      · linarith [vertex_at_least_half hpos]
    subst n
    norm_num [lineCell, lineVertex]

private theorem raw_interior_not_cell_union :
    ¬ IsCellUnion lineCell (rawLineImage \ ({-1, 1} : Set ℝ)) := by
  rintro ⟨J, hJ⟩
  have hx : (1 / 4 : ℝ) ∈ rawLineImage \ ({-1, 1} : Set ℝ) :=
    ⟨⟨1, by norm_num, by norm_num [linePush]⟩,
      by norm_num [mem_insert_iff, mem_singleton_iff]⟩
  rw [hJ] at hx
  obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hx
  have hy : (1 / 2 : ℝ) ∈ rawLineImage \ ({-1, 1} : Set ℝ) := by
    rw [hJ]
    exact mem_iUnion₂.mpr ⟨i, hi, edge_truncated i hxi⟩
  obtain ⟨y, hy, hxy⟩ := hy.1
  have hy' : y ≤ 1 := hy.2
  norm_num [linePush] at hxy
  linarith

private theorem line_interval {t x : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hx : x ∈ Icc (-1 : ℝ) 1) :
    linePush t x ∈ Icc (-1 : ℝ) 1 := by
  have hcoef : 0 ≤ 1 - 3 * t / 8 := by linarith [ht.2]
  have hle : 1 - 3 * t / 8 ≤ 1 := by linarith [ht.1]
  have hx₁ : 0 ≤ x + 1 := by linarith [hx.1]
  have hx₂ : x + 1 ≤ 2 := by linarith [hx.2]
  have hprod₁ := mul_nonneg hcoef hx₁
  have hprod₂ := mul_le_mul hle hx₂ hx₁ (by norm_num : (0 : ℝ) ≤ 1)
  exact ⟨by unfold linePush; linarith, by unfold linePush; linarith⟩

private theorem line_interior {t x : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) (hx : x ∈ Ioc (-1 : ℝ) 1) :
    linePush t x ∈ Ioo (-1 : ℝ) 1 := by
  have hcoef : 0 < 1 - 3 * t / 8 := by linarith [ht.2]
  have hlt : 1 - 3 * t / 8 < 1 := by linarith [ht.1]
  have hx₁ : 0 < x + 1 := by linarith [hx.1]
  have hx₂ : x + 1 ≤ 2 := by linarith [hx.2]
  have hprod₁ := mul_pos hcoef hx₁
  have hprod₂ := mul_le_mul_of_nonneg_left hx₂ hcoef.le
  exact ⟨by unfold linePush; linarith, by unfold linePush; linarith⟩

theorem proofOfConstruction : type_of% @main := by
  refine ⟨fun Z A cell near vertices overlap H hAZ data gromov hH =>
    construct hAZ data (near_at_boundary gromov) hH, ?_⟩
  refine ⟨by unfold linePush; fun_prop, by intro x; simp [linePush],
    by intro t; ring_nf; unfold linePush; ring, fun t ht x hx => line_interval ht hx,
    fun t ht x hx => line_interior ht hx, raw_interior_not_cell_union⟩

end OMA.S_mo_362051

theorem OMA.solution : type_of% @OMA.S_mo_362051.main := OMA.S_mo_362051.proofOfConstruction
