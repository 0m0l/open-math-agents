import OMAStatements.S_mo_154544
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Interval.Finset.Nat

/-!
# Pseudointersections of positive sets for a Ramsey filter

The MathOverflow question uses the decreasing-move filter game on the natural
numbers. We keep its definition and derive both the ordinary P-filter property
and a filter-large selector for every partition of the naturals into finite sets.

The original assertion is equivalent to choosing a positive union of finite
subsets from countably many disjoint positive sets. It suffices to consider
positive atoms, and positive sets every positive subset of which splits in two.
Any counterexample has as many pairwise non-nearly-coherent free Q-point
extensions as there are ultrafilters on the natural numbers.

Original question: https://mathoverflow.net/questions/154544/extending-a-ramsey-filter
Related filter games: C. Laflamme and C. C. Leary, “Filter games on ω and the
dual ideal”, Fund. Math. 173 (2002), 159–173.
-/

namespace OMA.R_mo_154544_R1
open OMA.S_mo_154544
/-- In the Ramsey game, ZERO can require every new move to miss the finite
fibres already visited. A winning response of PLUS is a filter-large selector. -/
theorem ramsey_has_selector (F : Filter ℕ) (hr : IsRamseyFilter F)
    (block : ℕ → ℕ) (hfin : ∀ b, (block ⁻¹' {b}).Finite) :
    ∃ X ∈ F, Set.InjOn block X := by
  classical
  let σ : ZeroStrategy := fun j hist =>
    {x | ∀ i : Fin (j+1), block x ≠ block (hist i)}
  have allow : ∀ j (hist : Fin (j+1) → ℕ), σ j hist ∈ F := by
    intro j hist
    apply hr.1
    have h := Filter.iInter_mem.mpr (fun i : Fin (j+1) =>
      (hfin (block (hist i))).compl_mem_cofinite)
    exact Filter.mem_of_superset h (fun x hx i => Set.mem_iInter.mp hx i)
  have hl : IsLegalStrategy F σ := by
    intro j k
    refine ⟨allow j _, ?_⟩
    cases j with
    | zero => exact Set.subset_univ _
    | succ j =>
      intro x hx i
      exact hx i.castSucc
  have hn := hr.2 σ
  change ¬ (IsLegalStrategy F σ ∧ _) at hn
  push Not at hn
  obtain ⟨k, legal, large⟩ := hn hl
  refine ⟨Set.range k, large, ?_⟩
  have sep : ∀ i j, i < j → block (k j) ≠ block (k i) := by
    intro i j hij
    cases j with
    | zero => omega
    | succ j => exact legal j ⟨i,hij⟩
  rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ eq
  rcases lt_trichotomy i j with h | h | h
  · exact ((sep i j h) eq.symm).elim
  · rw [h]
  · exact ((sep j i h) eq).elim

/-- Row tails rule out positive pseudointersections whenever positivity means
having an ultrafilter-large section on at least one row. The argument only
needs the weaker consequence that finite sections imply a filter-small set. -/
theorem row_tails_counterexample (row : ℕ → ℕ) (F : Filter ℕ)
    (hpos : ∀ n : ℕ, (Set.univ \ {x | n ≤ row x}) ∉ F)
    (hsmall : ∀ T : Set ℕ, (∀ n, (T ∩ row ⁻¹' {n}).Finite) →
      Set.univ \ T ∈ F) :
    ∃ S : ℕ → Set ℕ,
       (∀ n, (S (n+1) \ S n).Finite) ∧
       (∀ n, (Set.univ \ S n) ∉ F) ∧
       ¬ ∃ T : Set ℕ, (∀ n, (T \ S n).Finite) ∧ Set.univ \ T ∉ F := by
  let S := fun n : ℕ => {x | n ≤ row x}
  refine ⟨S, ?_, hpos, ?_⟩
  · intro n
    have sub : S (n+1) ⊆ S n := fun _ h => Nat.le_trans (Nat.le_succ _) h
    simp [Set.sdiff_eq_empty.mpr sub]
  · rintro ⟨T,ht,hT⟩
    apply hT
    apply hsmall
    intro n
    apply (ht (n+1)).subset
    rintro x ⟨hx, hr⟩
    have eq : row x = n := hr
    exact ⟨hx, by change ¬ n+1 ≤ row x; omega⟩

/-- Given a positive decreasing-mod-finite sequence with no positive
pseudointersection, label each point by the first set it misses. Points
common to every set may be placed in row zero because they form a small set. -/
theorem rows_of_counterexample (F : Filter ℕ) (hcof : F ≤ Filter.cofinite)
    (S : ℕ → Set ℕ) (step : ∀ n, (S (n+1) \ S n).Finite)
    (pos : ∀ n, (Set.univ \ S n) ∉ F)
    (bad : ¬ ∃ T : Set ℕ, (∀ n, (T \ S n).Finite) ∧ Set.univ \ T ∉ F) :
    ∃ row : ℕ → ℕ,
      (∀ n : ℕ, (Set.univ \ {x | n ≤ row x}) ∉ F) ∧
      ∀ T : Set ℕ, (∀ n : ℕ, (T ∩ row ⁻¹' {n}).Finite) → Set.univ \ T ∈ F := by
  classical
  let core : Set ℕ := {x | ∀ i, x ∈ S i}
  have hc : Set.univ \ core ∈ F := by
    by_contra h
    apply bad ⟨core, ?_, h⟩
    intro n
    have sub : core ⊆ S n := fun _ hx => hx n
    simp [Set.sdiff_eq_empty.mpr sub]
  let P (n : ℕ) : Set ℕ := {x | ∀ i ≤ n, x ∈ S i}
  have exc (n : ℕ) : (S n \ P n).Finite := by
    induction n with
    | zero =>
      have sub : S 0 ⊆ P 0 := by
        intro x hx i hi
        simpa only [Nat.le_zero.mp hi] using hx
      simp [Set.sdiff_eq_empty.mpr sub]
    | succ n ih =>
      apply ((step n).union ih).subset
      rintro x ⟨hx,hx'⟩
      by_cases hx0 : x ∈ S n
      · refine Or.inr ⟨hx0, ?_⟩
        intro hp
        apply hx'
        intro i hi
        rcases Nat.lt_or_eq_of_le hi with hl | rfl
        · exact hp i (Nat.le_of_lt_succ hl)
        · exact hx
      · exact Or.inl ⟨hx,hx0⟩
  let row (x : ℕ) := if h : ∃ i, x ∉ S i then Nat.find h else 0
  refine ⟨row, ?_, ?_⟩
  · intro n htail
    apply pos n
    have hfin : (S n \ P n)ᶜ ∈ F := hcof (exc n).compl_mem_cofinite
    filter_upwards [hc, hfin, htail] with x hxc hxf hxt
    refine ⟨Set.mem_univ _, ?_⟩
    intro hx
    have hp : x ∈ P n := by
      by_contra hn
      exact hxf ⟨hx, hn⟩
    have existsMiss : ∃ i, x ∉ S i := by
      by_contra! allmem
      exact hxc.2 allmem
    apply hxt.2
    change n ≤ row x
    simp only [row, dif_pos existsMiss]
    by_contra! hlt
    exact (Nat.find_spec existsMiss) (hp _ hlt.le)
  · intro T hT
    by_contra hpos
    apply bad ⟨T, ?_, hpos⟩
    intro n
    apply ((Set.finite_Iic n).biUnion (fun i _ => hT i)).subset
    rintro x ⟨hx,hxs⟩
    have existsMiss : ∃ i, x ∉ S i := ⟨n,hxs⟩
    have hr : row x ≤ n := by
      simp only [row, dif_pos existsMiss]
      exact Nat.find_min' existsMiss hxs
    exact Set.mem_iUnion₂.mpr ⟨row x, hr, hx, rfl⟩

/-- Failure of positive pseudointersection is equivalent to a partition
with positive tails on which every finite-per-part subset is small. -/
theorem row_obstruction_iff (F : Filter ℕ) (hcof : F ≤ Filter.cofinite) :
    (∃ S : ℕ → Set ℕ, (∀ n, (S (n+1) \ S n).Finite) ∧
      (∀ n, (Set.univ \ S n) ∉ F) ∧
      ¬ ∃ T : Set ℕ, (∀ n, (T \ S n).Finite) ∧ Set.univ \ T ∉ F) ↔
    ∃ row : ℕ → ℕ,
      (∀ n : ℕ, (Set.univ \ {x | n ≤ row x}) ∉ F) ∧
      ∀ T : Set ℕ, (∀ n : ℕ, (T ∩ row ⁻¹' {n}).Finite) → Set.univ \ T ∈ F := by
  constructor
  · rintro ⟨S, hs, hp, hb⟩
    exact rows_of_counterexample F hcof S hs hp hb
  · rintro ⟨row, hp, hs⟩
    exact row_tails_counterexample row F hp hs

/-- ZERO can impose every finite prefix of a sequence of filter members. -/
theorem pseudointersection_mem (F : Filter ℕ) (hr : IsRamseyFilter F)
    (S : ℕ → Set ℕ) (hS : ∀ n, S n ∈ F) :
    ∃ A ∈ F, ∀ n, (A \ S n).Finite := by
  classical
  let σ : ZeroStrategy := fun j _ => {x | ∀ i : Fin (j + 1), x ∈ S i}
  have legal : IsLegalStrategy F σ := by
    intro j k
    refine ⟨?_, ?_⟩
    · exact Filter.mem_of_superset (Filter.iInter_mem.mpr (fun i : Fin (j+1) => hS i))
        (fun _ h i => Set.mem_iInter.mp h i)
    · cases j with
      | zero => exact Set.subset_univ _
      | succ j => exact fun _ h i => h i.castSucc
  have response := hr.2 σ
  change ¬ (IsLegalStrategy F σ ∧ _) at response
  push Not at response
  obtain ⟨k, moves, large⟩ := response legal
  refine ⟨Set.range k, large, fun n => ((Set.finite_le_nat n).image k).subset ?_⟩
  rintro _ ⟨⟨j, rfl⟩, hout⟩
  refine ⟨j, ?_, rfl⟩
  change j ≤ n
  by_contra! h
  cases j with
  | zero => omega
  | succ j => exact hout (moves j (⟨n, h⟩ : Fin (j + 1)))

/-- Diagonalize on any one positive set on which every exceptional strip is filter-small. -/
theorem local_positive_core (F : Filter ℕ) (hr : IsRamseyFilter F)
    (S : ℕ → Set ℕ) (B : Set ℕ) (hB : Bᶜ ∉ F)
    (hS : ∀ n, (B \ S n)ᶜ ∈ F) :
    ∃ T : Set ℕ, (∀ n, (T \ S n).Finite) ∧ Set.univ \ T ∉ F := by
  classical
  obtain ⟨A, hA, hthin⟩ := pseudointersection_mem F hr _ hS
  refine ⟨A ∩ B, fun n => (hthin n).subset ?_, ?_⟩
  · intro x hx
    exact ⟨hx.1.1, fun h => h ⟨hx.1.2, hx.2⟩⟩
  · intro hn
    apply hB
    exact Filter.mem_of_superset (Filter.inter_mem hA hn)
      (fun x hx hb => hx.2.2 ⟨hx.1, hb⟩)

/-- The registered positive-set conclusion holds for any Ramsey ultrafilter. -/
theorem ultrafilter_case (U : Ultrafilter ℕ) (hr : IsRamseyFilter (U : Filter ℕ))
    (S : ℕ → Set ℕ) (hp : ∀ n, Set.univ \ S n ∉ (U : Filter ℕ)) :
    ∃ T : Set ℕ, (∀ n, (T \ S n).Finite) ∧ Set.univ \ T ∉ (U : Filter ℕ) := by
  apply local_positive_core (U : Filter ℕ) hr S Set.univ (by simp)
  intro n
  rw [Set.compl_sdiff]
  apply Filter.mem_of_superset ((U.mem_or_compl_mem (S n)).resolve_right ?_) Set.subset_union_left
  intro h
  exact hp n (Filter.mem_of_superset h fun x hx => ⟨Set.mem_univ x,hx⟩)

/-- Infinitely many disjoint positive rows give a copy of the whole space of
ultrafilters on ℕ inside the extensions of F. An ultrafilter sum is detected
by testing unions of its rows, so distinct sums give distinct extensions. -/
theorem many_extensions_of_positive_rows (F : Filter ℕ) (row : ℕ → ℕ)
    (hinf : {n : ℕ | Set.univ \ (row ⁻¹' {n}) ∉ F}.Infinite) :
    ∃ e : Ultrafilter ℕ → Ultrafilter ℕ, Function.Injective e ∧
      ∀ u, (e u : Filter ℕ) ≤ F := by
  classical
  let R := {n : ℕ | Set.univ \ (row ⁻¹' {n}) ∉ F}
  let emb : ℕ ↪ R := hinf.natEmbedding _
  let idx (n : ℕ) : ℕ := (emb n).val
  have hi : Function.Injective idx := fun _ _ h => emb.injective (Subtype.ext h)
  have extn (n : ℕ) : ∃ v : Ultrafilter ℕ, (v : Filter ℕ) ≤ F ∧ (row ⁻¹' {idx n}) ∈ v := by
    by_contra! h
    apply (emb n).property
    apply Filter.mem_iff_ultrafilter.mpr
    intro v hv
    have hc := Ultrafilter.compl_mem_iff_notMem.mpr (h v hv)
    exact Filter.mem_of_superset hc (fun _ hx => ⟨Set.mem_univ _,hx⟩)
  choose V hV hrow using extn
  let e (u : Ultrafilter ℕ) := u.bind V
  have mem_sum (u : Ultrafilter ℕ) (s : Set ℕ) :
      s ∈ e u ↔ {i | s ∈ V i} ∈ u := Filter.mem_bind'
  refine ⟨e, ?_, ?_⟩
  · intro u v huv
    apply Ultrafilter.ext
    intro s
    let test := row ⁻¹' (idx '' s)
    have test_eq : {i | test ∈ V i} = s := by
      ext i
      constructor
      · intro h
        obtain ⟨x, hxt, hxrow⟩ := (V i).nonempty_of_mem (Filter.inter_mem h (hrow i))
        obtain ⟨j, hjs, hji⟩ := hxt
        have hx : row x = idx i := hxrow
        exact hi (hji.trans hx) ▸ hjs
      · intro his
        exact Filter.mem_of_superset (hrow i) (fun x hx => ⟨i, his, (Set.mem_singleton_iff.mp hx).symm⟩)
    have same : test ∈ e u ↔ test ∈ e v := huv ▸ Iff.rfl
    simpa only [mem_sum, test_eq] using same
  · intro u s hs
    apply (mem_sum u s).mpr
    exact Filter.mem_of_superset Filter.univ_mem (fun i _ => hV i hs)

/-- On the extensions of a Ramsey filter, every finite-to-one map
induces an injection. Its filter-large set of injectivity belongs to both
ultrafilters being compared. -/
theorem common_finite_image_eq {F : Filter ℕ} (hr : IsRamseyFilter F)
    {U V : Ultrafilter ℕ} (hU : (U : Filter ℕ) ≤ F) (hV : (V : Filter ℕ) ≤ F)
    (b : ℕ → ℕ) (hb : ∀ n, (b ⁻¹' {n}).Finite)
    (he : U.map b = V.map b) : U = V := by
  obtain ⟨A, ha, hi⟩ := ramsey_has_selector F hr b hb
  apply Ultrafilter.coe_injective
  exact (Filter.map_eq_map_iff_of_injOn (hU ha) (hV ha) hi).mp (congrArg Ultrafilter.toFilter he)

/-- If any two free ultrafilters have a common image under a single
finite-to-one map, then the registered assertion follows. -/
theorem assertion_of_near_coherence
    (nc : ∀ U V : Ultrafilter ℕ, (U : Filter ℕ) ≤ Filter.cofinite →
      (V : Filter ℕ) ≤ Filter.cofinite →
      ∃ b : ℕ → ℕ, (∀ n, (b ⁻¹' {n}).Finite) ∧ U.map b = V.map b)
    (F : Filter ℕ) (hr : IsRamseyFilter F) (S : ℕ → Set ℕ)
    (hp : ∀ n, Set.univ \ S n ∉ F) :
    ∃ T : Set ℕ, (∀ n, (T \ S n).Finite) ∧ Set.univ \ T ∉ F := by
  classical
  have hasU : ∃ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ F := by
    by_contra! h
    exact hp 0 (Filter.mem_iff_ultrafilter.mpr (fun U hh => (h U hh).elim))
  obtain ⟨U, hU⟩ := hasU
  have eq : (U : Filter ℕ) = F := by
    refine le_antisymm hU ?_
    intro t ht
    apply Filter.mem_iff_ultrafilter.mpr
    intro V hV
    obtain ⟨b, hb, he⟩ := nc U V (hU.trans hr.1) (hV.trans hr.1)
    exact common_finite_image_eq hr hU hV b hb he ▸ ht
  rw [← eq] at hp hr ⊢
  exact ultrafilter_case U hr S hp

/-- Every ultrafilter extending a Ramsey filter is a free Q-point. -/
theorem extension_has_selectors (F : Filter ℕ) (hr : IsRamseyFilter F)
    (U : Ultrafilter ℕ) (hUF : (U : Filter ℕ) ≤ F) :
    (U : Filter ℕ) ≤ Filter.cofinite ∧
    ∀ b : ℕ → ℕ, (∀ n, (b ⁻¹' {n}).Finite) → ∃ X ∈ U, Set.InjOn b X := by
  refine ⟨hUF.trans hr.1, ?_⟩
  intro b hfin
  obtain ⟨X, hx, hi⟩ := ramsey_has_selector F hr b hfin
  exact ⟨X, hUF hx, hi⟩

/-- A proper Ramsey filter extends to an ultrafilter with the same selectors. -/
theorem exists_free_qpoint_extension (F : Filter ℕ) [F.NeBot] (hr : IsRamseyFilter F) :
    ∃ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ F ∧
      (U : Filter ℕ) ≤ Filter.cofinite ∧
      ∀ b : ℕ → ℕ, (∀ n, (b ⁻¹' {n}).Finite) → ∃ X ∈ U, Set.InjOn b X := by
  obtain ⟨U, hUF⟩ := Ultrafilter.exists_le F
  exact ⟨U, hUF, extension_has_selectors F hr U hUF⟩

/-- A dual-positive tail family extends along the filter to a single ultrafilter.
No finiteness assumption on the row fibers is needed. -/
theorem ultrafilter_of_positive_tails (F : Filter ℕ) (row : ℕ → ℕ)
    (hpos : ∀ n : ℕ, (Set.univ \ {x | n ≤ row x}) ∉ F) :
    ∃ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ F ∧
      ∀ n : ℕ, {x | n ≤ row x} ∈ U := by
  classical
  let tailFilter := Filter.comap row Filter.atTop
  haveI : (F ⊓ tailFilter).NeBot := by
    apply Filter.inf_neBot_iff.mpr
    rintro A hA B ⟨C, hC, hsub⟩
    obtain ⟨n, hn⟩ := Filter.mem_atTop_sets.mp hC
    by_contra h
    apply hpos n
    apply Filter.mem_of_superset hA
    intro x hx
    refine ⟨Set.mem_univ _, ?_⟩
    intro hxn
    exact h ⟨x, hx, hsub (hn (row x) hxn)⟩
  obtain ⟨U, hU⟩ := Ultrafilter.exists_le (F ⊓ tailFilter)
  refine ⟨U, hU.trans inf_le_left, ?_⟩
  intro n
  apply (show (U : Filter ℕ) ≤ tailFilter from hU.trans inf_le_right)
  exact Filter.preimage_mem_comap (Filter.mem_atTop n)

/-- A row-tail obstruction produces a free Q-point which fails the P-point
property. Its witnesses to failure are precisely the row tails. -/
theorem nonp_qpoint_of_row_obstruction (F : Filter ℕ) (hr : IsRamseyFilter F)
    (row : ℕ → ℕ) (hpos : ∀ n : ℕ, (Set.univ \ {x | n ≤ row x}) ∉ F)
    (hsmall : ∀ T : Set ℕ, (∀ n, (T ∩ row ⁻¹' {n}).Finite) → Set.univ \ T ∈ F) :
    ∃ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ F ∧ (U : Filter ℕ) ≤ Filter.cofinite ∧
      (∀ b : ℕ → ℕ, (∀ n, (b ⁻¹' {n}).Finite) → ∃ X ∈ U, Set.InjOn b X) ∧
      (∀ n : ℕ, {x | n ≤ row x} ∈ U) ∧
      ¬ ∃ T ∈ U, ∀ n : ℕ, (T \ {x | n ≤ row x}).Finite := by
  obtain ⟨U, hUF, htail⟩ := ultrafilter_of_positive_tails F row hpos
  obtain ⟨hfree, hsel⟩ := extension_has_selectors F hr U hUF
  refine ⟨U, hUF, hfree, hsel, htail, ?_⟩
  rintro ⟨T, hT, ht⟩
  have hsm := hsmall T (fun n => (ht (n+1)).subset (by
    rintro x ⟨hx, hb⟩
    have eq : row x = n := hb
    exact ⟨hx, by change ¬ n+1 ≤ row x; omega⟩))
  exact (Filter.compl_notMem hT) (hUF (Filter.mem_of_superset hsm (fun _ hx => hx.2)))

/-- An isolated ultrafilter extension of a P-filter is a P-point: its isolating
set allows every test set to be extended to a member of the original filter. -/
theorem ppoint_of_isolated_extension (F : Filter ℕ) (hr : IsRamseyFilter F)
    (U : Ultrafilter ℕ) (hUF : (U : Filter ℕ) ≤ F) (A : Set ℕ) (hA : A ∈ U)
    (hiso : ∀ V : Ultrafilter ℕ, (V : Filter ℕ) ≤ F → A ∈ V → V = U)
    (S : ℕ → Set ℕ) (hS : ∀ n, S n ∈ U) :
    ∃ T ∈ U, ∀ n, (T \ S n).Finite := by
  classical
  have lifted (n : ℕ) : Aᶜ ∪ S n ∈ F := by
    apply Filter.mem_iff_ultrafilter.mpr
    intro V hVF
    rcases V.mem_or_compl_mem A with ha | hc
    · have he := hiso V hVF ha
      subst V
      exact Filter.mem_of_superset (hS n) Set.subset_union_right
    · exact Filter.mem_of_superset hc Set.subset_union_left
  obtain ⟨W, hw, hthin⟩ := pseudointersection_mem F hr _ lifted
  refine ⟨W ∩ A, Filter.inter_mem (hUF hw) hA, fun n => (hthin n).subset ?_⟩
  intro x hx
  exact ⟨hx.1.1, fun h => h.elim (fun hc => hc hx.1.2) hx.2⟩

/-- Every row obstruction gives a non-isolated free Q-point extension of the
Ramsey filter, witnessed by the row tails which have no large diagonal. -/
theorem nonisolated_qpoint_of_rows (F : Filter ℕ) (hr : IsRamseyFilter F)
    (row : ℕ → ℕ) (hpos : ∀ n : ℕ, (Set.univ \ {x | n ≤ row x}) ∉ F)
    (hsmall : ∀ T : Set ℕ, (∀ n, (T ∩ row ⁻¹' {n}).Finite) → Set.univ \ T ∈ F) :
    ∃ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ F ∧ (U : Filter ℕ) ≤ Filter.cofinite ∧
      (∀ b : ℕ → ℕ, (∀ n, (b ⁻¹' {n}).Finite) → ∃ X ∈ U, Set.InjOn b X) ∧
      (∀ n : ℕ, {x | n ≤ row x} ∈ U) ∧
      (¬ ∃ T ∈ U, ∀ n : ℕ, (T \ {x | n ≤ row x}).Finite) ∧
      ∀ A ∈ U, ∃ V : Ultrafilter ℕ, (V : Filter ℕ) ≤ F ∧ A ∈ V ∧ V ≠ U := by
  classical
  obtain ⟨U, hUF, hf, hq, hs, hn⟩ := nonp_qpoint_of_row_obstruction F hr row hpos hsmall
  refine ⟨U, hUF, hf, hq, hs, hn, ?_⟩
  intro A hA
  by_contra he
  apply hn
  apply ppoint_of_isolated_extension F hr U hUF A hA _ _ hs
  intro V hVF hv
  by_contra hne
  exact he ⟨V, hVF, hv, hne⟩

/-- A positive-row obstruction yields as many distinct near-coherence
classes of free Q-points as there are ultrafilters on ℕ. -/
theorem positive_row_spectrum (F : Filter ℕ) (hr : IsRamseyFilter F)
    (row : ℕ → ℕ) (hi : {n : ℕ | Set.univ \ (row ⁻¹' {n}) ∉ F}.Infinite) :
    ∃ e : Ultrafilter ℕ → Ultrafilter ℕ, Function.Injective e ∧
      (∀ u, (e u : Filter ℕ) ≤ F) ∧
      (∀ u, (e u : Filter ℕ) ≤ Filter.cofinite ∧
        ∀ b : ℕ → ℕ, (∀ n, (b ⁻¹' {n}).Finite) →
          ∃ X ∈ e u, Set.InjOn b X) ∧
      ∀ u v, u ≠ v → ∀ b : ℕ → ℕ, (∀ n, (b ⁻¹' {n}).Finite) →
        (e u).map b ≠ (e v).map b := by
  obtain ⟨e, hinj, hext⟩ := many_extensions_of_positive_rows F row hi
  refine ⟨e, hinj, hext, ?_, ?_⟩
  · intro u
    refine ⟨(hext u).trans hr.1, ?_⟩
    intro b hb
    obtain ⟨X, hX, hs⟩ := ramsey_has_selector F hr b hb
    exact ⟨X, hext u hX, hs⟩
  · intro u v hne b hb eq
    exact hne (hinj (common_finite_image_eq hr (hext u) (hext v) b hb eq))

/-- A row obstruction must already have infinitely many positive rows. A
filter-large pseudointersection of the complements of all small rows meets
each of them finitely. A positive tail would then avoid all exceptional rows. -/
theorem infinitely_many_positive_rows (F : Filter ℕ) (hr : IsRamseyFilter F)
    (row : ℕ → ℕ) (hp : ∀ n, Set.univ \ {x | n ≤ row x} ∉ F)
    (bad : ∀ T : Set ℕ, (∀ n, (T ∩ row ⁻¹' {n}).Finite) → Set.univ \ T ∈ F) :
    {n : ℕ | Set.univ \ (row ⁻¹' {n}) ∉ F}.Infinite := by
  classical
  intro finite
  obtain ⟨M, hM⟩ := finite.bddAbove
  let C (n : ℕ) : Set ℕ := if Set.univ \ (row ⁻¹' {n}) ∈ F then Set.univ \ (row ⁻¹' {n}) else Set.univ
  have hC (n : ℕ) : C n ∈ F := by
    by_cases h : Set.univ \ (row ⁻¹' {n}) ∈ F <;> simp [C, h, Filter.univ_mem]
  obtain ⟨D, hD, thin⟩ := pseudointersection_mem F hr C hC
  let T := D ∩ {x | M + 1 ≤ row x}
  have hneg := bad T (by
    intro n
    by_cases h : Set.univ \ (row ⁻¹' {n}) ∈ F
    · apply (thin n).subset
      rintro x ⟨⟨hx, _⟩, heq⟩
      exact ⟨hx, by simpa only [C, if_pos h] using (fun hnot : x ∈ Set.univ \ (row ⁻¹' {n}) => hnot.2 heq)⟩
    · have bound : n ≤ M := hM h
      apply Set.finite_empty.subset
      rintro x ⟨⟨_, htail⟩, heq⟩
      change row x = n at heq
      change M + 1 ≤ row x at htail
      omega)
  apply hp (M+1)
  exact Filter.mem_of_superset (Filter.inter_mem hD hneg)
    (fun x hx => ⟨Set.mem_univ _, fun h => hx.2.2 ⟨hx.1, h⟩⟩)

/-- A positive thin selection from any disjoint positive sequence contradicts
a row obstruction, by restricting to a subsequence of its positive rows. -/
theorem no_row_obstruction_of_selection (F : Filter ℕ) (hr : IsRamseyFilter F) (row : ℕ → ℕ)
    (hp : ∀ n, Set.univ \ {x | n ≤ row x} ∉ F)
    (bad : ∀ T : Set ℕ, (∀ n, (T ∩ row ⁻¹' {n}).Finite) → Set.univ \ T ∈ F)
    (sel : ∀ B : ℕ → Set ℕ, (Pairwise fun i j => Disjoint (B i) (B j)) →
      (∀ i, Set.univ \ B i ∉ F) → ∃ T ⊆ ⋃ n, B n, Set.univ \ T ∉ F ∧ ∀ n, (T ∩ B n).Finite) : False := by
  classical
  let K := {n : ℕ | Set.univ \ (row ⁻¹' {n}) ∉ F}
  have hinf : K.Infinite := infinitely_many_positive_rows F hr row hp bad
  let e : ℕ ↪ K := hinf.natEmbedding _
  let idx (i : ℕ) := (e i).val
  let B (i : ℕ) := row ⁻¹' {idx i}
  have hd : Pairwise fun i j => Disjoint (B i) (B j) := by
    intro i j hne
    apply Set.disjoint_left.mpr
    intro x hi hj
    change row x = idx i at hi
    change row x = idx j at hj
    exact hne (e.injective (Subtype.ext (hi.symm.trans hj)))
  obtain ⟨T, hsub, ht, hthin⟩ := sel B hd (fun i => (e i).property)
  apply ht
  apply bad
  intro n
  by_cases h : ∃ i, idx i = n
  · obtain ⟨i, rfl⟩ := h
    exact hthin i
  · apply Set.finite_empty.subset
    rintro x ⟨hx, heq⟩
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hsub hx)
    change row x = idx i at hi
    change row x = n at heq
    exact (h ⟨i, hi.symm.trans heq⟩).elim

/-- Positive pseudointersections of decreasing sequences thin any sequence
of disjoint positive sets to a positive union of finite subsets. -/
theorem thin_disjoint_of_pseudointersections (F : Filter ℕ) (hcof : F ≤ Filter.cofinite)
    (hp : ∀ S : ℕ → Set ℕ, (∀ n, (S (n+1) \ S n).Finite) →
      (∀ n, Set.univ \ S n ∉ F) → ∃ T : Set ℕ, (∀ n, (T \ S n).Finite) ∧ Set.univ \ T ∉ F)
    (B : ℕ → Set ℕ) (hd : Pairwise fun i j => Disjoint (B i) (B j))
    (hb : ∀ n, Set.univ \ B n ∉ F) :
    ∃ T : Set ℕ, T ⊆ ⋃ n, B n ∧ (Set.univ \ T) ∉ F ∧ ∀ n, (T ∩ B n).Finite := by
  classical
  let S (n : ℕ) : Set ℕ := {x | ∃ k, n ≤ k ∧ x ∈ B k}
  have decreasing (n : ℕ) : S (n+1) ⊆ S n := by
    rintro x ⟨k, hk, hx⟩
    exact ⟨k, (Nat.le_succ _).trans hk, hx⟩
  have pos (n : ℕ) : Set.univ \ S n ∉ F := by
    intro h
    apply hb n
    apply Filter.mem_of_superset h
    rintro x ⟨_,hx⟩
    exact ⟨Set.mem_univ _, fun hxb => hx ⟨n, le_rfl, hxb⟩⟩
  obtain ⟨U, hU, hu⟩ := hp S (fun n => by simp [Set.sdiff_eq_empty.mpr (decreasing n)]) pos
  refine ⟨U ∩ S 0, ?_, ?_, ?_⟩
  · rintro x ⟨_, k, _, hk⟩
    exact Set.mem_iUnion.mpr ⟨k, hk⟩
  · intro hsmall
    apply hu
    have hexc : (U \ S 0)ᶜ ∈ F := hcof (hU 0).compl_mem_cofinite
    filter_upwards [hsmall, hexc] with x hx he
    exact ⟨Set.mem_univ _, fun hU' => hx.2 ⟨hU', Classical.byContradiction (fun hS => he ⟨hU', hS⟩)⟩⟩
  · intro n
    apply (hU (n+1)).subset
    rintro x ⟨⟨hx, _⟩, hxn⟩
    refine ⟨hx, ?_⟩
    rintro ⟨k, hk, hxk⟩
    exact Set.disjoint_left.mp (hd (Nat.ne_of_lt (lt_of_lt_of_le (Nat.lt_succ_self n) hk))) hxn hxk

/-- A selector on disjoint subpieces of distinct rows is also a selector on the
original rows, provided it lies in the union of those subpieces. -/
private theorem lift_row_selector (F : Filter ℕ) (B C : ℕ → Set ℕ)
    (disj : Pairwise fun i j => Disjoint (B i) (B j))
    (e : ℕ → ℕ) (inj : Function.Injective e) (sub : ∀ j, C j ⊆ B (e j))
    (sel : ∃ T ⊆ ⋃ j, C j, Set.univ \ T ∉ F ∧ ∀ j, (T ∩ C j).Finite) :
    ∃ T ⊆ ⋃ j, B j, Set.univ \ T ∉ F ∧ ∀ j, (T ∩ B j).Finite := by
  classical
  obtain ⟨T, hU, hp, hf⟩ := sel
  have unique {x i j : ℕ} (hx : x ∈ C j) (hb : x ∈ B i) : e j = i := by
    by_contra h
    exact (Set.disjoint_left.mp (disj h) (sub j hx) hb)
  refine ⟨T, ?_, hp, ?_⟩
  · intro x hx
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hU hx)
    exact Set.mem_iUnion.mpr ⟨e j, sub j hj⟩
  · intro i
    by_cases h : ∃ k, e k = i
    · obtain ⟨k, rfl⟩ := h
      apply (hf k).subset
      rintro x ⟨hx, hb⟩
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hU hx)
      obtain rfl := inj (unique hj hb)
      exact ⟨hx, hj⟩
    · apply Set.finite_empty.subset
      rintro x ⟨hx, hb⟩
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hU hx)
      exact (h ⟨j, unique hj hb⟩).elim

/-- It suffices to select on disjoint positive atoms and on disjoint positive
pieces each of whose positive subsets splits into two positive sets. -/
theorem homogeneous_row_selectors (F : Filter ℕ) (B : ℕ → Set ℕ)
    (disj : Pairwise fun i j => Disjoint (B i) (B j))
    (pos : ∀ i, Set.univ \ B i ∉ F)
    (atoms : ∀ C : ℕ → Set ℕ, (Pairwise fun i j => Disjoint (C i) (C j)) →
      (∀ i, Set.univ \ C i ∉ F) →
      (∀ i (D : Set ℕ), D ⊆ C i → Set.univ \ D ∈ F ∨ Set.univ \ (C i \ D) ∈ F) →
      ∃ T ⊆ ⋃ i, C i, Set.univ \ T ∉ F ∧ ∀ i, (T ∩ C i).Finite)
    (diffuse : ∀ C : ℕ → Set ℕ, (Pairwise fun i j => Disjoint (C i) (C j)) →
      (∀ i, Set.univ \ C i ∉ F) →
      (∀ i (D : Set ℕ), D ⊆ C i → Set.univ \ D ∉ F →
        ∃ E ⊆ D, Set.univ \ E ∉ F ∧ Set.univ \ (D \ E) ∉ F) →
      ∃ T ⊆ ⋃ i, C i, Set.univ \ T ∉ F ∧ ∀ i, (T ∩ C i).Finite) :
    ∃ T ⊆ ⋃ i, B i, Set.univ \ T ∉ F ∧ ∀ i, (T ∩ B i).Finite := by
  classical
  let J : Set ℕ := {i | ∃ C ⊆ B i, Set.univ \ C ∉ F ∧
    ∀ D ⊆ C, Set.univ \ D ∈ F ∨ Set.univ \ (C \ D) ∈ F}
  by_cases hj : J.Infinite
  · let g := hj.natEmbedding J
    let e : ℕ → ℕ := fun n => (g n).val
    have hi : Function.Injective e := Subtype.val_injective.comp g.injective
    have h (n : ℕ) : ∃ C ⊆ B (e n), Set.univ \ C ∉ F ∧
        ∀ D ⊆ C, Set.univ \ D ∈ F ∨ Set.univ \ (C \ D) ∈ F := (g n).property
    choose C hC hP hAtom using h
    have hd : Pairwise fun i j => Disjoint (C i) (C j) :=
      fun i j hij => (disj (hi.ne hij)).mono (hC i) (hC j)
    exact lift_row_selector F B C disj e hi hC (atoms C hd hP hAtom)
  · have hJ : Jᶜ.Infinite := (Set.not_infinite.mp hj).infinite_compl
    let g := hJ.natEmbedding Jᶜ
    let e : ℕ → ℕ := fun n => (g n).val
    have hi : Function.Injective e := Subtype.val_injective.comp g.injective
    let C : ℕ → Set ℕ := fun n => B (e n)
    have hd : Pairwise fun i j => Disjoint (C i) (C j) :=
      fun _ _ hij => disj (hi.ne hij)
    apply lift_row_selector F B C disj e hi (fun _ => Set.Subset.rfl)
    apply diffuse C hd (fun n => pos (e n))
    intro i D hD hp
    by_contra! hall
    apply (g i).property
    refine ⟨D, hD, hp, ?_⟩
    intro E hE
    by_cases he : Set.univ \ E ∈ F
    · exact Or.inl he
    · exact Or.inr (hall E hE he)

/-- A positive pseudointersection exists for every positive decreasing-mod-finite
sequence exactly when positive finite selections exist on disjoint positive rows. -/
theorem assertion_iff_disjoint_selection :
    (type_of% @OMA.S_mo_154544.main) ↔ ∀ F : Filter ℕ, IsRamseyFilter F →
  ∀ B : ℕ → Set ℕ, (Pairwise fun i j => Disjoint (B i) (B j)) →
    (∀ i, Set.univ \ B i ∉ F) →
    ∃ T ⊆ ⋃ i, B i, Set.univ \ T ∉ F ∧ ∀ i, (T ∩ B i).Finite := by
  classical
  constructor
  · intro root F hr B hd hp
    exact thin_disjoint_of_pseudointersections F hr.1 (root F hr) B hd hp
  · intro allRows F hr S hstep hpos
    by_contra hbad
    obtain ⟨row, hp, bad⟩ := rows_of_counterexample F hr.1 S hstep hpos hbad
    exact no_row_obstruction_of_selection F hr row hp bad (allRows F hr)

/-- Atomic rows: splitting a row always leaves a filter-small side. -/
def H1 : Prop := ∀ F : Filter ℕ, IsRamseyFilter F →
  ∀ B : ℕ → Set ℕ, (Pairwise fun i j => Disjoint (B i) (B j)) →
    (∀ i, Set.univ \ B i ∉ F) →
    (∀ i (D : Set ℕ), D ⊆ B i → Set.univ \ D ∈ F ∨ Set.univ \ (B i \ D) ∈ F) →
    ∃ T ⊆ ⋃ i, B i, Set.univ \ T ∉ F ∧ ∀ i, (T ∩ B i).Finite

/-- Atomless rows: every positive subpiece can be split into two positive pieces. -/
def H2 : Prop := ∀ F : Filter ℕ, IsRamseyFilter F →
  ∀ B : ℕ → Set ℕ, (Pairwise fun i j => Disjoint (B i) (B j)) →
    (∀ i, Set.univ \ B i ∉ F) →
    (∀ i (D : Set ℕ), D ⊆ B i → Set.univ \ D ∉ F →
      ∃ E ⊆ D, Set.univ \ E ∉ F ∧ Set.univ \ (D \ E) ∉ F) →
    ∃ T ⊆ ⋃ i, B i, Set.univ \ T ∉ F ∧ ∀ i, (T ∩ B i).Finite

theorem main : H1 → H2 → type_of% @OMA.S_mo_154544.main := by
  intro ha hd
  apply assertion_iff_disjoint_selection.mpr
  intro F hr B hdis hpos
  exact homogeneous_row_selectors F B hdis hpos (ha F hr) (hd F hr)

/-- Each of the two remaining assertions also follows from the original question. -/
theorem assertion_iff_atomic_and_atomless : (type_of% @OMA.S_mo_154544.main) ↔ H1 ∧ H2 := by
  constructor
  · intro root
    have h := assertion_iff_disjoint_selection.mp root
    exact ⟨fun F hr B hd hp _ => h F hr B hd hp, fun F hr B hd hp _ => h F hr B hd hp⟩
  · rintro ⟨ha, hd⟩
    exact main ha hd

/-- Failure of the registered assertion produces a maximal family of mutually
non-nearly-coherent free Q-points, all extending one Ramsey filter. -/
theorem spectrum_of_counterexample (failure : ¬ (type_of% @OMA.S_mo_154544.main)) :
    ∃ F : Filter ℕ, IsRamseyFilter F ∧
    ∃ e : Ultrafilter ℕ → Ultrafilter ℕ, Function.Injective e ∧
      (∀ u, (e u : Filter ℕ) ≤ F) ∧
      (∀ u, (e u : Filter ℕ) ≤ Filter.cofinite ∧
        ∀ b : ℕ → ℕ, (∀ n, (b ⁻¹' {n}).Finite) →
          ∃ X ∈ e u, Set.InjOn b X) ∧
      ∀ u v, u ≠ v → ∀ b : ℕ → ℕ, (∀ n, (b ⁻¹' {n}).Finite) →
        (e u).map b ≠ (e v).map b := by
  classical
  change ¬ ∀ (F : Filter ℕ), IsRamseyFilter F → ∀ S : ℕ → Set ℕ,
    (∀ n, (S (n+1) \ S n).Finite) → (∀ n, Set.univ \ S n ∉ F) →
      ∃ T : Set ℕ, (∀ n, (T \ S n).Finite) ∧ Set.univ \ T ∉ F at failure
  push Not at failure
  obtain ⟨F, hr, S, hstep, hp, no⟩ := failure
  have hbad : ¬ ∃ T : Set ℕ, (∀ n, (T \ S n).Finite) ∧ Set.univ \ T ∉ F := by
    push Not
    exact no
  obtain ⟨row, ht, hs⟩ := rows_of_counterexample F hr.1 S hstep hp hbad
  exact ⟨F, hr, positive_row_spectrum F hr row (infinitely_many_positive_rows F hr row ht hs)⟩

end OMA.R_mo_154544_R1
