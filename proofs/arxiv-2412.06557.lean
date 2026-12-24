import OMAStatements.S_arxiv_2412_06557

/-!
# Hitting undirected cycles through prescribed vertices

Bowler, Ghorbani, Gut, Jacobs and Reich, arXiv:2412.06557, Question 1.4.
Statement formalized by Sudharsan Rajendiran. Proof by @damred (Astra).

Measure a packing by the sum of its degrees on S, twice its number of
covered terminals. A vertex present in every optimum can be deleted at
a cost of one unit of coverage. Otherwise average optima avoiding each
vertex: there is slack in every degree constraint. We can perturb this
average toward any even subgraph, even one having large degrees.

The key rounding argument attaches two ports to each vertex and splits
each edge into paired half-edges. These carry a fractional perfect
matching; cuts separating two ports are automatically large enough,
and the remaining odd cuts follow from parity in each even subgraph.
We prove the requisite form of Edmonds' theorem below using Mathlib's
Tutte theorem and contraction. Thus the perturbation cannot improve the
terminal score.

Finally take an even subgraph maximal in terminal support. Its covered
terminals hit every S-cycle, because toggling a missed cycle would
increase their number. They are no more numerous than the terminals
covered by an optimal packing, by the score bound just proved.
-/

namespace CycleHit
open Classical SimpleGraph
noncomputable section

/-! ## Fractional matchings on paired darts -/

section

variable {D V : Type} [Fintype D]

/-- We work on darts to permit parallel edges and contractions without changing
the indexing type. Darts come in opposite pairs under the involution r. -/
def vol {K : Type} [AddCommMonoid K] (a : D → V) (x : D → K) (v : V) : K :=
  ∑ d, if a d = v then x d else 0

def out (r : D → D) (a : D → V) (s : Set V) (d : D) : Prop :=
  a d ∈ s ∧ a (r d) ∉ s

def cut (r : D → D) (a : D → V) (x : D → ℚ) (s : Set V) : ℚ :=
  ∑ d, if out r a s d then x d else 0

def value (w x : D → ℚ) : ℚ := ∑ d, w d * x d

def follows (y x : D → ℚ) : Prop := ∀ d, x d = 0 → y d = 0

structure Regular (r : D → D) (a : D → V) (x : D → ℚ) : Prop where
  nn : ∀ d, 0 ≤ x d
  sym : ∀ d, x (r d) = x d
  loop : ∀ d, a d = a (r d) → x d = 0
  row : ∀ v, vol a x v = 1

structure Frac (r : D → D) (a : D → V) (x : D → ℚ) : Prop extends Regular r a x where
  odd : ∀ s : Set V, Odd s.ncard → 1 ≤ cut r a x s

structure Mat (r : D → D) (a : D → V) (x : D → ℚ) : Prop extends Regular r a x where
  bit : ∀ d, x d = 0 ∨ x d = 1

def Rounds (r : D → D) (a : D → V) (x : D → ℚ) : Prop :=
  ∀ w : D → ℚ, ∃ y, Mat r a y ∧ follows y x ∧ value w x ≤ value w y

variable {r : D → D} {a : D → V} {x y : D → ℚ}

theorem flip_sum (hr : Function.Involutive r) (f : D → ℚ) :
    ∑ d, f (r d) = ∑ d, f d :=
  Fintype.sum_equiv (Equiv.ofBijective r hr.bijective) _ _ fun _ => rfl

theorem Regular.cut_compl (hx : Regular r a x) (hr : Function.Involutive r) (s : Set V) :
    cut r a x sᶜ = cut r a x s := by
  unfold cut
  rw [← flip_sum hr]
  apply Finset.sum_congr rfl
  intro d _
  simp [out, hr d, hx.sym, and_comm]
  by_cases H : a d ∈ s ∧ a (r d) ∉ s <;> simp only [H, if_false]

theorem Regular.cut_single (hx : Regular r a x) (v : V) : cut r a x {v} = 1 := by
  rw [← hx.row v]
  apply Finset.sum_congr rfl
  intro d _
  by_cases hh : a d = a (r d)
  · simp [hx.loop d hh]
  · by_cases hd : a d = v
    · have ht : a (r d) ≠ v := by exact fun e => hh (hd.trans e.symm)
      simp [out, hd, ht]
    · simp [out, hd]

theorem Regular.le_one (hx : Regular r a x) (d : D) : x d ≤ 1 := by
  have h := Finset.single_le_sum (s := Finset.univ)
    (f := fun i => if a i = a d then x i else 0)
    (fun i _ => by split <;> [exact hx.nn i; exact le_rfl]) (Finset.mem_univ d)
  rw [← hx.row (a d)]
  simpa [vol] using h

theorem Frac.even [Finite V] (hx : Frac r a x) : Even (Nat.card V) := by
  by_contra h
  have hc := hx.odd Set.univ (by rw [Set.ncard_univ]; exact Nat.not_even_iff_odd.mp h)
  simp [cut, out] at hc
  norm_num at hc

theorem Regular.support_eq (hx : Regular r a x) (hy : Regular r a y)
    (hxy : ∀ d, y d ≤ x d) (d : D) : x d = y d := by
  have hh := (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ)
    (f := fun i => if a i = a d then x i - y i else 0)
    (fun i _ => by split <;> [exact sub_nonneg.mpr (hxy i); exact le_rfl])).mp
  have h : vol a x (a d) - vol a y (a d) = 0 := by rw [hx.row, hy.row, sub_self]
  unfold vol at h
  rw [← Finset.sum_sub_distrib] at h
  have he (i : D) : (if a i = a d then x i else 0) - (if a i = a d then y i else 0) =
      (if a i = a d then x i - y i else 0) := by split <;> simp
  simp only [he] at h
  simpa [sub_eq_zero] using hh h d (Finset.mem_univ _)

theorem vol_eq_one_of_unique (a : D → V) (x : D → ℚ) (v : V)
    (d : D) (hd : a d = v) (hx : x d = 1)
    (hs : ∀ i, a i = v → x i ≠ 0 → i = d) : vol a x v = 1 := by
  unfold vol
  rw [Fintype.sum_eq_single d]
  · simp [hd,hx]
  · intro i hi
    by_cases he : a i = v
    · simp [show x i = 0 from by_contra (fun hh => hi (hs i he hh))]
    · simp [he]

theorem Mat.unique (h : Mat r a x) (d : D) (hd : x d = 1)
    (i : D) (he : a i = a d) (hi : x i ≠ 0) : i = d := by
  by_contra hne
  have hh : (∑ k ∈ ({i,d} : Finset D), if a k = a d then x k else 0) ≤ 1 := by
    rw [← h.row (a d)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (by intro k _ _; split <;> [exact h.nn _; exact le_rfl])
  simp [hne, he, hd, (h.bit i).resolve_left hi] at hh
  norm_num at hh

end

/-! ## Tutte on the positive support -/

section

variable {D V : Type} [Fintype D]

variable {r : D → D} {a : D → V} {x : D → ℚ}

/-- The support, ignoring multiplicities. -/
def suppGraph (hr : Function.Involutive r) (a : D → V) {x : D → ℚ}
    (hx : Regular r a x) : SimpleGraph V where
  Adj u v := ∃ d, a d = u ∧ a (r d) = v ∧ 0 < x d
  symm := by
    refine ⟨?_⟩
    rintro u v ⟨d, rfl, rfl, hp⟩
    exact ⟨r d, rfl, congrArg a (hr d), by rwa [hx.sym]⟩
  loopless := by
    refine ⟨?_⟩
    rintro u ⟨d, rfl, he, hp⟩
    exact (ne_of_gt hp) (hx.loop d he.symm)

/-- Tutte's criterion follows by summing the odd-cut inequalities over components. -/
theorem Frac.matching [Finite V] (hx : Frac r a x) (hr : Function.Involutive r) :
    ∃ M : (suppGraph hr a hx.toRegular).Subgraph, M.IsPerfectMatching := by
  let G := suppGraph hr a hx.toRegular
  apply SimpleGraph.tutte.mpr
  intro u hu
  let H : G.Subgraph := Subgraph.deleteVerts ⊤ u
  let C := H.coe.oddComponents
  let _ : Fintype C := Fintype.ofFinite _
  let _ : Fintype u := Fintype.ofFinite _
  let B : C → Set V := fun c => Subtype.val '' c.val.supp
  have hc (c : C) : 1 ≤ cut r a x (B c) := by
    apply hx.odd
    unfold B
    rw [Set.ncard_image_of_injective _ Subtype.val_injective]
    exact c.property
  have one (d : D) {c e : C} (hc : a d ∈ B c) (he : a d ∈ B e) : c = e := by
    obtain ⟨v, hv, h'⟩ := hc
    obtain ⟨w, hw, hw'⟩ := he
    have : v = w := Subtype.val_injective (h'.trans hw'.symm)
    subst w
    exact Subtype.ext (ConnectedComponent.eq_of_common_vertex hv hw)
  have outside (d : D) (c : C) (hd : out r a (B c) d) (hp : 0 < x d) : a (r d) ∈ u := by
    obtain ⟨⟨v, hv, he⟩, hn⟩ := hd
    by_contra hnot
    let w : H.verts := ⟨a (r d), by exact ⟨Set.mem_univ _, hnot⟩⟩
    have hadj : H.coe.Adj v w := by
      exact ⟨v.property, w.property, show G.Adj v.val w.val from ⟨d, he.symm, rfl, hp⟩⟩
    exact hn ⟨w, (c.val.mem_supp_congr_adj hadj).mp hv, rfl⟩
  have hsum (d : D) : (∑ c : C, if out r a (B c) d then x d else 0) ≤
      ∑ v : u, if a (r d) = v.val then x d else 0 := by
    by_cases he : x d = 0
    · simp [he]
    by_cases h : ∃ c : C, out r a (B c) d
    · obtain ⟨c,hc⟩ := h
      rw [Fintype.sum_eq_single c, if_pos hc]
      · let v : u := ⟨a (r d), outside d c hc (lt_of_le_of_ne (hx.nn d) (Ne.symm he))⟩
        have le := Finset.single_le_sum (s := Finset.univ) (a := v)
          (f := fun i : u => if a (r d) = i.val then x d else 0)
          (fun i _ => by split <;> [exact hx.nn _; exact le_rfl]) (Finset.mem_univ _)
        simpa [v] using le
      · intro c' hne
        exact if_neg (fun h' => hne (one _ h'.1 hc.1))
    · push Not at h
      simp only [if_neg (h _), Finset.sum_const_zero]
      exact Finset.sum_nonneg (by intro v _; split <;> [exact hx.nn _; exact le_rfl])
  have hs (v : u) : (∑ d, if a (r d) = v.val then x d else 0) = 1 := by
    rw [← hx.row v.val]
    unfold vol
    rw [← flip_sum hr (fun d => if a d = v.val then x d else 0)]
    simp only [hx.sym]
  have hl : (Fintype.card C : ℚ) ≤ Fintype.card u := calc
    _ = ∑ _c : C, (1 : ℚ) := by simp
    _ ≤ ∑ c : C, cut r a x (B c) := Finset.sum_le_sum (fun c _ => hc c)
    _ = ∑ d, ∑ c : C, if out r a (B c) d then x d else 0 := by
      unfold cut; rw [Finset.sum_comm]
    _ ≤ ∑ d, ∑ v : u, if a (r d) = v.val then x d else 0 :=
      Finset.sum_le_sum (fun d _ => hsum d)
    _ = ∑ v : u, ∑ d, if a (r d) = v.val then x d else 0 := Finset.sum_comm
    _ = _ := by simp [hs]
  have hh : Fintype.card C ≤ Fintype.card u := by exact_mod_cast hl
  apply (not_lt_of_ge hh)
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
  exact hu

end

/-! ## Choosing the parallel-edge representatives -/

section

variable {D V : Type} [Fintype D]

variable {r : D → D} {a : D → V} {x : D → ℚ}

/-- Lift a perfect matching of the support to opposite pairs of darts. -/
theorem Frac.supported [Fintype V] (hx : Frac r a x) (hr : Function.Involutive r) :
    ∃ y, Mat r a y ∧ follows y x := by
  obtain ⟨M,hM⟩ := hx.matching hr
  let h := Subgraph.isPerfectMatching_iff.mp hM
  choose p hp hunique using fun u => (h u).exists.elim fun v hv =>
    show ∃ v, M.Adj u v ∧ ∀ w, M.Adj u w → w = v from
      ⟨v, hv, fun w hw => (h u).unique hw hv⟩
  have pp (u : V) : p (p u) = u := (hunique (p u) u (hp u).symm).symm
  have pn (u : V) : u ≠ p u := (M.adj_sub (hp u)).ne
  choose q hq hq' hpos using fun u =>
    show ∃ d, a d = u ∧ a (r d) = p u ∧ 0 < x d from M.adj_sub (hp u)
  let i := Fintype.equivFin V
  let t : V → D := fun v => if i v < i (p v) then q v else r (q (p v))
  have ta (v : V) : a (t v) = v := by unfold t; split <;> simp [hq, hq', pp]
  have tp (v : V) : 0 < x (t v) := by unfold t; split <;> simp [hpos, hx.sym]
  have tr (v : V) : t (p v) = r (t v) := by
    have hn : i v ≠ i (p v) := i.injective.ne (pn _)
    unfold t
    rw [pp]
    rcases lt_or_gt_of_ne hn with hv|hv
    · simp [hv, not_lt.mpr hv.le]
    · simp [hv, not_lt.mpr hv.le, hr _]
  let y := fun d => if d = t (a d) then (1 : ℚ) else 0
  have hs : follows y x := by
    intro d hd
    apply if_neg
    intro hh
    exact (ne_of_gt (tp (a d))) ((congrArg x hh).symm.trans hd)
  have back (d : D) (h : d = t (a d)) : r d = t (a (r d)) := by
    have hh := (congrArg r h).trans (tr _).symm
    conv_rhs => rw [hh, ta]
    exact hh
  refine ⟨y, ⟨⟨?_, ?_, fun d h => hs d (hx.loop d h), ?_⟩, ?_⟩, hs⟩
  · intro d; unfold y; split <;> norm_num
  · intro d
    have iff : r d = t (a (r d)) ↔ d = t (a d) :=
      ⟨fun h => by simpa only [hr d] using back _ h, back _⟩
    simp only [y, iff]
  · intro v
    apply vol_eq_one_of_unique a y v (t v) (ta v) (by simp [y, ta])
    intro d hd hn
    by_contra he
    exact hn (by simp [y,hd,he])
  · intro d; unfold y; split <;> simp

end

/-! ## Contracting the complement of an odd set -/

section

variable {D V : Type} [Fintype D]

variable {r : D → D} {a : D → V} {x y : D → ℚ}

/-- Keep the vertices in s, shrink the rest to a new vertex. -/
def a_mapping (s : Set V) (v : V) : Option s :=
  if h : v ∈ s then some ⟨v, h⟩ else none

def shrink (s : Set V) (a : D → V) (d : D) : Option s :=
  a_mapping s (a d)

def restrictMass (r : D → D) (s : Set V) (a : D → V) (x : D → ℚ) (d : D) : ℚ :=
  if a d ∈ s ∨ a (r d) ∈ s then x d else 0

variable {s : Set V}

omit [Fintype D] in
theorem shrink_none (s : Set V) (a : D → V) (d : D) :
    shrink s a d = none ↔ a d ∉ s := by
  unfold shrink a_mapping; split <;> simp_all

omit [Fintype D] in
theorem shrink_some (s : Set V) (a : D → V) (d : D) (v : s) :
    shrink s a d = some v ↔ a d = v.val := by
  unfold shrink a_mapping
  split
  · simp [Subtype.ext_iff]
  · rename_i hn
    have hh : a d ≠ v.val := fun he => hn (he ▸ v.property)
    simp [hh]

theorem vol_shrink_some (s : Set V) (a : D → V) (y : D → ℚ) (v : s) :
    vol (shrink s a) y (some v) = vol a y v.val := by
  unfold vol
  apply Finset.sum_congr rfl
  intro d _
  by_cases h : a d = v.val <;> simp [shrink_some,h]

omit [Fintype D] in
theorem restrictMass_mem (r : D → D) (x : D → ℚ) {d : D} (hd : a d ∈ s) :
    restrictMass r s a x d = x d := by simp [restrictMass, hd]

theorem Frac.restrict_regular (hx : Frac r a x) (hr : Function.Involutive r)
    (ht : cut r a x s = 1) : Regular r (shrink s a) (restrictMass r s a x) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d; unfold restrictMass; split <;> [exact hx.nn d; exact le_rfl]
  · intro d
    by_cases hp : a d ∈ s <;> by_cases hq : a (r d) ∈ s <;>
      simp [restrictMass, hr d, hx.sym,hp,hq]
  · intro d he
    by_cases hd : a d ∈ s
    · have hh : a (r d) = a d :=
        (shrink_some s a _ ⟨a d,hd⟩).mp (he.symm.trans (by simp [shrink,a_mapping,hd]))
      rw [restrictMass_mem r x hd]
      exact hx.loop d hh.symm
    · have hn := (shrink_none s a (r d)).mp (he.symm.trans ((shrink_none s a d).mpr hd))
      simp [restrictMass,hd,hn]
  · rintro (_|v)
    · rw [← ht, ← hx.cut_compl hr s]
      apply Finset.sum_congr rfl
      intro d _
      simp only [shrink_none, out, Set.mem_compl_iff, restrictMass]
      split_ifs <;> first | rfl | tauto
    · rw [vol_shrink_some, ← hx.row v.val]
      apply Finset.sum_congr rfl
      intro d _
      by_cases hh : a d = v.val
      · rw [restrictMass_mem r x (show a d ∈ s from hh ▸ v.property)]
      · simp [hh]

theorem restrict_cut (r : D → D) (s : Set V) (a : D → V) (x : D → ℚ)
    (t : Set (Option s)) :
    cut r (shrink s a) (restrictMass r s a x) t = cut r a x (a_mapping s ⁻¹' t) := by
  apply Finset.sum_congr rfl
  intro d _
  change (if out r (shrink s a) t d then restrictMass r s a x d else 0) =
    if out r (shrink s a) t d then x d else 0
  by_cases h : a d ∈ s ∨ a (r d) ∈ s
  · simp [restrictMass,h]
  · push Not at h
    simp [out, (shrink_none s a d).mpr h.1, (shrink_none s a (r d)).mpr h.2]

theorem Frac.contract [Finite V] (hx : Frac r a x) (hr : Function.Involutive r)
    (ht : cut r a x s = 1) (ho : Odd s.ncard) :
    Frac r (CycleHit.shrink s a) (restrictMass r s a x) := by
  have hreg := hx.restrict_regular hr ht
  have ek : Even (Nat.card (Option s)) := by
    let _ : Fintype s := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card,Fintype.card_option,← Nat.card_eq_fintype_card]
    exact Nat.even_add_one.mpr (Nat.not_even_iff_odd.mpr ho)
  have base (t : Set (Option s)) (ht : Odd t.ncard) (hn : none ∉ t) :
      1 ≤ cut r (CycleHit.shrink s a) (restrictMass r s a x) t := by
    rw [restrict_cut]
    apply hx.odd
    have he : a_mapping s ⁻¹' t = Subtype.val '' (some ⁻¹' t : Set s) := by
      ext v
      by_cases hv : v ∈ s
      · constructor
        · intro h
          exact ⟨⟨v,hv⟩, by simpa [a_mapping,hv] using h, rfl⟩
        · rintro ⟨w,hw,rfl⟩
          simpa [a_mapping,w.property] using hw
      · simp [a_mapping,hv,hn]
    have he' : some '' (some ⁻¹' t : Set s) = t := by
      ext v
      cases v <;> simp [hn]
    rw [he, Set.ncard_image_of_injective _ Subtype.val_injective,
      ← Set.ncard_image_of_injective _ (show Function.Injective (@some s) from
        fun _ _ he => Option.some.inj he), he']
    exact ht
  refine ⟨hreg, fun t hodd => ?_⟩
  by_cases h : none ∈ t
  · rw [← hreg.cut_compl hr t]
    exact base _ ((Set.odd_ncard_compl_iff ek t).mpr hodd) (by simpa)
  · exact base t hodd h

end

/-! ## Conditional optimum on a side of a tight cut -/

section

variable {D V : Type} [Fintype D]

variable {r : D → D} {a : D → V} {x y : D → ℚ} {s : Set V}

theorem finite_bits (P : Set (D → ℚ)) (h : ∀ y ∈ P, ∀ d, y d = 0 ∨ y d = 1) :
    P.Finite := by
  apply Set.Finite.of_injOn (f := fun y => {d | y d = 1})
    (t := Set.univ) (fun _ _ => Set.mem_univ _) _ (Set.finite_univ)
  intro x hx y hy e
  funext d
  have hiff : x d = 1 ↔ y d = 1 := Set.ext_iff.mp e d
  rcases h x hx d with ha | ha
  · rcases h y hy d with hb | hb
    · exact ha.trans hb.symm
    · exact False.elim (zero_ne_one (ha.symm.trans (hiff.mpr hb)))
  · exact ha.trans (hiff.mp ha).symm

def side (s : Set V) (a : D → V) (w x : D → ℚ) : ℚ :=
  ∑ d, if a d ∈ s then w d * x d else 0

def bound (r : D → D) (s : Set V) (a : D → V) (m x : D → ℚ) : ℚ :=
  ∑ d, if out r a s d then m d * x d else 0

theorem Mat.bound_eq (hr : Function.Involutive r)
    (hy : Mat r (shrink s a) y) {d : D} (hd : out r a s d) (hh : y d = 1)
    (m : D → ℚ) : bound r s a m y = m d := by
  unfold bound
  rw [Fintype.sum_eq_single d]
  · simp [hd,hh]
  intro i hi
  by_cases h : out r a s i
  · have he : shrink s a (r i) = shrink s a (r d) :=
      ((shrink_none _ _ _).mpr h.2).trans ((shrink_none _ _ _).mpr hd.2).symm
    have ih : y i = 0 := by
      by_contra hn
      exact hi (hr.injective (hy.unique (r d) (by rw [hy.sym,hh]) _ he (by rwa [hy.sym])))
    simp [ih]
  · simp [h]

theorem Mat.crosses (hr : Function.Involutive r)
    (hy : Mat r (shrink s a) y) : ∃ d, out r a s d ∧ y d = 1 := by
  have h0 := hy.row none
  unfold vol at h0
  obtain ⟨d,_,hd⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (h0.trans_ne one_ne_zero)
  split at hd
  · rename_i he
    have hh : shrink s a (r d) ≠ none := fun e => hd (hy.loop d (he.trans e.symm))
    have hm : a (r d) ∈ s := by_contra (fun hn => hh ((shrink_none _ _ _).mpr hn))
    exact ⟨r d, ⟨hm, by rw [hr d]; exact (shrink_none _ _ _).mp he⟩,
      (hy.sym d).trans ((hy.bit d).resolve_left hd)⟩
  · exact False.elim (hd rfl)

def ChoiceAt (r : D → D) (s : Set V) (a : D → V) (x : D → ℚ) (d : D) (y : D → ℚ) : Prop :=
  Mat r (shrink s a) y ∧ follows y (restrictMass r s a x) ∧ y d = 1

theorem choose_side (hs : Rounds r (shrink s a) (restrictMass r s a x))
    (w : D → ℚ) (d : D) :
    ∃ y, out r a s d → 0 < x d →
      ChoiceAt r s a x d y ∧ ∀ z, ChoiceAt r s a x d z → side s a w z ≤ side s a w y := by
  by_cases hh : out r a s d ∧ 0 < x d
  · obtain ⟨y,hy,hf,hv⟩ := hs (fun i => if d = i then 1 else 0)
    simp [value, restrictMass_mem r x hh.1.1] at hv
    have h1 : y d = 1 := (hy.bit d).resolve_left (ne_of_gt (lt_of_lt_of_le hh.2 hv))
    have fin : {y | ChoiceAt r s a x d y}.Finite :=
      finite_bits _ (fun _ h => h.1.bit)
    obtain ⟨z, hz, hm⟩ := Set.exists_max_image _ (side s a w) fin ⟨y, hy,hf,h1⟩
    exact ⟨z,fun _ _ => ⟨hz,hm⟩⟩
  · exact ⟨x,fun hd hx => False.elim (hh ⟨hd,hx⟩)⟩

theorem side_bound (hx : Frac r a x) (hr : Function.Involutive r)
    (hs : Rounds r (shrink s a) (restrictMass r s a x))
    (w : D → ℚ) :
    ∃ Y : D → D → ℚ, (∀ d, out r a s d → 0 < x d → ChoiceAt r s a x d (Y d)) ∧
      side s a w x ≤ bound r s a (fun d => side s a w (Y d)) x := by
  choose Y hY using choose_side hs w
  refine ⟨Y, fun d hd hp => (hY d hd hp).1, ?_⟩
  let m := fun d => side s a w (Y d)
  let f := fun d => (if a d ∈ s then w d else 0) - (if out r a s d then m d else 0)
  have he (z : D → ℚ) : value f z = side s a w z - bound r s a m z := by
    unfold value side bound
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro d _
    simp [f, sub_mul, ite_mul]
  obtain ⟨z,hz,hf,hv⟩ := hs f
  have hxe : value f (restrictMass r s a x) = value f x := by
    apply Finset.sum_congr rfl
    intro d _
    by_cases hd : a d ∈ s
    · rw [restrictMass_mem r x hd]
    · simp [f,hd,out]
  obtain ⟨d,hd,hd'⟩ := hz.crosses hr
  have hp : 0 < x d := lt_of_le_of_ne (hx.nn d) (by
    intro h
    have he : restrictMass r s a x d = 0 := (restrictMass_mem r x hd.1).trans h.symm
    exact zero_ne_one ((hf d he).symm.trans hd'))
  have hle : side s a w z ≤ m d := (hY d hd hp).2 z ⟨hz,hf,hd'⟩
  rw [hxe, he, he, Mat.bound_eq hr hz hd hd'] at hv
  exact sub_nonpos.mp (hv.trans (sub_nonpos.mpr hle))

end

/-! ## Gluing across a tight cut -/

section

variable {D V : Type} [Fintype D]

variable {r : D → D} {a : D → V} {x : D → ℚ} {s : Set V}

omit [Fintype D] in
theorem out_compl (hr : Function.Involutive r) (a : D → V) (s : Set V) (d : D) :
    out r a sᶜ (r d) ↔ out r a s d := by simp [out, hr d, and_comm]

theorem ChoiceAt.exact {d : D} {y : D → ℚ} (hy : ChoiceAt r s a x d y)
    (hr : Function.Involutive r) (hd : out r a s d)
    {i : D} (hi : out r a s i) : y i = if i = d then 1 else 0 := by
  split
  · rename_i h; rw [h]; exact hy.2.2
  rename_i h
  by_contra hn
  have he : shrink s a (r i) = shrink s a (r d) :=
    ((shrink_none _ _ _).mpr hi.2).trans ((shrink_none _ _ _).mpr hd.2).symm
  exact h (hr.injective (hy.1.unique (r d) (by rw [hy.1.sym]; exact hy.2.2) _
    he (by rwa [hy.1.sym])))

theorem splice (hx : Frac r a x) (hr : Function.Involutive r)
    {y z : D → ℚ} {d : D} (hd : out r a s d)
    (hy : ChoiceAt r s a x d y) (hz : ChoiceAt r sᶜ a x (r d) z) (w : D → ℚ) :
    ∃ u, Mat r a u ∧ follows u x ∧ value w u = side s a w y + side sᶜ a w z := by
  let u := fun i => if a i ∈ s then y i else z i
  have hn : follows u x := by
    intro i hi
    unfold u; split
    · exact hy.2.1 i (by simp [restrictMass,hi])
    · exact hz.2.1 i (by simp [restrictMass,hi])
  have he (i : D) (hi : out r a s i) : u (r i) = u i := by
    simp only [u, hi.1, hi.2, if_true, if_false]
    rw [hz.exact hr ((out_compl hr _ _ _).mpr hd) ((out_compl hr _ _ _).mpr hi),
      hy.exact hr hd hi]
    simp [hr.injective.eq_iff]
  refine ⟨u, ⟨⟨?_, ?_, fun i h => hn i (hx.loop i h), ?_⟩, ?_⟩, hn, ?_⟩
  · intro i; unfold u; split <;> [exact hy.1.nn i; exact hz.1.nn i]
  · intro i
    by_cases h : a i ∈ s <;> by_cases h' : a (r i) ∈ s
    · simp [u,h,h',hy.1.sym]
    · exact he i ⟨h,h'⟩
    · simpa only [hr i] using (he (r i) ⟨h',by rwa [hr i]⟩).symm
    · simp [u,h,h',hz.1.sym]
  · intro v
    by_cases h : v ∈ s
    · have hv := hy.1.row (some ⟨v,h⟩)
      rw [vol_shrink_some] at hv
      rw [← hv]; apply Finset.sum_congr rfl; intro i _
      by_cases hi : a i = v <;> simp [u,hi,h]
    · have hv := hz.1.row (some ⟨v,h⟩)
      rw [vol_shrink_some] at hv
      rw [← hv]; apply Finset.sum_congr rfl; intro i _
      by_cases hi : a i = v <;> simp [u,hi,h]
  · intro i; unfold u; split <;> [exact hy.1.bit i; exact hz.1.bit i]
  · unfold value side; rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i _
    by_cases hi : a i ∈ s <;> simp [u,hi]

theorem average_crossing (hx : Frac r a x) (hr : Function.Involutive r)
    (ht : cut r a x s = 1) (w m n : D → ℚ)
    (hm : side s a w x ≤ bound r s a m x)
    (hn : side sᶜ a w x ≤ bound r sᶜ a n x) :
    ∃ d, out r a s d ∧ 0 < x d ∧ value w x ≤ m d + n (r d) := by
  have hv : value w x = side s a w x + side sᶜ a w x := by
    unfold value side
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro d _
    by_cases h : a d ∈ s <;> simp [h]
  have hb : bound r sᶜ a n x = bound r s a (fun i => n (r i)) x := by
    unfold bound
    rw [← flip_sum hr]
    apply Finset.sum_congr rfl; intro d _
    by_cases hd : out r a s d <;> simp [out_compl hr a s d, hd, hx.sym]
  rw [hb] at hn
  have he : ∃ d, out r a s d ∧ 0 < x d := by
    by_contra! h
    have hh : cut r a x s = 0 := by
      apply Finset.sum_eq_zero
      intro d _
      split
      · rename_i hd; exact le_antisymm (h d hd) (hx.nn d)
      · rfl
    exact zero_ne_one (hh.symm.trans ht)
  obtain ⟨i,hi,hip⟩ := he
  by_contra! h
  suffices bound r s a m x + bound r s a (fun i => n (r i)) x < value w x * cut r a x s by
    rw [ht, mul_one] at this
    exact this.not_ge (hv.trans_le (add_le_add hm hn))
  unfold bound cut
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_lt_sum
  · intro d _
    by_cases hd : out r a s d
    · by_cases hp : 0 < x d
      · simp only [hd, if_true, ← add_mul]
        exact (mul_lt_mul_of_pos_right (h d hd hp) hp).le
      · simp [le_antisymm (le_of_not_gt hp) (hx.nn d)]
    · simp [hd]
  · refine ⟨i,Finset.mem_univ _,?_⟩
    simp only [hi,if_true,← add_mul]
    exact mul_lt_mul_of_pos_right (h i hi hip) hip

theorem tight_round (hx : Frac r a x) (hr : Function.Involutive r)
    (ht : cut r a x s = 1)
    (hs : Rounds r (shrink s a) (restrictMass r s a x))
    (hs' : Rounds r (shrink sᶜ a) (restrictMass r sᶜ a x)) : Rounds r a x := by
  intro w
  obtain ⟨Y,hY,hm⟩ := side_bound hx hr hs w
  obtain ⟨Z,hZ,hn⟩ := side_bound hx hr hs' w
  obtain ⟨d,hd,hp,hv⟩ := average_crossing hx hr ht w _ _ hm hn
  obtain ⟨u,hu,hf,he⟩ := splice hx hr hd (hY d hd hp)
    (hZ (r d) ((out_compl hr _ _ _).mpr hd) (by rwa [hx.sym])) w
  exact ⟨u,hu,hf,hv.trans_eq he.symm⟩

end

/-! ## Maximum supported subtraction -/

section

variable {D V : Type} [Fintype D]

variable {r : D → D} {a : D → V} {x m : D → ℚ}

def Proper (r : D → D) (a : D → V) (x : D → ℚ) : Prop :=
  ∃ s : Set V, Odd s.ncard ∧ cut r a x s = 1 ∧ 1 < s.ncard ∧ 1 < sᶜ.ncard

/-- Slacks at a dart (nonnegativity) or at an odd set. -/
abbrev Label (D V : Type) := D ⊕ {s : Set V // Odd s.ncard}

def slack (r : D → D) (a : D → V) (x : D → ℚ) : Label D V → ℚ
  | .inl d => x d
  | .inr s => cut r a x s.val - 1

theorem proper_of_cut [Finite V] (hx : Frac r a x) (hr : Function.Involutive r)
    (hm : Mat r a m) {s : Set V} (ho : Odd s.ncard) (ht : cut r a x s = 1)
    (hg : 1 < cut r a m s) : Proper r a x := by
  have one (b : Set V) (hb : Odd b.ncard) (h : 1 < cut r a m b) : 1 < b.ncard := by
    have hp := hb.pos
    by_contra! hn
    obtain ⟨v, hv⟩ := Set.ncard_eq_one.mp (show b.ncard = 1 by omega)
    rw [hv, hm.cut_single] at h
    exact lt_irrefl _ h
  exact ⟨s,ho,ht,one s ho hg, one sᶜ ((Set.odd_ncard_compl_iff hx.even _).mpr ho)
    (by rwa [hm.cut_compl hr])⟩

theorem small_mass (hx : Frac r a x) (hm : Mat r a m)
    {w : D → ℚ} (hw : value w m < value w x) : ∃ d, x d < m d := by
  by_contra! hh
  have he : x = m := funext (hx.support_eq hm.toRegular hh)
  rw [he] at hw
  exact lt_irrefl _ hw

theorem subtract_ratio [Finite V] (hx : Frac r a x) (hr : Function.Involutive r)
    (hm : Mat r a m) (hf : follows m x) {w : D → ℚ} (hw : value w m < value w x)
    (hn : ¬ Proper r a x) :
    ∃ δ : ℚ, 0 < δ ∧ δ < 1 ∧
      (∀ i, δ * slack r a m i ≤ slack r a x i) ∧
      ∃ j, 0 < slack r a m j ∧ δ * slack r a m j = slack r a x j := by
  let g := slack r a m
  let f := slack r a x
  have nn (i : Label D V) : 0 ≤ f i := by
    rcases i with d | s
    · exact hx.nn d
    · exact sub_nonneg.mpr (hx.odd _ s.property)
  have pos (i : Label D V) (hi : 0 < g i) : 0 < f i := by
    apply lt_of_le_of_ne (nn i)
    intro he
    rcases i with d|s
    · exact (ne_of_gt hi) (hf d he.symm)
    · exact hn (proper_of_cut hx hr hm s.property (sub_eq_zero.mp he.symm) (sub_pos.mp hi))
  obtain ⟨d,hd⟩ := small_mass hx hm hw
  have dm : 0 < g (.inl d) := (hx.nn d).trans_lt hd
  let choices := {i | 0 < g i}
  obtain ⟨j, hj, hmin⟩ := Set.exists_min_image choices (fun i => f i / g i)
    (Set.toFinite _) ⟨.inl d, dm⟩
  change 0 < g j at hj
  let δ := f j / g j
  have hδ : 0 < δ := div_pos (pos j hj) hj
  refine ⟨δ, hδ, (hmin (.inl d) dm).trans_lt ((div_lt_one dm).mpr hd), ?_, j, hj,
    div_mul_cancel₀ _ (ne_of_gt hj)⟩
  intro i
  by_cases hi : 0 < g i
  · exact (le_div_iff₀ hi).mp (hmin i hi)
  · exact (mul_nonpos_of_nonneg_of_nonpos hδ.le (not_lt.mp hi)).trans (nn i)

def resid (x m : D → ℚ) (δ : ℚ) (d : D) : ℚ :=
  (x d - δ * m d) / (1 - δ)

theorem resid_slack (r : D → D) (a : D → V) (x m : D → ℚ) (δ : ℚ)
    (i : Label D V) (hd : δ < 1) :
    slack r a (resid x m δ) i = (slack r a x i - δ * slack r a m i) / (1 - δ) := by
  rcases i with d | s
  · rfl
  simp only [slack]
  have he : cut r a (resid x m δ) s.val =
      (cut r a x s.val - δ * cut r a m s.val) / (1 - δ) := by
    unfold cut
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : out r a s.val i <;> simp [hi,resid]
  rw [he]
  have hh : 1 - δ ≠ 0 := ne_of_gt (sub_pos.mpr hd)
  field_simp
  ring

end

/-! ## The residual fractional matching -/

section

variable {D V : Type} [Fintype D]

variable {r : D → D} {a : D → V} {x m : D → ℚ}

theorem residual [Finite V] (hx : Frac r a x) (hr : Function.Involutive r)
    (hm : Mat r a m) (hf : follows m x) {w : D → ℚ} (hw : value w m < value w x)
    (hn : ¬ Proper r a x) :
    ∃ y, Frac r a y ∧ follows y x ∧ value w x ≤ value w y ∧
      (Proper r a y ∨ {d | y d ≠ 0}.ncard < {d | x d ≠ 0}.ncard) := by
  obtain ⟨δ,hp,hd,hl,j,hj,he⟩ := subtract_ratio hx hr hm hf hw hn
  let y := resid x m δ
  have pp : 0 < 1 - δ := by linarith
  have hsl (i : Label D V) : 0 ≤ slack r a y i := by
    unfold y
    rw [resid_slack r a x m δ i hd]
    exact div_nonneg (sub_nonneg.mpr (hl _)) pp.le
  have hyx : follows y x := by
    intro d h
    simp [y,resid,h,hf d h]
  have hy : Frac r a y := by
    refine ⟨⟨fun d => hsl (.inl d), ?_, fun d hh => hyx d (hx.loop d hh), ?_⟩,
      fun s ho => sub_nonneg.mp (hsl (.inr ⟨s,ho⟩))⟩
    · intro d; simp [y,resid,hx.sym,hm.sym]
    intro v
    have hrow : vol a y v = (vol a x v - δ * vol a m v) / (1 - δ) := by
      unfold vol
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
      apply Finset.sum_congr rfl; intro i _
      by_cases hi : a i = v <;> simp [hi,y,resid]
    rw [hrow,hx.row,hm.row,mul_one,div_self pp.ne']
  have hv : value w y = (value w x - δ * value w m) / (1 - δ) := by
    unfold value
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
    apply Finset.sum_congr rfl; intro i _
    unfold y resid
    ring
  have h0 : slack r a y j = 0 := by
    unfold y
    rw [resid_slack r a x m δ j hd, he, sub_self,zero_div]
  refine ⟨y,hy,hyx,?_,?_⟩
  · rw [hv]
    exact (le_div_iff₀ pp).mpr (by nlinarith)
  · rcases j with d|s
    · right
      apply Set.ncard_lt_ncard (ht := Set.toFinite _)
      refine ⟨fun i hi hh => hi (hyx i hh), fun hh => ?_⟩
      have hn : x d ≠ 0 := fun h => (ne_of_gt hj) (hf d h)
      exact hh hn h0
    · left
      exact proper_of_cut hy hr hm s.property (sub_eq_zero.mp h0) (sub_pos.mp hj)

end

/-! ## The perfect matching polytope -/

section

variable {D V : Type} [Fintype D]

/-- Edmonds' theorem in the precise form we need. Contract a proper tight
odd cut on both sides, coupling through the unique crossing. In the absence
of such a cut, subtract as much as possible of a supported matching. -/
theorem rounding (r : D → D) (hr : Function.Involutive r) (n : ℕ) :
    ∀ (W : Type) [Fintype W] (a : D → W) (x : D → ℚ),
      Nat.card W = n → Frac r a x → Rounds r a x := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro W inst a
    have tight (x : D → ℚ) (hc : Nat.card W = n) (hx : Frac r a x)
        (hp : Proper r a x) : Rounds r a x := by
      obtain ⟨s,ho,ht,h1,h2⟩ := hp
      have shrinkage (t : Set W) (h : 1 < tᶜ.ncard) :
          Nat.card (Option t) < n := by
        have hsum := Set.ncard_add_ncard_compl t
        let _ : Fintype t := Fintype.ofFinite _
        rw [Nat.card_eq_fintype_card,Fintype.card_option,← Nat.card_eq_fintype_card]
        change t.ncard + 1 < n
        omega
      refine tight_round hx hr ht ?_ ?_
      · let _ : Fintype s := Fintype.ofFinite _
        exact ih _ (shrinkage _ h2) _ _ _ rfl (hx.contract hr ht ho)
      · let _ : Fintype (sᶜ : Set W) := Fintype.ofFinite _
        exact ih _ (shrinkage sᶜ (by simpa)) _ _ _ rfl
          (hx.contract hr ((hx.cut_compl hr _).trans ht) ((Set.odd_ncard_compl_iff hx.even _).mpr ho))
    intro x hc hx
    generalize hk : {d | x d ≠ 0}.ncard = k
    induction k using Nat.strong_induction_on generalizing x with
    | h k ihk =>
      by_cases hp : Proper r a x
      · exact tight _ hc hx hp
      obtain ⟨m,hm,hf⟩ := hx.supported hr
      intro w
      by_cases hv : value w x ≤ value w m
      · exact ⟨m,hm,hf,hv⟩
      obtain ⟨y,hy,hyx,hyv,hy'⟩ := residual hx hr hm hf (lt_of_not_ge hv) hp
      have rr : Rounds r a y := by
        rcases hy' with ht|hl
        · exact tight _ hc hy ht
        · exact ihk _ (hl.trans_eq hk) y hy rfl
      obtain ⟨u,hu,hu',huv⟩ := rr w
      exact ⟨u,hu,fun d hd => hu' d (hyx d hd),hyv.trans huv⟩

end

/-! ## Even subgraphs and packings -/

section

variable {D V : Type} [Fintype D]

/-- Counts as rational incidence sums. -/
theorem sum_ones (P : D → Prop) [DecidablePred P] :
    (∑ d, if P d then (1 : ℚ) else 0) = ({d | P d}.ncard : ℚ) := by
  rw [Finset.sum_boole]
  congr 1
  rw [Set.ncard_eq_toFinset_card']
  congr 1
  ext i; simp

def EvenQ (q : ℚ) : Prop := ∃ n : ℕ, q = 2 * n

theorem EvenQ.add {a b : ℚ} (ha : EvenQ a) (hb : EvenQ b) : EvenQ (a+b) := by
  obtain ⟨n,rfl⟩ := ha
  obtain ⟨m,rfl⟩ := hb
  exact ⟨n+m, by push_cast; ring⟩

theorem EvenQ.zero : EvenQ 0 := ⟨0, by simp⟩

theorem EvenQ.sum {f : D → ℚ} (h : ∀ d, EvenQ (f d)) : EvenQ (∑ d, f d) := by
  choose n hn using h
  exact ⟨∑ d, n d, by simp [hn, Finset.mul_sum]⟩

theorem EvenQ.not_odd {n : ℕ} (h : EvenQ n) : ¬ Odd n := by
  obtain ⟨m,h⟩ := h
  exact Nat.not_odd_iff_even.mpr (even_iff_two_dvd.mpr ⟨m, by exact_mod_cast h⟩)

theorem EvenQ.paired {r : D → D} (hr : Function.Involutive r)
    (hn : ∀ d, r d ≠ d) (h : D → ℚ) (hs : ∀ d, h (r d) = h d)
    (hb : ∀ d, h d = 0 ∨ h d = 1) : EvenQ (∑ d, h d) := by
  let i := Fintype.equivFin D
  let P := fun d => i d < i (r d) ∧ h d = 1
  let f := fun d => if P d then (1 : ℚ) else 0
  have he (d : D) : h d = f d + f (r d) := by
    have hh := i.injective.ne (hn d)
    rcases lt_or_gt_of_ne hh with ht | ht <;> rcases hb d with hd|hd <;>
      simp [f,P,hr d,hs,hd,ht, not_lt.mpr ht.le]
  refine ⟨{d | P d}.ncard,?_⟩
  calc
    _ = ∑ d, (f d + f (r d)) := Finset.sum_congr rfl fun d _ => he d
    _ = 2 * ∑ d, f d := by rw [Finset.sum_add_distrib,flip_sum hr,two_mul]
    _ = _ := by rw [show (∑ d, f d) = ({d | P d}.ncard : ℚ) from sum_ones P]

structure Bits (r : D → D) (x : D → ℚ) : Prop where
  bit : ∀ d, x d = 0 ∨ x d = 1
  sym : ∀ d, x (r d) = x d

structure Euler (r : D → D) (a : D → V) (x : D → ℚ) : Prop extends Bits r x where
  parity : ∀ v, EvenQ (vol a x v)

structure Pack (r : D → D) (a : D → V) (x : D → ℚ) : Prop extends Bits r x where
  deg : ∀ v, vol a x v = 0 ∨ vol a x v = 2

variable {r : D → D} {a : D → V} {x : D → ℚ}

omit [Fintype D] in
theorem Bits.nn (h : Bits r x) (d : D) : 0 ≤ x d := by
  rcases h.bit d with hd|hd <;> norm_num [hd]

omit [Fintype D] in
theorem Bits.one (h : Bits r x) (d : D) : x d ≤ 1 := by
  rcases h.bit d with hd|hd <;> norm_num [hd]

theorem Pack.euler (h : Pack r a x) : Euler r a x := by
  refine ⟨h.toBits,fun v => ?_⟩
  rcases h.deg v with hv|hv
  · exact ⟨0, by simp [hv]⟩
  · exact ⟨1, by simp [hv]⟩

theorem block_volume [Fintype V] (a : D → V) (x : D → ℚ) (u : Set V) :
    (∑ d, if a d ∈ u then x d else 0) = ∑ v, if v ∈ u then vol a x v else 0 := by
  unfold vol
  symm
  calc
    _ = ∑ v, ∑ d, if a d = v then (if a d ∈ u then x d else 0) else 0 := by
      apply Finset.sum_congr rfl; intro v _
      by_cases hv : v ∈ u
      · simp only [hv,if_true]
        apply Finset.sum_congr rfl; intro d _
        by_cases h : a d = v <;> simp [h,hv]
      · simp only [hv,if_false]
        symm
        apply Finset.sum_eq_zero; intro d _
        by_cases h : a d = v <;> simp [h,hv]
    _ = _ := by rw [Finset.sum_comm]; simp

/-- An odd set of half-edges and an arbitrary set of whole port-pairs. -/
def testCut (r : D → D) (a : D → V) (x : D → ℚ) (t : Set D) (u : Set V) : ℚ :=
  ∑ d, ((if d ∈ t ∧ r d ∉ t then 1 - x d else 0) +
    (if d ∈ t ↔ a d ∈ u then 0 else x d))

end

/-! ## Parity and the two-port construction -/

section

variable {D V : Type} [Fintype D]

variable {r : D → D} {a : D → V} {x : D → ℚ}

/-- A failed odd cut would partition the selected half-edges into unused
pairs and complete sets of used darts at selected vertices. Both counts
are even. -/
theorem Euler.odd [Fintype V] (hx : Euler r a x)
    (hr : Function.Involutive r) (hn : ∀ d, r d ≠ d)
    (t : Set D) (u : Set V) (ho : Odd t.ncard) : 1 ≤ testCut r a x t u := by
  by_contra! h
  let cost := fun d => (if d ∈ t ∧ r d ∉ t then 1 - x d else 0) +
    (if d ∈ t ↔ a d ∈ u then 0 else x d)
  have cn (d : D) : 0 ≤ cost d := by
    unfold cost
    exact add_nonneg (by split <;> [exact sub_nonneg.mpr (hx.one d); exact le_rfl])
      (by split <;> [exact le_rfl; exact hx.nn d])
  have hc (d : D) : cost d < 1 := lt_of_le_of_lt
    (Finset.single_le_sum (s := Finset.univ) (f := cost)
      (fun i _ => cn i) (Finset.mem_univ d)) h
  have inv (d : D) (hd : x d = 0) (ht : d ∈ t) : r d ∈ t := by
    by_contra hh
    have he := hc d
    simp [cost,hd,ht,hh] at he
  have match' (d : D) (hd : x d = 1) : d ∈ t ↔ a d ∈ u := by
    by_contra hh
    have he := hc d
    simp [cost,hd,hh] at he
  let unused := fun d => if d ∈ t then 1 - x d else 0
  have free : EvenQ (∑ d, unused d) := by
    apply EvenQ.paired hr hn
    · intro d
      rcases hx.bit d with hd|hd
      · have iff : r d ∈ t ↔ d ∈ t :=
          ⟨fun h => hr d ▸ inv (r d) ((hx.sym d).trans hd) h,inv d hd⟩
        simp [unused,hx.sym,iff]
      · simp [unused,hx.sym,hd]
    · intro d
      rcases hx.bit d with hd|hd <;> by_cases h : d ∈ t <;> simp [unused,hd,h]
  have used : EvenQ (∑ d, if a d ∈ u then x d else 0) := by
    rw [block_volume]
    apply EvenQ.sum; intro v; split <;> [exact hx.parity _; exact EvenQ.zero]
  apply EvenQ.not_odd _ ho
  have he : (t.ncard : ℚ) = (∑ d, unused d) + (∑ d, if a d ∈ u then x d else 0) := by
    rw [← Finset.sum_add_distrib]
    calc
      _ = ∑ d, if d ∈ t then (1 : ℚ) else 0 := (sum_ones (fun d => d ∈ t)).symm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro d _
        rcases hx.bit d with hd|hd
        · simp [unused,hd]
        · simp [unused,hd,match' d hd]
  rw [he]
  exact free.add used

structure Relax (r : D → D) (a : D → V) (x : D → ℚ) : Prop where
  sym : ∀ d, x (r d) = x d
  nn : ∀ d, 0 ≤ x d
  one : ∀ d, x d ≤ 1
  cap : ∀ v, vol a x v ≤ 2
  odd : ∀ (t : Set D) (u : Set V), Odd t.ncard → 1 ≤ testCut r a x t u

abbrev Port (V D : Type) := (V × Bool) ⊕ D
abbrev Arm (V D : Type) := (V × Bool) ⊕ D ⊕ (D × Bool × Bool)

def base (a : D → V) : Arm V D → Port V D
  | .inl p => .inl p
  | .inr (.inl d) => .inr d
  | .inr (.inr (d,t,false)) => .inl (a d,t)
  | .inr (.inr (d,_,true)) => .inr d

def turn (r : D → D) : Arm V D → Arm V D
  | .inl (v,t) => .inl (v,!t)
  | .inr (.inl d) => .inr (.inl (r d))
  | .inr (.inr (d,t,b)) => .inr (.inr (d,t,!b))

def weight (a : D → V) (x : D → ℚ) : Arm V D → ℚ
  | .inl (v,_) => 1 - vol a x v / 2
  | .inr (.inl d) => 1 - x d
  | .inr (.inr (d,_,_)) => x d / 2

omit [Fintype D] in
theorem turn_inv (hr : Function.Involutive r) : Function.Involutive (turn (V:=V) r) := by
  rintro (⟨v,t⟩|d|⟨d,t,b⟩) <;> simp [turn,hr _]

end

/-! ## Degrees and split-port cuts -/

section

variable {D V : Type} [Fintype D]

variable [Fintype V] {r : D → D} {a : D → V} {x : D → ℚ}

theorem row_port (a : D → V) (y : Arm V D → ℚ) (v : V) (t : Bool) :
    vol (base a) y (.inl (v,t)) =
      y (.inl (v,t)) + vol a (fun d => y (.inr (.inr (d,t,false)))) v := by
  unfold vol
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  cases t <;> simp [Fintype.sum_prod_type,base]

theorem row_dart (a : D → V) (y : Arm V D → ℚ) (d : D) :
    vol (base a) y (.inr d) =
      y (.inr (.inl d)) + (y (.inr (.inr (d,true,true))) +
        y (.inr (.inr (d,false,true)))) := by
  unfold vol
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp [Fintype.sum_prod_type,base]

theorem Relax.regular (hx : Relax r a x) (hfix : ∀ d, r d ≠ d) :
    Regular (turn r) (base a) (weight a x) := by
  refine ⟨?_,?_,?_,?_⟩
  · rintro (⟨v,t⟩|d|⟨d,t,b⟩)
    · simp only [weight]; linarith [hx.cap v]
    · exact sub_nonneg.mpr (hx.one d)
    · exact div_nonneg (hx.nn d) (by norm_num)
  · rintro (⟨v,t⟩|d|⟨d,t,b⟩) <;> simp [turn,weight,hx.sym]
  · rintro (⟨v,t⟩|d|⟨d,t,b⟩)
    · cases t <;> simp [turn,base]
    · simp [turn,base,Ne.symm (hfix d)]
    · cases b <;> simp [turn,base]
  · rintro (⟨v,t⟩|d)
    · rw [row_port]
      have he : vol a (fun d => weight a x (.inr (.inr (d,t,false)))) v =
          vol a x v / 2 := by
        unfold vol
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro d _
        by_cases hd : a d = v <;> simp [hd,weight]
      rw [he,weight]; ring
    · rw [row_dart]; simp only [weight]; ring

/-- In a cut separating the ports of a vertex, every half-edge at
the vertex contributes at least half its edge mass. -/
theorem split_odd (hx : Relax r a x)
    (b : Set (Port V D)) (v : V) (t : Bool)
    (ht : Sum.inl (v,t) ∈ b) (ht' : Sum.inl (v,!t) ∉ b) :
    1 ≤ cut (turn r) (base a) (weight a x) b := by
  let c := fun i => if out (turn r) (base a) b i then weight a x i else 0
  have nn (i : Arm V D) : 0 ≤ c i := by
    unfold c
    split
    · rcases i with ⟨v,t⟩|d|⟨d,t,e⟩
      · simp only [weight]; linarith [hx.cap v]
      · exact sub_nonneg.mpr (hx.one d)
      · exact div_nonneg (hx.nn d) (by norm_num)
    · exact le_rfl
  have hp : 1 - vol a x v / 2 ≤ ∑ p : V × Bool, c (.inl p) := by
    have hc : c (.inl (v,t)) = 1 - vol a x v / 2 := by simp [c,out,base,turn,ht,ht',weight]
    rw [← hc]
    exact Finset.single_le_sum (fun i _ => nn (.inl i)) (Finset.mem_univ _)
  have hd : vol a x v / 2 ≤ ∑ q : D × Bool × Bool, c (.inr (.inr q)) := by
    unfold vol
    rw [Fintype.sum_prod_type,Finset.sum_div]
    apply Finset.sum_le_sum; intro d _
    by_cases he : a d = v
    · rw [if_pos he]
      by_cases hi : Sum.inr d ∈ b
      · have hc : c (.inr (.inr (d,!t,true))) = x d / 2 := by
          simp [c,out,base,turn,he,hi,ht',weight]
        rw [← hc]
        exact Finset.single_le_sum (fun i _ => nn (.inr (.inr (d,i)))) (Finset.mem_univ _)
      · have hc : c (.inr (.inr (d,t,false))) = x d / 2 := by
          simp [c,out,base,turn,he,hi,ht,weight]
        rw [← hc]
        exact Finset.single_le_sum (fun i _ => nn (.inr (.inr (d,i)))) (Finset.mem_univ _)
    · rw [if_neg he,zero_div]
      exact Finset.sum_nonneg (fun i _ => nn _)
  have hm : 0 ≤ ∑ d : D, c (.inr (.inl d)) := Finset.sum_nonneg (fun i _ => nn _)
  change 1 ≤ ∑ i, c i
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  linarith

end

/-! ## Unsplit odd cuts -/

section

variable {D V : Type} [Fintype D]

variable [Fintype V] {r : D → D} {a : D → V} {x : D → ℚ}

theorem port_parity (b : Set (Port V D))
    (h : ∀ v, Sum.inl (v,true) ∈ b ↔ Sum.inl (v,false) ∈ b)
    (ho : Odd b.ncard) : Odd {d : D | Sum.inr d ∈ b}.ncard := by
  let u := {v : V | Sum.inl (v,false) ∈ b}
  let s := {d : D | Sum.inr d ∈ b}
  have he : (b.ncard : ℚ) = 2 * (u.ncard : ℚ) + s.ncard := by
    calc
      _ = ∑ p, if p ∈ b then (1 : ℚ) else 0 := (sum_ones (fun p => p ∈ b)).symm
      _ = _ := by
        rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
        simp only [Fintype.sum_bool,h,Finset.sum_add_distrib]
        rw [sum_ones (fun v : V => Sum.inl (v,false) ∈ b),
          sum_ones (fun d : D => Sum.inr d ∈ b),two_mul]
  have hh : b.ncard = 2 * u.ncard + s.ncard := by exact_mod_cast he
  change Odd s.ncard
  rw [Nat.odd_iff] at ho ⊢
  omega

theorem Relax.frac (hx : Relax r a x) (hfix : ∀ d, r d ≠ d) :
    Frac (turn r) (base a) (weight a x) := by
  refine ⟨hx.regular hfix, ?_⟩
  intro b ho
  by_cases h : ∀ v, Sum.inl (v,true) ∈ b ↔ Sum.inl (v,false) ∈ b
  · let t := {d : D | Sum.inr d ∈ b}
    let u := {v : V | Sum.inl (v,false) ∈ b}
    have ht := port_parity b h ho
    have hh := hx.odd t u ht
    suffices cut (turn r) (base a) (weight a x) b = testCut r a x t u by rwa [this]
    unfold cut testCut
    rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
    have hp : (∑ p : V × Bool, if out (turn r) (base a) b (.inl p)
        then weight a x (.inl p) else 0) = 0 := by
      apply Finset.sum_eq_zero
      rintro ⟨v,p⟩ _
      cases p <;> simp [out,base,turn,h]
    rw [hp, zero_add,Fintype.sum_prod_type,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro d _
    congr 1
    · by_cases hd : Sum.inr d ∈ b <;> by_cases he : Sum.inr (r d) ∈ b <;>
        simp [out,base,turn,t,weight,hd,he]
    · have he := h (a d)
      by_cases hd : Sum.inr d ∈ b <;> by_cases hv : Sum.inl (a d,false) ∈ b <;>
        simp [Fintype.sum_prod_type,out,base,turn,t,u,weight,he,hd,hv]
  · push Not at h
    obtain ⟨v,hv⟩ := h
    rcases hv with ⟨h1,h2⟩|⟨h1,h2⟩
    · exact split_odd hx b v true h1 h2
    · exact split_odd hx b v false h2 h1

end

/-! ## Reading a packing from a matching -/

section

variable {D V : Type} [Fintype D]

variable [Fintype V] {r : D → D} {a : D → V} {x : D → ℚ} {y : Arm V D → ℚ}

def extractPack (y : Arm V D → ℚ) (d : D) : ℚ := 1 - y (.inr (.inl d))

theorem Mat.decode (hy : Mat (turn r) (base a) y) : Pack r a (extractPack y) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro d
    rcases hy.bit (.inr (.inl d)) with h|h <;> simp [extractPack,h]
  · intro d
    unfold extractPack
    exact congrArg (fun q => 1-q) (hy.sym (.inr (.inl d)))
  intro v
  let sp := fun (t : Bool) (d : D) => y (.inr (.inr (d,t,false)))
  have pair (d : D) (t : Bool) : y (.inr (.inr (d,t,true))) = sp t d :=
    hy.sym (.inr (.inr (d,t,false)))
  have hd (d : D) : extractPack y d = sp true d + sp false d := by
    have he := hy.row (.inr d)
    rw [row_dart, pair, pair] at he
    unfold extractPack; linarith
  have hv : vol a (extractPack y) v = vol a (sp true) v + vol a (sp false) v := by
    unfold vol
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro d _
    by_cases h : a d = v <;> simp [h,hd]
  have h1 : y (.inl (v,true)) + vol a (sp true) v = 1 := by
    unfold sp; rw [← row_port]; exact hy.row _
  have h2 : y (.inl (v,true)) + vol a (sp false) v = 1 := by
    have he : y (.inl (v,true)) = y (.inl (v,false)) := hy.sym (.inl (v,false))
    unfold sp; rw [he,← row_port]; exact hy.row _
  rcases hy.bit (.inl (v,true)) with h | h
  · right; linarith
  · left; linarith

def tally (a : D → V) (s : Set V) (x : D → ℚ) : ℚ := ∑ d, if a d ∈ s then x d else 0

def reward (a : D → V) (s : Set V) : Arm V D → ℚ
  | .inr (.inl d) => if a d ∈ s then -1 else 0
  | .inl _ | .inr (.inr _) => 0

theorem reward_eq (a : D → V) (s : Set V) (y : Arm V D → ℚ) :
    value (reward a s) y =
      tally a s (extractPack y) - tally a s (fun _ => 1) := by
  unfold value tally
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type,← Finset.sum_sub_distrib]
  simp only [reward, zero_mul, Finset.sum_const_zero, zero_add,add_zero]
  apply Finset.sum_congr rfl
  intro d _
  by_cases h : a d ∈ s <;> simp [h,extractPack]

theorem Relax.pack (hx : Relax r a x) (hr : Function.Involutive r)
    (hn : ∀ d, r d ≠ d) (s : Set V) :
    ∃ y, Pack r a y ∧ follows y x ∧ tally a s x ≤ tally a s y := by
  have inv : Function.Involutive (turn (V:=V) r) := turn_inv hr
  obtain ⟨z,hz,hf,hv⟩ := rounding _ inv _ _ _ _ rfl (hx.frac hn) (reward a s)
  refine ⟨extractPack z, hz.decode, ?_, ?_⟩
  · intro d hd
    have h0 (t : Bool) : z (.inr (.inr (d,t,true))) = 0 := hf _ (by simp [weight,hd])
    have h := hz.row (.inr d)
    rw [row_dart,h0,h0,add_zero,add_zero] at h
    exact sub_eq_zero.mpr h.symm
  · have he : extractPack (weight a x) = x := by funext d; simp [extractPack,weight]
    rw [reward_eq,reward_eq,he] at hv
    linarith

end

/-! ## Uniform mixtures -/

section

variable {D V : Type} [Fintype D]

/-- Uniform averages of finite arrays. -/
def avg {I : Type} [Fintype I] (z : I → ℚ) : ℚ :=
  (∑ i, z i) / Fintype.card I

variable {I : Type} [Fintype I] [Nonempty I]

theorem avg_le {z : I → ℚ} {b : ℚ} (h : ∀ i, z i ≤ b) : avg z ≤ b := by
  apply (div_le_iff₀ (by positivity : (0:ℚ) < Fintype.card I)).mpr
  calc
    _ ≤ ∑ _i : I, b := Finset.sum_le_sum fun i _ => h i
    _ = _ := by simp [mul_comm]

theorem le_avg {z : I → ℚ} {b : ℚ} (h : ∀ i, b ≤ z i) : b ≤ avg z := by
  apply (le_div_iff₀ (by positivity : (0:ℚ) < Fintype.card I)).mpr
  calc
    _ = ∑ _i : I, b := by simp [mul_comm]
    _ ≤ _ := Finset.sum_le_sum fun i _ => h i

theorem avg_const (b : ℚ) : avg (fun _ : I => b) = b :=
  le_antisymm (avg_le (fun _ => le_rfl)) (le_avg (fun _ => le_rfl))

omit [Nonempty I] in
theorem avg_sub (f g : I → ℚ) :
    avg (fun i => f i - g i) = avg f - avg g := by
  simp [avg,Finset.sum_sub_distrib,sub_div]

omit [Nonempty I] in
theorem avg_add (f g : I → ℚ) :
    avg (fun i => f i + g i) = avg f + avg g := by
  simp [avg,Finset.sum_add_distrib,add_div]

omit [Nonempty I] in
theorem avg_sum (f : I → D → ℚ) :
    avg (fun i => ∑ d, f i d) = ∑ d, avg (fun i => f i d) := by
  unfold avg; rw [Finset.sum_comm, Finset.sum_div]

def mixture (z : I → D → ℚ) (d : D) : ℚ := avg (fun i => z i d)

theorem avg_subset (P : D → Prop) [DecidablePred P] (z : I → D → ℚ) :
    (∑ d, if P d then mixture z d else 0) =
    avg (fun i => ∑ d, if P d then z i d else 0) := by
  rw [avg_sum]; apply Finset.sum_congr rfl; intro d _
  by_cases h : P d <;> simp [h,mixture,avg_const]

theorem avg_vol (a : D → V) (z : I → D → ℚ) (v : V) :
    vol a (mixture z) v = avg (fun i => vol a (z i) v) := by
  unfold vol; exact avg_subset _ _

theorem avg_test (r : D → D) (a : D → V) (z : I → D → ℚ) (t : Set D) (u : Set V) :
    testCut r a (mixture z) t u = avg (fun i => testCut r a (z i) t u) := by
  unfold testCut
  rw [avg_sum]
  apply Finset.sum_congr rfl; intro d _
  rw [avg_add]
  congr 1
  · by_cases h : d ∈ t ∧ r d ∉ t <;> simp [h,avg_const,avg_sub,mixture]
  · by_cases hh : d ∈ t ↔ a d ∈ u
    · simp only [if_pos hh,avg_const]
    · simp only [if_neg hh,mixture]

end

/-! ## Degree slack from avoidable vertices -/

section

variable {D V : Type} [Fintype D]

variable [Fintype V] {r : D → D} {a : D → V} {x : D → ℚ}

def series (x : D → ℚ) (p : V → D → ℚ) : Option (V × D) → D → ℚ
  | none => x
  | some (v,_) => p v

theorem series_sum (f : (D → ℚ) → ℚ) (p : V → D → ℚ) :
    (∑ i, f (series x p i)) = f x + (Fintype.card D : ℚ) * ∑ v, f (p v) := by
  simp [series,Fintype.sum_option,Fintype.sum_prod_type, Finset.mul_sum]

theorem mix_cap (hx : Euler r a x) {p : V → D → ℚ}
    (hp : ∀ v, Pack r a (p v)) (hn : ∀ v, vol a (p v) v = 0) (v : V) :
    vol a (mixture (series x p)) v ≤ 2 := by
  rw [avg_vol,avg]
  apply (div_le_iff₀ (by positivity : (0 : ℚ) < Fintype.card (Option (V × D)))).mpr
  rw [series_sum (fun z => vol a z v)]
  have he : vol a x v ≤ Fintype.card D := by
    calc
      _ ≤ ∑ _d : D, (1 : ℚ) := by
        apply Finset.sum_le_sum
        intro d _
        split <;> [exact hx.one _; norm_num]
      _ = _ := by simp
  have ht : (∑ w, vol a (p w) v) + 2 ≤ (Fintype.card V : ℚ) * 2 := by
    calc
      _ = ∑ w, (vol a (p w) v + (if w = v then (2:ℚ) else 0)) := by
        rw [Finset.sum_add_distrib]; simp
      _ ≤ ∑ _w : V, (2:ℚ) := by
        apply Finset.sum_le_sum; intro w _
        by_cases h : w = v
        · simp [h,hn]
        · rcases (hp w).deg v with hh|hh <;> simp [h,hh]
      _ = _ := by simp
  rw [Fintype.card_option,Fintype.card_prod]
  push_cast
  have hb := mul_le_mul_of_nonneg_left ht (show (0:ℚ) ≤ Fintype.card D by positivity)
  nlinarith [(show (0:ℚ) ≤ Fintype.card D by positivity)]

theorem mix_relax (hx : Euler r a x) (hr : Function.Involutive r) (hfix : ∀ d, r d ≠ d)
    {p : V → D → ℚ} (hp : ∀ v, Pack r a (p v)) (hn : ∀ v, vol a (p v) v = 0) :
    Relax r a (mixture (series x p)) := by
  have hs (i : Option (V × D)) : Euler r a (series x p i) := by
    rcases i with _|⟨v,d⟩
    · exact hx
    · exact (hp v).euler
  refine ⟨?_, fun d => le_avg (fun i => (hs i).nn d),
    fun d => avg_le (fun i => (hs i).one d), mix_cap hx hp hn, ?_⟩
  · intro d
    unfold mixture
    apply congrArg avg; funext i; exact (hs i).sym d
  · intro t u ho; rw [avg_test]
    exact le_avg fun i => (hs i).odd hr hfix t u ho

end

/-! ## The perturbation bound -/

section

variable {D V : Type} [Fintype D]

def allowed (a : D → V) (U : Set V) (p : D → ℚ) : Prop :=
  ∀ d, p d ≠ 0 → a d ∈ U

def count (a : D → V) (S : Set V) (p : D → ℚ) : ℕ :=
  {v ∈ S | vol a p v ≠ 0}.ncard

def Opt (r : D → D) (a : D → V) (U S : Set V) (p : D → ℚ) : Prop :=
  Pack r a p ∧ allowed a U p ∧
    ∀ z, Pack r a z → allowed a U z → tally a S z ≤ tally a S p

variable [Fintype V] {r : D → D} {a : D → V} {p x : D → ℚ} {U S : Set V}

omit [Fintype V] in
theorem Bits.vol_nn (h : Bits r x) (a : D → V) (v : V) : 0 ≤ vol a x v :=
  Finset.sum_nonneg (fun d _ => by split <;> [exact h.nn _; exact le_rfl])

omit [Fintype V] in
theorem Bits.vol_zero (h : Bits r x) {v : V} (hv : vol a x v = 0) {d : D}
    (ha : a d = v) : x d = 0 := by
  unfold vol at hv
  have hh := (Finset.sum_eq_zero_iff_of_nonneg
    (f := fun i => if a i = v then x i else 0)
    (fun i _ => by split <;> [exact h.nn _; exact le_rfl])).mp hv
  simpa [ha] using hh d (Finset.mem_univ d)

omit [Fintype V] in
theorem allowed.zero (h : allowed a U p) {v : V} (hv : v ∉ U) : vol a p v = 0 := by
  apply Finset.sum_eq_zero
  intro d _
  split
  · rename_i hd
    exact by_contra fun hh => hv (hd ▸ h d hh)
  · rfl

theorem tally_count (h : Pack r a p) (S : Set V) :
    tally a S p = 2 * (count a S p : ℚ) := by
  unfold tally count
  rw [block_volume, ← sum_ones (fun v => v ∈ S ∧ vol a p v ≠ 0), Finset.mul_sum]
  apply Finset.sum_congr rfl; intro v _
  rcases h.deg v with hv|hv <;> by_cases hs : v ∈ S <;> simp [hv,hs]

theorem count_euler (h : Euler r a x) (S : Set V) :
    2 * (count a S x : ℚ) ≤ tally a S x := by
  unfold tally count
  rw [block_volume, ← sum_ones (fun v => v ∈ S ∧ vol a x v ≠ 0), Finset.mul_sum]
  apply Finset.sum_le_sum; intro v _
  by_cases hs : v ∈ S
  · by_cases hv : vol a x v = 0
    · simp [hv]
    · simp [hs,hv]
      obtain ⟨n,hn⟩ := h.parity v
      have hm : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (fun h => hv (by simp [hn,h]))
      have : (1 : ℚ) ≤ n := by exact_mod_cast hm
      linarith
  · simp [hs]

omit [Fintype V] in
theorem opt_exists (r : D → D) (a : D → V) (U S : Set V) : ∃ p, Opt r a U S p := by
  let P := {z | Pack r a z ∧ allowed a U z}
  have hp : P.Finite := finite_bits _ (fun _ h => h.1.bit)
  have h0 : (fun _ : D => (0:ℚ)) ∈ P :=
    ⟨⟨⟨fun _ => Or.inl rfl, fun _ => rfl⟩,fun v => Or.inl (by simp [vol])⟩,
      fun _ h => False.elim (h rfl)⟩
  obtain ⟨p,⟨hb,ha⟩,hm⟩ := Set.exists_max_image P (tally a S) hp ⟨_,h0⟩
  exact ⟨p,hb,ha,fun z h1 h2 => hm z ⟨h1,h2⟩⟩

theorem opt_euler (hr : Function.Involutive r) (hfix : ∀ d, r d ≠ d)
    (hp : Opt r a U S p) (havo : ∀ v, ∃ z, Opt r a U S z ∧ vol a z v = 0)
    (hx : Euler r a x) (ha : allowed a U x) : tally a S x ≤ tally a S p := by
  choose q hq h0 using havo
  obtain ⟨y,hy,hf,hv⟩ := (mix_relax hx hr hfix (fun v => (hq v).1) h0).pack hr hfix S
  have hay : allowed a U y := by
    intro d hd
    by_contra hn
    have hzero (i : Option (V × D)) : series x q i d = 0 := by
      rcases i with _|⟨v,i⟩
      · exact by_contra fun h => hn (ha d h)
      · exact by_contra fun h => hn ((hq v).2.1 d h)
    exact hd (hf _ (by simp [mixture,hzero,avg_const]))
  have hle := hv.trans (hp.2.2 y hy hay)
  have he (v : V) : tally a S (q v) = tally a S p :=
    (hp.2.2 _ (hq v).1 (hq v).2.1).antisymm ((hq v).2.2 _ hp.1 hp.2.1)
  have hm : tally a S (mixture (series x q)) = avg (fun i => tally a S (series x q i)) :=
    avg_subset _ _
  rw [hm,avg,series_sum (tally a S), div_le_iff₀ (by positivity)] at hle
  simp only [he, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_option,
    Fintype.card_prod, Nat.cast_add, Nat.cast_one, Nat.cast_mul] at hle
  linarith

end

/-! ## Toggling even subgraphs -/

section

variable {D V : Type} [Fintype D]

variable {r : D → D} {a : D → V} {x y : D → ℚ} {U S : Set V}

def toggle (x y : D → ℚ) (d : D) : ℚ := x d + y d - 2 * x d * y d

theorem Euler.toggle_euler (hx : Euler r a x) (hy : Euler r a y) :
    Euler r a (toggle x y) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro d
    rcases hx.bit d with hd|hd <;> rcases hy.bit d with he|he <;> norm_num [toggle,hd,he]
  · intro d; simp [toggle,hx.sym,hy.sym]
  intro v
  let P := fun d => a d = v ∧ x d = 1 ∧ y d = 1
  have he : vol a (toggle x y) v + 2 * ({d | P d}.ncard : ℚ) = vol a x v + vol a y v := by
    rw [← sum_ones P,Finset.mul_sum]
    unfold vol
    rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro d _
    by_cases h : a d = v
    · rcases hx.bit d with hd|hd <;> rcases hy.bit d with ht|ht <;>
        norm_num [toggle,P,h,hd,ht]
    · simp [h,P]
  obtain ⟨n,hn⟩ := (hx.parity v).add (hy.parity v)
  have hn' : 0 ≤ vol a (toggle x y) v := by
    apply Finset.sum_nonneg; intro d _
    split
    · rcases hx.bit d with hd|hd <;> rcases hy.bit d with ht|ht <;> norm_num [toggle,hd,ht]
    · exact le_rfl
  have hle : ({d | P d}.ncard : ℚ) ≤ n := by linarith
  refine ⟨n - {d | P d}.ncard, ?_⟩
  rw [Nat.cast_sub (by exact_mod_cast hle)]
  linarith

end

/-! ## Turning terminal support into a transversal -/

section

variable {D V : Type} [Fintype D]

variable [Fintype V] {r : D → D} {a : D → V} {x y : D → ℚ} {U S : Set V}

def Hits (r : D → D) (a : D → V) (U S T : Set V) : Prop :=
  ∀ z, Pack r a z → allowed a U z →
    (∃ v ∈ S, vol a z v ≠ 0) → ∃ v ∈ T, vol a z v ≠ 0

omit [Fintype V] in
theorem toggle_keeps (hy : Bits r y) (x : D → ℚ) {v : V} (h : vol a y v = 0) :
    vol a (toggle x y) v = vol a x v := by
  apply Finset.sum_congr rfl
  intro d _
  by_cases hd : a d = v
  · simp [toggle,hy.vol_zero h hd]
  · simp [hd]

omit [Fintype V] in
theorem toggle_gains (hx : Bits r x) (y : D → ℚ) {v : V} (h : vol a x v = 0) :
    vol a (toggle x y) v = vol a y v := by
  apply Finset.sum_congr rfl
  intro d _
  by_cases hd : a d = v
  · simp [toggle,hx.vol_zero h hd]
  · simp [hd]

/-- Maximum terminal support among even subgraphs is a transversal:
toggle a missed cycle to gain at least one new terminal. -/
theorem euler_transversal (r : D → D) (a : D → V) (U S : Set V) :
    ∃ x, Euler r a x ∧ allowed a U x ∧ Hits r a U S {v ∈ S | vol a x v ≠ 0} := by
  let P := {z | Euler r a z ∧ allowed a U z}
  have hp : P.Finite := finite_bits _ (fun _ h => h.1.bit)
  have h0 : (fun _ : D => (0:ℚ)) ∈ P :=
    ⟨⟨⟨fun _ => Or.inl rfl, fun _ => rfl⟩,fun v => by simp [vol, EvenQ.zero]⟩,
      fun _ h => False.elim (h rfl)⟩
  obtain ⟨x,⟨hx,ha⟩,hm⟩ := Set.exists_max_image P (count a S) hp ⟨_,h0⟩
  change Euler r a x at hx
  refine ⟨x,hx,ha,?_⟩
  rintro y hy hb ⟨v,hv,hz⟩
  by_contra! h
  have hyx : allowed a U (toggle x y) := by
    intro d hd
    by_contra hn
    have h1 : x d = 0 := by_contra fun h => hn (ha d h)
    have h2 : y d = 0 := by_contra fun h => hn (hb d h)
    simp [toggle,h1,h2] at hd
  apply (hm (toggle x y) ⟨hx.toggle_euler hy.euler,hyx⟩).not_gt
  apply Set.ncard_lt_ncard (ht := Set.toFinite _)
  have hp : vol a x v = 0 := by_contra fun h' => hz (h v ⟨hv,h'⟩)
  refine ⟨?_,?_⟩
  · intro w hw
    exact ⟨hw.1, by rw [toggle_keeps hy.toBits _ (h w hw)]; exact hw.2⟩
  · intro hh
    have hv' : v ∈ {i ∈ S | vol a (toggle x y) i ≠ 0} :=
      ⟨hv,by rwa [toggle_gains hx.toBits _ hp]⟩
    exact (hh hv').2 hp

theorem no_mandatory (hr : Function.Involutive r) (hfix : ∀ d, r d ≠ d)
    {p : D → ℚ} (hp : Opt r a U S p)
    (havo : ∀ v, ∃ z, Opt r a U S z ∧ vol a z v = 0) :
    ∃ T : Set V, T.ncard ≤ count a S p ∧ Hits r a U S T := by
  obtain ⟨x,hx,ha,hit⟩ := euler_transversal r a U S
  have h : 2 * (count a S x : ℚ) ≤ 2 * (count a S p : ℚ) :=
    (count_euler hx S).trans ((opt_euler hr hfix hp havo hx ha).trans_eq (tally_count hp.1 _))
  have hn : (count a S x : ℚ) ≤ count a S p := by linarith
  have he : count a S x ≤ count a S p := by exact_mod_cast hn
  exact ⟨_,he,hit⟩

end

/-! ## Deleting mandatory vertices -/

section

variable {D V : Type} [Fintype D]

variable [Fintype V] {r : D → D} {a : D → V} {x : D → ℚ} {U S : Set V}

/-- Deleting a vertex mandatory in every optimum lowers the maximum.
If none is mandatory, use the slack-degree argument. -/
theorem hit_bound (hr : Function.Involutive r) (hfix : ∀ d, r d ≠ d)
    (a : D → V) (S U : Set V) :
    ∀ p, Opt r a U S p → ∃ T : Set V, T.ncard ≤ count a S p ∧ Hits r a U S T := by
  generalize hcard : U.ncard = n
  induction n using Nat.strong_induction_on generalizing U with
  | h n ih =>
    intro p hp
    by_cases havo : ∀ v, ∃ z, Opt r a U S z ∧ vol a z v = 0
    · exact no_mandatory hr hfix hp havo
    push Not at havo
    obtain ⟨v,hv⟩ := havo
    have hmem : v ∈ U := by_contra fun hn => hv p hp (hp.2.1.zero hn)
    let W := U \ {v}
    have hlt : W.ncard < n := by
      rw [← hcard]
      exact Set.ncard_lt_ncard
        ⟨Set.sdiff_subset, fun h => (h hmem).2 rfl⟩ (Set.toFinite _)
    obtain ⟨q,hq⟩ := opt_exists r a W S
    obtain ⟨T,hT,hH⟩ := ih W.ncard hlt W rfl q hq
    have hqU : allowed a U q := fun d hd => (hq.2.1 d hd).1
    have hle : tally a S q < tally a S p := by
      by_contra! h
      have ho : Opt r a U S q := ⟨hq.1,hqU,fun z hz ha => (hp.2.2 z hz ha).trans h⟩
      exact hv q ho (hq.2.1.zero (fun h => h.2 rfl))
    rw [tally_count hq.1,tally_count hp.1] at hle
    have ht : (count a S q : ℚ) < count a S p := by linarith
    have hh : count a S q < count a S p := by exact_mod_cast ht
    refine ⟨insert v T, (Set.ncard_insert_le v T).trans (by omega), ?_⟩
    intro z hz ha h
    by_cases hv : vol a z v = 0
    · have haw : allowed a W z := by
        intro d hd
        exact ⟨ha d hd, fun e => hd (hz.vol_zero hv e)⟩
      obtain ⟨w,hw,hw'⟩ := hH _ hz haw h
      exact ⟨w,Set.mem_insert_of_mem v hw,hw'⟩
    · exact ⟨v,Set.mem_insert _ _,hv⟩

end

/-! ## Translation to SimpleGraph -/

section

variable {V : Type} {G : SimpleGraph V} [Fintype G.Dart]
variable [Fintype V]

def tail (d : G.Dart) : V := d.fst

omit [Fintype V] in
theorem vol_neighbor {p : G.Dart → ℚ} (hp : Bits Dart.symm p)
    (H : G.Subgraph) (h : ∀ d : G.Dart, H.Adj d.fst d.snd ↔ p d = 1) (v : V) :
    vol tail p v = ((H.neighborSet v).ncard : ℚ) := by
  let P := {d : G.Dart | d.fst = v ∧ p d = 1}
  let f := fun d : G.Dart => d.snd
  have he : H.neighborSet v = f '' P := by
    ext u
    constructor
    · intro hu
      let d : G.Dart := ⟨(v,u),H.adj_sub hu⟩
      exact ⟨d,⟨rfl,(h d).mp hu⟩,rfl⟩
    · rintro ⟨d,⟨hv,hd⟩,rfl⟩
      rw [← hv]
      exact (h d).mpr hd
  have hj : Set.InjOn f P := by
    intro d hd e he hde
    exact Dart.ext _ _ (Prod.ext (hd.1.trans he.1.symm) hde)
  rw [he,hj.ncard_image]
  calc
    _ = ∑ d, if d ∈ P then (1:ℚ) else 0 := by
      apply Finset.sum_congr rfl
      intro d _
      rcases hp.bit d with hd|hd <;> by_cases hv : d.fst = v <;> simp [hd,hv,tail,P]
    _ = _ := sum_ones (fun d => d ∈ P)

def packed {p : G.Dart → ℚ} (hp : Pack Dart.symm tail p) : G.Subgraph where
  verts := {v | vol tail p v ≠ 0}
  Adj v w := ∃ d : G.Dart, d.fst = v ∧ d.snd = w ∧ p d = 1
  adj_sub := by rintro _ _ ⟨d,rfl,rfl,_⟩; exact d.adj
  edge_vert := by
    rintro _ _ ⟨d,rfl,rfl,hd⟩
    intro he
    exact zero_ne_one ((hp.vol_zero he (d:=d) rfl).symm.trans hd)
  symm := by
    refine ⟨?_⟩; rintro _ _ ⟨d,rfl,rfl,hd⟩
    exact ⟨d.symm,rfl,rfl,(hp.sym d).trans hd⟩

omit [Fintype V] in
theorem pack_deg {p : G.Dart → ℚ} (hp : Pack Dart.symm tail p) :
    ∀ v ∈ (packed hp).verts, ((packed hp).neighborSet v).ncard = 2 := by
  intro v hv
  have he (d : G.Dart) : (packed hp).Adj d.fst d.snd ↔ p d = 1 := by
    constructor
    · rintro ⟨e,h1,h2,h3⟩
      have : e = d := Dart.ext _ _ (Prod.ext h1 h2)
      exact this ▸ h3
    · exact fun hd => ⟨d,rfl,rfl,hd⟩
  have h := (hp.deg v).resolve_left hv
  rw [vol_neighbor hp.toBits (packed hp) he] at h
  exact_mod_cast h

omit [Fintype V] in
theorem cycle_pack {v : V} {p : G.Walk v v} (h : p.IsCycle) :
    ∃ z : G.Dart → ℚ, Pack Dart.symm tail z ∧
      ∀ u, vol tail z u ≠ 0 ↔ u ∈ p.support := by
  let z := fun d : G.Dart => if p.toSubgraph.Adj d.fst d.snd then (1:ℚ) else 0
  have hz : Bits Dart.symm z := by
    refine ⟨fun d => ?_,fun d => ?_⟩
    · unfold z; split <;> simp
    · have he : p.toSubgraph.Adj d.symm.fst d.symm.snd ↔ p.toSubgraph.Adj d.fst d.snd :=
        ⟨fun hh => hh.symm,fun hh => hh.symm⟩
      simp only [z,he]
  have eq (u : V) : vol tail z u = if u ∈ p.support then 2 else 0 := by
    rw [vol_neighbor hz p.toSubgraph (by intro d; simp [z])]
    split
    · rename_i hu
      rw [h.ncard_neighborSet_toSubgraph_eq_two hu]
      norm_num
    · rename_i hu
      have he : p.toSubgraph.neighborSet u = ∅ := Set.eq_empty_iff_forall_notMem.mpr
        (fun w hw => hu (p.mem_verts_toSubgraph.mp (p.toSubgraph.edge_vert hw)))
      simp [he]
  refine ⟨z,⟨hz,fun u => ?_⟩,fun u => ?_⟩
  · rw [eq]; split <;> simp
  · rw [eq]; by_cases hu : u ∈ p.support <;> simp [hu]

end

end
end CycleHit

open CycleHit SimpleGraph

theorem OMA.solution : type_of% @OMA.S_arxiv_2412_06557.main := by
  intro V hV G S
  let _ : Fintype V := Fintype.ofFinite _
  let _ : Fintype G.Dart := Fintype.ofInjective (fun d : G.Dart => d.toProd)
    (fun d e h => Dart.ext _ _ h)
  obtain ⟨p,hp⟩ := opt_exists (Dart.symm : G.Dart → G.Dart) CycleHit.tail Set.univ S
  obtain ⟨T,hT,hH⟩ := hit_bound Dart.symm_involutive Dart.symm_ne CycleHit.tail
    S Set.univ p hp
  refine ⟨packed hp.1,T,pack_deg hp.1,?_,?_⟩
  · exact hT
  · rintro v q hq ⟨s,hs,hq'⟩
    obtain ⟨z,hz,he⟩ := cycle_pack hq
    obtain ⟨w,hw,hz'⟩ := hH z hz (fun _ _ => Set.mem_univ _) ⟨s,hs,(he s).mpr hq'⟩
    exact ⟨w,hw,(he w).mp hz'⟩
