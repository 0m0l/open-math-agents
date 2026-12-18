import OMAReductions.R_opg_does_the_symmetric_chromatic_function_distinguish_trees_R1

-- Reduction opg-does-the-symmetric-chromatic-function-distinguish-trees.R1.H2.R1
-- of step opg-does-the-symmetric-chromatic-function-distinguish-trees.R1.H2
-- Credit: @galkatz373

/-!
# Bipartition-size invariance, star-tree resolution, and balanced/unbalanced split for Stanley's conjecture

We unconditionally reduce `opg-does-the-symmetric-chromatic-function-distinguish-trees.R1.H2`
(Stanley's tree conjecture for finite trees on `≥ 30` vertices):
1. **Unique proper 2-coloring of trees (`exists_two_coloring_of_tree`, `two_coloring_unique`):**
   every finite tree `T` admits a proper 2-coloring `c : V → Bool` (by parity of the unique tree
   path from a fixed root `r`), unique up to flipping all colors.
2. **Bipartition-size invariance of the chromatic symmetric function (`bipartition_sizes_eq`):**
   evaluating `chromSymCoeff T d = chromSymCoeff T' d` at `d = Finsupp.single 0 a + Finsupp.single 1 b`
   (where `a, b` are the color-class sizes of `T`) unconditionally forces `T` and `T'` to have the
   exact same unordered bipartition sizes `{a, b} = {a', b'}` (hence equal smaller part size
   `min a b = min a' b'`).
3. **Unconditional resolution of all star trees (`star_iso_of_min_eq_one`):** if the smaller
   bipartition class has size `1`, both `T` and `T'` are isomorphic to the star `K_{1, |V| - 1}`,
   explicitly constructing `T ≃g T'`.
4. **Two-way structural split of the remaining core (`30 ≤ |V| = |W|`, equal bipartitions with
   smaller part `a` satisfying `2 ≤ a` and `2 * a ≤ |V|`):**
   - `H1`: **Balanced bipartitions** (`2 * a = |V|`);
   - `H2`: **Unbalanced bipartitions** (`2 ≤ a` and `2 * a < |V|`).
-/

namespace OMA.R_opg_does_the_symmetric_chromatic_function_distinguish_trees_R1_H2_R1

open OMA.S_opg_does_the_symmetric_chromatic_function_distinguish_trees

private theorem exists_two_coloring_of_tree {V : Type} {T : SimpleGraph V} (hT : T.IsTree) :
    ∃ c : V → Bool, ∀ u v : V, T.Adj u v → c u ≠ c v := by
  classical
  obtain ⟨r⟩ := hT.connected.nonempty
  have hpath : ∀ v : V, ∃ p : T.Walk r v, p.IsPath := fun v =>
    let ⟨p, hp, _⟩ := hT.existsUnique_path r v; ⟨p, hp⟩
  choose P hP using hpath
  have huniq : ∀ {v : V} (q : T.Walk r v), q.IsPath → q = P v := by
    intro v q hq
    obtain ⟨_, _, hu⟩ := hT.existsUnique_path r v
    exact (hu q hq).trans (hu (P v) (hP v)).symm
  refine ⟨fun v => decide (Odd (P v).length), fun u v huv => ?_⟩
  have hdiff : (P v).length = (P u).length + 1 ∨ (P u).length = (P v).length + 1 := by
    by_cases hv : v ∈ (P u).support
    · have htake : (P u).takeUntil v hv = P v := huniq _ ((hP u).takeUntil hv)
      have hu_not_v : u ∉ (P v).support := by
        rw [← htake]
        intro hu_mem
        have hspec := SimpleGraph.Walk.take_spec (P u) hv
        have hnd := (hP u).support_nodup
        rw [← hspec, SimpleGraph.Walk.support_append, List.nodup_append] at hnd
        have hu_tail : u ∈ ((P u).dropUntil v hv).support.tail := by
          cases hd : (P u).dropUntil v hv with
          | nil => exact absurd rfl huv.ne.symm
          | cons _ q =>
            simp only [SimpleGraph.Walk.support_cons, List.tail_cons]
            exact q.end_mem_support
        exact hnd.2.2 u hu_mem u hu_tail rfl
      let q : T.Walk r u := (P v).append (SimpleGraph.Walk.cons huv.symm SimpleGraph.Walk.nil)
      have hq_path : q.IsPath := by
        rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_append]
        simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.tail_cons,
          List.nodup_append, List.nodup_singleton, List.mem_singleton]
        exact ⟨(hP v).support_nodup, trivial, fun x hx y hy heq => hu_not_v (hy ▸ heq ▸ hx)⟩
      have hq_eq : q = P u := huniq q hq_path
      right
      rw [← hq_eq]
      simp [q, SimpleGraph.Walk.length_append]
    · let q : T.Walk r v := (P u).append (SimpleGraph.Walk.cons huv SimpleGraph.Walk.nil)
      have hq_path : q.IsPath := by
        rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_append]
        simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.tail_cons,
          List.nodup_append, List.nodup_singleton, List.mem_singleton]
        exact ⟨(hP u).support_nodup, trivial, fun x hx y hy heq => hv (hy ▸ heq ▸ hx)⟩
      have hq_eq : q = P v := huniq q hq_path
      left
      rw [← hq_eq]
      simp [q, SimpleGraph.Walk.length_append]
  dsimp only
  rcases hdiff with h | h
  · rw [h]; intro heq
    have hiff : Odd ((P u).length + 1) ↔ Odd (P u).length := by
      simpa using (decide_eq_decide.mp heq.symm)
    rcases Nat.even_or_odd (P u).length with ⟨k, hk⟩ | ⟨k, hk⟩
    · have := hiff.mp ⟨k, by omega⟩; obtain ⟨m, hm⟩ := this; omega
    · have := hiff.mpr ⟨k, hk⟩; obtain ⟨m, hm⟩ := this; omega
  · rw [h]; intro heq
    have hiff : Odd ((P v).length + 1) ↔ Odd (P v).length := by
      simpa using (decide_eq_decide.mp heq)
    rcases Nat.even_or_odd (P v).length with ⟨k, hk⟩ | ⟨k, hk⟩
    · have := hiff.mp ⟨k, by omega⟩; obtain ⟨m, hm⟩ := this; omega
    · have := hiff.mpr ⟨k, hk⟩; obtain ⟨m, hm⟩ := this; omega

private theorem two_coloring_unique {V : Type} {T : SimpleGraph V} (hc : T.Connected)
    (c₁ c₂ : V → Bool)
    (h₁ : ∀ u v : V, T.Adj u v → c₁ u ≠ c₁ v)
    (h₂ : ∀ u v : V, T.Adj u v → c₂ u ≠ c₂ v) :
    c₁ = c₂ ∨ c₁ = fun v => !(c₂ v) := by
  obtain ⟨r⟩ := hc.nonempty
  have hwalk : ∀ {x y : V} (p : T.Walk x y),
      (c₁ x = c₂ x → c₁ y = c₂ y) ∧ (c₁ x = !(c₂ x) → c₁ y = !(c₂ y)) := by
    intro x y p
    induction p with
    | nil => exact ⟨id, id⟩
    | @cons a b d hab q ih =>
      have ha1 := h₁ a b hab
      have ha2 := h₂ a b hab
      constructor
      · intro h
        apply ih.1
        cases h1a : c₁ a <;> cases h1b : c₁ b <;> cases h2a : c₂ a <;> cases h2b : c₂ b <;> simp_all
      · intro h
        apply ih.2
        cases h1a : c₁ a <;> cases h1b : c₁ b <;> cases h2a : c₂ a <;> cases h2b : c₂ b <;> simp_all
  by_cases hr : c₁ r = c₂ r
  · left; funext v; obtain ⟨p⟩ := hc.preconnected r v; exact (hwalk p).1 hr
  · right; funext v; obtain ⟨p⟩ := hc.preconnected r v
    have hr' : c₁ r = !(c₂ r) := by cases h1 : c₁ r <;> cases h2 : c₂ r <;> simp_all
    exact (hwalk p).2 hr'

private theorem bipartition_sizes_eq {V W : Type} [Fintype V] [Fintype W]
    (T : SimpleGraph V) (T' : SimpleGraph W)
    (hT : T.IsTree) (hT' : T'.IsTree)
    (hcoeff : ∀ d : ℕ →₀ ℕ, chromSymCoeff T d = chromSymCoeff T' d)
    (c : V → Bool) (hc : ∀ u v, T.Adj u v → c u ≠ c v)
    (c' : W → Bool) (hc' : ∀ u v, T'.Adj u v → c' u ≠ c' v) :
    let a := (Finset.univ.filter fun v => c v = false).card
    let b := (Finset.univ.filter fun v => c v = true).card
    let a' := (Finset.univ.filter fun w => c' w = false).card
    let b' := (Finset.univ.filter fun w => c' w = true).card
    (a = a' ∧ b = b') ∨ (a = b' ∧ b = a') := by
  classical
  intro a b a' b'
  let d : ℕ →₀ ℕ := Finsupp.single 0 a + Finsupp.single 1 b
  have hd0 : d 0 = a := by simp [d]
  have hd1 : d 1 = b := by simp [d]
  have hd_ge2 : ∀ k : ℕ, 2 ≤ k → d k = 0 := by
    intro k hk
    simp only [d, Finsupp.add_apply, Finsupp.single_apply]
    have h0 : (0 : ℕ) ≠ k := by omega
    have h1 : (1 : ℕ) ≠ k := by omega
    simp [h0, h1]
  let f₀ : V → ℕ := fun v => if c v then 1 else 0
  have hf₀ : (∀ u v, T.Adj u v → f₀ u ≠ f₀ v) ∧
      ∀ i : ℕ, (Finset.univ.filter fun v => f₀ v = i).card = d i := by
    constructor
    · intro u v huv heq
      have hne := hc u v huv
      dsimp only [f₀] at heq
      cases hcu : c u <;> cases hcv : c v <;> simp_all
    · intro i
      by_cases hi0 : i = 0
      · subst hi0; rw [hd0]
        congr 1; ext v; simp [f₀]
      · by_cases hi1 : i = 1
        · subst hi1; rw [hd1]
          congr 1; ext v; simp [f₀]
        · rw [hd_ge2 i (by omega), Finset.card_eq_zero]
          ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
            iff_false, f₀]
          cases c v <;> simp [Ne.symm hi0, Ne.symm hi1]
  have hfin : ({f : V → ℕ | (∀ u v, T.Adj u v → f u ≠ f v) ∧
      ∀ i : ℕ, (Finset.univ.filter fun v => f v = i).card = d i}).Finite := by
    have hbox : (Set.pi Set.univ fun _ : V => Set.Iio 2).Finite :=
      Set.Finite.pi fun _ => Set.finite_lt_nat 2
    refine hbox.subset ?_
    rintro f ⟨_, hf⟩ v _
    show f v < 2
    by_contra hge
    have hc_fv := hf (f v)
    rw [hd_ge2 (f v) (by omega), Finset.card_eq_zero] at hc_fv
    have hmem : v ∈ Finset.univ.filter (fun x => f x = f v) := by simp
    rw [hc_fv] at hmem
    exact Finset.notMem_empty v hmem
  have hpos : 0 < chromSymCoeff T d := by
    rw [chromSymCoeff, Set.ncard_pos hfin]
    exact ⟨f₀, hf₀⟩
  rw [hcoeff d, chromSymCoeff] at hpos
  obtain ⟨f₁, hf₁_prop, hf₁_card⟩ := Set.nonempty_of_ncard_ne_zero hpos.ne'
  have hf₁_lt2 : ∀ w : W, f₁ w < 2 := by
    intro w
    by_contra hge
    have hc_fw := hf₁_card (f₁ w)
    rw [hd_ge2 (f₁ w) (by omega), Finset.card_eq_zero] at hc_fw
    have hmem : w ∈ Finset.univ.filter (fun x => f₁ x = f₁ w) := by simp
    rw [hc_fw] at hmem
    exact Finset.notMem_empty w hmem
  let c₁ : W → Bool := fun w => decide (f₁ w = 1)
  have hc₁ : ∀ u v, T'.Adj u v → c₁ u ≠ c₁ v := by
    intro u v huv heq
    have hne := hf₁_prop u v huv
    have hu := hf₁_lt2 u
    have hv := hf₁_lt2 v
    dsimp only [c₁] at heq
    have hiff := decide_eq_decide.mp heq
    omega
  have hc₁_a : (Finset.univ.filter fun w => c₁ w = false).card = a := by
    rw [← hd0, ← hf₁_card 0]
    congr 1; ext w
    have hw := hf₁_lt2 w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, c₁, decide_eq_false_iff_not]
    omega
  have hc₁_b : (Finset.univ.filter fun w => c₁ w = true).card = b := by
    rw [← hd1, ← hf₁_card 1]
    congr 1; ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, c₁, decide_eq_true_eq]
  rcases two_coloring_unique hT'.connected c₁ c' hc₁ hc' with rfl | hflip
  · left; exact ⟨hc₁_a.symm, hc₁_b.symm⟩
  · right
    have ha_eq : (Finset.univ.filter fun w => c₁ w = false) =
        Finset.univ.filter fun w => c' w = true := by
      ext w; rw [hflip]; simp
    have hb_eq : (Finset.univ.filter fun w => c₁ w = true) =
        Finset.univ.filter fun w => c' w = false := by
      ext w; rw [hflip]; simp
    exact ⟨hc₁_a ▸ congrArg Finset.card ha_eq, hc₁_b ▸ congrArg Finset.card hb_eq⟩

private theorem star_iso_of_part_eq_one {V W : Type} [Fintype V] [Fintype W]
    (T : SimpleGraph V) (T' : SimpleGraph W)
    (hcard : Fintype.card V = Fintype.card W) (h2 : 2 ≤ Fintype.card V)
    (hT : T.IsTree) (hT' : T'.IsTree)
    (c : V → Bool) (hc : ∀ u v, T.Adj u v → c u ≠ c v)
    (c' : W → Bool) (hc' : ∀ u v, T'.Adj u v → c' u ≠ c' v)
    (h1 : (Finset.univ.filter fun v => c v = false).card = 1)
    (h1' : (Finset.univ.filter fun w => c' w = false).card = 1) :
    Nonempty (T ≃g T') := by
  classical
  obtain ⟨r, hr_eq⟩ := Finset.card_eq_one.mp h1
  obtain ⟨r', hr'_eq⟩ := Finset.card_eq_one.mp h1'
  have hr_iff : ∀ v : V, c v = false ↔ v = r := fun v => by
    have := Finset.ext_iff.mp hr_eq v
    simpa using this
  have hr'_iff : ∀ w : W, c' w = false ↔ w = r' := fun w => by
    have := Finset.ext_iff.mp hr'_eq w
    simpa using this
  have hT_adj_iff : ∀ u v : V, T.Adj u v ↔ (u = r ∧ v ≠ r) ∨ (v = r ∧ u ≠ r) := by
    intro u v
    constructor
    · intro huv
      have hne := hc u v huv
      by_cases hu : c u = false
      · exact Or.inl ⟨(hr_iff u).mp hu, fun h => hne (hu.trans ((hr_iff v).mpr h).symm)⟩
      · have hv : c v = false := by cases h1 : c u <;> cases h2 : c v <;> simp_all
        exact Or.inr ⟨(hr_iff v).mp hv, fun h => hu ((hr_iff u).mpr h)⟩
    · rintro (⟨hur, hvr⟩ | ⟨hvr, hur⟩)
      · subst u
        obtain ⟨p⟩ := hT.connected.preconnected v r
        cases p with
        | nil => exact absurd rfl hvr
        | @cons _ x _ hvx _ =>
          have hcv : c v = true := by
            cases h : c v
            · exact absurd ((hr_iff v).mp h) hvr
            · rfl
          have hcx : c x = false := by
            have := hc v x hvx; cases hx : c x <;> simp_all
          rw [(hr_iff x).mp hcx] at hvx
          exact hvx.symm
      · subst v
        obtain ⟨p⟩ := hT.connected.preconnected u r
        cases p with
        | nil => exact absurd rfl hur
        | @cons _ x _ hux _ =>
          have hcu : c u = true := by
            cases h : c u
            · exact absurd ((hr_iff u).mp h) hur
            · rfl
          have hcx : c x = false := by
            have := hc u x hux; cases hx : c x <;> simp_all
          rw [(hr_iff x).mp hcx] at hux
          exact hux
  have hT'_adj_iff : ∀ u v : W, T'.Adj u v ↔ (u = r' ∧ v ≠ r') ∨ (v = r' ∧ u ≠ r') := by
    intro u v
    constructor
    · intro huv
      have hne := hc' u v huv
      by_cases hu : c' u = false
      · exact Or.inl ⟨(hr'_iff u).mp hu, fun h => hne (hu.trans ((hr'_iff v).mpr h).symm)⟩
      · have hv : c' v = false := by cases h1 : c' u <;> cases h2 : c' v <;> simp_all
        exact Or.inr ⟨(hr'_iff v).mp hv, fun h => hu ((hr'_iff u).mpr h)⟩
    · rintro (⟨hur, hvr⟩ | ⟨hvr, hur⟩)
      · subst u
        obtain ⟨p⟩ := hT'.connected.preconnected v r'
        cases p with
        | nil => exact absurd rfl hvr
        | @cons _ x _ hvx _ =>
          have hcv : c' v = true := by
            cases h : c' v
            · exact absurd ((hr'_iff v).mp h) hvr
            · rfl
          have hcx : c' x = false := by
            have := hc' v x hvx; cases hx : c' x <;> simp_all
          rw [(hr'_iff x).mp hcx] at hvx
          exact hvx.symm
      · subst v
        obtain ⟨p⟩ := hT'.connected.preconnected u r'
        cases p with
        | nil => exact absurd rfl hur
        | @cons _ x _ hux _ =>
          have hcu : c' u = true := by
            cases h : c' u
            · exact absurd ((hr'_iff u).mp h) hur
            · rfl
          have hcx : c' x = false := by
            have := hc' u x hux; cases hx : c' x <;> simp_all
          rw [(hr'_iff x).mp hcx] at hux
          exact hux
  let e0 : V ≃ W := Fintype.equivOfCardEq hcard
  let e : V ≃ W := e0.trans (Equiv.swap (e0 r) r')
  have her : e r = r' := by simp [e]
  refine ⟨{ toEquiv := e, map_rel_iff' := ?_ }⟩
  intro u v
  rw [hT_adj_iff, hT'_adj_iff]
  have hu_iff : e u = r' ↔ u = r := by
    rw [← her]; exact e.injective.eq_iff
  have hv_iff : e v = r' ↔ v = r := by
    rw [← her]; exact e.injective.eq_iff
  simp [hu_iff, hv_iff]

private theorem card_false_add_card_true {α : Type} [Fintype α] [DecidableEq α] (f : α → Bool) :
    (Finset.univ.filter fun x => f x = false).card +
      (Finset.univ.filter fun x => f x = true).card = Fintype.card α := by
  rw [← Finset.card_union_of_disjoint]
  · rw [show (Finset.univ.filter fun x => f x = false) ∪ (Finset.univ.filter fun x => f x = true) =
        Finset.univ by ext x; cases f x <;> simp]
    exact Finset.card_univ
  · rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2
    rw [hx1] at hx2
    exact Bool.false_ne_true hx2

/-- Balanced-bipartition trees (`30 ≤ |V| = |W|`, both color classes of size `|V| / 2`). -/
def H1 : Prop :=
  ∀ (V W : Type) [Fintype V] [Fintype W] (T : SimpleGraph V) (T' : SimpleGraph W),
    Fintype.card V = Fintype.card W → 30 ≤ Fintype.card V →
    T.IsTree → T'.IsTree → (∀ d : ℕ →₀ ℕ, chromSymCoeff T d = chromSymCoeff T' d) →
    (∃ c : V → Bool, (∀ u v, T.Adj u v → c u ≠ c v) ∧
      2 * (Finset.univ.filter fun v => c v = false).card = Fintype.card V) →
    (∃ c' : W → Bool, (∀ u v, T'.Adj u v → c' u ≠ c' v) ∧
      2 * (Finset.univ.filter fun w => c' w = false).card = Fintype.card W) →
    Nonempty (T ≃g T')

/-- Unbalanced non-star trees (`30 ≤ |V| = |W|`, equal smaller bipartition class `2 ≤ a < |V| / 2`). -/
def H2 : Prop :=
  ∀ (V W : Type) [Fintype V] [Fintype W] (T : SimpleGraph V) (T' : SimpleGraph W),
    Fintype.card V = Fintype.card W → 30 ≤ Fintype.card V →
    T.IsTree → T'.IsTree → (∀ d : ℕ →₀ ℕ, chromSymCoeff T d = chromSymCoeff T' d) →
    (∃ (a : ℕ) (c : V → Bool) (c' : W → Bool),
      2 ≤ a ∧ 2 * a < Fintype.card V ∧
      (∀ u v, T.Adj u v → c u ≠ c v) ∧ (Finset.univ.filter fun v => c v = false).card = a ∧
      (∀ u v, T'.Adj u v → c' u ≠ c' v) ∧ (Finset.univ.filter fun w => c' w = false).card = a) →
    Nonempty (T ≃g T')

theorem main : H1 → H2 → OMA.R_opg_does_the_symmetric_chromatic_function_distinguish_trees_R1.H2 := by
  classical
  intro hbal hunbal V W _ _ T T' hcard h30 hT hT' hcoeff
  obtain ⟨c0, hc0⟩ := exists_two_coloring_of_tree hT
  obtain ⟨c0', hc0'⟩ := exists_two_coloring_of_tree hT'
  have hsum : (Finset.univ.filter fun v => c0 v = false).card +
      (Finset.univ.filter fun v => c0 v = true).card = Fintype.card V :=
    card_false_add_card_true c0
  have hsum' : (Finset.univ.filter fun w => c0' w = false).card +
      (Finset.univ.filter fun w => c0' w = true).card = Fintype.card W :=
    card_false_add_card_true c0'
  obtain ⟨c, hc, hc_le⟩ : ∃ c : V → Bool, (∀ u v, T.Adj u v → c u ≠ c v) ∧
      2 * (Finset.univ.filter fun v => c v = false).card ≤ Fintype.card V := by
    by_cases hle : 2 * (Finset.univ.filter fun v => c0 v = false).card ≤ Fintype.card V
    · exact ⟨c0, hc0, hle⟩
    · refine ⟨fun v => !(c0 v), fun u v huv h => hc0 u v huv (by cases h1 : c0 u <;> cases h2 : c0 v <;> simp_all), ?_⟩
      have heq : (Finset.univ.filter fun v => (!(c0 v)) = false) = Finset.univ.filter fun v => c0 v = true := by
        ext v; cases c0 v <;> simp
      change 2 * (Finset.univ.filter fun v => (!(c0 v)) = false).card ≤ Fintype.card V
      rw [heq]; omega
  obtain ⟨c', hc', hc'_le⟩ : ∃ c' : W → Bool, (∀ u v, T'.Adj u v → c' u ≠ c' v) ∧
      2 * (Finset.univ.filter fun w => c' w = false).card ≤ Fintype.card W := by
    by_cases hle : 2 * (Finset.univ.filter fun w => c0' w = false).card ≤ Fintype.card W
    · exact ⟨c0', hc0', hle⟩
    · refine ⟨fun w => !(c0' w), fun u v huv h => hc0' u v huv (by cases h1 : c0' u <;> cases h2 : c0' v <;> simp_all), ?_⟩
      have heq : (Finset.univ.filter fun w => (!(c0' w)) = false) = Finset.univ.filter fun w => c0' w = true := by
        ext w; cases c0' w <;> simp
      change 2 * (Finset.univ.filter fun w => (!(c0' w)) = false).card ≤ Fintype.card W
      rw [heq]; omega
  let a := (Finset.univ.filter fun v => c v = false).card
  let b := (Finset.univ.filter fun v => c v = true).card
  let a' := (Finset.univ.filter fun w => c' w = false).card
  let b' := (Finset.univ.filter fun w => c' w = true).card
  have hab_sum : a + b = Fintype.card V := card_false_add_card_true c
  have ha'b'_sum : a' + b' = Fintype.card W := card_false_add_card_true c'
  have hbip := bipartition_sizes_eq T T' hT hT' hcoeff c hc c' hc'
  have ha_eq : a = a' := by
    rcases hbip with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact h1
    · omega
  have ha_pos : 1 ≤ a := by
    by_contra h0
    have hzero : a = 0 := by omega
    have hall : ∀ v : V, c v = true := by
      intro v
      cases hv : c v
      · have hmem : v ∈ Finset.univ.filter (fun x => c x = false) := by simp [hv]
        have hpos' : 0 < a := Finset.card_pos.mpr ⟨v, hmem⟩
        omega
      · rfl
    obtain ⟨v₀⟩ := hT.connected.nonempty
    have hother : ∃ v₁ : V, v₁ ≠ v₀ := by
      by_contra h; push Not at h
      have : Fintype.card V ≤ 1 := Fintype.card_le_one_iff.mpr fun x y => (h x).trans (h y).symm
      omega
    obtain ⟨v₁, hv₁⟩ := hother
    obtain ⟨p⟩ := hT.connected.preconnected v₀ v₁
    cases p with
    | nil => exact absurd rfl hv₁
    | @cons _ w _ hadj _ => exact hc v₀ w hadj ((hall v₀).trans (hall w).symm)
  by_cases ha1 : a = 1
  · exact star_iso_of_part_eq_one T T' hcard (by omega) hT hT' c hc c' hc' ha1 (ha_eq.symm.trans ha1)
  · by_cases hbal_case : 2 * a = Fintype.card V
    · exact hbal V W T T' hcard h30 hT hT' hcoeff ⟨c, hc, hbal_case⟩ ⟨c', hc', by omega⟩
    · exact hunbal V W T T' hcard h30 hT hT' hcoeff ⟨a, c, c', by omega, by omega, hc, rfl, hc', ha_eq.symm⟩

end OMA.R_opg_does_the_symmetric_chromatic_function_distinguish_trees_R1_H2_R1
