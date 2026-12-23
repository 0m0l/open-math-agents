-- Credit: @longvvy
import OMAReductions.R_opg_are_different_notions_of_the_crossing_number_the_same_R1_H2_R1

/-!
# Gluing Drawings at at Most One Common Vertex

We prove `cr (A ⊔ B) ≤ cr A + cr B` whenever `(A.support ∩ B.support).Subsingleton`:

1. Every finite simple graph admits a `Good` drawing on the parabola `x ↦ (x, x²)` with straight
   segments, so `cr A` and `cr B` are realized by optimal `Good` drawings `D_A` and `D_B`.
2. For any `Good` drawing, the swap `(e, f, x) ↦ (f, e, x)` is a fixed-point-free involution on
   `crossings`, so `crossings.ncard` is even.
3. If `A.support ∩ B.support = ∅`, we translate `D_B` outside a ball containing `D_A` and place
   isolated vertices farther out.
4. If `A.support ∩ B.support = {z}`, we straighten edges incident to `z` radially inside a small
   ball `closedBall (pos z) r` avoiding all other vertices, non-incident edges, and crossings;
   translate `z` to `0`, rotate a missing rational unit direction to `(-1, 0)`, and apply the global
   shear homeomorphism `(x, y) ↦ (x + M |y|, y)` so an open disk `ball (-ρ, 0) ρ` tangent at `0`
   avoids the entire drawing. Inverting the prepared drawing of `B` in its empty tangent disk maps
   all of `B \ {z}` strictly inside `A`'s empty tangent disk while gluing `z` to `0`, adding zero
   crossings.
-/

open OMA.S_opg_are_different_notions_of_the_crossing_number_the_same
open SimpleGraph Set

namespace CrossingGlue

/-- Construct a point in `P = EuclideanSpace ℝ (Fin 2)` from its two coordinates. -/
private abbrev mkP (x y : ℝ) : P := WithLp.toLp 2 ![x, y]

private lemma mkP_apply_zero (x y : ℝ) : mkP x y 0 = x := rfl
private lemma mkP_apply_one (x y : ℝ) : mkP x y 1 = y := rfl

private lemma norm_sq_eq (p : P) : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_two]

private lemma norm_mkP_sq (x y : ℝ) : ‖mkP x y‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [norm_sq_eq]; rfl

private lemma p_ext {p q : P} (h0 : p 0 = q 0) (h1 : p 1 = q 1) : p = q := by
  ext i; fin_cases i
  · exact h0
  · exact h1

private lemma continuous_mkP {X : Type*} [TopologicalSpace X] {f g : X → ℝ}
    (hf : Continuous f) (hg : Continuous g) : Continuous (fun t => mkP (f t) (g t)) := by
  have hpi : Continuous (fun t => (![f t, g t] : Fin 2 → ℝ)) := by
    apply continuous_pi
    intro i; fin_cases i
    · simpa using hf
    · simpa using hg
  exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp hpi

private lemma continuous_coord0 : Continuous (fun p : P => p 0) :=
  (continuous_apply (0 : Fin 2)).comp (EuclideanSpace.equiv (Fin 2) ℝ).continuous

private lemma continuous_coord1 : Continuous (fun p : P => p 1) :=
  (continuous_apply (1 : Fin 2)).comp (EuclideanSpace.equiv (Fin 2) ℝ).continuous

/-! ### 1. Parity of `D.crossings.ncard` -/

private lemma even_card_of_involution {α : Type*} [DecidableEq α] (s : Finset α)
    (f : α → α) (hmem : ∀ x ∈ s, f x ∈ s) (hinv : ∀ x ∈ s, f (f x) = x)
    (hne : ∀ x ∈ s, f x ≠ x) : Even s.card := by
  induction hn : s.card using Nat.strong_induction_on generalizing s with
  | h n ih =>
    by_cases he : s = ∅
    · subst he; exact ⟨0, by simpa using hn.symm⟩
    · obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr he
      have hfx : f x ∈ s := hmem x hx
      have hne_x : f x ≠ x := hne x hx
      let s' : Finset α := (s.erase x).erase (f x)
      have hcard : s'.card + 2 = s.card := by
        have h1 : f x ∈ s.erase x := Finset.mem_erase.mpr ⟨hne_x, hfx⟩
        have hc1 : (s.erase x).card + 1 = s.card := Finset.card_erase_add_one hx
        have hc2 : s'.card + 1 = (s.erase x).card := Finset.card_erase_add_one h1
        omega
      have hmem' : ∀ y ∈ s', f y ∈ s' := by
        intro y hy
        have hy1 : y ≠ f x := (Finset.mem_erase.mp hy).1
        have hy2 : y ∈ s.erase x := (Finset.mem_erase.mp hy).2
        have hy3 : y ≠ x := (Finset.mem_erase.mp hy2).1
        have hy4 : y ∈ s := (Finset.mem_erase.mp hy2).2
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hmem y hy4⟩⟩
        · intro h
          have := congrArg f h
          rw [hinv y hy4, hinv x hx] at this
          exact hy3 this
        · intro h
          have := congrArg f h
          rw [hinv y hy4] at this
          exact hy1 this
      have hsub : s' ⊆ s :=
        (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
      have hev' : Even s'.card :=
        ih s'.card (by omega) s' hmem' (fun y hy => hinv y (hsub hy))
          (fun y hy => hne y (hsub hy)) rfl
      rcases hev' with ⟨k, hk⟩
      exact ⟨k + 1, by omega⟩

private lemma even_crossings_ncard {V : Type} {G : SimpleGraph V}
    (D : Drawing G) (hD : D.Good) : Even D.crossings.ncard := by
  classical
  change D.crossings.Finite at hD
  rw [Set.ncard_eq_toFinset_card D.crossings hD]
  apply even_card_of_involution hD.toFinset (fun p => (p.2.1, p.1, p.2.2))
  · intro p hp
    rw [Set.Finite.mem_toFinset] at hp ⊢
    exact ⟨hp.2.1, hp.1, hp.2.2.1.symm, hp.2.2.2.2, hp.2.2.2.1⟩
  · intro p _; rfl
  · intro p hp h
    rw [Set.Finite.mem_toFinset] at hp
    exact hp.2.2.1 (congrArg Prod.fst h).symm

/-! ### 2. Every finite simple graph has a `Good` drawing (on the parabola) -/

private noncomputable def parabolaDrawing {V : Type} [Fintype V] (G : SimpleGraph V) :
    Drawing G :=
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let pos : V → P := fun v => mkP (e v : ℝ) ((e v : ℝ) ^ 2)
  have hpos_inj : Function.Injective pos := by
    intro u v h
    have h0 : (e u : ℝ) = (e v : ℝ) := congrArg (fun p : P => p 0) h
    have h1 : (e u : ℕ) = (e v : ℕ) := by exact_mod_cast h0
    exact e.injective (Fin.ext h1)
  { pos := pos
    pos_inj := hpos_inj
    arc := fun d =>
      { toFun := fun t => (1 - (t : ℝ)) • pos d.fst + (t : ℝ) • pos d.snd
        continuous_toFun := by
          have hc : Continuous (fun t : unitInterval => (t : ℝ)) := continuous_subtype_val
          exact ((continuous_const.sub hc).smul continuous_const).add (hc.smul continuous_const)
        source' := by simp
        target' := by simp }
    arc_inj := fun d t₁ t₂ h => by
      have hne : (e d.fst : ℝ) ≠ (e d.snd : ℝ) := by
        intro heq
        have : d.fst = d.snd := e.injective (Fin.ext (by exact_mod_cast heq))
        exact d.adj.ne this
      have h0 : (1 - (t₁ : ℝ)) * (e d.fst : ℝ) + (t₁ : ℝ) * (e d.snd : ℝ) =
          (1 - (t₂ : ℝ)) * (e d.fst : ℝ) + (t₂ : ℝ) * (e d.snd : ℝ) := by
        simpa [pos, mkP] using congrArg (fun p : P => p 0) h
      have hmul : ((t₁ : ℝ) - (t₂ : ℝ)) * ((e d.snd : ℝ) - (e d.fst : ℝ)) = 0 := by linarith
      have ht : (t₁ : ℝ) = (t₂ : ℝ) := by
        rcases mul_eq_zero.mp hmul with h1 | h2
        · linarith
        · exact absurd (by linarith : (e d.fst : ℝ) = (e d.snd : ℝ)) hne
      exact Subtype.ext ht
    arc_symm := fun d => by
      ext t i
      change ((1 - (t : ℝ)) • pos d.snd + (t : ℝ) • pos d.fst) i =
        ((1 - (1 - (t : ℝ))) • pos d.fst + (1 - (t : ℝ)) • pos d.snd) i
      simp [sub_sub_cancel, add_comm]
    arc_avoids := fun d t ht hmem => by
      rcases hmem with ⟨w, hw⟩
      have h0 : (1 - (t : ℝ)) * (e d.fst : ℝ) + (t : ℝ) * (e d.snd : ℝ) = (e w : ℝ) := by
        simpa [pos, mkP] using congrArg (fun p : P => p 0) hw.symm
      have h1 : (1 - (t : ℝ)) * (e d.fst : ℝ) ^ 2 + (t : ℝ) * (e d.snd : ℝ) ^ 2 =
          (e w : ℝ) ^ 2 := by
        simpa [pos, mkP] using congrArg (fun p : P => p 1) hw.symm
      have hne : (e d.fst : ℝ) ≠ (e d.snd : ℝ) := by
        intro heq
        exact d.adj.ne (e.injective (Fin.ext (by exact_mod_cast heq)))
      have hpos_sq : 0 < ((e d.fst : ℝ) - (e d.snd : ℝ)) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
      have hprod : 0 < (t : ℝ) * (1 - (t : ℝ)) * ((e d.fst : ℝ) - (e d.snd : ℝ)) ^ 2 :=
        mul_pos (mul_pos ht.1 (sub_pos.mpr ht.2)) hpos_sq
      nlinarith }

private lemma good_of_subsingleton_inter {V : Type} [Fintype V] {G : SimpleGraph V}
    (D : Drawing G)
    (hsub : ∀ e₁ e₂ : Sym2 V, e₁ ≠ e₂ → (D.inner e₁ ∩ D.inner e₂).Subsingleton) : D.Good := by
  classical
  let pairs : Set (Sym2 V × Sym2 V) := {ef | ef.1 ≠ ef.2}
  have hsub_all : D.crossings ⊆
      ⋃ ef ∈ pairs, (fun x => (ef.1, ef.2, x)) '' (D.inner ef.1 ∩ D.inner ef.2) := by
    rintro ⟨e₁, e₂, x⟩ ⟨_, _, hne, hx⟩
    exact Set.mem_iUnion₂.mpr ⟨(e₁, e₂), hne, ⟨x, hx, rfl⟩⟩
  have hU : (⋃ ef ∈ pairs, (fun x => (ef.1, ef.2, x)) '' (D.inner ef.1 ∩ D.inner ef.2)).Finite :=
    (Set.toFinite pairs).biUnion fun ef hef =>
      (hsub ef.1 ef.2 hef).finite.image (fun x => (ef.1, ef.2, x))
  exact hU.subset hsub_all

private lemma parabolaDrawing_good {V : Type} [Fintype V] (G : SimpleGraph V) :
    (parabolaDrawing G).Good := by
  classical
  set D := parabolaDrawing G
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  have hline : ∀ (d : G.Dart) (t : unitInterval),
      D.arc d t 1 = ((e d.fst : ℝ) + (e d.snd : ℝ)) * (D.arc d t 0) -
        (e d.fst : ℝ) * (e d.snd : ℝ) := by
    intro d t
    have h0 : D.arc d t 0 = (1 - (t : ℝ)) * (e d.fst : ℝ) + (t : ℝ) * (e d.snd : ℝ) := by
      change ((1 - (t : ℝ)) • mkP (e d.fst : ℝ) ((e d.fst : ℝ) ^ 2) +
        (t : ℝ) • mkP (e d.snd : ℝ) ((e d.snd : ℝ) ^ 2)) 0 = _
      simp [mkP]
    have h1 : D.arc d t 1 = (1 - (t : ℝ)) * (e d.fst : ℝ) ^ 2 + (t : ℝ) * (e d.snd : ℝ) ^ 2 := by
      change ((1 - (t : ℝ)) • mkP (e d.fst : ℝ) ((e d.fst : ℝ) ^ 2) +
        (t : ℝ) • mkP (e d.snd : ℝ) ((e d.snd : ℝ) ^ 2)) 1 = _
      simp [mkP]
    rw [h0, h1]; ring
  apply good_of_subsingleton_inter D
  intro e₁ e₂ hne p hp q hq
  rcases Set.mem_iUnion.mp hp.1 with ⟨d₁, hd₁⟩
  rcases Set.mem_iUnion.mp hd₁ with ⟨he₁, t₁, _, rfl⟩
  rcases Set.mem_iUnion.mp hp.2 with ⟨d₂, hd₂⟩
  rcases Set.mem_iUnion.mp hd₂ with ⟨he₂, t₂, _, hp₂⟩
  rcases Set.mem_iUnion.mp hq.1 with ⟨d₁', hd₁'⟩
  rcases Set.mem_iUnion.mp hd₁' with ⟨he₁', t₁', _, rfl⟩
  rcases Set.mem_iUnion.mp hq.2 with ⟨d₂', hd₂'⟩
  rcases Set.mem_iUnion.mp hd₂' with ⟨he₂', t₂', _, hq₂⟩
  have hsum_prod : ∀ (d d' : G.Dart), d.edge = d'.edge →
      (e d.fst : ℝ) + (e d.snd : ℝ) = (e d'.fst : ℝ) + (e d'.snd : ℝ) ∧
      (e d.fst : ℝ) * (e d.snd : ℝ) = (e d'.fst : ℝ) * (e d'.snd : ℝ) := by
    intro d d' heq
    have hpair : s(d.fst, d.snd) = s(d'.fst, d'.snd) := heq
    rw [Sym2.eq_iff] at hpair
    rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]; exact ⟨rfl, rfl⟩
    · rw [h1, h2]; exact ⟨add_comm _ _, mul_comm _ _⟩
  obtain ⟨hs1, hp1⟩ := hsum_prod d₁ d₁' (he₁.trans he₁'.symm)
  obtain ⟨hs2, hp2⟩ := hsum_prod d₂ d₂' (he₂.trans he₂'.symm)
  have hp_l1 := hline d₁ t₁
  have hq_l1 := hline d₁' t₁'
  rw [← hs1, ← hp1] at hq_l1
  have hp_l2 : D.arc d₁ t₁ 1 = ((e d₂.fst : ℝ) + (e d₂.snd : ℝ)) * (D.arc d₁ t₁ 0) -
      (e d₂.fst : ℝ) * (e d₂.snd : ℝ) := by
    rw [← hp₂]; exact hline d₂ t₂
  have hq_l2 : D.arc d₁' t₁' 1 = ((e d₂.fst : ℝ) + (e d₂.snd : ℝ)) * (D.arc d₁' t₁' 0) -
      (e d₂.fst : ℝ) * (e d₂.snd : ℝ) := by
    rw [← hq₂]
    have hl := hline d₂' t₂'
    rw [← hs2, ← hp2] at hl
    exact hl
  by_contra hne_pq
  have hx_ne : D.arc d₁ t₁ 0 ≠ D.arc d₁' t₁' 0 := by
    intro hx
    apply hne_pq
    apply p_ext hx
    rw [hp_l1, hq_l1, hx]
  have hdiff : (((e d₁.fst : ℝ) + (e d₁.snd : ℝ)) - ((e d₂.fst : ℝ) + (e d₂.snd : ℝ))) *
      (D.arc d₁ t₁ 0 - D.arc d₁' t₁' 0) = 0 := by linarith
  have hs_eq : (e d₁.fst : ℝ) + (e d₁.snd : ℝ) = (e d₂.fst : ℝ) + (e d₂.snd : ℝ) := by
    rcases mul_eq_zero.mp hdiff with h1 | h2
    · linarith
    · exact absurd (sub_eq_zero.mp h2) hx_ne
  have hprod_eq : (e d₁.fst : ℝ) * (e d₁.snd : ℝ) = (e d₂.fst : ℝ) * (e d₂.snd : ℝ) := by
    rw [hs_eq] at hp_l1
    linarith
  have hfac : ((e d₂.fst : ℝ) - (e d₁.fst : ℝ)) * ((e d₂.fst : ℝ) - (e d₁.snd : ℝ)) = 0 := by
    nlinarith
  have hmem_e : s(d₁.fst, d₁.snd) = s(d₂.fst, d₂.snd) := by
    rcases mul_eq_zero.mp hfac with ha | hb
    · have h1 : (e d₂.fst : ℝ) = (e d₁.fst : ℝ) := sub_eq_zero.mp ha
      have h2 : (e d₂.snd : ℝ) = (e d₁.snd : ℝ) := by linarith
      have hf : d₂.fst = d₁.fst := e.injective (Fin.ext (by exact_mod_cast h1))
      have hs : d₂.snd = d₁.snd := e.injective (Fin.ext (by exact_mod_cast h2))
      rw [hf, hs]
    · have h1 : (e d₂.fst : ℝ) = (e d₁.snd : ℝ) := sub_eq_zero.mp hb
      have h2 : (e d₂.snd : ℝ) = (e d₁.fst : ℝ) := by linarith
      have hf : d₂.fst = d₁.snd := e.injective (Fin.ext (by exact_mod_cast h1))
      have hs : d₂.snd = d₁.fst := e.injective (Fin.ext (by exact_mod_cast h2))
      rw [hf, hs, Sym2.eq_swap]
  exact hne (he₁.symm.trans (hmem_e.trans he₂))

private lemma exists_optimal_drawing {V : Type} [Fintype V] (G : SimpleGraph V) :
    ∃ D : Drawing G, D.Good ∧ cr G = D.crossings.ncard / 2 := by
  have hne : {n | ∃ D : Drawing G, D.Good ∧ n = D.crossings.ncard / 2}.Nonempty :=
    ⟨_, parabolaDrawing G, parabolaDrawing_good G, rfl⟩
  exact Nat.sInf_mem hne

/-! ### 3. Compactness / boundedness of a drawing -/

/-- All points occupied by vertices in `S` and arcs of `D`. -/
private def drawingSet {V : Type} {G : SimpleGraph V} (D : Drawing G) (S : Set V) : Set P :=
  (D.pos '' S) ∪ ⋃ d : G.Dart, range (D.arc d)

private lemma isCompact_drawingSet {V : Type} [Fintype V] {G : SimpleGraph V}
    (D : Drawing G) (S : Set V) : IsCompact (drawingSet D S) := by
  apply IsCompact.union
  · exact ((Set.toFinite S).image D.pos).isCompact
  · classical
    exact isCompact_iUnion fun d => isCompact_range (D.arc d).continuous

private lemma exists_radius_bound {V : Type} [Fintype V] {G : SimpleGraph V}
    (D : Drawing G) (S : Set V) : ∃ R : ℝ, 0 < R ∧ ∀ x ∈ drawingSet D S, ‖x‖ ≤ R := by
  obtain ⟨R, hR⟩ := (isCompact_drawingSet D S).isBounded.subset_closedBall (0 : P)
  refine ⟨max R 1, by positivity, fun x hx => ?_⟩
  have h1 : ‖x‖ ≤ R := by
    have := hR hx
    simpa [Metric.mem_closedBall, dist_zero_right] using this
  exact le_trans h1 (le_max_left R 1)

/-! ### 4. Mapping a drawing along an injective continuous map on a domain `U` -/

private def mapDrawingOn {V : Type} {G : SimpleGraph V} (D : Drawing G)
    (U : Set P) (f : P → P)
    (hpos : ∀ v, D.pos v ∈ U)
    (harc : ∀ (d : G.Dart) (t : unitInterval), D.arc d t ∈ U)
    (hcont : ContinuousOn f U)
    (hinj : Set.InjOn f U) : Drawing G where
  pos := fun v => f (D.pos v)
  pos_inj := fun u v h => D.pos_inj (hinj (hpos u) (hpos v) h)
  arc := fun d =>
    { toFun := fun t => f (D.arc d t)
      continuous_toFun := hcont.comp_continuous (D.arc d).continuous (harc d)
      source' := by simp
      target' := by simp }
  arc_inj := fun d t₁ t₂ h => D.arc_inj d (hinj (harc d t₁) (harc d t₂) h)
  arc_symm := fun d => by
    apply Path.ext
    funext t
    change f (D.arc d.symm t) = f (D.arc d (unitInterval.symm t))
    rw [D.arc_symm]
    rfl
  arc_avoids := fun d t ht ⟨v, hv⟩ =>
    D.arc_avoids d t ht ⟨v, hinj (hpos v) (harc d t) hv⟩

private lemma mapDrawingOn_inner {V : Type} {G : SimpleGraph V} (D : Drawing G)
    (U : Set P) (f : P → P)
    (hpos : ∀ v, D.pos v ∈ U)
    (harc : ∀ (d : G.Dart) (t : unitInterval), D.arc d t ∈ U)
    (hcont : ContinuousOn f U) (hinj : Set.InjOn f U) (e : Sym2 V) :
    (mapDrawingOn D U f hpos harc hcont hinj).inner e = f '' D.inner e := by
  ext y
  simp only [Drawing.inner, mapDrawingOn, Set.mem_iUnion, Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨d, he, t, ht, rfl⟩
    exact ⟨D.arc d t, ⟨d, he, t, ht, rfl⟩, rfl⟩
  · rintro ⟨x, ⟨d, he, t, ht, rfl⟩, rfl⟩
    exact ⟨d, he, t, ht, rfl⟩

private lemma mapDrawingOn_good_ncard {V : Type} {G : SimpleGraph V} (D : Drawing G)
    (U : Set P) (f : P → P)
    (hpos : ∀ v, D.pos v ∈ U)
    (harc : ∀ (d : G.Dart) (t : unitInterval), D.arc d t ∈ U)
    (hcont : ContinuousOn f U) (hinj : Set.InjOn f U) (hD : D.Good) :
    (mapDrawingOn D U f hpos harc hcont hinj).Good ∧
      (mapDrawingOn D U f hpos harc hcont hinj).crossings.ncard = D.crossings.ncard := by
  let D' := mapDrawingOn D U f hpos harc hcont hinj
  let φ : Sym2 V × Sym2 V × P → Sym2 V × Sym2 V × P := fun p => (p.1, p.2.1, f p.2.2)
  have hinner_sub : ∀ e, D.inner e ⊆ U := by
    intro e x hx
    rcases Set.mem_iUnion.mp hx with ⟨d, hd⟩
    rcases Set.mem_iUnion.mp hd with ⟨_, t, _, rfl⟩
    exact harc d t
  have hcross : D'.crossings = φ '' D.crossings := by
    ext ⟨e₁, e₂, y⟩
    simp only [Drawing.crossings, Set.mem_ofPred_eq, Set.mem_image, φ, D']
    rw [mapDrawingOn_inner, mapDrawingOn_inner]
    constructor
    · rintro ⟨he₁, he₂, hne, ⟨x₁, hx₁, rfl⟩, ⟨x₂, hx₂, hx2eq⟩⟩
      have hx : x₁ = x₂ := hinj (hinner_sub e₁ hx₁) (hinner_sub e₂ hx₂) hx2eq.symm
      subst hx
      exact ⟨(e₁, e₂, x₁), ⟨he₁, he₂, hne, hx₁, hx₂⟩, rfl⟩
    · rintro ⟨⟨e₁', e₂', x⟩, ⟨he₁, he₂, hne, hx₁, hx₂⟩, h⟩
      rcases Prod.mk.inj h with ⟨rfl, h'⟩
      rcases Prod.mk.inj h' with ⟨rfl, rfl⟩
      exact ⟨he₁, he₂, hne, ⟨x, hx₁, rfl⟩, ⟨x, hx₂, rfl⟩⟩
  have hφ_inj : Set.InjOn φ D.crossings := by
    rintro ⟨e₁, e₂, x⟩ hx ⟨e₁', e₂', y⟩ hy h
    rcases Prod.mk.inj h with ⟨rfl, h'⟩
    rcases Prod.mk.inj h' with ⟨rfl, hxy⟩
    have := hinj (hinner_sub e₁ hx.2.2.2.1) (hinner_sub e₁ hy.2.2.2.1) hxy
    subst this; rfl
  refine ⟨?_, ?_⟩
  · change D'.crossings.Finite
    rw [hcross]
    exact hD.image φ
  · change D'.crossings.ncard = D.crossings.ncard
    rw [hcross, hφ_inj.ncard_image]

/-! ### 5. Radial straightening at a single vertex `z` -/

/-- Radius `r > 0` around `0 = D.pos z` avoiding all other vertices, non-incident edges, and crossings. -/
private lemma exists_clear_radius {V : Type} [Fintype V] {G : SimpleGraph V}
    (D : Drawing G) (hD : D.Good) (z : V) (hz : D.pos z = 0) :
    ∃ r : ℝ, 0 < r ∧
      (∀ v : V, v ≠ z → r < ‖D.pos v‖) ∧
      (∀ (d : G.Dart), d.fst ≠ z → d.snd ≠ z → ∀ t : unitInterval, r < ‖D.arc d t‖) ∧
      (∀ p ∈ D.crossings, r < ‖p.2.2‖) := by
  classical
  let K : Set P :=
    (D.pos '' {v : V | v ≠ z}) ∪
    (⋃ (d : G.Dart) (_ : d.fst ≠ z ∧ d.snd ≠ z), range (D.arc d)) ∪
    (Prod.snd ∘ Prod.snd '' D.crossings)
  have hK_comp : IsCompact K := by
    apply IsCompact.union
    · apply IsCompact.union
      · exact ((Set.toFinite _).image D.pos).isCompact
      · exact isCompact_iUnion fun d => isCompact_iUnion fun _ => isCompact_range (D.arc d).continuous
    · exact (hD.image (Prod.snd ∘ Prod.snd)).isCompact
  have hzero : (0 : P) ∉ K := by
    rintro ((⟨v, hv, hv0⟩ | hmem) | ⟨p, hp, hp0⟩)
    · exact hv (D.pos_inj (hv0.trans hz.symm))
    · rcases Set.mem_iUnion.mp hmem with ⟨d, hd⟩
      rcases Set.mem_iUnion.mp hd with ⟨⟨h1, h2⟩, t, ht0⟩
      by_cases ht0' : (t : ℝ) = 0
      · have ht : t = 0 := Subtype.ext ht0'
        subst ht; simp only [Path.source] at ht0
        exact h1 (D.pos_inj (ht0.trans hz.symm))
      · by_cases ht1' : (t : ℝ) = 1
        · have ht : t = 1 := Subtype.ext ht1'
          subst ht; simp only [Path.target] at ht0
          exact h2 (D.pos_inj (ht0.trans hz.symm))
        · have hioo : (t : ℝ) ∈ Ioo (0 : ℝ) 1 :=
            ⟨lt_of_le_of_ne t.2.1 (Ne.symm ht0'), lt_of_le_of_ne t.2.2 ht1'⟩
          exact D.arc_avoids d t hioo ⟨z, hz.trans ht0.symm⟩
    · have hin : p.2.2 ∈ D.inner p.1 := hp.2.2.2.1
      rcases Set.mem_iUnion.mp hin with ⟨d, hd⟩
      rcases Set.mem_iUnion.mp hd with ⟨_, t, ht, hdt⟩
      have h0 : D.arc d t = D.pos z := hdt.trans (hp0.trans hz.symm)
      exact D.arc_avoids d t ht ⟨z, h0.symm⟩
  by_cases hKne : K.Nonempty
  · obtain ⟨x₀, hx₀, hmin⟩ := hK_comp.exists_isMinOn hKne continuous_norm.continuousOn
    have hx₀_pos : 0 < ‖x₀‖ := norm_pos_iff.mpr fun h => hzero (h ▸ hx₀)
    refine ⟨‖x₀‖ / 2, by positivity, ?_, ?_, ?_⟩
    · intro v hv
      have hle : ‖x₀‖ ≤ ‖D.pos v‖ := hmin (Or.inl (Or.inl ⟨v, hv, rfl⟩))
      linarith
    · intro d h1 h2 t
      have hmem : D.arc d t ∈ K :=
        Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨d, Set.mem_iUnion.mpr ⟨⟨h1, h2⟩, t, rfl⟩⟩))
      have hle : ‖x₀‖ ≤ ‖D.arc d t‖ := hmin hmem
      linarith
    · intro p hp
      have hle : ‖x₀‖ ≤ ‖p.2.2‖ := hmin (Or.inr ⟨p, hp, rfl⟩)
      linarith
  · rw [Set.not_nonempty_iff_eq_empty] at hKne
    refine ⟨1, zero_lt_one, ?_, ?_, ?_⟩
    · intro v hv
      exact absurd (show D.pos v ∈ K from Or.inl (Or.inl ⟨v, hv, rfl⟩)) (by rw [hKne]; simp)
    · intro d h1 h2 t
      have hmem : D.arc d t ∈ K :=
        Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨d, Set.mem_iUnion.mpr ⟨⟨h1, h2⟩, t, rfl⟩⟩))
      exact absurd hmem (by rw [hKne]; simp)
    · intro p hp
      exact absurd (show p.2.2 ∈ K from Or.inr ⟨p, hp, rfl⟩) (by rw [hKne]; simp)

/-- Last exit time of a path `γ` from `closedBall 0 r`. -/
private lemma exists_last_exit (γ : Path (0 : P) y) (r : ℝ) (hr : 0 < r) (hy : r < ‖y‖) :
    ∃ t₀ : unitInterval, 0 < (t₀ : ℝ) ∧ (t₀ : ℝ) < 1 ∧ ‖γ t₀‖ = r ∧
      ∀ t : unitInterval, t₀ < t → r < ‖γ t‖ := by
  let T : Set unitInterval := {t | ‖γ t‖ ≤ r}
  have hT_closed : IsClosed T :=
    isClosed_le (continuous_norm.comp γ.continuous) continuous_const
  have hT_comp : IsCompact T := hT_closed.isCompact
  have h0T : (0 : unitInterval) ∈ T := by simp [T, hr.le]
  obtain ⟨t₀, ht₀T, ht₀max⟩ := hT_comp.exists_isMaxOn ⟨0, h0T⟩ continuousOn_id
  have ht₀_lt1 : (t₀ : ℝ) < 1 := by
    by_contra hge
    have h1 : (t₀ : ℝ) = 1 := le_antisymm t₀.2.2 (not_lt.mp hge)
    have h1' : t₀ = 1 := Subtype.ext h1
    rw [h1'] at ht₀T
    simp only [T, Set.mem_ofPred_eq, Path.target] at ht₀T
    linarith
  have hgt : ∀ t : unitInterval, t₀ < t → r < ‖γ t‖ := by
    intro t ht
    by_contra hle
    have hmem : t ∈ T := not_lt.mp hle
    exact not_le_of_gt ht (ht₀max hmem)
  have hnorm_eq : ‖γ t₀‖ = r := by
    apply le_antisymm ht₀T
    by_contra hlt
    have hopen : IsOpen {t : unitInterval | ‖γ t‖ < r} :=
      isOpen_lt (continuous_norm.comp γ.continuous) continuous_const
    obtain ⟨ε, hεpos, hεball⟩ := Metric.isOpen_iff.mp hopen t₀ (not_le.mp hlt)
    let δ : ℝ := min (ε / 2) ((1 - (t₀ : ℝ)) / 2)
    have hδpos : 0 < δ := lt_min (by linarith) (by linarith)
    have ht1_mem : (t₀ : ℝ) + δ ∈ Icc (0 : ℝ) 1 := by
      refine ⟨by linarith [t₀.2.1], ?_⟩
      have : δ ≤ (1 - (t₀ : ℝ)) / 2 := min_le_right _ _
      linarith
    let t₁ : unitInterval := ⟨(t₀ : ℝ) + δ, ht1_mem⟩
    have hdist : dist t₁ t₀ < ε := by
      rw [Subtype.dist_eq, Real.dist_eq]
      have h1 : δ ≤ ε / 2 := min_le_left _ _
      rw [abs_of_pos (by linarith : (t₀ : ℝ) + δ - (t₀ : ℝ) > 0)]
      linarith
    have h1lt : ‖γ t₁‖ < r := hεball hdist
    have ht₀lt : t₀ < t₁ := by change (t₀ : ℝ) < (t₀ : ℝ) + δ; linarith
    exact not_lt_of_ge (le_of_lt h1lt) (hgt t₁ ht₀lt)
  have ht₀_pos : 0 < (t₀ : ℝ) := by
    by_contra hle
    have h0 : (t₀ : ℝ) = 0 := le_antisymm (not_lt.mp hle) t₀.2.1
    have h0' : t₀ = 0 := Subtype.ext h0
    rw [h0', Path.source, norm_zero] at hnorm_eq
    linarith
  exact ⟨t₀, ht₀_pos, ht₀_lt1, hnorm_eq, hgt⟩

/-- Straighten a `Good` drawing `D` radially inside `closedBall 0 r` around `z` (`D.pos z = 0`). -/
private lemma exists_straightened_drawing {V : Type} [Fintype V] {G : SimpleGraph V}
    (D : Drawing G) (hD : D.Good) (z : V) (hz : D.pos z = 0) :
    ∃ (D' : Drawing G) (r : ℝ) (Q : Finset P),
      D'.Good ∧ D'.crossings.ncard ≤ D.crossings.ncard ∧
      D'.pos = D.pos ∧ 0 < r ∧
      (∀ q ∈ Q, ‖q‖ = r) ∧
      (∀ x ∈ drawingSet D' Set.univ, ‖x‖ ≤ r → x = 0 ∨ ∃ q ∈ Q, ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ x = s • q) := by
  classical
  obtain ⟨r, hr, hv_far, hnoninc_far, hcross_far⟩ := exists_clear_radius D hD z hz
  -- For each dart d with d.fst = z, pick its last exit time t₀(d) and exit point p(d)
  have hexit : ∀ d : G.Dart, d.fst = z →
      ∃ t₀ : unitInterval, 0 < (t₀ : ℝ) ∧ (t₀ : ℝ) < 1 ∧ ‖D.arc d t₀‖ = r ∧
        ∀ t : unitInterval, t₀ < t → r < ‖D.arc d t‖ := by
    intro d hd
    let γ : Path (0 : P) (D.pos d.snd) := (D.arc d).cast (by rw [hd, hz]) rfl
    have hy : r < ‖D.pos d.snd‖ := hv_far d.snd (hd ▸ d.adj.ne.symm)
    obtain ⟨t₀, h1, h2, h3, h4⟩ := exists_last_exit γ r hr hy
    exact ⟨t₀, h1, h2, h3, h4⟩
  let t₀ : ∀ d : G.Dart, d.fst = z → unitInterval := fun d hd => (hexit d hd).choose
  have ht₀_pos : ∀ d hd, 0 < ((t₀ d hd : unitInterval) : ℝ) := fun d hd => (hexit d hd).choose_spec.1
  have ht₀_lt1 : ∀ d hd, ((t₀ d hd : unitInterval) : ℝ) < 1 := fun d hd => (hexit d hd).choose_spec.2.1
  have ht₀_norm : ∀ d hd, ‖D.arc d (t₀ d hd)‖ = r := fun d hd => (hexit d hd).choose_spec.2.2.1
  have ht₀_gt : ∀ d hd (t : unitInterval), t₀ d hd < t → r < ‖D.arc d t‖ :=
    fun d hd => (hexit d hd).choose_spec.2.2.2
  -- Straightened path for darts with d.fst = z
  let straightPath : ∀ d : G.Dart, d.fst = z → Path (D.pos d.fst) (D.pos d.snd) := fun d hd =>
    { toFun := fun t =>
        if (t : ℝ) ≤ (t₀ d hd : ℝ) then ((t : ℝ) / (t₀ d hd : ℝ)) • D.arc d (t₀ d hd) else D.arc d t
      continuous_toFun := by
        have hc : Continuous (fun t : unitInterval => (t : ℝ)) := continuous_subtype_val
        apply Continuous.if_le
        · exact (hc.div_const _).smul continuous_const
        · exact (D.arc d).continuous
        · exact hc
        · exact continuous_const
        · intro t ht
          have hteq : t = t₀ d hd := Subtype.ext ht
          rw [ht, div_self (ne_of_gt (ht₀_pos d hd)), one_smul, hteq]
      source' := by
        change (if (0 : ℝ) ≤ (t₀ d hd : ℝ) then ((0 : ℝ) / (t₀ d hd : ℝ)) • D.arc d (t₀ d hd)
          else D.arc d 0) = _
        rw [if_pos (ht₀_pos d hd).le]
        simp [hd, hz]
      target' := by
        change (if (1 : ℝ) ≤ (t₀ d hd : ℝ) then ((1 : ℝ) / (t₀ d hd : ℝ)) • D.arc d (t₀ d hd)
          else D.arc d 1) = _
        rw [if_neg (not_le.mpr (ht₀_lt1 d hd))]
        simp }
  -- Helper: injectivity and norm properties of straightPath
  have hsp_norm_le : ∀ d hd (t : unitInterval), (t : ℝ) ≤ (t₀ d hd : ℝ) →
      ‖straightPath d hd t‖ = ((t : ℝ) / (t₀ d hd : ℝ)) * r := by
    intro d hd t ht
    change ‖if (t : ℝ) ≤ (t₀ d hd : ℝ) then ((t : ℝ) / (t₀ d hd : ℝ)) • D.arc d (t₀ d hd)
      else D.arc d t‖ = _
    rw [if_pos ht, norm_smul, Real.norm_of_nonneg (div_nonneg t.2.1 (ht₀_pos d hd).le), ht₀_norm d hd]
  have hsp_norm_gt : ∀ d hd (t : unitInterval), (t₀ d hd : ℝ) < (t : ℝ) →
      r < ‖straightPath d hd t‖ := by
    intro d hd t ht
    change r < ‖if (t : ℝ) ≤ (t₀ d hd : ℝ) then ((t : ℝ) / (t₀ d hd : ℝ)) • D.arc d (t₀ d hd)
      else D.arc d t‖
    rw [if_neg (not_le.mpr ht)]
    exact ht₀_gt d hd t ht
  have hsp_inj : ∀ d hd, Function.Injective (straightPath d hd) := by
    intro d hd t₁ t₂ h
    by_cases h1 : (t₁ : ℝ) ≤ (t₀ d hd : ℝ)
    · by_cases h2 : (t₂ : ℝ) ≤ (t₀ d hd : ℝ)
      · have heq : ((t₁ : ℝ) / (t₀ d hd : ℝ)) • D.arc d (t₀ d hd) =
            ((t₂ : ℝ) / (t₀ d hd : ℝ)) • D.arc d (t₀ d hd) := by
          change (if (t₁ : ℝ) ≤ (t₀ d hd : ℝ) then _ else _) =
            (if (t₂ : ℝ) ≤ (t₀ d hd : ℝ) then _ else _) at h
          rw [if_pos h1, if_pos h2] at h
          exact h
        have hne0 : D.arc d (t₀ d hd) ≠ 0 := by
          intro h0
          have hnr := ht₀_norm d hd
          rw [h0, norm_zero] at hnr
          linarith
        have hdiv : (t₁ : ℝ) / (t₀ d hd : ℝ) = (t₂ : ℝ) / (t₀ d hd : ℝ) :=
          smul_left_injective ℝ hne0 heq
        exact Subtype.ext ((div_left_inj' (ne_of_gt (ht₀_pos d hd))).mp hdiv)
      · have hn1 : ‖straightPath d hd t₁‖ ≤ r := by
          rw [hsp_norm_le d hd t₁ h1]
          have : (t₁ : ℝ) / (t₀ d hd : ℝ) ≤ 1 := (div_le_one (ht₀_pos d hd)).mpr h1
          nlinarith
        have hn2 : r < ‖straightPath d hd t₂‖ := hsp_norm_gt d hd t₂ (not_le.mp h2)
        rw [h] at hn1; linarith
    · by_cases h2 : (t₂ : ℝ) ≤ (t₀ d hd : ℝ)
      · have hn2 : ‖straightPath d hd t₂‖ ≤ r := by
          rw [hsp_norm_le d hd t₂ h2]
          have : (t₂ : ℝ) / (t₀ d hd : ℝ) ≤ 1 := (div_le_one (ht₀_pos d hd)).mpr h2
          nlinarith
        have hn1 : r < ‖straightPath d hd t₁‖ := hsp_norm_gt d hd t₁ (not_le.mp h1)
        rw [h] at hn1; linarith
      · have heq : D.arc d t₁ = D.arc d t₂ := by
          change (if (t₁ : ℝ) ≤ (t₀ d hd : ℝ) then _ else _) =
            (if (t₂ : ℝ) ≤ (t₀ d hd : ℝ) then _ else _) at h
          rw [if_neg h1, if_neg h2] at h
          exact h
        exact D.arc_inj d heq
  have hsp_avoids : ∀ d hd (t : unitInterval), (t : ℝ) ∈ Ioo (0 : ℝ) 1 →
      straightPath d hd t ∉ range D.pos := by
    intro d hd t ht ⟨v, hv⟩
    by_cases hle : (t : ℝ) ≤ (t₀ d hd : ℝ)
    · have hnorm : ‖straightPath d hd t‖ = ((t : ℝ) / (t₀ d hd : ℝ)) * r := hsp_norm_le d hd t hle
      have hpos_n : 0 < ‖straightPath d hd t‖ := by
        rw [hnorm]; exact mul_pos (div_pos ht.1 (ht₀_pos d hd)) hr
      have hle_r : ‖straightPath d hd t‖ ≤ r := by
        rw [hnorm]
        have : (t : ℝ) / (t₀ d hd : ℝ) ≤ 1 := (div_le_one (ht₀_pos d hd)).mpr hle
        nlinarith
      by_cases hvz : v = z
      · subst hvz; rw [hz] at hv; rw [← hv, norm_zero] at hpos_n; linarith
      · have hfar := hv_far v hvz
        rw [hv] at hfar; linarith
    · have heq : straightPath d hd t = D.arc d t := by
        change (if (t : ℝ) ≤ (t₀ d hd : ℝ) then _ else _) = _
        rw [if_neg hle]
      rw [heq] at hv
      exact D.arc_avoids d t ht ⟨v, hv⟩
  -- Build the full drawing D'
  let arc' : (d : G.Dart) → Path (D.pos d.fst) (D.pos d.snd) := fun d =>
    if h1 : d.fst = z then straightPath d h1
    else if h2 : d.snd = z then (straightPath d.symm h2).symm
    else D.arc d
  have harc'_symm : ∀ d : G.Dart, arc' d.symm = (arc' d).symm := by
    intro d
    by_cases h1 : d.fst = z
    · have h2 : d.snd ≠ z := h1 ▸ d.adj.ne.symm
      have hs1 : ¬ (d.symm.fst = z) := h2
      have hs2 : d.symm.snd = z := h1
      simp only [arc', h1, hs1, hs2, ↓reduceDIte]
      rfl
    · by_cases h2 : d.snd = z
      · have hs1 : d.symm.fst = z := h2
        simp only [arc', h1, h2, hs1, ↓reduceDIte]
        exact (Path.symm_symm _).symm
      · have hs1 : ¬ (d.symm.fst = z) := h2
        have hs2 : ¬ (d.symm.snd = z) := h1
        simp only [arc', h1, h2, hs1, hs2, ↓reduceDIte]
        exact D.arc_symm d
  let D' : Drawing G :=
    { pos := D.pos
      pos_inj := D.pos_inj
      arc := arc'
      arc_inj := fun d => by
        by_cases h1 : d.fst = z
        · simp only [arc', h1, ↓reduceDIte]; exact hsp_inj d h1
        · by_cases h2 : d.snd = z
          · simp only [arc', h1, h2, ↓reduceDIte]
            intro t₁ t₂ h
            exact unitInterval.symm_bijective.1 (hsp_inj d.symm h2 h)
          · simp only [arc', h1, h2, ↓reduceDIte]; exact D.arc_inj d
      arc_symm := harc'_symm
      arc_avoids := fun d t ht => by
        by_cases h1 : d.fst = z
        · simp only [arc', h1, ↓reduceDIte]; exact hsp_avoids d h1 t ht
        · by_cases h2 : d.snd = z
          · simp only [arc', h1, h2, ↓reduceDIte]
            have hts : (unitInterval.symm t : ℝ) ∈ Ioo (0 : ℝ) 1 := by
              simp only [unitInterval.coe_symm_eq, Set.mem_Ioo]
              exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
            exact hsp_avoids d.symm h2 (unitInterval.symm t) hts
          · simp only [arc', h1, h2, ↓reduceDIte]; exact D.arc_avoids d t ht }
  -- Key property of D'.inner e
  have hinner_cases : ∀ (e : Sym2 V) (x : P), x ∈ D'.inner e →
      (r < ‖x‖ ∧ x ∈ D.inner e) ∨
      (∃ (d : G.Dart) (hd : d.fst = z) (s : ℝ), d.edge = e ∧ 0 < s ∧ s ≤ 1 ∧
        x = s • D.arc d (t₀ d hd)) := by
    intro e x hx
    rcases Set.mem_iUnion.mp hx with ⟨d, hd⟩
    rcases Set.mem_iUnion.mp hd with ⟨he, t, ht, rfl⟩
    change (r < ‖arc' d t‖ ∧ arc' d t ∈ D.inner e) ∨ _
    by_cases h1 : d.fst = z
    · simp only [arc', h1, ↓reduceDIte]
      by_cases hle : (t : ℝ) ≤ (t₀ d h1 : ℝ)
      · right
        refine ⟨d, h1, (t : ℝ) / (t₀ d h1 : ℝ), he, div_pos ht.1 (ht₀_pos d h1),
          (div_le_one (ht₀_pos d h1)).mpr hle, ?_⟩
        simp only [D', arc', h1, ↓reduceDIte]
        change (if (t : ℝ) ≤ (t₀ d h1 : ℝ) then _ else _) = _
        rw [if_pos hle]
      · left
        have heq : straightPath d h1 t = D.arc d t := by
          change (if (t : ℝ) ≤ (t₀ d h1 : ℝ) then _ else _) = _
          rw [if_neg hle]
        refine ⟨hsp_norm_gt d h1 t (not_le.mp hle), ?_⟩
        rw [heq]
        exact Set.mem_iUnion.mpr ⟨d, Set.mem_iUnion.mpr ⟨he, t, ht, rfl⟩⟩
    · by_cases h2 : d.snd = z
      · simp only [arc', h1, h2, ↓reduceDIte]
        let ts : unitInterval := unitInterval.symm t
        have hts : (ts : ℝ) ∈ Ioo (0 : ℝ) 1 := by
          simp only [ts, unitInterval.coe_symm_eq, Set.mem_Ioo]
          exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
        change (r < ‖straightPath d.symm h2 ts‖ ∧ straightPath d.symm h2 ts ∈ D.inner e) ∨ _
        by_cases hle : (ts : ℝ) ≤ (t₀ d.symm h2 : ℝ)
        · right
          refine ⟨d.symm, h2, (ts : ℝ) / (t₀ d.symm h2 : ℝ), by simp [he],
            div_pos hts.1 (ht₀_pos d.symm h2), (div_le_one (ht₀_pos d.symm h2)).mpr hle, ?_⟩
          simp only [D', arc', h1, h2, ↓reduceDIte]
          change (if (ts : ℝ) ≤ (t₀ d.symm h2 : ℝ) then _ else _) = _
          rw [if_pos hle]
        · left
          have heq : straightPath d.symm h2 ts = D.arc d.symm ts := by
            change (if (ts : ℝ) ≤ (t₀ d.symm h2 : ℝ) then _ else _) = _
            rw [if_neg hle]
          refine ⟨hsp_norm_gt d.symm h2 ts (not_le.mp hle), ?_⟩
          rw [heq]
          exact Set.mem_iUnion.mpr ⟨d.symm, Set.mem_iUnion.mpr ⟨by simp [he], ts, hts, rfl⟩⟩
      · simp only [arc', h1, h2, ↓reduceDIte]
        left
        exact ⟨hnoninc_far d h1 h2 t, Set.mem_iUnion.mpr ⟨d, Set.mem_iUnion.mpr ⟨he, t, ht, rfl⟩⟩⟩
  -- D'.crossings ⊆ D.crossings
  have hcross_sub : D'.crossings ⊆ D.crossings := by
    rintro ⟨e₁, e₂, x⟩ ⟨he₁, he₂, hne, hx₁, hx₂⟩
    rcases hinner_cases e₁ x hx₁ with ⟨hr1, hD1⟩ | ⟨d₁, hd₁, s₁, hed₁, hs1pos, hs1le, rfl⟩
    · rcases hinner_cases e₂ x hx₂ with ⟨_, hD2⟩ | ⟨d₂, hd₂, s₂, _, hs2pos, hs2le, hx2⟩
      · exact ⟨he₁, he₂, hne, hD1, hD2⟩
      · have : ‖x‖ ≤ r := by
          rw [hx2, norm_smul, Real.norm_of_nonneg hs2pos.le, ht₀_norm d₂ hd₂]
          nlinarith
        linarith
    · rcases hinner_cases e₂ (s₁ • D.arc d₁ (t₀ d₁ hd₁)) hx₂ with
        ⟨hr2, _⟩ | ⟨d₂, hd₂, s₂, hed₂, hs2pos, hs2le, hxeq⟩
      · have : ‖s₁ • D.arc d₁ (t₀ d₁ hd₁)‖ ≤ r := by
          rw [norm_smul, Real.norm_of_nonneg hs1pos.le, ht₀_norm d₁ hd₁]
          nlinarith
        linarith
      · have hnorm_eq : s₁ * r = s₂ * r := by
          have h := congrArg norm hxeq
          rw [norm_smul, norm_smul, Real.norm_of_nonneg hs1pos.le, Real.norm_of_nonneg hs2pos.le,
            ht₀_norm d₁ hd₁, ht₀_norm d₂ hd₂] at h
          exact h
        have hs_eq : s₁ = s₂ := (mul_left_inj' (ne_of_gt hr)).mp hnorm_eq
        subst hs_eq
        have hpt_eq : D.arc d₁ (t₀ d₁ hd₁) = D.arc d₂ (t₀ d₂ hd₂) :=
          smul_right_injective P (ne_of_gt hs1pos) hxeq
        have hmem1 : D.arc d₁ (t₀ d₁ hd₁) ∈ D.inner e₁ :=
          Set.mem_iUnion.mpr ⟨d₁, Set.mem_iUnion.mpr ⟨hed₁, t₀ d₁ hd₁,
            ⟨ht₀_pos d₁ hd₁, ht₀_lt1 d₁ hd₁⟩, rfl⟩⟩
        have hmem2 : D.arc d₁ (t₀ d₁ hd₁) ∈ D.inner e₂ := by
          rw [hpt_eq]
          exact Set.mem_iUnion.mpr ⟨d₂, Set.mem_iUnion.mpr ⟨hed₂, t₀ d₂ hd₂,
            ⟨ht₀_pos d₂ hd₂, ht₀_lt1 d₂ hd₂⟩, rfl⟩⟩
        have hcr : (e₁, e₂, D.arc d₁ (t₀ d₁ hd₁)) ∈ D.crossings :=
          ⟨he₁, he₂, hne, hmem1, hmem2⟩
        have hfar := hcross_far _ hcr
        rw [ht₀_norm d₁ hd₁] at hfar
        linarith
  -- Finite set Q of exit points on the sphere of radius r
  let Q : Finset P := Finset.univ.image (fun d : {d : G.Dart // d.fst = z} => D.arc d.1 (t₀ d.1 d.2))
  refine ⟨D', r, Q, hD.subset hcross_sub, Set.ncard_le_ncard hcross_sub hD, rfl, hr, ?_, ?_⟩
  · intro q hq
    rcases Finset.mem_image.mp hq with ⟨⟨d, hd⟩, _, rfl⟩
    exact ht₀_norm d hd
  · intro x hx hxr
    rcases hx with ⟨v, _, rfl⟩ | hmem
    · by_cases hvz : v = z
      · left; rw [hvz]; exact hz
      · exact absurd (hv_far v hvz) (not_lt.mpr hxr)
    · rcases Set.mem_iUnion.mp hmem with ⟨d, t, rfl⟩
      by_cases ht0 : (t : ℝ) = 0
      · have hte : t = 0 := Subtype.ext ht0
        subst hte; simp only [Path.source] at hxr ⊢
        by_cases hvz : d.fst = z
        · left; rw [hvz]; exact hz
        · exact absurd (hv_far d.fst hvz) (not_lt.mpr hxr)
      · by_cases ht1 : (t : ℝ) = 1
        · have hte : t = 1 := Subtype.ext ht1
          subst hte; simp only [Path.target] at hxr ⊢
          by_cases hvz : d.snd = z
          · left; rw [hvz]; exact hz
          · exact absurd (hv_far d.snd hvz) (not_lt.mpr hxr)
        · have hioo : (t : ℝ) ∈ Ioo (0 : ℝ) 1 :=
            ⟨lt_of_le_of_ne t.2.1 (Ne.symm ht0), lt_of_le_of_ne t.2.2 ht1⟩
          have hin : D'.arc d t ∈ D'.inner d.edge :=
            Set.mem_iUnion.mpr ⟨d, Set.mem_iUnion.mpr ⟨rfl, t, hioo, rfl⟩⟩
          rcases hinner_cases d.edge (D'.arc d t) hin with ⟨hrgt, _⟩ | ⟨d', hd', s, _, hs1, hs2, hxeq⟩
          · exact absurd hrgt (not_lt.mpr hxr)
          · right
            refine ⟨D.arc d' (t₀ d' hd'), Finset.mem_image.mpr ⟨⟨d', hd'⟩, Finset.mem_univ _, rfl⟩,
              s, hs1.le, hs2, hxeq⟩

/-! ### 6. Missing unit vector, orthogonal rotation, and shear homeomorphism -/

private noncomputable def unitPt (n : ℕ) : P :=
  mkP ((1 - (n : ℝ) ^ 2) / (1 + (n : ℝ) ^ 2)) ((2 * (n : ℝ)) / (1 + (n : ℝ) ^ 2))

private lemma norm_unitPt (n : ℕ) : ‖unitPt n‖ = 1 := by
  have hden : (0 : ℝ) < 1 + (n : ℝ) ^ 2 := by positivity
  have hsq : ‖unitPt n‖ ^ 2 = 1 := by
    rw [unitPt, norm_mkP_sq]
    field_simp
    ring
  nlinarith [norm_nonneg (unitPt n)]

private lemma unitPt_injective : Function.Injective unitPt := by
  intro m n h
  have h0 : (1 - (m : ℝ) ^ 2) / (1 + (m : ℝ) ^ 2) = (1 - (n : ℝ) ^ 2) / (1 + (n : ℝ) ^ 2) :=
    congrArg (fun p : P => p 0) h
  have hm : (0 : ℝ) < 1 + (m : ℝ) ^ 2 := by positivity
  have hn : (0 : ℝ) < 1 + (n : ℝ) ^ 2 := by positivity
  have hmul : (1 - (m : ℝ) ^ 2) * (1 + (n : ℝ) ^ 2) = (1 - (n : ℝ) ^ 2) * (1 + (m : ℝ) ^ 2) :=
    (div_eq_div_iff hm.ne' hn.ne').mp h0
  have hsq : (m : ℝ) ^ 2 = (n : ℝ) ^ 2 := by linarith
  have heq : (m : ℝ) = (n : ℝ) := by nlinarith [Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) n]
  exact_mod_cast heq

private lemma exists_missing_unit_vec (S : Finset P) : ∃ u : P, ‖u‖ = 1 ∧ u ∉ S := by
  have hinf : (Set.range unitPt).Infinite := Set.infinite_range_of_injective unitPt_injective
  obtain ⟨u, ⟨n, rfl⟩, hu⟩ := (hinf.sdiff (Finset.finite_toSet S)).nonempty
  exact ⟨unitPt n, norm_unitPt n, hu⟩

private def rot (u p : P) : P :=
  mkP (u 0 * p 0 + u 1 * p 1) (-u 1 * p 0 + u 0 * p 1)

private def rotInv (u p : P) : P :=
  mkP (u 0 * p 0 - u 1 * p 1) (u 1 * p 0 + u 0 * p 1)

private lemma rot_norm (u p : P) (hu : ‖u‖ = 1) : ‖rot u p‖ = ‖p‖ := by
  have hu2 : u 0 ^ 2 + u 1 ^ 2 = 1 := by
    have := norm_sq_eq u; rw [hu, one_pow] at this; linarith
  have hsq : ‖rot u p‖ ^ 2 = ‖p‖ ^ 2 := by
    rw [rot, norm_mkP_sq, norm_sq_eq]
    calc
      (u 0 * p 0 + u 1 * p 1) ^ 2 + (-u 1 * p 0 + u 0 * p 1) ^ 2
          = (u 0 ^ 2 + u 1 ^ 2) * (p 0 ^ 2 + p 1 ^ 2) := by ring
      _ = p 0 ^ 2 + p 1 ^ 2 := by rw [hu2, one_mul]
  nlinarith [norm_nonneg (rot u p), norm_nonneg p]

private lemma rotInv_rot (u p : P) (hu : ‖u‖ = 1) : rotInv u (rot u p) = p := by
  have hu2 : u 0 ^ 2 + u 1 ^ 2 = 1 := by
    have := norm_sq_eq u; rw [hu, one_pow] at this; linarith
  apply p_ext
  · change u 0 * (u 0 * p 0 + u 1 * p 1) - u 1 * (-u 1 * p 0 + u 0 * p 1) = p 0
    linear_combination p 0 * hu2
  · change u 1 * (u 0 * p 0 + u 1 * p 1) + u 0 * (-u 1 * p 0 + u 0 * p 1) = p 1
    linear_combination p 1 * hu2

private lemma rot_zero (u : P) : rot u 0 = 0 := by
  apply p_ext <;> simp [rot, mkP]

private lemma rot_smul (u p : P) (s : ℝ) : rot u (s • p) = s • rot u p := by
  apply p_ext
  · change u 0 * (s * p 0) + u 1 * (s * p 1) = s * (u 0 * p 0 + u 1 * p 1); ring
  · change -u 1 * (s * p 0) + u 0 * (s * p 1) = s * (-u 1 * p 0 + u 0 * p 1); ring

private lemma rot_continuous (u : P) : Continuous (rot u) :=
  continuous_mkP
    ((continuous_const.mul continuous_coord0).add (continuous_const.mul continuous_coord1))
    ((continuous_const.mul continuous_coord0).add (continuous_const.mul continuous_coord1))

private lemma rot_injective (u : P) (hu : ‖u‖ = 1) : Function.Injective (rot u) :=
  Function.LeftInverse.injective (fun p => rotInv_rot u p hu)

private def shear (M : ℝ) (p : P) : P := mkP (p 0 + M * |p 1|) (p 1)

private def shearInv (M : ℝ) (p : P) : P := mkP (p 0 - M * |p 1|) (p 1)

private lemma shear_zero (M : ℝ) : shear M 0 = 0 := by
  apply p_ext <;> simp [shear, mkP]

private lemma shearInv_shear (M : ℝ) (p : P) : shearInv M (shear M p) = p := by
  apply p_ext
  · change (p 0 + M * |p 1|) - M * |p 1| = p 0; ring
  · rfl

private lemma shear_continuous (M : ℝ) : Continuous (shear M) :=
  continuous_mkP
    (continuous_coord0.add (continuous_const.mul (continuous_abs.comp continuous_coord1)))
    continuous_coord1

private lemma shear_injective (M : ℝ) : Function.Injective (shear M) :=
  Function.LeftInverse.injective (shearInv_shear M)

private lemma norm_le_mul_shear (M : ℝ) (hM : 0 ≤ M) (p : P) :
    ‖p‖ ≤ (1 + M) * ‖shear M p‖ := by
  have hsq : ‖p‖ ^ 2 ≤ ((1 + M) * ‖shear M p‖) ^ 2 := by
    rw [mul_pow, norm_sq_eq, shear, norm_mkP_sq]
    set u : ℝ := p 0 + M * |p 1|
    set v : ℝ := p 1
    have hp0 : p 0 ^ 2 ≤ (|u| + M * |v|) ^ 2 := by
      have habs : |p 0| ≤ |u| + M * |v| := by
        have h1 : p 0 = u - M * |v| := by simp [u, v]
        calc
          abs (p 0) = abs (u - M * abs v) := by rw [h1]
          _ ≤ abs u + abs (M * abs v) := abs_sub _ _
          _ = abs u + M * abs v := by rw [abs_mul, abs_of_nonneg hM, abs_abs]
      have hsq_eq : |p 0| ^ 2 = p 0 ^ 2 := sq_abs (p 0)
      nlinarith [abs_nonneg (p 0), abs_nonneg u, abs_nonneg v]
    have hv2 : |v| ^ 2 = v ^ 2 := sq_abs v
    have hu2 : |u| ^ 2 = u ^ 2 := sq_abs u
    have hmid : (|u| + M * |v|) ^ 2 + v ^ 2 ≤ (1 + M) ^ 2 * (u ^ 2 + v ^ 2) := by
      have hdiff : (1 + M) ^ 2 * (u ^ 2 + v ^ 2) - ((|u| + M * |v|) ^ 2 + v ^ 2) =
          M * (|u| - |v|) ^ 2 + (M + M ^ 2) * |u| ^ 2 + M * |v| ^ 2 := by
        rw [← hu2, ← hv2]; ring
      have h1 : 0 ≤ M * (|u| - |v|) ^ 2 := mul_nonneg hM (sq_nonneg _)
      have h2 : 0 ≤ (M + M ^ 2) * |u| ^ 2 := mul_nonneg (by nlinarith) (sq_nonneg _)
      have h3 : 0 ≤ M * |v| ^ 2 := mul_nonneg hM (sq_nonneg _)
      linarith
    linarith
  have hnonneg : 0 ≤ (1 + M) * ‖shear M p‖ := mul_nonneg (by linarith) (norm_nonneg _)
  nlinarith [norm_nonneg p]

private lemma exists_shear_slope (Q : Finset P) (r : ℝ) (hr : 0 < r)
    (hQ_norm : ∀ q ∈ Q, ‖q‖ = r) (hQ_miss : mkP (-r) 0 ∉ Q) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ q ∈ Q, 0 ≤ q 0 + M * |q 1| := by
  classical
  induction Q using Finset.induction with
  | empty => exact ⟨0, le_refl 0, by simp⟩
  | insert a s ha ih =>
    have h1 : ∀ q ∈ s, ‖q‖ = r := fun q hq => hQ_norm q (Finset.mem_insert_of_mem hq)
    have h2 : mkP (-r) 0 ∉ s := fun h => hQ_miss (Finset.mem_insert_of_mem h)
    obtain ⟨M, hM, hs⟩ := ih h1 h2
    by_cases ha0 : 0 ≤ a 0
    · refine ⟨M, hM, fun q hq => ?_⟩
      rcases Finset.mem_insert.mp hq with rfl | hqs
      · have : 0 ≤ M * |q 1| := mul_nonneg hM (abs_nonneg _)
        linarith
      · exact hs q hqs
    · have ha1_ne : a 1 ≠ 0 := by
        intro ha1
        have hsq := norm_sq_eq a
        rw [hQ_norm a (Finset.mem_insert_self a s), ha1] at hsq
        have ha0_eq : a 0 = -r := by nlinarith
        have : a = mkP (-r) 0 := p_ext ha0_eq ha1
        exact hQ_miss (this ▸ Finset.mem_insert_self a s)
      have ha1_pos : 0 < |a 1| := abs_pos.mpr ha1_ne
      let M' := max M ((-a 0) / |a 1|)
      have hM' : 0 ≤ M' := le_trans hM (le_max_left _ _)
      refine ⟨M', hM', fun q hq => ?_⟩
      rcases Finset.mem_insert.mp hq with rfl | hqs
      · have hle : (-q 0) / |q 1| ≤ M' := le_max_right _ _
        have hmul : -q 0 ≤ M' * |q 1| := (div_le_iff₀ ha1_pos).mp hle
        linarith
      · have hle : M ≤ M' := le_max_left _ _
        have hmul : M * |q 1| ≤ M' * |q 1| := mul_le_mul_of_nonneg_right hle (abs_nonneg _)
        linarith [hs q hqs]

/-- Prepare a drawing `D` around `z`: `D*.pos z = 0`, `D*.crossings.ncard ≤ D.crossings.ncard`,
and an open disk `ball (-ρ, 0) ρ` is completely disjoint from `D*` (touching it only at `0`). -/
private lemma prepare_drawing_at {V : Type} [Fintype V] {G : SimpleGraph V}
    (D : Drawing G) (hD : D.Good) (z : V) :
    ∃ (Dstar : Drawing G) (ρ : ℝ),
      Dstar.Good ∧ Dstar.crossings.ncard ≤ D.crossings.ncard ∧
      Dstar.pos z = 0 ∧ 0 < ρ ∧
      ∀ x ∈ drawingSet Dstar Set.univ, x ≠ 0 → ρ < ‖x - mkP (-ρ) 0‖ := by
  classical
  -- Step 1: translate z to 0
  let fTr : P → P := fun p => p - D.pos z
  let D1 := mapDrawingOn D Set.univ fTr (fun _ => trivial) (fun _ _ => trivial)
    (continuous_id.sub continuous_const).continuousOn
    (fun _ _ _ _ h => sub_left_injective h)
  obtain ⟨hD1_good, hD1_card⟩ := mapDrawingOn_good_ncard D Set.univ fTr
    (fun _ => trivial) (fun _ _ => trivial) _ _ hD
  have hD1_z : D1.pos z = 0 := sub_self (D.pos z)
  -- Step 2: straighten radially inside closedBall 0 r
  obtain ⟨D2, r, Q, hD2_good, hD2_card, hD2_pos, hr, hQ_norm, hD2_ball⟩ :=
    exists_straightened_drawing D1 hD1_good z hD1_z
  have hD2_z : D2.pos z = 0 := hD2_pos.symm ▸ hD1_z
  -- Step 3: pick unit vector u not in Q / (-r), so rot u maps all of Q away from (-r, 0)
  let Qneg : Finset P := Q.image (fun q => (-r⁻¹) • q)
  obtain ⟨u, hu_norm, hu_miss⟩ := exists_missing_unit_vec Qneg
  let D3 := mapDrawingOn D2 Set.univ (rot u) (fun _ => trivial) (fun _ _ => trivial)
    (rot_continuous u).continuousOn (fun _ _ _ _ h => rot_injective u hu_norm h)
  obtain ⟨hD3_good, hD3_card⟩ := mapDrawingOn_good_ncard D2 Set.univ (rot u)
    (fun _ => trivial) (fun _ _ => trivial) _ _ hD2_good
  let Q3 : Finset P := Q.image (rot u)
  have hQ3_norm : ∀ q ∈ Q3, ‖q‖ = r := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨q₀, hq₀, rfl⟩
    rw [rot_norm u q₀ hu_norm, hQ_norm q₀ hq₀]
  have hQ3_miss : mkP (-r) 0 ∉ Q3 := by
    intro hmem
    rcases Finset.mem_image.mp hmem with ⟨q₀, hq₀, hrot⟩
    have hru : rot u ((-r) • u) = mkP (-r) 0 := by
      have hu2 : u 0 ^ 2 + u 1 ^ 2 = 1 := by
        have := norm_sq_eq u; rw [hu_norm, one_pow] at this; linarith
      apply p_ext
      · change u 0 * (-r * u 0) + u 1 * (-r * u 1) = -r
        linear_combination -r * hu2
      · change -u 1 * (-r * u 0) + u 0 * (-r * u 1) = 0; ring
    have hq₀_eq : q₀ = (-r) • u := rot_injective u hu_norm (hrot.trans hru.symm)
    have hu_eq : (-r⁻¹) • q₀ = u := by
      rw [hq₀_eq, smul_smul]
      have : -r⁻¹ * -r = 1 := by field_simp
      rw [this, one_smul]
    exact hu_miss (Finset.mem_image.mpr ⟨q₀, hq₀, hu_eq⟩)
  -- Step 4: shear homeomorphism
  obtain ⟨M, hM_nonneg, hQ3_pos⟩ := exists_shear_slope Q3 r hr hQ3_norm hQ3_miss
  let Dstar := mapDrawingOn D3 Set.univ (shear M) (fun _ => trivial) (fun _ _ => trivial)
    (shear_continuous M).continuousOn (fun _ _ _ _ h => shear_injective M h)
  obtain ⟨hDs_good, hDs_card⟩ := mapDrawingOn_good_ncard D3 Set.univ (shear M)
    (fun _ => trivial) (fun _ _ => trivial) _ _ hD3_good
  let ρ : ℝ := r / (2 * (1 + M))
  have hρ_pos : 0 < ρ := div_pos hr (by linarith)
  refine ⟨Dstar, ρ, hDs_good, ?_, ?_, hρ_pos, ?_⟩
  · calc
      Dstar.crossings.ncard = D3.crossings.ncard := hDs_card
      _ = D2.crossings.ncard := hD3_card
      _ ≤ D1.crossings.ncard := hD2_card
      _ = D.crossings.ncard := hD1_card
  · change shear M (rot u (D2.pos z)) = 0
    rw [hD2_z, rot_zero, shear_zero]
  · intro x hx hx0
    -- Lift x back to y ∈ drawingSet D2 Set.univ with x = shear M (rot u y)
    have hex_y : ∃ y ∈ drawingSet D2 Set.univ, x = shear M (rot u y) := by
      rcases hx with ⟨v, _, rfl⟩ | hmem
      · exact ⟨D2.pos v, Or.inl ⟨v, trivial, rfl⟩, rfl⟩
      · rcases Set.mem_iUnion.mp hmem with ⟨d, t, rfl⟩
        exact ⟨D2.arc d t, Or.inr (Set.mem_iUnion.mpr ⟨d, t, rfl⟩), rfl⟩
    rcases hex_y with ⟨y, hy, rfl⟩
    by_cases hyr : ‖y‖ ≤ r
    · -- y is in the straightened ball, so rot u y = s • q for some q ∈ Q3, s ∈ [0, 1]
      have hcoord0 : 0 ≤ (shear M (rot u y)) 0 := by
        rcases hD2_ball y hy hyr with rfl | ⟨q₀, hq₀, s, hs0, _, rfl⟩
        · rw [rot_zero, shear_zero]; rfl
        · rw [rot_smul]
          have hq3 : rot u q₀ ∈ Q3 := Finset.mem_image.mpr ⟨q₀, hq₀, rfl⟩
          have hqpos := hQ3_pos (rot u q₀) hq3
          change (s * (rot u q₀) 0) + M * |s * (rot u q₀) 1| ≥ 0
          rw [abs_mul, abs_of_nonneg hs0]
          have : s * (rot u q₀) 0 + M * (s * |(rot u q₀) 1|) =
              s * ((rot u q₀) 0 + M * |(rot u q₀) 1|) := by ring
          rw [this]
          exact mul_nonneg hs0 hqpos
      -- Since x = shear M (rot u y) ≠ 0 and x 0 ≥ 0, ‖x - (-ρ, 0)‖² > ρ²
      have hx_norm_pos : 0 < ‖shear M (rot u y)‖ ^ 2 :=
        sq_pos_of_pos (norm_pos_iff.mpr hx0)
      have hsq_gt : ρ ^ 2 < ‖shear M (rot u y) - mkP (-ρ) 0‖ ^ 2 := by
        rw [norm_sq_eq]
        have hxsq := norm_sq_eq (shear M (rot u y))
        have h0 : (shear M (rot u y) - mkP (-ρ) 0) 0 = (shear M (rot u y)) 0 + ρ := by
          change (shear M (rot u y)) 0 - (-ρ) = _; ring
        have h1 : (shear M (rot u y) - mkP (-ρ) 0) 1 = (shear M (rot u y)) 1 := by
          change (shear M (rot u y)) 1 - 0 = _; ring
        rw [h0, h1]
        nlinarith
      nlinarith [norm_nonneg (shear M (rot u y) - mkP (-ρ) 0)]
    · -- ‖y‖ > r, so ‖shear M (rot u y)‖ > r / (1 + M) = 2 ρ
      have hy_gt : r < ‖y‖ := not_le.mp hyr
      have hrot_gt : r < ‖rot u y‖ := by rwa [rot_norm u y hu_norm]
      have hsh_le := norm_le_mul_shear M hM_nonneg (rot u y)
      have h2ρ : 2 * ρ < ‖shear M (rot u y)‖ := by
        have h2ρ_eq : 2 * ρ * (1 + M) = r := by
          dsimp only [ρ]; field_simp
        nlinarith
      have htri := norm_sub_norm_le (shear M (rot u y)) (mkP (-ρ) 0)
      have hq_norm : ‖mkP (-ρ) 0‖ = ρ := by
        have hsq : ‖mkP (-ρ) 0‖ ^ 2 = ρ ^ 2 := by rw [norm_mkP_sq]; ring
        nlinarith [norm_nonneg (mkP (-ρ) 0)]
      linarith

/-! ### 7. Combining two spatially separated drawings into `Drawing (A ⊔ B)` -/

/-- Disjoint edge sets when `(A.support ∩ B.support).Subsingleton`. -/
private lemma disjoint_adj_of_subsingleton {V : Type} {A B : SimpleGraph V}
    (hs : (A.support ∩ B.support).Subsingleton) {u v : V} (hA : A.Adj u v) : ¬ B.Adj u v := by
  intro hB
  have hu : u ∈ A.support ∩ B.support := ⟨⟨v, hA⟩, ⟨v, hB⟩⟩
  have hv : v ∈ A.support ∩ B.support := ⟨⟨u, hA.symm⟩, ⟨u, hB.symm⟩⟩
  exact hA.ne (hs hu hv)

/-- Glue two drawings `DA : Drawing A` and `DB : Drawing B` that already agree on `A.support ∩ B.support`
and are completely disjoint away from `A.support ∩ B.support`. -/
private lemma glue_separated_drawings {V : Type} [Fintype V] {A B : SimpleGraph V}
    (hs : (A.support ∩ B.support).Subsingleton)
    (DA : Drawing A) (hDA : DA.Good) (DB : Drawing B) (hDB : DB.Good)
    (hagree : ∀ v ∈ A.support ∩ B.support, DA.pos v = DB.pos v)
    (hdisj_pos : ∀ u ∈ A.support, ∀ v ∈ B.support, DA.pos u = DB.pos v → u = v)
    (hdisj_arcA_posB : ∀ (d : A.Dart) (t : unitInterval), (t : ℝ) ∈ Ioo (0 : ℝ) 1 →
      ∀ v ∈ B.support, DA.arc d t ≠ DB.pos v)
    (hdisj_arcB_posA : ∀ (d : B.Dart) (t : unitInterval), (t : ℝ) ∈ Ioo (0 : ℝ) 1 →
      ∀ v ∈ A.support, DB.arc d t ≠ DA.pos v)
    (hdisj_inner : ∀ e₁ ∈ A.edgeSet, ∀ e₂ ∈ B.edgeSet, Disjoint (DA.inner e₁) (DB.inner e₂)) :
    ∃ D : Drawing (A ⊔ B), D.Good ∧ D.crossings.ncard = DA.crossings.ncard + DB.crossings.ncard := by
  classical
  obtain ⟨RA, hRA_pos, hRA⟩ := exists_radius_bound DA Set.univ
  obtain ⟨RB, hRB_pos, hRB⟩ := exists_radius_bound DB Set.univ
  let R : ℝ := max RA RB + 1
  have hR_A : ∀ x ∈ drawingSet DA Set.univ, ‖x‖ < R := fun x hx =>
    lt_of_le_of_lt (hRA x hx) (by dsimp only [R]; linarith [le_max_left RA RB])
  have hR_B : ∀ x ∈ drawingSet DB Set.univ, ‖x‖ < R := fun x hx =>
    lt_of_le_of_lt (hRB x hx) (by dsimp only [R]; linarith [le_max_right RA RB])
  let ev : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let isoPos : V → P := fun v => mkP (R + 1 + (ev v : ℝ)) 0
  have hiso_norm : ∀ v, R < ‖isoPos v‖ := by
    intro v
    have h0 : 0 < R + 1 + (ev v : ℝ) := by
      have : (0 : ℝ) ≤ (ev v : ℝ) := Nat.cast_nonneg _
      have : 0 < R := by dsimp only [R]; linarith [le_max_left RA RB]
      linarith
    have hsq : ‖isoPos v‖ ^ 2 = (R + 1 + (ev v : ℝ)) ^ 2 := by
      dsimp only [isoPos]; rw [norm_mkP_sq]; ring
    have heq : ‖isoPos v‖ = R + 1 + (ev v : ℝ) := by nlinarith [norm_nonneg (isoPos v)]
    have : (0 : ℝ) ≤ (ev v : ℝ) := Nat.cast_nonneg _
    linarith
  let pos : V → P := fun v =>
    if v ∈ A.support then DA.pos v
    else if v ∈ B.support then DB.pos v
    else isoPos v
  have hposA : ∀ v ∈ A.support, pos v = DA.pos v := fun v hv => by simp [pos, hv]
  have hposB : ∀ v ∈ B.support, pos v = DB.pos v := by
    intro v hv
    by_cases hvA : v ∈ A.support
    · simp [pos, hvA, hagree v ⟨hvA, hv⟩]
    · simp [pos, hvA, hv]
  have hpos_inj : Function.Injective pos := by
    intro u v h
    by_cases huA : u ∈ A.support
    · by_cases hvA : v ∈ A.support
      · simp only [pos, huA, hvA, ↓reduceIte] at h
        exact DA.pos_inj h
      · by_cases hvB : v ∈ B.support
        · simp only [pos, huA, hvA, hvB, ↓reduceIte] at h
          exact hdisj_pos u huA v hvB h
        · simp only [pos, huA, hvA, hvB, ↓reduceIte] at h
          have h1 := hR_A (DA.pos u) (Or.inl ⟨u, trivial, rfl⟩)
          have h2 := hiso_norm v
          rw [h] at h1; linarith
    · by_cases huB : u ∈ B.support
      · by_cases hvA : v ∈ A.support
        · simp only [pos, huA, huB, hvA, ↓reduceIte] at h
          exact (hdisj_pos v hvA u huB h.symm).symm
        · by_cases hvB : v ∈ B.support
          · simp only [pos, huA, huB, hvA, hvB, ↓reduceIte] at h
            exact DB.pos_inj h
          · simp only [pos, huA, huB, hvA, hvB, ↓reduceIte] at h
            have h1 := hR_B (DB.pos u) (Or.inl ⟨u, trivial, rfl⟩)
            have h2 := hiso_norm v
            rw [h] at h1; linarith
      · by_cases hvA : v ∈ A.support
        · simp only [pos, huA, huB, hvA, ↓reduceIte] at h
          have h1 := hiso_norm u
          have h2 := hR_A (DA.pos v) (Or.inl ⟨v, trivial, rfl⟩)
          rw [h] at h1; linarith
        · by_cases hvB : v ∈ B.support
          · simp only [pos, huA, huB, hvA, hvB, ↓reduceIte] at h
            have h1 := hiso_norm u
            have h2 := hR_B (DB.pos v) (Or.inl ⟨v, trivial, rfl⟩)
            rw [h] at h1; linarith
          · simp only [pos, huA, huB, hvA, hvB, ↓reduceIte] at h
            have h0 : R + 1 + (ev u : ℝ) = R + 1 + (ev v : ℝ) := by
              simpa [isoPos, mkP] using congrArg (fun p : P => p 0) h
            have he : (ev u : ℕ) = (ev v : ℕ) := by
              have : (ev u : ℝ) = (ev v : ℝ) := by linarith
              exact_mod_cast this
            exact ev.injective (Fin.ext he)
  let arc : (d : (A ⊔ B).Dart) → Path (pos d.fst) (pos d.snd) := fun d =>
    if hA : A.Adj d.fst d.snd then
      (DA.arc ⟨d.toProd, hA⟩).cast (hposA d.fst ⟨d.snd, hA⟩) (hposA d.snd ⟨d.fst, hA.symm⟩)
    else
      have hB : B.Adj d.fst d.snd := d.adj.resolve_left hA
      (DB.arc ⟨d.toProd, hB⟩).cast (hposB d.fst ⟨d.snd, hB⟩) (hposB d.snd ⟨d.fst, hB.symm⟩)
  let D : Drawing (A ⊔ B) :=
    { pos := pos
      pos_inj := hpos_inj
      arc := arc
      arc_inj := fun d => by
        dsimp only [arc]
        split_ifs with hA
        · exact DA.arc_inj ⟨d.toProd, hA⟩
        · exact DB.arc_inj ⟨d.toProd, d.adj.resolve_left hA⟩
      arc_symm := fun d => by
        apply Path.ext
        funext t
        by_cases hA : A.Adj d.fst d.snd
        · have hAs : A.Adj d.symm.fst d.symm.snd := hA.symm
          change (arc d.symm) t = (arc d) (unitInterval.symm t)
          simp only [arc, hA, hAs, ↓reduceDIte, Path.cast_coe]
          exact congrFun (congrArg DFunLike.coe (DA.arc_symm ⟨d.toProd, hA⟩)) t
        · have hAs : ¬ A.Adj d.symm.fst d.symm.snd := fun h => hA h.symm
          have hB : B.Adj d.fst d.snd := d.adj.resolve_left hA
          have hBs : B.Adj d.symm.fst d.symm.snd := hB.symm
          change (arc d.symm) t = (arc d) (unitInterval.symm t)
          simp only [arc, hA, hAs, ↓reduceDIte, Path.cast_coe]
          exact congrFun (congrArg DFunLike.coe (DB.arc_symm ⟨d.toProd, hB⟩)) t
      arc_avoids := fun d t ht ⟨v, hv⟩ => by
        dsimp only [arc] at hv
        split_ifs at hv with hA
        · change pos v = DA.arc ⟨d.toProd, hA⟩ t at hv
          by_cases hvA : v ∈ A.support
          · rw [hposA v hvA] at hv
            exact DA.arc_avoids ⟨d.toProd, hA⟩ t ht ⟨v, hv⟩
          · by_cases hvB : v ∈ B.support
            · rw [hposB v hvB] at hv
              exact hdisj_arcA_posB ⟨d.toProd, hA⟩ t ht v hvB hv.symm
            · simp only [pos, hvA, hvB, ↓reduceIte] at hv
              have h1 := hR_A (DA.arc ⟨d.toProd, hA⟩ t)
                (Or.inr (Set.mem_iUnion.mpr ⟨⟨d.toProd, hA⟩, t, rfl⟩))
              have h2 := hiso_norm v
              rw [hv] at h2; linarith
        · have hB : B.Adj d.fst d.snd := d.adj.resolve_left hA
          change pos v = DB.arc ⟨d.toProd, hB⟩ t at hv
          by_cases hvB : v ∈ B.support
          · rw [hposB v hvB] at hv
            exact DB.arc_avoids ⟨d.toProd, hB⟩ t ht ⟨v, hv⟩
          · by_cases hvA : v ∈ A.support
            · rw [hposA v hvA] at hv
              exact hdisj_arcB_posA ⟨d.toProd, hB⟩ t ht v hvA hv.symm
            · simp only [pos, hvA, hvB, ↓reduceIte] at hv
              have h1 := hR_B (DB.arc ⟨d.toProd, hB⟩ t)
                (Or.inr (Set.mem_iUnion.mpr ⟨⟨d.toProd, hB⟩, t, rfl⟩))
              have h2 := hiso_norm v
              rw [hv] at h2; linarith }
  have hinnerA : ∀ e ∈ A.edgeSet, D.inner e = DA.inner e := by
    intro e he
    ext x
    simp only [Drawing.inner, Set.mem_iUnion, Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨d, hed, t, ht, rfl⟩
      have hA : A.Adj d.fst d.snd := by
        have hmem : d.edge ∈ A.edgeSet := hed.symm ▸ he
        exact hmem
      refine ⟨⟨d.toProd, hA⟩, hed, t, ht, ?_⟩
      change DA.arc ⟨d.toProd, hA⟩ t = arc d t
      simp [arc, hA]
    · rintro ⟨d, hed, t, ht, rfl⟩
      refine ⟨⟨d.toProd, Or.inl d.adj⟩, hed, t, ht, ?_⟩
      change arc ⟨d.toProd, Or.inl d.adj⟩ t = DA.arc d t
      simp [arc, d.adj]
  have hinnerB : ∀ e ∈ B.edgeSet, D.inner e = DB.inner e := by
    intro e he
    ext x
    simp only [Drawing.inner, Set.mem_iUnion, Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨d, hed, t, ht, rfl⟩
      have hB : B.Adj d.fst d.snd := by
        have hmem : d.edge ∈ B.edgeSet := hed.symm ▸ he
        exact hmem
      have hnA : ¬ A.Adj d.fst d.snd := fun hA => disjoint_adj_of_subsingleton hs hA hB
      refine ⟨⟨d.toProd, hB⟩, hed, t, ht, ?_⟩
      change DB.arc ⟨d.toProd, hB⟩ t = arc d t
      simp [arc, hnA]
    · rintro ⟨d, hed, t, ht, rfl⟩
      have hnA : ¬ A.Adj d.fst d.snd := fun hA => disjoint_adj_of_subsingleton hs hA d.adj
      refine ⟨⟨d.toProd, Or.inr d.adj⟩, hed, t, ht, ?_⟩
      change arc ⟨d.toProd, Or.inr d.adj⟩ t = DB.arc d t
      simp [arc, hnA]
  have hedge_disj : Disjoint A.edgeSet B.edgeSet := by
    rw [Set.disjoint_left]
    intro e
    induction e using Sym2.ind with
    | _ u v =>
      intro hA hB
      exact disjoint_adj_of_subsingleton hs hA hB
  have hcross_eq : D.crossings = DA.crossings ∪ DB.crossings := by
    ext ⟨e₁, e₂, x⟩
    simp only [Drawing.crossings, Set.mem_union, Set.mem_ofPred_eq, SimpleGraph.edgeSet_sup]
    constructor
    · rintro ⟨he₁ | he₁, he₂ | he₂, hne, hx₁, hx₂⟩
      · left
        rw [hinnerA e₁ he₁] at hx₁; rw [hinnerA e₂ he₂] at hx₂
        exact ⟨he₁, he₂, hne, hx₁, hx₂⟩
      · rw [hinnerA e₁ he₁] at hx₁; rw [hinnerB e₂ he₂] at hx₂
        exact absurd hx₂ (Set.disjoint_left.mp (hdisj_inner e₁ he₁ e₂ he₂) hx₁)
      · rw [hinnerB e₁ he₁] at hx₁; rw [hinnerA e₂ he₂] at hx₂
        exact absurd hx₁ (Set.disjoint_left.mp (hdisj_inner e₂ he₂ e₁ he₁) hx₂)
      · right
        rw [hinnerB e₁ he₁] at hx₁; rw [hinnerB e₂ he₂] at hx₂
        exact ⟨he₁, he₂, hne, hx₁, hx₂⟩
    · rintro (⟨he₁, he₂, hne, hx₁, hx₂⟩ | ⟨he₁, he₂, hne, hx₁, hx₂⟩)
      · exact ⟨Or.inl he₁, Or.inl he₂, hne, by rwa [hinnerA e₁ he₁], by rwa [hinnerA e₂ he₂]⟩
      · exact ⟨Or.inr he₁, Or.inr he₂, hne, by rwa [hinnerB e₁ he₁], by rwa [hinnerB e₂ he₂]⟩
  have hcross_disj : Disjoint DA.crossings DB.crossings := by
    rw [Set.disjoint_left]
    intro p hpA hpB
    exact Set.disjoint_left.mp hedge_disj hpA.1 hpB.1
  refine ⟨D, ?_, ?_⟩
  · change D.crossings.Finite
    rw [hcross_eq]
    exact hDA.union hDB
  · rw [hcross_eq, Set.ncard_union_eq hcross_disj hDA hDB]

/-! ### 8. Case 1 (disjoint supports) and Case 2 (one common vertex `z`) -/

private lemma glue_disjoint {V : Type} [Fintype V] {A B : SimpleGraph V}
    (hempty : A.support ∩ B.support = ∅)
    (DA : Drawing A) (hDA : DA.Good) (DB : Drawing B) (hDB : DB.Good) :
    ∃ D : Drawing (A ⊔ B), D.Good ∧ D.crossings.ncard = DA.crossings.ncard + DB.crossings.ncard := by
  obtain ⟨RA, hRA_pos, hRA⟩ := exists_radius_bound DA Set.univ
  obtain ⟨RB, hRB_pos, hRB⟩ := exists_radius_bound DB Set.univ
  let sh : P := mkP (RA + RB + 2) 0
  let DB' := mapDrawingOn DB Set.univ (fun p => p + sh) (fun _ => trivial) (fun _ _ => trivial)
    (continuous_id.add continuous_const).continuousOn (fun _ _ _ _ h => add_left_injective sh h)
  obtain ⟨hDB'_good, hDB'_card⟩ := mapDrawingOn_good_ncard DB Set.univ (fun p => p + sh)
    (fun _ => trivial) (fun _ _ => trivial) _ _ hDB
  have hsep : ∀ x ∈ drawingSet DA Set.univ, ∀ y ∈ drawingSet DB' Set.univ, x ≠ y := by
    intro x hx y hy hxy
    have hnx : ‖x‖ ≤ RA := hRA x hx
    have hex_y : ∃ y₀ ∈ drawingSet DB Set.univ, y = y₀ + sh := by
      rcases hy with ⟨v, _, rfl⟩ | hmem
      · exact ⟨DB.pos v, Or.inl ⟨v, trivial, rfl⟩, rfl⟩
      · rcases Set.mem_iUnion.mp hmem with ⟨d, t, rfl⟩
        exact ⟨DB.arc d t, Or.inr (Set.mem_iUnion.mpr ⟨d, t, rfl⟩), rfl⟩
    rcases hex_y with ⟨y₀, hy₀, rfl⟩
    have hny0 : ‖y₀‖ ≤ RB := hRB y₀ hy₀
    have hsh_norm : ‖sh‖ = RA + RB + 2 := by
      have hsq : ‖sh‖ ^ 2 = (RA + RB + 2) ^ 2 := by dsimp only [sh]; rw [norm_mkP_sq]; ring
      nlinarith [norm_nonneg sh]
    have htri : ‖sh‖ - ‖y₀‖ ≤ ‖y₀ + sh‖ := by
      have := norm_sub_norm_le sh (-y₀)
      simpa [sub_neg_eq_add, add_comm] using this
    rw [← hxy] at htri
    linarith
  have hs : (A.support ∩ B.support).Subsingleton := by rw [hempty]; exact Set.subsingleton_empty
  obtain ⟨D, hD_good, hD_card⟩ := glue_separated_drawings hs DA hDA DB' hDB'_good
    (fun v hv => by rw [hempty] at hv; exact hv.elim)
    (fun u _ v _ h => absurd h (hsep _ (Or.inl ⟨u, trivial, rfl⟩) _ (Or.inl ⟨v, trivial, rfl⟩)))
    (fun d t _ v _ h => hsep _ (Or.inr (Set.mem_iUnion.mpr ⟨d, t, rfl⟩)) _ (Or.inl ⟨v, trivial, rfl⟩) h)
    (fun d t _ v _ h => (hsep _ (Or.inl ⟨v, trivial, rfl⟩) _ (Or.inr (Set.mem_iUnion.mpr ⟨d, t, rfl⟩))) h.symm)
    (fun e₁ _ e₂ _ => Set.disjoint_left.mpr fun x hx₁ hx₂ => by
      rcases Set.mem_iUnion.mp hx₁ with ⟨d₁, hd₁⟩
      rcases Set.mem_iUnion.mp hd₁ with ⟨_, t₁, _, rfl⟩
      rcases Set.mem_iUnion.mp hx₂ with ⟨d₂, hd₂⟩
      rcases Set.mem_iUnion.mp hd₂ with ⟨_, t₂, _, h2⟩
      exact hsep _ (Or.inr (Set.mem_iUnion.mpr ⟨d₁, t₁, rfl⟩))
        _ (Or.inr (Set.mem_iUnion.mpr ⟨d₂, t₂, rfl⟩)) h2.symm)
  exact ⟨D, hD_good, by rw [hD_card, hDB'_card]⟩

private lemma glue_at_one {V : Type} [Fintype V] {A B : SimpleGraph V}
    (hs : (A.support ∩ B.support).Subsingleton) (z : V) (hz : z ∈ A.support ∩ B.support)
    (DA : Drawing A) (hDA : DA.Good) (DB : Drawing B) (hDB : DB.Good) :
    ∃ D : Drawing (A ⊔ B), D.Good ∧ D.crossings.ncard ≤ DA.crossings.ncard + DB.crossings.ncard := by
  obtain ⟨DAs, ρA, hDAs_good, hDAs_card, hDAs_z, hρA, hDAs_out⟩ := prepare_drawing_at DA hDA z
  obtain ⟨DBs, ρB, hDBs_good, hDBs_card, hDBs_z, hρB, hDBs_out⟩ := prepare_drawing_at DB hDB z
  let qA : P := mkP (-ρA) 0
  let qB : P := mkP (-ρB) 0
  let U : Set P := {x : P | x ≠ qB}
  let ψ : P → P := fun x => qA + ((ρA * ρB) / ‖x - qB‖ ^ 2) • (x - qB)
  have hDBs_in_U : ∀ x ∈ drawingSet DBs Set.univ, x ∈ U := by
    intro x hx hxq
    by_cases hx0 : x = 0
    · rw [hx0] at hxq
      have : (0 : ℝ) = -ρB := by simpa [qB, mkP] using congrArg (fun p : P => p 0) hxq
      linarith
    · have hgt := hDBs_out x hx hx0
      rw [hxq, sub_self, norm_zero] at hgt
      linarith
  have hψ_cont : ContinuousOn ψ U := by
    have hsub : ContinuousOn (fun x : P => x - qB) U :=
      (continuous_id.sub continuous_const).continuousOn
    have hnsq : ContinuousOn (fun x : P => ‖x - qB‖ ^ 2) U :=
      ((continuous_norm.comp (continuous_id.sub continuous_const)).pow 2).continuousOn
    have hne0 : ∀ x ∈ U, ‖x - qB‖ ^ 2 ≠ 0 := fun x hx =>
      pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx))
    exact continuousOn_const.add ((continuousOn_const.div hnsq hne0).smul hsub)
  have hψ_inj : Set.InjOn ψ U := by
    intro x hx y hy hxy
    have h1 : ((ρA * ρB) / ‖x - qB‖ ^ 2) • (x - qB) =
        ((ρA * ρB) / ‖y - qB‖ ^ 2) • (y - qB) := add_left_cancel hxy
    have hnx : 0 < ‖x - qB‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
    have hny : 0 < ‖y - qB‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hy)
    have hnorm := congrArg norm h1
    rw [norm_smul, norm_smul,
      Real.norm_of_nonneg (div_nonneg (mul_pos hρA hρB).le (sq_nonneg _)),
      Real.norm_of_nonneg (div_nonneg (mul_pos hρA hρB).le (sq_nonneg _))] at hnorm
    have hn_eq : ‖x - qB‖ = ‖y - qB‖ := by
      have h1' : ρA * ρB / ‖x - qB‖ = ρA * ρB / ‖y - qB‖ := by
        have hx' : (ρA * ρB) / ‖x - qB‖ ^ 2 * ‖x - qB‖ = ρA * ρB / ‖x - qB‖ := by field_simp
        have hy' : (ρA * ρB) / ‖y - qB‖ ^ 2 * ‖y - qB‖ = ρA * ρB / ‖y - qB‖ := by field_simp
        linarith
      have hmul : ρA * ρB * ‖y - qB‖ = ρA * ρB * ‖x - qB‖ :=
        (div_eq_div_iff hnx.ne' hny.ne').mp h1'
      have hpos : 0 < ρA * ρB := mul_pos hρA hρB
      nlinarith
    rw [hn_eq] at h1
    have hc_ne : (ρA * ρB) / ‖y - qB‖ ^ 2 ≠ 0 :=
      div_ne_zero (mul_pos hρA hρB).ne' (pow_ne_zero 2 hny.ne')
    exact sub_left_injective (smul_right_injective P hc_ne h1)
  let DB' := mapDrawingOn DBs U ψ
    (fun v => hDBs_in_U _ (Or.inl ⟨v, trivial, rfl⟩))
    (fun d t => hDBs_in_U _ (Or.inr (Set.mem_iUnion.mpr ⟨d, t, rfl⟩)))
    hψ_cont hψ_inj
  obtain ⟨hDB'_good, hDB'_card⟩ := mapDrawingOn_good_ncard DBs U ψ _ _ hψ_cont hψ_inj hDBs_good
  have hψ_zero : ψ 0 = 0 := by
    have h0q : (0 : P) - qB = mkP ρB 0 := by
      apply p_ext
      · change (0 : ℝ) - (-ρB) = ρB; ring
      · change (0 : ℝ) - 0 = 0; ring
    have hnorm : ‖(0 : P) - qB‖ ^ 2 = ρB ^ 2 := by rw [h0q, norm_mkP_sq]; ring
    dsimp only [ψ]
    rw [hnorm, h0q]
    apply p_ext
    · change -ρA + (ρA * ρB) / ρB ^ 2 * ρB = 0
      field_simp; ring
    · change (0 : ℝ) + (ρA * ρB) / ρB ^ 2 * 0 = 0; ring
  have hDB'_z : DB'.pos z = 0 := by
    change ψ (DBs.pos z) = 0
    rw [hDBs_z, hψ_zero]
  have hDB'_in : ∀ x ∈ drawingSet DB' Set.univ, x ≠ 0 → ‖x - qA‖ < ρA := by
    intro x hx hx0
    have hex_y : ∃ y ∈ drawingSet DBs Set.univ, x = ψ y := by
      rcases hx with ⟨v, _, rfl⟩ | hmem
      · exact ⟨DBs.pos v, Or.inl ⟨v, trivial, rfl⟩, rfl⟩
      · rcases Set.mem_iUnion.mp hmem with ⟨d, t, rfl⟩
        exact ⟨DBs.arc d t, Or.inr (Set.mem_iUnion.mpr ⟨d, t, rfl⟩), rfl⟩
    rcases hex_y with ⟨y, hy, rfl⟩
    have hy0 : y ≠ 0 := fun h => hx0 (h ▸ hψ_zero)
    have hgt : ρB < ‖y - qB‖ := hDBs_out y hy hy0
    have hny_pos : 0 < ‖y - qB‖ := lt_trans hρB hgt
    have hdiff : ψ y - qA = ((ρA * ρB) / ‖y - qB‖ ^ 2) • (y - qB) := add_sub_cancel_left _ _
    rw [hdiff, norm_smul, Real.norm_of_nonneg (div_nonneg (mul_pos hρA hρB).le (sq_nonneg _))]
    have hsimp : (ρA * ρB) / ‖y - qB‖ ^ 2 * ‖y - qB‖ = (ρA * ρB) / ‖y - qB‖ := by field_simp
    rw [hsimp, div_lt_iff₀ hny_pos]
    nlinarith
  have hsep_nz : ∀ x ∈ drawingSet DAs Set.univ, ∀ y ∈ drawingSet DB' Set.univ,
      x ≠ 0 → x ≠ y := by
    intro x hx y hy hx0 hxy
    have h1 : ρA < ‖x - qA‖ := hDAs_out x hx hx0
    have h2 : ‖y - qA‖ < ρA := hDB'_in y hy (hxy ▸ hx0)
    rw [hxy] at h1; linarith
  obtain ⟨D, hD_good, hD_card⟩ := glue_separated_drawings hs DAs hDAs_good DB' hDB'_good
    (fun v hv => by
      have hvz : v = z := hs hv hz
      subst hvz; rw [hDAs_z, hDB'_z])
    (fun u _ v _ huv => by
      by_cases hu : u = z
      · subst hu
        have hv0 : DB'.pos v = 0 := huv.symm.trans hDAs_z
        exact (DB'.pos_inj (hv0.trans hDB'_z.symm)).symm
      · have hu0 : DAs.pos u ≠ 0 := fun h => hu (DAs.pos_inj (h.trans hDAs_z.symm))
        exact absurd huv (hsep_nz _ (Or.inl ⟨u, trivial, rfl⟩) _ (Or.inl ⟨v, trivial, rfl⟩) hu0))
    (fun d t ht v _ h => by
      have hne0 : DAs.arc d t ≠ 0 := fun h0 => DAs.arc_avoids d t ht ⟨z, hDAs_z.trans h0.symm⟩
      exact hsep_nz _ (Or.inr (Set.mem_iUnion.mpr ⟨d, t, rfl⟩)) _ (Or.inl ⟨v, trivial, rfl⟩) hne0 h)
    (fun d t ht v _ h => by
      have hne0 : DB'.arc d t ≠ 0 := fun h0 => DB'.arc_avoids d t ht ⟨z, hDB'_z.trans h0.symm⟩
      exact hsep_nz _ (Or.inl ⟨v, trivial, rfl⟩) _ (Or.inr (Set.mem_iUnion.mpr ⟨d, t, rfl⟩))
        (h ▸ hne0) h.symm)
    (fun e₁ _ e₂ _ => Set.disjoint_left.mpr fun x hx₁ hx₂ => by
      rcases Set.mem_iUnion.mp hx₁ with ⟨d₁, hd₁⟩
      rcases Set.mem_iUnion.mp hd₁ with ⟨_, t₁, ht₁, rfl⟩
      rcases Set.mem_iUnion.mp hx₂ with ⟨d₂, hd₂⟩
      rcases Set.mem_iUnion.mp hd₂ with ⟨_, t₂, _, h2⟩
      have hne0 : DAs.arc d₁ t₁ ≠ 0 :=
        fun h0 => DAs.arc_avoids d₁ t₁ ht₁ ⟨z, hDAs_z.trans h0.symm⟩
      exact hsep_nz _ (Or.inr (Set.mem_iUnion.mpr ⟨d₁, t₁, rfl⟩))
        _ (Or.inr (Set.mem_iUnion.mpr ⟨d₂, t₂, rfl⟩)) hne0 h2.symm)
  refine ⟨D, hD_good, ?_⟩
  calc
    D.crossings.ncard = DAs.crossings.ncard + DB'.crossings.ncard := hD_card
    _ = DAs.crossings.ncard + DBs.crossings.ncard := by rw [hDB'_card]
    _ ≤ DA.crossings.ncard + DB.crossings.ncard := Nat.add_le_add hDAs_card hDBs_card

end CrossingGlue

theorem OMA.solution :
    OMA.R_opg_are_different_notions_of_the_crossing_number_the_same_R1_H2_R1.H1 := by
  intro V _ A B hs
  obtain ⟨DA, hDA_good, hcrA⟩ := CrossingGlue.exists_optimal_drawing A
  obtain ⟨DB, hDB_good, hcrB⟩ := CrossingGlue.exists_optimal_drawing B
  obtain ⟨kA, hkA⟩ := CrossingGlue.even_crossings_ncard DA hDA_good
  obtain ⟨kB, hkB⟩ := CrossingGlue.even_crossings_ncard DB hDB_good
  have hD : ∃ D : Drawing (A ⊔ B), D.Good ∧
      D.crossings.ncard ≤ DA.crossings.ncard + DB.crossings.ncard := by
    by_cases hne : (A.support ∩ B.support).Nonempty
    · obtain ⟨z, hz⟩ := hne
      exact CrossingGlue.glue_at_one hs z hz DA hDA_good DB hDB_good
    · obtain ⟨D, hDg, hDc⟩ :=
        CrossingGlue.glue_disjoint (Set.not_nonempty_iff_eq_empty.mp hne) DA hDA_good DB hDB_good
      exact ⟨D, hDg, hDc.le⟩
  obtain ⟨D, hD_good, hD_card⟩ := hD
  have hle : cr (A ⊔ B) ≤ D.crossings.ncard / 2 := Nat.sInf_le ⟨D, hD_good, rfl⟩
  omega
