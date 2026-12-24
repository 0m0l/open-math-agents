import OMAReductions.R_hartsfield_ringel_antimagic_conjecture_R2

/-!
# Regular graphs are antimagic

Proof of `OMA.R_hartsfield_ringel_antimagic_conjecture_R2.H1`: every connected
`d`-regular finite simple graph on `Fin n` not isomorphic to `K₂` is antimagic.

The proof treats small degrees (`d = 0, 1, 2`) directly, and for `d ≥ 3` decomposes
the graph into BFS distance levels from a root vertex and assigns interval edge
labelings bottom-up using Hierholzer trail decompositions of bipartite level layers,
following Cranston–Liang–Zhu for odd degrees and Chang–Liang–Pan–Zhu (with a
corrected triple-lexicographic maximization in the `d`-covering pair lemma) for
even degrees.
-/

namespace AntimagicRegular

open SimpleGraph
open OMA.S_hartsfield_ringel_antimagic_conjecture
open OMA.R_hartsfield_ringel_antimagic_conjecture_R2

section EdgeSets

variable {V : Type*} [DecidableEq V]

/-- Edges in `E` incident to vertex `u`. -/
def inc (E : Finset (Sym2 V)) (u : V) : Finset (Sym2 V) :=
  E.filter (fun e => u ∈ e)

/-- Degree of vertex `u` in edge set `E`. -/
def deg (E : Finset (Sym2 V)) (u : V) : ℕ :=
  (inc E u).card

/-- Vertex sum of labeling `f` over edges in `E` incident to `u`. -/
def sumOf (f : Sym2 V → ℕ) (E : Finset (Sym2 V)) (u : V) : ℕ :=
  ∑ e ∈ inc E u, f e

/-- An edge set is loopless if it contains no diagonal pairs. -/
def Loopless (E : Finset (Sym2 V)) : Prop :=
  ∀ e ∈ E, ¬ e.IsDiag

/-- `f` maps `E` bijectively onto `{a + 1, ..., a + E.card}`. -/
def IsIntervalLabeling (E : Finset (Sym2 V)) (a : ℕ) (f : Sym2 V → ℕ) : Prop :=
  (∀ e ∈ E, a + 1 ≤ f e ∧ f e ≤ a + E.card) ∧
  Set.InjOn f (E : Set (Sym2 V))

lemma mem_inc_iff {E : Finset (Sym2 V)} {u : V} {e : Sym2 V} :
    e ∈ inc E u ↔ e ∈ E ∧ u ∈ e := by
  simp [inc]

lemma inc_empty (u : V) : inc (∅ : Finset (Sym2 V)) u = ∅ := by
  simp [inc]

lemma deg_empty (u : V) : deg (∅ : Finset (Sym2 V)) u = 0 := by
  simp [deg, inc]

lemma sumOf_empty (f : Sym2 V → ℕ) (u : V) : sumOf f ∅ u = 0 := by
  simp [sumOf, inc]

lemma inc_union (E₁ E₂ : Finset (Sym2 V)) (u : V) :
    inc (E₁ ∪ E₂) u = inc E₁ u ∪ inc E₂ u := by
  ext e
  simp only [inc, Finset.mem_filter, Finset.mem_union]
  tauto

lemma disjoint_inc {E₁ E₂ : Finset (Sym2 V)} (h : Disjoint E₁ E₂) (u : V) :
    Disjoint (inc E₁ u) (inc E₂ u) :=
  Finset.disjoint_filter_filter h

lemma deg_union {E₁ E₂ : Finset (Sym2 V)} (h : Disjoint E₁ E₂) (u : V) :
    deg (E₁ ∪ E₂) u = deg E₁ u + deg E₂ u := by
  simp only [deg, inc_union]
  exact Finset.card_union_of_disjoint (disjoint_inc h u)

lemma sumOf_union (f : Sym2 V → ℕ) {E₁ E₂ : Finset (Sym2 V)} (h : Disjoint E₁ E₂) (u : V) :
    sumOf f (E₁ ∪ E₂) u = sumOf f E₁ u + sumOf f E₂ u := by
  simp only [sumOf, inc_union]
  exact Finset.sum_union (disjoint_inc h u)

lemma sumOf_congr {f g : Sym2 V → ℕ} {E : Finset (Sym2 V)} (h : ∀ e ∈ E, f e = g e) (u : V) :
    sumOf f E u = sumOf g E u := by
  refine Finset.sum_congr rfl fun e he => h e (mem_inc_iff.1 he).1

omit [DecidableEq V] in
lemma isIntervalLabeling_empty (a : ℕ) (f : Sym2 V → ℕ) :
    IsIntervalLabeling (∅ : Finset (Sym2 V)) a f := by
  refine ⟨by simp, ?_⟩
  intro e he
  simp at he

omit [DecidableEq V] in
lemma isIntervalLabeling_congr {E : Finset (Sym2 V)} {a : ℕ} {f g : Sym2 V → ℕ}
    (hf : IsIntervalLabeling E a f) (h : ∀ e ∈ E, f e = g e) :
    IsIntervalLabeling E a g := by
  refine ⟨fun e he => by rw [← h e he]; exact hf.1 e he, ?_⟩
  intro e₁ he₁ e₂ he₂ heq
  apply hf.2 he₁ he₂
  rw [h e₁ he₁, h e₂ he₂, heq]

lemma exists_isIntervalLabeling (E : Finset (Sym2 V)) (a : ℕ) :
    ∃ f : Sym2 V → ℕ, IsIntervalLabeling E a f := by
  classical
  let eqv := E.equivFin
  refine ⟨fun e => if h : e ∈ E then a + 1 + (eqv ⟨e, h⟩).val else 0, ?_, ?_⟩
  · intro e he
    simp only [he, dite_true]
    have hlt := (eqv ⟨e, he⟩).isLt
    omega
  · intro e₁ he₁ e₂ he₂ heq
    have h1 : e₁ ∈ E := he₁
    have h2 : e₂ ∈ E := he₂
    simp only [h1, h2, dite_true] at heq
    have hval : (eqv ⟨e₁, h1⟩).val = (eqv ⟨e₂, h2⟩).val := by omega
    have hfin : eqv ⟨e₁, h1⟩ = eqv ⟨e₂, h2⟩ := Fin.ext hval
    have hsub : (⟨e₁, h1⟩ : {x // x ∈ E}) = ⟨e₂, h2⟩ := eqv.injective hfin
    exact congrArg Subtype.val hsub

lemma isIntervalLabeling_union {E₁ E₂ : Finset (Sym2 V)} (hdisj : Disjoint E₁ E₂)
    {a : ℕ} {f₁ f₂ : Sym2 V → ℕ}
    (hf₁ : IsIntervalLabeling E₁ a f₁)
    (hf₂ : IsIntervalLabeling E₂ (a + E₁.card) f₂) :
    IsIntervalLabeling (E₁ ∪ E₂) a (fun e => if e ∈ E₁ then f₁ e else f₂ e) := by
  have hcard : (E₁ ∪ E₂).card = E₁.card + E₂.card := Finset.card_union_of_disjoint hdisj
  refine ⟨?_, ?_⟩
  · intro e he
    rw [hcard]
    rcases Finset.mem_union.1 he with h1 | h2
    · simp only [h1, ite_true]
      have ⟨hl, hu⟩ := hf₁.1 e h1
      omega
    · have h1 : e ∉ E₁ := Finset.disjoint_right.1 hdisj h2
      simp only [h1, ite_false]
      have ⟨hl, hu⟩ := hf₂.1 e h2
      omega
  · intro e₁ he₁ e₂ he₂ heq
    rcases Finset.mem_union.1 he₁ with h1a | h1b <;>
    rcases Finset.mem_union.1 he₂ with h2a | h2b
    · simp only [h1a, h2a, ite_true] at heq
      exact hf₁.2 h1a h2a heq
    · have h2n : e₂ ∉ E₁ := Finset.disjoint_right.1 hdisj h2b
      simp only [h1a, h2n, ite_true, ite_false] at heq
      have ⟨_, hu1⟩ := hf₁.1 e₁ h1a
      have ⟨hl2, _⟩ := hf₂.1 e₂ h2b
      omega
    · have h1n : e₁ ∉ E₁ := Finset.disjoint_right.1 hdisj h1b
      simp only [h1n, h2a, ite_true, ite_false] at heq
      have ⟨hl1, _⟩ := hf₂.1 e₁ h1b
      have ⟨_, hu2⟩ := hf₁.1 e₂ h2a
      omega
    · have h1n : e₁ ∉ E₁ := Finset.disjoint_right.1 hdisj h1b
      have h2n : e₂ ∉ E₁ := Finset.disjoint_right.1 hdisj h2b
      simp only [h1n, h2n, ite_false] at heq
      exact hf₂.2 h1b h2b heq

lemma inc_edgeFinset_eq [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    inc G.edgeFinset u = G.incidenceFinset u := by
  ext e
  simp only [mem_inc_iff, mem_edgeFinset, mem_incidenceFinset, SimpleGraph.incidenceSet,
    Set.mem_ofPred_eq]

lemma isAntimagicLabelling_of_interval [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (l : Sym2 V → ℕ)
    (hInt : IsIntervalLabeling G.edgeFinset 0 l)
    (hSum : ∀ u v : V, u ≠ v → sumOf l G.edgeFinset u ≠ sumOf l G.edgeFinset v) :
    IsAntimagicLabelling G l := by
  classical
  have hMaps : Set.MapsTo l (G.edgeFinset : Set (Sym2 V))
      (Finset.Icc 1 G.edgeFinset.card : Set ℕ) := by
    intro e he
    have ⟨hl, hu⟩ := hInt.1 e he
    simp only [Finset.coe_Icc, Set.mem_Icc]
    omega
  have hSurj : Set.SurjOn l (G.edgeFinset : Set (Sym2 V))
      (Finset.Icc 1 G.edgeFinset.card : Set ℕ) := by
    apply Finset.surjOn_of_injOn_of_card_le l hMaps hInt.2
    simp [Nat.card_Icc]
  have hBij : Set.BijOn l (G.edgeFinset : Set (Sym2 V))
      (Finset.Icc 1 G.edgeFinset.card : Set ℕ) := ⟨hMaps, hInt.2, hSurj⟩
  have hSetE : (G.edgeFinset : Set (Sym2 V)) = G.edgeSet := by
    ext e; simp
  refine ⟨?_, ?_⟩
  · convert hBij using 1
    · exact hSetE.symm
    · rw [Finset.coe_Icc]
      congr 1
      exact congrArg Finset.card (by ext e; simp [mem_edgeFinset])
  · intro u v huv
    convert hSum u v huv using 2
    · refine Finset.sum_congr ?_ fun _ _ => rfl
      ext e
      simp only [mem_inc_iff, mem_edgeFinset, mem_incidenceFinset, SimpleGraph.incidenceSet,
        Set.mem_ofPred_eq]
    · refine Finset.sum_congr ?_ fun _ _ => rfl
      ext e
      simp only [mem_inc_iff, mem_edgeFinset, mem_incidenceFinset, SimpleGraph.incidenceSet,
        Set.mem_ofPred_eq]

/-- Sorting helper: given a vertex subset `U`, an injective parent-edge map `σ` on `U`,
a partial-sum function `s`, and an offset `M`, there is an interval labeling of `U.image σ`
on `[M + 1, M + U.card]` separating `s u + f (σ u)` for all distinct `u, v ∈ U`. -/
lemma exists_sorted_sigma_labeling {n : ℕ}
    (U : Finset (Fin n)) (σ : Fin n → Sym2 (Fin n))
    (hσ : Set.InjOn σ (U : Set (Fin n)))
    (s : Fin n → ℕ) (M : ℕ) :
    ∃ f : Sym2 (Fin n) → ℕ,
      IsIntervalLabeling (U.image σ) M f ∧
      ∀ u ∈ U, ∀ v ∈ U, u ≠ v → s u + f (σ u) ≠ s v + f (σ v) := by
  classical
  let key : Fin n → ℕ ×ₗ Fin n := fun u => toLex (s u, u)
  have hkey_inj : Function.Injective key := by
    intro u v h
    have h' : (s u, u) = (s v, v) := congrArg ofLex h
    exact (Prod.mk.inj h').2
  let K : Finset (ℕ ×ₗ Fin n) := U.image key
  have hKcard : K.card = U.card := Finset.card_image_of_injective U hkey_inj
  let emb : Fin K.card ↪o ℕ ×ₗ Fin n := K.orderEmbOfFin rfl
  let eqvK : Fin K.card ≃ {x // x ∈ K} :=
    Equiv.ofBijective (fun i => ⟨emb i, Finset.orderEmbOfFin_mem K rfl i⟩)
      ⟨fun i j hij => emb.injective (congrArg Subtype.val hij),
       fun ⟨x, hx⟩ => by
         have hmem : x ∈ Set.range emb := by
           rw [Finset.range_orderEmbOfFin]; exact hx
         obtain ⟨i, hi⟩ := hmem
         exact ⟨i, Subtype.ext hi⟩⟩
  let idx : ∀ u ∈ U, Fin K.card := fun u hu =>
    eqvK.symm ⟨key u, Finset.mem_image_of_mem key hu⟩
  have hidx_eq : ∀ u (hu : u ∈ U), emb (idx u hu) = key u := fun u hu =>
    congrArg Subtype.val (eqvK.apply_symm_apply ⟨key u, Finset.mem_image_of_mem key hu⟩)
  have hidx_inj : ∀ u (hu : u ∈ U) v (hv : v ∈ U), idx u hu = idx v hv → u = v := by
    intro u hu v hv heq
    have h1 : key u = key v := by rw [← hidx_eq u hu, ← hidx_eq v hv, heq]
    exact hkey_inj h1
  have hidx_mono : ∀ u (hu : u ∈ U) v (hv : v ∈ U), idx u hu < idx v hv → s u ≤ s v := by
    intro u hu v hv hlt
    have hlex : key u < key v := by
      rw [← hidx_eq u hu, ← hidx_eq v hv]
      exact emb.strictMono hlt
    rw [Prod.Lex.lt_iff] at hlex
    rcases hlex with h1 | ⟨h1, _⟩
    · exact Nat.le_of_lt h1
    · exact le_of_eq h1
  let f : Sym2 (Fin n) → ℕ := fun e =>
    if h : ∃ u ∈ U, σ u = e then
      let u := Classical.choose h
      let hu := (Classical.choose_spec h).1
      M + 1 + (idx u hu).val
    else 0
  have hf_val : ∀ u (hu : u ∈ U), f (σ u) = M + 1 + (idx u hu).val := by
    intro u hu
    have hex : ∃ w ∈ U, σ w = σ u := ⟨u, hu, rfl⟩
    simp only [f, hex, dite_true]
    have hw := Classical.choose_spec hex
    have heq : Classical.choose hex = u := hσ hw.1 hu hw.2
    have hidx_eq' : idx (Classical.choose hex) hw.1 = idx u hu := by
      simp only [idx, heq]
    rw [hidx_eq']
  have himg_card : (U.image σ).card = U.card := Finset.card_image_of_injOn hσ
  refine ⟨f, ⟨?_, ?_⟩, ?_⟩
  · intro e he
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 he
    rw [hf_val u hu, himg_card]
    have hlt := (idx u hu).isLt
    omega
  · intro e₁ he₁ e₂ he₂ heq
    obtain ⟨u₁, hu₁, rfl⟩ := Finset.mem_image.1 he₁
    obtain ⟨u₂, hu₂, rfl⟩ := Finset.mem_image.1 he₂
    rw [hf_val u₁ hu₁, hf_val u₂ hu₂] at heq
    have hval : idx u₁ hu₁ = idx u₂ hu₂ := Fin.ext (by omega)
    rw [hidx_inj u₁ hu₁ u₂ hu₂ hval]
  · intro u hu v hv huv
    rw [hf_val u hu, hf_val v hv]
    have hne : idx u hu ≠ idx v hv := fun h => huv (hidx_inj u hu v hv h)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hs := hidx_mono u hu v hv hlt
      have hval : (idx u hu).val < (idx v hv).val := hlt
      omega
    · have hs := hidx_mono v hv u hu hgt
      have hval : (idx v hv).val < (idx u hu).val := hgt
      omega

end EdgeSets

section SmallDegrees

/-- Degree 0 connected graph has a single vertex and is trivially antimagic. -/
lemma antimagic_of_deg_zero {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hConn : G.Connected) (hReg : G.IsRegularOfDegree 0) : Antimagic G := by
  have hSub : ∀ u v : Fin n, u = v := by
    intro u v
    obtain ⟨p⟩ := hConn u v
    cases p with
    | nil => rfl
    | @cons _ w _ hadj _ =>
      have hmem : w ∈ G.neighborFinset u := (G.mem_neighborFinset u w).2 hadj
      have hpos : 0 < G.degree u := Finset.card_pos.2 ⟨w, hmem⟩
      have h0 : G.degree u = 0 := hReg u
      omega
  have hEmpty : G.edgeFinset = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
      have hadj : G.Adj u v := (G.mem_edgeFinset).1 he
      exact G.ne_of_adj hadj (hSub u v)
  refine ⟨fun _ => 0, isAntimagicLabelling_of_interval G (fun _ => 0) ?_ ?_⟩
  · rw [hEmpty]; exact isIntervalLabeling_empty 0 _
  · intro u v huv; exact False.elim (huv (hSub u v))

/-- A connected 1-regular graph is isomorphic to `K₂`. -/
lemma iso_K2_of_deg_one {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hConn : G.Connected) (hReg : G.IsRegularOfDegree 1) :
    Nonempty (SimpleGraph.Iso G (⊤ : SimpleGraph (Fin 2))) := by
  obtain ⟨v₀⟩ := hConn.nonempty
  have hcard0 : (G.neighborFinset v₀).card = 1 := hReg v₀
  obtain ⟨v₁, hv₁_eq⟩ := Finset.card_eq_one.1 hcard0
  have hadj01 : G.Adj v₀ v₁ := by
    rw [← G.mem_neighborFinset, hv₁_eq]; exact Finset.mem_singleton_self v₁
  have hne01 : v₀ ≠ v₁ := G.ne_of_adj hadj01
  have hv₁_only : ∀ w, G.Adj v₀ w → w = v₁ := by
    intro w hw
    have hm : w ∈ G.neighborFinset v₀ := (G.mem_neighborFinset v₀ w).2 hw
    rw [hv₁_eq, Finset.mem_singleton] at hm
    exact hm
  have hv₀_only : ∀ w, G.Adj v₁ w → w = v₀ := by
    intro w hw
    have hcard1 : (G.neighborFinset v₁).card = 1 := hReg v₁
    have hm0 : v₀ ∈ G.neighborFinset v₁ := (G.mem_neighborFinset v₁ v₀).2 hadj01.symm
    have hmw : w ∈ G.neighborFinset v₁ := (G.mem_neighborFinset v₁ w).2 hw
    exact Finset.card_le_one.1 hcard1.le w hmw v₀ hm0
  have hclosed : ∀ a b : Fin n, (a = v₀ ∨ a = v₁) → G.Adj a b → (b = v₀ ∨ b = v₁) := by
    rintro a b (rfl | rfl) hab
    · right; exact hv₁_only b hab
    · left; exact hv₀_only b hab
  have hreach : ∀ u : Fin n, u = v₀ ∨ u = v₁ := by
    intro u
    obtain ⟨p⟩ := hConn v₀ u
    have hwalk : ∀ {a b : Fin n}, G.Walk a b → (a = v₀ ∨ a = v₁) → (b = v₀ ∨ b = v₁) := by
      intro a b q
      induction q with
      | nil => intro ha; exact ha
      | @cons x y z hxy _ ih => intro hx; exact ih (hclosed x y hx hxy)
    exact hwalk p (Or.inl rfl)
  refine ⟨{
    toFun := fun w => if w = v₀ then 0 else 1
    invFun := fun i => if i = 0 then v₀ else v₁
    left_inv := fun w => by
      rcases hreach w with rfl | rfl
      · simp
      · simp [hne01.symm]
    right_inv := fun i => by
      fin_cases i
      · simp
      · simp [hne01.symm]
    map_rel_iff' := fun {a b} => by
      rcases hreach a with rfl | rfl <;> rcases hreach b with rfl | rfl
      · simp
      · simp [hne01.symm, hadj01]
      · simp [hne01.symm, hadj01.symm]
      · simp [hne01.symm]
  }⟩

/-- Every connected 2-regular graph on `Fin n` is antimagic. -/
lemma antimagic_of_deg_two {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hConn : G.Connected) (hReg : G.IsRegularOfDegree 2) : Antimagic G := by
  classical
  obtain ⟨v₀⟩ := hConn.nonempty
  have hcard0 : (G.neighborFinset v₀).card = 2 := hReg v₀
  obtain ⟨v₁, hv₁_mem⟩ : (G.neighborFinset v₀).Nonempty := Finset.card_pos.1 (by omega)
  have hadj01 : G.Adj v₀ v₁ := (G.mem_neighborFinset v₀ v₁).1 hv₁_mem
  -- Next vertex along the cycle: unique neighbor of `cur` distinct from `prev`
  let nextVert : Fin n → Fin n → Fin n := fun prev cur =>
    if h : ((G.neighborFinset cur).erase prev).Nonempty then h.choose else cur
  have hnext_spec : ∀ prev cur, G.Adj prev cur →
      G.Adj cur (nextVert prev cur) ∧ nextVert prev cur ≠ prev := by
    intro prev cur hadj
    have hmem : prev ∈ G.neighborFinset cur := (G.mem_neighborFinset cur prev).2 hadj.symm
    have hcard : ((G.neighborFinset cur).erase prev).card = 1 := by
      rw [Finset.card_erase_of_mem hmem, G.card_neighborFinset_eq_degree, hReg cur]
    have hne : ((G.neighborFinset cur).erase prev).Nonempty := Finset.card_pos.1 (by omega)
    have hch : hne.choose ∈ (G.neighborFinset cur).erase prev := hne.choose_spec
    simp only [nextVert, hne, dite_true]
    rw [Finset.mem_erase, G.mem_neighborFinset] at hch
    exact ⟨hch.2, hch.1⟩
  let step : ℕ → Fin n × Fin n := fun k =>
    Nat.rec (v₀, v₁) (fun _ p => (p.2, nextVert p.1 p.2)) k
  let seq : ℕ → Fin n := fun k => (step k).1
  have hstep_adj : ∀ k, G.Adj (step k).1 (step k).2 := by
    intro k
    induction k with
    | zero => exact hadj01
    | succ k ih => exact (hnext_spec (step k).1 (step k).2 ih).1
  have hstep_snd : ∀ k, (step k).2 = seq (k + 1) := fun _ => rfl
  have hseq_adj : ∀ k, G.Adj (seq k) (seq (k + 1)) := fun k => hstep_adj k
  have hseq_ne2 : ∀ k, seq (k + 2) ≠ seq k := by
    intro k
    exact (hnext_spec (step k).1 (step k).2 (hstep_adj k)).2
  have hseq_nbrs : ∀ k w, G.Adj (seq (k + 1)) w → w = seq k ∨ w = seq (k + 2) := by
    intro k w hw
    have h1 : seq k ∈ G.neighborFinset (seq (k + 1)) :=
      (G.mem_neighborFinset _ _).2 (hseq_adj k).symm
    have h2 : seq (k + 2) ∈ G.neighborFinset (seq (k + 1)) :=
      (G.mem_neighborFinset _ _).2 (hseq_adj (k + 1))
    have hne : seq (k + 2) ≠ seq k := hseq_ne2 k
    have hsub : ({seq k, seq (k + 2)} : Finset (Fin n)) ⊆ G.neighborFinset (seq (k + 1)) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hcard_pair : ({seq k, seq (k + 2)} : Finset (Fin n)).card = 2 :=
      Finset.card_pair hne.symm
    have heq : ({seq k, seq (k + 2)} : Finset (Fin n)) = G.neighborFinset (seq (k + 1)) :=
      Finset.eq_of_subset_of_card_le hsub
        (by rw [hcard_pair, G.card_neighborFinset_eq_degree, hReg])
    have hwm : w ∈ ({seq k, seq (k + 2)} : Finset (Fin n)) := by
      rw [heq]; exact (G.mem_neighborFinset _ _).2 hw
    simpa using hwm
  -- By pigeonhole, `seq` repeats
  have hex_rep : ∃ j, ∃ i < j, seq i = seq j := by
    by_contra h
    push Not at h
    have hinj : Function.Injective (fun x : Fin (n + 1) => seq x.val) := by
      intro a b hab
      by_contra hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · exact h b.val a.val hlt hab
      · exact h a.val b.val hgt hab.symm
    have hle := Fintype.card_le_of_injective _ hinj
    simp at hle
  let m := Nat.find hex_rep
  have hm_spec : ∃ i < m, seq i = seq m := Nat.find_spec hex_rep
  have hm_min : ∀ j < m, ∀ i < j, seq i ≠ seq j := by
    intro j hj i hi hEq
    exact Nat.find_min hex_rep hj ⟨i, hi, hEq⟩
  obtain ⟨i₀, hi₀_lt, hi₀_eq⟩ := hm_spec
  have hi₀_zero : i₀ = 0 := by
    by_contra hne0
    have hi₀_pos : 0 < i₀ := Nat.pos_of_ne_zero hne0
    have hm_ge2 : 2 ≤ m := by omega
    have hadj_prev : G.Adj (seq i₀) (seq (m - 1)) := by
      rw [hi₀_eq]
      have hm1 : m - 1 + 1 = m := by omega
      have ha1 := hseq_adj (m - 1)
      rw [hm1] at ha1
      exact ha1.symm
    have hrew : i₀ - 1 + 1 = i₀ := by omega
    have hrew2 : i₀ - 1 + 2 = i₀ + 1 := by omega
    have hnbr := hseq_nbrs (i₀ - 1) (seq (m - 1)) (by rwa [hrew])
    rw [hrew2] at hnbr
    rcases hnbr with h1 | h2
    · exact hm_min (m - 1) (by omega) (i₀ - 1) (by omega) h1.symm
    · by_cases hlt : i₀ + 1 < m - 1
      · exact hm_min (m - 1) (by omega) (i₀ + 1) hlt h2.symm
      · by_cases heq1 : i₀ + 1 = m - 1
        · have hrew3 : i₀ + 2 = m := by omega
          exact hseq_ne2 i₀ (by rw [hrew3, hi₀_eq])
        · have hrew4 : i₀ + 1 = m := by omega
          exact G.ne_of_adj (hseq_adj i₀) (by rw [hrew4, hi₀_eq])
  subst hi₀_zero
  have hm_ge3 : 3 ≤ m := by
    by_contra hlt
    have hm_ne0 : m ≠ 0 := by omega
    have hm_ne1 : m ≠ 1 := by
      intro h1; rw [h1] at hi₀_eq; exact G.ne_of_adj (hseq_adj 0) hi₀_eq
    have hm_ne2 : m ≠ 2 := by
      intro h2; rw [h2] at hi₀_eq; exact hseq_ne2 0 hi₀_eq.symm
    omega
  -- The image `S = {seq 0, ..., seq (m - 1)}` is closed under `G.Adj`
  let S : Finset (Fin n) := (Finset.range m).image seq
  have hS_closed : ∀ a ∈ S, ∀ b, G.Adj a b → b ∈ S := by
    intro a ha b hab
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 ha
    rw [Finset.mem_range] at hk
    by_cases hk0 : k = 0
    · subst hk0
      have h1 : seq 1 ∈ G.neighborFinset (seq 0) := (G.mem_neighborFinset _ _).2 (hseq_adj 0)
      have h2 : seq (m - 1) ∈ G.neighborFinset (seq 0) := by
        rw [G.mem_neighborFinset, hi₀_eq]
        have hm1 : m - 1 + 1 = m := by omega
        have ha1 := (hseq_adj (m - 1)).symm
        rwa [hm1] at ha1
      have hne1 : seq 1 ≠ seq (m - 1) := hm_min (m - 1) (by omega) 1 (by omega)
      have hsub : ({seq 1, seq (m - 1)} : Finset (Fin n)) ⊆ G.neighborFinset (seq 0) := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have heq : ({seq 1, seq (m - 1)} : Finset (Fin n)) = G.neighborFinset (seq 0) :=
        Finset.eq_of_subset_of_card_le hsub
          (by rw [Finset.card_pair hne1, G.card_neighborFinset_eq_degree, hReg])
      have hbm : b ∈ ({seq 1, seq (m - 1)} : Finset (Fin n)) := by
        rw [heq]; exact (G.mem_neighborFinset _ _).2 hab
      simp only [Finset.mem_insert, Finset.mem_singleton] at hbm
      rcases hbm with rfl | rfl
      · exact Finset.mem_image.2 ⟨1, Finset.mem_range.2 (by omega), rfl⟩
      · exact Finset.mem_image.2 ⟨m - 1, Finset.mem_range.2 (by omega), rfl⟩
    · have hk_rew : k - 1 + 1 = k := by omega
      have hnbr := hseq_nbrs (k - 1) b (by rwa [hk_rew])
      rcases hnbr with rfl | rfl
      · exact Finset.mem_image.2 ⟨k - 1, Finset.mem_range.2 (by omega), rfl⟩
      · by_cases hlast : k - 1 + 2 = m
        · rw [hlast, ← hi₀_eq]
          exact Finset.mem_image.2 ⟨0, Finset.mem_range.2 (by omega), rfl⟩
        · exact Finset.mem_image.2 ⟨k - 1 + 2, Finset.mem_range.2 (by omega), rfl⟩
  have hS_all : ∀ u : Fin n, u ∈ S := by
    intro u
    obtain ⟨p⟩ := hConn (seq 0) u
    have hwalk : ∀ {a b : Fin n}, G.Walk a b → a ∈ S → b ∈ S := by
      intro a b q
      induction q with
      | nil => intro ha; exact ha
      | @cons x y z hxy _ ih => intro hx; exact ih (hS_closed x hx y hxy)
    exact hwalk p (Finset.mem_image.2 ⟨0, Finset.mem_range.2 (by omega), rfl⟩)
  have hseq_inj_range : Set.InjOn seq (Finset.range m : Set ℕ) := by
    intro a ha b hb hab
    simp only [Finset.coe_range, Set.mem_Iio] at ha hb
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hm_min b hb a hlt hab
    · exact hm_min a ha b hgt hab.symm
  have hm_eq_n : m = n := by
    have h1 : S = Finset.univ := Finset.eq_univ_iff_forall.2 hS_all
    have h2 : S.card = m := by
      rw [Finset.card_image_of_injOn hseq_inj_range, Finset.card_range]
    rw [h1, Finset.card_univ, Fintype.card_fin] at h2
    exact h2.symm
  -- Build the cycle edges `cyEdge k = s(seq k, seq ((k + 1) % m))` for `k < m`
  let cyEdge : ℕ → Sym2 (Fin n) := fun k => s(seq k, seq ((k + 1) % m))
  have hseq_mod : ∀ k < m, seq ((k + 1) % m) = seq (k + 1) := by
    intro k hk
    by_cases hlast : k + 1 = m
    · rw [hlast, Nat.mod_self, hi₀_eq]
    · rw [Nat.mod_eq_of_lt (by omega)]
  have hcy_mem : ∀ k < m, cyEdge k ∈ G.edgeFinset := by
    intro k hk
    rw [G.mem_edgeFinset]
    change G.Adj (seq k) (seq ((k + 1) % m))
    rw [hseq_mod k hk]
    exact hseq_adj k
  have hcy_inj : Set.InjOn cyEdge (Finset.range m : Set ℕ) := by
    intro a ha b hb hab
    simp only [Finset.coe_range, Set.mem_Iio] at ha hb
    have hmod_a : (a + 1) % m < m := Nat.mod_lt _ (by omega)
    have hmod_b : (b + 1) % m < m := Nat.mod_lt _ (by omega)
    simp only [cyEdge, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at hab
    rcases hab with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact hseq_inj_range (Finset.mem_range.2 ha) (Finset.mem_range.2 hb) h1
    · have e1 : a = (b + 1) % m :=
        hseq_inj_range (Finset.mem_range.2 ha) (Finset.mem_range.2 hmod_b) h1
      have e2 : (a + 1) % m = b :=
        hseq_inj_range (Finset.mem_range.2 hmod_a) (Finset.mem_range.2 hb) h2
      by_cases hb1 : b + 1 = m
      · rw [hb1, Nat.mod_self] at e1
        rw [e1, Nat.mod_eq_of_lt (by omega : 0 + 1 < m)] at e2
        omega
      · rw [Nat.mod_eq_of_lt (by omega : b + 1 < m)] at e1
        by_cases ha1 : a + 1 = m
        · rw [ha1, Nat.mod_self] at e2; omega
        · rw [Nat.mod_eq_of_lt (by omega : a + 1 < m)] at e2; omega
  -- Every edge of `G` is `cyEdge k` for some `k < m`
  have hE_eq : G.edgeFinset = (Finset.range m).image cyEdge := by
    apply Finset.eq_of_subset_of_card_le
    · intro e he
      induction e using Sym2.ind with
      | _ u v =>
        have hadj : G.Adj u v := (G.mem_edgeFinset).1 he
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 (hS_all u)
        rw [Finset.mem_range] at hk
        by_cases hk0 : k = 0
        · subst hk0
          have h1 : seq 1 ∈ G.neighborFinset (seq 0) := (G.mem_neighborFinset _ _).2 (hseq_adj 0)
          have h2 : seq (m - 1) ∈ G.neighborFinset (seq 0) := by
            rw [G.mem_neighborFinset, hi₀_eq]
            have hm1 : m - 1 + 1 = m := by omega
            have ha1 := (hseq_adj (m - 1)).symm
            rwa [hm1] at ha1
          have hne1 : seq 1 ≠ seq (m - 1) := hm_min (m - 1) (by omega) 1 (by omega)
          have hsub : ({seq 1, seq (m - 1)} : Finset (Fin n)) ⊆ G.neighborFinset (seq 0) := by
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> assumption
          have hEqN : ({seq 1, seq (m - 1)} : Finset (Fin n)) = G.neighborFinset (seq 0) :=
            Finset.eq_of_subset_of_card_le hsub
              (by rw [Finset.card_pair hne1, G.card_neighborFinset_eq_degree, hReg])
          have hvm : v ∈ ({seq 1, seq (m - 1)} : Finset (Fin n)) := by
            rw [hEqN]; exact (G.mem_neighborFinset _ _).2 hadj
          simp only [Finset.mem_insert, Finset.mem_singleton] at hvm
          rcases hvm with hv1 | hv2
          · refine Finset.mem_image.2 ⟨0, Finset.mem_range.2 (by omega), ?_⟩
            simp [cyEdge, hv1, Nat.mod_eq_of_lt (by omega : 1 < m)]
          · refine Finset.mem_image.2 ⟨m - 1, Finset.mem_range.2 (by omega), ?_⟩
            have hmod : (m - 1 + 1) % m = 0 := by
              have : m - 1 + 1 = m := by omega
              rw [this, Nat.mod_self]
            simp [cyEdge, hv2, hmod, Sym2.eq_swap]
        · have hk_rew : k - 1 + 1 = k := by omega
          have hnbr := hseq_nbrs (k - 1) v (by rwa [hk_rew])
          rcases hnbr with rfl | rfl
          · refine Finset.mem_image.2 ⟨k - 1, Finset.mem_range.2 (by omega), ?_⟩
            have hmod : (k - 1 + 1) % m = k := by rw [hk_rew, Nat.mod_eq_of_lt hk]
            simp [cyEdge, hmod, Sym2.eq_swap]
          · refine Finset.mem_image.2 ⟨k, Finset.mem_range.2 hk, ?_⟩
            have hrew2 : k - 1 + 2 = k + 1 := by omega
            rw [hrew2, ← hseq_mod k hk]
    · have hcard_img : ((Finset.range m).image cyEdge).card = m := by
        rw [Finset.card_image_of_injOn hcy_inj, Finset.card_range]
      have hhand : 2 * G.edgeFinset.card = ∑ v : Fin n, G.degree v :=
        G.sum_degrees_eq_twice_card_edges.symm
      have hsum_deg : ∑ v : Fin n, G.degree v = 2 * n := by
        calc ∑ v : Fin n, G.degree v = ∑ _v : Fin n, 2 :=
              Finset.sum_congr rfl fun v _ => hReg v
          _ = 2 * n := by simp [Nat.mul_comm]
      omega
  have hEcard : G.edgeFinset.card = m := by
    rw [hE_eq, Finset.card_image_of_injOn hcy_inj, Finset.card_range]
  -- Exact incidence set at `seq k` is `{cyEdge ((k + m - 1) % m), cyEdge k}`
  have hinc_seq : ∀ k < m,
      inc G.edgeFinset (seq k) = {cyEdge ((k + m - 1) % m), cyEdge k} := by
    intro k hk
    have hprev_lt : (k + m - 1) % m < m := Nat.mod_lt _ (by omega)
    have hprev_succ : ((k + m - 1) % m + 1) % m = k := by
      have : (k + m - 1) + 1 = k + m := by omega
      rw [Nat.mod_add_mod, this, Nat.add_mod_right, Nat.mod_eq_of_lt hk]
    have hmem1 : cyEdge ((k + m - 1) % m) ∈ inc G.edgeFinset (seq k) := by
      rw [mem_inc_iff]
      refine ⟨hcy_mem _ hprev_lt, ?_⟩
      simp [cyEdge, hprev_succ]
    have hmem2 : cyEdge k ∈ inc G.edgeFinset (seq k) := by
      rw [mem_inc_iff]
      exact ⟨hcy_mem k hk, by simp [cyEdge]⟩
    have hne : cyEdge ((k + m - 1) % m) ≠ cyEdge k := by
      intro hEq
      have hidx := hcy_inj (Finset.mem_range.2 hprev_lt) (Finset.mem_range.2 hk) hEq
      by_cases hk0 : k = 0
      · subst hk0
        rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega : m - 1 < m)] at hidx
        omega
      · have hrew : k + m - 1 = (k - 1) + m := by omega
        rw [hrew, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : k - 1 < m)] at hidx
        omega
    have hcard_inc : (inc G.edgeFinset (seq k)).card = 2 := by
      rw [inc_edgeFinset_eq, G.card_incidenceFinset_eq_degree, hReg]
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    · rw [Finset.card_pair hne, hcard_inc]
  -- Assign labels `val k` to `cyEdge k`
  let val : ℕ → ℕ := fun k =>
    if m % 2 = 1 then k + 1
    else if k = 0 then 2
    else if k = 1 then 1
    else k + 1
  have hval_bounds : ∀ k < m, 1 ≤ val k ∧ val k ≤ m := by
    intro k hk
    dsimp [val]
    split_ifs <;> omega
  have hval_inj : Set.InjOn val (Finset.range m : Set ℕ) := by
    intro a ha b hb hab
    simp only [Finset.coe_range, Set.mem_Iio] at ha hb
    dsimp [val] at hab
    split_ifs at hab <;> omega
  let l : Sym2 (Fin n) → ℕ := fun e =>
    if h : ∃ k < m, cyEdge k = e then val (Classical.choose h) else 0
  have hl_cy : ∀ k < m, l (cyEdge k) = val k := by
    intro k hk
    have hex : ∃ j < m, cyEdge j = cyEdge k := ⟨k, hk, rfl⟩
    simp only [l, hex, dite_true]
    have hch := Classical.choose_spec hex
    have heq : Classical.choose hex = k :=
      hcy_inj (Finset.mem_range.2 hch.1) (Finset.mem_range.2 hk) hch.2
    rw [heq]
  have hsum_seq : ∀ k < m,
      sumOf l G.edgeFinset (seq k) = val ((k + m - 1) % m) + val k := by
    intro k hk
    have hprev_lt : (k + m - 1) % m < m := Nat.mod_lt _ (by omega)
    have hne : cyEdge ((k + m - 1) % m) ≠ cyEdge k := by
      intro hEq
      have hidx := hcy_inj (Finset.mem_range.2 hprev_lt) (Finset.mem_range.2 hk) hEq
      by_cases hk0 : k = 0
      · subst hk0
        rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega : m - 1 < m)] at hidx
        omega
      · have hrew : k + m - 1 = (k - 1) + m := by omega
        rw [hrew, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : k - 1 < m)] at hidx
        omega
    rw [sumOf, hinc_seq k hk, Finset.sum_pair hne, hl_cy _ hprev_lt, hl_cy k hk]
  refine ⟨l, isAntimagicLabelling_of_interval G l ⟨?_, ?_⟩ ?_⟩
  · intro e he
    rw [hE_eq] at he
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 he
    rw [Finset.mem_range] at hk
    rw [hl_cy k hk, hEcard]
    have ⟨h1, h2⟩ := hval_bounds k hk
    omega
  · intro e₁ he₁ e₂ he₂ heq
    have h1 : e₁ ∈ G.edgeFinset := he₁
    have h2 : e₂ ∈ G.edgeFinset := he₂
    rw [hE_eq] at h1 h2
    obtain ⟨k₁, hk₁, rfl⟩ := Finset.mem_image.1 h1
    obtain ⟨k₂, hk₂, rfl⟩ := Finset.mem_image.1 h2
    rw [Finset.mem_range] at hk₁ hk₂
    rw [hl_cy k₁ hk₁, hl_cy k₂ hk₂] at heq
    rw [hval_inj (Finset.mem_range.2 hk₁) (Finset.mem_range.2 hk₂) heq]
  · intro u v huv
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 (hS_all u)
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 (hS_all v)
    rw [Finset.mem_range] at ha hb
    have hab : a ≠ b := fun h => huv (by rw [h])
    rw [hsum_seq a ha, hsum_seq b hb]
    have hpa : (a + m - 1) % m = if a = 0 then m - 1 else a - 1 := by
      split_ifs with ha0
      · subst ha0; simp [Nat.mod_eq_of_lt (by omega : m - 1 < m)]
      · have : a + m - 1 = (a - 1) + m := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hpb : (b + m - 1) % m = if b = 0 then m - 1 else b - 1 := by
      split_ifs with hb0
      · subst hb0; simp [Nat.mod_eq_of_lt (by omega : m - 1 < m)]
      · have : b + m - 1 = (b - 1) + m := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hpa, hpb]
    dsimp [val]
    split_ifs <;> omega

end SmallDegrees

section BFSLevels

/-- BFS distance levels from a chosen root `v₀` in a connected `d`-regular graph (`d ≥ 3`). -/
structure BFSDecomp {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] where
  root : Fin n
  depth : ℕ
  depth_pos : 1 ≤ depth
  level : Fin n → ℕ
  level_zero_iff : ∀ u, level u = 0 ↔ u = root
  level_le_depth : ∀ u, level u ≤ depth
  adj_level_diff : ∀ u v, G.Adj u v → level u ≤ level v + 1 ∧ level v ≤ level u + 1
  exists_parent : ∀ u, u ≠ root → ∃ w, G.Adj u w ∧ level w + 1 = level u

/-- Construct a BFS decomposition from any root in a connected graph of degree `d ≥ 1`. -/
noncomputable def mkBFSDecomp {n d : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hConn : G.Connected) (hReg : G.IsRegularOfDegree d) (hd : 1 ≤ d) :
    BFSDecomp G := by
  classical
  let r : Fin n := hConn.nonempty.some
  let lev : Fin n → ℕ := fun u => G.dist r u
  let p : ℕ := Finset.univ.sup lev
  have hlev0 : ∀ u, lev u = 0 ↔ u = r := by
    intro u
    change G.dist r u = 0 ↔ u = r
    rw [G.dist_eq_zero_iff_eq_or_not_reachable]
    simp [hConn r u, eq_comm]
  have hlev_le : ∀ u, lev u ≤ p := fun u => Finset.le_sup (Finset.mem_univ u)
  have hadj_diff : ∀ u v, G.Adj u v → lev u ≤ lev v + 1 ∧ lev v ≤ lev u + 1 := by
    intro u v huv
    dsimp only [lev]
    have step_le : ∀ a b, G.Adj a b → G.dist r b ≤ G.dist r a + 1 := by
      intro a b hab
      obtain ⟨p, hp⟩ := (hConn r a).exists_walk_length_eq_dist
      have hle := G.dist_le (p.concat hab)
      simpa [Walk.length_concat, hp] using hle
    exact ⟨step_le v u huv.symm, step_le u v huv⟩
  have hex_par : ∀ u, u ≠ r → ∃ w, G.Adj u w ∧ lev w + 1 = lev u := by
    intro u hur
    obtain ⟨q, hq_len⟩ := (hConn r u).exists_walk_length_eq_dist
    have hpos : 0 < q.length := by
      rw [hq_len]
      by_contra h0
      have hlev_z : lev u = 0 := by dsimp only [lev]; omega
      exact hur ((hlev0 u).1 hlev_z)
    let qr := q.reverse
    have hqr_len : qr.length = G.dist r u := by simp [qr, hq_len]
    cases hqr : qr with
    | nil =>
      rw [hqr] at hqr_len
      simp at hqr_len
      omega
    | @cons _ w _ huw q' =>
      refine ⟨w, huw, ?_⟩
      have hlen' : q'.length + 1 = G.dist r u := by
        rw [hqr] at hqr_len; simpa using hqr_len
      have hdw : G.dist r w ≤ q'.length := by
        simpa [Walk.length_reverse] using G.dist_le q'.reverse
      have ⟨hdu, _⟩ := hadj_diff u w huw
      dsimp only [lev] at hdu ⊢
      omega
  have hp_pos : 1 ≤ p := by
    have hcard : (G.neighborFinset r).card = d := hReg r
    obtain ⟨u, hu⟩ := Finset.card_pos.1 (by omega : 0 < (G.neighborFinset r).card)
    have hadj : G.Adj r u := (G.mem_neighborFinset r u).1 hu
    have hne : u ≠ r := (G.ne_of_adj hadj).symm
    have hpos : 1 ≤ lev u := by
      by_contra hlt
      exact hne ((hlev0 u).1 (by omega))
    exact le_trans hpos (hlev_le u)
  exact {
    root := r
    depth := p
    depth_pos := hp_pos
    level := lev
    level_zero_iff := hlev0
    level_le_depth := hlev_le
    adj_level_diff := hadj_diff
    exists_parent := hex_par
  }

variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]

/-- Vertices at BFS level `i`. -/
def BFSDecomp.layer (B : BFSDecomp G) (i : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun u => B.level u = i)

/-- Edges of `G` with both endpoints in level `i`. -/
def BFSDecomp.innerEdges (B : BFSDecomp G) (i : ℕ) : Finset (Sym2 (Fin n)) :=
  G.edgeFinset.filter (fun e => ∀ u ∈ e, B.level u = i)

/-- Edges of `G` between level `i - 1` and level `i` (for `i ≥ 1`). -/
def BFSDecomp.betweenEdges (B : BFSDecomp G) (i : ℕ) : Finset (Sym2 (Fin n)) :=
  G.edgeFinset.filter (fun e =>
    (∃ u ∈ e, B.level u = i - 1) ∧ (∃ v ∈ e, B.level v = i))

lemma BFSDecomp.layer_zero (B : BFSDecomp G) : B.layer 0 = {B.root} := by
  ext u
  simp [BFSDecomp.layer, B.level_zero_iff]

lemma BFSDecomp.innerEdges_zero (B : BFSDecomp G) : B.innerEdges 0 = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro e he
  induction e using Sym2.ind with
  | _ u v =>
    simp only [BFSDecomp.innerEdges, Finset.mem_filter, G.mem_edgeFinset] at he
    have hu := (B.level_zero_iff u).1 (he.2 u (Sym2.mem_mk_left u v))
    have hv := (B.level_zero_iff v).1 (he.2 v (Sym2.mem_mk_right u v))
    exact G.ne_of_adj he.1 (hu.trans hv.symm)

lemma BFSDecomp.betweenEdges_one_eq (B : BFSDecomp G) :
    B.betweenEdges 1 = (B.layer 1).image (fun u => s(u, B.root)) := by
  ext e
  induction e using Sym2.ind with
  | _ u v =>
    simp only [BFSDecomp.betweenEdges, Finset.mem_filter, G.mem_edgeFinset,
      Finset.mem_image, BFSDecomp.layer, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hadj, ⟨a, ha, ha0⟩, ⟨b, hb, hb1⟩⟩
      simp only [Sym2.mem_iff] at ha hb
      have har : a = B.root := (B.level_zero_iff a).1 ha0
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · omega
      · exact ⟨b, hb1, by rw [har]; exact Sym2.eq_swap⟩
      · exact ⟨b, hb1, by rw [har]⟩
      · omega
    · rintro ⟨w, hw1, heq⟩
      have hpar : G.Adj w B.root := by
        obtain ⟨x, hwx, hx0⟩ := B.exists_parent w (fun h => by rw [(B.level_zero_iff w).2 h] at hw1; omega)
        have hxr : x = B.root := (B.level_zero_iff x).1 (by omega)
        rwa [hxr] at hwx
      rw [← heq]
      refine ⟨hpar, ⟨B.root, Sym2.mem_mk_right _ _, (B.level_zero_iff _).2 rfl⟩,
        ⟨w, Sym2.mem_mk_left _ _, hw1⟩⟩

/-- Every edge of `G` belongs to a unique `innerEdges i` or `betweenEdges i` for `1 ≤ i ≤ depth`. -/
lemma BFSDecomp.edge_classify (B : BFSDecomp G) {e : Sym2 (Fin n)} (he : e ∈ G.edgeFinset) :
    ∃ i ∈ Finset.Icc 1 B.depth, e ∈ B.innerEdges i ∨ e ∈ B.betweenEdges i := by
  induction e using Sym2.ind with
  | _ u v =>
    have hadj : G.Adj u v := (G.mem_edgeFinset).1 he
    have ⟨h1, h2⟩ := B.adj_level_diff u v hadj
    have hlu := B.level_le_depth u
    have hlv := B.level_le_depth v
    by_cases hEq : B.level u = B.level v
    · have hpos : 1 ≤ B.level u := by
        by_contra h0
        have hu0 : u = B.root := (B.level_zero_iff u).1 (by omega)
        have hv0 : v = B.root := (B.level_zero_iff v).1 (by omega)
        exact G.ne_of_adj hadj (hu0.trans hv0.symm)
      refine ⟨B.level u, Finset.mem_Icc.2 ⟨hpos, hlu⟩, Or.inl ?_⟩
      simp only [BFSDecomp.innerEdges, Finset.mem_filter, he, true_and]
      intro w hw
      simp only [Sym2.mem_iff] at hw
      rcases hw with rfl | rfl <;> omega
    · rcases lt_or_gt_of_ne hEq with hlt | hgt
      · refine ⟨B.level v, Finset.mem_Icc.2 ⟨by omega, hlv⟩, Or.inr ?_⟩
        simp only [BFSDecomp.betweenEdges, Finset.mem_filter, he, true_and]
        exact ⟨⟨u, Sym2.mem_mk_left _ _, by omega⟩, ⟨v, Sym2.mem_mk_right _ _, rfl⟩⟩
      · refine ⟨B.level u, Finset.mem_Icc.2 ⟨by omega, hlu⟩, Or.inr ?_⟩
        simp only [BFSDecomp.betweenEdges, Finset.mem_filter, he, true_and]
        exact ⟨⟨v, Sym2.mem_mk_right _ _, by omega⟩, ⟨u, Sym2.mem_mk_left _ _, rfl⟩⟩

/-- Disjointness between `innerEdges i` and `betweenEdges j`. -/
lemma BFSDecomp.disjoint_inner_between (B : BFSDecomp G) (i j : ℕ) (hj : 1 ≤ j) :
    Disjoint (B.innerEdges i) (B.betweenEdges j) := by
  rw [Finset.disjoint_left]
  intro e h1 h2
  simp only [BFSDecomp.innerEdges, BFSDecomp.betweenEdges, Finset.mem_filter] at h1 h2
  obtain ⟨u, hu, hlu⟩ := h2.2.1
  obtain ⟨v, hv, hlv⟩ := h2.2.2
  have hu' := h1.2 u hu
  have hv' := h1.2 v hv
  omega

lemma BFSDecomp.disjoint_inner_inner (B : BFSDecomp G) {i j : ℕ} (hij : i ≠ j) :
    Disjoint (B.innerEdges i) (B.innerEdges j) := by
  rw [Finset.disjoint_left]
  intro e h1 h2
  induction e using Sym2.ind with
  | _ u v =>
    simp only [BFSDecomp.innerEdges, Finset.mem_filter] at h1 h2
    have hu1 := h1.2 u (Sym2.mem_mk_left u v)
    have hu2 := h2.2 u (Sym2.mem_mk_left u v)
    exact hij (hu1.symm.trans hu2)

lemma BFSDecomp.disjoint_between_between (B : BFSDecomp G) {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j)
    (hij : i ≠ j) :
    Disjoint (B.betweenEdges i) (B.betweenEdges j) := by
  rw [Finset.disjoint_left]
  intro e h1 h2
  induction e using Sym2.ind with
  | _ u v =>
    simp only [BFSDecomp.betweenEdges, Finset.mem_filter] at h1 h2
    obtain ⟨a, ha, hla⟩ := h1.2.1
    obtain ⟨b, hb, hlb⟩ := h1.2.2
    obtain ⟨c, hc, hlc⟩ := h2.2.1
    obtain ⟨d, hd, hld⟩ := h2.2.2
    simp only [Sym2.mem_iff] at ha hb hc hd
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    rcases hc with rfl | rfl <;> rcases hd with rfl | rfl <;> omega

/-- Root dominance: if every edge incident to `B.root` receives a label strictly greater
than every non-root-incident edge, then `sumOf f G.edgeFinset u < sumOf f G.edgeFinset B.root`
for all `u ∈ B.layer 1` (and indeed whenever `deg ≥ 2` and `u ≠ B.root`). -/
lemma BFSDecomp.root_sum_gt {d : ℕ} (B : BFSDecomp G) (hReg : G.IsRegularOfDegree d)
    (hd : 2 ≤ d) (f : Sym2 (Fin n) → ℕ) (M : ℕ)
    (hRoot : ∀ e ∈ inc G.edgeFinset B.root, M < f e)
    (hNonRoot : ∀ e ∈ G.edgeFinset, B.root ∉ e → f e ≤ M)
    {u : Fin n} (hu : u ≠ B.root) :
    sumOf f G.edgeFinset u < sumOf f G.edgeFinset B.root := by
  have hcard_u : (inc G.edgeFinset u).card = d := by
    rw [inc_edgeFinset_eq, G.card_incidenceFinset_eq_degree, hReg]
  have hcard_r : (inc G.edgeFinset B.root).card = d := by
    rw [inc_edgeFinset_eq, G.card_incidenceFinset_eq_degree, hReg]
  by_cases hadj : G.Adj u B.root
  · let e₀ : Sym2 (Fin n) := s(u, B.root)
    have he₀_u : e₀ ∈ inc G.edgeFinset u :=
      mem_inc_iff.2 ⟨(G.mem_edgeFinset).2 hadj, Sym2.mem_mk_left _ _⟩
    have he₀_r : e₀ ∈ inc G.edgeFinset B.root :=
      mem_inc_iff.2 ⟨(G.mem_edgeFinset).2 hadj, Sym2.mem_mk_right _ _⟩
    have hu_split : sumOf f G.edgeFinset u =
        f e₀ + ∑ e ∈ (inc G.edgeFinset u).erase e₀, f e := by
      rw [sumOf, ← Finset.add_sum_erase _ _ he₀_u]
    have hr_split : sumOf f G.edgeFinset B.root =
        f e₀ + ∑ e ∈ (inc G.edgeFinset B.root).erase e₀, f e := by
      rw [sumOf, ← Finset.add_sum_erase _ _ he₀_r]
    have hsum_u : ∑ e ∈ (inc G.edgeFinset u).erase e₀, f e ≤ (d - 1) * M := by
      calc ∑ e ∈ (inc G.edgeFinset u).erase e₀, f e
          ≤ ∑ _e ∈ (inc G.edgeFinset u).erase e₀, M := by
            refine Finset.sum_le_sum fun e he => ?_
            rw [Finset.mem_erase, mem_inc_iff] at he
            apply hNonRoot e he.2.1
            intro hrm
            induction e using Sym2.ind with
            | _ a b =>
              simp only [Sym2.mem_iff] at hrm he
              rcases he.2.2 with rfl | rfl <;> rcases hrm with rfl | rfl
              · exact hu rfl
              · exact he.1 rfl
              · exact he.1 Sym2.eq_swap
              · exact hu rfl
        _ = ((inc G.edgeFinset u).erase e₀).card * M := by simp
        _ = (d - 1) * M := by rw [Finset.card_erase_of_mem he₀_u, hcard_u]
    have hsum_r : (d - 1) * (M + 1) ≤ ∑ e ∈ (inc G.edgeFinset B.root).erase e₀, f e := by
      calc (d - 1) * (M + 1)
          = ((inc G.edgeFinset B.root).erase e₀).card * (M + 1) := by
              rw [Finset.card_erase_of_mem he₀_r, hcard_r]
        _ = ∑ _e ∈ (inc G.edgeFinset B.root).erase e₀, (M + 1) := by simp
        _ ≤ ∑ e ∈ (inc G.edgeFinset B.root).erase e₀, f e := by
            refine Finset.sum_le_sum fun e he => ?_
            exact hRoot e (Finset.mem_of_mem_erase he)
    rw [hu_split, hr_split]
    have hd1 : 1 ≤ d - 1 := by omega
    have : (d - 1) * M < (d - 1) * (M + 1) := by nlinarith
    omega
  · have hsum_u : sumOf f G.edgeFinset u ≤ d * M := by
      calc sumOf f G.edgeFinset u
          ≤ ∑ _e ∈ inc G.edgeFinset u, M := by
            refine Finset.sum_le_sum fun e he => ?_
            rw [mem_inc_iff] at he
            apply hNonRoot e he.1
            intro hrm
            induction e using Sym2.ind with
            | _ a b =>
              have hab : G.Adj a b := (G.mem_edgeFinset).1 he.1
              simp only [Sym2.mem_iff] at hrm he
              rcases he.2 with rfl | rfl <;> rcases hrm with rfl | rfl
              · exact hu rfl
              · exact hadj hab
              · exact hadj hab.symm
              · exact hu rfl
        _ = (inc G.edgeFinset u).card * M := by simp
        _ = d * M := by rw [hcard_u]
    have hsum_r : d * (M + 1) ≤ sumOf f G.edgeFinset B.root := by
      calc d * (M + 1)
          = (inc G.edgeFinset B.root).card * (M + 1) := by rw [hcard_r]
        _ = ∑ _e ∈ inc G.edgeFinset B.root, (M + 1) := by simp
        _ ≤ sumOf f G.edgeFinset B.root := by
            refine Finset.sum_le_sum fun e he => hRoot e he
    have : d * M < d * (M + 1) := by nlinarith
    omega

end BFSLevels

section Trails

variable {V : Type*}

/-- Simple graph induced by a finite edge set `E`. -/
def toGraph [DecidableEq V] (E : Finset (Sym2 V)) : SimpleGraph V where
  Adj u v := u ≠ v ∧ s(u, v) ∈ E
  symm := ⟨fun _ _ ⟨hne, hm⟩ => ⟨hne.symm, by rwa [Sym2.eq_swap]⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

/-- Consecutive edges along a vertex list. -/
def trailEdges : List V → List (Sym2 V)
  | u :: v :: rest => s(u, v) :: trailEdges (v :: rest)
  | _ => []

lemma trailEdges_nil : trailEdges ([] : List V) = [] := rfl
lemma trailEdges_singleton (u : V) : trailEdges [u] = [] := rfl
lemma trailEdges_cons_cons (u v : V) (rest : List V) :
    trailEdges (u :: v :: rest) = s(u, v) :: trailEdges (v :: rest) := rfl

lemma trailEdges_length (vs : List V) : (trailEdges vs).length = vs.length - 1 := by
  induction vs with
  | nil => rfl
  | cons u rest ih =>
    cases rest with
    | nil => rfl
    | cons v tl => simp [trailEdges, ih]

lemma trailEdges_append (xs ys : List V) (u : V) :
    trailEdges (xs ++ u :: ys) = trailEdges (xs ++ [u]) ++ trailEdges (u :: ys) := by
  induction xs with
  | nil => simp [trailEdges]
  | cons a rest ih =>
    cases rest with
    | nil => simp [trailEdges]
    | cons b tl =>
      simp only [List.cons_append, trailEdges_cons_cons] at ih ⊢
      rw [ih]

lemma trailEdges_reverse (vs : List V) :
    trailEdges vs.reverse = (trailEdges vs).reverse := by
  induction vs with
  | nil => rfl
  | cons u rest ih =>
    cases rest with
    | nil => simp [trailEdges]
    | cons v tl =>
      rw [List.reverse_cons, trailEdges_cons_cons, List.reverse_cons]
      have h1 : tl.reverse ++ [v] ++ [u] = tl.reverse ++ (v :: [u]) := by simp
      rw [h1, trailEdges_append tl.reverse [u] v]
      have h2 : tl.reverse ++ [v] = (v :: tl).reverse := (List.reverse_cons).symm
      rw [h2, ih]
      simp [trailEdges, Sym2.eq_swap]

lemma mem_trailEdges_imp_mem {vs : List V} {e : Sym2 V} (he : e ∈ trailEdges vs)
    {u : V} (hu : u ∈ e) : u ∈ vs := by
  induction vs with
  | nil => simp [trailEdges] at he
  | cons a rest ih =>
    cases rest with
    | nil => simp [trailEdges] at he
    | cons b tl =>
      simp only [trailEdges_cons_cons, List.mem_cons] at he
      rcases he with rfl | hrest
      · simp only [Sym2.mem_iff] at hu
        rcases hu with rfl | rfl <;> simp
      · exact List.mem_cons_of_mem a (ih hrest)

/-- A valid trail in `E`: non-empty vertex list with distinct edges in `E`. -/
def IsTrailIn [DecidableEq V] (E : Finset (Sym2 V)) (vs : List V) : Prop :=
  vs ≠ [] ∧ (trailEdges vs).Nodup ∧ ∀ e ∈ trailEdges vs, e ∈ E

/-- Weighted incidence count along a trail given edge values indexed by position `0, 1, ...`. -/
def trailSum [DecidableEq V] (val : ℕ → ℕ) : List V → V → ℕ
  | u :: v :: rest, w =>
    (if w ∈ s(u, v) then val 0 else 0) + trailSum (fun i => val (i + 1)) (v :: rest) w
  | _, _ => 0

/-- Internal vertex-visit sum: for `vs = [v_0, v_1, ..., v_L]`, sums `val (j - 1) + val j`
over all internal indices `1 ≤ j ≤ L - 1` where `v_j = w`. -/
def internalSum [DecidableEq V] (val : ℕ → ℕ) : List V → V → ℕ
  | _ :: v :: c :: rest, w =>
    (if w = v then val 0 + val 1 else 0) + internalSum (fun i => val (i + 1)) (v :: c :: rest) w
  | _, _ => 0

/-- Master identity: for any loopless trail `vs` of length `≥ 1` (`L = (trailEdges vs).length`),
`trailSum val vs w` decomposes into start endpoint + end endpoint + internal consecutive pairs. -/
lemma trailSum_eq [DecidableEq V] (val : ℕ → ℕ) (vs : List V) (w : V)
    (hlen : 2 ≤ vs.length)
    (hloop : ∀ e ∈ trailEdges vs, ¬ e.IsDiag) :
    trailSum val vs w =
      (if w = vs.head (by intro h; rw [h] at hlen; simp at hlen) then val 0 else 0) +
      (if w = vs.getLast (by intro h; rw [h] at hlen; simp at hlen) then val (vs.length - 2) else 0) +
      internalSum val vs w := by
  induction vs generalizing val with
  | nil => simp at hlen
  | cons a rest ih =>
    cases rest with
    | nil => simp at hlen
    | cons b tl =>
      have hab : a ≠ b := by
        have hnd := hloop s(a, b) (by simp [trailEdges])
        simpa [Sym2.mk_isDiag_iff] using hnd
      have hmem_split : (if w ∈ s(a, b) then val 0 else 0) =
          (if w = a then val 0 else 0) + (if w = b then val 0 else 0) := by
        simp only [Sym2.mem_iff]
        by_cases hwa : w = a
        · subst hwa; simp [hab]
        · by_cases hwb : w = b
          · subst hwb; simp [hwa]
          · simp [hwa, hwb]
      cases tl with
      | nil =>
        simp only [trailSum, internalSum, List.head_cons, List.getLast_cons_cons,
          List.getLast_singleton, List.length_cons, List.length_nil]
        rw [hmem_split]
        have h0 : 0 + 1 + 1 - 2 = 0 := rfl
        rw [h0]
        by_cases h1 : w = a <;> by_cases h2 : w = b <;> simp [h1, h2]
      | cons c tl' =>
        have hloop' : ∀ e ∈ trailEdges (b :: c :: tl'), ¬ e.IsDiag :=
          fun e he => hloop e (List.mem_cons_of_mem _ he)
        have hih := ih (fun i => val (i + 1)) (by simp) hloop'
        rw [trailSum, hmem_split, hih]
        simp only [internalSum, List.head_cons, List.getLast_cons_cons, List.length_cons,
          Nat.zero_add]
        have hsub : tl'.length + 1 + 1 + 1 - 2 = tl'.length + 1 + 1 - 2 + 1 := by omega
        rw [hsub]
        have hB : (if w = b then val 0 else 0) + (if w = b then val 1 else 0) =
            if w = b then val 0 + val 1 else 0 := by
          by_cases hwb : w = b <;> simp [hwb]
        have hrearr : ∀ x y z u v : ℕ, (x + y) + ((z + u) + v) = (x + u) + ((y + z) + v) := by
          intros; omega
        rw [hrearr, hB]
        convert rfl <;> split_ifs <;> simp [*]

/-- `trailSum` agrees with `sumOf f (trailEdges vs).toFinset w` when `val i = f ((trailEdges vs)[i])`. -/
lemma sumOf_trailEdges_eq [DecidableEq V] (vs : List V) (f : Sym2 V → ℕ) (w : V)
    (hnodup : (trailEdges vs).Nodup) :
    sumOf f (trailEdges vs).toFinset w =
      trailSum (fun i => if h : i < (trailEdges vs).length then f ((trailEdges vs)[i]) else 0) vs w := by
  induction vs with
  | nil => simp [trailEdges, sumOf, inc, trailSum]
  | cons a rest ih =>
    cases rest with
    | nil => simp [trailEdges, sumOf, inc, trailSum]
    | cons b tl =>
      simp only [trailEdges_cons_cons, List.nodup_cons] at hnodup
      have hih := ih hnodup.2
      have hnotmem : s(a, b) ∉ (trailEdges (b :: tl)).toFinset := by
        simpa using hnodup.1
      have hinc : inc (insert s(a, b) (trailEdges (b :: tl)).toFinset) w =
          if w ∈ s(a, b) then insert s(a, b) (inc (trailEdges (b :: tl)).toFinset w)
          else inc (trailEdges (b :: tl)).toFinset w := by
        ext e
        split_ifs with hw
        · simp only [mem_inc_iff, Finset.mem_insert]
          constructor
          · rintro ⟨rfl | he, hwe⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨he, hwe⟩
          · rintro (rfl | ⟨he, hwe⟩)
            · exact ⟨Or.inl rfl, hw⟩
            · exact ⟨Or.inr he, hwe⟩
        · simp only [mem_inc_iff, Finset.mem_insert]
          constructor
          · rintro ⟨rfl | he, hwe⟩
            · exact False.elim (hw hwe)
            · exact ⟨he, hwe⟩
          · rintro ⟨he, hwe⟩
            exact ⟨Or.inr he, hwe⟩
      rw [trailEdges_cons_cons, List.toFinset_cons, sumOf, hinc, trailSum]
      have htail :
          trailSum (fun i => if h : i + 1 < (s(a, b) :: trailEdges (b :: tl)).length
            then f (s(a, b) :: trailEdges (b :: tl))[i + 1] else 0) (b :: tl) w =
          trailSum (fun i => if h : i < (trailEdges (b :: tl)).length
            then f (trailEdges (b :: tl))[i] else 0) (b :: tl) w := by
        congr 1
        funext i
        simp
      rw [htail, ← hih, sumOf]
      simp only [List.length_cons, Nat.zero_lt_succ, dite_true, List.getElem_cons_zero]
      split_ifs with hw
      · rw [Finset.sum_insert]
        intro hmem
        exact hnotmem (mem_inc_iff.1 hmem).1
      · simp

/-- `internalSum` when `val` is identically `1` is always even (`2 * count`). -/
lemma internalSum_const_even [DecidableEq V] (vs : List V) (w : V) :
    Even (internalSum (fun _ => 1) vs w) := by
  induction vs with
  | nil => exact ⟨0, rfl⟩
  | cons a rest ih =>
    cases rest with
    | nil => exact ⟨0, rfl⟩
    | cons b tl =>
      cases tl with
      | nil => exact ⟨0, rfl⟩
      | cons c tl' =>
        simp only [internalSum]
        obtain ⟨k, hk⟩ := ih
        split_ifs
        · exact ⟨k + 1, by omega⟩
        · exact ⟨k, by omega⟩

/-- Exact degree parity of `w` in a loopless trail `vs`. -/
lemma deg_trailEdges_parity [DecidableEq V] (vs : List V) (w : V)
    (hlen : 2 ≤ vs.length)
    (hnodup : (trailEdges vs).Nodup)
    (hloop : ∀ e ∈ trailEdges vs, ¬ e.IsDiag) :
    (deg (trailEdges vs).toFinset w) % 2 =
      ((if w = vs.head (by intro h; rw [h] at hlen; simp at hlen) then 1 else 0) +
       (if w = vs.getLast (by intro h; rw [h] at hlen; simp at hlen) then 1 else 0)) % 2 := by
  have hdeg : deg (trailEdges vs).toFinset w = sumOf (fun _ => 1) (trailEdges vs).toFinset w := by
    simp [deg, sumOf]
  rw [hdeg, sumOf_trailEdges_eq vs (fun _ => 1) w hnodup]
  have hts : trailSum (fun i => if _ : i < (trailEdges vs).length then 1 else 0) vs w =
      trailSum (fun _ => 1) vs w := by
    have aux : ∀ (l : List V) (f g : ℕ → ℕ),
        (∀ i < (trailEdges l).length, f i = g i) → trailSum f l w = trailSum g l w := by
      intro l
      induction l with
      | nil => intros; rfl
      | cons a rest ih =>
        intro f g hfg
        cases rest with
        | nil => rfl
        | cons b tl =>
          simp only [trailSum]
          have h0 := hfg 0 (by simp [trailEdges])
          rw [h0]
          congr 1
          apply ih
          intro i hi
          exact hfg (i + 1) (by simpa [trailEdges] using Nat.succ_lt_succ hi)
    exact aux vs _ _ (fun i hi => by simp [hi])
  rw [hts, trailSum_eq (fun _ => 1) vs w hlen hloop]
  obtain ⟨k, hk⟩ := internalSum_const_even vs w
  omega

/-- Every vertex in a closed loopless trail has even degree. -/
lemma even_deg_closed_trail [DecidableEq V] (vs : List V) (w : V)
    (hnodup : (trailEdges vs).Nodup)
    (hloop : ∀ e ∈ trailEdges vs, ¬ e.IsDiag)
    (hclosed : ∀ (hne : vs ≠ []), vs.head hne = vs.getLast hne) :
    Even (deg (trailEdges vs).toFinset w) := by
  by_cases hlen : 2 ≤ vs.length
  · have hpar := deg_trailEdges_parity vs w hlen hnodup hloop
    have hne : vs ≠ [] := by intro h; rw [h] at hlen; simp at hlen
    rw [hclosed hne] at hpar
    rw [Nat.even_iff]
    split_ifs at hpar <;> omega
  · have hte : trailEdges vs = [] := by
      cases vs with
      | nil => rfl
      | cons a rest =>
        cases rest with
        | nil => rfl
        | cons b tl => simp at hlen
    rw [hte, List.toFinset_nil, deg_empty]
    exact ⟨0, rfl⟩

/-- Cyclic rotation of a closed trail `vs` to start and end at any vertex `w ∈ vs`. -/
lemma exists_rotate_closed (vs : List V) (w : V)
    (hne : vs ≠ [])
    (hclosed : vs.head hne = vs.getLast hne)
    (hw : w ∈ vs) :
    ∃ vs' : List V,
      vs' ≠ [] ∧
      vs'.length = vs.length ∧
      vs'.head? = some w ∧
      vs'.getLast? = some w ∧
      (trailEdges vs').Perm (trailEdges vs) := by
  obtain ⟨xs, ys, hsplit⟩ := List.append_of_mem hw
  cases ys with
  | nil =>
    have hlast : vs.getLast? = some w := by simp [hsplit]
    have hhead : vs.head? = some w := by
      rw [List.head?_eq_some_head hne, hclosed, ← List.getLast?_eq_some_getLast hne, hlast]
    exact ⟨vs, hne, rfl, hhead, hlast, List.Perm.refl _⟩
  | cons y tl =>
    have hlast_opt : vs.getLast? = some ((y :: tl).getLast (List.cons_ne_nil _ _)) := by
      have h1 : vs = (xs ++ [w]) ++ (y :: tl) := by simp [hsplit]
      rw [h1, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
        List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)]
    have hlast_eq : (y :: tl).getLast (List.cons_ne_nil _ _) = vs.head hne := by
      rw [hclosed]
      have h2 : vs.getLast? = some (vs.getLast hne) := List.getLast?_eq_some_getLast hne
      rw [h2] at hlast_opt
      exact (Option.some.inj hlast_opt).symm
    cases xs with
    | nil =>
      have hhead : vs.head? = some w := by simp [hsplit]
      have hlast : vs.getLast? = some w := by
        rw [List.getLast?_eq_some_getLast hne, ← hclosed, ← List.head?_eq_some_head hne, hhead]
      exact ⟨vs, hne, rfl, hhead, hlast, List.Perm.refl _⟩
    | cons x xs' =>
      have hx : x = (y :: tl).getLast (List.cons_ne_nil _ _) := by
        have hhead : vs.head hne = x := by
          have h3 : vs.head? = some x := by simp [hsplit]
          rw [List.head?_eq_some_head hne] at h3
          exact Option.some.inj h3
        rw [hlast_eq, hhead]
      let vs' : List V := (w :: y :: tl) ++ (xs' ++ [w])
      have hne' : vs' ≠ [] := by simp [vs']
      have hlen' : vs'.length = vs.length := by
        simp [vs', hsplit]; omega
      have hhead' : vs'.head? = some w := by simp [vs']
      have hlast' : vs'.getLast? = some w := by
        simp only [vs']
        rw [List.getLast?_append_of_ne_nil _ (by simp),
          List.getLast?_append_of_ne_nil _ (by simp)]
        rfl
      have hte_vs : trailEdges vs =
          trailEdges ((x :: xs') ++ [w]) ++ trailEdges (w :: y :: tl) := by
        rw [hsplit]
        exact trailEdges_append (x :: xs') (y :: tl) w
      have hte_vs' : trailEdges vs' =
          trailEdges (w :: y :: tl) ++ trailEdges (x :: xs' ++ [w]) := by
        have hytl : ∃ init, y :: tl = init ++ [x] := by
          refine ⟨(y :: tl).dropLast, ?_⟩
          rw [hx, List.dropLast_append_getLast]
        obtain ⟨init, hinit⟩ := hytl
        have hrew : vs' = (w :: init) ++ (x :: (xs' ++ [w])) := by
          simp [vs', hinit]
        rw [hrew, trailEdges_append (w :: init) (xs' ++ [w]) x]
        have hrew2 : (w :: init) ++ [x] = w :: y :: tl := by simp [hinit]
        rw [hrew2]
        simp
      have hperm : (trailEdges vs').Perm (trailEdges vs) := by
        rw [hte_vs', hte_vs]
        simpa using List.perm_append_comm
      exact ⟨vs', hne', hlen', hhead', hlast', hperm⟩

/-- Appending two trails `p` (ending at `u`) and `q` (starting at `u`) gives `trailEdges` equal
to their concatenation. -/
lemma trailEdges_join (p q : List V) (u : V)
    (hp : p ≠ []) (hplast : p.getLast hp = u)
    (hq : q ≠ []) (hqhead : q.head hq = u) :
    trailEdges (p ++ q.tail) = trailEdges p ++ trailEdges q := by
  have hp' : p = p.dropLast ++ [u] := by
    rw [← hplast, List.dropLast_append_getLast hp]
  have hq' : q = u :: q.tail := by
    rw [← hqhead, List.cons_head_tail hq]
  conv_lhs => rw [hp']
  have h1 : (p.dropLast ++ [u]) ++ q.tail = p.dropLast ++ (u :: q.tail) := by simp
  rw [h1, trailEdges_append p.dropLast q.tail u, ← hp', ← hq']

/-- Lemma A: In a finite loopless even-degree edge set `E`, from any vertex `u₀` with `deg E u₀ > 0`,
there exists a non-empty closed trail starting and ending at `u₀`. -/
lemma exists_closed_trail_of_even [DecidableEq V] (E : Finset (Sym2 V)) (hloop : Loopless E)
    (heven : ∀ v, Even (deg E v)) (u₀ : V) (hu₀ : 0 < deg E u₀) :
    ∃ vs : List V,
      IsTrailIn E vs ∧
      2 ≤ vs.length ∧
      vs.head? = some u₀ ∧
      vs.getLast? = some u₀ := by
  classical
  have hbdd : ∀ k, (∃ vs : List V, IsTrailIn E vs ∧ vs.head? = some u₀ ∧
      (trailEdges vs).length = k) → k ≤ E.card := by
    rintro k ⟨vs, ⟨_, hnd, hsub⟩, _, rfl⟩
    rw [← List.toFinset_card_of_nodup hnd]
    exact Finset.card_le_card (fun e he => hsub e (List.mem_toFinset.1 he))
  let S : Finset ℕ := (Finset.range (E.card + 1)).filter (fun k =>
    ∃ vs : List V, IsTrailIn E vs ∧ vs.head? = some u₀ ∧ (trailEdges vs).length = k)
  have hSne : S.Nonempty := by
    refine ⟨0, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), ?_⟩⟩
    exact ⟨[u₀], ⟨by simp, by simp [trailEdges], by simp [trailEdges]⟩, rfl, rfl⟩
  let kmax := S.max' hSne
  have hkmax_mem : kmax ∈ S := Finset.max'_mem S hSne
  obtain ⟨vs, htrail, hhead, hlen⟩ := (Finset.mem_filter.1 hkmax_mem).2
  have hne : vs ≠ [] := htrail.1
  have hhead_eq : vs.head hne = u₀ := by
    rw [List.head?_eq_some_head hne] at hhead
    exact Option.some.inj hhead
  have hmax : ∀ vs' : List V, IsTrailIn E vs' → vs'.head? = some u₀ →
      (trailEdges vs').length ≤ (trailEdges vs).length := by
    intro vs' ht' hh'
    have hle := hbdd (trailEdges vs').length ⟨vs', ht', hh', rfl⟩
    have hm : (trailEdges vs').length ∈ S :=
      Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), ⟨vs', ht', hh', rfl⟩⟩
    rw [hlen]
    exact Finset.le_max' S _ hm
  let w := vs.getLast hne
  have hno_ext : ∀ e ∈ E, w ∈ e → e ∈ (trailEdges vs).toFinset := by
    intro e he hwe
    by_contra hnot
    induction e using Sym2.ind with
    | _ a b =>
      have hab : a ≠ b := by
        simpa [Sym2.mk_isDiag_iff] using hloop s(a, b) he
      simp only [Sym2.mem_iff] at hwe
      let w' : V := if w = a then b else a
      have hedge : s(w, w') = s(a, b) := by
        rcases hwe with rfl | rfl
        · simp [w']
        · simp [w', hab.symm, Sym2.eq_swap]
      let vs' := vs ++ [w']
      have hne' : vs' ≠ [] := by simp [vs']
      have hte' : trailEdges vs' = trailEdges vs ++ [s(w, w')] := by
        have hjoin := trailEdges_join vs [w, w'] w hne rfl (by simp) rfl
        simpa [vs', trailEdges] using hjoin
      have hnd' : (trailEdges vs').Nodup := by
        rw [hte', List.nodup_append]
        refine ⟨htrail.2.1, List.nodup_singleton _, ?_⟩
        intro x hx y hy
        simp only [List.mem_singleton] at hy
        subst hy
        intro hEq
        subst hEq
        rw [hedge] at hx
        exact hnot (List.mem_toFinset.2 hx)
      have hsub' : ∀ x ∈ trailEdges vs', x ∈ E := by
        intro x hx
        rw [hte', List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact htrail.2.2 x hx
        · rwa [hedge]
      have hhead' : vs'.head? = some u₀ := by
        cases vs with
        | nil => exact False.elim (hne rfl)
        | cons x tl => simpa [vs'] using hhead
      have hle := hmax vs' ⟨hne', hnd', hsub'⟩ hhead'
      rw [hte', List.length_append] at hle
      simp at hle
  have hdeg_eq : deg (trailEdges vs).toFinset w = deg E w := by
    have hinc_eq : inc (trailEdges vs).toFinset w = inc E w := by
      ext e
      simp only [mem_inc_iff]
      constructor
      · intro ⟨hm, hw⟩
        exact ⟨htrail.2.2 e (List.mem_toFinset.1 hm), hw⟩
      · intro ⟨hm, hw⟩
        exact ⟨hno_ext e hm hw, hw⟩
    simp [deg, hinc_eq]
  have hlen2 : 2 ≤ vs.length := by
    by_contra hlt
    have hte_nil : trailEdges vs = [] := by
      cases vs with
      | nil => exact False.elim (hne rfl)
      | cons a rest =>
        cases rest with
        | nil => rfl
        | cons b tl => simp at hlt
    have hw_eq : w = u₀ := by
      cases vs with
      | nil => exact False.elim (hne rfl)
      | cons a rest =>
        cases rest with
        | nil => simpa [w] using hhead_eq
        | cons b tl => simp at hlt
    rw [hte_nil, List.toFinset_nil, deg_empty, hw_eq] at hdeg_eq
    omega
  have hw_eq_u₀ : w = u₀ := by
    by_contra hne_w
    have hpar := deg_trailEdges_parity vs w hlen2 htrail.2.1
      (fun e he => hloop e (htrail.2.2 e he))
    rw [hhead_eq] at hpar
    have hlast_self : vs.getLast hne = w := rfl
    rw [hlast_self] at hpar
    simp only [hne_w, ite_false, ite_true] at hpar
    rw [hdeg_eq] at hpar
    obtain ⟨m, hm⟩ := heven w
    omega
  refine ⟨vs, htrail, hlen2, hhead, ?_⟩
  rw [List.getLast?_eq_some_getLast hne]
  exact congrArg some hw_eq_u₀

/-- Lemma B (Hierholzer): Any connected finite loopless even-degree edge set `E` has an
Eulerian closed trail starting and ending at any active vertex `u₀`. -/
lemma exists_euler_closed_trail [DecidableEq V] (E : Finset (Sym2 V)) (hloop : Loopless E)
    (heven : ∀ v, Even (deg E v))
    (hconn : ∀ u v, 0 < deg E u → 0 < deg E v → (toGraph E).Reachable u v)
    (u₀ : V) (hu₀ : 0 < deg E u₀) :
    ∃ vs : List V,
      IsTrailIn E vs ∧
      2 ≤ vs.length ∧
      vs.head? = some u₀ ∧
      vs.getLast? = some u₀ ∧
      (trailEdges vs).toFinset = E := by
  classical
  let P : ℕ → Prop := fun k =>
    ∃ vs : List V, IsTrailIn E vs ∧ 2 ≤ vs.length ∧
      vs.head? = some u₀ ∧ vs.getLast? = some u₀ ∧ (trailEdges vs).length = k
  obtain ⟨vs₀, ht₀, hl₀, hh₀, hg₀⟩ := exists_closed_trail_of_even E hloop heven u₀ hu₀
  have hbdd : ∀ k, P k → k ≤ E.card := by
    rintro k ⟨vs, ⟨_, hnd, hsub⟩, _, _, _, rfl⟩
    rw [← List.toFinset_card_of_nodup hnd]
    exact Finset.card_le_card (fun e he => hsub e (List.mem_toFinset.1 he))
  let S : Finset ℕ := (Finset.range (E.card + 1)).filter P
  have hSne : S.Nonempty := by
    have hP0 : P (trailEdges vs₀).length := ⟨vs₀, ht₀, hl₀, hh₀, hg₀, rfl⟩
    exact ⟨(trailEdges vs₀).length,
      Finset.mem_filter.2 ⟨Finset.mem_range.2 (by have := hbdd _ hP0; omega), hP0⟩⟩
  let kmax := S.max' hSne
  obtain ⟨vs, htrail, hlen2, hhead?, hlast?, hlen⟩ :=
    (Finset.mem_filter.1 (Finset.max'_mem S hSne)).2
  have hne : vs ≠ [] := htrail.1
  have hhead : vs.head hne = u₀ := by
    rw [List.head?_eq_some_head hne] at hhead?; exact Option.some.inj hhead?
  have hlast : vs.getLast hne = u₀ := by
    rw [List.getLast?_eq_some_getLast hne] at hlast?; exact Option.some.inj hlast?
  have hmax : ∀ vs' : List V, IsTrailIn E vs' → 2 ≤ vs'.length →
      vs'.head? = some u₀ → vs'.getLast? = some u₀ →
      (trailEdges vs').length ≤ (trailEdges vs).length := by
    intro vs' ht' hl' hh' hg'
    have hP' : P (trailEdges vs').length := ⟨vs', ht', hl', hh', hg', rfl⟩
    have hm : (trailEdges vs').length ∈ S :=
      Finset.mem_filter.2 ⟨Finset.mem_range.2 (by have := hbdd _ hP'; omega), hP'⟩
    rw [hlen]
    exact Finset.le_max' S _ hm
  have hcov : (trailEdges vs).toFinset = E := by
    apply Finset.Subset.antisymm
    · intro e he; exact htrail.2.2 e (List.mem_toFinset.1 he)
    · by_contra hnsub
      let E' : Finset (Sym2 V) := E \ (trailEdges vs).toFinset
      have hE'ne : E'.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        apply hnsub
        intro e he
        by_contra hnot
        have hm : e ∈ E' := Finset.mem_sdiff.2 ⟨he, hnot⟩
        rw [hemp] at hm
        simp at hm
      obtain ⟨e₀, he₀⟩ := hE'ne
      have hex_w : ∃ w ∈ vs, 0 < deg E' w := by
        induction e₀ using Sym2.ind with
        | _ a b =>
          have ha_E' : 0 < deg E' a := Finset.card_pos.2 ⟨s(a, b), mem_inc_iff.2 ⟨he₀, by simp⟩⟩
          have ha_E : 0 < deg E a := Finset.card_pos.2
            ⟨s(a, b), mem_inc_iff.2 ⟨(Finset.mem_sdiff.1 he₀).1, by simp⟩⟩
          obtain ⟨walk⟩ := hconn u₀ a hu₀ ha_E
          have hu₀_in : u₀ ∈ vs := by rw [← hhead]; exact List.head_mem hne
          have hwalk_ex : ∀ {x y : V}, (toGraph E).Walk x y →
              x ∈ vs → 0 < deg E' y → ∃ w ∈ vs, 0 < deg E' w := by
            intro x y p
            induction p with
            | nil => intro hx hy; exact ⟨_, hx, hy⟩
            | @cons x y z hxy p' ih =>
              intro hx hz
              by_cases hy_in : y ∈ vs
              · exact ih hy_in hz
              · refine ⟨x, hx, Finset.card_pos.2 ⟨s(x, y), mem_inc_iff.2 ⟨?_, by simp⟩⟩⟩
                refine Finset.mem_sdiff.2 ⟨hxy.2, ?_⟩
                intro hmem
                exact hy_in (mem_trailEdges_imp_mem (List.mem_toFinset.1 hmem) (by simp))
          exact hwalk_ex walk hu₀_in ha_E'
      obtain ⟨w, hw_vs, hw_pos⟩ := hex_w
      have hloop' : Loopless E' := fun e he => hloop e (Finset.mem_sdiff.1 he).1
      have heven' : ∀ v, Even (deg E' v) := by
        intro v
        have hsub : (trailEdges vs).toFinset ⊆ E := fun e he =>
          htrail.2.2 e (List.mem_toFinset.1 he)
        have hdisj : Disjoint (trailEdges vs).toFinset E' := Finset.disjoint_sdiff
        have hunion : (trailEdges vs).toFinset ∪ E' = E := Finset.union_sdiff_of_subset hsub
        have hdeg_add : deg (trailEdges vs).toFinset v + deg E' v = deg E v := by
          rw [← deg_union hdisj v, hunion]
        have he1 : Even (deg (trailEdges vs).toFinset v) :=
          even_deg_closed_trail vs v htrail.2.1
            (fun e he => hloop e (htrail.2.2 e he))
            (fun hne' => by rw [hhead, hlast])
        obtain ⟨a, ha⟩ := he1
        obtain ⟨b, hb⟩ := heven v
        exact ⟨b - a, by omega⟩
      obtain ⟨W', hW't, hW'len, hW'head?, hW'last?⟩ :=
        exists_closed_trail_of_even E' hloop' heven' w hw_pos
      have hW'head : W'.head hW't.1 = w := by
        rw [List.head?_eq_some_head hW't.1] at hW'head?; exact Option.some.inj hW'head?
      have hW'last : W'.getLast hW't.1 = w := by
        rw [List.getLast?_eq_some_getLast hW't.1] at hW'last?; exact Option.some.inj hW'last?
      obtain ⟨vs_rot, hrot_ne, hrot_len, hrot_head?, hrot_last?, hrot_perm⟩ :=
        exists_rotate_closed vs w hne (by rw [hhead, hlast]) hw_vs
      have hrot_head : vs_rot.head hrot_ne = w := by
        rw [List.head?_eq_some_head hrot_ne] at hrot_head?; exact Option.some.inj hrot_head?
      have hrot_last : vs_rot.getLast hrot_ne = w := by
        rw [List.getLast?_eq_some_getLast hrot_ne] at hrot_last?; exact Option.some.inj hrot_last?
      let spliced := vs_rot ++ W'.tail
      have hspliced_ne : spliced ≠ [] := by simp [spliced, hrot_ne]
      have hspliced_te : trailEdges spliced = trailEdges vs_rot ++ trailEdges W' :=
        trailEdges_join vs_rot W' w hrot_ne hrot_last hW't.1 hW'head
      have hspliced_head : spliced.head hspliced_ne = w := by
        cases vs_rot with
        | nil => exact False.elim (hrot_ne rfl)
        | cons a tl => simpa [spliced] using hrot_head
      have hspliced_last : spliced.getLast hspliced_ne = w := by
        cases hWt : W' with
        | nil => exact False.elim (hW't.1 hWt)
        | cons a tl =>
          cases tl with
          | nil => rw [hWt] at hW'len; simp at hW'len
          | cons b tl' =>
            have hne_tail : (b :: tl') ≠ [] := List.cons_ne_nil _ _
            have hlast_W : (b :: tl').getLast hne_tail = w := by
              simpa [hWt] using hW'last
            simpa [spliced, hWt, List.getLast_append_of_ne_nil _ hne_tail] using hlast_W
      have hu₀_in_spliced : u₀ ∈ spliced := by
        have hu₀_in_rot : u₀ ∈ vs_rot := by
          have hu₀_edge : ∃ e ∈ trailEdges vs, u₀ ∈ e := by
            cases hvs : vs with
            | nil => exact False.elim (hne hvs)
            | cons a rest =>
              cases rest with
              | nil => rw [hvs] at hlen2; simp at hlen2
              | cons b tl =>
                have ha : a = u₀ := by simpa [hvs] using hhead
                exact ⟨s(a, b), by simp [trailEdges], by simp [ha]⟩
          obtain ⟨e, he, hu₀e⟩ := hu₀_edge
          exact mem_trailEdges_imp_mem (hrot_perm.mem_iff.2 he) hu₀e
        exact List.mem_append_left _ hu₀_in_rot
      have hspliced_len2 : 2 ≤ spliced.length := by
        simp [spliced]; omega
      obtain ⟨final, hfin_ne, hfin_len, hfin_head?, hfin_last?, hfin_perm⟩ :=
        exists_rotate_closed spliced u₀ hspliced_ne (by rw [hspliced_head, hspliced_last]) hu₀_in_spliced
      have hfin_nd : (trailEdges final).Nodup := by
        rw [hfin_perm.nodup_iff, hspliced_te, List.nodup_append]
        refine ⟨hrot_perm.nodup_iff.2 htrail.2.1, hW't.2.1, ?_⟩
        intro x hx y hy hEq
        subst hEq
        have hx' : x ∈ trailEdges vs := hrot_perm.mem_iff.1 hx
        have hy' : x ∈ E' := hW't.2.2 x hy
        exact (Finset.mem_sdiff.1 hy').2 (List.mem_toFinset.2 hx')
      have hfin_sub : ∀ e ∈ trailEdges final, e ∈ E := by
        intro e he
        have he' := hfin_perm.mem_iff.1 he
        rw [hspliced_te, List.mem_append] at he'
        rcases he' with h1 | h2
        · exact htrail.2.2 e (hrot_perm.mem_iff.1 h1)
        · exact (Finset.mem_sdiff.1 (hW't.2.2 e h2)).1
      have hle := hmax final ⟨hfin_ne, hfin_nd, hfin_sub⟩ (by omega) hfin_head? hfin_last?
      have hlen_fin : (trailEdges final).length = (trailEdges vs).length + (trailEdges W').length := by
        rw [hfin_perm.length_eq, hspliced_te, List.length_append, hrot_perm.length_eq]
      have hW'_pos : 1 ≤ (trailEdges W').length := by
        rw [trailEdges_length]; omega
      omega
  exact ⟨vs, htrail, hlen2, hhead?, hlast?, hcov⟩

/-- Connected edge-component containing vertex `u`. -/
noncomputable def edgeComp [DecidableEq V] (E : Finset (Sym2 V)) (u : V) : Finset (Sym2 V) := by
  classical
  exact E.filter (fun e => ∀ v ∈ e, (toGraph E).Reachable u v)

/-- Set of non-empty connected edge-components of `E`. -/
noncomputable def edgeComps [Fintype V] [DecidableEq V] (E : Finset (Sym2 V)) : Finset (Finset (Sym2 V)) := by
  classical
  exact (Finset.univ.image (edgeComp E)).filter Finset.Nonempty

lemma mem_edgeComp_iff [DecidableEq V] {E : Finset (Sym2 V)} {u : V} {e : Sym2 V} :
    e ∈ edgeComp E u ↔ e ∈ E ∧ ∀ v ∈ e, (toGraph E).Reachable u v := by
  classical
  simp [edgeComp]

lemma edgeComp_subset [DecidableEq V] (E : Finset (Sym2 V)) (u : V) : edgeComp E u ⊆ E := by
  intro e he; exact (mem_edgeComp_iff.1 he).1

lemma edgeComp_eq_of_reachable [DecidableEq V] {E : Finset (Sym2 V)} {u v : V}
    (h : (toGraph E).Reachable u v) : edgeComp E u = edgeComp E v := by
  ext e
  simp only [mem_edgeComp_iff]
  exact ⟨fun ⟨he, hr⟩ => ⟨he, fun w hw => h.symm.trans (hr w hw)⟩,
         fun ⟨he, hr⟩ => ⟨he, fun w hw => h.trans (hr w hw)⟩⟩

lemma disjoint_edgeComp_of_not_reachable [DecidableEq V] {E : Finset (Sym2 V)} {u v : V}
    (h : ¬ (toGraph E).Reachable u v) : Disjoint (edgeComp E u) (edgeComp E v) := by
  rw [Finset.disjoint_left]
  intro e hu hv
  induction e using Sym2.ind with
  | _ a b =>
    have ha1 := (mem_edgeComp_iff.1 hu).2 a (Sym2.mem_mk_left _ _)
    have ha2 := (mem_edgeComp_iff.1 hv).2 a (Sym2.mem_mk_left _ _)
    exact h (ha1.trans ha2.symm)

lemma mem_edgeComp_self [DecidableEq V] {E : Finset (Sym2 V)} {e : Sym2 V}
    (he : e ∈ E) {u : V} (hu : u ∈ e) : e ∈ edgeComp E u := by
  rw [mem_edgeComp_iff]
  refine ⟨he, fun v hv => ?_⟩
  by_cases huv : u = v
  · subst huv; exact Reachable.refl u
  · induction e using Sym2.ind with
    | _ a b =>
      simp only [Sym2.mem_iff] at hu hv
      have hadj : (toGraph E).Adj u v := by
        refine ⟨huv, ?_⟩
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
        · exact False.elim (huv rfl)
        · exact he
        · rwa [Sym2.eq_swap]
        · exact False.elim (huv rfl)
      exact hadj.reachable

lemma edgeComp_inc_eq [DecidableEq V] {E : Finset (Sym2 V)} {u w : V}
    (hr : (toGraph E).Reachable u w) : inc (edgeComp E u) w = inc E w := by
  ext e
  simp only [mem_inc_iff, mem_edgeComp_iff]
  constructor
  · intro ⟨⟨he, _⟩, hw⟩; exact ⟨he, hw⟩
  · intro ⟨he, hw⟩
    have hm := (mem_edgeComp_iff.1 (mem_edgeComp_self he hw)).2
    exact ⟨⟨he, fun v hv => hr.trans (hm v hv)⟩, hw⟩

lemma edgeComp_deg_eq_or_zero [DecidableEq V] (E : Finset (Sym2 V)) (u w : V) :
    ((toGraph E).Reachable u w ∧ deg (edgeComp E u) w = deg E w) ∨
    (¬ (toGraph E).Reachable u w ∧ deg (edgeComp E u) w = 0) := by
  by_cases hr : (toGraph E).Reachable u w
  · left; exact ⟨hr, by simp [deg, edgeComp_inc_eq hr]⟩
  · right
    refine ⟨hr, ?_⟩
    rw [deg, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro e he
    rw [mem_inc_iff, mem_edgeComp_iff] at he
    exact hr (he.1.2 w he.2)

lemma edgeComp_connected [DecidableEq V] (E : Finset (Sym2 V)) (r : V) :
    ∀ u v, 0 < deg (edgeComp E r) u → 0 < deg (edgeComp E r) v →
      (toGraph (edgeComp E r)).Reachable u v := by
  intro u v hu hv
  have hru : (toGraph E).Reachable r u := by
    obtain ⟨e, he⟩ := Finset.card_pos.1 hu
    exact (mem_edgeComp_iff.1 (mem_inc_iff.1 he).1).2 u (mem_inc_iff.1 he).2
  have hrv : (toGraph E).Reachable r v := by
    obtain ⟨e, he⟩ := Finset.card_pos.1 hv
    exact (mem_edgeComp_iff.1 (mem_inc_iff.1 he).1).2 v (mem_inc_iff.1 he).2
  obtain ⟨walk⟩ := hru.symm.trans hrv
  have lift : ∀ {a b : V}, (toGraph E).Walk a b → (toGraph E).Reachable r a →
      (toGraph (edgeComp E r)).Reachable a b := by
    intro a b p
    induction p with
    | nil => intro _; exact Reachable.refl _
    | @cons x y z hxy _ ih =>
      intro hrx
      have hry : (toGraph E).Reachable r y := hrx.trans hxy.reachable
      have hmem : s(x, y) ∈ edgeComp E r := by
        rw [mem_edgeComp_iff]
        refine ⟨hxy.2, fun w hw => ?_⟩
        simp only [Sym2.mem_iff] at hw
        rcases hw with rfl | rfl <;> assumption
      have hadj' : (toGraph (edgeComp E r)).Adj x y := ⟨hxy.1, hmem⟩
      exact hadj'.reachable.trans (ih hry)
  exact lift walk hru

lemma edgeComps_pairwiseDisjoint [Fintype V] [DecidableEq V] (E : Finset (Sym2 V)) :
    (edgeComps E : Set (Finset (Sym2 V))).PairwiseDisjoint id := by
  classical
  intro C₁ hC₁ C₂ hC₂ hne
  simp only [Finset.mem_coe, edgeComps, Finset.mem_filter, Finset.mem_image,
    Finset.mem_univ, true_and] at hC₁ hC₂
  obtain ⟨⟨u₁, rfl⟩, _⟩ := hC₁
  obtain ⟨⟨u₂, rfl⟩, _⟩ := hC₂
  by_cases hr : (toGraph E).Reachable u₁ u₂
  · exact False.elim (hne (edgeComp_eq_of_reachable hr))
  · exact disjoint_edgeComp_of_not_reachable hr

lemma edgeComps_biUnion [Fintype V] [DecidableEq V] (E : Finset (Sym2 V)) :
    (edgeComps E).biUnion id = E := by
  classical
  ext e
  simp only [Finset.mem_biUnion, id_eq, edgeComps, Finset.mem_filter, Finset.mem_image,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨C, ⟨⟨u, rfl⟩, _⟩, he⟩
    exact edgeComp_subset E u he
  · intro he
    induction e using Sym2.ind with
    | _ a b =>
      have hm : s(a, b) ∈ edgeComp E a := mem_edgeComp_self he (Sym2.mem_mk_left _ _)
      exact ⟨edgeComp E a, ⟨⟨a, rfl⟩, ⟨s(a, b), hm⟩⟩, hm⟩

/-- Split a list of `Option V` at `none` delimiters into maximal contiguous runs of `some _`
unwrapped to `List V`. -/
def splitAtNone : List (Option V) → List (List V)
  | [] => []
  | none :: rest => splitAtNone rest
  | some u :: rest =>
    match rest with
    | [] => [[u]]
    | none :: tl => [u] :: splitAtNone tl
    | some v :: tl =>
      match splitAtNone (some v :: tl) with
      | [] => [[u]]
      | hd :: runs => (u :: hd) :: runs

lemma splitAtNone_nonempty_runs (xs : List (Option V)) :
    ∀ r ∈ splitAtNone xs, r ≠ [] := by
  induction xs with
  | nil => simp [splitAtNone]
  | cons a rest ih =>
    cases a with
    | none => simpa [splitAtNone] using ih
    | some u =>
      cases rest with
      | nil => simp [splitAtNone]
      | cons b tl =>
        cases b with
        | none =>
          intro r hr
          simp only [splitAtNone, List.mem_cons] at hr
          rcases hr with rfl | hr
          · simp
          · exact ih r (by simpa [splitAtNone] using hr)
        | some v =>
          intro r hr
          simp only [splitAtNone] at hr
          split at hr
          · simp only [List.mem_singleton] at hr; rw [hr]; simp
          · rename_i hd runs heq
            simp only [List.mem_cons] at hr
            rcases hr with rfl | hr
            · simp
            · exact ih r (by rw [heq]; exact List.mem_cons_of_mem _ hr)

lemma splitAtNone_head_cons (u : V) (rest : List (Option V)) :
    ∃ r runs, splitAtNone (some u :: rest) = (u :: r) :: runs := by
  cases rest with
  | nil => exact ⟨[], [], rfl⟩
  | cons b tl =>
    cases b with
    | none => exact ⟨[], splitAtNone tl, rfl⟩
    | some v =>
      obtain ⟨r, runs, h⟩ := splitAtNone_head_cons v tl
      exact ⟨v :: r, runs, by simp [splitAtNone, h]⟩

/-- Every real edge `s(some a, some b)` in `trailEdges xs` appears in the flattened
`trailEdges` of `splitAtNone xs`. -/
lemma splitAtNone_real_edges [DecidableEq V] (xs : List (Option V)) :
    (splitAtNone xs).flatMap (fun r => (trailEdges r).map (Sym2.map some)) =
      (trailEdges xs).filter (fun e => none ∉ e) := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    cases a with
    | none =>
      cases rest with
      | nil => simp [splitAtNone, trailEdges]
      | cons b tl =>
        simp only [splitAtNone, trailEdges_cons_cons, List.filter_cons]
        have hnone : none ∈ s((none : Option V), b) := Sym2.mem_mk_left _ _
        simp [hnone, ih]
    | some u =>
      cases rest with
      | nil => simp [splitAtNone, trailEdges]
      | cons b tl =>
        cases b with
        | none =>
          simp only [splitAtNone, List.flatMap_cons, trailEdges_singleton, List.map_nil,
            List.nil_append, trailEdges_cons_cons, List.filter_cons]
          have hnone : none ∈ s(some u, (none : Option V)) := Sym2.mem_mk_right _ _
          simp only [hnone]
          simpa [splitAtNone] using ih
        | some v =>
          obtain ⟨r, runs, hsplit⟩ := splitAtNone_head_cons v tl
          have h1 : splitAtNone (some u :: some v :: tl) = (u :: v :: r) :: runs := by
            simp [splitAtNone, hsplit]
          rw [h1]
          simp only [List.flatMap_cons, trailEdges_cons_cons, List.map_cons, List.cons_append,
            List.filter_cons]
          have hnone : none ∉ s(some u, some v) := by simp
          simp only [hnone, not_false_eq_true, decide_true, ↓reduceIte]
          congr 1
          rw [← ih, hsplit]
          simp

/-- Endpoint multiset of `splitAtNone xs` when `xs` starts and ends with `none` and has no
adjacent `none`s. -/
lemma splitAtNone_endpoints [DecidableEq V] (xs : List (Option V))
    (hstart : xs.head? = some none)
    (hend : xs.getLast? = some none)
    (hno_nn : ∀ e ∈ trailEdges xs, e ≠ s(none, none)) :
    (splitAtNone xs).flatMap (fun r =>
      match r.head?, r.getLast? with
      | some a, some b => [s((none : Option V), some a), s(none, some b)]
      | _, _ => []) =
    (trailEdges xs).filter (fun e => none ∈ e) := by
  have helper : ∀ (ys : List (Option V)),
      ys.getLast? = some none →
      (∀ e ∈ trailEdges ys, e ≠ s(none, none)) →
      (match ys with
       | some u :: _ => s((none : Option V), some u) ::
           (trailEdges ys).filter (fun e => none ∈ e)
       | _ => (trailEdges ys).filter (fun e => none ∈ e)) =
      (splitAtNone ys).flatMap (fun r =>
        match r.head?, r.getLast? with
        | some a, some b => [s((none : Option V), some a), s(none, some b)]
        | _, _ => []) := by
    intro ys
    induction ys with
    | nil => intro h; simp at h
    | cons a rest ih =>
      intro hlast hnn
      cases a with
      | none =>
        cases rest with
        | nil => simp [splitAtNone, trailEdges]
        | cons b tl =>
          have hlast' : (b :: tl).getLast? = some none := by simpa using hlast
          have hnn' : ∀ e ∈ trailEdges (b :: tl), e ≠ s(none, none) :=
            fun e he => hnn e (List.mem_cons_of_mem _ he)
          have hih := ih hlast' hnn'
          cases b with
          | none =>
            exact False.elim (hnn s(none, none) (by simp [trailEdges]) rfl)
          | some u =>
            simp only [splitAtNone, trailEdges_cons_cons, List.filter_cons]
            have hmem : none ∈ s((none : Option V), some u) := Sym2.mem_mk_left _ _
            simpa [hmem] using hih
      | some u =>
        cases rest with
        | nil => simp at hlast
        | cons b tl =>
          have hlast' : (b :: tl).getLast? = some none := by simpa using hlast
          have hnn' : ∀ e ∈ trailEdges (b :: tl), e ≠ s(none, none) :=
            fun e he => hnn e (List.mem_cons_of_mem _ he)
          have hih := ih hlast' hnn'
          cases b with
          | none =>
            simp only [splitAtNone, List.flatMap_cons, List.head?_cons, List.getLast?_singleton,
              List.cons_append, List.nil_append, trailEdges_cons_cons, List.filter_cons]
            simp only [Sym2.eq_swap]
            congr 2
            simpa [splitAtNone] using hih
          | some v =>
            obtain ⟨r, runs, hsplit⟩ := splitAtNone_head_cons v tl
            have h1 : splitAtNone (some u :: some v :: tl) = (u :: v :: r) :: runs := by
              simp [splitAtNone, hsplit]
            rw [h1]
            simp only [List.flatMap_cons, List.head?_cons, List.getLast?_cons_cons,
              trailEdges_cons_cons, List.filter_cons]
            have hmem : none ∉ s(some u, some v) := by simp
            simp only [hmem, decide_false, Bool.false_eq_true, ↓reduceIte]
            rw [hsplit] at hih
            simp only [List.flatMap_cons, List.head?_cons] at hih
            have hlast_eq : (v :: r).getLast? = some ((v :: r).getLast (List.cons_ne_nil _ _)) :=
              List.getLast?_eq_some_getLast _
            rw [hlast_eq] at hih ⊢
            simp only [List.cons_append, List.nil_append] at hih ⊢
            have htail : (trailEdges (some v :: tl)).filter (fun e => decide (none ∈ e)) =
                s((none : Option V), some ((v :: r).getLast (List.cons_ne_nil _ _))) ::
                  runs.flatMap (fun r => match r.head?, r.getLast? with
                    | some a, some b => [s((none : Option V), some a), s(none, some b)]
                    | _, _ => []) := (List.cons.inj hih).2
            rw [htail]
  have h := helper xs hend hno_nn
  cases xs with
  | nil => simp at hstart
  | cons a rest =>
    simp only [List.head?_cons, Option.some.injEq] at hstart
    subst hstart
    exact h.symm

/-- Open-trail decomposition for a connected non-Eulerian component `C`. -/
lemma exists_open_trails_of_non_euler [Fintype V] [DecidableEq V] (C : Finset (Sym2 V))
    (hloop : Loopless C)
    (hconn : ∀ u v, 0 < deg C u → 0 < deg C v → (toGraph C).Reachable u v)
    (hodd_ex : ∃ w, Odd (deg C w)) :
    ∃ trails : List (List V),
      (∀ t ∈ trails, IsTrailIn C t ∧ 2 ≤ t.length) ∧
      (trails.flatMap trailEdges).Nodup ∧
      (trails.flatMap trailEdges).toFinset = C ∧
      (trails.flatMap (fun t =>
        match t.head?, t.getLast? with
        | some a, some b => [a, b]
        | _, _ => [])).Nodup ∧
      ∀ w : V, w ∈ trails.flatMap (fun t =>
        match t.head?, t.getLast? with
        | some a, some b => [a, b]
        | _, _ => []) ↔ Odd (deg C w) := by
  classical
  let oddVerts : Finset V := Finset.univ.filter (fun v => Odd (deg C v))
  have hodd_ne : oddVerts.Nonempty := by
    obtain ⟨w, hw⟩ := hodd_ex
    exact ⟨w, Finset.mem_filter.2 ⟨Finset.mem_univ w, hw⟩⟩
  have hhand : ∑ v : V, deg C v = 2 * C.card := by
    have hsum_e : ∀ e ∈ C, (Finset.univ.filter (fun v : V => v ∈ e)).card = 2 := by
      intro e he
      induction e using Sym2.ind with
      | _ a b =>
        have hab : a ≠ b := by simpa [Sym2.mk_isDiag_iff] using hloop s(a, b) he
        have hEq : Finset.univ.filter (fun v : V => v ∈ s(a, b)) = {a, b} := by
          ext v; simp [Sym2.mem_iff]
        rw [hEq, Finset.card_pair hab]
    calc ∑ v : V, deg C v
        = ∑ v : V, ∑ e ∈ C, if v ∈ e then 1 else 0 := by
            refine Finset.sum_congr rfl fun v _ => ?_
            rw [deg, inc, Finset.card_filter]
      _ = ∑ e ∈ C, ∑ v : V, if v ∈ e then 1 else 0 := Finset.sum_comm
      _ = ∑ e ∈ C, (Finset.univ.filter (fun v : V => v ∈ e)).card := by
            refine Finset.sum_congr rfl fun e _ => ?_
            rw [Finset.card_filter]
      _ = ∑ _e ∈ C, 2 := Finset.sum_congr rfl hsum_e
      _ = 2 * C.card := by simp [Nat.mul_comm]
  have hodd_even : Even oddVerts.card := by
    have hmod : (∑ v : V, deg C v) % 2 = oddVerts.card % 2 := by
      have h1 : (∑ v : V, deg C v) % 2 = (∑ v : V, deg C v % 2) % 2 := by
        rw [Finset.sum_nat_mod]
      rw [h1]
      have h2 : ∑ v : V, deg C v % 2 = oddVerts.card := by
        calc ∑ v : V, deg C v % 2
            = ∑ v : V, if Odd (deg C v) then 1 else 0 := by
                refine Finset.sum_congr rfl fun v _ => ?_
                by_cases ho : Odd (deg C v)
                · simp [ho, Nat.odd_iff.1 ho]
                · simp [ho, Nat.not_odd_iff_even.1 ho |> Nat.even_iff.1]
          _ = oddVerts.card := by rw [← Finset.card_filter]
      rw [h2]
    rw [Nat.even_iff, ← hmod, hhand]
    omega
  let realEdges : Finset (Sym2 (Option V)) := C.image (Sym2.map some)
  let dummyEdges : Finset (Sym2 (Option V)) := oddVerts.image (fun u => s((none : Option V), some u))
  let E_aug : Finset (Sym2 (Option V)) := realEdges ∪ dummyEdges
  have hdisj_rd : Disjoint realEdges dummyEdges := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    obtain ⟨e', _, rfl⟩ := Finset.mem_image.1 h1
    obtain ⟨u, _, heq⟩ := Finset.mem_image.1 h2
    have hnone : (none : Option V) ∈ Sym2.map some e' := by rw [← heq]; simp
    rw [Sym2.mem_map] at hnone
    obtain ⟨x, _, hx⟩ := hnone
    cases hx
  have hloop_aug : Loopless E_aug := by
    intro e he
    rcases Finset.mem_union.1 he with h1 | h2
    · obtain ⟨e', he', rfl⟩ := Finset.mem_image.1 h1
      induction e' using Sym2.ind with
      | _ a b =>
        have hab : a ≠ b := by simpa [Sym2.mk_isDiag_iff] using hloop s(a, b) he'
        simp [Sym2.mk_isDiag_iff, hab]
    · obtain ⟨u, _, rfl⟩ := Finset.mem_image.1 h2
      simp [Sym2.mk_isDiag_iff]
  have hdeg_none : deg E_aug none = oddVerts.card := by
    have hinc_n : inc E_aug none = dummyEdges := by
      ext e
      simp only [mem_inc_iff, E_aug, Finset.mem_union]
      constructor
      · rintro ⟨h1 | h2, hne⟩
        · obtain ⟨e', _, rfl⟩ := Finset.mem_image.1 h1
          rw [Sym2.mem_map] at hne
          obtain ⟨x, _, hx⟩ := hne
          cases hx
        · exact h2
      · intro h2
        obtain ⟨u, _, rfl⟩ := Finset.mem_image.1 h2
        exact ⟨Or.inr h2, Sym2.mem_mk_left _ _⟩
    rw [deg, hinc_n, Finset.card_image_of_injective]
    intro a b hab
    simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at hab
    rcases hab with ⟨_, h⟩ | ⟨h, _⟩
    · exact Option.some.inj h
    · cases h
  have hdeg_some : ∀ u : V, deg E_aug (some u) = deg C u + (if u ∈ oddVerts then 1 else 0) := by
    intro u
    rw [deg_union hdisj_rd (some u)]
    have h1 : deg realEdges (some u) = deg C u := by
      have himg : inc realEdges (some u) = (inc C u).image (Sym2.map some) := by
        ext e
        simp only [mem_inc_iff, realEdges, Finset.mem_image]
        constructor
        · rintro ⟨⟨e', he', rfl⟩, hu⟩
          rw [Sym2.mem_map] at hu
          obtain ⟨x, hx, hxu⟩ := hu
          cases Option.some.inj hxu
          exact ⟨e', ⟨he', hx⟩, rfl⟩
        · rintro ⟨e', ⟨he', hu⟩, rfl⟩
          exact ⟨⟨e', he', rfl⟩, Sym2.mem_map.2 ⟨u, hu, rfl⟩⟩
      rw [deg, himg, Finset.card_image_of_injective _ (Sym2.map.injective (Option.some_injective V)), deg]
    have h2 : deg dummyEdges (some u) = if u ∈ oddVerts then 1 else 0 := by
      split_ifs with hu
      · have heq : inc dummyEdges (some u) = {s(none, some u)} := by
          ext e
          simp only [mem_inc_iff, dummyEdges, Finset.mem_image, Finset.mem_singleton]
          constructor
          · rintro ⟨⟨w, _, rfl⟩, hmem⟩
            simp only [Sym2.mem_iff, Option.some.injEq] at hmem
            rcases hmem with h | rfl
            · cases h
            · rfl
          · rintro rfl
            exact ⟨⟨u, hu, rfl⟩, Sym2.mem_mk_right _ _⟩
        rw [deg, heq, Finset.card_singleton]
      · rw [deg, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro e he
        rw [mem_inc_iff] at he
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 he.1
        have hmem := he.2
        simp only [Sym2.mem_iff, Option.some.injEq] at hmem
        rcases hmem with h | rfl
        · cases h
        · exact hu hw
    rw [h1, h2]
  have heven_aug : ∀ x : Option V, Even (deg E_aug x) := by
    intro x
    cases x with
    | none => rw [hdeg_none]; exact hodd_even
    | some u =>
      rw [hdeg_some u]
      by_cases hu : u ∈ oddVerts
      · simp only [hu, ite_true]
        obtain ⟨k, hk⟩ := (Finset.mem_filter.1 hu).2
        exact ⟨k + 1, by omega⟩
      · simp only [hu, ite_false, Nat.add_zero]
        have hnot : ¬ Odd (deg C u) := fun h => hu (Finset.mem_filter.2 ⟨Finset.mem_univ u, h⟩)
        exact Nat.not_odd_iff_even.1 hnot
  have hconn_aug : ∀ x y : Option V, 0 < deg E_aug x → 0 < deg E_aug y →
      (toGraph E_aug).Reachable x y := by
    have lift_reach : ∀ a b : V, (toGraph C).Reachable a b →
        (toGraph E_aug).Reachable (some a) (some b) := by
      intro a b hr
      obtain ⟨p⟩ := hr
      induction p with
      | nil => exact Reachable.refl _
      | @cons x y z hxy _ ih =>
        have hadj : (toGraph E_aug).Adj (some x) (some y) := by
          refine ⟨fun h => hxy.1 (Option.some.inj h), Finset.mem_union_left _ ?_⟩
          exact Finset.mem_image.2 ⟨s(x, y), hxy.2, rfl⟩
        exact hadj.reachable.trans ih
    obtain ⟨w₀, hw₀⟩ := hodd_ne
    have hw₀_odd : Odd (deg C w₀) := (Finset.mem_filter.1 hw₀).2
    have hw₀_pos : 0 < deg C w₀ := by obtain ⟨k, hk⟩ := hw₀_odd; omega
    have hnone_w₀ : (toGraph E_aug).Reachable none (some w₀) := by
      have hadj : (toGraph E_aug).Adj none (some w₀) :=
        ⟨by simp, Finset.mem_union_right _ (Finset.mem_image.2 ⟨w₀, hw₀, rfl⟩)⟩
      exact hadj.reachable
    have to_none : ∀ x : Option V, 0 < deg E_aug x → (toGraph E_aug).Reachable none x := by
      intro x hx
      cases x with
      | none => exact Reachable.refl none
      | some u =>
        have hu_pos : 0 < deg C u := by
          rw [hdeg_some u] at hx
          by_cases hu : u ∈ oddVerts
          · obtain ⟨k, hk⟩ := (Finset.mem_filter.1 hu).2; omega
          · simp [hu] at hx; exact hx
        exact hnone_w₀.trans (lift_reach w₀ u (hconn w₀ u hw₀_pos hu_pos))
    intro x y hx hy
    exact (to_none x hx).symm.trans (to_none y hy)
  have hnone_pos : 0 < deg E_aug none := by
    rw [hdeg_none]; exact Finset.card_pos.2 hodd_ne
  obtain ⟨W, hWt, hWlen, hWhead?, hWlast?, hWcov⟩ :=
    exists_euler_closed_trail E_aug hloop_aug heven_aug hconn_aug none hnone_pos
  let trails := splitAtNone W
  have hW_real := splitAtNone_real_edges W
  have hW_ep := splitAtNone_endpoints W hWhead? hWlast?
    (fun e he hEq => hloop_aug e (hWt.2.2 e he) (by rw [hEq]; simp))
  have hmap_eq : trails.flatMap (fun r => (trailEdges r).map (Sym2.map some)) =
      (trails.flatMap trailEdges).map (Sym2.map some) := by
    rw [List.map_flatMap]
  have hreal_nodup : (trails.flatMap trailEdges).Nodup := by
    have h1 : ((trails.flatMap trailEdges).map (Sym2.map some)).Nodup := by
      rw [← hmap_eq, hW_real]
      exact hWt.2.1.filter _
    exact h1.of_map _
  have hreal_toFinset : (trails.flatMap trailEdges).toFinset = C := by
    have hinj := Sym2.map.injective (Option.some_injective (α := V))
    ext e
    constructor
    · intro he
      have hm : Sym2.map some e ∈ (trailEdges W).filter (fun x => none ∉ x) := by
        rw [← hW_real, hmap_eq]
        exact List.mem_map.2 ⟨e, List.mem_toFinset.1 he, rfl⟩
      have hmW : Sym2.map some e ∈ E_aug := hWt.2.2 _ (List.mem_of_mem_filter hm)
      rcases Finset.mem_union.1 hmW with h1 | h2
      · obtain ⟨e', he', heq⟩ := Finset.mem_image.1 h1
        rwa [← hinj heq]
      · obtain ⟨u, _, heq⟩ := Finset.mem_image.1 h2
        have hnone : (none : Option V) ∈ Sym2.map some e := by rw [← heq]; simp
        rw [Sym2.mem_map] at hnone
        obtain ⟨x, _, hx⟩ := hnone
        cases hx
    · intro he
      have hmW : Sym2.map some e ∈ trailEdges W := by
        rw [← List.mem_toFinset, hWcov]
        exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨e, he, rfl⟩)
      have hnone : (none : Option V) ∉ Sym2.map some e := by
        intro hn; rw [Sym2.mem_map] at hn; obtain ⟨x, _, hx⟩ := hn; cases hx
      have hmf : Sym2.map some e ∈ (trailEdges W).filter (fun x => none ∉ x) :=
        List.mem_filter.2 ⟨hmW, by simp [hnone]⟩
      rw [← hW_real, hmap_eq, List.mem_map] at hmf
      obtain ⟨e', he', heq⟩ := hmf
      rw [← hinj heq]
      exact List.mem_toFinset.2 he'
  let epList := trails.flatMap (fun t =>
    match t.head?, t.getLast? with
    | some a, some b => [a, b]
    | _, _ => [])
  have hep_map : epList.map (fun u => s((none : Option V), some u)) =
      (trailEdges W).filter (fun e => none ∈ e) := by
    rw [← hW_ep]
    simp only [epList, List.map_flatMap]
    congr 1
    funext r
    cases r.head? <;> cases r.getLast? <;> rfl
  have hep_nodup : epList.Nodup := by
    have h1 : (epList.map (fun u => s((none : Option V), some u))).Nodup := by
      rw [hep_map]
      exact hWt.2.1.filter _
    exact h1.of_map _
  have hep_mem : ∀ w : V, w ∈ epList ↔ Odd (deg C w) := by
    intro w
    have hinj : Function.Injective (fun u : V => s((none : Option V), some u)) := by
      intro a b hab
      simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at hab
      rcases hab with ⟨_, h⟩ | ⟨h, _⟩
      · exact Option.some.inj h
      · cases h
    rw [← List.mem_map_of_injective hinj, hep_map, List.mem_filter]
    simp only [decide_eq_true_eq]
    constructor
    · rintro ⟨hm, _⟩
      have hma : s((none : Option V), some w) ∈ E_aug := hWt.2.2 _ hm
      rcases Finset.mem_union.1 hma with h1 | h2
      · obtain ⟨e', _, heq⟩ := Finset.mem_image.1 h1
        have hnone : (none : Option V) ∈ Sym2.map some e' := by rw [heq]; simp
        rw [Sym2.mem_map] at hnone
        obtain ⟨x, _, hx⟩ := hnone
        cases hx
      · obtain ⟨u, hu, heq⟩ := Finset.mem_image.1 h2
        rw [← hinj heq]
        exact (Finset.mem_filter.1 hu).2
    · intro hodd
      refine ⟨?_, Sym2.mem_mk_left _ _⟩
      rw [← List.mem_toFinset, hWcov]
      exact Finset.mem_union_right _
        (Finset.mem_image.2 ⟨w, Finset.mem_filter.2 ⟨Finset.mem_univ w, hodd⟩, rfl⟩)
  have ht_spec : ∀ t ∈ trails, IsTrailIn C t ∧ 2 ≤ t.length := by
    intro t ht
    have ht_ne : t ≠ [] := splitAtNone_nonempty_runs W t ht
    have ht_len2 : 2 ≤ t.length := by
      by_contra hlt
      cases t with
      | nil => exact ht_ne rfl
      | cons a rest =>
        cases rest with
        | nil =>
          have hsub : [a, a].Sublist epList := by
            obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem ht
            have heq : epList =
                (l₁.flatMap (fun r => match r.head?, r.getLast? with
                  | some x, some y => [x, y] | _, _ => [])) ++
                [a, a] ++
                (l₂.flatMap (fun r => match r.head?, r.getLast? with
                  | some x, some y => [x, y] | _, _ => [])) := by
              simp [epList, hl]
            rw [heq]
            exact (List.sublist_append_right _ _).trans (List.sublist_append_left _ _)
          have hnd2 := hep_nodup.sublist hsub
          simp at hnd2
        | cons b tl => simp at hlt
    have ht_nd : (trailEdges t).Nodup := by
      obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem ht
      have hsub : (trailEdges t).Sublist (trails.flatMap trailEdges) := by
        rw [hl, List.flatMap_append, List.flatMap_cons]
        exact (List.sublist_append_left _ _).trans (List.sublist_append_right _ _)
      exact hreal_nodup.sublist hsub
    have ht_sub : ∀ e ∈ trailEdges t, e ∈ C := by
      intro e he
      rw [← hreal_toFinset, List.mem_toFinset]
      exact List.mem_flatMap.2 ⟨t, ht, he⟩
    exact ⟨⟨ht_ne, ht_nd, ht_sub⟩, ht_len2⟩
  exact ⟨trails, ht_spec, hreal_nodup, hreal_toFinset, hep_nodup, hep_mem⟩

end Trails

section BipartiteLabeling

variable {V : Type*}

/-- Edge set `H` is bipartite between disjoint vertex sets `A` and `B`. -/
def IsBipartite [DecidableEq V] (A B : Finset V) (H : Finset (Sym2 V)) : Prop :=
  Disjoint A B ∧ ∀ e ∈ H, ∃ a ∈ A, ∃ b ∈ B, e = s(a, b)

lemma IsBipartite.loopless [DecidableEq V] {A B : Finset V} {H : Finset (Sym2 V)}
    (hBip : IsBipartite A B H) : Loopless H := by
  intro e he
  obtain ⟨a, ha, b, hb, rfl⟩ := hBip.2 e he
  have hne : a ≠ b := fun h => Finset.disjoint_left.1 hBip.1 ha (h ▸ hb)
  simpa [Sym2.mk_isDiag_iff] using hne

lemma IsBipartite.subset [DecidableEq V] {A B : Finset V} {H₁ H₂ : Finset (Sym2 V)}
    (hBip : IsBipartite A B H₂) (hsub : H₁ ⊆ H₂) : IsBipartite A B H₁ :=
  ⟨hBip.1, fun e he => hBip.2 e (hsub he)⟩

/-- Along a trail in a bipartite edge set `H` between `A` and `B`, vertex membership alternates
between `A` and `B`. -/
lemma bipartite_trail_getElem [DecidableEq V] {A B : Finset V} {H : Finset (Sym2 V)}
    (hBip : IsBipartite A B H) (vs : List V)
    (hsub : ∀ e ∈ trailEdges vs, e ∈ H)
    (hlen : 2 ≤ vs.length) :
    (∀ i (hi : i < vs.length),
      (vs[0] ∈ A → (i % 2 = 0 → vs[i] ∈ A) ∧ (i % 2 = 1 → vs[i] ∈ B)) ∧
      (vs[0] ∈ B → (i % 2 = 0 → vs[i] ∈ B) ∧ (i % 2 = 1 → vs[i] ∈ A))) ∧
    (vs[0] ∈ A ∨ vs[0] ∈ B) := by
  have hstep : ∀ i (hi : i + 1 < vs.length),
      (vs[i] ∈ A ∧ vs[i + 1] ∈ B) ∨ (vs[i] ∈ B ∧ vs[i + 1] ∈ A) := by
    have aux : ∀ (l : List V), (∀ e ∈ trailEdges l, e ∈ H) →
        ∀ i (hi : i + 1 < l.length),
          (l[i] ∈ A ∧ l[i + 1] ∈ B) ∨ (l[i] ∈ B ∧ l[i + 1] ∈ A) := by
      intro l
      induction l with
      | nil => intro _ i hi; simp at hi
      | cons x rest ih =>
        intro hl i hi
        cases rest with
        | nil => simp at hi
        | cons y tl =>
          cases i with
          | zero =>
            have hxy : s(x, y) ∈ H := hl s(x, y) (by simp [trailEdges])
            obtain ⟨a, ha, b, hb, heq⟩ := hBip.2 s(x, y) hxy
            simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
            rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact Or.inl ⟨ha, hb⟩
            · exact Or.inr ⟨hb, ha⟩
          | succ j =>
            have hl' : ∀ e ∈ trailEdges (y :: tl), e ∈ H :=
              fun e he => hl e (List.mem_cons_of_mem _ he)
            exact ih hl' j (by simpa using hi)
    exact aux vs hsub
  have h0_mem : vs[0] ∈ A ∨ vs[0] ∈ B := by
    rcases hstep 0 (by omega) with ⟨hA, _⟩ | ⟨hB, _⟩
    · exact Or.inl hA
    · exact Or.inr hB
  refine ⟨?_, h0_mem⟩
  intro i hi
  induction i with
  | zero =>
    exact ⟨fun hA => ⟨fun _ => hA, fun h => by omega⟩,
           fun hB => ⟨fun _ => hB, fun h => by omega⟩⟩
  | succ j ih =>
    have ⟨ihA, ihB⟩ := ih (by omega)
    have hs := hstep j hi
    refine ⟨fun h0A => ⟨fun hev => ?_, fun hodd => ?_⟩,
            fun h0B => ⟨fun hev => ?_, fun hodd => ?_⟩⟩
    · have hjB : vs[j] ∈ B := (ihA h0A).2 (by omega)
      rcases hs with ⟨hjA, _⟩ | ⟨_, hnextA⟩
      · exact False.elim (Finset.disjoint_left.1 hBip.1 hjA hjB)
      · exact hnextA
    · have hjA : vs[j] ∈ A := (ihA h0A).1 (by omega)
      rcases hs with ⟨_, hnextB⟩ | ⟨hjB, _⟩
      · exact hnextB
      · exact False.elim (Finset.disjoint_left.1 hBip.1 hjA hjB)
    · have hjA : vs[j] ∈ A := (ihB h0B).2 (by omega)
      rcases hs with ⟨_, hnextB⟩ | ⟨hjB, _⟩
      · exact hnextB
      · exact False.elim (Finset.disjoint_left.1 hBip.1 hjA hjB)
    · have hjB : vs[j] ∈ B := (ihB h0B).1 (by omega)
      rcases hs with ⟨hjA, _⟩ | ⟨_, hnextA⟩
      · exact False.elim (Finset.disjoint_left.1 hBip.1 hjA hjB)
      · exact hnextA

/-- Every closed trail in a bipartite graph has even edge-length. -/
lemma bipartite_closed_trail_even_length [DecidableEq V] {A B : Finset V} {H : Finset (Sym2 V)}
    (hBip : IsBipartite A B H) (vs : List V)
    (hsub : ∀ e ∈ trailEdges vs, e ∈ H) (hlen : 2 ≤ vs.length)
    (hclosed : vs.head? = vs.getLast?) :
    Even (trailEdges vs).length := by
  have ⟨hget, h0⟩ := bipartite_trail_getElem hBip vs hsub hlen
  have hne : vs ≠ [] := by intro h; rw [h] at hlen; simp at hlen
  have hhead_eq : vs.head hne = vs[0] := by
    cases vs with | nil => exact False.elim (hne rfl) | cons _ _ => rfl
  have hlast_eq : vs.getLast hne = vs[vs.length - 1]'(by omega) := List.getLast_eq_getElem hne
  have heq : vs[0] = vs[vs.length - 1]'(by omega) := by
    rw [← hhead_eq, ← hlast_eq]
    rw [List.head?_eq_some_head hne, List.getLast?_eq_some_getLast hne] at hclosed
    exact Option.some.inj hclosed
  rw [trailEdges_length, Nat.even_iff]
  by_contra hodd
  have hmod : (vs.length - 1) % 2 = 1 := by omega
  rcases h0 with h0A | h0B
  · have hlastB : vs[vs.length - 1] ∈ B := ((hget (vs.length - 1) (by omega)).1 h0A).2 hmod
    rw [← heq] at hlastB
    exact Finset.disjoint_left.1 hBip.1 h0A hlastB
  · have hlastA : vs[vs.length - 1] ∈ A := ((hget (vs.length - 1) (by omega)).2 h0B).2 hmod
    rw [← heq] at hlastA
    exact Finset.disjoint_left.1 hBip.1 hlastA h0B

/-- Number of internal visits to vertex `w` along trail `vs`. -/
def internalCount [DecidableEq V] : List V → V → ℕ
  | _ :: v :: c :: rest, w =>
    (if w = v then 1 else 0) + internalCount (v :: c :: rest) w
  | _, _ => 0

lemma internalSum_const_eq [DecidableEq V] (vs : List V) (w : V) :
    internalSum (fun _ => 1) vs w = 2 * internalCount vs w := by
  induction vs with
  | nil => rfl
  | cons a rest ih =>
    cases rest with
    | nil => rfl
    | cons b tl =>
      cases tl with
      | nil => rfl
      | cons c tl' =>
        simp only [internalSum, internalCount, ih]
        split_ifs <;> omega

lemma deg_trailEdges_eq [DecidableEq V] (vs : List V) (w : V)
    (hlen : 2 ≤ vs.length) (hnodup : (trailEdges vs).Nodup)
    (hloop : ∀ e ∈ trailEdges vs, ¬ e.IsDiag) :
    deg (trailEdges vs).toFinset w =
      (if w = vs.head (by intro h; rw [h] at hlen; simp at hlen) then 1 else 0) +
      (if w = vs.getLast (by intro h; rw [h] at hlen; simp at hlen) then 1 else 0) +
      2 * internalCount vs w := by
  have hdeg : deg (trailEdges vs).toFinset w = sumOf (fun _ => 1) (trailEdges vs).toFinset w := by
    simp [deg, sumOf]
  rw [hdeg, sumOf_trailEdges_eq vs (fun _ => 1) w hnodup]
  have aux : ∀ (l : List V) (f g : ℕ → ℕ),
      (∀ i < (trailEdges l).length, f i = g i) → trailSum f l w = trailSum g l w := by
    intro l
    induction l with
    | nil => intros; rfl
    | cons a rest ih =>
      intro f g hfg
      cases rest with
      | nil => rfl
      | cons b tl =>
        simp only [trailSum]
        rw [hfg 0 (by simp [trailEdges])]
        congr 1
        exact ih _ _ (fun i hi => hfg (i + 1) (by simpa [trailEdges] using Nat.succ_lt_succ hi))
  rw [aux vs _ (fun _ => 1) (fun i hi => by simp [hi]),
    trailSum_eq (fun _ => 1) vs w hlen hloop, internalSum_const_eq]

lemma internalSum_ge_of_forall [DecidableEq V] (val : ℕ → ℕ) (vs : List V) (w : V) (c : ℕ)
    (h : ∀ j (h2 : j + 2 < vs.length), vs[j + 1]'(by omega) = w → c ≤ val j + val (j + 1)) :
    internalCount vs w * c ≤ internalSum val vs w := by
  induction vs generalizing val with
  | nil => simp [internalCount, internalSum]
  | cons a rest ih =>
    cases rest with
    | nil => simp [internalCount, internalSum]
    | cons b tl =>
      cases tl with
      | nil => simp [internalCount, internalSum]
      | cons c₀ tl' =>
        simp only [internalCount, internalSum]
        have hih := ih (fun i => val (i + 1)) (fun j hj hEq =>
          h (j + 1) (by simpa using Nat.succ_lt_succ hj) (by simpa using hEq))
        by_cases hwb : w = b
        · subst hwb
          simp only [↓reduceIte]
          have h0 : c ≤ val 0 + val 1 := h 0 (by simp) (by simp)
          have hmul : (1 + internalCount (w :: c₀ :: tl') w) * c =
              c + internalCount (w :: c₀ :: tl') w * c := by ring
          rw [hmul]
          omega
        · simp only [hwb, ↓reduceIte, Nat.zero_add]
          exact hih

lemma internalSum_le_of_forall [DecidableEq V] (val : ℕ → ℕ) (vs : List V) (w : V) (c : ℕ)
    (h : ∀ j (h2 : j + 2 < vs.length), vs[j + 1]'(by omega) = w → val j + val (j + 1) ≤ c) :
    internalSum val vs w ≤ internalCount vs w * c := by
  induction vs generalizing val with
  | nil => simp [internalCount, internalSum]
  | cons a rest ih =>
    cases rest with
    | nil => simp [internalCount, internalSum]
    | cons b tl =>
      cases tl with
      | nil => simp [internalCount, internalSum]
      | cons c₀ tl' =>
        simp only [internalCount, internalSum]
        have hih := ih (fun i => val (i + 1)) (fun j hj hEq =>
          h (j + 1) (by simpa using Nat.succ_lt_succ hj) (by simpa using hEq))
        by_cases hwb : w = b
        · subst hwb
          simp only [↓reduceIte]
          have h0 : val 0 + val 1 ≤ c := h 0 (by simp) (by simp)
          have hmul : (1 + internalCount (w :: c₀ :: tl') w) * c =
              c + internalCount (w :: c₀ :: tl') w * c := by ring
          rw [hmul]
          omega
        · simp only [hwb, ↓reduceIte, Nat.zero_add]
          exact hih

/-- Alternating edge-label assignment from `[lo, hi]`. -/
def altVal (lo hi : ℕ) (startHi : Bool) (i : ℕ) : ℕ :=
  if startHi then
    if i % 2 = 0 then hi - i / 2 else lo + i / 2
  else
    if i % 2 = 0 then lo + i / 2 else hi - i / 2

def loUsed (L : ℕ) (startHi : Bool) : ℕ :=
  if startHi then L / 2 else (L + 1) / 2

def hiUsed (L : ℕ) (startHi : Bool) : ℕ :=
  if startHi then (L + 1) / 2 else L / 2

lemma loUsed_add_hiUsed (L : ℕ) (startHi : Bool) :
    loUsed L startHi + hiUsed L startHi = L := by
  cases startHi <;> simp [loUsed, hiUsed] <;> omega

lemma altVal_mem_ends (lo hi L : ℕ) (startHi : Bool) (hlo1 : 1 ≤ lo) (hle : L ≤ hi + 1 - lo)
    (hlo : lo ≤ hi + 1) {i : ℕ} (hi_lt : i < L) :
    (lo ≤ altVal lo hi startHi i ∧ altVal lo hi startHi i < lo + loUsed L startHi) ∨
    (hi - hiUsed L startHi < altVal lo hi startHi i ∧ altVal lo hi startHi i ≤ hi) := by
  cases startHi <;> simp only [altVal, loUsed, hiUsed, Bool.false_eq_true, ↓reduceIte]
  · split_ifs <;> [left; right] <;> omega
  · split_ifs <;> [right; left] <;> omega

lemma altVal_bounds (lo hi L : ℕ) (startHi : Bool) (hlo1 : 1 ≤ lo) (hle : L ≤ hi + 1 - lo)
    (hlo : lo ≤ hi + 1) {i : ℕ} (hi_lt : i < L) :
    lo ≤ altVal lo hi startHi i ∧ altVal lo hi startHi i ≤ hi := by
  rcases altVal_mem_ends lo hi L startHi hlo1 hle hlo hi_lt with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have := loUsed_add_hiUsed L startHi; omega
  · have := loUsed_add_hiUsed L startHi; omega

lemma altVal_inj (lo hi L : ℕ) (startHi : Bool) (hlo1 : 1 ≤ lo) (hle : L ≤ hi + 1 - lo)
    (hlo : lo ≤ hi + 1) {i j : ℕ} (hi_lt : i < L) (hj_lt : j < L)
    (heq : altVal lo hi startHi i = altVal lo hi startHi j) : i = j := by
  cases startHi <;> simp only [altVal, Bool.false_eq_true, ↓reduceIte] at heq
  · split_ifs at heq <;> omega
  · split_ifs at heq <;> omega

lemma altVal_pair_false_even (lo hi i : ℕ) (hi_ge : i / 2 ≤ hi) (hev : i % 2 = 0) :
    altVal lo hi false i + altVal lo hi false (i + 1) = lo + hi := by
  simp only [altVal, Bool.false_eq_true, ↓reduceIte, hev]
  have h1 : (i + 1) % 2 = 1 := by omega
  have h2 : (i + 1) / 2 = i / 2 := by omega
  simp only [h1, Nat.one_ne_zero, ↓reduceIte, h2]
  omega

lemma altVal_pair_false_odd (lo hi i : ℕ) (hi_ge : i / 2 ≤ hi) (hodd : i % 2 = 1) :
    altVal lo hi false i + altVal lo hi false (i + 1) = lo + hi + 1 := by
  simp only [altVal, Bool.false_eq_true, ↓reduceIte, hodd, Nat.one_ne_zero]
  have h1 : (i + 1) % 2 = 0 := by omega
  have h2 : (i + 1) / 2 = i / 2 + 1 := by omega
  simp only [h1, ↓reduceIte, h2]
  omega

lemma altVal_pair_true_even (lo hi i : ℕ) (hi_ge : i / 2 ≤ hi) (hev : i % 2 = 0) :
    altVal lo hi true i + altVal lo hi true (i + 1) = lo + hi := by
  simp only [altVal, ↓reduceIte, hev]
  have h1 : (i + 1) % 2 = 1 := by omega
  have h2 : (i + 1) / 2 = i / 2 := by omega
  simp only [h1, Nat.one_ne_zero, ↓reduceIte, h2]
  omega

lemma altVal_pair_true_odd (lo hi i : ℕ) (hi_ge : (i + 1) / 2 ≤ hi) (hodd : i % 2 = 1) :
    altVal lo hi true i + altVal lo hi true (i + 1) = lo + hi - 1 := by
  simp only [altVal, ↓reduceIte, hodd, Nat.one_ne_zero]
  have h1 : (i + 1) % 2 = 0 := by omega
  have h2 : (i + 1) / 2 = i / 2 + 1 := by omega
  simp only [h1, ↓reduceIte, h2]
  omega

/-- Assign labels to a list of `(trail, startHi)` pairs recursively from `[lo, hi]`. -/
noncomputable def labelSpecs [DecidableEq V] :
    ℕ → ℕ → List (List V × Bool) → Sym2 V → ℕ
  | _, _, [], _ => 0
  | lo, hi, (vs, sh) :: rest, e =>
    let es := trailEdges vs
    if e ∈ es then
      altVal lo hi sh (es.idxOf e)
    else
      labelSpecs (lo + loUsed es.length sh) (hi - hiUsed es.length sh) rest e

/-- Starting `(lo, hi)` window assigned to each `(vs, sh)` in `specs`. -/
def specWindows : ℕ → ℕ → List (List V × Bool) → List (List V × Bool × ℕ × ℕ)
  | _, _, [] => []
  | lo, hi, (vs, sh) :: rest =>
    let L := (trailEdges vs).length
    (vs, sh, lo, hi) :: specWindows (lo + loUsed L sh) (hi - hiUsed L sh) rest

lemma labelSpecs_properties [DecidableEq V] (lo hi : ℕ) (specs : List (List V × Bool))
    (hlo1 : 1 ≤ lo)
    (hnodup : (specs.flatMap (fun p => trailEdges p.1)).Nodup)
    (hlen : (specs.flatMap (fun p => trailEdges p.1)).length = hi + 1 - lo)
    (hlo : lo ≤ hi + 1) :
    (∀ e ∈ specs.flatMap (fun p => trailEdges p.1),
      lo ≤ labelSpecs lo hi specs e ∧ labelSpecs lo hi specs e ≤ hi) ∧
    Set.InjOn (labelSpecs lo hi specs) ((specs.flatMap (fun p => trailEdges p.1)).toFinset : Set (Sym2 V)) ∧
    ∀ t ∈ specWindows lo hi specs,
      let (vs, sh, lo', hi') := t
      lo ≤ lo' ∧ hi' ≤ hi ∧ (trailEdges vs).length ≤ hi' + 1 - lo' ∧ lo' ≤ hi' + 1 ∧
      ∀ i (hi_lt : i < (trailEdges vs).length),
        labelSpecs lo hi specs ((trailEdges vs)[i]) = altVal lo' hi' sh i := by
  induction specs generalizing lo hi with
  | nil =>
    refine ⟨by simp, ?_, by simp [specWindows]⟩
    intro e he; simp at he
  | cons hd rest ih =>
    rcases hd with ⟨vs, sh⟩
    let es := trailEdges vs
    let L := es.length
    let lo₁ := lo + loUsed L sh
    let hi₁ := hi - hiUsed L sh
    simp only [List.flatMap_cons, List.nodup_append, List.length_append] at hnodup hlen
    have hsum_used : loUsed L sh + hiUsed L sh = L := loUsed_add_hiUsed L sh
    have hL_le : L ≤ hi + 1 - lo := by dsimp only [L, es]; omega
    have hlo₁1 : 1 ≤ lo₁ := by dsimp only [lo₁]; omega
    have hlo₁ : lo₁ ≤ hi₁ + 1 := by dsimp only [lo₁, hi₁]; omega
    have hlen₁ : (rest.flatMap (fun p => trailEdges p.1)).length = hi₁ + 1 - lo₁ := by
      dsimp only [lo₁, hi₁, L, es] at hsum_used hL_le ⊢; omega
    have ⟨hR_bnd, hR_inj, hR_win⟩ := ih lo₁ hi₁ hlo₁1 hnodup.2.1 hlen₁ hlo₁
    have h_outside : ∀ i < L,
        altVal lo hi sh i < lo₁ ∨ hi₁ < altVal lo hi sh i := by
      intro i hi_lt
      rcases altVal_mem_ends lo hi L sh hlo1 hL_le hlo hi_lt with ⟨_, hlt⟩ | ⟨hgt, _⟩
      · exact Or.inl hlt
      · exact Or.inr hgt
    have h_head_val : ∀ i (hi_lt : i < L),
        labelSpecs lo hi ((vs, sh) :: rest) (es[i]) = altVal lo hi sh i := by
      intro i hi_lt
      have hm : es[i] ∈ es := List.getElem_mem hi_lt
      dsimp only [labelSpecs]
      rw [if_pos hm, List.Nodup.idxOf_getElem hnodup.1 i hi_lt]
    refine ⟨?_, ?_, ?_⟩
    · intro e he
      simp only [List.flatMap_cons, List.mem_append] at he
      rcases he with h1 | h2
      · dsimp only [labelSpecs]
        rw [if_pos h1]
        exact altVal_bounds lo hi L sh hlo1 hL_le hlo (List.idxOf_lt_length_of_mem h1)
      · have hnot : e ∉ es := fun h1 => hnodup.2.2 e h1 e h2 rfl
        dsimp only [labelSpecs]
        rw [if_neg hnot]
        have ⟨hb1, hb2⟩ := hR_bnd e h2
        dsimp only [lo₁, hi₁, L, es] at hb1 hb2 ⊢
        omega
    · intro e₁ he₁ e₂ he₂ heq
      simp only [Finset.mem_coe, List.mem_toFinset, List.flatMap_cons, List.mem_append] at he₁ he₂
      rcases he₁ with h1a | h1b <;> rcases he₂ with h2a | h2b
      · dsimp only [labelSpecs] at heq
        rw [if_pos h1a, if_pos h2a] at heq
        have hidx : es.idxOf e₁ = es.idxOf e₂ :=
          altVal_inj lo hi L sh hlo1 hL_le hlo
            (List.idxOf_lt_length_of_mem h1a) (List.idxOf_lt_length_of_mem h2a) heq
        have hget1 := List.getElem_idxOf (List.idxOf_lt_length_of_mem h1a)
        have hget2 := List.getElem_idxOf (List.idxOf_lt_length_of_mem h2a)
        rw [← hget1, ← hget2]
        congr 1
      · have h2n : e₂ ∉ es := fun h => hnodup.2.2 e₂ h e₂ h2b rfl
        dsimp only [labelSpecs] at heq
        rw [if_pos h1a, if_neg h2n] at heq
        have ⟨hb1, hb2⟩ := hR_bnd e₂ h2b
        have hout := h_outside (es.idxOf e₁) (List.idxOf_lt_length_of_mem h1a)
        dsimp only [lo₁, hi₁, L, es] at hb1 hb2 hout heq
        omega
      · have h1n : e₁ ∉ es := fun h => hnodup.2.2 e₁ h e₁ h1b rfl
        dsimp only [labelSpecs] at heq
        rw [if_neg h1n, if_pos h2a] at heq
        have ⟨hb1, hb2⟩ := hR_bnd e₁ h1b
        have hout := h_outside (es.idxOf e₂) (List.idxOf_lt_length_of_mem h2a)
        dsimp only [lo₁, hi₁, L, es] at hb1 hb2 hout heq
        omega
      · have h1n : e₁ ∉ es := fun h => hnodup.2.2 e₁ h e₁ h1b rfl
        have h2n : e₂ ∉ es := fun h => hnodup.2.2 e₂ h e₂ h2b rfl
        dsimp only [labelSpecs] at heq
        rw [if_neg h1n, if_neg h2n] at heq
        exact hR_inj (List.mem_toFinset.2 h1b) (List.mem_toFinset.2 h2b) heq
    · intro t ht
      simp only [specWindows, List.mem_cons] at ht
      rcases ht with rfl | ht_rest
      · exact ⟨le_rfl, le_rfl, hL_le, hlo, h_head_val⟩
      · rcases t with ⟨vs', sh', lo', hi'⟩
        have ⟨h1, h2, h3, h4, h5⟩ := hR_win (vs', sh', lo', hi') ht_rest
        dsimp only [lo₁, hi₁] at h1 h2
        refine ⟨by omega, by omega, h3, h4, fun i hi_lt => ?_⟩
        have hmem_win : ∀ (a b : ℕ) (l : List (List V × Bool)) (w : List V × Bool × ℕ × ℕ),
            w ∈ specWindows a b l →
            ∀ e ∈ trailEdges w.1, e ∈ l.flatMap (fun p => trailEdges p.1) := by
          intro a b l
          induction l generalizing a b with
          | nil => intro w hw; simp [specWindows] at hw
          | cons p ps ihp =>
            intro w hw e he
            simp only [specWindows, List.mem_cons] at hw
            simp only [List.flatMap_cons, List.mem_append]
            rcases hw with rfl | hw'
            · exact Or.inl he
            · exact Or.inr (ihp _ _ w hw' e he)
        have hmem_r : (trailEdges vs')[i] ∈ rest.flatMap (fun p => trailEdges p.1) :=
          hmem_win lo₁ hi₁ rest (vs', sh', lo', hi') ht_rest _ (List.getElem_mem hi_lt)
        have hnot : (trailEdges vs')[i] ∉ es := fun h => hnodup.2.2 _ h _ hmem_r rfl
        dsimp only [labelSpecs]
        rw [if_neg hnot]
        exact h5 i hi_lt

/-- Sum of `sumOf f` over a nodup list of edge-disjoint trails equals `sumOf f` of their union. -/
lemma sumOf_flatMap_trailEdges [DecidableEq V] (f : Sym2 V → ℕ) (trails : List (List V))
    (hnodup : (trails.flatMap trailEdges).Nodup) (w : V) :
    sumOf f (trails.flatMap trailEdges).toFinset w =
      (trails.map (fun t => sumOf f (trailEdges t).toFinset w)).sum := by
  induction trails with
  | nil => simp [sumOf_empty]
  | cons t rest ih =>
    simp only [List.flatMap_cons, List.nodup_append, List.toFinset_append, List.map_cons,
      List.sum_cons] at hnodup ⊢
    have hdisj : Disjoint (trailEdges t).toFinset (rest.flatMap trailEdges).toFinset := by
      rw [Finset.disjoint_left]
      intro e h1 h2
      exact hnodup.2.2 e (List.mem_toFinset.1 h1) e (List.mem_toFinset.1 h2) rfl
    rw [sumOf_union f hdisj w, ih hnodup.2.1]

/-- Sum of `deg` over a nodup list of edge-disjoint trails equals `deg` of their union. -/
lemma deg_flatMap_trailEdges [DecidableEq V] (trails : List (List V))
    (hnodup : (trails.flatMap trailEdges).Nodup) (w : V) :
    deg (trails.flatMap trailEdges).toFinset w =
      (trails.map (fun t => deg (trailEdges t).toFinset w)).sum := by
  have h1 : ∀ E : Finset (Sym2 V), deg E w = sumOf (fun _ => 1) E w := by
    intro E; simp [deg, sumOf]
  simp only [h1]
  exact sumOf_flatMap_trailEdges (fun _ => 1) trails hnodup w

/-- Pair up odd-length `P_3` trails (oriented `A → B`) into alternating `(P, false), (P'.reverse, true)`. -/
def orientP3 : Bool → List (List V) → List (List V × Bool)
  | _, [] => []
  | false, t :: rest => (t, false) :: orientP3 true rest
  | true, t :: rest => (t.reverse, true) :: orientP3 false rest

lemma orientP3_edges_perm (flag : Bool) (ts : List (List V)) :
    ((orientP3 flag ts).flatMap (fun p => trailEdges p.1)).Perm (ts.flatMap trailEdges) := by
  induction ts generalizing flag with
  | nil => simp [orientP3]
  | cons t rest ih =>
    cases flag with
    | false =>
      simp only [orientP3, List.flatMap_cons]
      exact List.Perm.append_left (trailEdges t) (ih true)
    | true =>
      simp only [orientP3, List.flatMap_cons, trailEdges_reverse]
      exact List.Perm.append (List.reverse_perm _) (ih false)

/-- Invariant for `specWindows` preserving `lo + hi = S` on even trails and alternating
`S → S + 1 → S` on odd trails. -/
def ValidSpecSeq (S : ℕ) : Bool → List (List V × Bool) → Prop
  | false, [] => True
  | true, [] => True
  | false, (vs, sh) :: rest =>
    (Even (trailEdges vs).length ∧ ValidSpecSeq S false rest) ∨
    (Odd (trailEdges vs).length ∧ sh = false ∧ ValidSpecSeq S true rest)
  | true, (vs, sh) :: rest =>
    (Odd (trailEdges vs).length ∧ sh = true ∧ ValidSpecSeq S false rest)

lemma specWindows_sum_invariant (S lo hi : ℕ) (parity : Bool) (specs : List (List V × Bool))
    (hvalid : ValidSpecSeq S parity specs)
    (hsum : lo + hi = if parity then S + 1 else S)
    (hhi : (specs.flatMap (fun p => trailEdges p.1)).length ≤ hi + 1 - lo)
    (hlo : lo ≤ hi + 1) :
    ∀ t ∈ specWindows lo hi specs,
      let (vs, sh, lo', hi') := t
      (Even (trailEdges vs).length → lo' + hi' = S) ∧
      (Odd (trailEdges vs).length → sh = false → lo' + hi' = S) ∧
      (Odd (trailEdges vs).length → sh = true → lo' + hi' = S + 1) := by
  induction specs generalizing lo hi parity with
  | nil => intro t ht; simp [specWindows] at ht
  | cons hd rest ih =>
    rcases hd with ⟨vs, sh⟩
    let L := (trailEdges vs).length
    simp only [List.flatMap_cons, List.length_append] at hhi
    have hL_le : L ≤ hi + 1 - lo := by omega
    have hsum_u : loUsed L sh + hiUsed L sh = L := loUsed_add_hiUsed L sh
    intro t ht
    simp only [specWindows, List.mem_cons] at ht
    cases parity with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hsum
      rcases hvalid with ⟨hev, hrest⟩ | ⟨hodd, rfl, hrest⟩
      · rcases ht with rfl | ht'
        · refine ⟨fun _ => hsum, fun ho => False.elim ((Nat.not_odd_iff_even.2 hev) ho),
            fun ho => False.elim ((Nat.not_odd_iff_even.2 hev) ho)⟩
        · have hlo' : lo + loUsed L sh + (hi - hiUsed L sh) = S := by
            obtain ⟨k, hk⟩ := hev
            cases sh <;> simp only [loUsed, hiUsed, Bool.false_eq_true, ↓reduceIte] <;> omega
          exact ih (lo + loUsed L sh) (hi - hiUsed L sh) false hrest hlo' (by omega) (by omega) t ht'
      · rcases ht with rfl | ht'
        · refine ⟨fun he => False.elim ((Nat.not_even_iff_odd.2 hodd) he), fun _ _ => hsum,
            fun _ h => Bool.noConfusion h⟩
        · have hlo' : lo + loUsed L false + (hi - hiUsed L false) = S + 1 := by
            obtain ⟨k, hk⟩ := hodd
            simp only [loUsed, hiUsed, Bool.false_eq_true, ↓reduceIte]
            omega
          exact ih (lo + loUsed L false) (hi - hiUsed L false) true hrest hlo' (by omega) (by omega) t ht'
    | true =>
      simp only [↓reduceIte] at hsum
      rcases hvalid with ⟨hodd, rfl, hrest⟩
      rcases ht with rfl | ht'
      · refine ⟨fun he => False.elim ((Nat.not_even_iff_odd.2 hodd) he),
          fun _ h => Bool.noConfusion h, fun _ _ => hsum⟩
      · have hlo' : lo + loUsed L true + (hi - hiUsed L true) = S := by
          obtain ⟨k, hk⟩ := hodd
          simp only [loUsed, hiUsed, ↓reduceIte]
          omega
        exact ih (lo + loUsed L true) (hi - hiUsed L true) false hrest hlo' (by omega) (by omega) t ht'

lemma perm_flatMap {α β : Type*} (f : α → List β) {l₁ l₂ : List α} (h : l₁.Perm l₂) :
    (l₁.flatMap f).Perm (l₂.flatMap f) := by
  induction h with
  | nil => exact List.Perm.nil
  | cons x _ ih => exact List.Perm.append_left (f x) ih
  | swap x y l =>
    simp only [List.flatMap_cons, ← List.append_assoc]
    exact List.Perm.append_right _ List.perm_append_comm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Master Module 2 theorem: Bipartite alternating labeling with exact vertex-sum bounds
for both Eulerian components (with caller-chosen start vertex and polarity) and non-Eulerian
components (decomposed into open trails). -/
theorem exists_bipartite_alternating_labeling [Fintype V] [DecidableEq V]
    (A B : Finset V) (H : Finset (Sym2 V))
    (hBip : IsBipartite A B H)
    (D : ℕ)
    (chooseStart : Finset (Sym2 V) → V × Bool)
    (hStart : ∀ C ∈ edgeComps H, (∀ w, Even (deg C w)) →
      let (u₀, sh) := chooseStart C
      0 < deg C u₀ ∧ (u₀ ∈ A → sh = false)) :
    let b := H.card
    let S := 2 * D + b + 1
    ∃ f : Sym2 V → ℕ,
      IsIntervalLabeling H D f ∧
      (∀ v ∈ A,
        (∃ C ∈ edgeComps H, (∀ w, Even (deg C w)) ∧
            chooseStart C = (v, false) ∧
            (deg H v / 2 - 1) * (S + 1) + (2 * D + 2) ≤ sumOf f H v) ∨
        (Even (deg H v) ∧ (deg H v / 2) * S ≤ sumOf f H v) ∨
        (Odd (deg H v) ∧ (deg H v / 2) * S + (D + 1) ≤ sumOf f H v)) ∧
      (∀ u ∈ B,
        (∃ C ∈ edgeComps H, (∀ w, Even (deg C w)) ∧
            chooseStart C = (u, true) ∧
            sumOf f H u ≤ (deg H u / 2 - 1) * (S - 1) + (2 * D + 2 * b)) ∨
        (∃ C ∈ edgeComps H, (∀ w, Even (deg C w)) ∧
            (chooseStart C).1 ∈ B ∧ (chooseStart C).2 = false ∧ 0 < deg C u ∧
            sumOf f H u ≤ (deg H u / 2) * (S + 1)) ∨
        (Even (deg H u) ∧ sumOf f H u ≤ (deg H u / 2) * S) ∨
        (Odd (deg H u) ∧ sumOf f H u ≤ (deg H u / 2) * S + (D + b))) := by
  classical
  intro b S
  -- Empty edge set shortcut
  by_cases hHemp : H = ∅
  · subst hHemp
    refine ⟨fun _ => 0, isIntervalLabeling_empty D _, ?_, ?_⟩
    · intro v _; right; left; exact ⟨⟨0, rfl⟩, by simp [deg_empty, sumOf_empty]⟩
    · intro u _; right; right; left; exact ⟨⟨0, rfl⟩, by simp [deg_empty, sumOf_empty]⟩
  have hb_pos : 1 ≤ b := Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 hHemp)
  have hloop : Loopless H := hBip.loopless
  -- Partition `edgeComps H` into Eulerian and non-Eulerian components.
  let allComps : List (Finset (Sym2 V)) := (edgeComps H).toList
  have hallComps_nd : allComps.Nodup := Finset.nodup_toList _
  have hallComps_mem : ∀ C, C ∈ allComps ↔ C ∈ edgeComps H := fun C => Finset.mem_toList
  let eulerComps : List (Finset (Sym2 V)) := allComps.filter (fun C => ∀ w, Even (deg C w))
  let nonEulerComps : List (Finset (Sym2 V)) := allComps.filter (fun C => ∃ w, Odd (deg C w))
  -- For each Eulerian component `C`, pick an Eulerian closed trail starting at `(chooseStart C).1`
  have hC_conn : ∀ C ∈ edgeComps H,
      ∀ u v, 0 < deg C u → 0 < deg C v → (toGraph C).Reachable u v := by
    intro C hC
    simp only [edgeComps, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and] at hC
    obtain ⟨⟨r, rfl⟩, _⟩ := hC
    exact edgeComp_connected H r
  have hC_sub : ∀ C ∈ edgeComps H, C ⊆ H := by
    intro C hC
    simp only [edgeComps, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and] at hC
    obtain ⟨⟨r, rfl⟩, _⟩ := hC
    exact edgeComp_subset H r
  have hC_deg_eq : ∀ C ∈ edgeComps H, ∀ w, 0 < deg C w → deg C w = deg H w := by
    intro C hC w hw
    simp only [edgeComps, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and] at hC
    obtain ⟨⟨r, rfl⟩, _⟩ := hC
    rcases edgeComp_deg_eq_or_zero H r w with ⟨_, heq⟩ | ⟨_, h0⟩
    · exact heq
    · omega
  let eulerTrail : Finset (Sym2 V) → List V := fun C =>
    if h : C ∈ edgeComps H ∧ ∀ w, Even (deg C w) then
      (exists_euler_closed_trail C (fun e he => hloop e (hC_sub C h.1 he)) h.2 (hC_conn C h.1)
        (chooseStart C).1 (hStart C h.1 h.2).1).choose
    else []
  have heulerTrail_spec : ∀ C (hC : C ∈ edgeComps H) (hev : ∀ w, Even (deg C w)),
      IsTrailIn C (eulerTrail C) ∧ 2 ≤ (eulerTrail C).length ∧
      (eulerTrail C).head? = some (chooseStart C).1 ∧ (eulerTrail C).getLast? = some (chooseStart C).1 ∧
      (trailEdges (eulerTrail C)).toFinset = C := by
    intro C hC hev
    dsimp only [eulerTrail]
    rw [dif_pos ⟨hC, hev⟩]
    exact (exists_euler_closed_trail C (fun e he => hloop e (hC_sub C hC he)) hev (hC_conn C hC)
      (chooseStart C).1 (hStart C hC hev).1).choose_spec
  let openTrailsOf : Finset (Sym2 V) → List (List V) := fun C =>
    if h : C ∈ edgeComps H ∧ ∃ w, Odd (deg C w) then
      (exists_open_trails_of_non_euler C (fun e he => hloop e (hC_sub C h.1 he))
        (hC_conn C h.1) h.2).choose
    else []
  have hopenTrails_spec : ∀ C (hC : C ∈ edgeComps H) (hodd : ∃ w, Odd (deg C w)),
      (∀ t ∈ openTrailsOf C, IsTrailIn C t ∧ 2 ≤ t.length) ∧
      ((openTrailsOf C).flatMap trailEdges).Nodup ∧
      ((openTrailsOf C).flatMap trailEdges).toFinset = C ∧
      ((openTrailsOf C).flatMap (fun t => match t.head?, t.getLast? with
        | some x, some y => [x, y] | _, _ => [])).Nodup ∧
      (∀ w : V, w ∈ (openTrailsOf C).flatMap (fun t => match t.head?, t.getLast? with
        | some x, some y => [x, y] | _, _ => []) ↔ Odd (deg C w)) := by
    intro C hC hodd
    dsimp only [openTrailsOf]
    rw [dif_pos ⟨hC, hodd⟩]
    exact (exists_open_trails_of_non_euler C (fun e he => hloop e (hC_sub C hC he))
      (hC_conn C hC) hodd).choose_spec
  -- Collect all open trails across all non-Eulerian components
  let allOpen : List (List V) := nonEulerComps.flatMap openTrailsOf
  -- Classify each open trail in `allOpen` into `p1` (both endpoints in `A`),
  -- `p2` (both endpoints in `B`), and `p3` (one in `A`, one in `B`, oriented `A → B`).
  let isP1 : List V → Bool := fun t =>
    match t.head?, t.getLast? with
    | some x, some y => decide (x ∈ A ∧ y ∈ A)
    | _, _ => false
  let isP2 : List V → Bool := fun t =>
    match t.head?, t.getLast? with
    | some x, some y => decide (x ∈ B ∧ y ∈ B)
    | _, _ => false
  let isP3 : List V → Bool := fun t =>
    match t.head?, t.getLast? with
    | some x, some y => decide ((x ∈ A ∧ y ∈ B) ∨ (x ∈ B ∧ y ∈ A))
    | _, _ => false
  let orientAB : List V → List V := fun t =>
    match t.head? with
    | some x => if x ∈ A then t else t.reverse
    | none => t
  let closedSpecs : List (List V × Bool) := eulerComps.map (fun C => (eulerTrail C, (chooseStart C).2))
  let p1Specs : List (List V × Bool) := (allOpen.filter isP1).map (fun t => (t, false))
  let p2Specs : List (List V × Bool) := (allOpen.filter isP2).map (fun t => (t, true))
  let p3Oriented : List (List V) := (allOpen.filter isP3).map orientAB
  let p3Specs : List (List V × Bool) := orientP3 false p3Oriented
  let specs : List (List V × Bool) := closedSpecs ++ p1Specs ++ p2Specs ++ p3Specs
  -- Every trail in `allOpen` has both endpoints in `A ∪ B`, so belongs to EXACTLY ONE of `isP1, isP2, isP3`!
  have hallOpen_valid : ∀ t ∈ allOpen, IsTrailIn H t ∧ 2 ≤ t.length := by
    intro t ht
    obtain ⟨C, hCmem, htC⟩ := List.mem_flatMap.1 ht
    simp only [nonEulerComps, List.mem_filter, hallComps_mem, decide_eq_true_eq] at hCmem
    have ⟨htspec, _, _, _, _⟩ := hopenTrails_spec C hCmem.1 hCmem.2
    have ⟨⟨hne, hnd, hsub⟩, hlen⟩ := htspec t htC
    exact ⟨⟨hne, hnd, fun e he => hC_sub C hCmem.1 (hsub e he)⟩, hlen⟩
  have hallOpen_class : ∀ t ∈ allOpen,
      (isP1 t = true ∧ isP2 t = false ∧ isP3 t = false) ∨
      (isP1 t = false ∧ isP2 t = true ∧ isP3 t = false) ∨
      (isP1 t = false ∧ isP2 t = false ∧ isP3 t = true) := by
    intro t ht
    have ⟨htH, hlen⟩ := hallOpen_valid t ht
    have ⟨hget, h0⟩ := bipartite_trail_getElem hBip t htH.2.2 hlen
    have hne : t ≠ [] := htH.1
    have hhead : t.head? = some (t[0]'(by omega)) := by
      cases t with | nil => exact False.elim (hne rfl) | cons _ _ => rfl
    have hlast : t.getLast? = some (t[t.length - 1]'(by omega)) := by
      rw [List.getLast?_eq_some_getLast hne, List.getLast_eq_getElem hne]
    have hlast_mem : t[t.length - 1] ∈ A ∨ t[t.length - 1] ∈ B := by
      rcases h0 with h0A | h0B
      · by_cases hp : (t.length - 1) % 2 = 0
        · exact Or.inl (((hget _ (by omega)).1 h0A).1 hp)
        · exact Or.inr (((hget _ (by omega)).1 h0A).2 (by omega))
      · by_cases hp : (t.length - 1) % 2 = 0
        · exact Or.inr (((hget _ (by omega)).2 h0B).1 hp)
        · exact Or.inl (((hget _ (by omega)).2 h0B).2 (by omega))
    have hdisjA : ∀ x, x ∈ A → x ∉ B := fun x hx => Finset.disjoint_left.1 hBip.1 hx
    have hdisjB : ∀ x, x ∈ B → x ∉ A := fun x hx => Finset.disjoint_right.1 hBip.1 hx
    simp only [isP1, isP2, isP3, hhead, hlast]
    rcases h0 with h0A | h0B <;> rcases hlast_mem with hlA | hlB
    · left; simp [h0A, hlA, hdisjA _ h0A, hdisjA _ hlA]
    · right; right; simp [h0A, hlB, hdisjA _ h0A, hdisjB _ hlB]
    · right; right; simp [h0B, hlA, hdisjB _ h0B, hdisjA _ hlA]
    · right; left; simp [h0B, hlB, hdisjB _ h0B, hdisjB _ hlB]
  -- Edges of `allOpen` equal the permutation of edges of `p1Specs ++ p2Specs ++ p3Specs`!
  have hopen_perm : ((p1Specs ++ p2Specs ++ p3Specs).flatMap (fun p => trailEdges p.1)).Perm
      (allOpen.flatMap trailEdges) := by
    have hpart : ∀ (ts : List (List V)),
        (∀ t ∈ ts, (isP1 t = true ∧ isP2 t = false ∧ isP3 t = false) ∨
                   (isP1 t = false ∧ isP2 t = true ∧ isP3 t = false) ∨
                   (isP1 t = false ∧ isP2 t = false ∧ isP3 t = true)) →
        ((ts.filter isP1) ++ (ts.filter isP2) ++ (ts.filter isP3)).Perm ts := by
      intro ts
      induction ts with
      | nil => intro _; simp
      | cons t rest ih =>
        intro hc
        have hih := ih (fun x hx => hc x (List.mem_cons_of_mem _ hx))
        rcases hc t (List.mem_cons_self ..) with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
        · simp only [List.filter_cons, h1, h2, h3, ↓reduceIte, Bool.false_eq_true, List.cons_append]
          exact hih.cons t
        · simp only [List.filter_cons, h1, h2, h3, ↓reduceIte, Bool.false_eq_true]
          have hmid : (rest.filter isP1 ++ (t :: rest.filter isP2)) ++ rest.filter isP3 =
              rest.filter isP1 ++ t :: (rest.filter isP2 ++ rest.filter isP3) := by simp
          rw [hmid]
          exact (List.perm_middle ..).trans
            (by rw [← List.append_assoc]; exact hih.cons t)
        · simp only [List.filter_cons, h1, h2, h3, ↓reduceIte, Bool.false_eq_true]
          exact (List.perm_middle ..).trans (hih.cons t)
    have hp3_edges : (p3Specs.flatMap (fun p => trailEdges p.1)).Perm
        ((allOpen.filter isP3).flatMap trailEdges) := by
      refine (orientP3_edges_perm false p3Oriented).trans ?_
      simp only [p3Oriented, List.flatMap_map]
      have aux : ∀ (ts : List (List V)),
          (ts.flatMap (fun t => trailEdges (orientAB t))).Perm (ts.flatMap trailEdges) := by
        intro ts
        induction ts with
        | nil => simp
        | cons t rest ih =>
          simp only [List.flatMap_cons]
          refine List.Perm.append ?_ ih
          cases hh : t.head? with
          | none => simp only [orientAB, hh]; exact List.Perm.refl _
          | some x =>
            simp only [orientAB, hh]
            split_ifs
            · exact List.Perm.refl _
            · rw [trailEdges_reverse]; exact List.reverse_perm _
      exact aux (allOpen.filter isP3)
    have hp1_edges : p1Specs.flatMap (fun p => trailEdges p.1) =
        (allOpen.filter isP1).flatMap trailEdges := by simp [p1Specs, List.flatMap_map]
    have hp2_edges : p2Specs.flatMap (fun p => trailEdges p.1) =
        (allOpen.filter isP2).flatMap trailEdges := by simp [p2Specs, List.flatMap_map]
    simp only [List.flatMap_append]
    rw [hp1_edges, hp2_edges]
    refine (List.Perm.append_left _ hp3_edges).trans ?_
    rw [← List.flatMap_append, ← List.flatMap_append]
    exact perm_flatMap trailEdges (hpart allOpen hallOpen_class)
  have hcomp_part : (eulerComps ++ nonEulerComps).Perm allComps := by
    have aux : ∀ (cs : List (Finset (Sym2 V))),
        (cs.filter (fun C => ∀ w, Even (deg C w)) ++
         cs.filter (fun C => ∃ w, Odd (deg C w))).Perm cs := by
      intro cs
      induction cs with
      | nil => simp
      | cons C rest ih =>
        by_cases hev : ∀ w, Even (deg C w)
        · have hno : ¬ ∃ w, Odd (deg C w) := by
            rintro ⟨w, ho⟩; exact (Nat.not_odd_iff_even.2 (hev w)) ho
          simp only [List.filter_cons, decide_eq_true hev, decide_eq_false hno, ↓reduceIte,
            Bool.false_eq_true, List.cons_append]
          exact ih.cons C
        · have hex : ∃ w, Odd (deg C w) := by
            by_contra h
            apply hev
            intro w
            exact Nat.not_odd_iff_even.1 (fun ho => h ⟨w, ho⟩)
          simp only [List.filter_cons, decide_eq_false hev, decide_eq_true hex, ↓reduceIte,
            Bool.false_eq_true]
          exact (List.perm_middle ..).trans (ih.cons C)
    exact aux allComps
  -- Disjointness across distinct components of `allComps` gives nodup + exact cover of `H`!
  let compEdges : Finset (Sym2 V) → List (Sym2 V) := fun C =>
    if ∀ w, Even (deg C w) then trailEdges (eulerTrail C)
    else (openTrailsOf C).flatMap trailEdges
  have hcompEdges_spec : ∀ C ∈ edgeComps H,
      (compEdges C).Nodup ∧ (compEdges C).toFinset = C := by
    intro C hC
    by_cases hev : ∀ w, Even (deg C w)
    · dsimp only [compEdges]
      rw [if_pos hev]
      have ⟨ht, _, _, _, hcov⟩ := heulerTrail_spec C hC hev
      exact ⟨ht.2.1, hcov⟩
    · have hex : ∃ w, Odd (deg C w) := by
        by_contra h; apply hev; intro w; exact Nat.not_odd_iff_even.1 (fun ho => h ⟨w, ho⟩)
      dsimp only [compEdges]
      rw [if_neg hev]
      have ⟨_, hnd, hcov, _, _⟩ := hopenTrails_spec C hC hex
      exact ⟨hnd, hcov⟩
  have hall_nodup_cov :
      (allComps.flatMap compEdges).Nodup ∧ (allComps.flatMap compEdges).toFinset = H := by
    have haux : ∀ (cs : List (Finset (Sym2 V))),
        cs.Nodup → (∀ C ∈ cs, C ∈ edgeComps H) →
        (cs.flatMap compEdges).Nodup ∧
        (cs.flatMap compEdges).toFinset = cs.toFinset.biUnion id := by
      intro cs
      induction cs with
      | nil => intro _ _; simp
      | cons C rest ih =>
        intro hnd hmem
        simp only [List.nodup_cons] at hnd
        have hC : C ∈ edgeComps H := hmem C (List.mem_cons_self ..)
        have ⟨hndC, hcovC⟩ := hcompEdges_spec C hC
        have ⟨hndR, hcovR⟩ := ih hnd.2 (fun D hD => hmem D (List.mem_cons_of_mem _ hD))
        simp only [List.flatMap_cons, List.nodup_append, List.toFinset_append, List.toFinset_cons,
          Finset.biUnion_insert, id_eq]
        refine ⟨⟨hndC, hndR, ?_⟩, by rw [hcovC, hcovR]⟩
        intro e₁ h1 e₂ h2 hEq
        subst hEq
        have h1C : e₁ ∈ C := by rw [← hcovC]; exact List.mem_toFinset.2 h1
        have h2R : e₁ ∈ rest.toFinset.biUnion id := by rw [← hcovR]; exact List.mem_toFinset.2 h2
        obtain ⟨D, hD, h1D⟩ := Finset.mem_biUnion.1 h2R
        have hDmem : D ∈ rest := List.mem_toFinset.1 hD
        have hne : C ≠ D := fun h => hnd.1 (h ▸ hDmem)
        exact Finset.disjoint_left.1
          (edgeComps_pairwiseDisjoint H hC (hmem D (List.mem_cons_of_mem _ hDmem)) hne) h1C h1D
    have ⟨hnd, hcov⟩ := haux allComps hallComps_nd (fun C hC => (hallComps_mem C).1 hC)
    refine ⟨hnd, ?_⟩
    rw [hcov]
    have hto : allComps.toFinset = edgeComps H := by
      ext C; simp [allComps]
    rw [hto, edgeComps_biUnion H]
  have hspecs_perm : (specs.flatMap (fun p => trailEdges p.1)).Perm (allComps.flatMap compEdges) := by
    have hfm_congr : ∀ (l : List (Finset (Sym2 V))) (g₁ g₂ : Finset (Sym2 V) → List (Sym2 V)),
        (∀ x ∈ l, g₁ x = g₂ x) → l.flatMap g₁ = l.flatMap g₂ := by
      intro l g₁ g₂ hg
      induction l with
      | nil => rfl
      | cons x xs ih =>
        simp only [List.flatMap_cons, hg x (List.mem_cons_self ..),
          ih (fun y hy => hg y (List.mem_cons_of_mem _ hy))]
    have hclosed_eq : closedSpecs.flatMap (fun p => trailEdges p.1) =
        eulerComps.flatMap compEdges := by
      simp only [closedSpecs, List.flatMap_map]
      refine hfm_congr eulerComps (fun C => trailEdges (eulerTrail C)) compEdges fun C hC => ?_
      simp only [eulerComps, List.mem_filter, decide_eq_true_eq] at hC
      simp [compEdges, hC.2]
    have hopen_eq : allOpen.flatMap trailEdges = nonEulerComps.flatMap compEdges := by
      simp only [allOpen, List.flatMap_assoc]
      refine hfm_congr nonEulerComps (fun C => (openTrailsOf C).flatMap trailEdges) compEdges fun C hC => ?_
      simp only [nonEulerComps, List.mem_filter, decide_eq_true_eq] at hC
      have hnev : ¬ ∀ w, Even (deg C w) := by
        intro h; obtain ⟨w, ho⟩ := hC.2; exact (Nat.not_odd_iff_even.2 (h w)) ho
      simp [compEdges, hnev]
    have h1 : specs.flatMap (fun p => trailEdges p.1) =
        closedSpecs.flatMap (fun p => trailEdges p.1) ++
        ((p1Specs ++ p2Specs ++ p3Specs).flatMap (fun p => trailEdges p.1)) := by
      simp [specs, List.flatMap_append]
    rw [h1, hclosed_eq]
    refine (List.Perm.append_left _ hopen_perm).trans ?_
    rw [hopen_eq, ← List.flatMap_append]
    exact perm_flatMap compEdges hcomp_part
  have hspecs_nodup : (specs.flatMap (fun p => trailEdges p.1)).Nodup :=
    hspecs_perm.nodup_iff.2 hall_nodup_cov.1
  have hspecs_toFinset : (specs.flatMap (fun p => trailEdges p.1)).toFinset = H := by
    rw [← hall_nodup_cov.2]
    ext e
    simp [hspecs_perm.mem_iff]
  have hspecs_len : (specs.flatMap (fun p => trailEdges p.1)).length = b := by
    rw [← List.toFinset_card_of_nodup hspecs_nodup, hspecs_toFinset]
  -- Check `ValidSpecSeq S false specs`!
  have hvalid : ValidSpecSeq S false specs := by
    have hclosed_even : ∀ p ∈ closedSpecs, Even (trailEdges p.1).length := by
      intro p hp
      obtain ⟨C, hC, rfl⟩ := List.mem_map.1 hp
      simp only [eulerComps, List.mem_filter, hallComps_mem, decide_eq_true_eq] at hC
      have ⟨ht, hlen, hhd, hlt, _⟩ := heulerTrail_spec C hC.1 hC.2
      exact bipartite_closed_trail_even_length hBip _ (fun e he => hC_sub C hC.1 (ht.2.2 e he))
        hlen (by rw [hhd, hlt])
    have hp1_even : ∀ p ∈ p1Specs, Even (trailEdges p.1).length := by
      intro p hp
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hp
      simp only [List.mem_filter] at ht
      have ⟨htH, hlen⟩ := hallOpen_valid t ht.1
      have ⟨hget, _⟩ := bipartite_trail_getElem hBip t htH.2.2 hlen
      have hne : t ≠ [] := htH.1
      have hhd : t.head? = some (t[0]'(by omega)) := by
        cases t with | nil => exact False.elim (hne rfl) | cons _ _ => rfl
      have hlt : t.getLast? = some (t[t.length - 1]'(by omega)) := by
        rw [List.getLast?_eq_some_getLast hne, List.getLast_eq_getElem hne]
      have h1 := ht.2
      simp only [isP1, hhd, hlt, decide_eq_true_eq] at h1
      dsimp only
      rw [trailEdges_length, Nat.even_iff]
      by_contra hodd
      have hlB := ((hget (t.length - 1) (by omega)).1 h1.1).2 (by omega)
      exact Finset.disjoint_left.1 hBip.1 h1.2 hlB
    have hp2_even : ∀ p ∈ p2Specs, Even (trailEdges p.1).length := by
      intro p hp
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hp
      simp only [List.mem_filter] at ht
      have ⟨htH, hlen⟩ := hallOpen_valid t ht.1
      have ⟨hget, _⟩ := bipartite_trail_getElem hBip t htH.2.2 hlen
      have hne : t ≠ [] := htH.1
      have hhd : t.head? = some (t[0]'(by omega)) := by
        cases t with | nil => exact False.elim (hne rfl) | cons _ _ => rfl
      have hlt : t.getLast? = some (t[t.length - 1]'(by omega)) := by
        rw [List.getLast?_eq_some_getLast hne, List.getLast_eq_getElem hne]
      have h2 := ht.2
      simp only [isP2, hhd, hlt, decide_eq_true_eq] at h2
      dsimp only
      rw [trailEdges_length, Nat.even_iff]
      by_contra hodd
      have hlA := ((hget (t.length - 1) (by omega)).2 h2.1).2 (by omega)
      exact Finset.disjoint_left.1 hBip.1 hlA h2.2
    have hp3_odd : ∀ t ∈ p3Oriented, Odd (trailEdges t).length := by
      intro t ht
      obtain ⟨t₀, ht₀, rfl⟩ := List.mem_map.1 ht
      simp only [List.mem_filter] at ht₀
      have ⟨htH, hlen⟩ := hallOpen_valid t₀ ht₀.1
      have ⟨hget, _⟩ := bipartite_trail_getElem hBip t₀ htH.2.2 hlen
      have hne : t₀ ≠ [] := htH.1
      have hhd : t₀.head? = some (t₀[0]'(by omega)) := by
        cases t₀ with | nil => exact False.elim (hne rfl) | cons _ _ => rfl
      have hlt : t₀.getLast? = some (t₀[t₀.length - 1]'(by omega)) := by
        rw [List.getLast?_eq_some_getLast hne, List.getLast_eq_getElem hne]
      have h3 := ht₀.2
      simp only [isP3, hhd, hlt, decide_eq_true_eq] at h3
      have hodd0 : Odd (trailEdges t₀).length := by
        rw [trailEdges_length, Nat.odd_iff]
        by_contra hev
        rcases h3 with ⟨hA, hB⟩ | ⟨hB, hA⟩
        · have hlA := ((hget (t₀.length - 1) (by omega)).1 hA).1 (by omega)
          exact Finset.disjoint_left.1 hBip.1 hlA hB
        · have hlB := ((hget (t₀.length - 1) (by omega)).2 hB).1 (by omega)
          exact Finset.disjoint_left.1 hBip.1 hA hlB
      cases hh : t₀.head? with
      | none => simp only [orientAB, hh]; exact hodd0
      | some x =>
        simp only [orientAB, hh]
        split_ifs
        · exact hodd0
        · rw [trailEdges_reverse, List.length_reverse]; exact hodd0
    have hvalid_p3 : ∀ (flag : Bool) (ts : List (List V)),
        (∀ t ∈ ts, Odd (trailEdges t).length) → ValidSpecSeq S flag (orientP3 flag ts) := by
      intro flag ts
      induction ts generalizing flag with
      | nil => intro _; cases flag <;> trivial
      | cons t rest ih =>
        intro hts
        have ht := hts t (List.mem_cons_self ..)
        have hrest := fun x hx => hts x (List.mem_cons_of_mem _ hx)
        cases flag with
        | false =>
          exact Or.inr ⟨ht, rfl, ih true hrest⟩
        | true =>
          refine ⟨?_, rfl, ih false hrest⟩
          rw [trailEdges_reverse, List.length_reverse]
          exact ht
    have hvalid_even_prepend : ∀ (ev rest : List (List V × Bool)),
        (∀ p ∈ ev, Even (trailEdges p.1).length) →
        ValidSpecSeq S false rest → ValidSpecSeq S false (ev ++ rest) := by
      intro ev rest hev hrest
      induction ev with
      | nil => exact hrest
      | cons p ps ih =>
        exact Or.inl ⟨hev p (List.mem_cons_self ..), ih (fun q hq => hev q (List.mem_cons_of_mem _ hq))⟩
    have hrew : specs = (closedSpecs ++ p1Specs ++ p2Specs) ++ p3Specs := by simp [specs]
    rw [hrew]
    apply hvalid_even_prepend
    · intro p hp
      simp only [List.mem_append] at hp
      rcases hp with (h1 | h2) | h3
      · exact hclosed_even p h1
      · exact hp1_even p h2
      · exact hp2_even p h3
    · exact hvalid_p3 false p3Oriented hp3_odd
  -- Apply `labelSpecs` on `[D + 1, D + b]`!
  let f : Sym2 V → ℕ := labelSpecs (D + 1) (D + b) specs
  have hlen_eq : (specs.flatMap (fun p => trailEdges p.1)).length = (D + b) + 1 - (D + 1) := by
    rw [hspecs_len]; omega
  have ⟨hf_bnd, hf_inj, hf_win⟩ :=
    labelSpecs_properties (D + 1) (D + b) specs (by omega) hspecs_nodup hlen_eq (by omega)
  have hwin_sum := specWindows_sum_invariant S (D + 1) (D + b) false specs hvalid
    (by simp [S]; omega) (by omega) (by omega)
  -- `IsIntervalLabeling H D f`
  have hf_int : IsIntervalLabeling H D f := by
    refine ⟨?_, ?_⟩
    · intro e he
      have hm : e ∈ specs.flatMap (fun p => trailEdges p.1) := by
        rw [← List.mem_toFinset, hspecs_toFinset]; exact he
      exact hf_bnd e hm
    · rw [← hspecs_toFinset]; exact hf_inj
  -- Helper: evaluate `sumOf f (trailEdges vs).toFinset w` for any `(vs, sh, lo', hi') ∈ specWindows`
  have hwin_sumOf : ∀ (vs : List V) (sh : Bool) (lo' hi' : ℕ) (w : V),
      (vs, sh, lo', hi') ∈ specWindows (D + 1) (D + b) specs →
      (trailEdges vs).Nodup →
      sumOf f (trailEdges vs).toFinset w = trailSum (altVal lo' hi' sh) vs w := by
    intro vs sh lo' hi' w hmem hnd
    rw [sumOf_trailEdges_eq vs f w hnd]
    have ⟨_, _, _, _, hval⟩ := hf_win (vs, sh, lo', hi') hmem
    have aux : ∀ (l : List V) (g₁ g₂ : ℕ → ℕ),
        (∀ i < (trailEdges l).length, g₁ i = g₂ i) → trailSum g₁ l w = trailSum g₂ l w := by
      intro l
      induction l with
      | nil => intros; rfl
      | cons a rest ih =>
        intro g₁ g₂ hg
        cases rest with
        | nil => rfl
        | cons b tl =>
          simp only [trailSum]
          rw [hg 0 (by simp [trailEdges])]
          congr 1
          exact ih _ _ (fun i hi => hg (i + 1) (by simpa [trailEdges] using Nat.succ_lt_succ hi))
    exact aux vs _ _ (fun i hi => by simp [hi, f, hval i hi])
  -- Helper: every `p ∈ specs` corresponds to some `(p.1, p.2, lo', hi') ∈ specWindows (D + 1) (D + b) specs`
  have hspec_to_win : ∀ p ∈ specs, ∃ lo' hi', (p.1, p.2, lo', hi') ∈ specWindows (D + 1) (D + b) specs := by
    have aux : ∀ (lo hi : ℕ) (l : List (List V × Bool)) (p : List V × Bool),
        p ∈ l → ∃ lo' hi', (p.1, p.2, lo', hi') ∈ specWindows lo hi l := by
      intro lo hi l
      induction l generalizing lo hi with
      | nil => intro p hp; simp at hp
      | cons hd rest ih =>
        intro p hp
        rcases hd with ⟨vs, sh⟩
        simp only [List.mem_cons] at hp
        rcases hp with rfl | hp'
        · exact ⟨lo, hi, by simp [specWindows]⟩
        · obtain ⟨lo', hi', hm⟩ := ih (lo + loUsed (trailEdges vs).length sh)
            (hi - hiUsed (trailEdges vs).length sh) p hp'
          exact ⟨lo', hi', by simp [specWindows, hm]⟩
    exact aux (D + 1) (D + b) specs
  -- Helper: if `w` lies in an Eulerian component `C`, then `sumOf f H w = sumOf f C w` and `deg H w = deg C w`
  have hcomp_sumOf_eq : ∀ C ∈ edgeComps H, ∀ w, 0 < deg C w →
      sumOf f H w = sumOf f C w := by
    intro C hC w hw
    simp only [edgeComps, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and] at hC
    obtain ⟨⟨r, rfl⟩, _⟩ := hC
    have hhr : (toGraph H).Reachable r w := by
      obtain ⟨e, he⟩ := Finset.card_pos.1 hw
      exact (mem_edgeComp_iff.1 (mem_inc_iff.1 he).1).2 w (mem_inc_iff.1 he).2
    simp [sumOf, edgeComp_inc_eq hhr]
  -- Endpoints helper for a trail (0, 1, or 2 hits at `w`)
  let epListOf : List V → List V := fun t =>
    match t.head?, t.getLast? with
    | some x, some y => [x, y]
    | _, _ => []
  have hepHit_eq_count : ∀ (t : List V) (hne : t ≠ []) (w : V),
      (epListOf t).count w =
        (if w = t.head hne then 1 else 0) + (if w = t.getLast hne then 1 else 0) := by
    intro t hne w
    simp only [epListOf, List.head?_eq_some_head hne, List.getLast?_eq_some_getLast hne,
      List.count_cons, List.count_nil]
    have hcnt : ∀ x : V, (if (x == w) = true then 1 else 0) = (if w = x then 1 else 0) := by
      intro x
      by_cases h : w = x
      · simp [h]
      · have hne' : x ≠ w := fun hx => h hx.symm
        simp [h, hne']
    rw [hcnt, hcnt]
    omega
  -- Open-trail single-trail sum bounds for EVERY `(vs, sh)` in `openSpecs := p1Specs ++ p2Specs ++ p3Specs`!
  let openSpecs : List (List V × Bool) := p1Specs ++ p2Specs ++ p3Specs
  have hopen_one : ∀ p ∈ openSpecs,
      IsTrailIn H p.1 ∧ 2 ≤ p.1.length ∧
      (∀ w ∈ A, internalCount p.1 w * S + (epListOf p.1).count w * (D + 1) ≤
        sumOf f (trailEdges p.1).toFinset w) ∧
      (∀ w ∈ B, sumOf f (trailEdges p.1).toFinset w ≤
        internalCount p.1 w * S + (epListOf p.1).count w * (D + b)) := by
    intro p hp
    have hp_in_specs : p ∈ specs := by
      simp only [specs, openSpecs, List.mem_append] at hp ⊢
      rcases hp with (h1 | h2) | h3
      · exact Or.inl (Or.inl (Or.inr h1))
      · exact Or.inl (Or.inr h2)
      · exact Or.inr h3
    obtain ⟨lo', hi', hwin⟩ := hspec_to_win p hp_in_specs
    have ⟨hlo_ge, hhi_le, hL_le, hlo_le, _⟩ := hf_win (p.1, p.2, lo', hi') hwin
    have ⟨hs_ev, hs_of, hs_ot⟩ := hwin_sum (p.1, p.2, lo', hi') hwin
    -- Prove validity and orientation of `p = (vs, sh)`
    have horient : IsTrailIn H p.1 ∧ 2 ≤ p.1.length ∧
        ((p.1.head? |>.any (· ∈ A)) = true → p.2 = false ∧ lo' + hi' = S) ∧
        ((p.1.head? |>.any (· ∈ B)) = true → p.2 = true ∧
          ((Even (trailEdges p.1).length ∧ lo' + hi' = S) ∨
           (Odd (trailEdges p.1).length ∧ lo' + hi' = S + 1))) := by
      simp only [openSpecs, List.mem_append] at hp
      rcases hp with (hp1 | hp2) | hp3
      · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hp1
        simp only [List.mem_filter] at ht
        have ⟨htH, hlen⟩ := hallOpen_valid t ht.1
        have hne : t ≠ [] := htH.1
        have h1 := ht.2
        simp only [isP1, List.head?_eq_some_head hne, List.getLast?_eq_some_getLast hne,
          decide_eq_true_eq] at h1
        have hev : Even (trailEdges t).length := by
          have ⟨hget, _⟩ := bipartite_trail_getElem hBip t htH.2.2 hlen
          have h0A : t[0]'(by omega) ∈ A := by
            cases t with | nil => exact False.elim (hne rfl) | cons _ _ => exact h1.1
          rw [trailEdges_length, Nat.even_iff]
          by_contra hodd
          have hlB := ((hget (t.length - 1) (by omega)).1 h0A).2 (by omega)
          rw [← List.getLast_eq_getElem hne] at hlB
          exact Finset.disjoint_left.1 hBip.1 h1.2 hlB
        refine ⟨htH, hlen, fun _ => ⟨rfl, hs_ev hev⟩, fun hB => ?_⟩
        simp only [List.head?_eq_some_head hne, Option.any_some, decide_eq_true_eq] at hB
        exact False.elim (Finset.disjoint_left.1 hBip.1 h1.1 hB)
      · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hp2
        simp only [List.mem_filter] at ht
        have ⟨htH, hlen⟩ := hallOpen_valid t ht.1
        have hne : t ≠ [] := htH.1
        have h2 := ht.2
        simp only [isP2, List.head?_eq_some_head hne, List.getLast?_eq_some_getLast hne,
          decide_eq_true_eq] at h2
        have hev : Even (trailEdges t).length := by
          have ⟨hget, _⟩ := bipartite_trail_getElem hBip t htH.2.2 hlen
          have h0B : t[0]'(by omega) ∈ B := by
            cases t with | nil => exact False.elim (hne rfl) | cons _ _ => exact h2.1
          rw [trailEdges_length, Nat.even_iff]
          by_contra hodd
          have hlA := ((hget (t.length - 1) (by omega)).2 h0B).2 (by omega)
          rw [← List.getLast_eq_getElem hne] at hlA
          exact Finset.disjoint_left.1 hBip.1 hlA h2.2
        refine ⟨htH, hlen, fun hA => ?_, fun _ => ⟨rfl, Or.inl ⟨hev, hs_ev hev⟩⟩⟩
        simp only [List.head?_eq_some_head hne, Option.any_some, decide_eq_true_eq] at hA
        exact False.elim (Finset.disjoint_left.1 hBip.1 hA h2.1)
      · -- `p ∈ p3Specs = orientP3 false p3Oriented`
        have horientP3_mem : ∀ (flag : Bool) (ts : List (List V)),
            p ∈ orientP3 flag ts →
            (∃ t ∈ ts, p = (t, false)) ∨ (∃ t ∈ ts, p = (t.reverse, true)) := by
          intro flag ts
          induction ts generalizing flag with
          | nil => intro h; simp [orientP3] at h
          | cons t rest ih =>
            intro h
            cases flag with
            | false =>
              simp only [orientP3, List.mem_cons] at h
              rcases h with rfl | h'
              · exact Or.inl ⟨t, List.mem_cons_self .., rfl⟩
              · rcases ih true h' with ⟨x, hx, heq⟩ | ⟨x, hx, heq⟩
                · exact Or.inl ⟨x, List.mem_cons_of_mem _ hx, heq⟩
                · exact Or.inr ⟨x, List.mem_cons_of_mem _ hx, heq⟩
            | true =>
              simp only [orientP3, List.mem_cons] at h
              rcases h with rfl | h'
              · exact Or.inr ⟨t, List.mem_cons_self .., rfl⟩
              · rcases ih false h' with ⟨x, hx, heq⟩ | ⟨x, hx, heq⟩
                · exact Or.inl ⟨x, List.mem_cons_of_mem _ hx, heq⟩
                · exact Or.inr ⟨x, List.mem_cons_of_mem _ hx, heq⟩
        -- Every `t ∈ p3Oriented` is a valid trail in `H`, length ≥ 2, odd edge-length, starts in `A`, ends in `B`!
        have hp3_info : ∀ t ∈ p3Oriented,
            IsTrailIn H t ∧ 2 ≤ t.length ∧ Odd (trailEdges t).length ∧
            (t.head? |>.any (· ∈ A)) = true ∧ (t.getLast? |>.any (· ∈ B)) = true := by
          intro t ht
          obtain ⟨t₀, ht₀, rfl⟩ := List.mem_map.1 ht
          simp only [List.mem_filter] at ht₀
          have ⟨htH, hlen⟩ := hallOpen_valid t₀ ht₀.1
          have hne : t₀ ≠ [] := htH.1
          have h3 := ht₀.2
          simp only [isP3, List.head?_eq_some_head hne, List.getLast?_eq_some_getLast hne,
            decide_eq_true_eq] at h3
          have hodd0 : Odd (trailEdges t₀).length := by
            have ⟨hget, _⟩ := bipartite_trail_getElem hBip t₀ htH.2.2 hlen
            rw [trailEdges_length, Nat.odd_iff]
            by_contra hev
            rcases h3 with ⟨hA, hB⟩ | ⟨hB, hA⟩
            · have h0A : t₀[0]'(by omega) ∈ A := by
                cases t₀ with | nil => exact False.elim (hne rfl) | cons _ _ => exact hA
              have hlA := ((hget (t₀.length - 1) (by omega)).1 h0A).1 (by omega)
              rw [← List.getLast_eq_getElem hne] at hlA
              exact Finset.disjoint_left.1 hBip.1 hlA hB
            · have h0B : t₀[0]'(by omega) ∈ B := by
                cases t₀ with | nil => exact False.elim (hne rfl) | cons _ _ => exact hB
              have hlB := ((hget (t₀.length - 1) (by omega)).2 h0B).1 (by omega)
              rw [← List.getLast_eq_getElem hne] at hlB
              exact Finset.disjoint_left.1 hBip.1 hA hlB
          dsimp only [orientAB]
          rw [List.head?_eq_some_head hne]
          by_cases hA : t₀.head hne ∈ A
          · simp only [hA, ↓reduceIte]
            have hB : t₀.getLast hne ∈ B := by
              rcases h3 with ⟨_, hB⟩ | ⟨hB, _⟩
              · exact hB
              · exact False.elim (Finset.disjoint_left.1 hBip.1 hA hB)
            refine ⟨htH, hlen, hodd0, ?_, ?_⟩
            · simp [List.head?_eq_some_head hne, hA]
            · simp [List.getLast?_eq_some_getLast hne, hB]
          · simp only [hA, ↓reduceIte]
            have h3' : t₀.head hne ∈ B ∧ t₀.getLast hne ∈ A := by
              rcases h3 with ⟨hA', _⟩ | hBA
              · exact False.elim (hA hA')
              · exact hBA
            have htr : IsTrailIn H t₀.reverse := by
              refine ⟨by simp [hne], ?_, ?_⟩
              · rw [trailEdges_reverse]; exact List.nodup_reverse.2 htH.2.1
              · intro e he; rw [trailEdges_reverse, List.mem_reverse] at he; exact htH.2.2 e he
            refine ⟨htr, by simpa using hlen, by rw [trailEdges_reverse, List.length_reverse]; exact hodd0, ?_, ?_⟩
            · rw [List.head?_reverse, List.getLast?_eq_some_getLast hne]; simp [h3'.2]
            · rw [List.getLast?_reverse, List.head?_eq_some_head hne]; simp [h3'.1]
        rcases horientP3_mem false p3Oriented hp3 with ⟨t, ht, hp_eq⟩ | ⟨t, ht, hp_eq⟩
        · rw [hp_eq] at hs_of hs_ot ⊢
          have ⟨htH, hlen, hodd, hA, _⟩ := hp3_info t ht
          refine ⟨htH, hlen, fun _ => ⟨rfl, hs_of hodd rfl⟩, fun hB => ?_⟩
          cases hth : t.head? with
          | none => simp [hth] at hA
          | some x =>
            simp only [hth, Option.any_some, decide_eq_true_eq] at hA hB
            exact False.elim (Finset.disjoint_left.1 hBip.1 hA hB)
        · rw [hp_eq] at hs_of hs_ot ⊢
          have ⟨htH, hlen, hodd, _, hB⟩ := hp3_info t ht
          have htr : IsTrailIn H t.reverse := by
            refine ⟨by simp [htH.1], ?_, ?_⟩
            · rw [trailEdges_reverse]; exact List.nodup_reverse.2 htH.2.1
            · intro e he; rw [trailEdges_reverse, List.mem_reverse] at he; exact htH.2.2 e he
          have hodd' : Odd (trailEdges t.reverse).length := by
            rw [trailEdges_reverse, List.length_reverse]; exact hodd
          refine ⟨htr, by simpa using hlen, fun hA => ?_, fun _ => ⟨rfl, Or.inr ⟨hodd', hs_ot hodd' rfl⟩⟩⟩
          rw [List.head?_reverse] at hA
          cases htl : t.getLast? with
          | none => simp [htl] at hB
          | some x =>
            simp only [htl, Option.any_some, decide_eq_true_eq] at hA hB
            exact False.elim (Finset.disjoint_left.1 hBip.1 hA hB)
    obtain ⟨hp_t, hp_len, horA, horB⟩ := horient
    have hne : p.1 ≠ [] := hp_t.1
    have hloop_p : ∀ e ∈ trailEdges p.1, ¬ e.IsDiag := fun e he => hloop e (hp_t.2.2 e he)
    have ⟨hget, h0⟩ := bipartite_trail_getElem hBip p.1 hp_t.2.2 hp_len
    have h0_head : p.1.head? = some (p.1[0]'(by omega)) := by
      rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
    have hL_pos : 1 ≤ (trailEdges p.1).length := by rw [trailEdges_length]; omega
    have hval0 : D + 1 ≤ altVal lo' hi' p.2 0 ∧ altVal lo' hi' p.2 0 ≤ D + b := by
      have ⟨h1, h2⟩ := altVal_bounds lo' hi' (trailEdges p.1).length p.2 (by omega) hL_le hlo_le
        (by omega : 0 < (trailEdges p.1).length)
      omega
    have hvalLast : D + 1 ≤ altVal lo' hi' p.2 (p.1.length - 2) ∧
        altVal lo' hi' p.2 (p.1.length - 2) ≤ D + b := by
      have hlt : p.1.length - 2 < (trailEdges p.1).length := by rw [trailEdges_length]; omega
      have ⟨h1, h2⟩ := altVal_bounds lo' hi' (trailEdges p.1).length p.2 (by omega) hL_le hlo_le hlt
      omega
    refine ⟨hp_t, hp_len, ?_, ?_⟩
    · intro w hwA
      rw [hwin_sumOf p.1 p.2 lo' hi' w hwin hp_t.2.1,
        trailSum_eq (altVal lo' hi' p.2) p.1 w hp_len hloop_p,
        hepHit_eq_count p.1 hne w]
      have hint : internalCount p.1 w * S ≤ internalSum (altVal lo' hi' p.2) p.1 w := by
        apply internalSum_ge_of_forall
        intro j hj2 hEq
        have hj_lt : j + 1 < (trailEdges p.1).length := by rw [trailEdges_length]; omega
        rcases h0 with h0A | h0B
        · have ⟨hsh, hsum⟩ := horA (by simp [h0_head, h0A])
          rw [hsh]
          have hj_odd : j % 2 = 1 := by
            by_contra hev
            have hB := ((hget (j + 1) (by omega)).1 h0A).2 (by omega)
            rw [hEq] at hB
            exact Finset.disjoint_left.1 hBip.1 hwA hB
          have hge : j / 2 ≤ hi' := by omega
          rw [altVal_pair_false_odd lo' hi' j hge hj_odd, hsum]
          omega
        · have ⟨hsh, hcases⟩ := horB (by simp [h0_head, h0B])
          rw [hsh]
          have hj_ev : j % 2 = 0 := by
            by_contra hodd
            have hB := ((hget (j + 1) (by omega)).2 h0B).1 (by omega)
            rw [hEq] at hB
            exact Finset.disjoint_left.1 hBip.1 hwA hB
          have hge : j / 2 ≤ hi' := by omega
          rw [altVal_pair_true_even lo' hi' j hge hj_ev]
          rcases hcases with ⟨_, hsum⟩ | ⟨_, hsum⟩ <;> omega
      split_ifs <;> omega
    · intro w hwB
      rw [hwin_sumOf p.1 p.2 lo' hi' w hwin hp_t.2.1,
        trailSum_eq (altVal lo' hi' p.2) p.1 w hp_len hloop_p,
        hepHit_eq_count p.1 hne w]
      have hint : internalSum (altVal lo' hi' p.2) p.1 w ≤ internalCount p.1 w * S := by
        apply internalSum_le_of_forall
        intro j hj2 hEq
        have hj_lt : j + 1 < (trailEdges p.1).length := by rw [trailEdges_length]; omega
        rcases h0 with h0A | h0B
        · have ⟨hsh, hsum⟩ := horA (by simp [h0_head, h0A])
          rw [hsh]
          have hj_ev : j % 2 = 0 := by
            by_contra hodd
            have hA := ((hget (j + 1) (by omega)).1 h0A).1 (by omega)
            rw [hEq] at hA
            exact Finset.disjoint_left.1 hBip.1 hA hwB
          have hge : j / 2 ≤ hi' := by omega
          rw [altVal_pair_false_even lo' hi' j hge hj_ev, hsum]
        · have ⟨hsh, hcases⟩ := horB (by simp [h0_head, h0B])
          rw [hsh]
          have hj_odd : j % 2 = 1 := by
            by_contra hev
            have hA := ((hget (j + 1) (by omega)).2 h0B).2 (by omega)
            rw [hEq] at hA
            exact Finset.disjoint_left.1 hBip.1 hA hwB
          have hge : (j + 1) / 2 ≤ hi' := by omega
          rw [altVal_pair_true_odd lo' hi' j hge hj_odd]
          rcases hcases with ⟨_, hsum⟩ | ⟨_, hsum⟩ <;> omega
      split_ifs <;> omega
  -- Total endpoint count across `openSpecs` at any vertex `w` is `≤ 1`!
  have hopen_ep_nodup : (openSpecs.flatMap (fun p => epListOf p.1)).Nodup := by
    have hperm_ep : (openSpecs.flatMap (fun p => epListOf p.1)).Perm (allOpen.flatMap epListOf) := by
      have hep_rev : ∀ t : List V, (epListOf t.reverse).Perm (epListOf t) := by
        intro t
        simp only [epListOf, List.head?_reverse, List.getLast?_reverse]
        cases t.head? <;> cases t.getLast? <;> try exact List.Perm.refl _
        exact List.Perm.swap _ _ []
      have hp3_ep : (p3Specs.flatMap (fun p => epListOf p.1)).Perm
          ((allOpen.filter isP3).flatMap epListOf) := by
        have h1 : ∀ (flag : Bool) (ts : List (List V)),
            ((orientP3 flag ts).flatMap (fun p => epListOf p.1)).Perm (ts.flatMap epListOf) := by
          intro flag ts
          induction ts generalizing flag with
          | nil => simp [orientP3]
          | cons t rest ih =>
            cases flag with
            | false => exact List.Perm.append_left _ (ih true)
            | true => exact List.Perm.append (hep_rev t) (ih false)
        refine (h1 false p3Oriented).trans ?_
        simp only [p3Oriented, List.flatMap_map]
        have h2 : ∀ ts : List (List V),
            (ts.flatMap (fun t => epListOf (orientAB t))).Perm (ts.flatMap epListOf) := by
          intro ts
          induction ts with
          | nil => simp
          | cons t rest ih =>
            simp only [List.flatMap_cons]
            refine List.Perm.append ?_ ih
            cases hh : t.head? with
            | none => simp only [orientAB, hh]; exact List.Perm.refl _
            | some x =>
              simp only [orientAB, hh]
              split_ifs
              · exact List.Perm.refl _
              · exact hep_rev t
        exact h2 (allOpen.filter isP3)
      have hpart : ((allOpen.filter isP1) ++ (allOpen.filter isP2) ++ (allOpen.filter isP3)).Perm allOpen := by
        have aux : ∀ (ts : List (List V)),
            (∀ t ∈ ts, (isP1 t = true ∧ isP2 t = false ∧ isP3 t = false) ∨
                       (isP1 t = false ∧ isP2 t = true ∧ isP3 t = false) ∨
                       (isP1 t = false ∧ isP2 t = false ∧ isP3 t = true)) →
            ((ts.filter isP1) ++ (ts.filter isP2) ++ (ts.filter isP3)).Perm ts := by
          intro ts
          induction ts with
          | nil => intro _; simp
          | cons t rest ih =>
            intro hc
            have hih := ih (fun x hx => hc x (List.mem_cons_of_mem _ hx))
            rcases hc t (List.mem_cons_self ..) with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
            · simp only [List.filter_cons, h1, h2, h3, ↓reduceIte, Bool.false_eq_true, List.cons_append]
              exact hih.cons t
            · simp only [List.filter_cons, h1, h2, h3, ↓reduceIte, Bool.false_eq_true]
              have hmid : (rest.filter isP1 ++ (t :: rest.filter isP2)) ++ rest.filter isP3 =
                  rest.filter isP1 ++ t :: (rest.filter isP2 ++ rest.filter isP3) := by simp
              rw [hmid]
              exact (List.perm_middle ..).trans
                (by rw [← List.append_assoc]; exact hih.cons t)
            · simp only [List.filter_cons, h1, h2, h3, ↓reduceIte, Bool.false_eq_true]
              exact (List.perm_middle ..).trans (hih.cons t)
        exact aux allOpen hallOpen_class
      simp only [openSpecs, List.flatMap_append]
      have h1 : p1Specs.flatMap (fun p => epListOf p.1) = (allOpen.filter isP1).flatMap epListOf := by
        simp [p1Specs, List.flatMap_map]
      have h2 : p2Specs.flatMap (fun p => epListOf p.1) = (allOpen.filter isP2).flatMap epListOf := by
        simp [p2Specs, List.flatMap_map]
      rw [h1, h2]
      refine (List.Perm.append_left _ hp3_ep).trans ?_
      rw [← List.flatMap_append, ← List.flatMap_append]
      exact perm_flatMap epListOf hpart
    rw [hperm_ep.nodup_iff]
    simp only [allOpen, List.flatMap_assoc]
    have hne_nd : nonEulerComps.Nodup := hallComps_nd.filter _
    have haux : ∀ cs : List (Finset (Sym2 V)), cs.Nodup →
        (∀ C ∈ cs, C ∈ edgeComps H ∧ ∃ w, Odd (deg C w)) →
        (cs.flatMap (fun C => (openTrailsOf C).flatMap epListOf)).Nodup := by
      intro cs
      induction cs with
      | nil => intro _ _; simp
      | cons C rest ih =>
        intro hnd hmem
        simp only [List.nodup_cons] at hnd
        have hC := hmem C (List.mem_cons_self ..)
        have ⟨_, _, _, hepC_nd, hepC_mem⟩ := hopenTrails_spec C hC.1 hC.2
        have hih := ih hnd.2 (fun D hD => hmem D (List.mem_cons_of_mem _ hD))
        simp only [List.flatMap_cons, List.nodup_append]
        refine ⟨hepC_nd, hih, ?_⟩
        intro x hx y hy hEq
        subst hEq
        obtain ⟨D, hD, hxD⟩ := List.mem_flatMap.1 hy
        have hDspec := hmem D (List.mem_cons_of_mem _ hD)
        have ⟨_, _, _, _, hepD_mem⟩ := hopenTrails_spec D hDspec.1 hDspec.2
        have hoddC : Odd (deg C x) := (hepC_mem x).1 hx
        have hoddD : Odd (deg D x) := (hepD_mem x).1 hxD
        have hposC : 0 < deg C x := by obtain ⟨k, hk⟩ := hoddC; omega
        have hposD : 0 < deg D x := by obtain ⟨k, hk⟩ := hoddD; omega
        obtain ⟨e₁, he₁⟩ := Finset.card_pos.1 hposC
        obtain ⟨e₂, he₂⟩ := Finset.card_pos.1 hposD
        have hdisj := edgeComps_pairwiseDisjoint H hC.1 hDspec.1 (fun h => hnd.1 (h ▸ hD))
        -- Both `C` and `D` are edge-components of `H` containing vertex `x`, so they must be equal!
        have hC_eq : C = edgeComp H x := by
          have hCm := hC.1
          simp only [edgeComps, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and] at hCm
          obtain ⟨⟨r, rfl⟩, _⟩ := hCm
          exact edgeComp_eq_of_reachable
            ((mem_edgeComp_iff.1 (mem_inc_iff.1 he₁).1).2 x (mem_inc_iff.1 he₁).2)
        have hD_eq : D = edgeComp H x := by
          have hDm := hDspec.1
          simp only [edgeComps, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and] at hDm
          obtain ⟨⟨r, rfl⟩, _⟩ := hDm
          exact edgeComp_eq_of_reachable
            ((mem_edgeComp_iff.1 (mem_inc_iff.1 he₂).1).2 x (mem_inc_iff.1 he₂).2)
        exact hnd.1 (hC_eq.trans hD_eq.symm ▸ hD)
    exact haux nonEulerComps hne_nd (fun C hC => by
      simp only [nonEulerComps, List.mem_filter, hallComps_mem, decide_eq_true_eq] at hC
      exact hC)
  have hopen_edges_nodup : (openSpecs.flatMap (fun p => trailEdges p.1)).Nodup := by
    have hsub : (openSpecs.flatMap (fun p => trailEdges p.1)).Sublist
        (specs.flatMap (fun p => trailEdges p.1)) := by
      have h1 : specs = closedSpecs ++ openSpecs := by simp [specs, openSpecs, List.append_assoc]
      conv_rhs => rw [h1, List.flatMap_append]
      have hsub_app : ∀ (a b : List (Sym2 V)), b.Sublist (a ++ b) := by
        intro a b
        induction a with
        | nil => exact List.Sublist.refl b
        | cons x xs ih => exact List.Sublist.cons x ih
      exact hsub_app _ _
    exact hspecs_nodup.sublist hsub
  have hnot_euler_eq : ∀ w : V,
      (¬ ∃ C ∈ edgeComps H, (∀ x, Even (deg C x)) ∧ 0 < deg C w) →
      sumOf f H w = (openSpecs.map (fun p => sumOf f (trailEdges p.1).toFinset w)).sum ∧
      deg H w = (openSpecs.map (fun p => deg (trailEdges p.1).toFinset w)).sum := by
    intro w hneul
    have hH_split : H = (closedSpecs.flatMap (fun p => trailEdges p.1)).toFinset ∪
        (openSpecs.flatMap (fun p => trailEdges p.1)).toFinset := by
      rw [← hspecs_toFinset]
      have h1 : specs = closedSpecs ++ openSpecs := by simp [specs, openSpecs, List.append_assoc]
      rw [h1, List.flatMap_append, List.toFinset_append]
    have hdisj_co : Disjoint (closedSpecs.flatMap (fun p => trailEdges p.1)).toFinset
        (openSpecs.flatMap (fun p => trailEdges p.1)).toFinset := by
      have h1 : specs = closedSpecs ++ openSpecs := by simp [specs, openSpecs, List.append_assoc]
      have hnd := hspecs_nodup
      rw [h1, List.flatMap_append, List.nodup_append] at hnd
      rw [Finset.disjoint_left]
      intro e h1' h2'
      exact hnd.2.2 e (List.mem_toFinset.1 h1') e (List.mem_toFinset.1 h2') rfl
    have hclosed_zero_inc : inc (closedSpecs.flatMap (fun p => trailEdges p.1)).toFinset w = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro e he
      rw [mem_inc_iff, List.mem_toFinset, List.mem_flatMap] at he
      obtain ⟨⟨p, hp, hep⟩, hwe⟩ := he
      obtain ⟨C, hC, rfl⟩ := List.mem_map.1 hp
      simp only [eulerComps, List.mem_filter, hallComps_mem, decide_eq_true_eq] at hC
      have ⟨ht, _, _, _, _⟩ := heulerTrail_spec C hC.1 hC.2
      have heC : e ∈ C := ht.2.2 e hep
      exact hneul ⟨C, hC.1, hC.2, Finset.card_pos.2 ⟨e, mem_inc_iff.2 ⟨heC, hwe⟩⟩⟩
    have hclosed_sum0 : sumOf f (closedSpecs.flatMap (fun p => trailEdges p.1)).toFinset w = 0 := by
      simp [sumOf, hclosed_zero_inc]
    have hclosed_deg0 : deg (closedSpecs.flatMap (fun p => trailEdges p.1)).toFinset w = 0 := by
      simp [deg, hclosed_zero_inc]
    have hmap_sum := sumOf_flatMap_trailEdges f (openSpecs.map Prod.fst)
      (by simpa [List.flatMap_map] using hopen_edges_nodup) w
    have hmap_deg := deg_flatMap_trailEdges (openSpecs.map Prod.fst)
      (by simpa [List.flatMap_map] using hopen_edges_nodup) w
    simp only [List.flatMap_map, List.map_map, Function.comp_def] at hmap_sum hmap_deg
    refine ⟨?_, ?_⟩
    · rw [hH_split, sumOf_union f hdisj_co w, hclosed_sum0, Nat.zero_add, hmap_sum]
    · rw [hH_split, deg_union hdisj_co w, hclosed_deg0, Nat.zero_add, hmap_deg]
  -- Now prove the final bounds for every `v ∈ A` and every `u ∈ B`!
  refine ⟨f, hf_int, ?_, ?_⟩
  · -- `v ∈ A`
    intro v hvA
    by_cases heul : ∃ C ∈ edgeComps H, (∀ x, Even (deg C x)) ∧ 0 < deg C v
    · obtain ⟨C, hC, hCev, hCpos⟩ := heul
      have hC_in_eul : C ∈ eulerComps :=
        List.mem_filter.2 ⟨(hallComps_mem C).2 hC, decide_eq_true hCev⟩
      have hp_in : (eulerTrail C, (chooseStart C).2) ∈ specs := by
        simp only [specs, List.mem_append]
        exact Or.inl (Or.inl (Or.inl (List.mem_map.2 ⟨C, hC_in_eul, rfl⟩)))
      obtain ⟨lo', hi', hwin⟩ := hspec_to_win _ hp_in
      have ⟨hlo_ge, hhi_le, hL_le, hlo_le, _⟩ := hf_win _ hwin
      dsimp only at hlo_ge hhi_le hL_le hlo_le
      have ⟨hs_ev, _, _⟩ := hwin_sum _ hwin
      have ⟨htC, hlenC, hhdC, hltC, hcovC⟩ := heulerTrail_spec C hC hCev
      have hneC : eulerTrail C ≠ [] := htC.1
      have hsubH : ∀ e ∈ trailEdges (eulerTrail C), e ∈ H := fun e he => hC_sub C hC (htC.2.2 e he)
      have hloopC : ∀ e ∈ trailEdges (eulerTrail C), ¬ e.IsDiag := fun e he => hloop e (hsubH e he)
      have hevL : Even (trailEdges (eulerTrail C)).length :=
        bipartite_closed_trail_even_length hBip _ hsubH hlenC (by rw [hhdC, hltC])
      have hsum_lh : lo' + hi' = S := hs_ev hevL
      have hhead_v : ∀ h, (eulerTrail C).head h = (chooseStart C).1 := fun _ => by
        rw [List.head?_eq_some_head hneC] at hhdC; exact Option.some.inj hhdC
      have hlast_v : ∀ h, (eulerTrail C).getLast h = (chooseStart C).1 := fun _ => by
        rw [List.getLast?_eq_some_getLast hneC] at hltC; exact Option.some.inj hltC
      have hdeg_eq : deg H v = deg C v := (hC_deg_eq C hC v hCpos).symm
      have hdeg_C : deg C v =
          (if v = (chooseStart C).1 then 1 else 0) + (if v = (chooseStart C).1 then 1 else 0) +
          2 * internalCount (eulerTrail C) v := by
        conv_lhs => rw [← hcovC]
        rw [deg_trailEdges_eq (eulerTrail C) v hlenC htC.2.1 hloopC, hhead_v, hlast_v]
      have hsum_v : sumOf f H v =
          (if v = (chooseStart C).1 then altVal lo' hi' (chooseStart C).2 0 else 0) +
          (if v = (chooseStart C).1 then altVal lo' hi' (chooseStart C).2 ((eulerTrail C).length - 2) else 0) +
          internalSum (altVal lo' hi' (chooseStart C).2) (eulerTrail C) v := by
        rw [hcomp_sumOf_eq C hC v hCpos]
        conv_lhs => rw [← hcovC]
        rw [hwin_sumOf _ _ lo' hi' v hwin htC.2.1,
          trailSum_eq (altVal lo' hi' (chooseStart C).2) (eulerTrail C) v hlenC hloopC,
          hhead_v, hlast_v]
      have ⟨hget, h0⟩ := bipartite_trail_getElem hBip (eulerTrail C) hsubH hlenC
      have h0_eq : (eulerTrail C)[0]'(by omega) = (chooseStart C).1 := by
        rw [← hhead_v hneC, List.head_eq_getElem_zero]
      rcases h0 with h0A | h0B
      · -- `u₀ ∈ A`, so `sh = false`!
        have hsh : (chooseStart C).2 = false := (hStart C hC hCev).2 (by rwa [← h0_eq])
        have hint : internalCount (eulerTrail C) v * (S + 1) ≤
            internalSum (altVal lo' hi' false) (eulerTrail C) v := by
          apply internalSum_ge_of_forall
          intro j hj2 hEq
          have hj_lt : j + 1 < (trailEdges (eulerTrail C)).length := by rw [trailEdges_length]; omega
          have hj_odd : j % 2 = 1 := by
            by_contra hev
            have hB := ((hget (j + 1) (by omega)).1 h0A).2 (by omega)
            rw [hEq] at hB
            exact Finset.disjoint_left.1 hBip.1 hvA hB
          have hge : j / 2 ≤ hi' := by omega
          rw [altVal_pair_false_odd lo' hi' j hge hj_odd, hsum_lh]
        by_cases hvu : v = (chooseStart C).1
        · left
          refine ⟨C, hC, hCev, ?_, ?_⟩
          · exact Prod.ext hvu.symm hsh
          · rw [hsum_v, hsh, hdeg_eq, hdeg_C]
            simp only [hvu, ↓reduceIte]
            have hL_pos : 1 ≤ (trailEdges (eulerTrail C)).length := by rw [trailEdges_length]; omega
            have h0_ge : D + 1 ≤ altVal lo' hi' false 0 := by
              have := (altVal_bounds lo' hi' _ false (by omega) hL_le hlo_le (by omega : 0 < (trailEdges (eulerTrail C)).length)).1
              omega
            have hl_ge : D + 1 ≤ altVal lo' hi' false ((eulerTrail C).length - 2) := by
              have hlt : (eulerTrail C).length - 2 < (trailEdges (eulerTrail C)).length := by
                rw [trailEdges_length]; omega
              have := (altVal_bounds lo' hi' _ false (by omega) hL_le hlo_le hlt).1
              omega
            have hdiv : (1 + 1 + 2 * internalCount (eulerTrail C) (chooseStart C).1) / 2 - 1 =
                internalCount (eulerTrail C) (chooseStart C).1 := by omega
            rw [hdiv, ← hvu]
            omega
        · right; left
          refine ⟨by rw [hdeg_eq]; exact hCev v, ?_⟩
          rw [hsum_v, hsh, hdeg_eq, hdeg_C]
          simp only [hvu, ↓reduceIte, Nat.zero_add]
          have hdiv : (2 * internalCount (eulerTrail C) v) / 2 = internalCount (eulerTrail C) v := by omega
          rw [hdiv]
          have hmono : internalCount (eulerTrail C) v * S ≤
              internalCount (eulerTrail C) v * (S + 1) := Nat.mul_le_mul_left _ (by omega)
          omega
      · -- `u₀ ∈ B`, so `v ≠ u₀` (since `v ∈ A` and `Disjoint A B`)!
        have hvu : v ≠ (chooseStart C).1 := by
          intro hEq; rw [← h0_eq] at hEq
          exact Finset.disjoint_left.1 hBip.1 hvA (hEq ▸ h0B)
        right; left
        refine ⟨by rw [hdeg_eq]; exact hCev v, ?_⟩
        rw [hsum_v, hdeg_eq, hdeg_C]
        simp only [hvu, ↓reduceIte, Nat.zero_add]
        have hdiv : (2 * internalCount (eulerTrail C) v) / 2 = internalCount (eulerTrail C) v := by omega
        rw [hdiv]
        apply internalSum_ge_of_forall
        intro j hj2 hEq
        have hj_lt : j + 1 < (trailEdges (eulerTrail C)).length := by rw [trailEdges_length]; omega
        have hj_ev : j % 2 = 0 := by
          by_contra hodd
          have hB := ((hget (j + 1) (by omega)).2 h0B).1 (by omega)
          rw [hEq] at hB
          exact Finset.disjoint_left.1 hBip.1 hvA hB
        cases hsh : (chooseStart C).2
        · rw [altVal_pair_false_even lo' hi' j (by omega) hj_ev, hsum_lh]
        · rw [altVal_pair_true_even lo' hi' j (by omega) hj_ev, hsum_lh]
    · -- `v ∈ A` not in any Eulerian component
      have ⟨hsum_open, hdeg_open⟩ := hnot_euler_eq v heul
      have htot_ep : (openSpecs.map (fun p => (epListOf p.1).count v)).sum ≤ 1 := by
        have hcnt : (openSpecs.map (fun p => (epListOf p.1).count v)).sum =
            (openSpecs.flatMap (fun p => epListOf p.1)).count v := by
          clear hopen_ep_nodup
          induction openSpecs with
          | nil => simp
          | cons hd tl ih => simp [List.count_append, ih]
        rw [hcnt]
        exact List.nodup_iff_count_le_one.1 hopen_ep_nodup v
      have htot_deg : (openSpecs.map (fun p => deg (trailEdges p.1).toFinset v)).sum =
          (openSpecs.map (fun p => (epListOf p.1).count v)).sum +
          2 * (openSpecs.map (fun p => internalCount p.1 v)).sum := by
        have haux : ∀ l : List (List V × Bool),
            (∀ p ∈ l, IsTrailIn H p.1 ∧ 2 ≤ p.1.length) →
            (l.map (fun p => deg (trailEdges p.1).toFinset v)).sum =
            (l.map (fun p => (epListOf p.1).count v)).sum +
            2 * (l.map (fun p => internalCount p.1 v)).sum := by
          intro l
          induction l with
          | nil => intro _; simp
          | cons hd tl ih =>
            intro hl
            have ⟨ht, hlen⟩ := hl hd (List.mem_cons_self ..)
            have hih := ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))
            simp only [List.map_cons, List.sum_cons]
            rw [deg_trailEdges_eq hd.1 v hlen ht.2.1 (fun e he => hloop e (ht.2.2 e he)),
              ← hepHit_eq_count hd.1 ht.1 v, hih]
            omega
        exact haux openSpecs (fun p hp => let h := hopen_one p hp; ⟨h.1, h.2.1⟩)
      have htot_sum : (openSpecs.map (fun p => internalCount p.1 v)).sum * S +
          (openSpecs.map (fun p => (epListOf p.1).count v)).sum * (D + 1) ≤
          (openSpecs.map (fun p => sumOf f (trailEdges p.1).toFinset v)).sum := by
        have haux : ∀ l : List (List V × Bool),
            (∀ p ∈ l, internalCount p.1 v * S + (epListOf p.1).count v * (D + 1) ≤
              sumOf f (trailEdges p.1).toFinset v) →
            (l.map (fun p => internalCount p.1 v)).sum * S +
            (l.map (fun p => (epListOf p.1).count v)).sum * (D + 1) ≤
            (l.map (fun p => sumOf f (trailEdges p.1).toFinset v)).sum := by
          intro l
          induction l with
          | nil => intro _; simp
          | cons hd tl ih =>
            intro hl
            have h1 := hl hd (List.mem_cons_self ..)
            have h2 := ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))
            simp only [List.map_cons, List.sum_cons]
            have hm1 : (internalCount hd.1 v + (tl.map (fun p => internalCount p.1 v)).sum) * S =
                internalCount hd.1 v * S + (tl.map (fun p => internalCount p.1 v)).sum * S := by ring
            have hm2 : ((epListOf hd.1).count v + (tl.map (fun p => (epListOf p.1).count v)).sum) * (D + 1) =
                (epListOf hd.1).count v * (D + 1) +
                (tl.map (fun p => (epListOf p.1).count v)).sum * (D + 1) := by ring
            omega
        exact haux openSpecs (fun p hp => (hopen_one p hp).2.2.1 v hvA)
      rw [hdeg_open, htot_deg, hsum_open]
      by_cases hep0 : (openSpecs.map (fun p => (epListOf p.1).count v)).sum = 0
      · right; left
        rw [hep0] at htot_sum ⊢
        refine ⟨⟨(openSpecs.map (fun p => internalCount p.1 v)).sum, by omega⟩, ?_⟩
        have hdiv : (0 + 2 * (openSpecs.map (fun p => internalCount p.1 v)).sum) / 2 =
            (openSpecs.map (fun p => internalCount p.1 v)).sum := by omega
        rw [hdiv]
        omega
      · have hep1 : (openSpecs.map (fun p => (epListOf p.1).count v)).sum = 1 := by omega
        right; right
        rw [hep1] at htot_sum ⊢
        refine ⟨⟨(openSpecs.map (fun p => internalCount p.1 v)).sum, by omega⟩, ?_⟩
        have hdiv : (1 + 2 * (openSpecs.map (fun p => internalCount p.1 v)).sum) / 2 =
            (openSpecs.map (fun p => internalCount p.1 v)).sum := by omega
        rw [hdiv]
        omega
  · -- `u ∈ B`
    intro u huB
    by_cases heul : ∃ C ∈ edgeComps H, (∀ x, Even (deg C x)) ∧ 0 < deg C u
    · obtain ⟨C, hC, hCev, hCpos⟩ := heul
      have hC_in_eul : C ∈ eulerComps :=
        List.mem_filter.2 ⟨(hallComps_mem C).2 hC, decide_eq_true hCev⟩
      have hp_in : (eulerTrail C, (chooseStart C).2) ∈ specs := by
        simp only [specs, List.mem_append]
        exact Or.inl (Or.inl (Or.inl (List.mem_map.2 ⟨C, hC_in_eul, rfl⟩)))
      obtain ⟨lo', hi', hwin⟩ := hspec_to_win _ hp_in
      have ⟨hlo_ge, hhi_le, hL_le, hlo_le, _⟩ := hf_win _ hwin
      dsimp only at hlo_ge hhi_le hL_le hlo_le
      have ⟨hs_ev, _, _⟩ := hwin_sum _ hwin
      have ⟨htC, hlenC, hhdC, hltC, hcovC⟩ := heulerTrail_spec C hC hCev
      have hneC : eulerTrail C ≠ [] := htC.1
      have hsubH : ∀ e ∈ trailEdges (eulerTrail C), e ∈ H := fun e he => hC_sub C hC (htC.2.2 e he)
      have hloopC : ∀ e ∈ trailEdges (eulerTrail C), ¬ e.IsDiag := fun e he => hloop e (hsubH e he)
      have hevL : Even (trailEdges (eulerTrail C)).length :=
        bipartite_closed_trail_even_length hBip _ hsubH hlenC (by rw [hhdC, hltC])
      have hsum_lh : lo' + hi' = S := hs_ev hevL
      have hhead_u : ∀ h, (eulerTrail C).head h = (chooseStart C).1 := fun _ => by
        rw [List.head?_eq_some_head hneC] at hhdC; exact Option.some.inj hhdC
      have hlast_u : ∀ h, (eulerTrail C).getLast h = (chooseStart C).1 := fun _ => by
        rw [List.getLast?_eq_some_getLast hneC] at hltC; exact Option.some.inj hltC
      have hdeg_eq : deg H u = deg C u := (hC_deg_eq C hC u hCpos).symm
      have hdeg_C : deg C u =
          (if u = (chooseStart C).1 then 1 else 0) + (if u = (chooseStart C).1 then 1 else 0) +
          2 * internalCount (eulerTrail C) u := by
        conv_lhs => rw [← hcovC]
        rw [deg_trailEdges_eq (eulerTrail C) u hlenC htC.2.1 hloopC, hhead_u, hlast_u]
      have hsum_u : sumOf f H u =
          (if u = (chooseStart C).1 then altVal lo' hi' (chooseStart C).2 0 else 0) +
          (if u = (chooseStart C).1 then altVal lo' hi' (chooseStart C).2 ((eulerTrail C).length - 2) else 0) +
          internalSum (altVal lo' hi' (chooseStart C).2) (eulerTrail C) u := by
        rw [hcomp_sumOf_eq C hC u hCpos]
        conv_lhs => rw [← hcovC]
        rw [hwin_sumOf _ _ lo' hi' u hwin htC.2.1,
          trailSum_eq (altVal lo' hi' (chooseStart C).2) (eulerTrail C) u hlenC hloopC,
          hhead_u, hlast_u]
      have ⟨hget, h0⟩ := bipartite_trail_getElem hBip (eulerTrail C) hsubH hlenC
      have h0_eq : (eulerTrail C)[0]'(by omega) = (chooseStart C).1 := by
        rw [← hhead_u hneC, List.head_eq_getElem_zero]
      rcases h0 with h0A | h0B
      · -- `u₀ ∈ A`, so `u ≠ u₀`, `sh = false`, internal pairs at `B` are `= S`!
        have hsh : (chooseStart C).2 = false := (hStart C hC hCev).2 (by rwa [← h0_eq])
        have huu : u ≠ (chooseStart C).1 := by
          intro hEq; rw [← h0_eq] at hEq
          exact Finset.disjoint_left.1 hBip.1 (hEq ▸ h0A) huB
        right; right; left
        refine ⟨by rw [hdeg_eq]; exact hCev u, ?_⟩
        rw [hsum_u, hsh, hdeg_eq, hdeg_C]
        simp only [huu, ↓reduceIte, Nat.zero_add]
        have hdiv : (2 * internalCount (eulerTrail C) u) / 2 = internalCount (eulerTrail C) u := by omega
        rw [hdiv]
        apply internalSum_le_of_forall
        intro j hj2 hEq
        have hj_lt : j + 1 < (trailEdges (eulerTrail C)).length := by rw [trailEdges_length]; omega
        have hj_ev : j % 2 = 0 := by
          by_contra hodd
          have hA := ((hget (j + 1) (by omega)).1 h0A).1 (by omega)
          rw [hEq] at hA
          exact Finset.disjoint_left.1 hBip.1 hA huB
        rw [altVal_pair_false_even lo' hi' j (by omega) hj_ev, hsum_lh]
      · -- `u₀ ∈ B`! Split on `sh = true` vs `sh = false`!
        cases hsh : (chooseStart C).2
        · -- Bad component case: `u₀ ∈ B`, `sh = false`!
          right; left
          refine ⟨C, hC, hCev, by rwa [← h0_eq], hsh, hCpos, ?_⟩
          have hint : internalSum (altVal lo' hi' false) (eulerTrail C) u ≤
              internalCount (eulerTrail C) u * (S + 1) := by
            apply internalSum_le_of_forall
            intro j hj2 hEq
            have hj_lt : j + 1 < (trailEdges (eulerTrail C)).length := by rw [trailEdges_length]; omega
            have hj_odd : j % 2 = 1 := by
              by_contra hev
              have hA := ((hget (j + 1) (by omega)).2 h0B).2 (by omega)
              rw [hEq] at hA
              exact Finset.disjoint_left.1 hBip.1 hA huB
            rw [altVal_pair_false_odd lo' hi' j (by omega) hj_odd, hsum_lh]
          rw [hsum_u, hsh, hdeg_eq, hdeg_C]
          by_cases huu : u = (chooseStart C).1
          · simp only [huu, ↓reduceIte]
            have hdiv : (1 + 1 + 2 * internalCount (eulerTrail C) (chooseStart C).1) / 2 =
                1 + internalCount (eulerTrail C) (chooseStart C).1 := by omega
            rw [hdiv]
            have hwrap : altVal lo' hi' false 0 + altVal lo' hi' false ((eulerTrail C).length - 2) ≤ S + 1 := by
              have hL_ev : ((eulerTrail C).length - 1) % 2 = 0 := by
                rw [← trailEdges_length]; exact Nat.even_iff.1 hevL
              have hmod : ((eulerTrail C).length - 2) % 2 = 1 := by omega
              simp only [altVal, Bool.false_eq_true, ↓reduceIte, Nat.zero_mod, Nat.zero_div,
                Nat.add_zero, hmod, Nat.one_ne_zero]
              omega
            have hmul : (1 + internalCount (eulerTrail C) (chooseStart C).1) * (S + 1) =
                (S + 1) + internalCount (eulerTrail C) (chooseStart C).1 * (S + 1) := by ring
            rw [hmul, ← huu]
            omega
          · simp only [huu, ↓reduceIte, Nat.zero_add]
            have hdiv : (2 * internalCount (eulerTrail C) u) / 2 = internalCount (eulerTrail C) u := by omega
            rw [hdiv]
            exact hint
        · -- Non-bad component starting at `u₀ ∈ B` with `sh = true`!
          have hint : internalSum (altVal lo' hi' true) (eulerTrail C) u ≤
              internalCount (eulerTrail C) u * (S - 1) := by
            apply internalSum_le_of_forall
            intro j hj2 hEq
            have hj_lt : j + 1 < (trailEdges (eulerTrail C)).length := by rw [trailEdges_length]; omega
            have hj_odd : j % 2 = 1 := by
              by_contra hev
              have hA := ((hget (j + 1) (by omega)).2 h0B).2 (by omega)
              rw [hEq] at hA
              exact Finset.disjoint_left.1 hBip.1 hA huB
            rw [altVal_pair_true_odd lo' hi' j (by omega) hj_odd, hsum_lh]
          by_cases huu : u = (chooseStart C).1
          · left
            refine ⟨C, hC, hCev, Prod.ext huu.symm hsh, ?_⟩
            rw [hsum_u, hsh, hdeg_eq, hdeg_C]
            simp only [huu, ↓reduceIte]
            have hL_pos : 1 ≤ (trailEdges (eulerTrail C)).length := by rw [trailEdges_length]; omega
            have h0_le : altVal lo' hi' true 0 ≤ D + b := by
              have := (altVal_bounds lo' hi' _ true (by omega) hL_le hlo_le (by omega : 0 < (trailEdges (eulerTrail C)).length)).2
              omega
            have hl_le : altVal lo' hi' true ((eulerTrail C).length - 2) ≤ D + b := by
              have hlt : (eulerTrail C).length - 2 < (trailEdges (eulerTrail C)).length := by
                rw [trailEdges_length]; omega
              have := (altVal_bounds lo' hi' _ true (by omega) hL_le hlo_le hlt).2
              omega
            have hdiv : (1 + 1 + 2 * internalCount (eulerTrail C) (chooseStart C).1) / 2 - 1 =
                internalCount (eulerTrail C) (chooseStart C).1 := by omega
            rw [hdiv, ← huu]
            omega
          · right; right; left
            refine ⟨by rw [hdeg_eq]; exact hCev u, ?_⟩
            rw [hsum_u, hsh, hdeg_eq, hdeg_C]
            simp only [huu, ↓reduceIte, Nat.zero_add]
            have hdiv : (2 * internalCount (eulerTrail C) u) / 2 = internalCount (eulerTrail C) u := by omega
            rw [hdiv]
            have hmono : internalCount (eulerTrail C) u * (S - 1) ≤
                internalCount (eulerTrail C) u * S := Nat.mul_le_mul_left _ (by omega)
            omega
    · -- `u ∈ B` not in any Eulerian component
      have ⟨hsum_open, hdeg_open⟩ := hnot_euler_eq u heul
      have htot_ep : (openSpecs.map (fun p => (epListOf p.1).count u)).sum ≤ 1 := by
        have hcnt : (openSpecs.map (fun p => (epListOf p.1).count u)).sum =
            (openSpecs.flatMap (fun p => epListOf p.1)).count u := by
          clear hopen_ep_nodup
          induction openSpecs with
          | nil => simp
          | cons hd tl ih => simp [List.count_append, ih]
        rw [hcnt]
        exact List.nodup_iff_count_le_one.1 hopen_ep_nodup u
      have htot_deg : (openSpecs.map (fun p => deg (trailEdges p.1).toFinset u)).sum =
          (openSpecs.map (fun p => (epListOf p.1).count u)).sum +
          2 * (openSpecs.map (fun p => internalCount p.1 u)).sum := by
        have haux : ∀ l : List (List V × Bool),
            (∀ p ∈ l, IsTrailIn H p.1 ∧ 2 ≤ p.1.length) →
            (l.map (fun p => deg (trailEdges p.1).toFinset u)).sum =
            (l.map (fun p => (epListOf p.1).count u)).sum +
            2 * (l.map (fun p => internalCount p.1 u)).sum := by
          intro l
          induction l with
          | nil => intro _; simp
          | cons hd tl ih =>
            intro hl
            have ⟨ht, hlen⟩ := hl hd (List.mem_cons_self ..)
            have hih := ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))
            simp only [List.map_cons, List.sum_cons]
            rw [deg_trailEdges_eq hd.1 u hlen ht.2.1 (fun e he => hloop e (ht.2.2 e he)),
              ← hepHit_eq_count hd.1 ht.1 u, hih]
            omega
        exact haux openSpecs (fun p hp => let h := hopen_one p hp; ⟨h.1, h.2.1⟩)
      have htot_sum : (openSpecs.map (fun p => sumOf f (trailEdges p.1).toFinset u)).sum ≤
          (openSpecs.map (fun p => internalCount p.1 u)).sum * S +
          (openSpecs.map (fun p => (epListOf p.1).count u)).sum * (D + b) := by
        have haux : ∀ l : List (List V × Bool),
            (∀ p ∈ l, sumOf f (trailEdges p.1).toFinset u ≤
              internalCount p.1 u * S + (epListOf p.1).count u * (D + b)) →
            (l.map (fun p => sumOf f (trailEdges p.1).toFinset u)).sum ≤
            (l.map (fun p => internalCount p.1 u)).sum * S +
            (l.map (fun p => (epListOf p.1).count u)).sum * (D + b) := by
          intro l
          induction l with
          | nil => intro _; simp
          | cons hd tl ih =>
            intro hl
            have h1 := hl hd (List.mem_cons_self ..)
            have h2 := ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))
            simp only [List.map_cons, List.sum_cons]
            have hm1 : (internalCount hd.1 u + (tl.map (fun p => internalCount p.1 u)).sum) * S =
                internalCount hd.1 u * S + (tl.map (fun p => internalCount p.1 u)).sum * S := by ring
            have hm2 : ((epListOf hd.1).count u + (tl.map (fun p => (epListOf p.1).count u)).sum) * (D + b) =
                (epListOf hd.1).count u * (D + b) +
                (tl.map (fun p => (epListOf p.1).count u)).sum * (D + b) := by ring
            omega
        exact haux openSpecs (fun p hp => (hopen_one p hp).2.2.2 u huB)
      rw [hdeg_open, htot_deg, hsum_open]
      by_cases hep0 : (openSpecs.map (fun p => (epListOf p.1).count u)).sum = 0
      · right; right; left
        rw [hep0] at htot_sum ⊢
        refine ⟨⟨(openSpecs.map (fun p => internalCount p.1 u)).sum, by omega⟩, ?_⟩
        have hdiv : (0 + 2 * (openSpecs.map (fun p => internalCount p.1 u)).sum) / 2 =
            (openSpecs.map (fun p => internalCount p.1 u)).sum := by omega
        rw [hdiv]
        omega
      · have hep1 : (openSpecs.map (fun p => (epListOf p.1).count u)).sum = 1 := by omega
        right; right; right
        rw [hep1] at htot_sum ⊢
        refine ⟨⟨(openSpecs.map (fun p => internalCount p.1 u)).sum, by omega⟩, ?_⟩
        have hdiv : (1 + 2 * (openSpecs.map (fun p => internalCount p.1 u)).sum) / 2 =
            (openSpecs.map (fun p => internalCount p.1 u)).sum := by omega
        rw [hdiv]
        omega

end BipartiteLabeling

section LevelScheme

variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]

/-- Cumulative number of edges in BFS levels strictly deeper than `i`. -/
def BFSDecomp.baseOffset (B : BFSDecomp G) (i : ℕ) : ℕ :=
  ∑ j ∈ Finset.Ioc i B.depth, ((B.innerEdges j).card + (B.betweenEdges j).card)

lemma BFSDecomp.baseOffset_depth (B : BFSDecomp G) : B.baseOffset B.depth = 0 := by
  simp [BFSDecomp.baseOffset]

lemma BFSDecomp.baseOffset_step (B : BFSDecomp G) {i : ℕ} (hi : i < B.depth) :
    B.baseOffset i =
      B.baseOffset (i + 1) + (B.innerEdges (i + 1)).card + (B.betweenEdges (i + 1)).card := by
  have hIoc : Finset.Ioc i B.depth = insert (i + 1) (Finset.Ioc (i + 1) B.depth) := by
    ext j
    simp only [Finset.mem_Ioc, Finset.mem_insert]
    omega
  have hnot : i + 1 ∉ Finset.Ioc (i + 1) B.depth := by simp
  unfold BFSDecomp.baseOffset
  rw [hIoc, Finset.sum_insert hnot]
  omega

lemma BFSDecomp.betweenEdges_bipartite (B : BFSDecomp G) {i : ℕ} (hi : 1 ≤ i) :
    IsBipartite (B.layer (i - 1)) (B.layer i) (B.betweenEdges i) := by
  refine ⟨?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro u h1 h2
    simp only [BFSDecomp.layer, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    omega
  · intro e he
    induction e using Sym2.ind with
    | _ u v =>
      simp only [BFSDecomp.betweenEdges, Finset.mem_filter] at he
      obtain ⟨a, ha, hla⟩ := he.2.1
      obtain ⟨b, hb, hlb⟩ := he.2.2
      simp only [Sym2.mem_iff] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · omega
      · exact ⟨a, by simp [BFSDecomp.layer, hla], b, by simp [BFSDecomp.layer, hlb], rfl⟩
      · exact ⟨a, by simp [BFSDecomp.layer, hla], b, by simp [BFSDecomp.layer, hlb], Sym2.eq_swap⟩
      · omega

lemma BFSDecomp.betweenEdges_gt_depth (B : BFSDecomp G) {i : ℕ} (hi : B.depth < i) :
    B.betweenEdges i = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro e he
  simp only [BFSDecomp.betweenEdges, Finset.mem_filter] at he
  obtain ⟨v, _, hlv⟩ := he.2.2
  have := B.level_le_depth v
  omega

lemma BFSDecomp.innerEdges_gt_depth (B : BFSDecomp G) {i : ℕ} (hi : B.depth < i) :
    B.innerEdges i = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro e he
  induction e using Sym2.ind with
  | _ u v =>
    simp only [BFSDecomp.innerEdges, Finset.mem_filter] at he
    have := he.2 u (Sym2.mem_mk_left u v)
    have := B.level_le_depth u
    omega

lemma BFSDecomp.edgeFinset_eq_biUnion (B : BFSDecomp G) :
    G.edgeFinset =
      (Finset.Icc 1 B.depth).biUnion (fun i => B.innerEdges i ∪ B.betweenEdges i) := by
  ext e
  simp only [Finset.mem_biUnion, Finset.mem_union]
  constructor
  · intro he
    exact B.edge_classify he
  · rintro ⟨i, _, h1 | h2⟩
    · exact (Finset.mem_filter.1 h1).1
    · exact (Finset.mem_filter.1 h2).1

lemma BFSDecomp.baseOffset_zero (B : BFSDecomp G) : B.baseOffset 0 = G.edgeFinset.card := by
  have hIoc : Finset.Ioc 0 B.depth = Finset.Icc 1 B.depth := by
    ext j; simp only [Finset.mem_Ioc, Finset.mem_Icc]; omega
  rw [BFSDecomp.baseOffset, hIoc, B.edgeFinset_eq_biUnion]
  symm
  rw [Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.card_union_of_disjoint (B.disjoint_inner_between i i (Finset.mem_Icc.1 hi).1)]
  · intro i hi j hj hij
    rw [Finset.mem_coe, Finset.mem_Icc] at hi hj
    dsimp only [Function.onFun]
    rw [Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right]
    exact ⟨⟨B.disjoint_inner_inner hij, B.disjoint_inner_between i j hj.1⟩,
           ⟨(B.disjoint_inner_between j i hi.1).symm, B.disjoint_between_between hi.1 hj.1 hij⟩⟩

/-- Every edge incident to `u ∈ B.layer i` (`i ≥ 1`) lies in `betweenEdges i`, `innerEdges i`,
or `betweenEdges (i + 1)`. -/
lemma BFSDecomp.mem_inc_layer_classify (B : BFSDecomp G) {i : ℕ} (hi : 1 ≤ i)
    {u : Fin n} (hu : u ∈ B.layer i) {e : Sym2 (Fin n)} (he : e ∈ inc G.edgeFinset u) :
    e ∈ B.betweenEdges i ∨ e ∈ B.innerEdges i ∨ e ∈ B.betweenEdges (i + 1) := by
  rw [mem_inc_iff] at he
  have hlu : B.level u = i := (Finset.mem_filter.1 hu).2
  induction e using Sym2.ind with
  | _ a b =>
    have hadj : G.Adj a b := (G.mem_edgeFinset).1 he.1
    have ⟨hd1, hd2⟩ := B.adj_level_diff a b hadj
    have hmem : u = a ∨ u = b := by simpa [Sym2.mem_iff] using he.2
    rcases hmem with rfl | rfl
    · by_cases hEq : B.level u = B.level b
      · right; left
        refine Finset.mem_filter.2 ⟨he.1, fun w hw => ?_⟩
        simp only [Sym2.mem_iff] at hw
        rcases hw with rfl | rfl <;> omega
      · rcases lt_or_gt_of_ne hEq with hlt | hgt
        · right; right
          refine Finset.mem_filter.2 ⟨he.1, ⟨u, Sym2.mem_mk_left _ _, by omega⟩,
            ⟨b, Sym2.mem_mk_right _ _, by omega⟩⟩
        · left
          refine Finset.mem_filter.2 ⟨he.1, ⟨b, Sym2.mem_mk_right _ _, by omega⟩,
            ⟨u, Sym2.mem_mk_left _ _, by omega⟩⟩
    · by_cases hEq : B.level a = B.level u
      · right; left
        refine Finset.mem_filter.2 ⟨he.1, fun w hw => ?_⟩
        simp only [Sym2.mem_iff] at hw
        rcases hw with rfl | rfl <;> omega
      · rcases lt_or_gt_of_ne hEq with hlt | hgt
        · left
          refine Finset.mem_filter.2 ⟨he.1, ⟨a, Sym2.mem_mk_left _ _, by omega⟩,
            ⟨u, Sym2.mem_mk_right _ _, by omega⟩⟩
        · right; right
          refine Finset.mem_filter.2 ⟨he.1, ⟨u, Sym2.mem_mk_right _ _, by omega⟩,
            ⟨a, Sym2.mem_mk_left _ _, by omega⟩⟩

/-- Every edge incident to `B.root` belongs to `B.betweenEdges 1`. -/
lemma BFSDecomp.inc_root_eq_betweenEdges_one (B : BFSDecomp G) :
    inc G.edgeFinset B.root = B.betweenEdges 1 := by
  ext e
  induction e using Sym2.ind with
  | _ a b =>
    simp only [mem_inc_iff, BFSDecomp.betweenEdges, Finset.mem_filter, Sym2.mem_iff]
    constructor
    · rintro ⟨he, ha | hb⟩
      · have hadj : G.Adj a b := (G.mem_edgeFinset).1 he
        have ⟨_, h2⟩ := B.adj_level_diff a b hadj
        have hla : B.level a = 0 := (B.level_zero_iff a).2 ha.symm
        have hlb_ne0 : B.level b ≠ 0 := fun h => G.ne_of_adj hadj (((B.level_zero_iff b).1 h).trans ha).symm
        exact ⟨he, ⟨a, by simp, by omega⟩, ⟨b, by simp, by omega⟩⟩
      · have hadj : G.Adj a b := (G.mem_edgeFinset).1 he
        have ⟨h1, _⟩ := B.adj_level_diff a b hadj
        have hlb : B.level b = 0 := (B.level_zero_iff b).2 hb.symm
        have hla_ne0 : B.level a ≠ 0 := fun h => G.ne_of_adj hadj (((B.level_zero_iff a).1 h).trans hb)
        exact ⟨he, ⟨b, by simp, by omega⟩, ⟨a, by simp, by omega⟩⟩
    · rintro ⟨he, ⟨x, hx, hlx⟩, _⟩
      have hxr : x = B.root := (B.level_zero_iff x).1 hlx
      rcases hx with rfl | rfl
      · exact ⟨he, Or.inl hxr.symm⟩
      · exact ⟨he, Or.inr hxr.symm⟩

/-- Data specifying a bottom-up level labeling scheme for a `d`-regular graph (`d ≥ 3`). -/
structure LevelSchemeData {d : ℕ} (B : BFSDecomp G) where
  par : ℕ → Fin n → Fin n
  par_mem : ∀ i, 1 ≤ i → i ≤ B.depth → ∀ u ∈ B.layer i,
    par i u ∈ B.layer (i - 1) ∧ s(u, par i u) ∈ B.betweenEdges i
  midEdges : ℕ → Finset (Sym2 (Fin n))
  linkEdges : ℕ → Finset (Sym2 (Fin n))
  mid_one : midEdges 1 = ∅
  link_one : linkEdges 1 = ∅
  disj_mid_link : ∀ i, 1 ≤ i → i ≤ B.depth → Disjoint (midEdges i) (linkEdges i)
  disj_mid_sig : ∀ i, 1 ≤ i → i ≤ B.depth →
    Disjoint (midEdges i) ((B.layer i).image (fun u => s(u, par i u)))
  disj_link_sig : ∀ i, 1 ≤ i → i ≤ B.depth →
    Disjoint (linkEdges i) ((B.layer i).image (fun u => s(u, par i u)))
  btwn_eq : ∀ i, 1 ≤ i → i ≤ B.depth →
    B.betweenEdges i = midEdges i ∪ linkEdges i ∪ (B.layer i).image (fun u => s(u, par i u))
  fMid : ℕ → Sym2 (Fin n) → ℕ
  fLink : ℕ → Sym2 (Fin n) → ℕ
  fMid_int : ∀ i, 1 ≤ i → i ≤ B.depth →
    IsIntervalLabeling (midEdges i) (B.baseOffset i + (B.innerEdges i).card) (fMid i)
  fLink_int : ∀ i, 1 ≤ i → i ≤ B.depth →
    IsIntervalLabeling (linkEdges i)
      (B.baseOffset i + (B.innerEdges i).card + (midEdges i).card) (fLink i)
  thresh : ℕ → ℕ
  upper_bound : ∀ i, 2 ≤ i → i ≤ B.depth → ∀ (f : Sym2 (Fin n) → ℕ),
    (∀ e ∈ midEdges i, f e = fMid i e) →
    (∀ e ∈ linkEdges i, f e = fLink i e) →
    (∀ e ∈ B.innerEdges i ∪ B.betweenEdges (i + 1),
      f e ≤ B.baseOffset i + (B.innerEdges i).card) →
    ∀ u ∈ B.layer i,
      sumOf f (G.edgeFinset.erase s(u, par i u)) u ≤ thresh i
  lower_bound : ∀ i, 2 ≤ i → i ≤ B.depth → ∀ (f : Sym2 (Fin n) → ℕ),
    (∀ e ∈ midEdges i, f e = fMid i e) →
    (∀ e ∈ linkEdges i, f e = fLink i e) →
    (∀ e ∈ (B.layer i).image (fun w => s(w, par i w)) ∪
        B.innerEdges (i - 1) ∪ (B.betweenEdges (i - 1) \
          (B.layer (i - 1)).image (fun w => s(w, par (i - 1) w))),
      B.baseOffset i + (B.innerEdges i).card + (midEdges i).card + (linkEdges i).card + 1 ≤ f e) →
    ∀ v ∈ B.layer (i - 1),
      thresh i ≤ sumOf f (G.edgeFinset.erase s(v, par (i - 1) v)) v

/-- Shared engine: any `LevelSchemeData` on a connected `d`-regular graph (`d ≥ 3`) yields
an antimagic labeling of `G`. -/
theorem antimagic_of_level_scheme {d : ℕ} (hReg : G.IsRegularOfDegree d) (hd : 3 ≤ d)
    (B : BFSDecomp G) (L : LevelSchemeData (d := d) B) : Antimagic G := by
  classical
  let sigEdges : ℕ → Finset (Sym2 (Fin n)) := fun i =>
    (B.layer i).image (fun u => s(u, L.par i u))
  have hsig_inj : ∀ i, 1 ≤ i → i ≤ B.depth →
      Set.InjOn (fun u => s(u, L.par i u)) (B.layer i : Set (Fin n)) := by
    intro i hi hile u hu v hv heq
    have hpu := (L.par_mem i hi hile u hu).1
    have hpv := (L.par_mem i hi hile v hv).1
    simp only [Finset.mem_coe, BFSDecomp.layer, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv hpu hpv
    simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
    rcases heq with ⟨rfl, _⟩ | ⟨h1, _⟩
    · rfl
    · rw [h1] at hu; omega
  -- Pick arbitrary interval labelings `fIn i` for `B.innerEdges i` on `[baseOffset i + 1, baseOffset i + a_i]`
  let fIn : ℕ → Sym2 (Fin n) → ℕ := fun i =>
    (exists_isIntervalLabeling (B.innerEdges i) (B.baseOffset i)).choose
  have hfIn_int : ∀ i, IsIntervalLabeling (B.innerEdges i) (B.baseOffset i) (fIn i) := fun i =>
    (exists_isIntervalLabeling (B.innerEdges i) (B.baseOffset i)).choose_spec
  -- Helper: non-sigma part of level `i` is `E_in i ∪ midEdges i ∪ linkEdges i`
  let nonSigLevel : ℕ → Finset (Sym2 (Fin n)) := fun i =>
    B.innerEdges i ∪ L.midEdges i ∪ L.linkEdges i
  have hlevel_card : ∀ i, 1 ≤ i → i ≤ B.depth →
      (B.betweenEdges i).card = (L.midEdges i).card + (L.linkEdges i).card + (sigEdges i).card := by
    intro i hi hile
    rw [L.btwn_eq i hi hile, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint (L.disj_mid_link i hi hile)]
    rw [Finset.disjoint_union_left]
    exact ⟨L.disj_mid_sig i hi hile, L.disj_link_sig i hi hile⟩
  -- For `i ∈ [1 .. B.depth]`, `B.innerEdges i ∪ B.betweenEdges i` is partitioned into
  -- `B.innerEdges i`, `midEdges i`, `linkEdges i`, `sigEdges i`.
  have hdisj_in_mid : ∀ i, 1 ≤ i → i ≤ B.depth → Disjoint (B.innerEdges i) (L.midEdges i) := by
    intro i hi hile
    have hsub : L.midEdges i ⊆ B.betweenEdges i := by
      rw [L.btwn_eq i hi hile]; exact Finset.subset_union_left.trans Finset.subset_union_left
    exact Finset.disjoint_of_subset_right hsub (B.disjoint_inner_between i i hi)
  have hdisj_in_link : ∀ i, 1 ≤ i → i ≤ B.depth → Disjoint (B.innerEdges i) (L.linkEdges i) := by
    intro i hi hile
    have hsub : L.linkEdges i ⊆ B.betweenEdges i := by
      rw [L.btwn_eq i hi hile]; exact Finset.subset_union_right.trans Finset.subset_union_left
    exact Finset.disjoint_of_subset_right hsub (B.disjoint_inner_between i i hi)
  have hdisj_in_sig : ∀ i, 1 ≤ i → i ≤ B.depth → Disjoint (B.innerEdges i) (sigEdges i) := by
    intro i hi hile
    have hsub : sigEdges i ⊆ B.betweenEdges i := by
      rw [L.btwn_eq i hi hile]; exact Finset.subset_union_right
    exact Finset.disjoint_of_subset_right hsub (B.disjoint_inner_between i i hi)
  -- Labeling of `nonSigLevel i` at offset `B.baseOffset i`
  let fNonSig : ℕ → Sym2 (Fin n) → ℕ := fun i e =>
    if e ∈ B.innerEdges i then fIn i e
    else if e ∈ L.midEdges i then L.fMid i e
    else L.fLink i e
  have hfNonSig_int : ∀ i, 1 ≤ i → i ≤ B.depth →
      IsIntervalLabeling (nonSigLevel i) (B.baseOffset i) (fNonSig i) := by
    intro i hi hile
    have h12 : IsIntervalLabeling (B.innerEdges i ∪ L.midEdges i) (B.baseOffset i)
        (fun e => if e ∈ B.innerEdges i then fIn i e else L.fMid i e) :=
      isIntervalLabeling_union (hdisj_in_mid i hi hile) (hfIn_int i) (L.fMid_int i hi hile)
    have hdisj12_3 : Disjoint (B.innerEdges i ∪ L.midEdges i) (L.linkEdges i) :=
      Finset.disjoint_union_left.2 ⟨hdisj_in_link i hi hile, L.disj_mid_link i hi hile⟩
    have hcard12 : (B.innerEdges i ∪ L.midEdges i).card =
        (B.innerEdges i).card + (L.midEdges i).card :=
      Finset.card_union_of_disjoint (hdisj_in_mid i hi hile)
    have h123 := isIntervalLabeling_union hdisj12_3 h12
      (by rw [hcard12, ← Nat.add_assoc]; exact L.fLink_int i hi hile)
    refine isIntervalLabeling_congr h123 fun e _ => ?_
    dsimp only [fNonSig]
    by_cases h1 : e ∈ B.innerEdges i
    · simp [h1]
    · by_cases h2 : e ∈ L.midEdges i
      · simp [h1, h2]
      · simp [h1, h2]
  have hnonSig_card : ∀ i, 1 ≤ i → i ≤ B.depth →
      (nonSigLevel i).card = (B.innerEdges i).card + (L.midEdges i).card + (L.linkEdges i).card := by
    intro i hi hile
    have hdisj12_3 : Disjoint (B.innerEdges i ∪ L.midEdges i) (L.linkEdges i) :=
      Finset.disjoint_union_left.2 ⟨hdisj_in_link i hi hile, L.disj_mid_link i hi hile⟩
    rw [Finset.card_union_of_disjoint hdisj12_3, Finset.card_union_of_disjoint (hdisj_in_mid i hi hile)]
  -- Bottom-up construction by induction on `k` (0 ≤ k ≤ B.depth):
  -- `edgesBelow k := (Finset.Ioc (B.depth - k) B.depth).biUnion (fun i => B.innerEdges i ∪ B.betweenEdges i)`
  -- We build `f_k` that labels `edgesBelow k` on `[1, B.baseOffset (B.depth - k)]` and separates
  -- vertex sums within every level `i ∈ Ioc (B.depth - k) B.depth`, agreeing with `fIn, fMid, fLink`!
  let edgesBelow : ℕ → Finset (Sym2 (Fin n)) := fun k =>
    (Finset.Ioc (B.depth - k) B.depth).biUnion (fun i => B.innerEdges i ∪ B.betweenEdges i)
  have hedgesBelow_card : ∀ k ≤ B.depth, (edgesBelow k).card = B.baseOffset (B.depth - k) := by
    intro k hk
    dsimp only [edgesBelow, BFSDecomp.baseOffset]
    rw [Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun i hi => ?_
      have hi1 : 1 ≤ i := by rw [Finset.mem_Ioc] at hi; omega
      exact Finset.card_union_of_disjoint (B.disjoint_inner_between i i hi1)
    · intro i hi j hj hij
      rw [Finset.mem_coe, Finset.mem_Ioc] at hi hj
      have hi1 : 1 ≤ i := by omega
      have hj1 : 1 ≤ j := by omega
      dsimp only [Function.onFun]
      rw [Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right]
      exact ⟨⟨B.disjoint_inner_inner hij, B.disjoint_inner_between i j hj1⟩,
             ⟨(B.disjoint_inner_between j i hi1).symm, B.disjoint_between_between hi1 hj1 hij⟩⟩
  have hbuild : ∀ k ≤ B.depth,
      ∃ f : Sym2 (Fin n) → ℕ,
        IsIntervalLabeling (edgesBelow k) 0 f ∧
        (∀ i, B.depth - k < i → i ≤ B.depth →
          (∀ e ∈ B.innerEdges i, f e = fIn i e) ∧
          (∀ e ∈ L.midEdges i, f e = L.fMid i e) ∧
          (∀ e ∈ L.linkEdges i, f e = L.fLink i e) ∧
          (∀ e ∈ sigEdges i,
            B.baseOffset i + (B.innerEdges i).card + (L.midEdges i).card + (L.linkEdges i).card + 1 ≤ f e ∧
            f e ≤ B.baseOffset (i - 1)) ∧
          (∀ u ∈ B.layer i, ∀ v ∈ B.layer i, u ≠ v →
            sumOf f (edgesBelow k) u ≠ sumOf f (edgesBelow k) v)) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨fun _ => 0, ?_, ?_⟩
      · have hemp : edgesBelow 0 = ∅ := by simp [edgesBelow]
        rw [hemp]; exact isIntervalLabeling_empty 0 _
      · intro i hi1 hi2; omega
    | succ k ih =>
      intro hsk
      have hk : k ≤ B.depth := by omega
      obtain ⟨f_prev, hInt_prev, hSpec_prev⟩ := ih hk
      let i : ℕ := B.depth - k
      have hi_ge : 1 ≤ i := by dsimp only [i]; omega
      have hi_le : i ≤ B.depth := by dsimp only [i]; omega
      have hrew_sub : B.depth - (k + 1) = i - 1 := by dsimp only [i]; omega
      have hlevel_union : B.innerEdges i ∪ B.betweenEdges i = nonSigLevel i ∪ sigEdges i := by
        rw [L.btwn_eq i hi_ge hi_le]
        dsimp only [nonSigLevel, sigEdges]
        ext e; simp only [Finset.mem_union]; tauto
      have hdisj_ns_sig : Disjoint (nonSigLevel i) (sigEdges i) := by
        dsimp only [nonSigLevel]
        rw [Finset.disjoint_union_left, Finset.disjoint_union_left]
        exact ⟨⟨hdisj_in_sig i hi_ge hi_le, L.disj_mid_sig i hi_ge hi_le⟩,
               L.disj_link_sig i hi_ge hi_le⟩
      have hdisj_prev_lvl : Disjoint (edgesBelow k) (B.innerEdges i ∪ B.betweenEdges i) := by
        rw [Finset.disjoint_left]
        intro e he1 he2
        simp only [edgesBelow, Finset.mem_biUnion, Finset.mem_Ioc] at he1
        obtain ⟨j, ⟨hj1, _⟩, hej⟩ := he1
        have hne : j ≠ i := by dsimp only [i]; omega
        have hj_pos : 1 ≤ j := by omega
        rcases Finset.mem_union.1 hej with hj_in | hj_bt <;>
        rcases Finset.mem_union.1 he2 with hi_in | hi_bt
        · exact Finset.disjoint_left.1 (B.disjoint_inner_inner hne) hj_in hi_in
        · exact Finset.disjoint_left.1 (B.disjoint_inner_between j i hi_ge) hj_in hi_bt
        · exact Finset.disjoint_left.1 (B.disjoint_inner_between i j hj_pos) hi_in hj_bt
        · exact Finset.disjoint_left.1 (B.disjoint_between_between hj_pos hi_ge hne) hj_bt hi_bt
      have hedges_step : edgesBelow (k + 1) = edgesBelow k ∪ nonSigLevel i ∪ sigEdges i := by
        have hIoc : Finset.Ioc (B.depth - (k + 1)) B.depth =
            insert i (Finset.Ioc (B.depth - k) B.depth) := by
          ext j; simp only [Finset.mem_Ioc, Finset.mem_insert]; dsimp only [i]; omega
        dsimp only [edgesBelow]
        rw [hIoc, Finset.biUnion_insert, hlevel_union, Finset.union_comm (nonSigLevel i ∪ sigEdges i),
          ← Finset.union_assoc]
      -- Step 1: glue `f_prev` (on `edgesBelow k`) and `fNonSig i` (on `nonSigLevel i`)
      let f_mid_all : Sym2 (Fin n) → ℕ := fun e =>
        if e ∈ edgesBelow k then f_prev e else fNonSig i e
      have hdisj_prev_ns : Disjoint (edgesBelow k) (nonSigLevel i) :=
        Finset.disjoint_of_subset_right (by rw [hlevel_union]; exact Finset.subset_union_left) hdisj_prev_lvl
      have hInt_mid : IsIntervalLabeling (edgesBelow k ∪ nonSigLevel i) 0 f_mid_all := by
        have hcard_prev : (edgesBelow k).card = B.baseOffset i := hedgesBelow_card k hk
        have h2 : IsIntervalLabeling (nonSigLevel i) (0 + (edgesBelow k).card) (fNonSig i) := by
          rw [Nat.zero_add, hcard_prev]
          exact hfNonSig_int i hi_ge hi_le
        exact isIntervalLabeling_union hdisj_prev_ns hInt_prev h2
      -- Step 2: sort `B.layer i` by running sums `s_i u := sumOf f_mid_all (edgesBelow k ∪ nonSigLevel i) u`
      let M_i : ℕ := (edgesBelow k ∪ nonSigLevel i).card
      have hM_i : M_i = B.baseOffset i + (B.innerEdges i).card + (L.midEdges i).card + (L.linkEdges i).card := by
        dsimp only [M_i]
        rw [Finset.card_union_of_disjoint hdisj_prev_ns, hedgesBelow_card k hk,
          hnonSig_card i hi_ge hi_le]
        dsimp only [i]
        omega
      obtain ⟨fSig, hfSig_int, hfSig_sep⟩ := exists_sorted_sigma_labeling (B.layer i)
        (fun u => s(u, L.par i u)) (hsig_inj i hi_ge hi_le)
        (fun u => sumOf f_mid_all (edgesBelow k ∪ nonSigLevel i) u) M_i
      let f_new : Sym2 (Fin n) → ℕ := fun e =>
        if e ∈ edgesBelow k ∪ nonSigLevel i then f_mid_all e else fSig e
      have hdisj_all_sig : Disjoint (edgesBelow k ∪ nonSigLevel i) (sigEdges i) :=
        Finset.disjoint_union_left.2
          ⟨Finset.disjoint_of_subset_right (by rw [hlevel_union]; exact Finset.subset_union_right) hdisj_prev_lvl,
           hdisj_ns_sig⟩
      have hInt_new : IsIntervalLabeling (edgesBelow (k + 1)) 0 f_new := by
        rw [hedges_step]
        exact isIntervalLabeling_union hdisj_all_sig hInt_mid (by simpa [Nat.zero_add, M_i] using hfSig_int)
      -- Verify all invariants for `f_new`!
      refine ⟨f_new, hInt_new, ?_⟩
      intro j hj1 hj2
      by_cases hji : j = i
      · subst hji
        have h_in_sub : B.innerEdges i ⊆ nonSigLevel i :=
          Finset.subset_union_left.trans Finset.subset_union_left
        have h_mid_sub : L.midEdges i ⊆ nonSigLevel i :=
          Finset.subset_union_right.trans Finset.subset_union_left
        have h_link_sub : L.linkEdges i ⊆ nonSigLevel i := Finset.subset_union_right
        have h_in_eq : ∀ e ∈ B.innerEdges i, f_new e = fIn i e := by
          intro e he
          have h1 : e ∈ edgesBelow k ∪ nonSigLevel i := Finset.mem_union_right _ (h_in_sub he)
          have h2 : e ∉ edgesBelow k := Finset.disjoint_right.1 hdisj_prev_ns (h_in_sub he)
          simp only [f_new, f_mid_all, fNonSig, h1, h2, he, ↓reduceIte]
        have h_mid_eq : ∀ e ∈ L.midEdges i, f_new e = L.fMid i e := by
          intro e he
          have h1 : e ∈ edgesBelow k ∪ nonSigLevel i := Finset.mem_union_right _ (h_mid_sub he)
          have h2 : e ∉ edgesBelow k := Finset.disjoint_right.1 hdisj_prev_ns (h_mid_sub he)
          have h3 : e ∉ B.innerEdges i := Finset.disjoint_right.1 (hdisj_in_mid i hi_ge hi_le) he
          simp only [f_new, f_mid_all, fNonSig, h1, h2, h3, he, ↓reduceIte]
        have h_link_eq : ∀ e ∈ L.linkEdges i, f_new e = L.fLink i e := by
          intro e he
          have h1 : e ∈ edgesBelow k ∪ nonSigLevel i := Finset.mem_union_right _ (h_link_sub he)
          have h2 : e ∉ edgesBelow k := Finset.disjoint_right.1 hdisj_prev_ns (h_link_sub he)
          have h3 : e ∉ B.innerEdges i := Finset.disjoint_right.1 (hdisj_in_link i hi_ge hi_le) he
          have h4 : e ∉ L.midEdges i := Finset.disjoint_right.1 (L.disj_mid_link i hi_ge hi_le) he
          simp only [f_new, f_mid_all, fNonSig, h1, h2, h3, h4, ↓reduceIte]
        have h_sig_bnd : ∀ e ∈ sigEdges i,
            B.baseOffset i + (B.innerEdges i).card + (L.midEdges i).card + (L.linkEdges i).card + 1 ≤ f_new e ∧
            f_new e ≤ B.baseOffset (i - 1) := by
          intro e he
          have hnot : e ∉ edgesBelow k ∪ nonSigLevel i := Finset.disjoint_right.1 hdisj_all_sig he
          simp only [f_new, hnot, ↓reduceIte]
          have ⟨hlo, hhi⟩ := hfSig_int.1 e he
          change fSig e ≤ M_i + (sigEdges i).card at hhi
          have hstep := B.baseOffset_step (i := i - 1) (by omega)
          have hsub1 : i - 1 + 1 = i := by omega
          rw [hsub1] at hstep
          have hbc := hlevel_card i hi_ge hi_le
          omega
        have h_sep : ∀ u ∈ B.layer i, ∀ v ∈ B.layer i, u ≠ v →
            sumOf f_new (edgesBelow (k + 1)) u ≠ sumOf f_new (edgesBelow (k + 1)) v := by
          -- For any `w ∈ B.layer i`, `inc (sigEdges i) w = {s(w, L.par i w)}`!
          have hinc_sig : ∀ w ∈ B.layer i, inc (sigEdges i) w = {s(w, L.par i w)} := by
            intro w hw
            ext e
            simp only [mem_inc_iff, sigEdges, Finset.mem_image, Finset.mem_singleton]
            constructor
            · rintro ⟨⟨x, hx, rfl⟩, hwx⟩
              have hpx := (L.par_mem i hi_ge hi_le x hx).1
              simp only [BFSDecomp.layer, Finset.mem_filter, Finset.mem_univ, true_and] at hw hx hpx
              simp only [Sym2.mem_iff] at hwx
              rcases hwx with rfl | rfl
              · rfl
              · omega
            · rintro rfl
              exact ⟨⟨w, hw, rfl⟩, Sym2.mem_mk_left _ _⟩
          have hsum_split : ∀ w ∈ B.layer i,
              sumOf f_new (edgesBelow (k + 1)) w =
                sumOf f_mid_all (edgesBelow k ∪ nonSigLevel i) w + fSig s(w, L.par i w) := by
            intro w hw
            rw [hedges_step, sumOf_union f_new hdisj_all_sig w]
            congr 1
            · exact sumOf_congr (fun e he => by simp only [f_new, he, ↓reduceIte]) w
            · rw [sumOf, hinc_sig w hw, Finset.sum_singleton]
              have hmem : s(w, L.par i w) ∈ sigEdges i := Finset.mem_image_of_mem _ hw
              have hnot : s(w, L.par i w) ∉ edgesBelow k ∪ nonSigLevel i :=
                Finset.disjoint_right.1 hdisj_all_sig hmem
              simp only [f_new, hnot, ↓reduceIte]
          intro u hu v hv huv
          rw [hsum_split u hu, hsum_split v hv]
          exact hfSig_sep u hu v hv huv
        exact ⟨h_in_eq, h_mid_eq, h_link_eq, h_sig_bnd, h_sep⟩
      · -- `j > i = B.depth - k`: everything in level `j` is ALREADY inside `edgesBelow k`,
        -- and NO edge of level `i` (`nonSigLevel i ∪ sigEdges i`) is incident to any vertex in `B.layer j`!
        have hj_gt : B.depth - k < j := by dsimp only [i] at hji ⊢; omega
        have ⟨hin_p, hmid_p, hlink_p, hsig_p, hsep_p⟩ := hSpec_prev j hj_gt hj2
        have hsub_j : B.innerEdges j ∪ B.betweenEdges j ⊆ edgesBelow k := by
          intro e he
          exact Finset.mem_biUnion.2 ⟨j, Finset.mem_Ioc.2 ⟨hj_gt, hj2⟩, he⟩
        have hf_agree_prev : ∀ e ∈ edgesBelow k, f_new e = f_prev e := by
          intro e he
          simp [f_new, f_mid_all, he]
        have h_in_eq : ∀ e ∈ B.innerEdges j, f_new e = fIn j e := fun e he => by
          rw [hf_agree_prev e (hsub_j (Finset.mem_union_left _ he)), hin_p e he]
        have h_mid_eq : ∀ e ∈ L.midEdges j, f_new e = L.fMid j e := fun e he => by
          have hmb : L.midEdges j ⊆ B.betweenEdges j := by
            rw [L.btwn_eq j (by omega) hj2]; exact Finset.subset_union_left.trans Finset.subset_union_left
          rw [hf_agree_prev e (hsub_j (Finset.mem_union_right _ (hmb he))), hmid_p e he]
        have h_link_eq : ∀ e ∈ L.linkEdges j, f_new e = L.fLink j e := fun e he => by
          have hlb : L.linkEdges j ⊆ B.betweenEdges j := by
            rw [L.btwn_eq j (by omega) hj2]; exact Finset.subset_union_right.trans Finset.subset_union_left
          rw [hf_agree_prev e (hsub_j (Finset.mem_union_right _ (hlb he))), hlink_p e he]
        have h_sig_bnd : ∀ e ∈ sigEdges j,
            B.baseOffset j + (B.innerEdges j).card + (L.midEdges j).card + (L.linkEdges j).card + 1 ≤ f_new e ∧
            f_new e ≤ B.baseOffset (j - 1) := fun e he => by
          have hsb : sigEdges j ⊆ B.betweenEdges j := by
            rw [L.btwn_eq j (by omega) hj2]; exact Finset.subset_union_right
          rw [hf_agree_prev e (hsub_j (Finset.mem_union_right _ (hsb he)))]
          exact hsig_p e he
        have h_sep : ∀ u ∈ B.layer j, ∀ v ∈ B.layer j, u ≠ v →
            sumOf f_new (edgesBelow (k + 1)) u ≠ sumOf f_new (edgesBelow (k + 1)) v := by
          -- Every edge in `B.innerEdges i ∪ B.betweenEdges i` only touches levels `i - 1` and `i`, never `j > i`!
          have hno_inc : ∀ w ∈ B.layer j, inc (B.innerEdges i ∪ B.betweenEdges i) w = ∅ := by
            intro w hw
            rw [Finset.eq_empty_iff_forall_notMem]
            intro e he
            rw [mem_inc_iff, Finset.mem_union] at he
            have hlw : B.level w = j := (Finset.mem_filter.1 hw).2
            rcases he.1 with h1 | h2
            · have := (Finset.mem_filter.1 h1).2 w he.2
              omega
            · obtain ⟨a, ha, b, hb, rfl⟩ := (B.betweenEdges_bipartite hi_ge).2 e h2
              simp only [BFSDecomp.layer, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
              simp only [Sym2.mem_iff] at he
              rcases he.2 with rfl | rfl <;> omega
          have hsum_eq : ∀ w ∈ B.layer j, sumOf f_new (edgesBelow (k + 1)) w = sumOf f_prev (edgesBelow k) w := by
            intro w hw
            have hedges_eq : edgesBelow (k + 1) = edgesBelow k ∪ (B.innerEdges i ∪ B.betweenEdges i) := by
              rw [hedges_step, Finset.union_assoc, ← hlevel_union]
            rw [hedges_eq, sumOf_union f_new hdisj_prev_lvl w]
            have h0 : sumOf f_new (B.innerEdges i ∪ B.betweenEdges i) w = 0 := by
              simp [sumOf, hno_inc w hw]
            rw [h0, Nat.add_zero]
            exact sumOf_congr hf_agree_prev w
          intro u hu v hv huv
          rw [hsum_eq u hu, hsum_eq v hv]
          exact hsep_p u hu v hv huv
        exact ⟨h_in_eq, h_mid_eq, h_link_eq, h_sig_bnd, h_sep⟩
  -- Specialize `hbuild` at `k = B.depth`: `edgesBelow B.depth = G.edgeFinset`!
  obtain ⟨f, hf_int0, hf_spec⟩ := hbuild B.depth le_rfl
  have hedges_all : edgesBelow B.depth = G.edgeFinset := by
    rw [B.edgeFinset_eq_biUnion]
    dsimp only [edgesBelow]
    have hIoc : Finset.Ioc (B.depth - B.depth) B.depth = Finset.Icc 1 B.depth := by
      ext j; simp only [Finset.mem_Ioc, Finset.mem_Icc]; omega
    rw [hIoc]
  rw [hedges_all] at hf_int0
  -- Useful global label-range facts for `f`:
  have hf_in_bnd : ∀ i, 1 ≤ i → i ≤ B.depth → ∀ e ∈ B.innerEdges i,
      B.baseOffset i + 1 ≤ f e ∧ f e ≤ B.baseOffset i + (B.innerEdges i).card := by
    intro i hi hile e he
    rw [(hf_spec i (by omega) hile).1 e he]
    exact (hfIn_int i).1 e he
  have hf_mid_bnd : ∀ i, 1 ≤ i → i ≤ B.depth → ∀ e ∈ L.midEdges i,
      B.baseOffset i + (B.innerEdges i).card + 1 ≤ f e ∧
      f e ≤ B.baseOffset i + (B.innerEdges i).card + (L.midEdges i).card := by
    intro i hi hile e he
    rw [(hf_spec i (by omega) hile).2.1 e he]
    exact (L.fMid_int i hi hile).1 e he
  have hf_link_bnd : ∀ i, 1 ≤ i → i ≤ B.depth → ∀ e ∈ L.linkEdges i,
      B.baseOffset i + (B.innerEdges i).card + (L.midEdges i).card + 1 ≤ f e ∧
      f e ≤ B.baseOffset i + (B.innerEdges i).card + (L.midEdges i).card + (L.linkEdges i).card := by
    intro i hi hile e he
    rw [(hf_spec i (by omega) hile).2.2.1 e he]
    exact (L.fLink_int i hi hile).1 e he
  have hf_btwn_bnd : ∀ i, 1 ≤ i → i ≤ B.depth → ∀ e ∈ B.betweenEdges i,
      B.baseOffset i + (B.innerEdges i).card + 1 ≤ f e ∧ f e ≤ B.baseOffset (i - 1) := by
    intro i hi hile e he
    rw [L.btwn_eq i hi hile] at he
    have hstep := B.baseOffset_step (i := i - 1) (by omega)
    have hsub1 : i - 1 + 1 = i := by omega
    rw [hsub1] at hstep
    have hbc := hlevel_card i hi hile
    simp only [Finset.mem_union] at he
    rcases he with (h1 | h2) | h3
    · have := hf_mid_bnd i hi hile e h1; omega
    · have := hf_link_bnd i hi hile e h2; omega
    · have := (hf_spec i (by omega) hile).2.2.2.1 e h3; omega
  have hbase_mono : ∀ a b, a ≤ b → B.baseOffset b ≤ B.baseOffset a := by
    intro a b hab
    exact Finset.sum_le_sum_of_subset (fun x hx => by
      simp only [Finset.mem_Ioc] at hx ⊢; omega)
  -- Adjacent-level strict monotonicity: for `1 ≤ i ≤ B.depth`, `u ∈ B.layer i`, `v ∈ B.layer (i - 1)`:
  -- `sumOf f G.edgeFinset u < sumOf f G.edgeFinset v`!
  have hadj_strict : ∀ i, 1 ≤ i → i ≤ B.depth →
      ∀ u ∈ B.layer i, ∀ v ∈ B.layer (i - 1),
        sumOf f G.edgeFinset u < sumOf f G.edgeFinset v := by
    intro i hi hile u hu v hv
    by_cases hi1 : i = 1
    · subst hi1
      have hv_root : v = B.root := by
        rw [Nat.sub_self, B.layer_zero, Finset.mem_singleton] at hv; exact hv
      subst hv_root
      have hu_ne : u ≠ B.root := by
        intro hEq
        simp only [BFSDecomp.layer, Finset.mem_filter, Finset.mem_univ, true_and] at hu
        rw [(B.level_zero_iff u).2 hEq] at hu
        omega
      let M := B.baseOffset 1 + (B.innerEdges 1).card
      apply B.root_sum_gt hReg (by omega) f M
      · intro e he
        rw [B.inc_root_eq_betweenEdges_one] at he
        have := (hf_btwn_bnd 1 (by omega) B.depth_pos e he).1
        omega
      · intro e he hnr
        obtain ⟨j, hj, h1 | h2⟩ := B.edge_classify he
        · rw [Finset.mem_Icc] at hj
          have hle := (hf_in_bnd j hj.1 hj.2 e h1).2
          by_cases hj1 : j = 1
          · subst hj1; omega
          · have hst := B.baseOffset_step (i := 1) (by omega)
            have hm := hbase_mono 2 j (by omega)
            have hst' := B.baseOffset_step (i := j - 1) (by omega)
            have hsub : j - 1 + 1 = j := by omega
            rw [hsub] at hst'
            have hm2 := hbase_mono 1 (j - 1) (by omega)
            omega
        · rw [Finset.mem_Icc] at hj
          by_cases hj1 : j = 1
          · subst hj1
            rw [← B.inc_root_eq_betweenEdges_one, mem_inc_iff] at h2
            exact False.elim (hnr h2.2)
          · have hle := (hf_btwn_bnd j hj.1 hj.2 e h2).2
            have hm := hbase_mono 1 (j - 1) (by omega)
            omega
      · exact hu_ne
    · have hi2 : 2 ≤ i := by omega
      have hspec_i := hf_spec i (by omega) hile
      have hu_up : sumOf f (G.edgeFinset.erase s(u, L.par i u)) u ≤ L.thresh i := by
        refine L.upper_bound i hi2 hile f hspec_i.2.1 hspec_i.2.2.1 ?_ u hu
        intro e he
        rcases Finset.mem_union.1 he with h1 | h2
        · exact (hf_in_bnd i hi hile e h1).2
        · by_cases hlt : i < B.depth
          · have hle := (hf_btwn_bnd (i + 1) (by omega) (by omega) e h2).2
            simp only [Nat.add_sub_cancel] at hle
            omega
          · rw [B.betweenEdges_gt_depth (by omega)] at h2; simp at h2
      have hv_lo : L.thresh i ≤ sumOf f (G.edgeFinset.erase s(v, L.par (i - 1) v)) v := by
        refine L.lower_bound i hi2 hile f hspec_i.2.1 hspec_i.2.2.1 ?_ v hv
        intro e he
        simp only [Finset.mem_union] at he
        rcases he with (h1 | h2) | h3
        · exact (hspec_i.2.2.2.1 e h1).1
        · have h1 := (hf_in_bnd (i - 1) (by omega) (by omega) e h2).1
          have hst := B.baseOffset_step (i := i - 1) (by omega)
          have hsub : i - 1 + 1 = i := by omega
          rw [hsub] at hst
          have hbc := hlevel_card i hi hile
          omega
        · have h1 := (hf_btwn_bnd (i - 1) (by omega) (by omega) e (Finset.mem_sdiff.1 h3).1).1
          have hst := B.baseOffset_step (i := i - 1) (by omega)
          have hsub : i - 1 + 1 = i := by omega
          rw [hsub] at hst
          have hbc := hlevel_card i hi hile
          omega
      have he_u_mem : s(u, L.par i u) ∈ inc G.edgeFinset u :=
        mem_inc_iff.2 ⟨(Finset.mem_filter.1 (L.par_mem i hi hile u hu).2).1, Sym2.mem_mk_left _ _⟩
      have he_v_mem : s(v, L.par (i - 1) v) ∈ inc G.edgeFinset v :=
        mem_inc_iff.2 ⟨(Finset.mem_filter.1 (L.par_mem (i - 1) (by omega) (by omega) v hv).2).1,
          Sym2.mem_mk_left _ _⟩
      have hsplit_u : sumOf f G.edgeFinset u =
          sumOf f (G.edgeFinset.erase s(u, L.par i u)) u + f s(u, L.par i u) := by
        have hinc : inc (G.edgeFinset.erase s(u, L.par i u)) u =
            (inc G.edgeFinset u).erase s(u, L.par i u) := by
          ext e; simp [inc, Finset.mem_erase, and_comm, and_left_comm]
        rw [sumOf, sumOf, hinc, Nat.add_comm, Finset.add_sum_erase _ _ he_u_mem]
      have hsplit_v : sumOf f G.edgeFinset v =
          sumOf f (G.edgeFinset.erase s(v, L.par (i - 1) v)) v + f s(v, L.par (i - 1) v) := by
        have hinc : inc (G.edgeFinset.erase s(v, L.par (i - 1) v)) v =
            (inc G.edgeFinset v).erase s(v, L.par (i - 1) v) := by
          ext e; simp [inc, Finset.mem_erase, and_comm, and_left_comm]
        rw [sumOf, sumOf, hinc, Nat.add_comm, Finset.add_sum_erase _ _ he_v_mem]
      have hf_u_le : f s(u, L.par i u) ≤ B.baseOffset (i - 1) :=
        (hspec_i.2.2.2.1 _ (Finset.mem_image_of_mem _ hu)).2
      have hf_v_gt : B.baseOffset (i - 1) < f s(v, L.par (i - 1) v) := by
        have h1 := ((hf_spec (i - 1) (by omega) (by omega)).2.2.2.1 _
          (Finset.mem_image_of_mem _ hv)).1
        omega
      rw [hsplit_u, hsplit_v]
      omega
  -- Transitivity across arbitrary levels `B.level v < B.level u`
  have hlevel_strict : ∀ u v : Fin n, B.level v < B.level u →
      sumOf f G.edgeFinset u < sumOf f G.edgeFinset v := by
    suffices h : ∀ diff : ℕ, 1 ≤ diff → ∀ u v : Fin n,
        B.level v + diff = B.level u → sumOf f G.edgeFinset u < sumOf f G.edgeFinset v by
      intro u v hlt
      exact h (B.level u - B.level v) (by omega) u v (by omega)
    intro diff
    induction diff with
    | zero => intro h; omega
    | succ d ih =>
      intro _ u v hEq
      have hu_pos : 1 ≤ B.level u := by omega
      have hu_le : B.level u ≤ B.depth := B.level_le_depth u
      have hu_mem : u ∈ B.layer (B.level u) := by simp [BFSDecomp.layer]
      by_cases hd0 : d = 0
      · subst hd0
        have hv_mem : v ∈ B.layer (B.level u - 1) := by simp [BFSDecomp.layer]; omega
        exact hadj_strict (B.level u) hu_pos hu_le u hu_mem v hv_mem
      · have hu_ne : u ≠ B.root := fun h => by rw [(B.level_zero_iff u).2 h] at hu_pos; omega
        obtain ⟨w, _, hlw⟩ := B.exists_parent u hu_ne
        have hw_mem : w ∈ B.layer (B.level u - 1) := by simp [BFSDecomp.layer]; omega
        have h1 : sumOf f G.edgeFinset u < sumOf f G.edgeFinset w :=
          hadj_strict (B.level u) hu_pos hu_le u hu_mem w hw_mem
        have h2 : sumOf f G.edgeFinset w < sumOf f G.edgeFinset v :=
          ih (by omega) w v (by omega)
        omega
  -- Finish!
  refine ⟨f, isAntimagicLabelling_of_interval G f hf_int0 ?_⟩
  intro u v huv
  by_cases hEq : B.level u = B.level v
  · have hpos : 1 ≤ B.level u := by
      by_contra h0
      have hu0 : u = B.root := (B.level_zero_iff u).1 (by omega)
      have hv0 : v = B.root := (B.level_zero_iff v).1 (by omega)
      exact huv (hu0.trans hv0.symm)
    have hsep := (hf_spec (B.level u) (by omega) (B.level_le_depth u)).2.2.2.2
      u (by simp [BFSDecomp.layer]) v (by simp [BFSDecomp.layer, hEq]) huv
    rwa [hedges_all] at hsep
  · rcases lt_or_gt_of_ne hEq with hlt | hgt
    · exact ne_of_gt (hlevel_strict v u hlt)
    · exact ne_of_lt (hlevel_strict u v hgt)

end LevelScheme

section OddRegular

variable {V : Type*}

/-- No bridge in an even-degree edge set: deleting any edge `s(u, w)` from an even-degree
connected component `C` keeps `u` and `w` connected in `C.erase s(u, w)`. -/
lemma even_deg_erase_reachable [Fintype V] [DecidableEq V] (C : Finset (Sym2 V))
    (hloop : Loopless C) (heven : ∀ x, Even (deg C x))
    {u w : V} (he : s(u, w) ∈ C) :
    (toGraph (C.erase s(u, w))).Reachable u w := by
  classical
  have huw : u ≠ w := by simpa [Sym2.mk_isDiag_iff] using hloop s(u, w) he
  let C' := C.erase s(u, w)
  by_contra hnot
  let R : Finset V := Finset.univ.filter (fun x => (toGraph C').Reachable u x)
  have huR : u ∈ R := Finset.mem_filter.2 ⟨Finset.mem_univ u, Reachable.refl u⟩
  have hwR : w ∉ R := fun h => hnot (Finset.mem_filter.1 h).2
  let C'_R : Finset (Sym2 V) := C'.filter (fun e => ∀ x ∈ e, x ∈ R)
  have hinc_R : ∀ x ∈ R, inc C'_R x = inc C' x := by
    intro x hx
    ext e
    simp only [mem_inc_iff, C'_R, Finset.mem_filter]
    constructor
    · intro ⟨⟨he', _⟩, hxe⟩; exact ⟨he', hxe⟩
    · intro ⟨he', hxe⟩
      refine ⟨⟨he', fun y hy => ?_⟩, hxe⟩
      by_cases hxy : x = y
      · rwa [← hxy]
      · induction e using Sym2.ind with
        | _ a b =>
          simp only [Sym2.mem_iff] at hxe hy
          have hadj : (toGraph C').Adj x y := by
            refine ⟨hxy, ?_⟩
            rcases hxe with rfl | rfl <;> rcases hy with rfl | rfl
            · exact False.elim (hxy rfl)
            · exact he'
            · rwa [Sym2.eq_swap]
            · exact False.elim (hxy rfl)
          exact Finset.mem_filter.2 ⟨Finset.mem_univ y, (Finset.mem_filter.1 hx).2.trans hadj.reachable⟩
  -- Handshaking on `C'_R`: `∑ x ∈ R, deg C' x = 2 * C'_R.card` (EVEN)
  have hsum_even : Even (∑ x ∈ R, deg C' x) := by
    have hsum_e : ∀ e ∈ C'_R, (R.filter (fun x => x ∈ e)).card = 2 := by
      intro e heR
      have heC : e ∈ C := Finset.mem_of_mem_erase (Finset.mem_filter.1 heR).1
      induction e using Sym2.ind with
      | _ a b =>
        have hab : a ≠ b := by simpa [Sym2.mk_isDiag_iff] using hloop s(a, b) heC
        have haR : a ∈ R := (Finset.mem_filter.1 heR).2 a (Sym2.mem_mk_left _ _)
        have hbR : b ∈ R := (Finset.mem_filter.1 heR).2 b (Sym2.mem_mk_right _ _)
        have hEq : R.filter (fun x => x ∈ s(a, b)) = {a, b} := by
          ext x
          simp only [Finset.mem_filter, Sym2.mem_iff, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · exact And.right
          · rintro (rfl | rfl)
            · exact ⟨haR, Or.inl rfl⟩
            · exact ⟨hbR, Or.inr rfl⟩
        rw [hEq, Finset.card_pair hab]
    have hhand : ∑ x ∈ R, deg C' x = 2 * C'_R.card := by
      calc ∑ x ∈ R, deg C' x
          = ∑ x ∈ R, deg C'_R x := Finset.sum_congr rfl fun x hx => by simp [deg, hinc_R x hx]
        _ = ∑ x ∈ R, ∑ e ∈ C'_R, if x ∈ e then 1 else 0 := by
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [deg, inc, Finset.card_filter]
        _ = ∑ e ∈ C'_R, ∑ x ∈ R, if x ∈ e then 1 else 0 := Finset.sum_comm
        _ = ∑ e ∈ C'_R, (R.filter (fun x => x ∈ e)).card := by
              refine Finset.sum_congr rfl fun e _ => ?_
              rw [Finset.card_filter]
        _ = ∑ _e ∈ C'_R, 2 := Finset.sum_congr rfl hsum_e
        _ = 2 * C'_R.card := by simp [Nat.mul_comm]
    exact ⟨C'_R.card, by omega⟩
  -- Yet `deg C' u = deg C u - 1` is ODD while `deg C' x = deg C x` is EVEN for all `x ∈ R \ {u}`!
  have hdeg_u : Odd (deg C' u) := by
    have hinc_u : inc C' u = (inc C u).erase s(u, w) := by
      ext e; simp only [mem_inc_iff, C', Finset.mem_erase]; tauto
    have hmem_u : s(u, w) ∈ inc C u := mem_inc_iff.2 ⟨he, Sym2.mem_mk_left _ _⟩
    have hcard_u : deg C' u = deg C u - 1 := by
      rw [deg, hinc_u, Finset.card_erase_of_mem hmem_u, deg]
    have hpos_u : 0 < deg C u := Finset.card_pos.2 ⟨s(u, w), hmem_u⟩
    obtain ⟨m, hm⟩ := heven u
    exact ⟨m - 1, by omega⟩
  have hdeg_other : ∀ x ∈ R.erase u, Even (deg C' x) := by
    intro x hx
    have hxu : x ≠ u := (Finset.mem_erase.1 hx).1
    have hxw : x ≠ w := fun h => hwR (h ▸ Finset.mem_of_mem_erase hx)
    have hinc_x : inc C' x = inc C x := by
      ext e
      simp only [mem_inc_iff, C', Finset.mem_erase]
      constructor
      · intro ⟨⟨_, h1⟩, h2⟩; exact ⟨h1, h2⟩
      · intro ⟨h1, h2⟩
        refine ⟨⟨?_, h1⟩, h2⟩
        intro hEq
        rw [hEq, Sym2.mem_iff] at h2
        rcases h2 with rfl | rfl
        · exact hxu rfl
        · exact hxw rfl
    rw [deg, hinc_x]
    exact heven x
  have hsum_odd : Odd (∑ x ∈ R, deg C' x) := by
    rw [← Finset.add_sum_erase _ _ huR]
    have hrest_even : Even (∑ x ∈ R.erase u, deg C' x) := by
      have aux : ∀ (S : Finset V), (∀ x ∈ S, Even (deg C' x)) → Even (∑ x ∈ S, deg C' x) := by
        intro S
        induction S using Finset.induction_on with
        | empty => intro _; exact ⟨0, by simp⟩
        | @insert a s ha ih =>
          intro hs
          rw [Finset.sum_insert ha]
          obtain ⟨p, hp⟩ := hs a (Finset.mem_insert_self a s)
          obtain ⟨q, hq⟩ := ih (fun x hx => hs x (Finset.mem_insert_of_mem hx))
          exact ⟨p + q, by omega⟩
      exact aux (R.erase u) hdeg_other
    obtain ⟨p, hp⟩ := hdeg_u
    obtain ⟨q, hq⟩ := hrest_even
    exact ⟨p + q, by omega⟩
  exact (Nat.not_odd_iff_even.2 hsum_even) hsum_odd

/-- Zero `2r`-regular components lemma (odd regular graphs, `r ≥ 1`):
in a bipartite edge set `E_btwn` between `A` and `B` with `∀ u ∈ B, ∃ w ∈ A, s(u, w) ∈ E_btwn`
and `∀ v ∈ A, deg E_btwn v ≤ 2 * r`, there exists a parent map `par` such that `E' = E_btwn \ E_sig`
has NO `2r`-regular connected component. -/
lemma exists_sigma_no_2r_reg {n r : ℕ} (hr : 1 ≤ r) (A B : Finset (Fin n))
    (E_btwn : Finset (Sym2 (Fin n))) (hBip : IsBipartite A B E_btwn)
    (hPar_ex : ∀ u ∈ B, ∃ w ∈ A, s(u, w) ∈ E_btwn)
    (hDegA : ∀ v ∈ A, deg E_btwn v ≤ 2 * r) :
    ∃ par : Fin n → Fin n,
      (∀ u ∈ B, par u ∈ A ∧ s(u, par u) ∈ E_btwn) ∧
      ∀ C ∈ edgeComps (E_btwn \ B.image (fun u => s(u, par u))),
        ∃ w, 0 < deg C w ∧ deg C w ≠ 2 * r := by
  classical
  let IsValid : (Fin n → Fin n) → Prop := fun par =>
    ∀ u : Fin n, if u ∈ B then par u ∈ A ∧ s(u, par u) ∈ E_btwn else par u = u
  let ValidSet : Finset (Fin n → Fin n) := Finset.univ.filter IsValid
  have hValid_ne : ValidSet.Nonempty := by
    let par₀ : Fin n → Fin n := fun u =>
      if h : u ∈ B then (hPar_ex u h).choose else u
    refine ⟨par₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, fun u => ?_⟩⟩
    by_cases hu : u ∈ B
    · simp only [par₀, hu, dite_true, ↓reduceIte]
      exact (hPar_ex u hu).choose_spec
    · simp [par₀, hu]
  let remEdges : (Fin n → Fin n) → Finset (Sym2 (Fin n)) := fun par =>
    E_btwn \ B.image (fun u => s(u, par u))
  let badComps : (Fin n → Fin n) → Finset (Finset (Sym2 (Fin n))) := fun par =>
    (edgeComps (remEdges par)).filter (fun C => ∀ w, 0 < deg C w → deg C w = 2 * r)
  obtain ⟨par, hpar_mem, hpar_min⟩ :=
    Finset.exists_min_image ValidSet (fun p => (badComps p).card) hValid_ne
  have hpar_valid : ∀ u ∈ B, par u ∈ A ∧ s(u, par u) ∈ E_btwn := by
    intro u hu
    have h := (Finset.mem_filter.1 hpar_mem).2 u
    simpa [hu] using h
  refine ⟨par, hpar_valid, ?_⟩
  -- Prove `badComps par = ∅`!
  intro C hC
  by_contra hbad
  push Not at hbad
  have hC_bad : C ∈ badComps par := Finset.mem_filter.2 ⟨hC, hbad⟩
  -- Pick an edge `s(w, u) ∈ C` with `w ∈ A, u ∈ B`
  have hC_sub : C ⊆ remEdges par := by
    simp only [edgeComps, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and] at hC
    obtain ⟨⟨z, rfl⟩, _⟩ := hC
    exact edgeComp_subset _ z
  have hC_ne : C.Nonempty := (Finset.mem_filter.1 hC).2
  obtain ⟨e₀, he₀⟩ := hC_ne
  obtain ⟨w, hwA, u, huB, heq₀⟩ := hBip.2 e₀ (Finset.mem_sdiff.1 (hC_sub he₀)).1
  subst heq₀
  have hloopC : Loopless C := fun e he => hBip.loopless e (Finset.mem_sdiff.1 (hC_sub he)).1
  have hevenC : ∀ x, Even (deg C x) := by
    intro x
    by_cases hx : 0 < deg C x
    · rw [hbad x hx]; exact ⟨r, by omega⟩
    · have h0 : deg C x = 0 := by omega
      rw [h0]; exact ⟨0, rfl⟩
  have hdegC_w : deg C w = 2 * r :=
    hbad w (Finset.card_pos.2 ⟨s(w, u), mem_inc_iff.2 ⟨he₀, Sym2.mem_mk_left _ _⟩⟩)
  -- Check `w' := par u ∈ A`: `s(u, w') ∈ E_sig` and `w' ≠ w` and `deg C w' = 0`!
  let w' := par u
  have hw'A : w' ∈ A := (hpar_valid u huB).1
  have huw'_btwn : s(u, w') ∈ E_btwn := (hpar_valid u huB).2
  have huw'_sig : s(u, w') ∈ B.image (fun x => s(x, par x)) := Finset.mem_image_of_mem _ huB
  have hrem_disj : Disjoint (remEdges par) (B.image (fun x => s(x, par x))) :=
    Finset.sdiff_disjoint
  have hrem_union : remEdges par ∪ B.image (fun x => s(x, par x)) = E_btwn := by
    apply Finset.sdiff_union_of_subset
    intro e he
    obtain ⟨x, hxB, rfl⟩ := Finset.mem_image.1 he
    exact (hpar_valid x hxB).2
  have hdeg_split : ∀ x, deg (remEdges par) x + deg (B.image (fun y => s(y, par y))) x = deg E_btwn x := by
    intro x; rw [← deg_union hrem_disj x, hrem_union]
  have hdeg_rem_C : ∀ x, 0 < deg C x → deg C x = deg (remEdges par) x := by
    intro x hx
    simp only [edgeComps, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and] at hC
    obtain ⟨⟨z, rfl⟩, _⟩ := hC
    rcases edgeComp_deg_eq_or_zero (remEdges par) z x with ⟨_, heq⟩ | ⟨_, h0⟩
    · exact heq
    · rw [h0] at hx; exact False.elim (Nat.lt_irrefl 0 hx)
  have hdegC_w'0 : deg C w' = 0 := by
    by_contra hne0
    have hpos : 0 < deg C w' := Nat.pos_of_ne_zero hne0
    have h2r : deg (remEdges par) w' = 2 * r := by rw [← hdeg_rem_C w' hpos, hbad w' hpos]
    have hsig_pos : 0 < deg (B.image (fun y => s(y, par y))) w' :=
      Finset.card_pos.2 ⟨s(u, w'), mem_inc_iff.2 ⟨huw'_sig, Sym2.mem_mk_right _ _⟩⟩
    have htot := hdeg_split w'
    have hle := hDegA w' hw'A
    omega
  have hw_ne_w' : w ≠ w' := by
    intro hEq; rw [hEq] at hdegC_w; omega
  -- Swap `par' := Function.update par u w`
  let par' : Fin n → Fin n := Function.update par u w
  have hpar'_valid : par' ∈ ValidSet := by
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun x => ?_⟩
    by_cases hxu : x = u
    · subst hxu
      simp only [par', Function.update_self, huB, ↓reduceIte]
      exact ⟨hwA, by rw [Sym2.eq_swap]; exact (Finset.mem_sdiff.1 (hC_sub he₀)).1⟩
    · simp only [par', Function.update_of_ne hxu]
      exact (Finset.mem_filter.1 hpar_mem).2 x
  -- Exact formula for `remEdges par'` = `insert s(u, w') ((remEdges par).erase s(w, u))`!
  have hsig_par' : B.image (fun x => s(x, par' x)) =
      insert s(u, w) ((B.image (fun x => s(x, par x))).erase s(u, w')) := by
    have hsig_inj : ∀ p : Fin n → Fin n, (∀ x ∈ B, p x ∈ A) →
        ∀ x ∈ B, ∀ y ∈ B, s(x, p x) = s(y, p y) → x = y := by
      intro p hp x hx y hy heq
      simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
      rcases heq with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · rfl
      · exact False.elim (Finset.disjoint_left.1 hBip.1 (hp y hy) hx)
    ext e
    simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_erase]
    constructor
    · rintro ⟨x, hxB, rfl⟩
      by_cases hxu : x = u
      · subst hxu; left; simp [par']
      · right
        refine ⟨?_, x, hxB, by simp [par', hxu]⟩
        intro hEq
        simp only [par', Function.update_of_ne hxu] at hEq
        exact hxu (hsig_inj par (fun z hz => (hpar_valid z hz).1) x hxB u huB hEq)
    · rintro (rfl | ⟨hne, x, hxB, rfl⟩)
      · exact ⟨u, huB, by simp [par']⟩
      · have hxu : x ≠ u := fun h => hne (by subst h; rfl)
        exact ⟨x, hxB, by simp [par', hxu]⟩
  have hrem_par' : remEdges par' = insert s(u, w') ((remEdges par).erase s(w, u)) := by
    ext e
    simp only [remEdges, hsig_par', Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
    have hnot_swu_sig : s(w, u) ∉ B.image (fun x => s(x, par x)) :=
      (Finset.mem_sdiff.1 (hC_sub he₀)).2
    have hswu_ne_suw' : s(w, u) ≠ s(u, w') := by
      intro hEq
      rw [hEq] at hnot_swu_sig
      exact hnot_swu_sig huw'_sig
    constructor
    · rintro ⟨he_btwn, hnot⟩
      push Not at hnot
      by_cases he1 : e = s(u, w')
      · exact Or.inl he1
      · right
        refine ⟨?_, he_btwn, fun hmem => hnot.2 he1 hmem⟩
        intro hEq
        rw [hEq, Sym2.eq_swap] at hnot
        exact hnot.1 rfl
    · rintro (rfl | ⟨hne, he_btwn, hnot_sig⟩)
      · refine ⟨huw'_btwn, ?_⟩
        rintro (h1 | ⟨h2, _⟩)
        · exact hswu_ne_suw' (by rw [Sym2.eq_swap]; exact h1.symm)
        · exact h2 rfl
      · refine ⟨he_btwn, ?_⟩
        rintro (h1 | ⟨_, h2⟩)
        · exact hne (by rw [h1, Sym2.eq_swap])
        · exact hnot_sig h2
  -- By `even_deg_erase_reachable`, `u` and `w` stay reachable in `C.erase s(w, u) ⊆ remEdges par'`!
  have huw_reach' : (toGraph (remEdges par')).Reachable u w := by
    have hr := even_deg_erase_reachable C hloopC hevenC (by rw [Sym2.eq_swap]; exact he₀)
    have hsub : C.erase s(u, w) ⊆ remEdges par' := by
      rw [hrem_par']
      intro e he
      rw [Finset.mem_erase] at he
      refine Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨?_, hC_sub he.2⟩)
      intro hEq; exact he.1 (by rw [hEq, Sym2.eq_swap])
    obtain ⟨p⟩ := hr
    have lift : ∀ {a b : Fin n}, (toGraph (C.erase s(u, w))).Walk a b →
        (toGraph (remEdges par')).Reachable a b := by
      intro a b q
      induction q with
      | nil => exact Reachable.refl _
      | @cons x y z hxy _ ih =>
        exact (SimpleGraph.Adj.reachable (G := toGraph (remEdges par')) ⟨hxy.1, hsub hxy.2⟩).trans ih
    exact lift p
  -- Every component `D ∈ badComps par'` must belong to `(badComps par).erase C`!
  have hbad_sub : badComps par' ⊆ (badComps par).erase C := by
    intro D hD
    have hD_comp : D ∈ edgeComps (remEdges par') := (Finset.mem_filter.1 hD).1
    have hD_reg : ∀ x, 0 < deg D x → deg D x = 2 * r := (Finset.mem_filter.1 hD).2
    -- Note `deg (remEdges par') w = 2 * r - 1` (since `s(w, u)` was erased and `w ≠ u, w ≠ w'`)!
    have hdeg'_w : deg (remEdges par') w = 2 * r - 1 := by
      have hinc_w : inc (remEdges par') w = (inc (remEdges par) w).erase s(w, u) := by
        rw [hrem_par']
        ext e
        simp only [mem_inc_iff, Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro ⟨rfl | ⟨hne, hmem⟩, hwe⟩
          · simp only [Sym2.mem_iff] at hwe
            rcases hwe with h1 | h2
            · exact False.elim (Finset.disjoint_left.1 hBip.1 hwA (h1 ▸ huB))
            · exact False.elim (hw_ne_w' h2)
          · exact ⟨hne, hmem, hwe⟩
        · rintro ⟨hne, hmem, hwe⟩
          exact ⟨Or.inr ⟨hne, hmem⟩, hwe⟩
      have hmem_w : s(w, u) ∈ inc (remEdges par) w :=
        mem_inc_iff.2 ⟨hC_sub he₀, Sym2.mem_mk_left _ _⟩
      have hdeg_rem_w : deg (remEdges par) w = 2 * r := by
        rw [← hdeg_rem_C w (by omega), hdegC_w]
      rw [deg, hinc_w, Finset.card_erase_of_mem hmem_w, ← deg, hdeg_rem_w]
    -- Show `D` CANNOT contain any vertex reachable from `w` in `remEdges par'` (because `deg (remEdges par') w = 2 * r - 1 ≠ 2 * r`)!
    have hD_not_w : ∀ x, 0 < deg D x → ¬ (toGraph (remEdges par')).Reachable x w := by
      intro x hx hreach
      have hD_eq : D = edgeComp (remEdges par') w := by
        simp only [edgeComps, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and] at hD_comp
        obtain ⟨⟨z, rfl⟩, _⟩ := hD_comp
        obtain ⟨e, he⟩ := Finset.card_pos.1 hx
        have hzx : (toGraph (remEdges par')).Reachable z x :=
          (mem_edgeComp_iff.1 (mem_inc_iff.1 he).1).2 x (mem_inc_iff.1 he).2
        exact edgeComp_eq_of_reachable (hzx.trans hreach)
      have hdw : deg D w = 2 * r - 1 := by
        rw [hD_eq]
        rcases edgeComp_deg_eq_or_zero (remEdges par') w w with ⟨_, heq⟩ | ⟨hnot, _⟩
        · rw [heq, hdeg'_w]
        · exact False.elim (hnot (Reachable.refl w))
      have h2r := hD_reg w (by omega)
      omega
    -- Consequently, `D` contains NEITHER `s(u, w')` NOR any edge incident to `u`, `w`, or `w'`!
    have hD_not_edge : s(u, w') ∉ D := by
      intro hmem
      have hpos : 0 < deg D u := Finset.card_pos.2 ⟨s(u, w'), mem_inc_iff.2 ⟨hmem, Sym2.mem_mk_left _ _⟩⟩
      exact hD_not_w u hpos huw_reach'
    -- Therefore every edge `e ∈ D` lies in `remEdges par`, and every edge of `remEdges par` reachable from `D`
    -- is in `remEdges par'` (because no walk from `D` in `remEdges par` can ever hit `u` or `w`!).
    have hD_ne : D.Nonempty := (Finset.mem_filter.1 hD_comp).2
    obtain ⟨eD, heD⟩ := hD_ne
    have hD_sub' : D ⊆ remEdges par' := by
      simp only [edgeComps, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and] at hD_comp
      obtain ⟨⟨z, rfl⟩, _⟩ := hD_comp
      exact edgeComp_subset _ z
    induction eD using Sym2.ind with
    | _ d₁ d₂ =>
      have hd₁_pos : 0 < deg D d₁ := Finset.card_pos.2 ⟨s(d₁, d₂), mem_inc_iff.2 ⟨heD, Sym2.mem_mk_left _ _⟩⟩
      have hD_is_d₁ : D = edgeComp (remEdges par') d₁ := by
        simp only [edgeComps, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and] at hD_comp
        obtain ⟨⟨z, rfl⟩, _⟩ := hD_comp
        exact edgeComp_eq_of_reachable ((mem_edgeComp_iff.1 heD).2 d₁ (Sym2.mem_mk_left _ _))
      -- Clean reachability equivalence by walking from `d₁`!
      have hreach_fwd : ∀ {a b : Fin n}, (toGraph (remEdges par')).Walk a b →
          (toGraph (remEdges par')).Reachable d₁ a → (toGraph (remEdges par)).Reachable a b := by
        intro a b p
        induction p with
        | nil => intro _; exact Reachable.refl _
        | @cons x y z hxy _ ih =>
          intro hdx
          have hxy_mem : s(x, y) ∈ remEdges par := by
            have hm := hxy.2
            rw [hrem_par', Finset.mem_insert, Finset.mem_erase] at hm
            rcases hm with hEq | ⟨_, hm'⟩
            · -- `s(x, y) = s(u, w')` means `x = u` or `x = w'`, both reachable to `w` in `remEdges par'`!
              have hxw : (toGraph (remEdges par')).Reachable x w := by
                have hx_in : x ∈ s(u, w') := by rw [← hEq]; exact Sym2.mem_mk_left _ _
                simp only [Sym2.mem_iff] at hx_in
                rcases hx_in with rfl | rfl
                · exact huw_reach'
                · have huw'_adj : (toGraph (remEdges par')).Adj w' u := by
                    refine ⟨fun h => Finset.disjoint_left.1 hBip.1 hw'A (h ▸ huB), ?_⟩
                    rw [Sym2.eq_swap, hrem_par']; exact Finset.mem_insert_self _ _
                  exact huw'_adj.reachable.trans huw_reach'
              exact False.elim (hD_not_w d₁ hd₁_pos (hdx.trans hxw))
            · exact hm'
          exact (SimpleGraph.Adj.reachable (G := toGraph (remEdges par)) ⟨hxy.1, hxy_mem⟩).trans
            (ih (hdx.trans hxy.reachable))
      have hreach_bwd : ∀ {a b : Fin n}, (toGraph (remEdges par)).Walk a b →
          (toGraph (remEdges par')).Reachable d₁ a → (toGraph (remEdges par')).Reachable a b := by
        intro a b p
        induction p with
        | nil => intro _; exact Reachable.refl _
        | @cons x y z hxy _ ih =>
          intro hdx
          have hxy_mem : s(x, y) ∈ remEdges par' := by
            rw [hrem_par']
            refine Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨?_, hxy.2⟩)
            intro hEq
            have hxw : (toGraph (remEdges par')).Reachable x w := by
              have hx_in : x ∈ s(w, u) := by rw [← hEq]; exact Sym2.mem_mk_left _ _
              simp only [Sym2.mem_iff] at hx_in
              rcases hx_in with rfl | rfl
              · exact Reachable.refl _
              · exact huw_reach'
            exact hD_not_w d₁ hd₁_pos (hdx.trans hxw)
          have hadj' : (toGraph (remEdges par')).Adj x y := ⟨hxy.1, hxy_mem⟩
          exact hadj'.reachable.trans (ih (hdx.trans hadj'.reachable))
      have hD_eq_par : D = edgeComp (remEdges par) d₁ := by
        rw [hD_is_d₁]
        ext e
        simp only [mem_edgeComp_iff]
        constructor
        · rintro ⟨he', hre'⟩
          induction e using Sym2.ind with
          | _ a b =>
            have ha := hre' a (Sym2.mem_mk_left _ _)
            have hb := hre' b (Sym2.mem_mk_right _ _)
            have he_par : s(a, b) ∈ remEdges par := by
              rw [hrem_par', Finset.mem_insert, Finset.mem_erase] at he'
              rcases he' with hEq | ⟨_, hm'⟩
              · have haw : (toGraph (remEdges par')).Reachable a w := by
                  have ha_in : a ∈ s(u, w') := by rw [← hEq]; exact Sym2.mem_mk_left _ _
                  simp only [Sym2.mem_iff] at ha_in
                  rcases ha_in with rfl | rfl
                  · exact huw_reach'
                  · have huw'_adj : (toGraph (remEdges par')).Adj w' u := by
                      refine ⟨fun h => Finset.disjoint_left.1 hBip.1 hw'A (h ▸ huB), ?_⟩
                      rw [Sym2.eq_swap, hrem_par']; exact Finset.mem_insert_self _ _
                    exact huw'_adj.reachable.trans huw_reach'
                exact False.elim (hD_not_w d₁ hd₁_pos (ha.trans haw))
              · exact hm'
            refine ⟨he_par, fun x hx => ?_⟩
            obtain ⟨px⟩ := hre' x hx
            exact hreach_fwd px (Reachable.refl d₁)
        · rintro ⟨he_par, hre_par⟩
          induction e using Sym2.ind with
          | _ a b =>
            have ha : (toGraph (remEdges par')).Reachable d₁ a := by
              obtain ⟨pa⟩ := hre_par a (Sym2.mem_mk_left _ _)
              exact hreach_bwd pa (Reachable.refl d₁)
            have he' : s(a, b) ∈ remEdges par' := by
              rw [hrem_par']
              refine Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨?_, he_par⟩)
              intro hEq
              have haw : (toGraph (remEdges par')).Reachable a w := by
                have ha_in : a ∈ s(w, u) := by rw [← hEq]; exact Sym2.mem_mk_left _ _
                simp only [Sym2.mem_iff] at ha_in
                rcases ha_in with rfl | rfl
                · exact Reachable.refl _
                · exact huw_reach'
              exact hD_not_w d₁ hd₁_pos (ha.trans haw)
            refine ⟨he', fun x hx => ?_⟩
            obtain ⟨px⟩ := hre_par x hx
            exact hreach_bwd px (Reachable.refl d₁)
      have hD_in_par : D ∈ badComps par := by
        refine Finset.mem_filter.2 ⟨?_, hD_reg⟩
        rw [hD_eq_par]
        refine Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨d₁, Finset.mem_univ _, rfl⟩, ?_⟩
        rw [← hD_eq_par]; exact ⟨s(d₁, d₂), heD⟩
      have hD_ne_C : D ≠ C := by
        intro hEq
        rw [hEq] at hD_not_w
        exact hD_not_w w (by omega) (Reachable.refl w)
      exact Finset.mem_erase.2 ⟨hD_ne_C, hD_in_par⟩
  have hlt : (badComps par').card < (badComps par).card := by
    calc (badComps par').card
        ≤ ((badComps par).erase C).card := Finset.card_le_card hbad_sub
      _ = (badComps par).card - 1 := Finset.card_erase_of_mem hC_bad
      _ < (badComps par).card := by
          have hpos : 0 < (badComps par).card := Finset.card_pos.2 ⟨C, hC_bad⟩
          omega
  have hmin := hpar_min par' hpar'_valid
  omega

/-- Every connected `(2r + 1)`-regular graph (`r ≥ 1`) on `Fin n` is antimagic. -/
theorem antimagic_of_odd_regular {n r : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hConn : G.Connected) (hReg : G.IsRegularOfDegree (2 * r + 1)) (hr : 1 ≤ r) :
    Antimagic G := by
  classical
  let B := mkBFSDecomp G hConn hReg (by omega)
  -- For `i = 1`, `par 1 u = B.root`; for `2 ≤ i ≤ B.depth`, choose `par i` via `exists_sigma_no_2r_reg`!
  have hbtwn_degA : ∀ i, 2 ≤ i → i ≤ B.depth → ∀ v ∈ B.layer (i - 1),
      deg (B.betweenEdges i) v ≤ 2 * r := by
    intro i hi hile v hv
    have hv_ne : v ≠ B.root := by
      intro hEq
      have hlv : B.level v = i - 1 := (Finset.mem_filter.1 hv).2
      rw [(B.level_zero_iff v).2 hEq] at hlv
      omega
    obtain ⟨w, hvw, hlw⟩ := B.exists_parent v hv_ne
    have hpar_mem : s(v, w) ∈ inc G.edgeFinset v :=
      mem_inc_iff.2 ⟨(G.mem_edgeFinset).2 hvw, Sym2.mem_mk_left _ _⟩
    have hpar_not : s(v, w) ∉ inc (B.betweenEdges i) v := by
      intro hm
      have h1 := (mem_inc_iff.1 hm).1
      obtain ⟨a, ha, b, hb, heq⟩ := (B.betweenEdges_bipartite (by omega : 1 ≤ i)).2 _ h1
      simp only [BFSDecomp.layer, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      have hlv : B.level v = i - 1 := (Finset.mem_filter.1 hv).2
      simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    have hsub : inc (B.betweenEdges i) v ⊆ (inc G.edgeFinset v).erase s(v, w) := by
      intro e he
      refine Finset.mem_erase.2 ⟨fun hEq => hpar_not (hEq ▸ he), ?_⟩
      rw [mem_inc_iff] at he ⊢
      exact ⟨(Finset.mem_filter.1 he.1).1, he.2⟩
    have hcard_v : (inc G.edgeFinset v).card = 2 * r + 1 := by
      rw [inc_edgeFinset_eq, G.card_incidenceFinset_eq_degree, hReg]
    calc deg (B.betweenEdges i) v
        ≤ ((inc G.edgeFinset v).erase s(v, w)).card := Finset.card_le_card hsub
      _ = 2 * r := by rw [Finset.card_erase_of_mem hpar_mem, hcard_v]; omega
  have hbtwn_par_ex : ∀ i, 1 ≤ i → i ≤ B.depth → ∀ u ∈ B.layer i,
      ∃ w ∈ B.layer (i - 1), s(u, w) ∈ B.betweenEdges i := by
    intro i hi hile u hu
    have hlu : B.level u = i := (Finset.mem_filter.1 hu).2
    have hu_ne : u ≠ B.root := fun h => by rw [(B.level_zero_iff u).2 h] at hlu; omega
    obtain ⟨w, huw, hlw⟩ := B.exists_parent u hu_ne
    refine ⟨w, Finset.mem_filter.2 ⟨Finset.mem_univ w, by omega⟩, ?_⟩
    refine Finset.mem_filter.2 ⟨(G.mem_edgeFinset).2 huw,
      ⟨w, Sym2.mem_mk_right _ _, by omega⟩, ⟨u, Sym2.mem_mk_left _ _, hlu⟩⟩
  let par : ℕ → Fin n → Fin n := fun i =>
    if h : 2 ≤ i ∧ i ≤ B.depth then
      (exists_sigma_no_2r_reg hr (B.layer (i - 1)) (B.layer i) (B.betweenEdges i)
        (B.betweenEdges_bipartite (by omega)) (hbtwn_par_ex i (by omega) h.2)
        (hbtwn_degA i h.1 h.2)).choose
    else fun _ => B.root
  have hpar_spec : ∀ i, 1 ≤ i → i ≤ B.depth →
      (∀ u ∈ B.layer i, par i u ∈ B.layer (i - 1) ∧ s(u, par i u) ∈ B.betweenEdges i) ∧
      (2 ≤ i → ∀ C ∈ edgeComps (B.betweenEdges i \ (B.layer i).image (fun u => s(u, par i u))),
        ∃ w, 0 < deg C w ∧ deg C w ≠ 2 * r) := by
    intro i hi hile
    by_cases hi2 : 2 ≤ i
    · have hcond : 2 ≤ i ∧ i ≤ B.depth := ⟨hi2, hile⟩
      dsimp only [par]
      rw [dif_pos hcond]
      have hsp := (exists_sigma_no_2r_reg hr (B.layer (i - 1)) (B.layer i) (B.betweenEdges i)
        (B.betweenEdges_bipartite (by omega)) (hbtwn_par_ex i (by omega) hile)
        (hbtwn_degA i hi2 hile)).choose_spec
      exact ⟨hsp.1, fun _ => hsp.2⟩
    · have hi1 : i = 1 := by omega
      subst hi1
      have hcond : ¬ (2 ≤ 1 ∧ 1 ≤ B.depth) := by omega
      dsimp only [par]
      rw [dif_neg hcond]
      refine ⟨fun u hu => ?_, fun h => by omega⟩
      refine ⟨by rw [Nat.sub_self, B.layer_zero]; exact Finset.mem_singleton_self _, ?_⟩
      rw [B.betweenEdges_one_eq]
      exact Finset.mem_image_of_mem _ hu
  let midE : ℕ → Finset (Sym2 (Fin n)) := fun i =>
    B.betweenEdges i \ (B.layer i).image (fun u => s(u, par i u))
  have hmid_one : midE 1 = ∅ := by
    dsimp only [midE]
    have hcond : ¬ (2 ≤ 1 ∧ 1 ≤ B.depth) := by omega
    have hpar1 : par 1 = fun _ => B.root := by dsimp only [par]; rw [dif_neg hcond]
    rw [hpar1, B.betweenEdges_one_eq, Finset.sdiff_self]
  -- For each `i ∈ [2 .. B.depth]`, apply `exists_bipartite_alternating_labeling` to `midE i`!
  -- Every Eulerian component `C` of `midE i` has some vertex `u₀` with `0 < deg C u₀ ≤ 2 * r - 2`!
  have hmid_deg_le : ∀ i, 2 ≤ i → i ≤ B.depth → ∀ w : Fin n, deg (midE i) w ≤ 2 * r := by
    intro i hi hile w
    by_cases hwA : w ∈ B.layer (i - 1)
    · exact le_trans (Finset.card_le_card (Finset.filter_subset_filter _ Finset.sdiff_subset))
        (hbtwn_degA i hi hile w hwA)
    · by_cases hwB : w ∈ B.layer i
      · have hsig_mem : s(w, par i w) ∈ inc G.edgeFinset w :=
          mem_inc_iff.2 ⟨(Finset.mem_filter.1 ((hpar_spec i (by omega) hile).1 w hwB).2).1,
            Sym2.mem_mk_left _ _⟩
        have hsig_not : s(w, par i w) ∉ inc (midE i) w := by
          intro hm
          have h1 := (mem_inc_iff.1 hm).1
          exact (Finset.mem_sdiff.1 h1).2 (Finset.mem_image_of_mem _ hwB)
        have hsub : inc (midE i) w ⊆ (inc G.edgeFinset w).erase s(w, par i w) := by
          intro e he
          refine Finset.mem_erase.2 ⟨fun hEq => hsig_not (hEq ▸ he), ?_⟩
          rw [mem_inc_iff] at he ⊢
          exact ⟨(Finset.mem_filter.1 (Finset.mem_sdiff.1 he.1).1).1, he.2⟩
        have hcard_w : (inc G.edgeFinset w).card = 2 * r + 1 := by
          rw [inc_edgeFinset_eq, G.card_incidenceFinset_eq_degree, hReg]
        calc deg (midE i) w
            ≤ ((inc G.edgeFinset w).erase s(w, par i w)).card := Finset.card_le_card hsub
          _ = 2 * r := by rw [Finset.card_erase_of_mem hsig_mem, hcard_w]; omega
      · -- `w ∉ layer (i - 1) ∪ layer i`, so `deg (midE i) w = 0`
        have h0 : inc (midE i) w = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro e he
          rw [mem_inc_iff] at he
          obtain ⟨a, ha, b, hb, rfl⟩ :=
            (B.betweenEdges_bipartite (by omega : 1 ≤ i)).2 e (Finset.mem_sdiff.1 he.1).1
          simp only [Sym2.mem_iff] at he
          rcases he.2 with rfl | rfl
          · exact hwA ha
          · exact hwB hb
        rw [deg, h0]; simp
  let chooseStartOdd : ℕ → Finset (Sym2 (Fin n)) → Fin n × Bool := fun i C =>
    if h : ∃ w, 0 < deg C w ∧ deg C w ≤ 2 * r - 2 then
      (h.choose, decide (h.choose ∈ B.layer i))
    else (B.root, false)
  have hStartOdd : ∀ i, 2 ≤ i → i ≤ B.depth →
      ∀ C ∈ edgeComps (midE i), (∀ w, Even (deg C w)) →
        let (u₀, sh) := chooseStartOdd i C
        0 < deg C u₀ ∧ (u₀ ∈ B.layer (i - 1) → sh = false) ∧ deg C u₀ ≤ 2 * r - 2 := by
    intro i hi hile C hC hCev
    obtain ⟨w, hw_pos, hw_ne⟩ := (hpar_spec i (by omega) hile).2 hi C hC
    have hC_sub : C ⊆ midE i := by
      simp only [edgeComps, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and] at hC
      obtain ⟨⟨z, rfl⟩, _⟩ := hC
      exact edgeComp_subset _ z
    have hw_le : deg C w ≤ 2 * r :=
      le_trans (Finset.card_le_card (Finset.filter_subset_filter _ hC_sub)) (hmid_deg_le i hi hile w)
    obtain ⟨m, hm⟩ := hCev w
    have hex : ∃ x, 0 < deg C x ∧ deg C x ≤ 2 * r - 2 := ⟨w, hw_pos, by omega⟩
    dsimp only [chooseStartOdd]
    rw [dif_pos hex]
    have hch := hex.choose_spec
    refine ⟨hch.1, fun hA => ?_, hch.2⟩
    have hnotB : hex.choose ∉ B.layer i :=
      Finset.disjoint_left.1 (B.betweenEdges_bipartite (by omega : 1 ≤ i)).1 hA
    simp [hnotB]
  let fMidOdd : ℕ → Sym2 (Fin n) → ℕ := fun i =>
    if h : 2 ≤ i ∧ i ≤ B.depth then
      (exists_bipartite_alternating_labeling (B.layer (i - 1)) (B.layer i) (midE i)
        ((B.betweenEdges_bipartite (by omega)).subset Finset.sdiff_subset)
        (B.baseOffset i + (B.innerEdges i).card) (chooseStartOdd i)
        (fun C hC hCev => let hs := hStartOdd i h.1 h.2 C hC hCev; ⟨hs.1, hs.2.1⟩)).choose
    else fun _ => 0
  have hfMidOdd_spec : ∀ i (hi : 2 ≤ i) (hile : i ≤ B.depth),
      let D := B.baseOffset i + (B.innerEdges i).card
      let b := (midE i).card
      let S := 2 * D + b + 1
      IsIntervalLabeling (midE i) D (fMidOdd i) ∧
      (∀ v ∈ B.layer (i - 1),
        (∃ C ∈ edgeComps (midE i), (∀ w, Even (deg C w)) ∧
            chooseStartOdd i C = (v, false) ∧
            (deg (midE i) v / 2 - 1) * (S + 1) + (2 * D + 2) ≤ sumOf (fMidOdd i) (midE i) v) ∨
        (Even (deg (midE i) v) ∧ (deg (midE i) v / 2) * S ≤ sumOf (fMidOdd i) (midE i) v) ∨
        (Odd (deg (midE i) v) ∧ (deg (midE i) v / 2) * S + (D + 1) ≤ sumOf (fMidOdd i) (midE i) v)) ∧
      (∀ u ∈ B.layer i,
        (∃ C ∈ edgeComps (midE i), (∀ w, Even (deg C w)) ∧
            chooseStartOdd i C = (u, true) ∧
            sumOf (fMidOdd i) (midE i) u ≤ (deg (midE i) u / 2 - 1) * (S - 1) + (2 * D + 2 * b)) ∨
        (∃ C ∈ edgeComps (midE i), (∀ w, Even (deg C w)) ∧
            (chooseStartOdd i C).1 ∈ B.layer i ∧ (chooseStartOdd i C).2 = false ∧ 0 < deg C u ∧
            sumOf (fMidOdd i) (midE i) u ≤ (deg (midE i) u / 2) * (S + 1)) ∨
        (Even (deg (midE i) u) ∧ sumOf (fMidOdd i) (midE i) u ≤ (deg (midE i) u / 2) * S) ∨
        (Odd (deg (midE i) u) ∧ sumOf (fMidOdd i) (midE i) u ≤ (deg (midE i) u / 2) * S + (D + b))) := by
    intro i hi hile
    dsimp only [fMidOdd]
    rw [dif_pos ⟨hi, hile⟩]
    exact (exists_bipartite_alternating_labeling (B.layer (i - 1)) (B.layer i) (midE i)
      ((B.betweenEdges_bipartite (by omega)).subset Finset.sdiff_subset)
      (B.baseOffset i + (B.innerEdges i).card) (chooseStartOdd i)
      (fun C hC hCev => let hs := hStartOdd i hi hile C hC hCev; ⟨hs.1, hs.2.1⟩)).choose_spec
  -- Build `LevelSchemeData` with `linkEdges := fun _ => ∅` and `thresh i := r * S_i`!
  let scheme : LevelSchemeData (d := 2 * r + 1) B := {
    par := par
    par_mem := fun i hi hile => (hpar_spec i hi hile).1
    midEdges := midE
    linkEdges := fun _ => ∅
    mid_one := hmid_one
    link_one := rfl
    disj_mid_link := fun _ _ _ => Finset.disjoint_empty_right _
    disj_mid_sig := fun _ _ _ => Finset.sdiff_disjoint
    disj_link_sig := fun _ _ _ => Finset.disjoint_empty_left _
    btwn_eq := fun i hi hile => by
      simp only [Finset.union_empty, midE]
      symm
      apply Finset.sdiff_union_of_subset
      intro e he
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 he
      exact ((hpar_spec i hi hile).1 u hu).2
    fMid := fMidOdd
    fLink := fun _ _ => 0
    fMid_int := fun i hi hile => by
      by_cases hi2 : 2 ≤ i
      · exact (hfMidOdd_spec i hi2 hile).1
      · have hi1 : i = 1 := by omega
        subst hi1; rw [hmid_one]; exact isIntervalLabeling_empty _ _
    fLink_int := fun _ _ _ => isIntervalLabeling_empty _ _
    thresh := fun i => r * (2 * (B.baseOffset i + (B.innerEdges i).card) + (midE i).card + 1)
    upper_bound := fun i hi hile f hfMid _ hfSmall u hu => by
      let D := B.baseOffset i + (B.innerEdges i).card
      let b := (midE i).card
      let S := 2 * D + b + 1
      have ⟨_, _, hU⟩ := hfMidOdd_spec i hi hile
      -- Split `inc (G.edgeFinset.erase s(u, par i u)) u` into `inc (midE i) u` and the rest (subset of `innerEdges i ∪ betweenEdges (i + 1)`)!
      let Erem := G.edgeFinset.erase s(u, par i u)
      have hmid_sub_rem : inc (midE i) u ⊆ inc Erem u := by
        intro e he
        rw [mem_inc_iff] at he ⊢
        refine ⟨Finset.mem_erase.2 ⟨?_, (Finset.mem_filter.1 (Finset.mem_sdiff.1 he.1).1).1⟩, he.2⟩
        intro hEq
        exact (Finset.mem_sdiff.1 he.1).2 (hEq ▸ Finset.mem_image_of_mem _ hu)
      let S2 := inc Erem u \ inc (midE i) u
      have hS2_sub : ∀ e ∈ S2, e ∈ B.innerEdges i ∪ B.betweenEdges (i + 1) := by
        intro e he
        rw [Finset.mem_sdiff, mem_inc_iff] at he
        have he_inc : e ∈ inc G.edgeFinset u :=
          mem_inc_iff.2 ⟨Finset.mem_of_mem_erase he.1.1, he.1.2⟩
        rcases B.mem_inc_layer_classify (by omega) hu he_inc with hbt | hin | hnxt
        · exfalso
          apply he.2
          refine mem_inc_iff.2 ⟨Finset.mem_sdiff.2 ⟨hbt, ?_⟩, he.1.2⟩
          intro hsig
          obtain ⟨w, hw, hEq⟩ := Finset.mem_image.1 hsig
          have hpw := ((hpar_spec i (by omega) hile).1 w hw).1
          have hlu : B.level u = i := (Finset.mem_filter.1 hu).2
          have hlw : B.level w = i := (Finset.mem_filter.1 hw).2
          have hlpx : B.level (par i w) = i - 1 := (Finset.mem_filter.1 hpw).2
          have hu_in : u ∈ s(w, par i w) := hEq ▸ he.1.2
          simp only [Sym2.mem_iff] at hu_in
          rcases hu_in with rfl | rfl
          · exact (Finset.mem_erase.1 he.1.1).1 hEq.symm
          · omega
        · exact Finset.mem_union_left _ hin
        · exact Finset.mem_union_right _ hnxt
      have hcard_rem : (inc Erem u).card = 2 * r := by
        have h1 : inc Erem u = (inc G.edgeFinset u).erase s(u, par i u) := by
          ext e; simp only [mem_inc_iff, Erem, Finset.mem_erase]; tauto
        have hmem : s(u, par i u) ∈ inc G.edgeFinset u :=
          mem_inc_iff.2 ⟨(Finset.mem_filter.1 ((hpar_spec i (by omega) hile).1 u hu).2).1,
            Sym2.mem_mk_left _ _⟩
        rw [h1, Finset.card_erase_of_mem hmem, inc_edgeFinset_eq, G.card_incidenceFinset_eq_degree, hReg]
        omega
      have hS2_card : deg (midE i) u + S2.card = 2 * r := by
        rw [deg, ← Finset.card_union_of_disjoint Finset.disjoint_sdiff,
          Finset.union_sdiff_of_subset hmid_sub_rem, hcard_rem]
      have hsum_split : sumOf f Erem u = sumOf (fMidOdd i) (midE i) u + ∑ e ∈ S2, f e := by
        have hunion : inc (midE i) u ∪ S2 = inc Erem u := Finset.union_sdiff_of_subset hmid_sub_rem
        rw [sumOf, ← hunion, Finset.sum_union Finset.disjoint_sdiff]
        congr 1
        exact sumOf_congr hfMid u
      have hS2_sum : ∑ e ∈ S2, f e ≤ S2.card * D := by
        calc ∑ e ∈ S2, f e
            ≤ ∑ _e ∈ S2, D := Finset.sum_le_sum fun e he => hfSmall e (hS2_sub e he)
          _ = S2.card * D := by simp
      rw [hsum_split]
      change sumOf (fMidOdd i) (midE i) u + ∑ e ∈ S2, f e ≤ r * S
      -- Case-split on the 4 cases of `hU u hu`!
      rcases hU u hu with ⟨C, hC, hCev, hch, hbound⟩ | ⟨C, hC, hCev, hch1, hch2, _, _⟩ | ⟨hev, hbound⟩ | ⟨hodd, hbound⟩
      · -- Case 1: `u` is start vertex of Eulerian `C`, so `deg (midE i) u = deg C u ≤ 2 * r - 2`!
        have hC_deg_le : deg C u ≤ 2 * r - 2 := by
          have hs := hStartOdd i hi hile C hC hCev
          rw [hch] at hs; exact hs.2.2
        have hC_deg_eq : deg (midE i) u = deg C u := by
          have hpos : 0 < deg C u := by
            have hs := hStartOdd i hi hile C hC hCev
            rw [hch] at hs; exact hs.1
          simp only [edgeComps, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and] at hC
          obtain ⟨⟨z, rfl⟩, _⟩ := hC
          rcases edgeComp_deg_eq_or_zero (midE i) z u with ⟨_, heq⟩ | ⟨_, h0⟩
          · exact heq.symm
          · rw [h0] at hpos; exact False.elim (Nat.lt_irrefl 0 hpos)
        obtain ⟨m, hm⟩ := hCev u
        have hm_pos : 1 ≤ m := by
          have hs := hStartOdd i hi hile C hC hCev; rw [hch] at hs; omega
        have hm_le : m ≤ r - 1 := by omega
        have hS2_eq : S2.card = 2 * (r - m) := by omega
        have hmul : (m - 1) * (S - 1) + (2 * D + 2 * b) + (2 * (r - m)) * D ≤ r * S := by
          have : 2 * (r - m) * D = (r - m) * (2 * D) := by ring
          have h1 : (r - m - 1) * (2 * D) ≤ (r - m - 1) * S := Nat.mul_le_mul_left _ (by omega)
          have h2 : (m - 1) * (S - 1) ≤ (m - 1) * S := Nat.mul_le_mul_left _ (by omega)
          have h3 : (2 * D + 2 * b) + 2 * D ≤ 2 * S := by dsimp only [S]; omega
          have h4 : (m - 1) * S + 2 * S + (r - m - 1) * S = r * S := by
            have : (m - 1) + 2 + (r - m - 1) = r := by omega
            calc (m - 1) * S + 2 * S + (r - m - 1) * S
                = ((m - 1) + 2 + (r - m - 1)) * S := by ring
              _ = r * S := by rw [this]
          have h5 : (r - m) * (2 * D) = 2 * D + (r - m - 1) * (2 * D) := by
            have hrm : r - m = 1 + (r - m - 1) := by omega
            calc (r - m) * (2 * D) = (1 + (r - m - 1)) * (2 * D) := by conv_lhs => rw [hrm]
              _ = 2 * D + (r - m - 1) * (2 * D) := by ring
          omega
        have hdiv : deg (midE i) u / 2 = m := by omega
        rw [hdiv] at hbound
        change sumOf (fMidOdd i) (midE i) u ≤ (m - 1) * (S - 1) + (2 * D + 2 * b) at hbound
        rw [hS2_eq] at hS2_sum
        omega
      · -- Case 2: impossible because `chooseStartOdd i C` sets `sh = decide (u₀ ∈ B.layer i)` = `true` when `u₀ ∈ B.layer i`!
        exfalso
        have hs := hStartOdd i hi hile C hC hCev
        have hex : ∃ w, 0 < deg C w ∧ deg C w ≤ 2 * r - 2 := ⟨(chooseStartOdd i C).1, hs.1, hs.2.2⟩
        dsimp only [chooseStartOdd] at hch1 hch2
        rw [dif_pos hex] at hch1 hch2
        simp [hch1] at hch2
      · -- Case 3: `Even (deg (midE i) u)` -> `deg (midE i) u = 2m`, `S2.card = 2(r - m)`!
        obtain ⟨m, hm⟩ := hev
        have hdiv : deg (midE i) u / 2 = m := by omega
        have hS2_eq : S2.card = 2 * (r - m) := by omega
        rw [hdiv] at hbound
        change sumOf (fMidOdd i) (midE i) u ≤ m * S at hbound
        rw [hS2_eq] at hS2_sum
        have h1 : 2 * (r - m) * D ≤ (r - m) * S := by
          have : 2 * (r - m) * D = (r - m) * (2 * D) := by ring
          rw [this]; exact Nat.mul_le_mul_left _ (by omega)
        have h2 : m * S + (r - m) * S = r * S := by
          have : m + (r - m) = r := by omega
          calc m * S + (r - m) * S = (m + (r - m)) * S := by ring
            _ = r * S := by rw [this]
        omega
      · -- Case 4: `Odd (deg (midE i) u)` -> `deg (midE i) u = 2m + 1 ≤ 2r - 1`, `S2.card = 2(r - m - 1) + 1`!
        obtain ⟨m, hm⟩ := hodd
        have hdiv : deg (midE i) u / 2 = m := by omega
        have hm_lt : m < r := by omega
        have hS2_eq : S2.card = 1 + 2 * (r - m - 1) := by omega
        rw [hdiv] at hbound
        change sumOf (fMidOdd i) (midE i) u ≤ m * S + (D + b) at hbound
        rw [hS2_eq] at hS2_sum
        have hmul : (1 + 2 * (r - m - 1)) * D = D + (r - m - 1) * (2 * D) := by ring
        have h1 : (r - m - 1) * (2 * D) ≤ (r - m - 1) * S := Nat.mul_le_mul_left _ (by omega)
        have h2 : m * S + S + (r - m - 1) * S = r * S := by
          have : m + 1 + (r - m - 1) = r := by omega
          calc m * S + S + (r - m - 1) * S = (m + 1 + (r - m - 1)) * S := by ring
            _ = r * S := by rw [this]
        omega
    lower_bound := fun i hi hile f hfMid _ hfBig v hv => by
      let D := B.baseOffset i + (B.innerEdges i).card
      let b := (midE i).card
      let S := 2 * D + b + 1
      have ⟨_, hV, _⟩ := hfMidOdd_spec i hi hile
      let Erem := G.edgeFinset.erase s(v, par (i - 1) v)
      have hmid_sub_rem : inc (midE i) v ⊆ inc Erem v := by
        intro e he
        rw [mem_inc_iff] at he ⊢
        have he_btwn : e ∈ B.betweenEdges i := (Finset.mem_sdiff.1 he.1).1
        have hne : e ≠ s(v, par (i - 1) v) := by
          intro hEq
          have h1 : s(v, par (i - 1) v) ∈ B.betweenEdges (i - 1) :=
            ((hpar_spec (i - 1) (by omega) (by omega)).1 v hv).2
          exact Finset.disjoint_left.1 (B.disjoint_between_between (by omega) (by omega) (by omega))
            (hEq ▸ he_btwn) h1
        exact ⟨Finset.mem_erase.2 ⟨hne, (Finset.mem_filter.1 he_btwn).1⟩, he.2⟩
      let S2 := inc Erem v \ inc (midE i) v
      have hS2_sub : ∀ e ∈ S2,
          e ∈ (B.layer i).image (fun w => s(w, par i w)) ∪
            B.innerEdges (i - 1) ∪ (B.betweenEdges (i - 1) \
              (B.layer (i - 1)).image (fun w => s(w, par (i - 1) w))) := by
        intro e he
        rw [Finset.mem_sdiff, mem_inc_iff] at he
        have he_inc : e ∈ inc G.edgeFinset v :=
          mem_inc_iff.2 ⟨Finset.mem_of_mem_erase he.1.1, he.1.2⟩
        rcases B.mem_inc_layer_classify (by omega : 1 ≤ i - 1) hv he_inc with hprev | hin | hnxt
        · refine Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨hprev, ?_⟩)
          intro hsig
          obtain ⟨w, hw, hEq⟩ := Finset.mem_image.1 hsig
          have hpw := ((hpar_spec (i - 1) (by omega) (by omega)).1 w hw).1
          have hlv : B.level v = i - 1 := (Finset.mem_filter.1 hv).2
          have hlw : B.level w = i - 1 := (Finset.mem_filter.1 hw).2
          have hlpx : B.level (par (i - 1) w) = i - 1 - 1 := (Finset.mem_filter.1 hpw).2
          have hv_in : v ∈ s(w, par (i - 1) w) := hEq ▸ he.1.2
          simp only [Sym2.mem_iff] at hv_in
          rcases hv_in with rfl | rfl
          · exact (Finset.mem_erase.1 he.1.1).1 hEq.symm
          · omega
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ hin)
        · have hsub1 : i - 1 + 1 = i := by omega
          rw [hsub1] at hnxt
          have hmem_sig : e ∈ (B.layer i).image (fun w => s(w, par i w)) := by
            by_contra hnot
            exact he.2 (mem_inc_iff.2 ⟨Finset.mem_sdiff.2 ⟨hnxt, hnot⟩, he.1.2⟩)
          exact Finset.mem_union_left _ (Finset.mem_union_left _ hmem_sig)
      have hcard_rem : (inc Erem v).card = 2 * r := by
        have h1 : inc Erem v = (inc G.edgeFinset v).erase s(v, par (i - 1) v) := by
          ext e; simp only [mem_inc_iff, Erem, Finset.mem_erase]; tauto
        have hmem : s(v, par (i - 1) v) ∈ inc G.edgeFinset v :=
          mem_inc_iff.2 ⟨(Finset.mem_filter.1 ((hpar_spec (i - 1) (by omega) (by omega)).1 v hv).2).1,
            Sym2.mem_mk_left _ _⟩
        rw [h1, Finset.card_erase_of_mem hmem, inc_edgeFinset_eq, G.card_incidenceFinset_eq_degree, hReg]
        omega
      have hS2_card : deg (midE i) v + S2.card = 2 * r := by
        rw [deg, ← Finset.card_union_of_disjoint Finset.disjoint_sdiff,
          Finset.union_sdiff_of_subset hmid_sub_rem, hcard_rem]
      have hsum_split : sumOf f Erem v = sumOf (fMidOdd i) (midE i) v + ∑ e ∈ S2, f e := by
        have hunion : inc (midE i) v ∪ S2 = inc Erem v := Finset.union_sdiff_of_subset hmid_sub_rem
        rw [sumOf, ← hunion, Finset.sum_union Finset.disjoint_sdiff]
        congr 1
        exact sumOf_congr hfMid v
      have hS2_sum : S2.card * (D + b + 1) ≤ ∑ e ∈ S2, f e := by
        calc S2.card * (D + b + 1)
            = ∑ _e ∈ S2, (D + b + 1) := by simp
          _ ≤ ∑ e ∈ S2, f e := Finset.sum_le_sum fun e he => by
              have h1 := hfBig e (hS2_sub e he)
              simp only [Finset.card_empty, Nat.add_zero] at h1
              exact h1
      rw [hsum_split]
      change r * S ≤ sumOf (fMidOdd i) (midE i) v + ∑ e ∈ S2, f e
      rcases hV v hv with ⟨C, hC, hCev, hch, hbound⟩ | ⟨hev, hbound⟩ | ⟨hodd, hbound⟩
      · -- Case 1: `v` is start vertex of Eulerian `C`, so `deg (midE i) v = deg C v ≤ 2 * r - 2`!
        have hC_deg_le : deg C v ≤ 2 * r - 2 := by
          have hs := hStartOdd i hi hile C hC hCev
          rw [hch] at hs; exact hs.2.2
        have hC_deg_eq : deg (midE i) v = deg C v := by
          have hpos : 0 < deg C v := by
            have hs := hStartOdd i hi hile C hC hCev
            rw [hch] at hs; exact hs.1
          simp only [edgeComps, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and] at hC
          obtain ⟨⟨z, rfl⟩, _⟩ := hC
          rcases edgeComp_deg_eq_or_zero (midE i) z v with ⟨_, heq⟩ | ⟨_, h0⟩
          · exact heq.symm
          · rw [h0] at hpos; exact False.elim (Nat.lt_irrefl 0 hpos)
        obtain ⟨m, hm⟩ := hCev v
        have hm_pos : 1 ≤ m := by
          have hs := hStartOdd i hi hile C hC hCev; rw [hch] at hs; omega
        have hm_le : m ≤ r - 1 := by omega
        have hS2_eq : S2.card = 2 * (r - m) := by omega
        have hdiv : deg (midE i) v / 2 = m := by omega
        rw [hdiv] at hbound
        change (m - 1) * (S + 1) + (2 * D + 2) ≤ sumOf (fMidOdd i) (midE i) v at hbound
        rw [hS2_eq] at hS2_sum
        have h1 : (m - 1) * S ≤ (m - 1) * (S + 1) := Nat.mul_le_mul_left _ (by omega)
        have h2 : (r - m - 1) * S ≤ (r - m - 1) * (2 * (D + b + 1)) :=
          Nat.mul_le_mul_left _ (by dsimp only [S]; omega)
        have h3 : 2 * S ≤ (2 * D + 2) + 2 * (D + b + 1) := by dsimp only [S]; omega
        have h4 : (m - 1) * S + 2 * S + (r - m - 1) * S = r * S := by
          have : (m - 1) + 2 + (r - m - 1) = r := by omega
          calc (m - 1) * S + 2 * S + (r - m - 1) * S
              = ((m - 1) + 2 + (r - m - 1)) * S := by ring
            _ = r * S := by rw [this]
        have h5 : 2 * (r - m) * (D + b + 1) = 2 * (D + b + 1) + (r - m - 1) * (2 * (D + b + 1)) := by
          have hrm : r - m = 1 + (r - m - 1) := by omega
          calc 2 * (r - m) * (D + b + 1)
              = 2 * (1 + (r - m - 1)) * (D + b + 1) := by conv_lhs => rw [hrm]
            _ = 2 * (D + b + 1) + (r - m - 1) * (2 * (D + b + 1)) := by ring
        omega
      · -- Case 2: `Even (deg (midE i) v)`
        obtain ⟨m, hm⟩ := hev
        have hdiv : deg (midE i) v / 2 = m := by omega
        have hS2_eq : S2.card = 2 * (r - m) := by omega
        rw [hdiv] at hbound
        change m * S ≤ sumOf (fMidOdd i) (midE i) v at hbound
        rw [hS2_eq] at hS2_sum
        have h1 : (r - m) * S ≤ 2 * (r - m) * (D + b + 1) := by
          have : 2 * (r - m) * (D + b + 1) = (r - m) * (2 * (D + b + 1)) := by ring
          rw [this]; exact Nat.mul_le_mul_left _ (by dsimp only [S]; omega)
        have h2 : m * S + (r - m) * S = r * S := by
          have : m + (r - m) = r := by omega
          calc m * S + (r - m) * S = (m + (r - m)) * S := by ring
            _ = r * S := by rw [this]
        omega
      · -- Case 3: `Odd (deg (midE i) v)`
        obtain ⟨m, hm⟩ := hodd
        have hdiv : deg (midE i) v / 2 = m := by omega
        have hm_lt : m < r := by omega
        have hS2_eq : S2.card = 1 + 2 * (r - m - 1) := by omega
        rw [hdiv] at hbound
        change m * S + (D + 1) ≤ sumOf (fMidOdd i) (midE i) v at hbound
        rw [hS2_eq] at hS2_sum
        have hmul : (1 + 2 * (r - m - 1)) * (D + b + 1) =
            (D + b + 1) + (r - m - 1) * (2 * (D + b + 1)) := by ring
        have h1 : (r - m - 1) * S ≤ (r - m - 1) * (2 * (D + b + 1)) :=
          Nat.mul_le_mul_left _ (by dsimp only [S]; omega)
        have h2 : m * S + S + (r - m - 1) * S = r * S := by
          have : m + 1 + (r - m - 1) = r := by omega
          calc m * S + S + (r - m - 1) * S = (m + 1 + (r - m - 1)) * S := by ring
            _ = r * S := by rw [this]
        omega
  }
  exact antimagic_of_level_scheme hReg (by omega) B scheme

end OddRegular

section EvenRegular

/-- Covering-pair lemma (`Lemma key` of Chang-Liang-Pan-Zhu, proved via triple lexicographic
maximization of `(|X_F|, |Y_F|, |Y_{F, 2^+}|)` + Hall's Marriage Theorem):
In a bipartite edge set `E` between disjoint `X, Y` with `d₀ ≥ 3`, `deg E x ≤ d₀` on `X`,
and `deg E y ≤ d₀ + 1` on `Y`, there exist a vertex-disjoint `Y`-link family `F`
(centers in `X`, pairs of distinct leaves in `Y`) and a matching `M ⊆ E` covering every
`x ∈ X` of degree `d₀`. -/
lemma exists_covering_pair {n d₀ : ℕ} (hd₀ : 3 ≤ d₀) (X Y : Finset (Fin n))
    (E : Finset (Sym2 (Fin n))) (hBip : IsBipartite X Y E)
    (_hDegX : ∀ x ∈ X, deg E x ≤ d₀) (hDegY : ∀ y ∈ Y, deg E y ≤ d₀ + 1) :
    ∃ (F : Fin n → Option (Fin n × Fin n)) (M : Finset (Sym2 (Fin n))),
      (∀ x p, F x = some p → x ∈ X ∧ p.1 ∈ Y ∧ p.2 ∈ Y ∧ p.1 ≠ p.2 ∧
        s(x, p.1) ∈ E ∧ s(x, p.2) ∈ E) ∧
      (∀ x₁ x₂ p₁ p₂, x₁ ≠ x₂ → F x₁ = some p₁ → F x₂ = some p₂ →
        p₁.1 ≠ p₂.1 ∧ p₁.1 ≠ p₂.2 ∧ p₁.2 ≠ p₂.1 ∧ p₁.2 ≠ p₂.2) ∧
      M ⊆ E ∧ (∀ w : Fin n, deg M w ≤ 1) ∧
      (∀ x ∈ X, deg E x = d₀ → (F x).isSome ∨ deg M x = 1) := by
  classical
  let X_full : Finset (Fin n) := X.filter (fun x => deg E x = d₀)
  let E₀ : Finset (Sym2 (Fin n)) := E.filter (fun e => ∃ x ∈ X_full, x ∈ e)
  have hE₀_sub : E₀ ⊆ E := Finset.filter_subset _ _
  have hBip₀ : IsBipartite X_full Y E₀ := by
    refine ⟨Finset.disjoint_of_subset_left (Finset.filter_subset _ _) hBip.1, fun e he => ?_⟩
    obtain ⟨heE, x, hx_full, hxe⟩ := Finset.mem_filter.1 he
    obtain ⟨a, ha, b, hb, rfl⟩ := hBip.2 e heE
    simp only [Sym2.mem_iff] at hxe
    rcases hxe with rfl | rfl
    · exact ⟨x, hx_full, b, hb, rfl⟩
    · exact False.elim (Finset.disjoint_left.1 hBip.1 (Finset.mem_filter.1 hx_full).1 hb)
  have hDegX₀ : ∀ x ∈ X_full, deg E₀ x = d₀ := by
    intro x hx
    have hinc : inc E₀ x = inc E x := by
      ext e
      simp only [mem_inc_iff, E₀, Finset.mem_filter]
      constructor
      · intro ⟨⟨heE, _⟩, hxe⟩; exact ⟨heE, hxe⟩
      · intro ⟨heE, hxe⟩; exact ⟨⟨heE, x, hx, hxe⟩, hxe⟩
    rw [deg, hinc, ← deg]
    exact (Finset.mem_filter.1 hx).2
  have hDegY₀ : ∀ y ∈ Y, deg E₀ y ≤ d₀ + 1 := fun y hy =>
    le_trans (Finset.card_le_card (Finset.filter_subset_filter _ hE₀_sub)) (hDegY y hy)
  -- Neighborhood helpers in `E₀`
  let nbrY : Fin n → Finset (Fin n) := fun x => Y.filter (fun y => s(x, y) ∈ E₀)
  have hnbrY_card : ∀ x ∈ X_full, (nbrY x).card = d₀ := by
    intro x hx
    rw [← hDegX₀ x hx, deg]
    refine Finset.card_bij (fun y _ => s(x, y)) ?_ ?_ ?_
    · intro y hy
      rw [Finset.mem_filter] at hy
      exact mem_inc_iff.2 ⟨hy.2, Sym2.mem_mk_left _ _⟩
    · intro y₁ _ y₂ _ heq
      simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
      rcases heq with ⟨_, h⟩ | ⟨h1, h2⟩
      · exact h
      · exact h2.trans h1
    · intro e he
      rw [mem_inc_iff] at he
      obtain ⟨a, ha, b, hb, rfl⟩ := hBip₀.2 e he.1
      have hxe := he.2
      simp only [Sym2.mem_iff] at hxe
      rcases hxe with rfl | rfl
      · exact ⟨b, Finset.mem_filter.2 ⟨hb, he.1⟩, rfl⟩
      · exact False.elim (Finset.disjoint_left.1 hBip₀.1 hx hb)
  have hnbrX_card : ∀ (S : Finset (Fin n)), S ⊆ X_full → ∀ y ∈ Y,
      (S.filter (fun x => s(x, y) ∈ E₀)).card ≤ deg E₀ y := by
    intro S hS y hy
    rw [deg]
    refine Finset.card_le_card_of_injOn (fun x => s(x, y)) ?_ ?_
    · intro x hx
      rw [Finset.mem_coe, Finset.mem_filter] at hx
      exact Finset.mem_coe.2 (mem_inc_iff.2 ⟨hx.2, Sym2.mem_mk_right _ _⟩)
    · intro x₁ hx₁ x₂ hx₂ heq
      simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
      rcases heq with ⟨h, _⟩ | ⟨h1, h2⟩
      · exact h
      · exact h1.trans h2
  -- Valid `Y`-link families on `X_full` in `E₀`
  let IsValidFam : (Fin n → Option (Fin n × Fin n)) → Prop := fun F =>
    (∀ x, x ∉ X_full → F x = none) ∧
    (∀ x p, F x = some p → x ∈ X_full ∧ p.1 ∈ Y ∧ p.2 ∈ Y ∧ p.1 ≠ p.2 ∧
      s(x, p.1) ∈ E₀ ∧ s(x, p.2) ∈ E₀) ∧
    (∀ x₁ x₂ p₁ p₂, x₁ ≠ x₂ → F x₁ = some p₁ → F x₂ = some p₂ →
      p₁.1 ≠ p₂.1 ∧ p₁.1 ≠ p₂.2 ∧ p₁.2 ≠ p₂.1 ∧ p₁.2 ≠ p₂.2)
  let xCenters : (Fin n → Option (Fin n × Fin n)) → Finset (Fin n) := fun F =>
    X_full.filter (fun x => (F x).isSome)
  let cDeg : (Fin n → Option (Fin n × Fin n)) → Fin n → ℕ := fun F w =>
    ((xCenters F).filter (fun x => s(x, w) ∈ E₀)).card
  let yCov : (Fin n → Option (Fin n × Fin n)) → Finset (Fin n) := fun F =>
    Y.filter (fun w => 1 ≤ cDeg F w)
  let yCov2 : (Fin n → Option (Fin n × Fin n)) → Finset (Fin n) := fun F =>
    Y.filter (fun w => 2 ≤ cDeg F w)
  let M_base : ℕ := Y.card + 1
  let score : (Fin n → Option (Fin n × Fin n)) → ℕ := fun F =>
    (xCenters F).card * (M_base * M_base) + (yCov F).card * M_base + (yCov2 F).card
  let ValidFams : Finset (Fin n → Option (Fin n × Fin n)) := Finset.univ.filter IsValidFam
  have hValid_ne : ValidFams.Nonempty := by
    refine ⟨fun _ => none, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_, ?_⟩⟩
    · intro _ _; rfl
    · intro _ _ h; cases h
    · intro _ _ _ _ _ h; cases h
  obtain ⟨F, hF_mem, hF_max⟩ := Finset.exists_max_image ValidFams score hValid_ne
  have hF_valid : IsValidFam F := (Finset.mem_filter.1 hF_mem).2
  -- Extract lexicographic maximality from `score`:
  have hF_max_card : ∀ F', IsValidFam F' → (xCenters F').card ≤ (xCenters F).card := by
    intro F' hF'
    have hle := hF_max F' (Finset.mem_filter.2 ⟨Finset.mem_univ _, hF'⟩)
    have h1 : (yCov F').card < M_base := Nat.lt_succ_of_le (Finset.card_le_card (Finset.filter_subset _ _))
    have h2 : (yCov2 F').card < M_base := Nat.lt_succ_of_le (Finset.card_le_card (Finset.filter_subset _ _))
    have h3 : (yCov F).card < M_base := Nat.lt_succ_of_le (Finset.card_le_card (Finset.filter_subset _ _))
    have h4 : (yCov2 F).card < M_base := Nat.lt_succ_of_le (Finset.card_le_card (Finset.filter_subset _ _))
    by_contra hgt
    have hge : (xCenters F).card + 1 ≤ (xCenters F').card := by omega
    have hmul : ((xCenters F).card + 1) * (M_base * M_base) ≤ (xCenters F').card * (M_base * M_base) :=
      Nat.mul_le_mul_right _ hge
    have hbound : (yCov F).card * M_base + (yCov2 F).card < M_base * M_base := by
      have hm1 : (yCov F).card * M_base ≤ (M_base - 1) * M_base := Nat.mul_le_mul_right _ (by omega)
      have hm2 : (M_base - 1) * M_base + M_base = M_base * M_base := by
        have hpos : 1 ≤ M_base := Nat.succ_pos _
        calc (M_base - 1) * M_base + M_base = (M_base - 1 + 1) * M_base := by ring
          _ = M_base * M_base := by rw [Nat.sub_add_cancel hpos]
      omega
    have hstep : ((xCenters F).card + 1) * (M_base * M_base) =
        (xCenters F).card * (M_base * M_base) + M_base * M_base := by ring
    dsimp only [score] at hle
    omega
  have hF_max_lex : ∀ F', IsValidFam F' → (xCenters F').card = (xCenters F).card →
      (yCov F').card ≤ (yCov F).card ∧
      ((yCov F').card = (yCov F).card → (yCov2 F').card ≤ (yCov2 F).card) := by
    intro F' hF' hcard
    have hle := hF_max F' (Finset.mem_filter.2 ⟨Finset.mem_univ _, hF'⟩)
    dsimp only [score] at hle
    rw [hcard] at hle
    have h2 : (yCov2 F').card < M_base := Nat.lt_succ_of_le (Finset.card_le_card (Finset.filter_subset _ _))
    have h4 : (yCov2 F).card < M_base := Nat.lt_succ_of_le (Finset.card_le_card (Finset.filter_subset _ _))
    constructor
    · by_contra hgt
      have hge : (yCov F).card + 1 ≤ (yCov F').card := by omega
      have hmul : ((yCov F).card + 1) * M_base ≤ (yCov F').card * M_base := Nat.mul_le_mul_right _ hge
      have hstep : ((yCov F).card + 1) * M_base = (yCov F).card * M_base + M_base := by ring
      omega
    · intro hyeq
      rw [hyeq] at hle
      omega
  -- Helper: leaf predicate for `F`
  let IsLeaf : (Fin n → Option (Fin n × Fin n)) → Fin n → Prop := fun G w =>
    ∃ x p, G x = some p ∧ (w = p.1 ∨ w = p.2)
  have hleaf_in_yCov : ∀ w, IsLeaf F w → w ∈ yCov F := by
    rintro w ⟨x, p, hFx, hw | hw⟩
    · have hvp := hF_valid.2.1 x p hFx
      refine Finset.mem_filter.2 ⟨hw ▸ hvp.2.1, Finset.card_pos.2 ⟨x, Finset.mem_filter.2 ?_⟩⟩
      exact ⟨Finset.mem_filter.2 ⟨hvp.1, by simp [hFx]⟩, hw ▸ hvp.2.2.2.2.1⟩
    · have hvp := hF_valid.2.1 x p hFx
      refine Finset.mem_filter.2 ⟨hw ▸ hvp.2.2.1, Finset.card_pos.2 ⟨x, Finset.mem_filter.2 ?_⟩⟩
      exact ⟨Finset.mem_filter.2 ⟨hvp.1, by simp [hFx]⟩, hw ▸ hvp.2.2.2.2.2⟩
  -- Key `Lemma lem1`: every neighbor `x ∈ X_full` of any `y ∈ Y \ yCov F` has a neighbor `w ∈ nbrY x`
  -- with `cDeg F w ≥ 2`.
  have hlem1 : ∀ y ∈ Y, y ∉ yCov F → ∀ x ∈ X_full, s(x, y) ∈ E₀ →
      ∃ w ∈ nbrY x, 2 ≤ cDeg F w := by
    intro y hyY hy_not x hx_full hxy
    by_contra hno
    push Not at hno
    have hc_nbr : ∀ w ∈ nbrY x, cDeg F w ≤ 1 := fun w hw => by have := hno w hw; omega
    have hx_not_F : F x = none := by
      cases hFx : F x with
      | none => rfl
      | some p =>
        exfalso
        apply hy_not
        refine Finset.mem_filter.2 ⟨hyY, Finset.card_pos.2 ⟨x, Finset.mem_filter.2 ?_⟩⟩
        exact ⟨Finset.mem_filter.2 ⟨hx_full, by simp [hFx]⟩, hxy⟩
    have hx_not_c : x ∉ xCenters F := by simp [xCenters, hx_not_F]
    have hy_not_leaf : ¬ IsLeaf F y := fun hl => hy_not (hleaf_in_yCov y hl)
    -- Every `w ∈ nbrY x \ {y}` must be a leaf of `F` (otherwise add link `(x, y, w)`).
    have hnbr_leaf : ∀ w ∈ nbrY x, w ≠ y → IsLeaf F w := by
      intro w hw hwy
      by_contra hnl
      let F' := Function.update F x (some (y, w))
      have hF'_valid : IsValidFam F' := by
        refine ⟨?_, ?_, ?_⟩
        · intro v hv
          have hvx : v ≠ x := fun h => hv (h ▸ hx_full)
          simp only [F', Function.update_of_ne hvx]
          exact hF_valid.1 v hv
        · intro v p hFv
          by_cases hvx : v = x
          · subst hvx
            simp only [F', Function.update_self, Option.some.injEq] at hFv
            subst hFv
            exact ⟨hx_full, hyY, (Finset.mem_filter.1 hw).1, hwy.symm, hxy, (Finset.mem_filter.1 hw).2⟩
          · simp only [F', Function.update_of_ne hvx] at hFv
            exact hF_valid.2.1 v p hFv
        · intro v₁ v₂ p₁ p₂ hne h1 h2
          by_cases hv1 : v₁ = x
          · subst v₁
            have hv2 : v₂ ≠ x := hne.symm
            simp only [F', Function.update_self, Option.some.injEq] at h1
            simp only [F', Function.update_of_ne hv2] at h2
            subst h1
            refine ⟨fun h => hy_not_leaf ⟨v₂, p₂, h2, Or.inl h⟩,
              fun h => hy_not_leaf ⟨v₂, p₂, h2, Or.inr h⟩,
              fun h => hnl ⟨v₂, p₂, h2, Or.inl h⟩,
              fun h => hnl ⟨v₂, p₂, h2, Or.inr h⟩⟩
          · by_cases hv2 : v₂ = x
            · subst v₂
              simp only [F', Function.update_of_ne hv1] at h1
              simp only [F', Function.update_self, Option.some.injEq] at h2
              subst h2
              refine ⟨fun h => hy_not_leaf ⟨v₁, p₁, h1, Or.inl h.symm⟩,
                fun h => hnl ⟨v₁, p₁, h1, Or.inl h.symm⟩,
                fun h => hy_not_leaf ⟨v₁, p₁, h1, Or.inr h.symm⟩,
                fun h => hnl ⟨v₁, p₁, h1, Or.inr h.symm⟩⟩
            · simp only [F', Function.update_of_ne hv1] at h1
              simp only [F', Function.update_of_ne hv2] at h2
              exact hF_valid.2.2 v₁ v₂ p₁ p₂ hne h1 h2
      have hxc : xCenters F' = insert x (xCenters F) := by
        ext v
        simp only [xCenters, Finset.mem_filter, Finset.mem_insert]
        by_cases hvx : v = x
        · subst hvx; simp [F', hx_full]
        · simp [F', hvx]
      have hcard_gt : (xCenters F').card = (xCenters F).card + 1 := by
        rw [hxc, Finset.card_insert_of_notMem hx_not_c]
      have hle := hF_max_card F' hF'_valid
      omega
    -- Define `Chain i`: `i` distinct links in `F` chained from `x`.
    let IsChain : (i : ℕ) → (Fin i → Fin n) → (Fin i → Fin n) → (Fin i → Fin n) → Prop :=
      fun i xs ys y's =>
        Function.Injective xs ∧
        (∀ l : Fin i, F (xs l) = some (ys l, y's l) ∨ F (xs l) = some (y's l, ys l)) ∧
        (∀ h0 : 0 < i, s(x, ys ⟨0, h0⟩) ∈ E₀ ∧ ys ⟨0, h0⟩ ≠ y) ∧
        (∀ l : Fin i, ∀ hl : l.1 + 1 < i,
          s(xs l, ys ⟨l.1 + 1, hl⟩) ∈ E₀ ∧ ys ⟨l.1 + 1, hl⟩ ≠ ys l ∧ ys ⟨l.1 + 1, hl⟩ ≠ y's l)
    -- Helper: properties of any valid chain `xs, ys, y's` at any index `j : Fin i`.
    have hchain_props : ∀ (i : ℕ) (xs ys y's : Fin i → Fin n), IsChain i xs ys y's →
        ∀ j : Fin i,
          (∀ z ∈ nbrY (xs j), z ≠ ys j → z ≠ y's j → IsLeaf F z ∧ 2 ≤ cDeg F z) ∧
          cDeg F (y's j) = 1 ∧
          (∀ z ∈ nbrY (xs j), z ≠ ys j → z ≠ y's j → cDeg F z = 2) := by
      intro i xs ys y's ⟨hinj, hlink, hfirst, hstep⟩ j
      have h0i : 0 < i := Nat.lt_of_le_of_lt (Nat.zero_le _) j.2
      have hxs_mem : ∀ l : Fin i, xs l ∈ xCenters F := by
        intro l
        rcases hlink l with h | h
        · exact Finset.mem_filter.2 ⟨(hF_valid.2.1 _ _ h).1, by simp [h]⟩
        · exact Finset.mem_filter.2 ⟨(hF_valid.2.1 _ _ h).1, by simp [h]⟩
      have hxs_full : ∀ l : Fin i, xs l ∈ X_full := fun l => (Finset.mem_filter.1 (hxs_mem l)).1
      have hxs_ne_x : ∀ l : Fin i, xs l ≠ x := fun l h => hx_not_c (h ▸ hxs_mem l)
      have hys_in_Y : ∀ l : Fin i, ys l ∈ Y := by
        intro l; rcases hlink l with h | h
        · exact (hF_valid.2.1 _ _ h).2.1
        · exact (hF_valid.2.1 _ _ h).2.2.1
      have hy's_in_Y : ∀ l : Fin i, y's l ∈ Y := by
        intro l; rcases hlink l with h | h
        · exact (hF_valid.2.1 _ _ h).2.2.1
        · exact (hF_valid.2.1 _ _ h).2.1
      have hys_ne_y's : ∀ l : Fin i, ys l ≠ y's l := by
        intro l; rcases hlink l with h | h
        · exact (hF_valid.2.1 _ _ h).2.2.2.1
        · exact (hF_valid.2.1 _ _ h).2.2.2.1.symm
      have hxs_ys_E : ∀ l : Fin i, s(xs l, ys l) ∈ E₀ := by
        intro l; rcases hlink l with h | h
        · exact (hF_valid.2.1 _ _ h).2.2.2.2.1
        · exact (hF_valid.2.1 _ _ h).2.2.2.2.2
      have hxs_y's_E : ∀ l : Fin i, s(xs l, y's l) ∈ E₀ := by
        intro l; rcases hlink l with h | h
        · exact (hF_valid.2.1 _ _ h).2.2.2.2.2
        · exact (hF_valid.2.1 _ _ h).2.2.2.2.1
      -- Helper: if `w` is a leaf of `F` at center `v`, and `w ∈ {ys l, y's l}`, then `v = xs l`!
      have hleaf_owner : ∀ l : Fin i, ∀ v p, F v = some p →
          (ys l = p.1 ∨ ys l = p.2 ∨ y's l = p.1 ∨ y's l = p.2) → v = xs l := by
        intro l v p hFv hmem
        by_contra hne
        rcases hlink l with hl | hl
        · have hd := hF_valid.2.2 v (xs l) p (ys l, y's l) hne hFv hl
          rcases hmem with h | h | h | h
          · exact hd.1 h.symm
          · exact hd.2.2.1 h.symm
          · exact hd.2.1 h.symm
          · exact hd.2.2.2 h.symm
        · have hd := hF_valid.2.2 v (xs l) p (y's l, ys l) hne hFv hl
          rcases hmem with h | h | h | h
          · exact hd.2.1 h.symm
          · exact hd.2.2.2 h.symm
          · exact hd.1 h.symm
          · exact hd.2.2.1 h.symm
      -- Build the shifted family `mkShift lastOpt`:
      -- `x ↦ some (y, ys 0)`, `xs l (l < j) ↦ some (ys (l+1), y's l)`, `xs j ↦ lastOpt`, else `F v`.
      let mkShift : Option (Fin n × Fin n) → (Fin n → Option (Fin n × Fin n)) := fun lastOpt v =>
        if v = x then some (y, ys ⟨0, h0i⟩)
        else if v = xs j then lastOpt
        else if h : ∃ l : Fin i, l.1 < j.1 ∧ v = xs l then
          let l := h.choose
          some (ys ⟨l.1 + 1, by have := h.choose_spec.1; omega⟩, y's l)
        else F v
      have hmk_eq_x : ∀ lo, mkShift lo x = some (y, ys ⟨0, h0i⟩) := fun lo => by simp [mkShift]
      have hmk_eq_xj : ∀ lo, mkShift lo (xs j) = lo := fun lo => by
        simp [mkShift, hxs_ne_x j]
      have hmk_eq_lt : ∀ lo (l : Fin i) (hl : l.1 < j.1),
          mkShift lo (xs l) = some (ys ⟨l.1 + 1, by omega⟩, y's l) := by
        intro lo l hl
        have hne_x : xs l ≠ x := hxs_ne_x l
        have hne_j : xs l ≠ xs j := fun h => by have := hinj h; omega
        have hex : ∃ m : Fin i, m.1 < j.1 ∧ xs l = xs m := ⟨l, hl, rfl⟩
        simp only [mkShift, hne_x, hne_j, ↓reduceIte, hex, ↓reduceDIte]
        have hm : hex.choose = l := hinj hex.choose_spec.2.symm
        have hm1 : hex.choose.1 = l.1 := congrArg Fin.val hm
        congr 1
        exact Prod.ext (congrArg ys (Fin.ext (by dsimp only; omega))) (congrArg y's hm)
      have hmk_eq_other : ∀ lo v, v ≠ x → (∀ l : Fin i, l.1 ≤ j.1 → v ≠ xs l) → mkShift lo v = F v := by
        intro lo v hne_x hne_l
        have hne_j : v ≠ xs j := hne_l j le_rfl
        have hno : ¬ ∃ l : Fin i, l.1 < j.1 ∧ v = xs l := by
          rintro ⟨l, hl, rfl⟩; exact hne_l l (le_of_lt hl) rfl
        simp only [mkShift, hne_x, hne_j, ↓reduceIte, hno, ↓reduceDIte]
      -- General validity lemma for `mkShift lo` when `lo = none` or `lo = some (z, y's j)` with `z` not a leaf of `F`!
      have hmk_valid : ∀ lo,
          (lo = none ∨ ∃ z ∈ nbrY (xs j), ¬ IsLeaf F z ∧ lo = some (z, y's j)) →
          IsValidFam (mkShift lo) := by
        intro lo hlo
        -- Helper: characterize `(v, a)` when `a` is an endpoint of `mkShift lo v`
        -- Every endpoint `a` of `mkShift lo v` belongs to one of 4 disjoint roles:
        -- (1) `v = x, a = y` (`¬ IsLeaf F y`, `y ∉ yCov F`)
        -- (2) `v = x, a = ys 0` (owned by `xs 0` in `F`)
        -- (3) `v = xs l (l < j), a = ys (l+1)` (owned by `xs (l+1)` in `F`) or `a = y's l` (owned by `xs l` in `F`)
        -- (4) `v = xs j, a = z` (`¬ IsLeaf F z`, `z ∈ yCov F`) or `a = y's j` (owned by `xs j` in `F`)
        -- (5) `v ∉ {x} ∪ {xs l : l ≤ j}`: `a` owned by `v` in `F`!
        have hpair_disj : ∀ (v₁ v₂ : Fin n) (p₁ p₂ : Fin n × Fin n),
            v₁ ≠ v₂ → mkShift lo v₁ = some p₁ → mkShift lo v₂ = some p₂ →
            ∀ (a b : Fin n), (a = p₁.1 ∨ a = p₁.2) → (b = p₂.1 ∨ b = p₂.2) → a ≠ b := by
          -- Map each `(v, a)` to a canonical owner `Option (Fin n)` (none for `y`, or `some owner`):
          -- actually prove directly by analyzing `a = b`!
          intro v₁ v₂ p₁ p₂ hne h1 h2 a b ha hb hab
          subst hab
          -- Classify which branch of `mkShift` produced `v₁` and `v₂`, using `hleaf_owner`!
          -- Better: assign to every `(v, a)` with `mkShift lo v = some p ∧ (a = p.1 ∨ a = p.2)` a unique tag
          -- in `Fin 3 × Fin n`:
          --   if `a = y` then tag `(0, 0)` (only possible when `v = x`)
          --   else if `lo = some (z, y's j)` and `a = z` then tag `(1, 0)` (only possible when `v = xs j`)
          --   else `IsLeaf F a` holds, and its unique owner in `F` determines `v` UNIQUELY!
          have hunique : ∀ (v : Fin n) (p : Fin n × Fin n),
              mkShift lo v = some p → (a = p.1 ∨ a = p.2) →
              (v = x ∧ a = y) ∨
              (v = xs j ∧ ∃ z ∈ nbrY (xs j), ¬ IsLeaf F z ∧ lo = some (z, y's j) ∧ a = z) ∨
              (v = x ∧ a = ys ⟨0, h0i⟩) ∨
              (∃ (l : Fin i) (hl : l.1 < j.1), v = xs l ∧ (a = ys ⟨l.1 + 1, by omega⟩ ∨ a = y's l)) ∨
              (v = xs j ∧ a = y's j) ∨
              (v ≠ x ∧ (∀ l : Fin i, l.1 ≤ j.1 → v ≠ xs l) ∧ ∃ q, F v = some q ∧ (a = q.1 ∨ a = q.2)) := by
            intro v p hmv ham
            by_cases hvx : v = x
            · subst hvx
              rw [hmk_eq_x] at hmv; injection hmv with hp; subst hp
              rcases ham with rfl | rfl
              · exact Or.inl ⟨rfl, rfl⟩
              · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
            · by_cases hvj : v = xs j
              · subst hvj
                rw [hmk_eq_xj] at hmv
                rcases hlo with rfl | ⟨z, hz, hznl, rfl⟩
                · cases hmv
                · injection hmv with hp; subst hp
                  rcases ham with hEq | hEq
                  · exact Or.inr (Or.inl ⟨rfl, z, hz, hznl, rfl, hEq⟩)
                  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hEq⟩))))
              · by_cases hlt : ∃ l : Fin i, l.1 < j.1 ∧ v = xs l
                · obtain ⟨l, hl, rfl⟩ := hlt
                  rw [hmk_eq_lt lo l hl] at hmv; injection hmv with hp; subst hp
                  exact Or.inr (Or.inr (Or.inr (Or.inl ⟨l, hl, rfl, ham⟩)))
                · have hne_all : ∀ l : Fin i, l.1 ≤ j.1 → v ≠ xs l := by
                    intro l hl hEq
                    by_cases hlj : l.1 = j.1
                    · exact hvj (hEq.trans (congrArg xs (Fin.ext hlj)))
                    · exact hlt ⟨l, by omega, hEq⟩
                  rw [hmk_eq_other lo v hvx hne_all] at hmv
                  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hvx, hne_all, p, hmv, ham⟩))))
          -- Every leaf `a` of `F` has a unique `F`-owner and determines which of branches 3..6 produced it!
          have hc1 := hunique v₁ p₁ h1 ha
          have hc2 := hunique v₂ p₂ h2 hb
          -- Helper: `a` is `IsLeaf F a` in cases 3, 4, 5, 6, while `¬ IsLeaf F a` in cases 1, 2;
          -- and `y ≠ z` because `z ∈ yCov F` (`s(xs j, z) ∈ E₀`) while `y ∉ yCov F`!
          have hz_in_yCov : ∀ z ∈ nbrY (xs j), z ∈ yCov F := fun z hz =>
            Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hz).1,
              Finset.card_pos.2 ⟨xs j, Finset.mem_filter.2 ⟨hxs_mem j, (Finset.mem_filter.1 hz).2⟩⟩⟩
          have ha_leaf_of : ∀ v,
              ((v = x ∧ a = ys ⟨0, h0i⟩) ∨
               (∃ (l : Fin i) (hl : l.1 < j.1), v = xs l ∧ (a = ys ⟨l.1 + 1, by omega⟩ ∨ a = y's l)) ∨
               (v = xs j ∧ a = y's j) ∨
               (v ≠ x ∧ (∀ l : Fin i, l.1 ≤ j.1 → v ≠ xs l) ∧ ∃ q, F v = some q ∧ (a = q.1 ∨ a = q.2))) →
              IsLeaf F a := by
            intro v h
            rcases h with ⟨_, rfl⟩ | ⟨l, hl, _, rfl | rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, q, hFq, hq⟩
            · rcases hlink ⟨0, h0i⟩ with hm | hm
              · exact ⟨xs ⟨0, h0i⟩, _, hm, Or.inl rfl⟩
              · exact ⟨xs ⟨0, h0i⟩, _, hm, Or.inr rfl⟩
            · rcases hlink ⟨l.1 + 1, by omega⟩ with hm | hm
              · exact ⟨xs ⟨l.1 + 1, by omega⟩, _, hm, Or.inl rfl⟩
              · exact ⟨xs ⟨l.1 + 1, by omega⟩, _, hm, Or.inr rfl⟩
            · rcases hlink l with hm | hm
              · exact ⟨xs l, _, hm, Or.inr rfl⟩
              · exact ⟨xs l, _, hm, Or.inl rfl⟩
            · rcases hlink j with hm | hm
              · exact ⟨xs j, _, hm, Or.inr rfl⟩
              · exact ⟨xs j, _, hm, Or.inl rfl⟩
            · exact ⟨v, q, hFq, hq⟩
          -- For cases 3..6, `v` is uniquely recovered from `a`!
          have hrecover : ∀ v₁ v₂,
              ((v₁ = x ∧ a = ys ⟨0, h0i⟩) ∨
               (∃ (l : Fin i) (hl : l.1 < j.1), v₁ = xs l ∧ (a = ys ⟨l.1 + 1, by omega⟩ ∨ a = y's l)) ∨
               (v₁ = xs j ∧ a = y's j) ∨
               (v₁ ≠ x ∧ (∀ l : Fin i, l.1 ≤ j.1 → v₁ ≠ xs l) ∧ ∃ q, F v₁ = some q ∧ (a = q.1 ∨ a = q.2))) →
              ((v₂ = x ∧ a = ys ⟨0, h0i⟩) ∨
               (∃ (l : Fin i) (hl : l.1 < j.1), v₂ = xs l ∧ (a = ys ⟨l.1 + 1, by omega⟩ ∨ a = y's l)) ∨
               (v₂ = xs j ∧ a = y's j) ∨
               (v₂ ≠ x ∧ (∀ l : Fin i, l.1 ≤ j.1 → v₂ ≠ xs l) ∧ ∃ q, F v₂ = some q ∧ (a = q.1 ∨ a = q.2))) →
              v₁ = v₂ := by
            -- Note: two leaves `ys l₁` / `y's l₂` in `F` can coincide only if they belong to the same `xs l` and same slot!
            have hsame : ∀ (l₁ l₂ : Fin i),
                (ys l₁ = ys l₂ → l₁ = l₂) ∧ (y's l₁ = y's l₂ → l₁ = l₂) ∧ (ys l₁ ≠ y's l₂) := by
              intro l₁ l₂
              have hown : ∀ w, (w = ys l₁ ∨ w = y's l₁) → (w = ys l₂ ∨ w = y's l₂) → l₁ = l₂ := by
                intro w hw1 hw2
                rcases hlink l₁ with h1 | h1
                · have heq := hleaf_owner l₂ (xs l₁) (ys l₁, y's l₁) h1 (by
                    rcases hw1 with rfl | rfl <;> rcases hw2 with h | h <;> simp [h])
                  exact hinj heq
                · have heq := hleaf_owner l₂ (xs l₁) (y's l₁, ys l₁) h1 (by
                    rcases hw1 with rfl | rfl <;> rcases hw2 with h | h <;> simp [h])
                  exact hinj heq
              refine ⟨fun h => hown (ys l₁) (Or.inl rfl) (Or.inl h),
                fun h => hown (y's l₁) (Or.inr rfl) (Or.inr h),
                fun h => hys_ne_y's l₁ (by
                  have heq := hown (ys l₁) (Or.inl rfl) (Or.inr h)
                  subst heq; exact h)⟩
            intro u₁ u₂ hu₁ hu₂
            rcases hu₁ with ⟨rfl, ha1⟩ | ⟨l₁, hl₁, rfl, ha1 | ha1⟩ | ⟨rfl, ha1⟩ | ⟨_, hne1, q₁, hFq1, hq1⟩ <;>
            rcases hu₂ with ⟨rfl, ha2⟩ | ⟨l₂, hl₂, rfl, ha2 | ha2⟩ | ⟨rfl, ha2⟩ | ⟨_, hne2, q₂, hFq2, hq2⟩
            · rfl
            · exfalso; have := (hsame ⟨0, h0i⟩ ⟨l₂.1 + 1, by omega⟩).1 (ha1.symm.trans ha2); simp [Fin.ext_iff] at this
            · exact False.elim ((hsame ⟨0, h0i⟩ l₂).2.2 (ha1.symm.trans ha2))
            · exact False.elim ((hsame ⟨0, h0i⟩ j).2.2 (ha1.symm.trans ha2))
            · exfalso
              have heq := hleaf_owner ⟨0, h0i⟩ u₂ q₂ hFq2 (by rw [← ha1]; rcases hq2 with h | h <;> simp [h])
              exact hne2 ⟨0, h0i⟩ (Nat.zero_le _) heq
            · exfalso; have := (hsame ⟨l₁.1 + 1, by omega⟩ ⟨0, h0i⟩).1 (ha1.symm.trans ha2); simp [Fin.ext_iff] at this
            · have heq := (hsame ⟨l₁.1 + 1, by omega⟩ ⟨l₂.1 + 1, by omega⟩).1 (ha1.symm.trans ha2)
              have : l₁ = l₂ := Fin.ext (by simp [Fin.ext_iff] at heq; omega)
              rw [this]
            · exact False.elim ((hsame ⟨l₁.1 + 1, by omega⟩ l₂).2.2 (ha1.symm.trans ha2))
            · exact False.elim ((hsame ⟨l₁.1 + 1, by omega⟩ j).2.2 (ha1.symm.trans ha2))
            · exfalso
              have heq := hleaf_owner ⟨l₁.1 + 1, by omega⟩ u₂ q₂ hFq2 (by rw [← ha1]; rcases hq2 with h | h <;> simp [h])
              exact hne2 ⟨l₁.1 + 1, by omega⟩ (by dsimp only; omega) heq
            · exact False.elim ((hsame ⟨0, h0i⟩ l₁).2.2 (ha2.symm.trans ha1))
            · exact False.elim ((hsame ⟨l₂.1 + 1, by omega⟩ l₁).2.2 (ha2.symm.trans ha1))
            · have heq := (hsame l₁ l₂).2.1 (ha1.symm.trans ha2); rw [heq]
            · have heq := (hsame l₁ j).2.1 (ha1.symm.trans ha2); omega
            · exfalso
              have heq := hleaf_owner l₁ u₂ q₂ hFq2 (by rw [← ha1]; rcases hq2 with h | h <;> simp [h])
              exact hne2 l₁ (le_of_lt hl₁) heq
            · exact False.elim ((hsame ⟨0, h0i⟩ j).2.2 (ha2.symm.trans ha1))
            · exact False.elim ((hsame ⟨l₂.1 + 1, by omega⟩ j).2.2 (ha2.symm.trans ha1))
            · have heq := (hsame j l₂).2.1 (ha1.symm.trans ha2); omega
            · rfl
            · exfalso
              have heq := hleaf_owner j u₂ q₂ hFq2 (by rw [← ha1]; rcases hq2 with h | h <;> simp [h])
              exact hne2 j le_rfl heq
            · exfalso
              have heq := hleaf_owner ⟨0, h0i⟩ u₁ q₁ hFq1 (by rw [← ha2]; rcases hq1 with h | h <;> simp [h])
              exact hne1 ⟨0, h0i⟩ (Nat.zero_le _) heq
            · exfalso
              have heq := hleaf_owner ⟨l₂.1 + 1, by omega⟩ u₁ q₁ hFq1 (by rw [← ha2]; rcases hq1 with h | h <;> simp [h])
              exact hne1 ⟨l₂.1 + 1, by omega⟩ (by dsimp only; omega) heq
            · exfalso
              have heq := hleaf_owner l₂ u₁ q₁ hFq1 (by rw [← ha2]; rcases hq1 with h | h <;> simp [h])
              exact hne1 l₂ (le_of_lt hl₂) heq
            · exfalso
              have heq := hleaf_owner j u₁ q₁ hFq1 (by rw [← ha2]; rcases hq1 with h | h <;> simp [h])
              exact hne1 j le_rfl heq
            · by_contra hne12
              have hd := hF_valid.2.2 u₁ u₂ q₁ q₂ hne12 hFq1 hFq2
              rcases hq1 with rfl | rfl <;> rcases hq2 with h | h
              · exact hd.1 h
              · exact hd.2.1 h
              · exact hd.2.2.1 h
              · exact hd.2.2.2 h
          rcases hc1 with ⟨rfl, rfl⟩ | ⟨rfl, z₁, hz₁, hznl₁, _, rfl⟩ | h1'
          · rcases hc2 with ⟨rfl, _⟩ | ⟨rfl, z₂, hz₂, _, _, hEq⟩ | h2'
            · exact hne rfl
            · exact hy_not (hEq ▸ hz_in_yCov z₂ hz₂)
            · exact hy_not_leaf (ha_leaf_of v₂ h2')
          · rcases hc2 with ⟨rfl, hEq⟩ | ⟨rfl, _⟩ | h2'
            · exact hy_not (hEq ▸ hz_in_yCov a hz₁)
            · exact hne rfl
            · exact hznl₁ (ha_leaf_of v₂ h2')
          · rcases hc2 with ⟨rfl, rfl⟩ | ⟨rfl, z₂, _, hznl₂, _, rfl⟩ | h2'
            · exact hy_not_leaf (ha_leaf_of v₁ h1')
            · exact hznl₂ (ha_leaf_of v₁ h1')
            · exact hne (hrecover v₁ v₂ h1' h2')
        refine ⟨?_, ?_, ?_⟩
        · intro v hv
          have hvx : v ≠ x := fun h => hv (h ▸ hx_full)
          have hne_l : ∀ l : Fin i, l.1 ≤ j.1 → v ≠ xs l := fun l _ h => hv (h ▸ hxs_full l)
          rw [hmk_eq_other lo v hvx hne_l]
          exact hF_valid.1 v hv
        · intro v p hmv
          by_cases hvx : v = x
          · subst hvx
            rw [hmk_eq_x] at hmv; injection hmv with hp; subst hp
            exact ⟨hx_full, hyY, hys_in_Y ⟨0, h0i⟩, (hfirst h0i).2.symm, hxy, (hfirst h0i).1⟩
          · by_cases hvj : v = xs j
            · subst hvj
              rw [hmk_eq_xj] at hmv
              rcases hlo with rfl | ⟨z, hz, hznl, rfl⟩
              · cases hmv
              · injection hmv with hp; subst hp
                have hzne : z ≠ y's j := by
                  intro hEq; apply hznl
                  rcases hlink j with hm | hm
                  · exact ⟨xs j, _, hm, Or.inr hEq⟩
                  · exact ⟨xs j, _, hm, Or.inl hEq⟩
                exact ⟨hxs_full j, (Finset.mem_filter.1 hz).1, hy's_in_Y j, hzne,
                  (Finset.mem_filter.1 hz).2, hxs_y's_E j⟩
            · by_cases hlt : ∃ l : Fin i, l.1 < j.1 ∧ v = xs l
              · obtain ⟨l, hl, rfl⟩ := hlt
                rw [hmk_eq_lt lo l hl] at hmv; injection hmv with hp; subst hp
                have hst := hstep l (by omega)
                exact ⟨hxs_full l, hys_in_Y ⟨l.1 + 1, by omega⟩, hy's_in_Y l,
                  hst.2.2, hst.1, hxs_y's_E l⟩
              · have hne_all : ∀ l : Fin i, l.1 ≤ j.1 → v ≠ xs l := by
                  intro l hl hEq
                  by_cases hlj : l.1 = j.1
                  · exact hvj (hEq.trans (congrArg xs (Fin.ext hlj)))
                  · exact hlt ⟨l, by omega, hEq⟩
                rw [hmk_eq_other lo v hvx hne_all] at hmv
                exact hF_valid.2.1 v p hmv
        · intro v₁ v₂ p₁ p₂ hne h1 h2
          exact ⟨hpair_disj v₁ v₂ p₁ p₂ hne h1 h2 p₁.1 p₂.1 (Or.inl rfl) (Or.inl rfl),
            hpair_disj v₁ v₂ p₁ p₂ hne h1 h2 p₁.1 p₂.2 (Or.inl rfl) (Or.inr rfl),
            hpair_disj v₁ v₂ p₁ p₂ hne h1 h2 p₁.2 p₂.1 (Or.inr rfl) (Or.inl rfl),
            hpair_disj v₁ v₂ p₁ p₂ hne h1 h2 p₁.2 p₂.2 (Or.inr rfl) (Or.inr rfl)⟩
      -- Part (a): every `z ∈ nbrY (xs j) \ {ys j, y's j}` is a leaf of `F`, hence `cDeg F z ≥ 2`!
      have hpart_a : ∀ z ∈ nbrY (xs j), z ≠ ys j → z ≠ y's j → IsLeaf F z ∧ 2 ≤ cDeg F z := by
        intro z hz hzy hzy'
        have hleaf : IsLeaf F z := by
          by_contra hnl
          let F_plus := mkShift (some (z, y's j))
          have hv := hmk_valid (some (z, y's j)) (Or.inr ⟨z, hz, hnl, rfl⟩)
          have hxc : xCenters F_plus = insert x (xCenters F) := by
            ext v
            simp only [xCenters, Finset.mem_filter, Finset.mem_insert]
            by_cases hvx : v = x
            · subst hvx; simp [F_plus, hmk_eq_x, hx_full]
            · by_cases hvj : v = xs j
              · subst hvj
                have hmj := hxs_mem j; simp only [xCenters, Finset.mem_filter] at hmj
                simp [F_plus, hmk_eq_xj, hvx, hmj.1, hmj.2]
              · by_cases hlt : ∃ l : Fin i, l.1 < j.1 ∧ v = xs l
                · obtain ⟨l, hl, rfl⟩ := hlt
                  have hml := hxs_mem l; simp only [xCenters, Finset.mem_filter] at hml
                  simp [F_plus, hmk_eq_lt _ l hl, hvx, hml.1, hml.2]
                · have hne_all : ∀ l : Fin i, l.1 ≤ j.1 → v ≠ xs l := by
                    intro l hl hEq
                    by_cases hlj : l.1 = j.1
                    · exact hvj (hEq.trans (congrArg xs (Fin.ext hlj)))
                    · exact hlt ⟨l, by omega, hEq⟩
                  simp [F_plus, hmk_eq_other _ v hvx hne_all, hvx]
          have hcard_gt : (xCenters F_plus).card = (xCenters F).card + 1 := by
            rw [hxc, Finset.card_insert_of_notMem hx_not_c]
          have hle := hF_max_card F_plus hv
          omega
        refine ⟨hleaf, ?_⟩
        obtain ⟨x_star, p_star, hFstar, hz_star⟩ := hleaf
        have hxstar_ne : x_star ≠ xs j := by
          intro hEq
          subst hEq
          rcases hlink j with hm | hm
          · rw [hm] at hFstar; injection hFstar with hp; subst hp
            rcases hz_star with h | h
            · exact hzy h
            · exact hzy' h
          · rw [hm] at hFstar; injection hFstar with hp; subst hp
            rcases hz_star with h | h
            · exact hzy' h
            · exact hzy h
        have hmem1 : xs j ∈ (xCenters F).filter (fun v => s(v, z) ∈ E₀) :=
          Finset.mem_filter.2 ⟨hxs_mem j, (Finset.mem_filter.1 hz).2⟩
        have hmem2 : x_star ∈ (xCenters F).filter (fun v => s(v, z) ∈ E₀) := by
          have hvp := hF_valid.2.1 x_star p_star hFstar
          refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨hvp.1, by simp [hFstar]⟩, ?_⟩
          rcases hz_star with rfl | rfl
          · exact hvp.2.2.2.2.1
          · exact hvp.2.2.2.2.2
        have hsub : ({xs j, x_star} : Finset (Fin n)) ⊆ (xCenters F).filter (fun v => s(v, z) ∈ E₀) := by
          intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl <;> assumption
        have hcp := Finset.card_le_card hsub
        rw [Finset.card_pair hxstar_ne.symm] at hcp
        exact hcp
      -- Part (b): shift with `lastOpt = none` preserves `|xCenters|` (`X_{F'} = insert x (X_F.erase (xs j))`)!
      let F' := mkShift none
      have hF'_valid : IsValidFam F' := hmk_valid none (Or.inl rfl)
      have hxc' : xCenters F' = insert x ((xCenters F).erase (xs j)) := by
        ext v
        simp only [xCenters, Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
        by_cases hvx : v = x
        · subst hvx; simp [F', hmk_eq_x, hx_full]
        · by_cases hvj : v = xs j
          · subst hvj; simp [F', hmk_eq_xj, hvx]
          · by_cases hlt : ∃ l : Fin i, l.1 < j.1 ∧ v = xs l
            · obtain ⟨l, hl, rfl⟩ := hlt
              have hml := hxs_mem l; simp only [xCenters, Finset.mem_filter] at hml
              simp [F', hmk_eq_lt _ l hl, hvx, hvj, hml.1, hml.2]
            · have hne_all : ∀ l : Fin i, l.1 ≤ j.1 → v ≠ xs l := by
                intro l hl hEq
                by_cases hlj : l.1 = j.1
                · exact hvj (hEq.trans (congrArg xs (Fin.ext hlj)))
                · exact hlt ⟨l, by omega, hEq⟩
              simp [F', hmk_eq_other _ v hvx hne_all, hvx, hvj]
      have hxc'_card : (xCenters F').card = (xCenters F).card := by
        rw [hxc', Finset.card_insert_of_notMem (fun h => hx_not_c (Finset.mem_of_mem_erase h)),
          Finset.card_erase_of_mem (hxs_mem j)]
        have hpos : 0 < (xCenters F).card := Finset.card_pos.2 ⟨xs j, hxs_mem j⟩
        omega
      -- Exact change in `cDeg` for every `w ∈ Y`!
      have hcDeg_rel : ∀ w ∈ Y,
          (w ∈ nbrY x ∧ w ∈ nbrY (xs j) → cDeg F' w = cDeg F w) ∧
          (w ∉ nbrY x ∧ w ∉ nbrY (xs j) → cDeg F' w = cDeg F w) ∧
          (w ∈ nbrY x ∧ w ∉ nbrY (xs j) → cDeg F' w = cDeg F w + 1) ∧
          (w ∉ nbrY x ∧ w ∈ nbrY (xs j) → cDeg F' w + 1 = cDeg F w) := by
        intro w hw
        dsimp only [cDeg]
        rw [hxc']
        have hfilt : (insert x ((xCenters F).erase (xs j))).filter (fun v => s(v, w) ∈ E₀) =
            (if s(x, w) ∈ E₀ then insert x else id)
              (((xCenters F).filter (fun v => s(v, w) ∈ E₀)).erase (xs j)) := by
          ext v
          split_ifs with hxw
          · simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
            constructor
            · rintro ⟨rfl | ⟨h1, h2⟩, hvw⟩
              · exact Or.inl rfl
              · exact Or.inr ⟨h1, h2, hvw⟩
            · rintro (rfl | ⟨h1, h2, hvw⟩)
              · exact ⟨Or.inl rfl, hxw⟩
              · exact ⟨Or.inr ⟨h1, h2⟩, hvw⟩
          · simp only [id, Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
            constructor
            · rintro ⟨rfl | ⟨h1, h2⟩, hvw⟩
              · exact False.elim (hxw hvw)
              · exact ⟨h1, h2, hvw⟩
            · rintro ⟨h1, h2, hvw⟩
              exact ⟨Or.inr ⟨h1, h2⟩, hvw⟩
        rw [hfilt]
        have hx_not_in : x ∉ ((xCenters F).filter (fun v => s(v, w) ∈ E₀)).erase (xs j) :=
          fun h => hx_not_c (Finset.mem_filter.1 (Finset.mem_of_mem_erase h)).1
        refine ⟨?_, ?_, ?_, ?_⟩
        · rintro ⟨h1, h2⟩
          have h1' : s(x, w) ∈ E₀ := (Finset.mem_filter.1 h1).2
          have h2' : s(xs j, w) ∈ E₀ := (Finset.mem_filter.1 h2).2
          have hmem : xs j ∈ (xCenters F).filter (fun v => s(v, w) ∈ E₀) :=
            Finset.mem_filter.2 ⟨hxs_mem j, h2'⟩
          simp only [h1', ↓reduceIte]
          rw [Finset.card_insert_of_notMem hx_not_in, Finset.card_erase_of_mem hmem]
          have hpos : 0 < ((xCenters F).filter (fun v => s(v, w) ∈ E₀)).card := Finset.card_pos.2 ⟨xs j, hmem⟩
          omega
        · rintro ⟨h1, h2⟩
          have h1' : s(x, w) ∉ E₀ := fun h => h1 (Finset.mem_filter.2 ⟨hw, h⟩)
          have h2' : s(xs j, w) ∉ E₀ := fun h => h2 (Finset.mem_filter.2 ⟨hw, h⟩)
          have hnot : xs j ∉ (xCenters F).filter (fun v => s(v, w) ∈ E₀) := fun h => h2' (Finset.mem_filter.1 h).2
          simp only [h1', ↓reduceIte, id, Finset.erase_eq_of_notMem hnot]
        · rintro ⟨h1, h2⟩
          have h1' : s(x, w) ∈ E₀ := (Finset.mem_filter.1 h1).2
          have h2' : s(xs j, w) ∉ E₀ := fun h => h2 (Finset.mem_filter.2 ⟨hw, h⟩)
          have hnot : xs j ∉ (xCenters F).filter (fun v => s(v, w) ∈ E₀) := fun h => h2' (Finset.mem_filter.1 h).2
          have hx_not_in2 : x ∉ (xCenters F).filter (fun v => s(v, w) ∈ E₀) :=
            fun h => hx_not_c (Finset.mem_filter.1 h).1
          simp only [h1', ↓reduceIte, Finset.erase_eq_of_notMem hnot, Finset.card_insert_of_notMem hx_not_in2]
        · rintro ⟨h1, h2⟩
          have h1' : s(x, w) ∉ E₀ := fun h => h1 (Finset.mem_filter.2 ⟨hw, h⟩)
          have h2' : s(xs j, w) ∈ E₀ := (Finset.mem_filter.1 h2).2
          have hmem : xs j ∈ (xCenters F).filter (fun v => s(v, w) ∈ E₀) :=
            Finset.mem_filter.2 ⟨hxs_mem j, h2'⟩
          simp only [h1', ↓reduceIte, id, Finset.card_erase_of_mem hmem]
          have hpos : 0 < ((xCenters F).filter (fun v => s(v, w) ∈ E₀)).card := Finset.card_pos.2 ⟨xs j, hmem⟩
          omega
      -- Every vertex in `yCov F \ yCov F'` must equal `y's j`!
      have hleave_sub : ∀ w ∈ yCov F, w ∉ yCov F' → w = y's j := by
        intro w hwF hwF'
        have hwY : w ∈ Y := (Finset.mem_filter.1 hwF).1
        have hcF : 1 ≤ cDeg F w := (Finset.mem_filter.1 hwF).2
        have hcF' : cDeg F' w = 0 := by
          have : ¬ (1 ≤ cDeg F' w) := fun h => hwF' (Finset.mem_filter.2 ⟨hwY, h⟩)
          omega
        have hrel := hcDeg_rel w hwY
        have hwnx : w ∉ nbrY x := by
          intro hwx
          by_cases hwj : w ∈ nbrY (xs j)
          · have := hrel.1 ⟨hwx, hwj⟩; omega
          · have := hrel.2.2.1 ⟨hwx, hwj⟩; omega
        have hwj : w ∈ nbrY (xs j) := by
          by_contra hnotj
          have := hrel.2.1 ⟨hwnx, hnotj⟩; omega
        have hc1 : cDeg F w = 1 := by have := hrel.2.2.2 ⟨hwnx, hwj⟩; omega
        by_contra hne_y'
        by_cases hwy : w = ys j
        · subst hwy
          by_cases hj0 : j.1 = 0
          · have hjeq : j = ⟨0, h0i⟩ := Fin.ext hj0
            subst hjeq
            exact hwnx (Finset.mem_filter.2 ⟨hwY, (hfirst h0i).1⟩)
          · let jp : Fin i := ⟨j.1 - 1, by omega⟩
            have hjp_ne : xs jp ≠ xs j := fun h => by
              have := congrArg Fin.val (hinj h); dsimp only [jp] at this; omega
            have hjp_E : s(xs jp, ys j) ∈ E₀ := by
              have := (hstep jp (by dsimp only [jp]; omega)).1
              have hEq : (⟨jp.1 + 1, by dsimp only [jp]; omega⟩ : Fin i) = j := Fin.ext (by dsimp only [jp]; omega)
              rwa [hEq] at this
            have hsub : ({xs jp, xs j} : Finset (Fin n)) ⊆ (xCenters F).filter (fun v => s(v, ys j) ∈ E₀) := by
              intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
              rcases hv with rfl | rfl
              · exact Finset.mem_filter.2 ⟨hxs_mem jp, hjp_E⟩
              · exact Finset.mem_filter.2 ⟨hxs_mem j, hxs_ys_E j⟩
            have hcp := Finset.card_le_card hsub
            rw [Finset.card_pair hjp_ne] at hcp
            dsimp only [cDeg] at hc1; omega
        · have hge2 := (hpart_a w hwj hwy hne_y').2
          omega
      have hy_enter : y ∈ yCov F' := by
        refine Finset.mem_filter.2 ⟨hyY, ?_⟩
        have hynotj : y ∉ nbrY (xs j) := fun h =>
          hy_not (Finset.mem_filter.2 ⟨hyY, Finset.card_pos.2 ⟨xs j,
            Finset.mem_filter.2 ⟨hxs_mem j, (Finset.mem_filter.1 h).2⟩⟩⟩)
        have := (hcDeg_rel y hyY).2.2.1 ⟨Finset.mem_filter.2 ⟨hyY, hxy⟩, hynotj⟩
        omega
      -- Deduce `cDeg F (y's j) = 1`!
      have hc_y'j : cDeg F (y's j) = 1 := by
        have hge1 : 1 ≤ cDeg F (y's j) := Finset.card_pos.2 ⟨xs j, Finset.mem_filter.2 ⟨hxs_mem j, hxs_y's_E j⟩⟩
        by_contra hne1
        have hge2 : 2 ≤ cDeg F (y's j) := by omega
        have hsub : insert y (yCov F) ⊆ yCov F' := by
          intro w hw
          simp only [Finset.mem_insert] at hw
          rcases hw with rfl | hwF
          · exact hy_enter
          · by_contra hnot'
            have hEq := hleave_sub w hwF hnot'
            subst hEq
            have hrel := hcDeg_rel (y's j) (hy's_in_Y j)
            have hc0 : cDeg F' (y's j) = 0 := by
              have : ¬ (1 ≤ cDeg F' (y's j)) := fun h => hnot' (Finset.mem_filter.2 ⟨hy's_in_Y j, h⟩)
              omega
            by_cases h1 : y's j ∈ nbrY x
            · by_cases h2 : y's j ∈ nbrY (xs j)
              · have := hrel.1 ⟨h1, h2⟩; omega
              · have := hrel.2.2.1 ⟨h1, h2⟩; omega
            · by_cases h2 : y's j ∈ nbrY (xs j)
              · have := hrel.2.2.2 ⟨h1, h2⟩; omega
              · have := hrel.2.1 ⟨h1, h2⟩; omega
        have hgt := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem hy_not] at hgt
        have hle := (hF_max_lex F' hF'_valid hxc'_card).1
        omega
      -- And `|yCov F'| ≥ |yCov F|` always!
      have hyCov'_ge : (yCov F).card ≤ (yCov F').card := by
        have hsub : insert y ((yCov F).erase (y's j)) ⊆ yCov F' := by
          intro w hw
          simp only [Finset.mem_insert, Finset.mem_erase] at hw
          rcases hw with rfl | ⟨hne, hwF⟩
          · exact hy_enter
          · by_contra hnot'
            exact hne (hleave_sub w hwF hnot')
        have hle := Finset.card_le_card hsub
        have hy_mem_y' : y's j ∈ yCov F := Finset.mem_filter.2 ⟨hy's_in_Y j, by omega⟩
        rw [Finset.card_insert_of_notMem (fun h => hy_not (Finset.mem_of_mem_erase h)),
          Finset.card_erase_of_mem hy_mem_y'] at hle
        have hpos : 0 < (yCov F).card := Finset.card_pos.2 ⟨y's j, hy_mem_y'⟩
        omega
      -- Potential `Φ(G) = (yCov G).card + (yCov2 G).card = ∑ w ∈ Y, min 2 (cDeg G w)`!
      have hPhi_eq : ∀ G, (yCov G).card + (yCov2 G).card = ∑ w ∈ Y, min 2 (cDeg G w) := by
        intro G
        rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun w _ => ?_
        split_ifs <;> omega
      -- Part (c): every `z ∈ nbrY (xs j) \ {ys j, y's j}` has `cDeg F z = 2`!
      have hpart_c : ∀ z ∈ nbrY (xs j), z ≠ ys j → z ≠ y's j → cDeg F z = 2 := by
        intro z hz hzy hzy'
        have hge2 := (hpart_a z hz hzy hzy').2
        by_contra hne2
        have hge3 : 3 ≤ cDeg F z := by omega
        -- Compare `∑_{w ∈ Y} min 2 (cDeg F' w)` vs `∑_{w ∈ Y} min 2 (cDeg F w)`!
        let A_in := nbrY x \ nbrY (xs j)
        let B_out := nbrY (xs j) \ nbrY x
        have hAB_card : A_in.card = B_out.card := by
          have h1 : A_in.card + (nbrY x ∩ nbrY (xs j)).card = (nbrY x).card := by
            dsimp only [A_in]
            rw [← Finset.card_union_of_disjoint (Finset.disjoint_sdiff_inter (nbrY x) (nbrY (xs j))),
              Finset.sdiff_union_inter]
          have h2 : B_out.card + (nbrY (xs j) ∩ nbrY x).card = (nbrY (xs j)).card := by
            dsimp only [B_out]
            rw [← Finset.card_union_of_disjoint (Finset.disjoint_sdiff_inter (nbrY (xs j)) (nbrY x)),
              Finset.sdiff_union_inter]
          rw [Finset.inter_comm] at h2
          rw [hnbrY_card x hx_full] at h1
          rw [hnbrY_card (xs j) (hxs_full j)] at h2
          omega
        have hz_in_B : z ∈ B_out := by
          refine Finset.mem_sdiff.2 ⟨hz, fun hzx => ?_⟩
          have := hc_nbr z hzx; omega
        -- Compute `∑ w ∈ Y, min 2 (cDeg F' w)` directly by splitting `Y = A_in ∪ B_out ∪ rest`!
        have hA_sub : A_in ⊆ Y := Finset.sdiff_subset.trans (Finset.filter_subset _ _)
        have hB_sub : B_out ⊆ Y := Finset.sdiff_subset.trans (Finset.filter_subset _ _)
        have hAB_disj : Disjoint A_in B_out := by
          rw [Finset.disjoint_left]; intro w h1 h2
          exact (Finset.mem_sdiff.1 h1).2 (Finset.mem_sdiff.1 h2).1
        have hsum_A : ∑ w ∈ A_in, min 2 (cDeg F' w) = (∑ w ∈ A_in, min 2 (cDeg F w)) + A_in.card := by
          have hpt : ∀ w ∈ A_in, min 2 (cDeg F' w) = min 2 (cDeg F w) + 1 := by
            intro w hw
            have ⟨hw1, hw2⟩ := Finset.mem_sdiff.1 hw
            have hc1 := hc_nbr w hw1
            have hrel := (hcDeg_rel w (hA_sub hw)).2.2.1 ⟨hw1, hw2⟩
            omega
          rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.mul_one]
        have hsum_B : (∑ w ∈ B_out, min 2 (cDeg F w)) ≤ (∑ w ∈ B_out, min 2 (cDeg F' w)) + B_out.card - 1 := by
          have hz_eq : min 2 (cDeg F' z) = min 2 (cDeg F z) := by
            have ⟨hz1, hz2⟩ := Finset.mem_sdiff.1 hz_in_B
            have hrel := (hcDeg_rel z (hB_sub hz_in_B)).2.2.2 ⟨hz2, hz1⟩
            omega
          have hpt : ∀ w ∈ B_out.erase z, min 2 (cDeg F w) ≤ min 2 (cDeg F' w) + 1 := by
            intro w hw
            have ⟨hw1, hw2⟩ := Finset.mem_sdiff.1 (Finset.mem_of_mem_erase hw)
            have hrel := (hcDeg_rel w (hB_sub (Finset.mem_of_mem_erase hw))).2.2.2 ⟨hw2, hw1⟩
            omega
          have hs := Finset.sum_le_sum hpt
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.mul_one,
            Finset.card_erase_of_mem hz_in_B] at hs
          rw [← Finset.add_sum_erase _ _ hz_in_B, ← Finset.add_sum_erase _ (fun w => min 2 (cDeg F' w)) hz_in_B]
          have hposB : 1 ≤ B_out.card := Finset.card_pos.2 ⟨z, hz_in_B⟩
          omega
        let Rest := Y \ (A_in ∪ B_out)
        have hsum_R : ∑ w ∈ Rest, min 2 (cDeg F' w) = ∑ w ∈ Rest, min 2 (cDeg F w) := by
          refine Finset.sum_congr rfl fun w hw => ?_
          have ⟨hwY, hnot⟩ := Finset.mem_sdiff.1 hw
          simp only [Finset.mem_union, Finset.mem_sdiff, A_in, B_out] at hnot
          have hrel := hcDeg_rel w hwY
          by_cases h1 : w ∈ nbrY x
          · have h2 : w ∈ nbrY (xs j) := by by_contra h2; exact hnot (Or.inl ⟨h1, h2⟩)
            rw [hrel.1 ⟨h1, h2⟩]
          · have h2 : w ∉ nbrY (xs j) := fun h2 => hnot (Or.inr ⟨h2, h1⟩)
            rw [hrel.2.1 ⟨h1, h2⟩]
        have hY_part : Y = (A_in ∪ B_out) ∪ Rest := (Finset.union_sdiff_of_subset (Finset.union_subset hA_sub hB_sub)).symm
        have hPhi' : ∑ w ∈ Y, min 2 (cDeg F' w) =
            (∑ w ∈ A_in, min 2 (cDeg F' w)) + (∑ w ∈ B_out, min 2 (cDeg F' w)) +
            (∑ w ∈ Rest, min 2 (cDeg F' w)) := by
          conv_lhs => rw [hY_part]
          rw [Finset.sum_union Finset.disjoint_sdiff, Finset.sum_union hAB_disj]
        have hPhi : ∑ w ∈ Y, min 2 (cDeg F w) =
            (∑ w ∈ A_in, min 2 (cDeg F w)) + (∑ w ∈ B_out, min 2 (cDeg F w)) +
            (∑ w ∈ Rest, min 2 (cDeg F w)) := by
          conv_lhs => rw [hY_part]
          rw [Finset.sum_union Finset.disjoint_sdiff, Finset.sum_union hAB_disj]
        have hposB : 1 ≤ B_out.card := Finset.card_pos.2 ⟨z, hz_in_B⟩
        have hPhi_gt : (yCov F).card + (yCov2 F).card < (yCov F').card + (yCov2 F').card := by
          rw [hPhi_eq F, hPhi_eq F', hPhi, hPhi', hsum_A, hsum_R]
          omega
        have ⟨hle1, hle2⟩ := hF_max_lex F' hF'_valid hxc'_card
        have hyeq : (yCov F').card = (yCov F).card := by omega
        have hle2' := hle2 hyeq
        omega
      exact ⟨hpart_a, hc_y'j, hpart_c⟩
    -- Build arbitrarily long chains by induction on `k : ℕ`, then contradict `n + 1 ≤ n`!
    have hex_chain : ∀ k : ℕ, ∃ (xs ys y's : Fin k → Fin n), IsChain k xs ys y's := by
      intro k
      induction k with
      | zero =>
        refine ⟨Fin.elim0, Fin.elim0, Fin.elim0, ?_, ?_, ?_, ?_⟩
        · intro a; exact Fin.elim0 a
        · intro l; exact Fin.elim0 l
        · intro h0; omega
        · intro l; exact Fin.elim0 l
      | succ k ih =>
        cases k with
        | zero =>
          -- Pick `y₀ ∈ (nbrY x).erase y` (card `= d₀ - 1 ≥ 2 > 0`)!
          have hcard_er : ((nbrY x).erase y).card = d₀ - 1 := by
            rw [Finset.card_erase_of_mem (Finset.mem_filter.2 ⟨hyY, hxy⟩), hnbrY_card x hx_full]
          obtain ⟨y₀, hy₀_er⟩ := Finset.card_pos.1 (by omega : 0 < ((nbrY x).erase y).card)
          have ⟨hy₀_ne, hy₀_nbr⟩ := Finset.mem_erase.1 hy₀_er
          obtain ⟨x₀, p₀, hFx₀, hy₀_mem⟩ := hnbr_leaf y₀ hy₀_nbr hy₀_ne
          let y'₀ := if y₀ = p₀.1 then p₀.2 else p₀.1
          have hlink₀ : F x₀ = some (y₀, y'₀) ∨ F x₀ = some (y'₀, y₀) := by
            rcases hy₀_mem with h1 | h2
            · left; simp only [y'₀, h1, ↓reduceIte]; exact hFx₀
            · by_cases h1 : y₀ = p₀.1
              · left; simp only [y'₀, h1, ↓reduceIte]; exact hFx₀
              · right; simp only [y'₀, h1, ↓reduceIte]; rw [h2]; exact hFx₀
          refine ⟨fun _ => x₀, fun _ => y₀, fun _ => y'₀, ?_, ?_, ?_, ?_⟩
          · intro a b _; exact Fin.ext (by omega)
          · intro _; exact hlink₀
          · intro _; exact ⟨(Finset.mem_filter.1 hy₀_nbr).2, hy₀_ne⟩
          · intro l hl; omega
        | succ m =>
          obtain ⟨xs, ys, y's, hch⟩ := ih
          have ⟨hinj, hlink, hfirst, hstep⟩ := hch
          let j : Fin (m + 1) := ⟨m, Nat.lt_succ_self m⟩
          have hxs_full : xs j ∈ X_full := by
            rcases hlink j with h | h
            · exact (hF_valid.2.1 _ _ h).1
            · exact (hF_valid.2.1 _ _ h).1
          have hys_j_nbr : ys j ∈ nbrY (xs j) := by
            rcases hlink j with h | h
            · exact Finset.mem_filter.2 ⟨(hF_valid.2.1 _ _ h).2.1, (hF_valid.2.1 _ _ h).2.2.2.2.1⟩
            · exact Finset.mem_filter.2 ⟨(hF_valid.2.1 _ _ h).2.2.1, (hF_valid.2.1 _ _ h).2.2.2.2.2⟩
          have hy's_j_nbr : y's j ∈ nbrY (xs j) := by
            rcases hlink j with h | h
            · exact Finset.mem_filter.2 ⟨(hF_valid.2.1 _ _ h).2.2.1, (hF_valid.2.1 _ _ h).2.2.2.2.2⟩
            · exact Finset.mem_filter.2 ⟨(hF_valid.2.1 _ _ h).2.1, (hF_valid.2.1 _ _ h).2.2.2.2.1⟩
          -- Pick `y_new ∈ ((nbrY (xs j)).erase (ys j)).erase (y's j)` (card `≥ d₀ - 2 ≥ 1`)!
          have hpos_new : 0 < (((nbrY (xs j)).erase (ys j)).erase (y's j)).card := by
            have h1 := Finset.card_erase_le (s := (nbrY (xs j)).erase (ys j)) (a := y's j)
            have h2 := Finset.card_erase_of_mem hys_j_nbr
            have h3 := hnbrY_card (xs j) hxs_full
            have h4 : ((nbrY (xs j)).erase (ys j)).card - 1 ≤ (((nbrY (xs j)).erase (ys j)).erase (y's j)).card := by
              by_cases hm : y's j ∈ (nbrY (xs j)).erase (ys j)
              · rw [Finset.card_erase_of_mem hm]
              · rw [Finset.erase_eq_of_notMem hm]; omega
            omega
          obtain ⟨y_new, hy_new_mem⟩ := Finset.card_pos.1 hpos_new
          have ⟨hy_ne_y', hy_er1⟩ := Finset.mem_erase.1 hy_new_mem
          have ⟨hy_ne_y, hy_nbr⟩ := Finset.mem_erase.1 hy_er1
          have ⟨hpa, _, hpc⟩ := hchain_props (m + 1) xs ys y's hch j
          have ⟨hleaf_new, _⟩ := hpa y_new hy_nbr hy_ne_y hy_ne_y'
          have hc_new : cDeg F y_new = 2 := hpc y_new hy_nbr hy_ne_y hy_ne_y'
          obtain ⟨x_new, p_new, hFx_new, hy_new_in⟩ := hleaf_new
          let y'_new := if y_new = p_new.1 then p_new.2 else p_new.1
          have hlink_new : F x_new = some (y_new, y'_new) ∨ F x_new = some (y'_new, y_new) := by
            rcases hy_new_in with h1 | h2
            · left; simp only [y'_new, h1, ↓reduceIte]; exact hFx_new
            · by_cases h1 : y_new = p_new.1
              · left; simp only [y'_new, h1, ↓reduceIte]; exact hFx_new
              · right; simp only [y'_new, h1, ↓reduceIte]; rw [h2]; exact hFx_new
          -- Prove `x_new ≠ xs l` for all `l : Fin (m + 1)`!
          have hxnew_ne : ∀ l : Fin (m + 1), x_new ≠ xs l := by
            intro l hEq
            subst hEq
            have hy_slot : y_new = ys l ∨ y_new = y's l := by
              rcases hlink l with hl | hl
              · rw [hl] at hFx_new; injection hFx_new with hp; subst hp; exact hy_new_in
              · rw [hl] at hFx_new; injection hFx_new with hp; subst hp
                rcases hy_new_in with h | h <;> [exact Or.inr h; exact Or.inl h]
            rcases hy_slot with hEqY | hEqY'
            · by_cases hl0 : l.1 = 0
              · have hle0 : l = ⟨0, Nat.succ_pos m⟩ := Fin.ext hl0
                subst hle0
                have hynbrx : y_new ∈ nbrY x :=
                  Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hy_nbr).1, hEqY ▸ (hfirst (Nat.succ_pos m)).1⟩
                have := hc_nbr y_new hynbrx; omega
              · by_cases hlj : l = j
                · subst hlj; exact hy_ne_y hEqY
                · -- Three distinct centers in `xCenters F` adjacent to `y_new`: `xs (l - 1)`, `xs l`, `xs j`!
                  let lp : Fin (m + 1) := ⟨l.1 - 1, by omega⟩
                  have h12 : xs lp ≠ xs l := fun h => by
                    have := congrArg Fin.val (hinj h); dsimp only [lp] at this; omega
                  have h13 : xs lp ≠ xs j := fun h => by
                    have := congrArg Fin.val (hinj h); dsimp only [lp, j] at this; omega
                  have h23 : xs l ≠ xs j := fun h => hlj (hinj h)
                  have hxs_c : ∀ q : Fin (m + 1), xs q ∈ xCenters F := fun q => by
                    rcases hlink q with hq | hq
                    · exact Finset.mem_filter.2 ⟨(hF_valid.2.1 _ _ hq).1, by simp [hq]⟩
                    · exact Finset.mem_filter.2 ⟨(hF_valid.2.1 _ _ hq).1, by simp [hq]⟩
                  have he1 : s(xs lp, y_new) ∈ E₀ := by
                    have := (hstep lp (by dsimp only [lp]; omega)).1
                    have hEqF : (⟨lp.1 + 1, by dsimp only [lp]; omega⟩ : Fin (m + 1)) = l :=
                      Fin.ext (by dsimp only [lp]; omega)
                    rw [hEqF, ← hEqY] at this; exact this
                  have he2 : s(xs l, y_new) ∈ E₀ := by
                    rw [hEqY]
                    rcases hlink l with hq | hq
                    · exact (hF_valid.2.1 _ _ hq).2.2.2.2.1
                    · exact (hF_valid.2.1 _ _ hq).2.2.2.2.2
                  have he3 : s(xs j, y_new) ∈ E₀ := (Finset.mem_filter.1 hy_nbr).2
                  have hsub3 : ({xs lp, xs l, xs j} : Finset (Fin n)) ⊆
                      (xCenters F).filter (fun v => s(v, y_new) ∈ E₀) := by
                    intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
                    rcases hv with rfl | rfl | rfl
                    · exact Finset.mem_filter.2 ⟨hxs_c lp, he1⟩
                    · exact Finset.mem_filter.2 ⟨hxs_c l, he2⟩
                    · exact Finset.mem_filter.2 ⟨hxs_c j, he3⟩
                  have hc3 : ({xs lp, xs l, xs j} : Finset (Fin n)).card = 3 := by
                    rw [Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_pair h23]
                  have hle3 := Finset.card_le_card hsub3
                  rw [hc3] at hle3
                  dsimp only [cDeg] at hc_new; omega
            · have hc1 := (hchain_props (m + 1) xs ys y's hch l).2.1
              rw [← hEqY'] at hc1; omega
          -- Extend arrays from `Fin (m + 1)` to `Fin (m + 2)`!
          let xs' : Fin (m + 2) → Fin n := fun l => if h : l.1 < m + 1 then xs ⟨l.1, h⟩ else x_new
          let ys' : Fin (m + 2) → Fin n := fun l => if h : l.1 < m + 1 then ys ⟨l.1, h⟩ else y_new
          let y's' : Fin (m + 2) → Fin n := fun l => if h : l.1 < m + 1 then y's ⟨l.1, h⟩ else y'_new
          refine ⟨xs', ys', y's', ?_, ?_, ?_, ?_⟩
          · intro a b hab
            by_cases ha : a.1 < m + 1 <;> by_cases hb : b.1 < m + 1
            · simp only [xs', ha, hb, ↓reduceDIte] at hab
              have hval := congrArg Fin.val (hinj hab)
              exact Fin.ext hval
            · simp only [xs', ha, hb, ↓reduceDIte] at hab
              exact False.elim (hxnew_ne ⟨a.1, ha⟩ hab.symm)
            · simp only [xs', ha, hb, ↓reduceDIte] at hab
              exact False.elim (hxnew_ne ⟨b.1, hb⟩ hab)
            · exact Fin.ext (by omega)
          · intro l
            dsimp only [xs', ys', y's']
            split_ifs with hl
            · exact hlink ⟨l.1, hl⟩
            · exact hlink_new
          · intro _
            have h0lt : 0 < m + 1 := Nat.succ_pos m
            simp only [ys', h0lt, ↓reduceDIte]
            exact hfirst h0lt
          · intro l hl
            have hllt : l.1 < m + 1 := by omega
            by_cases hnext : l.1 + 1 < m + 1
            · simp only [xs', ys', y's', hllt, hnext, ↓reduceDIte]
              exact hstep ⟨l.1, hllt⟩ hnext
            · have hl_eq : (⟨l.1, hllt⟩ : Fin (m + 1)) = j := Fin.ext (by dsimp only [j]; omega)
              simp only [xs', ys', y's', hllt, hnext, ↓reduceDIte, hl_eq]
              exact ⟨(Finset.mem_filter.1 hy_nbr).2, hy_ne_y, hy_ne_y'⟩
    obtain ⟨xs, _, _, hinj, _, _, _⟩ := hex_chain (n + 1)
    have hle := Fintype.card_le_of_injective xs hinj
    simp only [Fintype.card_fin] at hle
    omega
  -- Hall's Marriage Theorem on `X' = X_full \ xCenters F`!
  let X' : Finset (Fin n) := X_full.filter (fun x => (F x).isNone)
  have hX'_sub : X' ⊆ X_full := Finset.filter_subset _ _
  have hX'_disj : Disjoint X' (xCenters F) := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    have a1 := (Finset.mem_filter.1 h1).2
    have a2 := (Finset.mem_filter.1 h2).2
    cases hFx : F x <;> simp [hFx] at a1 a2
  have hHall : ∀ Z : Finset X', Z.card ≤ (Z.biUnion (fun x => nbrY x.1)).card := by
    intro Z
    let Z0 : Finset (Fin n) := Z.image Subtype.val
    have hZ0_card : Z0.card = Z.card := Finset.card_image_of_injective Z Subtype.val_injective
    have hZ0_sub : Z0 ⊆ X' := by
      intro x hx; obtain ⟨a, _, rfl⟩ := Finset.mem_image.1 hx; exact a.2
    let W : Finset (Fin n) := Z0.biUnion nbrY
    have hW_eq : Z.biUnion (fun x => nbrY x.1) = W := by
      ext y; simp [W, Z0]
    rw [hW_eq, ← hZ0_card]
    have hW_sub : W ⊆ Y := by
      intro y hy
      obtain ⟨x, _, hxy⟩ := Finset.mem_biUnion.1 hy
      exact (Finset.mem_filter.1 hxy).1
    let dZ : Fin n → ℕ := fun y => (Z0.filter (fun x => s(x, y) ∈ E₀)).card
    have hdZ_le : ∀ y ∈ W, dZ y + cDeg F y ≤ d₀ + 1 := by
      intro y hy
      have hdisj : Disjoint (Z0.filter (fun x => s(x, y) ∈ E₀)) ((xCenters F).filter (fun x => s(x, y) ∈ E₀)) :=
        Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
          (Finset.disjoint_of_subset_left hZ0_sub hX'_disj)
      have hunion : (Z0.filter (fun x => s(x, y) ∈ E₀)) ∪ ((xCenters F).filter (fun x => s(x, y) ∈ E₀)) =
          (Z0 ∪ xCenters F).filter (fun x => s(x, y) ∈ E₀) := (Finset.filter_union ..).symm
      have hsub : Z0 ∪ xCenters F ⊆ X_full :=
        Finset.union_subset (hZ0_sub.trans hX'_sub) (Finset.filter_subset _ _)
      dsimp only [dZ, cDeg]
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
      exact le_trans (hnbrX_card _ hsub y (hW_sub hy)) (hDegY₀ y (hW_sub hy))
    let W_hi := W.filter (fun y => dZ y = d₀ + 1)
    let W_eq := W.filter (fun y => dZ y = d₀)
    let W_lo := W.filter (fun y => dZ y ≤ d₀ - 1)
    -- Every `y ∈ W_hi` has `cDeg F y = 0` (`y ∉ yCov F`, `¬ IsLeaf F y`), and distinct `y₁, y₂ ∈ W_hi`
    -- have disjoint neighborhoods in `Z0`!
    have hWhi_not_cov : ∀ y ∈ W_hi, y ∉ yCov F := by
      intro y hy hcov
      have ⟨hyW, hd⟩ := Finset.mem_filter.1 hy
      have hc := (Finset.mem_filter.1 hcov).2
      have hle := hdZ_le y hyW
      omega
    have hWhi_disj : (W_hi : Set (Fin n)).PairwiseDisjoint (fun y => Z0.filter (fun x => s(x, y) ∈ E₀)) := by
      intro y₁ hy₁ y₂ hy₂ hne
      rw [Finset.mem_coe] at hy₁ hy₂
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      have ⟨hxZ, hxy1⟩ := Finset.mem_filter.1 hx1
      have ⟨_, hxy2⟩ := Finset.mem_filter.1 hx2
      have hx_none : F x = none := Option.isNone_iff_eq_none.1 (Finset.mem_filter.1 (hZ0_sub hxZ)).2
      have hx_full : x ∈ X_full := hX'_sub (hZ0_sub hxZ)
      have hx_not_c : x ∉ xCenters F := by simp [xCenters, hx_none]
      have hnl1 : ¬ IsLeaf F y₁ := fun hl => hWhi_not_cov y₁ hy₁ (hleaf_in_yCov y₁ hl)
      have hnl2 : ¬ IsLeaf F y₂ := fun hl => hWhi_not_cov y₂ hy₂ (hleaf_in_yCov y₂ hl)
      let F' := Function.update F x (some (y₁, y₂))
      have hF'_valid : IsValidFam F' := by
        refine ⟨?_, ?_, ?_⟩
        · intro v hv
          have hvx : v ≠ x := fun h => hv (h ▸ hx_full)
          simp only [F', Function.update_of_ne hvx]; exact hF_valid.1 v hv
        · intro v p hFv
          by_cases hvx : v = x
          · subst hvx; simp only [F', Function.update_self, Option.some.injEq] at hFv; subst hFv
            exact ⟨hx_full, hW_sub (Finset.mem_filter.1 hy₁).1, hW_sub (Finset.mem_filter.1 hy₂).1, hne, hxy1, hxy2⟩
          · simp only [F', Function.update_of_ne hvx] at hFv; exact hF_valid.2.1 v p hFv
        · intro v₁ v₂ p₁ p₂ hnev h1 h2
          by_cases hv1 : v₁ = x
          · subst v₁
            have hv2 : v₂ ≠ x := hnev.symm
            simp only [F', Function.update_self, Option.some.injEq] at h1
            simp only [F', Function.update_of_ne hv2] at h2; subst h1
            exact ⟨fun h => hnl1 ⟨v₂, p₂, h2, Or.inl h⟩, fun h => hnl1 ⟨v₂, p₂, h2, Or.inr h⟩,
              fun h => hnl2 ⟨v₂, p₂, h2, Or.inl h⟩, fun h => hnl2 ⟨v₂, p₂, h2, Or.inr h⟩⟩
          · by_cases hv2 : v₂ = x
            · subst v₂
              simp only [F', Function.update_of_ne hv1] at h1
              simp only [F', Function.update_self, Option.some.injEq] at h2; subst h2
              exact ⟨fun h => hnl1 ⟨v₁, p₁, h1, Or.inl h.symm⟩, fun h => hnl2 ⟨v₁, p₁, h1, Or.inl h.symm⟩,
                fun h => hnl1 ⟨v₁, p₁, h1, Or.inr h.symm⟩, fun h => hnl2 ⟨v₁, p₁, h1, Or.inr h.symm⟩⟩
            · simp only [F', Function.update_of_ne hv1] at h1
              simp only [F', Function.update_of_ne hv2] at h2
              exact hF_valid.2.2 v₁ v₂ p₁ p₂ hnev h1 h2
      have hxc' : xCenters F' = insert x (xCenters F) := by
        ext v; simp only [xCenters, Finset.mem_filter, Finset.mem_insert]
        by_cases hvx : v = x
        · subst hvx; simp [F', hx_full]
        · simp [F', hvx]
      have hgt : (xCenters F').card = (xCenters F).card + 1 := by
        rw [hxc', Finset.card_insert_of_notMem hx_not_c]
      have hle := hF_max_card F' hF'_valid
      omega
    -- Double count `Z₁ = N_{Z0}(W_hi)` vs `W_lo` using `hlem1`!
    let Z₁ : Finset (Fin n) := W_hi.biUnion (fun y => Z0.filter (fun x => s(x, y) ∈ E₀))
    have hZ₁_sub : Z₁ ⊆ Z0 := by
      intro x hx; obtain ⟨_, _, h2⟩ := Finset.mem_biUnion.1 hx; exact (Finset.mem_filter.1 h2).1
    have hZ₁_card : Z₁.card = W_hi.card * (d₀ + 1) := by
      rw [Finset.card_biUnion hWhi_disj]
      calc ∑ y ∈ W_hi, (Z0.filter (fun x => s(x, y) ∈ E₀)).card
          = ∑ _y ∈ W_hi, (d₀ + 1) := Finset.sum_congr rfl fun y hy => (Finset.mem_filter.1 hy).2
        _ = W_hi.card * (d₀ + 1) := by simp
    have hZ₁_to_Wlo : ∀ x ∈ Z₁, ∃ w ∈ W_lo, s(x, w) ∈ E₀ := by
      intro x hx
      obtain ⟨y, hy, hxy⟩ := Finset.mem_biUnion.1 hx
      have ⟨hxZ, hxyE⟩ := Finset.mem_filter.1 hxy
      obtain ⟨w, hw_nbr, hc2⟩ := hlem1 y (hW_sub (Finset.mem_filter.1 hy).1)
        (hWhi_not_cov y hy) x (hX'_sub (hZ0_sub hxZ)) hxyE
      have hwW : w ∈ W := Finset.mem_biUnion.2 ⟨x, hxZ, hw_nbr⟩
      have hle := hdZ_le w hwW
      exact ⟨w, Finset.mem_filter.2 ⟨hwW, by omega⟩, (Finset.mem_filter.1 hw_nbr).2⟩
    have hWhi_le_Wlo : W_hi.card ≤ W_lo.card := by
      have h1 : Z₁.card ≤ ∑ x ∈ Z₁, (W_lo.filter (fun w => s(x, w) ∈ E₀)).card := by
        calc Z₁.card = ∑ _x ∈ Z₁, 1 := by simp
          _ ≤ ∑ x ∈ Z₁, (W_lo.filter (fun w => s(x, w) ∈ E₀)).card :=
                Finset.sum_le_sum fun x hx =>
                  let ⟨w, hw, hxw⟩ := hZ₁_to_Wlo x hx
                  Finset.card_pos.2 ⟨w, Finset.mem_filter.2 ⟨hw, hxw⟩⟩
      have h2 : ∑ x ∈ Z₁, (W_lo.filter (fun w => s(x, w) ∈ E₀)).card =
          ∑ w ∈ W_lo, (Z₁.filter (fun x => s(x, w) ∈ E₀)).card := by
        calc ∑ x ∈ Z₁, (W_lo.filter (fun w => s(x, w) ∈ E₀)).card
            = ∑ x ∈ Z₁, ∑ w ∈ W_lo, if s(x, w) ∈ E₀ then 1 else 0 :=
                Finset.sum_congr rfl fun _ _ => Finset.card_filter ..
          _ = ∑ w ∈ W_lo, ∑ x ∈ Z₁, if s(x, w) ∈ E₀ then 1 else 0 := Finset.sum_comm
          _ = ∑ w ∈ W_lo, (Z₁.filter (fun x => s(x, w) ∈ E₀)).card :=
                Finset.sum_congr rfl fun _ _ => (Finset.card_filter ..).symm
      have h3 : ∑ w ∈ W_lo, (Z₁.filter (fun x => s(x, w) ∈ E₀)).card ≤ W_lo.card * (d₀ - 1) := by
        calc ∑ w ∈ W_lo, (Z₁.filter (fun x => s(x, w) ∈ E₀)).card
            ≤ ∑ w ∈ W_lo, dZ w := Finset.sum_le_sum fun w _ =>
                Finset.card_le_card (Finset.filter_subset_filter _ hZ₁_sub)
          _ ≤ ∑ _w ∈ W_lo, (d₀ - 1) := Finset.sum_le_sum fun w hw => (Finset.mem_filter.1 hw).2
          _ = W_lo.card * (d₀ - 1) := by simp
      have h4 : W_hi.card * (d₀ + 1) ≤ W_lo.card * (d₀ - 1) := by omega
      have h5 : W_hi.card * (d₀ - 1) ≤ W_hi.card * (d₀ + 1) := Nat.mul_le_mul_left _ (by omega)
      have h6 : W_hi.card * (d₀ - 1) ≤ W_lo.card * (d₀ - 1) := le_trans h5 h4
      exact Nat.le_of_mul_le_mul_right h6 (by omega)
    -- Double count all edges between `Z0` and `W`!
    have htot_Z : Z0.card * d₀ = ∑ y ∈ W, dZ y := by
      have h1 : Z0.card * d₀ = ∑ x ∈ Z0, (W.filter (fun y => s(x, y) ∈ E₀)).card := by
        calc Z0.card * d₀ = ∑ _x ∈ Z0, d₀ := by simp
          _ = ∑ x ∈ Z0, (nbrY x).card := Finset.sum_congr rfl fun x hx =>
                (hnbrY_card x (hX'_sub (hZ0_sub hx))).symm
          _ = ∑ x ∈ Z0, (W.filter (fun y => s(x, y) ∈ E₀)).card :=
                Finset.sum_congr rfl fun x hx => by
                  congr 1; ext y; simp only [nbrY, Finset.mem_filter]
                  exact ⟨fun ⟨hyY, hxy⟩ => ⟨Finset.mem_biUnion.2 ⟨x, hx, Finset.mem_filter.2 ⟨hyY, hxy⟩⟩, hxy⟩,
                    fun ⟨hyW, hxy⟩ => ⟨hW_sub hyW, hxy⟩⟩
      rw [h1]
      calc ∑ x ∈ Z0, (W.filter (fun y => s(x, y) ∈ E₀)).card
          = ∑ x ∈ Z0, ∑ y ∈ W, if s(x, y) ∈ E₀ then 1 else 0 :=
              Finset.sum_congr rfl fun _ _ => Finset.card_filter ..
        _ = ∑ y ∈ W, ∑ x ∈ Z0, if s(x, y) ∈ E₀ then 1 else 0 := Finset.sum_comm
        _ = ∑ y ∈ W, dZ y := Finset.sum_congr rfl fun _ _ => (Finset.card_filter ..).symm
    have hW_part : W = W_lo ∪ W_eq ∪ W_hi := by
      ext y; simp only [W_lo, W_eq, W_hi, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hy
        have hle := hdZ_le y hy
        rcases lt_or_eq_of_le (show dZ y ≤ d₀ + 1 by omega) with hlt | heq
        · rcases lt_or_eq_of_le (show dZ y ≤ d₀ by omega) with hlt2 | heq2
          · exact Or.inl (Or.inl ⟨hy, by omega⟩)
          · exact Or.inl (Or.inr ⟨hy, heq2⟩)
        · exact Or.inr ⟨hy, heq⟩
      · rintro ((⟨hy, _⟩ | ⟨hy, _⟩) | ⟨hy, _⟩) <;> exact hy
    have hd1 : Disjoint W_lo W_eq := by
      rw [Finset.disjoint_left]; intro y h1 h2
      have a1 := (Finset.mem_filter.1 h1).2; have a2 := (Finset.mem_filter.1 h2).2; omega
    have hd2 : Disjoint (W_lo ∪ W_eq) W_hi := by
      rw [Finset.disjoint_left]; intro y h1 h2
      have a2 := (Finset.mem_filter.1 h2).2
      rcases Finset.mem_union.1 h1 with h1 | h1
      · have a1 := (Finset.mem_filter.1 h1).2; omega
      · have a1 := (Finset.mem_filter.1 h1).2; omega
    have hW_card : W.card = W_lo.card + W_eq.card + W_hi.card := by
      conv_lhs => rw [hW_part]
      rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1]
    have hsum_ub : ∑ y ∈ W, dZ y ≤ W_lo.card * (d₀ - 1) + W_eq.card * d₀ + W_hi.card * (d₀ + 1) := by
      conv_lhs => rw [hW_part]
      rw [Finset.sum_union hd2, Finset.sum_union hd1]
      have s1 : ∑ y ∈ W_lo, dZ y ≤ W_lo.card * (d₀ - 1) := by
        calc ∑ y ∈ W_lo, dZ y ≤ ∑ _y ∈ W_lo, (d₀ - 1) := Finset.sum_le_sum fun y hy => (Finset.mem_filter.1 hy).2
          _ = W_lo.card * (d₀ - 1) := by simp
      have s2 : ∑ y ∈ W_eq, dZ y = W_eq.card * d₀ := by
        calc ∑ y ∈ W_eq, dZ y = ∑ _y ∈ W_eq, d₀ := Finset.sum_congr rfl fun y hy => (Finset.mem_filter.1 hy).2
          _ = W_eq.card * d₀ := by simp
      have s3 : ∑ y ∈ W_hi, dZ y = W_hi.card * (d₀ + 1) := by
        calc ∑ y ∈ W_hi, dZ y = ∑ _y ∈ W_hi, (d₀ + 1) := Finset.sum_congr rfl fun y hy => (Finset.mem_filter.1 hy).2
          _ = W_hi.card * (d₀ + 1) := by simp
      omega
    have hmul_le : W_lo.card * (d₀ - 1) + W_eq.card * d₀ + W_hi.card * (d₀ + 1) ≤ W.card * d₀ := by
      rw [hW_card]
      have h1 : W_lo.card * (d₀ - 1) + W_lo.card = W_lo.card * d₀ := by
        calc W_lo.card * (d₀ - 1) + W_lo.card = W_lo.card * (d₀ - 1 + 1) := by ring
          _ = W_lo.card * d₀ := by rw [Nat.sub_add_cancel (by omega)]
      have h2 : W_hi.card * (d₀ + 1) = W_hi.card * d₀ + W_hi.card := by ring
      have h3 : (W_lo.card + W_eq.card + W_hi.card) * d₀ =
          W_lo.card * d₀ + W_eq.card * d₀ + W_hi.card * d₀ := by ring
      omega
    have hZ_mul : Z0.card * d₀ ≤ W.card * d₀ := by omega
    exact Nat.le_of_mul_le_mul_right hZ_mul (by omega)
  -- Apply Mathlib's Hall's Marriage Theorem to get an injective matching `g : X' → Fin n`!
  obtain ⟨g, hg_inj, hg_mem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_exists_injective (fun x : X' => nbrY x.1)).1 hHall
  let M : Finset (Sym2 (Fin n)) := Finset.univ.image (fun x : X' => s(x.1, g x))
  refine ⟨F, M, ?_, hF_valid.2.2, ?_, ?_, ?_⟩
  · intro x p hFx
    have hv := hF_valid.2.1 x p hFx
    exact ⟨(Finset.mem_filter.1 hv.1).1, hv.2.1, hv.2.2.1, hv.2.2.2.1, hE₀_sub hv.2.2.2.2.1, hE₀_sub hv.2.2.2.2.2⟩
  · intro e he
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.1 he
    exact hE₀_sub (Finset.mem_filter.1 (hg_mem x)).2
  · intro w
    rw [deg, Finset.card_le_one]
    intro e₁ he₁ e₂ he₂
    rw [mem_inc_iff] at he₁ he₂
    obtain ⟨x₁, _, rfl⟩ := Finset.mem_image.1 he₁.1
    obtain ⟨x₂, _, rfl⟩ := Finset.mem_image.1 he₂.1
    have hx1X : x₁.1 ∈ X := (Finset.mem_filter.1 (hX'_sub x₁.2)).1
    have hx2X : x₂.1 ∈ X := (Finset.mem_filter.1 (hX'_sub x₂.2)).1
    have hg1Y : g x₁ ∈ Y := (Finset.mem_filter.1 (hg_mem x₁)).1
    have hg2Y : g x₂ ∈ Y := (Finset.mem_filter.1 (hg_mem x₂)).1
    have hm1 := he₁.2; have hm2 := he₂.2
    simp only [Sym2.mem_iff] at hm1 hm2
    rcases hm1 with rfl | rfl <;> rcases hm2 with h2 | h2
    · have : x₁ = x₂ := Subtype.ext h2; rw [this]
    · exact False.elim (Finset.disjoint_left.1 hBip.1 hx1X (h2 ▸ hg2Y))
    · exact False.elim (Finset.disjoint_left.1 hBip.1 (h2 ▸ hx2X) hg1Y)
    · have : x₁ = x₂ := hg_inj h2; rw [this]
  · intro x hxX hd
    by_cases hsome : (F x).isSome
    · exact Or.inl hsome
    · right
      have hnone : (F x).isNone := by cases h : F x <;> simp [h] at hsome ⊢
      have hx' : x ∈ X' := Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨hxX, hd⟩, hnone⟩
      have hmem : s(x, g ⟨x, hx'⟩) ∈ inc M x :=
        mem_inc_iff.2 ⟨Finset.mem_image.2 ⟨⟨x, hx'⟩, Finset.mem_univ _, rfl⟩, Sym2.mem_mk_left _ _⟩
      have hge1 : 1 ≤ deg M x := Finset.card_pos.2 ⟨_, hmem⟩
      have hle1 : deg M x ≤ 1 := by
        rw [deg, Finset.card_le_one]
        intro e₁ he₁ e₂ he₂
        rw [mem_inc_iff] at he₁ he₂
        obtain ⟨x₁, _, rfl⟩ := Finset.mem_image.1 he₁.1
        obtain ⟨x₂, _, rfl⟩ := Finset.mem_image.1 he₂.1
        have hm1 := he₁.2; have hm2 := he₂.2
        simp only [Sym2.mem_iff] at hm1 hm2
        rcases hm1 with h1 | h1 <;> rcases hm2 with h2 | h2
        · have : x₁ = x₂ := Subtype.ext (h1.symm.trans h2); rw [this]
        · exact False.elim (Finset.disjoint_left.1 hBip.1 hxX (h2 ▸ (Finset.mem_filter.1 (hg_mem x₂)).1))
        · exact False.elim (Finset.disjoint_left.1 hBip.1 hxX (h1 ▸ (Finset.mem_filter.1 (hg_mem x₁)).1))
        · exact False.elim (Finset.disjoint_left.1 hBip.1 hxX (h1 ▸ (Finset.mem_filter.1 (hg_mem x₁)).1))
      omega

/-- Even-degree level decomposition (`Lemma clm23` + `Lemma bad` of Chang-Liang-Pan-Zhu):
Given a bipartite level layer `E_btwn` between `A` and `B` with `k ≥ 1`, `deg E_btwn v ≤ 2k + 1`
on `A`, `deg E_btwn u ≤ 2k + 2` on `B`, and every `u ∈ B` having at least one neighbor in `A`,
there exist a parent map `par`, disjoint edge subsets `midE, linkE`, and an interval labeling
`gLink` of `linkE` on `[1, linkE.card]` satisfying all even-regular level invariants. -/
lemma exists_even_level_decomp {n k : ℕ} (hk : 1 ≤ k) (A B : Finset (Fin n))
    (E_btwn : Finset (Sym2 (Fin n))) (hBip : IsBipartite A B E_btwn)
    (hPar_ex : ∀ u ∈ B, ∃ v ∈ A, s(u, v) ∈ E_btwn)
    (hDegA : ∀ v ∈ A, deg E_btwn v ≤ 2 * k + 1)
    (hDegB : ∀ u ∈ B, deg E_btwn u ≤ 2 * k + 2) :
    ∃ (par : Fin n → Fin n) (midE linkE : Finset (Sym2 (Fin n))) (gLink : Sym2 (Fin n) → ℕ),
      (∀ u ∈ B, par u ∈ A ∧ s(u, par u) ∈ E_btwn) ∧
      Disjoint midE linkE ∧
      Disjoint midE (B.image (fun u => s(u, par u))) ∧
      Disjoint linkE (B.image (fun u => s(u, par u))) ∧
      E_btwn = midE ∪ linkE ∪ B.image (fun u => s(u, par u)) ∧
      IsIntervalLabeling linkE 0 gLink ∧
      (∀ v ∈ A,
        (deg linkE v = 0 ∧ deg midE v ≤ 2 * k) ∨
        (deg linkE v = 2 ∧ deg midE v = 2 * k - 1 ∧ sumOf gLink linkE v = linkE.card + 1)) ∧
      (∀ u ∈ B, deg linkE u ≤ 1 ∧ (deg linkE u = 1 → deg midE u ≤ 2 * k)) ∧
      (∀ C ∈ edgeComps midE,
        (∀ w, 0 < deg C w → deg C w = 2 * k) →
        (∀ x ∈ B, 0 < deg C x → deg linkE x = 1) →
        k ≤ linkE.card ∧ ∀ u ∈ B, 0 < deg C u → sumOf gLink linkE u ≤ linkE.card - k) := by
  classical
  -- Helpers for a triple `(F, M, par)`
  let xCenters : (Fin n → Option (Fin n × Fin n)) → Finset (Fin n) := fun F =>
    A.filter (fun v => (F v).isSome)
  let linkOf : (Fin n → Option (Fin n × Fin n)) → Finset (Sym2 (Fin n)) := fun F =>
    (xCenters F).biUnion fun v =>
      match F v with
      | some (u₁, u₂) => {s(v, u₁), s(v, u₂)}
      | none => ∅
  let sigOf : (Fin n → Fin n) → Finset (Sym2 (Fin n)) := fun par =>
    B.image (fun u => s(u, par u))
  let midOf : (Fin n → Option (Fin n × Fin n)) → (Fin n → Fin n) → Finset (Sym2 (Fin n)) :=
    fun F par => E_btwn \ (sigOf par ∪ linkOf F)
  let IsBadComp : (Fin n → Option (Fin n × Fin n)) → (Fin n → Fin n) →
      Finset (Sym2 (Fin n)) → Prop := fun F par C =>
    C ∈ edgeComps (midOf F par) ∧
    (∀ w, 0 < deg C w → deg C w = 2 * k) ∧
    (∀ u ∈ B, 0 < deg C u → deg (linkOf F) u = 1)
  let InBad : (Fin n → Option (Fin n × Fin n)) → (Fin n → Fin n) → Fin n → Prop :=
    fun F par u => ∃ C, IsBadComp F par C ∧ 0 < deg C u
  let IsFreeCenter : (Fin n → Option (Fin n × Fin n)) → (Fin n → Fin n) → Fin n → Prop :=
    fun F par v => match F v with
      | some (u₁, u₂) => ¬ InBad F par u₁ ∨ ¬ InBad F par u₂
      | none => False
  let freeCount : (Fin n → Option (Fin n × Fin n)) → (Fin n → Fin n) → ℕ := fun F par =>
    ((xCenters F).filter (IsFreeCenter F par)).card
  let IsValidTriple :
      (Fin n → Option (Fin n × Fin n)) × Finset (Sym2 (Fin n)) × (Fin n → Fin n) → Prop :=
    fun ⟨F, M, par⟩ =>
      (∀ v, v ∉ A → F v = none) ∧
      (∀ v p, F v = some p → v ∈ A ∧ p.1 ∈ B ∧ p.2 ∈ B ∧ p.1 ≠ p.2 ∧
        s(v, p.1) ∈ E_btwn ∧ s(v, p.2) ∈ E_btwn) ∧
      (∀ v₁ v₂ p₁ p₂, v₁ ≠ v₂ → F v₁ = some p₁ → F v₂ = some p₂ →
        p₁.1 ≠ p₂.1 ∧ p₁.1 ≠ p₂.2 ∧ p₁.2 ≠ p₂.1 ∧ p₁.2 ≠ p₂.2) ∧
      M ⊆ E_btwn ∧ (∀ w : Fin n, deg M w ≤ 1) ∧
      (∀ v ∈ A, deg E_btwn v = 2 * k + 1 → (F v).isSome ∨ deg M v = 1) ∧
      (∀ u ∈ B, par u ∈ A ∧ s(u, par u) ∈ E_btwn) ∧
      M ⊆ sigOf par
  -- Build a compatible `par` from any matching `M ⊆ E_btwn` with `∀ w, deg M w ≤ 1`!
  have hex_valid : (Finset.univ.filter IsValidTriple).Nonempty := by
    obtain ⟨F₀, M₀, hF0_1, hF0_2, hM0_sub, hM0_deg, hcov0⟩ :=
      exists_covering_pair (by omega : 3 ≤ 2 * k + 1) A B E_btwn hBip hDegA hDegB
    let F₁ : Fin n → Option (Fin n × Fin n) := fun v => if v ∈ A then F₀ v else none
    let par₀ : Fin n → Fin n := fun u =>
      if hu : u ∈ B then
        if hm : ∃ v ∈ A, s(u, v) ∈ M₀ then hm.choose else (hPar_ex u hu).choose
      else u
    refine ⟨(F₁, M₀, par₀), Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_, ?_, hM0_sub, hM0_deg, ?_, ?_, ?_⟩⟩
    · intro v hv; simp [F₁, hv]
    · intro v p hFv
      by_cases hvA : v ∈ A
      · simp only [F₁, hvA, ↓reduceIte] at hFv; exact hF0_1 v p hFv
      · simp [F₁, hvA] at hFv
    · intro v₁ v₂ p₁ p₂ hne h1 h2
      by_cases hv1 : v₁ ∈ A
      · by_cases hv2 : v₂ ∈ A
        · simp only [F₁, hv1, hv2, ↓reduceIte] at h1 h2; exact hF0_2 v₁ v₂ p₁ p₂ hne h1 h2
        · simp [F₁, hv2] at h2
      · simp [F₁, hv1] at h1
    · intro v hvA hd
      simpa [F₁, hvA] using hcov0 v hvA hd
    · intro u huB
      simp only [par₀, huB, ↓reduceDIte]
      split_ifs with hm
      · exact ⟨hm.choose_spec.1, hM0_sub hm.choose_spec.2⟩
      · exact (hPar_ex u huB).choose_spec
    · intro e heM
      obtain ⟨a, haA, b, hbB, rfl⟩ := hBip.2 e (hM0_sub heM)
      refine Finset.mem_image.2 ⟨b, hbB, ?_⟩
      have hm : ∃ v ∈ A, s(b, v) ∈ M₀ := ⟨a, haA, by rw [Sym2.eq_swap]; exact heM⟩
      simp only [par₀, hbB, ↓reduceDIte, hm]
      have h1 : s(b, hm.choose) ∈ inc M₀ b := mem_inc_iff.2 ⟨hm.choose_spec.2, Sym2.mem_mk_left _ _⟩
      have h2 : s(a, b) ∈ inc M₀ b := mem_inc_iff.2 ⟨heM, Sym2.mem_mk_right _ _⟩
      have heq := Finset.card_le_one.1 (hM0_deg b) _ h1 _ h2
      exact heq
  -- Minimize `|xCenters F| * (n + 1) + (n - freeCount F par)`!
  let obj : (Fin n → Option (Fin n × Fin n)) × Finset (Sym2 (Fin n)) × (Fin n → Fin n) → ℕ :=
    fun t => (xCenters t.1).card * (n + 1) + (n - freeCount t.1 t.2.2)
  obtain ⟨⟨F, M, par⟩, hmem_opt, hmin_opt⟩ :=
    Finset.exists_min_image (Finset.univ.filter IsValidTriple) obj hex_valid
  have hV := (Finset.mem_filter.1 hmem_opt).2
  have ⟨hF_out, hF_in, hF_disj, hM_sub, hM_deg, hCov, hPar_ok, hM_sig⟩ := hV
  -- Extract optimality consequences:
  have hmin_card : ∀ F' M' par', IsValidTriple (F', M', par') → (xCenters F).card ≤ (xCenters F').card := by
    intro F' M' par' hV'
    have hle := hmin_opt (F', M', par') (Finset.mem_filter.2 ⟨Finset.mem_univ _, hV'⟩)
    dsimp only [obj] at hle
    have hfc : freeCount F par ≤ n :=
      le_trans (Finset.card_le_card (Finset.filter_subset _ _))
        (le_trans (Finset.card_le_univ _) (by simp))
    have hfc' : freeCount F' par' ≤ n :=
      le_trans (Finset.card_le_card (Finset.filter_subset _ _))
        (le_trans (Finset.card_le_univ _) (by simp))
    by_contra hlt
    have hge : (xCenters F').card + 1 ≤ (xCenters F).card := by omega
    have hmul : ((xCenters F').card + 1) * (n + 1) ≤ (xCenters F).card * (n + 1) :=
      Nat.mul_le_mul_right _ hge
    have hstep : ((xCenters F').card + 1) * (n + 1) = (xCenters F').card * (n + 1) + (n + 1) := by ring
    omega
  have hmax_free : ∀ F' M' par', IsValidTriple (F', M', par') →
      (xCenters F').card = (xCenters F).card → freeCount F' par' ≤ freeCount F par := by
    intro F' M' par' hV' hcard
    have hle := hmin_opt (F', M', par') (Finset.mem_filter.2 ⟨Finset.mem_univ _, hV'⟩)
    dsimp only [obj] at hle
    rw [hcard] at hle
    have hfc : freeCount F par ≤ n :=
      le_trans (Finset.card_le_card (Finset.filter_subset _ _))
        (le_trans (Finset.card_le_univ _) (by simp))
    have hfc' : freeCount F' par' ≤ n :=
      le_trans (Finset.card_le_card (Finset.filter_subset _ _))
        (le_trans (Finset.card_le_univ _) (by simp))
    omega
  -- Basic helper lemmas on `linkOf G` for any valid `G`!
  have hlink_sub : ∀ (G : Fin n → Option (Fin n × Fin n)),
      (∀ v p, G v = some p → v ∈ A ∧ p.1 ∈ B ∧ p.2 ∈ B ∧ p.1 ≠ p.2 ∧
        s(v, p.1) ∈ E_btwn ∧ s(v, p.2) ∈ E_btwn) →
      linkOf G ⊆ E_btwn := by
    intro G hG e he
    obtain ⟨v, _, hev⟩ := Finset.mem_biUnion.1 he
    cases hGv : G v with
    | none => simp [hGv] at hev
    | some p =>
      simp only [hGv, Finset.mem_insert, Finset.mem_singleton] at hev
      have hv := hG v p hGv
      rcases hev with rfl | rfl
      · exact hv.2.2.2.2.1
      · exact hv.2.2.2.2.2
  have hlink_inc_center : ∀ (G : Fin n → Option (Fin n × Fin n)),
      (∀ v, v ∉ A → G v = none) →
      (∀ v p, G v = some p → v ∈ A ∧ p.1 ∈ B ∧ p.2 ∈ B ∧ p.1 ≠ p.2 ∧
        s(v, p.1) ∈ E_btwn ∧ s(v, p.2) ∈ E_btwn) →
      ∀ v ∈ A,
        (G v = none → inc (linkOf G) v = ∅) ∧
        (∀ p, G v = some p → inc (linkOf G) v = {s(v, p.1), s(v, p.2)}) := by
    intro G hGout hGin v hvA
    have hmem_iff : ∀ e, e ∈ inc (linkOf G) v ↔
        ∃ p, G v = some p ∧ (e = s(v, p.1) ∨ e = s(v, p.2)) := by
      intro e
      simp only [mem_inc_iff, linkOf, Finset.mem_biUnion]
      constructor
      · rintro ⟨⟨w, _, hew⟩, hve⟩
        cases hGw : G w with
        | none => simp [hGw] at hew
        | some p =>
          simp only [hGw, Finset.mem_insert, Finset.mem_singleton] at hew
          have hw := hGin w p hGw
          rcases hew with rfl | rfl
          · simp only [Sym2.mem_iff] at hve
            rcases hve with rfl | rfl
            · exact ⟨p, hGw, Or.inl rfl⟩
            · exact False.elim (Finset.disjoint_left.1 hBip.1 hvA hw.2.1)
          · simp only [Sym2.mem_iff] at hve
            rcases hve with rfl | rfl
            · exact ⟨p, hGw, Or.inr rfl⟩
            · exact False.elim (Finset.disjoint_left.1 hBip.1 hvA hw.2.2.1)
      · rintro ⟨p, hGv, rfl | rfl⟩
        · refine ⟨⟨v, Finset.mem_filter.2 ⟨hvA, by simp [hGv]⟩, ?_⟩, Sym2.mem_mk_left _ _⟩
          simp [hGv]
        · refine ⟨⟨v, Finset.mem_filter.2 ⟨hvA, by simp [hGv]⟩, ?_⟩, Sym2.mem_mk_left _ _⟩
          simp [hGv]
    refine ⟨fun hnone => ?_, fun p hsome => ?_⟩
    · ext e; simp only [hmem_iff, hnone, Finset.notMem_empty, iff_false]; rintro ⟨_, h, _⟩; cases h
    · ext e; simp only [hmem_iff, hsome, Option.some.injEq, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨q, hq, h⟩ => by subst hq; exact h, fun h => ⟨p, rfl, h⟩⟩
  have hlink_inc_leaf : ∀ (G : Fin n → Option (Fin n × Fin n)),
      (∀ v p, G v = some p → v ∈ A ∧ p.1 ∈ B ∧ p.2 ∈ B ∧ p.1 ≠ p.2 ∧
        s(v, p.1) ∈ E_btwn ∧ s(v, p.2) ∈ E_btwn) →
      (∀ v₁ v₂ p₁ p₂, v₁ ≠ v₂ → G v₁ = some p₁ → G v₂ = some p₂ →
        p₁.1 ≠ p₂.1 ∧ p₁.1 ≠ p₂.2 ∧ p₁.2 ≠ p₂.1 ∧ p₁.2 ≠ p₂.2) →
      ∀ u ∈ B,
        ((∃ v p, G v = some p ∧ (u = p.1 ∨ u = p.2)) →
          ∀ v p, G v = some p → (u = p.1 ∨ u = p.2) → inc (linkOf G) u = {s(v, u)}) ∧
        ((¬ ∃ v p, G v = some p ∧ (u = p.1 ∨ u = p.2)) → inc (linkOf G) u = ∅) := by
    intro G hGin hGdisj u huB
    have hmem_iff : ∀ e, e ∈ inc (linkOf G) u ↔
        ∃ v p, G v = some p ∧ (u = p.1 ∨ u = p.2) ∧ e = s(v, u) := by
      intro e
      simp only [mem_inc_iff, linkOf, Finset.mem_biUnion]
      constructor
      · rintro ⟨⟨w, _, hew⟩, hue⟩
        cases hGw : G w with
        | none => simp [hGw] at hew
        | some p =>
          simp only [hGw, Finset.mem_insert, Finset.mem_singleton] at hew
          have hw := hGin w p hGw
          rcases hew with rfl | rfl <;> simp only [Sym2.mem_iff] at hue
          · rcases hue with rfl | rfl
            · exact False.elim (Finset.disjoint_left.1 hBip.1 hw.1 huB)
            · exact ⟨w, p, hGw, Or.inl rfl, rfl⟩
          · rcases hue with rfl | rfl
            · exact False.elim (Finset.disjoint_left.1 hBip.1 hw.1 huB)
            · exact ⟨w, p, hGw, Or.inr rfl, rfl⟩
      · rintro ⟨w, p, hGw, hslot, rfl⟩
        have hw := hGin w p hGw
        refine ⟨⟨w, Finset.mem_filter.2 ⟨hw.1, by simp [hGw]⟩, ?_⟩, Sym2.mem_mk_right _ _⟩
        rcases hslot with rfl | rfl <;> simp [hGw]
    constructor
    · intro _ v p hGv hslot
      ext e
      simp only [hmem_iff, Finset.mem_singleton]
      constructor
      · rintro ⟨w, q, hGq, hqslot, rfl⟩
        have hwv : w = v := by
          by_contra hne
          have hd := hGdisj w v q p hne hGq hGv
          rcases hqslot with h1 | h1 <;> rcases hslot with h2 | h2
          · exact hd.1 (h1.symm.trans h2)
          · exact hd.2.1 (h1.symm.trans h2)
          · exact hd.2.2.1 (h1.symm.trans h2)
          · exact hd.2.2.2 (h1.symm.trans h2)
        rw [hwv]
      · rintro rfl; exact ⟨v, p, hGv, hslot, rfl⟩
    · intro hno
      ext e; simp only [hmem_iff, Finset.notMem_empty, iff_false]
      rintro ⟨w, q, hGq, hqslot, _⟩; exact hno ⟨w, q, hGq, hqslot⟩
  -- Helper: dropping `v ∈ xCenters F` gives a valid `F' = Function.update F v none` with `|xCenters F'| = |xCenters F| - 1`!
  have hdrop_card : ∀ v ∈ xCenters F, (xCenters (Function.update F v none)).card + 1 = (xCenters F).card := by
    intro v hv
    have hxc : xCenters (Function.update F v none) = (xCenters F).erase v := by
      ext w; simp only [xCenters, Finset.mem_filter, Finset.mem_erase]
      by_cases hwv : w = v
      · subst hwv; simp
      · simp [hwv]
    rw [hxc, Finset.card_erase_of_mem hv]
    have hpos : 0 < (xCenters F).card := Finset.card_pos.2 ⟨v, hv⟩
    omega
  have hdrop_F_ok : ∀ v : Fin n,
      (∀ w, w ∉ A → Function.update F v none w = none) ∧
      (∀ w p, Function.update F v none w = some p → w ∈ A ∧ p.1 ∈ B ∧ p.2 ∈ B ∧ p.1 ≠ p.2 ∧
        s(w, p.1) ∈ E_btwn ∧ s(w, p.2) ∈ E_btwn) ∧
      (∀ w₁ w₂ p₁ p₂, w₁ ≠ w₂ → Function.update F v none w₁ = some p₁ →
        Function.update F v none w₂ = some p₂ →
        p₁.1 ≠ p₂.1 ∧ p₁.1 ≠ p₂.2 ∧ p₁.2 ≠ p₂.1 ∧ p₁.2 ≠ p₂.2) := by
    intro v
    refine ⟨fun w hw => ?_, fun w p h => ?_, fun w₁ w₂ p₁ p₂ hne h1 h2 => ?_⟩
    · by_cases hwv : w = v
      · subst hwv; simp
      · simp [Function.update_of_ne hwv, hF_out w hw]
    · by_cases hwv : w = v
      · subst hwv; simp at h
      · simp only [Function.update_of_ne hwv] at h; exact hF_in w p h
    · by_cases h1v : w₁ = v
      · subst h1v; simp at h1
      · by_cases h2v : w₂ = v
        · subst h2v; simp at h2
        · simp only [Function.update_of_ne h1v, Function.update_of_ne h2v] at h1 h2
          exact hF_disj w₁ w₂ p₁ p₂ hne h1 h2
  -- Property 1: every `v ∈ xCenters F` has `deg E_btwn v = 2 * k + 1`!
  have hP1 : ∀ v ∈ xCenters F, deg E_btwn v = 2 * k + 1 := by
    intro v hv
    by_contra hne
    let F' := Function.update F v none
    have hF'_ok := hdrop_F_ok v
    have hV' : IsValidTriple (F', M, par) := by
      refine ⟨hF'_ok.1, hF'_ok.2.1, hF'_ok.2.2, hM_sub, hM_deg, ?_, hPar_ok, hM_sig⟩
      intro w hwA hd
      have hwv : w ≠ v := fun h => hne (h ▸ hd)
      simpa [F', Function.update_of_ne hwv] using hCov w hwA hd
    have h1 := hmin_card F' M par hV'
    have h2 := hdrop_card v hv
    dsimp only [F'] at h1
    omega
  -- Property 2: every `v ∈ xCenters F` has `deg M v = 0`!
  have hP2 : ∀ v ∈ xCenters F, deg M v = 0 := by
    intro v hv
    by_contra hne
    have hM1 : deg M v = 1 := by have := hM_deg v; omega
    let F' := Function.update F v none
    have hF'_ok := hdrop_F_ok v
    have hV' : IsValidTriple (F', M, par) := by
      refine ⟨hF'_ok.1, hF'_ok.2.1, hF'_ok.2.2, hM_sub, hM_deg, ?_, hPar_ok, hM_sig⟩
      intro w hwA hd
      by_cases hwv : w = v
      · subst hwv; exact Or.inr hM1
      · simpa [F', Function.update_of_ne hwv] using hCov w hwA hd
    have h1 := hmin_card F' M par hV'
    have h2 := hdrop_card v hv
    dsimp only [F'] at h1
    omega
  -- Property 3: for every `v ∈ xCenters F` and every `w ∈ B` with `s(v, w) ∈ E_btwn`, `deg M w = 1`!
  have hP3 : ∀ v ∈ xCenters F, ∀ w ∈ B, s(v, w) ∈ E_btwn → deg M w = 1 := by
    intro v hv w hwB hvwE
    by_contra hne
    have hMw0 : deg M w = 0 := by have := hM_deg w; omega
    have hMv0 : deg M v = 0 := hP2 v hv
    have hvA : v ∈ A := (Finset.mem_filter.1 hv).1
    let F' := Function.update F v none
    let M' := insert s(v, w) M
    let par' := Function.update par w v
    have hF'_ok := hdrop_F_ok v
    have hV' : IsValidTriple (F', M', par') := by
      refine ⟨hF'_ok.1, hF'_ok.2.1, hF'_ok.2.2, Finset.insert_subset hvwE hM_sub, ?_, ?_, ?_, ?_⟩
      · intro z
        by_cases hzv : z = v
        · subst hzv
          have hinc : inc M' z = {s(z, w)} := by
            ext e; simp only [mem_inc_iff, M', Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | heM, hze⟩
              · rfl
              · have : 0 < deg M z := Finset.card_pos.2 ⟨e, mem_inc_iff.2 ⟨heM, hze⟩⟩
                omega
            · rintro rfl; exact ⟨Or.inl rfl, Sym2.mem_mk_left _ _⟩
          rw [deg, hinc, Finset.card_singleton]
        · by_cases hzw : z = w
          · subst hzw
            have hinc : inc M' z = {s(v, z)} := by
              ext e; simp only [mem_inc_iff, M', Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro ⟨rfl | heM, hze⟩
                · rfl
                · have : 0 < deg M z := Finset.card_pos.2 ⟨e, mem_inc_iff.2 ⟨heM, hze⟩⟩
                  omega
              · rintro rfl; exact ⟨Or.inl rfl, Sym2.mem_mk_right _ _⟩
            rw [deg, hinc, Finset.card_singleton]
          · have hinc : inc M' z = inc M z := by
              ext e; simp only [mem_inc_iff, M', Finset.mem_insert]
              constructor
              · rintro ⟨rfl | heM, hze⟩
                · simp only [Sym2.mem_iff] at hze
                  rcases hze with rfl | rfl <;> [exact False.elim (hzv rfl); exact False.elim (hzw rfl)]
                · exact ⟨heM, hze⟩
              · rintro ⟨heM, hze⟩; exact ⟨Or.inr heM, hze⟩
            rw [deg, hinc, ← deg]; exact hM_deg z
      · intro z hzA hd
        by_cases hzv : z = v
        · subst hzv; right
          have hinc : inc M' z = {s(z, w)} := by
            ext e; simp only [mem_inc_iff, M', Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | heM, hze⟩
              · rfl
              · have : 0 < deg M z := Finset.card_pos.2 ⟨e, mem_inc_iff.2 ⟨heM, hze⟩⟩; omega
            · rintro rfl; exact ⟨Or.inl rfl, Sym2.mem_mk_left _ _⟩
          rw [deg, hinc, Finset.card_singleton]
        · rcases hCov z hzA hd with hsome | hdeg1
          · exact Or.inl (by simpa [F', Function.update_of_ne hzv] using hsome)
          · right
            have hzw : z ≠ w := fun h => Finset.disjoint_left.1 hBip.1 hzA (h ▸ hwB)
            have hinc : inc M' z = inc M z := by
              ext e; simp only [mem_inc_iff, M', Finset.mem_insert]
              constructor
              · rintro ⟨rfl | heM, hze⟩
                · simp only [Sym2.mem_iff] at hze
                  rcases hze with rfl | rfl <;> [exact False.elim (hzv rfl); exact False.elim (hzw rfl)]
                · exact ⟨heM, hze⟩
              · rintro ⟨heM, hze⟩; exact ⟨Or.inr heM, hze⟩
            rw [deg, hinc, ← deg]; exact hdeg1
      · intro u huB
        by_cases huw : u = w
        · subst huw; simp only [par', Function.update_self]; exact ⟨hvA, by rwa [Sym2.eq_swap]⟩
        · simp only [par', Function.update_of_ne huw]; exact hPar_ok u huB
      · intro e he
        rw [Finset.mem_insert] at he
        rcases he with rfl | heM
        · exact Finset.mem_image.2 ⟨w, hwB, by simp [par', Sym2.eq_swap]⟩
        · obtain ⟨u, huB, rfl⟩ := Finset.mem_image.1 (hM_sig heM)
          have huw : u ≠ w := by
            intro hEq; subst hEq
            have : 0 < deg M u := Finset.card_pos.2 ⟨s(u, par u), mem_inc_iff.2 ⟨heM, Sym2.mem_mk_left _ _⟩⟩
            omega
          exact Finset.mem_image.2 ⟨u, huB, by simp [par', Function.update_of_ne huw]⟩
    have h1 := hmin_card F' M' par' hV'
    have h2 := hdrop_card v hv
    dsimp only [F'] at h1
    omega
  -- Corollary of P2 + P3: NO edge of `sigOf par` is ever incident to any `v ∈ xCenters F`!
  have hsig_not_center : ∀ v ∈ xCenters F, deg (sigOf par) v = 0 := by
    intro v hv
    rw [deg, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro e he
    rw [mem_inc_iff] at he
    obtain ⟨w, hwB, rfl⟩ := Finset.mem_image.1 he.1
    have hvA : v ∈ A := (Finset.mem_filter.1 hv).1
    have hpwA : par w ∈ A := (hPar_ok w hwB).1
    have hvw_eq : v = par w := by
      have hm := he.2; simp only [Sym2.mem_iff] at hm
      rcases hm with rfl | rfl
      · exact False.elim (Finset.disjoint_left.1 hBip.1 hvA hwB)
      · rfl
    have hvwE : s(v, w) ∈ E_btwn := by rw [hvw_eq, Sym2.eq_swap]; exact (hPar_ok w hwB).2
    have hMw1 : deg M w = 1 := hP3 v hv w hwB hvwE
    obtain ⟨eM, heM⟩ := Finset.card_pos.1 (by omega : 0 < deg M w)
    rw [mem_inc_iff] at heM
    have heM_sig : eM ∈ sigOf par := hM_sig heM.1
    obtain ⟨w', hw'B, rfl⟩ := Finset.mem_image.1 heM_sig
    have hww' : w = w' := by
      have hm := heM.2; simp only [Sym2.mem_iff] at hm
      rcases hm with rfl | rfl
      · rfl
      · exact False.elim (Finset.disjoint_left.1 hBip.1 (hPar_ok w' hw'B).1 hwB)
    subst hww'
    have hv_in_M : 0 < deg M v :=
      Finset.card_pos.2 ⟨s(w, par w), mem_inc_iff.2 ⟨heM.1, hvw_eq ▸ Sym2.mem_mk_right _ _⟩⟩
    have := hP2 v hv
    omega
  -- Disjointness & partition of `E_btwn = midOf F par ∪ linkOf F ∪ sigOf par`!
  have hsig_sub : sigOf par ⊆ E_btwn := by
    intro e he; obtain ⟨u, huB, rfl⟩ := Finset.mem_image.1 he; exact (hPar_ok u huB).2
  have hlink_sub_E : linkOf F ⊆ E_btwn := hlink_sub F hF_in
  have hdisj_link_sig : Disjoint (linkOf F) (sigOf par) := by
    rw [Finset.disjoint_left]
    intro e hel hes
    obtain ⟨v, hv, hev⟩ := Finset.mem_biUnion.1 hel
    cases hFv : F v with
    | none => simp [hFv] at hev
    | some p =>
      simp only [hFv, Finset.mem_insert, Finset.mem_singleton] at hev
      have hvin : v ∈ e := by rcases hev with rfl | rfl <;> exact Sym2.mem_mk_left _ _
      have : 0 < deg (sigOf par) v := Finset.card_pos.2 ⟨e, mem_inc_iff.2 ⟨hes, hvin⟩⟩
      have := hsig_not_center v hv
      omega
  have hdisj_mid_link : Disjoint (midOf F par) (linkOf F) :=
    Finset.disjoint_of_subset_right Finset.subset_union_right Finset.sdiff_disjoint
  have hdisj_mid_sig : Disjoint (midOf F par) (sigOf par) :=
    Finset.disjoint_of_subset_right Finset.subset_union_left Finset.sdiff_disjoint
  have hbtwn_part : E_btwn = midOf F par ∪ linkOf F ∪ sigOf par := by
    have h1 := Finset.sdiff_union_of_subset (Finset.union_subset hsig_sub hlink_sub_E)
    rw [← h1]
    ext e; simp only [midOf, Finset.mem_union]; tauto
  have hdeg_split : ∀ w : Fin n,
      deg E_btwn w = deg (midOf F par) w + deg (linkOf F) w + deg (sigOf par) w := by
    intro w
    conv_lhs => rw [hbtwn_part]
    rw [deg_union (Finset.disjoint_union_left.2 ⟨hdisj_mid_sig, hdisj_link_sig⟩),
      deg_union hdisj_mid_link]
  -- Check `deg (sigOf par) u = 1` for `u ∈ B`!
  have hdeg_sig_B : ∀ u ∈ B, deg (sigOf par) u = 1 := by
    intro u huB
    have hinc : inc (sigOf par) u = {s(u, par u)} := by
      ext e; simp only [mem_inc_iff, sigOf, Finset.mem_image, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨x, hxB, rfl⟩, hux⟩
        simp only [Sym2.mem_iff] at hux
        rcases hux with rfl | rfl
        · rfl
        · exact False.elim (Finset.disjoint_left.1 hBip.1 (hPar_ok x hxB).1 huB)
      · rintro rfl; exact ⟨⟨u, huB, rfl⟩, Sym2.mem_mk_left _ _⟩
    rw [deg, hinc, Finset.card_singleton]
  -- Check degree properties on `A` and `B`!
  have hdegA_cases : ∀ v ∈ A,
      (deg (linkOf F) v = 0 ∧ deg (midOf F par) v ≤ 2 * k) ∨
      (deg (linkOf F) v = 2 ∧ deg (midOf F par) v = 2 * k - 1) := by
    intro v hvA
    cases hFv : F v with
    | none =>
      left
      have hlink0 : deg (linkOf F) v = 0 := by
        rw [deg, (hlink_inc_center F hF_out hF_in v hvA).1 hFv, Finset.card_empty]
      refine ⟨hlink0, ?_⟩
      have htot := hdeg_split v
      have hle := hDegA v hvA
      by_cases hmax : deg E_btwn v = 2 * k + 1
      · rcases hCov v hvA hmax with hsome | hM1
        · simp [hFv] at hsome
        · have hsig_ge : 1 ≤ deg (sigOf par) v := by
            have hle_m : deg M v ≤ deg (sigOf par) v :=
              Finset.card_le_card (Finset.filter_subset_filter (fun e => v ∈ e) hM_sig)
            omega
          omega
      · omega
    | some p =>
      right
      have hvc : v ∈ xCenters F := Finset.mem_filter.2 ⟨hvA, by simp [hFv]⟩
      have hne12 : s(v, p.1) ≠ s(v, p.2) := by
        intro hEq
        have hv := hF_in v p hFv
        simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at hEq
        rcases hEq with ⟨_, h⟩ | ⟨h1, _⟩
        · exact hv.2.2.2.1 h
        · exact Finset.disjoint_left.1 hBip.1 hv.1 (h1 ▸ hv.2.2.1)
      have hlink2 : deg (linkOf F) v = 2 := by
        rw [deg, (hlink_inc_center F hF_out hF_in v hvA).2 p hFv, Finset.card_pair hne12]
      have htot := hdeg_split v
      have hE2k1 := hP1 v hvc
      have hsig0 := hsig_not_center v hvc
      omega
  have hdegB_cases : ∀ u ∈ B, deg (linkOf F) u ≤ 1 ∧ (deg (linkOf F) u = 1 → deg (midOf F par) u ≤ 2 * k) := by
    intro u huB
    have hlink_le : deg (linkOf F) u ≤ 1 := by
      by_cases hex : ∃ v p, F v = some p ∧ (u = p.1 ∨ u = p.2)
      · obtain ⟨v, p, hFv, hslot⟩ := hex
        rw [deg, (hlink_inc_leaf F hF_in hF_disj u huB).1 ⟨v, p, hFv, hslot⟩ v p hFv hslot, Finset.card_singleton]
      · rw [deg, (hlink_inc_leaf F hF_in hF_disj u huB).2 hex, Finset.card_empty]; omega
    refine ⟨hlink_le, fun h1 => ?_⟩
    have htot := hdeg_split u
    have hsig1 := hdeg_sig_B u huB
    have hle := hDegB u huB
    omega
  -- `Lemma clm23`: if `midOf F par` has ANY bad component `H`, then `freeCount F par ≥ k`!
  have hclm23 : (∃ H, IsBadComp F par H) → k ≤ freeCount F par := by
    rintro ⟨H, hH_comp, hH_reg, hH_cov⟩
    have hH_ne : H.Nonempty := (Finset.mem_filter.1 hH_comp).2
    have hH_sub : H ⊆ midOf F par := by
      simp only [edgeComps, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and] at hH_comp
      obtain ⟨⟨z, rfl⟩, _⟩ := hH_comp; exact edgeComp_subset _ z
    obtain ⟨e₀, he₀⟩ := hH_ne
    obtain ⟨a₀, ha₀A, u, huB, rfl⟩ := hBip.2 e₀ (Finset.mem_sdiff.1 (hH_sub he₀)).1
    have hu_pos : 0 < deg H u := Finset.card_pos.2 ⟨s(a₀, u), mem_inc_iff.2 ⟨he₀, Sym2.mem_mk_right _ _⟩⟩
    have hu_link1 : deg (linkOf F) u = 1 := hH_cov u huB hu_pos
    have hu_leaf : ∃ v p, F v = some p ∧ (u = p.1 ∨ u = p.2) := by
      by_contra hno
      have := (hlink_inc_leaf F hF_in hF_disj u huB).2 hno
      rw [deg, this, Finset.card_empty] at hu_link1; omega
    obtain ⟨v, p, hFv, hu_slot⟩ := hu_leaf
    have hv := hF_in v p hFv
    have hvc : v ∈ xCenters F := Finset.mem_filter.2 ⟨hv.1, by simp [hFv]⟩
    let u' := if u = p.1 then p.2 else p.1
    have hu'_B : u' ∈ B := by dsimp only [u']; split_ifs <;> [exact hv.2.2.1; exact hv.2.1]
    have hu_ne_u' : u ≠ u' := by
      dsimp only [u']; split_ifs with h1
      · exact h1 ▸ hv.2.2.2.1
      · exact h1
    have hvu_E : s(v, u) ∈ E_btwn := by
      rcases hu_slot with rfl | rfl <;> [exact hv.2.2.2.2.1; exact hv.2.2.2.2.2]
    have hvu'_E : s(v, u') ∈ E_btwn := by
      dsimp only [u']; split_ifs <;> [exact hv.2.2.2.2.2; exact hv.2.2.2.2.1]
    have hlink_v_eq : inc (linkOf F) v = {s(v, u), s(v, u')} := by
      rw [(hlink_inc_center F hF_out hF_in v hv.1).2 p hFv]
      rcases hu_slot with h1 | h2
      · simp [u', h1]
      · by_cases h1 : u = p.1
        · exact False.elim (hv.2.2.2.1 (h1.symm.trans h2))
        · simp [u', h1, ← h2, Finset.pair_comm]
    -- `deg (midOf F par) v = 2k - 1`, so `deg H v = 0`!
    have hmid_v : deg (midOf F par) v = 2 * k - 1 := by
      rcases hdegA_cases v hv.1 with ⟨h0, _⟩ | ⟨_, hmid⟩
      · have : 0 < deg (linkOf F) v := by rw [deg, hlink_v_eq]; simp
        omega
      · exact hmid
    have hHv0 : deg H v = 0 := by
      by_contra hne0
      have hpos : 0 < deg H v := Nat.pos_of_ne_zero hne0
      have h2k : deg H v = 2 * k := hH_reg v hpos
      have heq_mid : deg H v = deg (midOf F par) v := by
        simp only [edgeComps, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and] at hH_comp
        obtain ⟨⟨z, rfl⟩, _⟩ := hH_comp
        rcases edgeComp_deg_eq_or_zero (midOf F par) z v with ⟨_, heq⟩ | ⟨_, h0⟩
        · exact heq
        · rw [h0] at hpos; exact False.elim (Nat.lt_irrefl 0 hpos)
      omega
    -- Let `W_v` be the `2k - 1` neighbors of `v` in `midOf F par`!
    let W_v : Finset (Fin n) := B.filter (fun w => s(v, w) ∈ midOf F par)
    have hWv_card : W_v.card = 2 * k - 1 := by
      rw [← hmid_v, deg]
      refine Finset.card_bij (fun w _ => s(v, w)) ?_ ?_ ?_
      · intro w hw; exact mem_inc_iff.2 ⟨(Finset.mem_filter.1 hw).2, Sym2.mem_mk_left _ _⟩
      · intro w₁ _ w₂ _ heq
        simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
        rcases heq with ⟨_, h⟩ | ⟨h1, h2⟩
        · exact h
        · exact h2.trans h1
      · intro e he
        rw [mem_inc_iff] at he
        obtain ⟨a, haA, b, hbB, rfl⟩ := hBip.2 e (Finset.mem_sdiff.1 he.1).1
        have hve := he.2; simp only [Sym2.mem_iff] at hve
        rcases hve with rfl | rfl
        · exact ⟨b, Finset.mem_filter.2 ⟨hbB, he.1⟩, rfl⟩
        · exact False.elim (Finset.disjoint_left.1 hBip.1 hv.1 hbB)
    -- Double-counting helper: if `Z ⊆ B` has `|Z| ≥ 2k - 1` and every `z ∈ Z` is a leaf of a valid `G`
    -- with `¬ InBad G par z`, then `freeCount G par ≥ k`!
    have hcount_free : ∀ (G : Fin n → Option (Fin n × Fin n)),
        (∀ x q, G x = some q → x ∈ A ∧ q.1 ∈ B ∧ q.2 ∈ B ∧ q.1 ≠ q.2 ∧
          s(x, q.1) ∈ E_btwn ∧ s(x, q.2) ∈ E_btwn) →
        ∀ Z : Finset (Fin n), 2 * k - 1 ≤ Z.card →
        (∀ z ∈ Z, (∃ x q, G x = some q ∧ (z = q.1 ∨ z = q.2)) ∧ ¬ InBad G par z) →
        k ≤ freeCount G par := by
      intro G hGin Z hZcard hZprop
      let FC := (xCenters G).filter (IsFreeCenter G par)
      have hZ_sub : Z ⊆ FC.biUnion (fun x => match G x with | some q => {q.1, q.2} | none => ∅) := by
        intro z hz
        obtain ⟨⟨x, q, hGx, hzslot⟩, hnotbad⟩ := hZprop z hz
        refine Finset.mem_biUnion.2 ⟨x, Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨(hGin x q hGx).1, by simp [hGx]⟩, ?_⟩, ?_⟩
        · dsimp only [IsFreeCenter]; rw [hGx]
          rcases hzslot with rfl | rfl <;> [exact Or.inl hnotbad; exact Or.inr hnotbad]
        · rw [hGx]; rcases hzslot with rfl | rfl <;> simp
      have hle : Z.card ≤ 2 * FC.card := by
        calc Z.card ≤ (FC.biUnion (fun x => match G x with | some q => {q.1, q.2} | none => ∅)).card :=
              Finset.card_le_card hZ_sub
          _ ≤ ∑ x ∈ FC, (match G x with | some q => ({q.1, q.2} : Finset (Fin n)) | none => ∅).card :=
              Finset.card_biUnion_le
          _ ≤ ∑ _x ∈ FC, 2 := by
              refine Finset.sum_le_sum fun x _ => ?_
              cases G x with
              | none => simp
              | some q => exact Finset.card_le_two
          _ = 2 * FC.card := by simp [Nat.mul_comm]
      change Z.card ≤ 2 * freeCount G par at hle
      omega
    -- Split into Case 1 (`∃ w ∈ W_v` not covered by `F`) vs Case 2 (all `w ∈ W_v` covered by `F`)!
    by_cases hCase1 : ∃ w ∈ W_v, deg (linkOf F) w = 0
    · obtain ⟨w, hw_Wv, hw_link0⟩ := hCase1
      have ⟨hwB, hvw_mid⟩ := Finset.mem_filter.1 hw_Wv
      have hvw_E : s(v, w) ∈ E_btwn := (Finset.mem_sdiff.1 hvw_mid).1
      have hw_not_leaf : ¬ ∃ x q, F x = some q ∧ (w = q.1 ∨ w = q.2) := by
        rintro ⟨x, q, hFx, hslot⟩
        have := (hlink_inc_leaf F hF_in hF_disj w hwB).1 ⟨x, q, hFx, hslot⟩ x q hFx hslot
        rw [deg, this, Finset.card_singleton] at hw_link0; omega
      have hw_ne_u' : w ≠ u' := fun h => by
        apply hw_not_leaf
        refine ⟨v, p, hFv, ?_⟩
        dsimp only [u'] at h; split_ifs at h <;> [exact Or.inr h; exact Or.inl h]
      have hw_ne_u : w ≠ u := fun h => by
        apply hw_not_leaf
        exact ⟨v, p, hFv, h ▸ hu_slot⟩
      -- Swap `F' := Function.update F v (some (w, u'))` (same `M`, same `par`)!
      let F' := Function.update F v (some (w, u'))
      have hF'_valid : IsValidTriple (F', M, par) := by
        refine ⟨?_, ?_, ?_, hM_sub, hM_deg, ?_, hPar_ok, hM_sig⟩
        · intro x hxA
          have hxv : x ≠ v := fun h => hxA (h ▸ hv.1)
          simp only [F', Function.update_of_ne hxv]; exact hF_out x hxA
        · intro x q hFx
          by_cases hxv : x = v
          · subst hxv; simp only [F', Function.update_self, Option.some.injEq] at hFx; subst hFx
            exact ⟨hv.1, hwB, hu'_B, hw_ne_u', hvw_E, hvu'_E⟩
          · simp only [F', Function.update_of_ne hxv] at hFx; exact hF_in x q hFx
        · intro x₁ x₂ q₁ q₂ hne h1 h2
          by_cases hx1 : x₁ = v
          · subst x₁
            have hx2 : x₂ ≠ v := hne.symm
            simp only [F', Function.update_self, Option.some.injEq] at h1
            simp only [F', Function.update_of_ne hx2] at h2; subst h1
            have hd := hF_disj v x₂ p q₂ hne hFv h2
            have hu'_disj : u' ≠ q₂.1 ∧ u' ≠ q₂.2 := by
              dsimp only [u']; split_ifs
              · exact ⟨hd.2.2.1, hd.2.2.2⟩
              · exact ⟨hd.1, hd.2.1⟩
            exact ⟨fun h => hw_not_leaf ⟨x₂, q₂, h2, Or.inl h⟩,
              fun h => hw_not_leaf ⟨x₂, q₂, h2, Or.inr h⟩, hu'_disj.1, hu'_disj.2⟩
          · by_cases hx2 : x₂ = v
            · subst x₂
              simp only [F', Function.update_of_ne hx1] at h1
              simp only [F', Function.update_self, Option.some.injEq] at h2; subst h2
              have hd := hF_disj x₁ v q₁ p hne h1 hFv
              have hu'_disj : q₁.1 ≠ u' ∧ q₁.2 ≠ u' := by
                dsimp only [u']; split_ifs
                · exact ⟨hd.2.1, hd.2.2.2⟩
                · exact ⟨hd.1, hd.2.2.1⟩
              exact ⟨fun h => hw_not_leaf ⟨x₁, q₁, h1, Or.inl h.symm⟩, hu'_disj.1,
                fun h => hw_not_leaf ⟨x₁, q₁, h1, Or.inr h.symm⟩, hu'_disj.2⟩
            · simp only [F', Function.update_of_ne hx1, Function.update_of_ne hx2] at h1 h2
              exact hF_disj x₁ x₂ q₁ q₂ hne h1 h2
        · intro x hxA hd
          by_cases hxv : x = v
          · subst hxv; left; simp [F']
          · simpa [F', Function.update_of_ne hxv] using hCov x hxA hd
      have hxc_eq : xCenters F' = xCenters F := by
        ext x; simp only [xCenters, Finset.mem_filter]
        by_cases hxv : x = v
        · subst hxv; simp [F', hFv]
        · simp [F', Function.update_of_ne hxv]
      -- Compute `linkOf F'` and `midOf F' par`!
      have hlink_F' : linkOf F' = insert s(v, w) ((linkOf F).erase s(v, u)) := by
        have hsvu_ne_vw : s(v, u) ≠ s(v, w) := by
          intro hEq; simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at hEq
          rcases hEq with ⟨_, h⟩ | ⟨h1, _⟩
          · exact hw_ne_u h.symm
          · exact Finset.disjoint_left.1 hBip.1 hv.1 (h1 ▸ hwB)
        have hsvu_not_other : ∀ x ∈ xCenters F, x ≠ v →
            s(v, u) ∉ (match F x with | some (u₁, u₂) => ({s(x, u₁), s(x, u₂)} : Finset (Sym2 (Fin n))) | none => ∅) := by
          intro x hx hxv hm
          cases hFx : F x with
          | none => simp [hFx] at hm
          | some q =>
            simp only [hFx, Finset.mem_insert, Finset.mem_singleton] at hm
            have hx_in := hF_in x q hFx
            rcases hm with hEq | hEq <;>
            simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at hEq <;>
            rcases hEq with ⟨h1, _⟩ | ⟨h1, _⟩
            · exact hxv h1.symm
            · exact Finset.disjoint_left.1 hBip.1 hv.1 (h1 ▸ hx_in.2.1)
            · exact hxv h1.symm
            · exact Finset.disjoint_left.1 hBip.1 hv.1 (h1 ▸ hx_in.2.2.1)
        ext e
        simp only [linkOf, hxc_eq, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro ⟨x, hx, hex⟩
          by_cases hxv : x = v
          · subst x
            simp only [F', Function.update_self, Finset.mem_insert, Finset.mem_singleton] at hex
            rcases hex with rfl | rfl
            · exact Or.inl rfl
            · right
              refine ⟨?_, v, hvc, ?_⟩
              · intro hEq; simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at hEq
                rcases hEq with ⟨_, h⟩ | ⟨h1, _⟩
                · exact hu_ne_u' h.symm
                · exact Finset.disjoint_left.1 hBip.1 hv.1 (h1 ▸ huB)
              · rw [hFv]; dsimp only [u']; split_ifs <;> simp
          · simp only [F', Function.update_of_ne hxv] at hex
            right
            refine ⟨fun hEq => hsvu_not_other x hx hxv (hEq ▸ hex), x, hx, hex⟩
        · rintro (rfl | ⟨hne, x, hx, hex⟩)
          · exact ⟨v, hvc, by simp [F']⟩
          · by_cases hxv : x = v
            · subst x
              refine ⟨v, hvc, ?_⟩
              rw [hFv] at hex; simp only [Finset.mem_insert, Finset.mem_singleton] at hex
              simp only [F', Function.update_self, Finset.mem_insert, Finset.mem_singleton]
              rcases hex with rfl | rfl
              · right; dsimp only [u']; split_ifs with h1
                · exact False.elim (hne (by rw [h1]))
                · rfl
              · right; dsimp only [u']; split_ifs with h1
                · rfl
                · rcases hu_slot with h | h
                  · exact False.elim (h1 h)
                  · exact False.elim (hne (by rw [h]))
            · exact ⟨x, hx, by simp [F', Function.update_of_ne hxv, hex]⟩
      have hmid_F' : midOf F' par = insert s(v, u) ((midOf F par).erase s(v, w)) := by
        have hsvu_not_sig : s(v, u) ∉ sigOf par := by
          intro hm; have : 0 < deg (sigOf par) v := Finset.card_pos.2 ⟨s(v, u), mem_inc_iff.2 ⟨hm, Sym2.mem_mk_left _ _⟩⟩
          have := hsig_not_center v hvc; omega
        have hsvu_in_link : s(v, u) ∈ linkOf F := (mem_inc_iff.1 (by rw [hlink_v_eq]; exact Finset.mem_insert_self _ _)).1
        have hsvw_not_link : s(v, w) ∉ linkOf F := fun hm =>
          (Finset.mem_sdiff.1 hvw_mid).2 (Finset.mem_union_right _ hm)
        ext e
        simp only [midOf, hlink_F', Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro ⟨heE, hnot⟩
          push Not at hnot
          by_cases h1 : e = s(v, u)
          · exact Or.inl h1
          · right
            refine ⟨hnot.2.1, heE, ?_⟩
            rintro (hs | hl)
            · exact hnot.1 hs
            · exact hnot.2.2 h1 hl
        · rintro (rfl | ⟨hne_vw, heE, hnot⟩)
          · refine ⟨hvu_E, ?_⟩
            rintro (hs | hEq | ⟨hne, _⟩)
            · exact hsvu_not_sig hs
            · exact hsvw_not_link (hEq ▸ hsvu_in_link)
            · exact hne rfl
          · refine ⟨heE, ?_⟩
            rintro (hs | rfl | ⟨_, hl⟩)
            · exact hnot (Or.inl hs)
            · exact hne_vw rfl
            · exact hnot (Or.inr hl)
      -- Since `deg H v = 0`, `s(v, w) ∉ H`, so `H ⊆ midOf F' par` AND `s(v, u) ∈ midOf F' par`!
      have hH_sub' : H ⊆ midOf F' par := by
        intro e he
        rw [hmid_F']
        refine Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨?_, hH_sub he⟩)
        intro hEq
        have : 0 < deg H v := Finset.card_pos.2 ⟨s(v, w), mem_inc_iff.2 ⟨hEq ▸ he, Sym2.mem_mk_left _ _⟩⟩
        omega
      -- And `deg (midOf F' par) u = 2 * k + 1 ≠ 2 * k`!
      have hdeg_u' : deg (midOf F' par) u = 2 * k + 1 := by
        have hinc_u' : inc (midOf F' par) u = insert s(v, u) (inc (midOf F par) u) := by
          rw [hmid_F']
          ext e; simp only [mem_inc_iff, Finset.mem_insert, Finset.mem_erase]
          constructor
          · rintro ⟨rfl | ⟨_, hm⟩, hue⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨hm, hue⟩
          · rintro (rfl | ⟨hm, hue⟩)
            · exact ⟨Or.inl rfl, Sym2.mem_mk_right _ _⟩
            · refine ⟨Or.inr ⟨?_, hm⟩, hue⟩
              intro hEq; rw [hEq, Sym2.mem_iff] at hue
              rcases hue with rfl | rfl
              · exact Finset.disjoint_left.1 hBip.1 hv.1 huB
              · exact hw_ne_u rfl
        have hnot_svu : s(v, u) ∉ inc (midOf F par) u := fun hm =>
          (Finset.mem_sdiff.1 (mem_inc_iff.1 hm).1).2
            (Finset.mem_union_right _ (mem_inc_iff.1 (by rw [hlink_v_eq]; exact Finset.mem_insert_self _ _)).1)
        have hmid_u : deg (midOf F par) u = 2 * k := by
          have h2k : deg H u = 2 * k := hH_reg u hu_pos
          simp only [edgeComps, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and] at hH_comp
          obtain ⟨⟨z, rfl⟩, _⟩ := hH_comp
          rcases edgeComp_deg_eq_or_zero (midOf F par) z u with ⟨_, heq⟩ | ⟨_, h0⟩
          · rw [← heq, h2k]
          · rw [h0] at hu_pos; exact False.elim (Nat.lt_irrefl 0 hu_pos)
        rw [deg, hinc_u', Finset.card_insert_of_notMem hnot_svu, ← deg, hmid_u]
      -- Let `Z := (B.filter (fun z => 0 < deg H z)).erase u`. Check `|Z| ≥ 2k - 1`, every `z ∈ Z`
      -- is a leaf of `F'` AND `¬ InBad F' par z`!
      let Z : Finset (Fin n) := (B.filter (fun z => 0 < deg H z)).erase u
      have hZ_card : 2 * k - 1 ≤ Z.card := by
        have ha₀_pos : 0 < deg H a₀ := Finset.card_pos.2 ⟨s(a₀, u), mem_inc_iff.2 ⟨he₀, Sym2.mem_mk_left _ _⟩⟩
        have ha₀_2k : deg H a₀ = 2 * k := hH_reg a₀ ha₀_pos
        have hnbr_sub : B.filter (fun z => s(a₀, z) ∈ H) ⊆ B.filter (fun z => 0 < deg H z) := by
          intro z hz
          have ⟨hzB, hza⟩ := Finset.mem_filter.1 hz
          exact Finset.mem_filter.2 ⟨hzB, Finset.card_pos.2 ⟨s(a₀, z), mem_inc_iff.2 ⟨hza, Sym2.mem_mk_right _ _⟩⟩⟩
        have hnbr_card : (B.filter (fun z => s(a₀, z) ∈ H)).card = 2 * k := by
          rw [← ha₀_2k, deg]
          refine Finset.card_bij (fun z _ => s(a₀, z)) ?_ ?_ ?_
          · intro z hz; exact mem_inc_iff.2 ⟨(Finset.mem_filter.1 hz).2, Sym2.mem_mk_left _ _⟩
          · intro z₁ _ z₂ _ heq
            simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
            rcases heq with ⟨_, h⟩ | ⟨h1, h2⟩
            · exact h
            · exact h2.trans h1
          · intro e he
            rw [mem_inc_iff] at he
            obtain ⟨a, haA, b, hbB, rfl⟩ := hBip.2 e (Finset.mem_sdiff.1 (hH_sub he.1)).1
            have hae := he.2; simp only [Sym2.mem_iff] at hae
            rcases hae with rfl | rfl
            · exact ⟨b, Finset.mem_filter.2 ⟨hbB, he.1⟩, rfl⟩
            · exact False.elim (Finset.disjoint_left.1 hBip.1 ha₀A hbB)
        have hge2k : 2 * k ≤ (B.filter (fun z => 0 < deg H z)).card := by
          rw [← hnbr_card]; exact Finset.card_le_card hnbr_sub
        have hu_mem : u ∈ B.filter (fun z => 0 < deg H z) := Finset.mem_filter.2 ⟨huB, hu_pos⟩
        dsimp only [Z]
        rw [Finset.card_erase_of_mem hu_mem]; omega
      have hZ_prop : ∀ z ∈ Z, (∃ x q, F' x = some q ∧ (z = q.1 ∨ z = q.2)) ∧ ¬ InBad F' par z := by
        intro z hz
        have ⟨hzu, hzF⟩ := Finset.mem_erase.1 hz
        have ⟨hzB, hz_pos⟩ := Finset.mem_filter.1 hzF
        constructor
        · have hz_link1 : deg (linkOf F) z = 1 := hH_cov z hzB hz_pos
          have hz_leaf : ∃ x q, F x = some q ∧ (z = q.1 ∨ z = q.2) := by
            by_contra hno
            have := (hlink_inc_leaf F hF_in hF_disj z hzB).2 hno
            rw [deg, this, Finset.card_empty] at hz_link1; omega
          obtain ⟨x, q, hFx, hzslot⟩ := hz_leaf
          by_cases hxv : x = v
          · subst x
            rw [hFv] at hFx; injection hFx with hqp; subst hqp
            have hzu' : z = u' := by
              dsimp only [u']; split_ifs with h1
              · rcases hzslot with rfl | rfl
                · exact False.elim (hzu h1.symm)
                · rfl
              · rcases hzslot with rfl | rfl
                · rfl
                · rcases hu_slot with h | h
                  · exact False.elim (h1 h)
                  · exact False.elim (hzu h.symm)
            exact ⟨v, (w, u'), by simp [F'], Or.inr hzu'⟩
          · exact ⟨x, q, by simp [F', Function.update_of_ne hxv, hFx], hzslot⟩
        · rintro ⟨C, ⟨hC_comp, hC_reg, _⟩, hzC_pos⟩
          -- `z` and `u` are reachable in `H ⊆ midOf F' par`, hence in `C`, so `deg C u = deg (midOf F' par) u = 2k + 1`!
          have hzu_H : (toGraph H).Reachable z u := by
            simp only [edgeComps, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and] at hH_comp
            obtain ⟨⟨r, rfl⟩, _⟩ := hH_comp
            exact edgeComp_connected (midOf F par) r z u hz_pos hu_pos
          have hzu_mid' : (toGraph (midOf F' par)).Reachable z u := by
            obtain ⟨walk⟩ := hzu_H
            have lift : ∀ {a b}, (toGraph H).Walk a b → (toGraph (midOf F' par)).Reachable a b := by
              intro a b q; induction q with
              | nil => exact Reachable.refl _
              | @cons x y t hxy _ ih =>
                exact (SimpleGraph.Adj.reachable (G := toGraph (midOf F' par)) ⟨hxy.1, hH_sub' hxy.2⟩).trans ih
            exact lift walk
          have hC_eq_u : C = edgeComp (midOf F' par) u := by
            simp only [edgeComps, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and] at hC_comp
            obtain ⟨⟨r, rfl⟩, _⟩ := hC_comp
            obtain ⟨e, he⟩ := Finset.card_pos.1 hzC_pos
            have hrz : (toGraph (midOf F' par)).Reachable r z :=
              (mem_edgeComp_iff.1 (mem_inc_iff.1 he).1).2 z (mem_inc_iff.1 he).2
            exact edgeComp_eq_of_reachable (hrz.trans hzu_mid')
          have hCu : deg C u = 2 * k + 1 := by
            rw [hC_eq_u]
            rcases edgeComp_deg_eq_or_zero (midOf F' par) u u with ⟨_, heq⟩ | ⟨hnot, _⟩
            · rw [heq, hdeg_u']
            · exact False.elim (hnot (Reachable.refl u))
          have := hC_reg u (by omega)
          omega
      have hk_le' : k ≤ freeCount F' par := hcount_free F' hF'_valid.2.1 Z hZ_card hZ_prop
      have hle_opt := hmax_free F' M par hF'_valid (by rw [hxc_eq])
      omega
    · -- Case 2: EVERY `w ∈ W_v` has `deg (linkOf F) w = 1` AND lies in `v`'s non-bad component!
      push Not at hCase1
      refine hcount_free F hF_in W_v (by omega) fun w hw => ?_
      have ⟨hwB, hvw_mid⟩ := Finset.mem_filter.1 hw
      have hw_link_pos : 0 < deg (linkOf F) w := Nat.pos_of_ne_zero (hCase1 w hw)
      have hw_leaf : ∃ x q, F x = some q ∧ (w = q.1 ∨ w = q.2) := by
        by_contra hno
        have := (hlink_inc_leaf F hF_in hF_disj w hwB).2 hno
        rw [deg, this, Finset.card_empty] at hw_link_pos; omega
      refine ⟨hw_leaf, ?_⟩
      rintro ⟨C, ⟨hC_comp, hC_reg, _⟩, hwC_pos⟩
      have hvw_reach : (toGraph (midOf F par)).Reachable w v := by
        have hne : w ≠ v := fun h => Finset.disjoint_left.1 hBip.1 hv.1 (h ▸ hwB)
        exact SimpleGraph.Adj.reachable (G := toGraph (midOf F par)) ⟨hne, by rwa [Sym2.eq_swap]⟩
      have hC_eq_v : C = edgeComp (midOf F par) v := by
        simp only [edgeComps, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and] at hC_comp
        obtain ⟨⟨r, rfl⟩, _⟩ := hC_comp
        obtain ⟨e, he⟩ := Finset.card_pos.1 hwC_pos
        have hrw : (toGraph (midOf F par)).Reachable r w :=
          (mem_edgeComp_iff.1 (mem_inc_iff.1 he).1).2 w (mem_inc_iff.1 he).2
        exact edgeComp_eq_of_reachable (hrw.trans hvw_reach)
      have hCv : deg C v = 2 * k - 1 := by
        rw [hC_eq_v]
        rcases edgeComp_deg_eq_or_zero (midOf F par) v v with ⟨_, heq⟩ | ⟨hnot, _⟩
        · rw [heq, hmid_v]
        · exact False.elim (hnot (Reachable.refl v))
      have := hC_reg v (by omega)
      omega
  -- Construct `gLink` on `[1, linkOf F.card]` (`Lemma bad`)!
  let freeCenters : Finset (Fin n) := (xCenters F).filter (IsFreeCenter F par)
  let nonFreeCenters : Finset (Fin n) := (xCenters F).filter (fun v => ¬ IsFreeCenter F par v)
  let centers : List (Fin n) := freeCenters.toList ++ nonFreeCenters.toList
  have hcenters_nodup : centers.Nodup := by
    rw [List.nodup_append]
    refine ⟨freeCenters.nodup_toList, nonFreeCenters.nodup_toList, fun a ha b hb hEq => ?_⟩
    subst hEq
    rw [Finset.mem_toList] at ha hb
    exact (Finset.mem_filter.1 hb).2 (Finset.mem_filter.1 ha).2
  have hcenters_mem : ∀ v, v ∈ centers ↔ v ∈ xCenters F := by
    intro v
    simp only [centers, List.mem_append, Finset.mem_toList, freeCenters, nonFreeCenters, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h; by_cases hf : IsFreeCenter F par v <;> [exact Or.inl ⟨h, hf⟩; exact Or.inr ⟨h, hf⟩]
  have hcenters_len : centers.length = (xCenters F).card := by
    have htf : centers.toFinset = xCenters F := by ext v; simp [hcenters_mem]
    rw [← htf, List.toFinset_card_of_nodup hcenters_nodup]
  let m : ℕ := centers.length
  -- Orient each center `v`'s pair `(u₁, u₂)` so that if `IsFreeCenter F par v`, then `.2` is NOT in a bad component!
  let orientPair : Fin n → Fin n × Fin n := fun v =>
    match F v with
    | some (u₁, u₂) => if IsFreeCenter F par v ∧ ¬ InBad F par u₁ then (u₂, u₁) else (u₁, u₂)
    | none => (v, v)
  have horient_spec : ∀ v ∈ xCenters F,
      let (u₁, u₂) := orientPair v
      u₁ ∈ B ∧ u₂ ∈ B ∧ u₁ ≠ u₂ ∧
      inc (linkOf F) v = {s(v, u₁), s(v, u₂)} ∧
      (IsFreeCenter F par v → ¬ InBad F par u₂) := by
    intro v hv
    have hvA : v ∈ A := (Finset.mem_filter.1 hv).1
    have hsome : (F v).isSome := (Finset.mem_filter.1 hv).2
    cases hFv : F v with
    | none => simp [hFv] at hsome
    | some p =>
      have hvp := hF_in v p hFv
      have hinc := (hlink_inc_center F hF_out hF_in v hvA).2 p hFv
      dsimp only [orientPair]
      rw [hFv]
      dsimp only
      split_ifs with hcond
      · refine ⟨hvp.2.2.1, hvp.2.1, hvp.2.2.2.1.symm, ?_, fun _ => hcond.2⟩
        rw [hinc, Finset.pair_comm]
      · refine ⟨hvp.2.1, hvp.2.2.1, hvp.2.2.2.1, hinc, fun hfr => ?_⟩
        dsimp only [IsFreeCenter] at hfr; rw [hFv] at hfr
        rcases hfr with h1 | h2
        · exact False.elim (hcond ⟨by dsimp only [IsFreeCenter]; rw [hFv]; exact Or.inl h1, h1⟩)
        · exact h2
  -- Compute `(linkOf F).card = 2 * m`!
  have hlink_card : (linkOf F).card = 2 * m := by
    dsimp only [m]; rw [hcenters_len]
    have hdisj_bi : (xCenters F : Set (Fin n)).PairwiseDisjoint (fun v =>
        match F v with | some (u₁, u₂) => ({s(v, u₁), s(v, u₂)} : Finset (Sym2 (Fin n))) | none => ∅) := by
      intro v₁ hv₁ v₂ hv₂ hne
      rw [Finset.mem_coe] at hv₁ hv₂
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro e h1 h2
      cases hF1 : F v₁ with
      | none => simp [hF1] at h1
      | some p₁ =>
        cases hF2 : F v₂ with
        | none => simp [hF2] at h2
        | some p₂ =>
          simp only [hF1, Finset.mem_insert, Finset.mem_singleton] at h1
          simp only [hF2, Finset.mem_insert, Finset.mem_singleton] at h2
          have h1in := hF_in v₁ p₁ hF1; have h2in := hF_in v₂ p₂ hF2
          rcases h1 with rfl | rfl <;> rcases h2 with hEq | hEq <;>
          simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at hEq <;>
          rcases hEq with ⟨h, _⟩ | ⟨h, _⟩
          · exact hne h
          · exact Finset.disjoint_left.1 hBip.1 h1in.1 (h ▸ h2in.2.1)
          · exact hne h
          · exact Finset.disjoint_left.1 hBip.1 h1in.1 (h ▸ h2in.2.2.1)
          · exact hne h
          · exact Finset.disjoint_left.1 hBip.1 h1in.1 (h ▸ h2in.2.1)
          · exact hne h
          · exact Finset.disjoint_left.1 hBip.1 h1in.1 (h ▸ h2in.2.2.1)
    dsimp only [linkOf]
    rw [Finset.card_biUnion hdisj_bi]
    calc ∑ v ∈ xCenters F, (match F v with | some (u₁, u₂) => ({s(v, u₁), s(v, u₂)} : Finset (Sym2 (Fin n))) | none => ∅).card
        = ∑ _v ∈ xCenters F, 2 := Finset.sum_congr rfl fun v hv => by
            have hs := (Finset.mem_filter.1 hv).2
            cases hFv : F v with
            | none => simp [hFv] at hs
            | some p =>
              have hvp := hF_in v p hFv
              have hne : s(v, p.1) ≠ s(v, p.2) := by
                intro hEq; simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at hEq
                rcases hEq with ⟨_, h⟩ | ⟨h, _⟩
                · exact hvp.2.2.2.1 h
                · exact Finset.disjoint_left.1 hBip.1 hvp.1 (h ▸ hvp.2.2.1)
              simp [Finset.card_pair hne]
      _ = 2 * (xCenters F).card := by simp [Nat.mul_comm]
  -- Define `gLink` on `linkOf F`: for `j : Fin m` with `v = centers[j]`,
  -- `s(v, (orientPair v).1) ↦ j + 1`, `s(v, (orientPair v).2) ↦ 2 * m - j`!
  let edgeOfIdx : Fin m → Bool → Sym2 (Fin n) := fun j hi =>
    let v := centers[j.1]'j.2
    if hi then s(v, (orientPair v).2) else s(v, (orientPair v).1)
  have hedgeOfIdx_inj : ∀ j₁ j₂ hi₁ hi₂, edgeOfIdx j₁ hi₁ = edgeOfIdx j₂ hi₂ → j₁ = j₂ ∧ hi₁ = hi₂ := by
    intro j₁ j₂ hi₁ hi₂ hEq
    let v₁ := centers[j₁.1]'j₁.2
    let v₂ := centers[j₂.1]'j₂.2
    have hv1c : v₁ ∈ xCenters F := (hcenters_mem v₁).1 (List.getElem_mem _)
    have hv2c : v₂ ∈ xCenters F := (hcenters_mem v₂).1 (List.getElem_mem _)
    have hv1A : v₁ ∈ A := (Finset.mem_filter.1 hv1c).1
    have hv2A : v₂ ∈ A := (Finset.mem_filter.1 hv2c).1
    have ho1 := horient_spec v₁ hv1c
    have ho2 := horient_spec v₂ hv2c
    dsimp only [v₁, v₂] at hv1A ho1 ho2
    have hv_eq : v₁ = v₂ := by
      dsimp only [edgeOfIdx] at hEq
      cases hi₁ <;> cases hi₂ <;> simp only [Bool.false_eq_true, ↓reduceIte] at hEq <;>
      simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at hEq <;>
      rcases hEq with ⟨h, _⟩ | ⟨h, _⟩
      · exact h
      · exact False.elim (Finset.disjoint_left.1 hBip.1 hv1A (h.symm ▸ ho2.1))
      · exact h
      · exact False.elim (Finset.disjoint_left.1 hBip.1 hv1A (h.symm ▸ ho2.2.1))
      · exact h
      · exact False.elim (Finset.disjoint_left.1 hBip.1 hv1A (h.symm ▸ ho2.1))
      · exact h
      · exact False.elim (Finset.disjoint_left.1 hBip.1 hv1A (h.symm ▸ ho2.2.1))
    have hj_eq : j₁ = j₂ := Fin.ext (by
      have hidx := (List.nodup_iff_injective_getElem.1 hcenters_nodup)
        (a₁ := ⟨j₁.1, j₁.2⟩) (a₂ := ⟨j₂.1, j₂.2⟩) hv_eq
      exact congrArg Fin.val hidx)
    subst hj_eq
    refine ⟨rfl, ?_⟩
    cases hi₁ <;> cases hi₂
    · rfl
    · exfalso; dsimp only [edgeOfIdx] at hEq; simp only [Bool.false_eq_true, ↓reduceIte] at hEq
      simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at hEq
      rcases hEq with ⟨_, h⟩ | ⟨h, _⟩
      · exact ho1.2.2.1 h
      · exact Finset.disjoint_left.1 hBip.1 hv1A (h.symm ▸ ho1.2.1)
    · exfalso; dsimp only [edgeOfIdx] at hEq; simp only [Bool.false_eq_true, ↓reduceIte] at hEq
      simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at hEq
      rcases hEq with ⟨_, h⟩ | ⟨h, _⟩
      · exact ho1.2.2.1 h.symm
      · exact Finset.disjoint_left.1 hBip.1 hv1A (h.symm ▸ ho1.1)
    · rfl
  have hedgeOfIdx_mem : ∀ e, e ∈ linkOf F ↔ ∃ j : Fin m, ∃ hi : Bool, e = edgeOfIdx j hi := by
    intro e
    constructor
    · intro he
      obtain ⟨v, hv, hev⟩ := Finset.mem_biUnion.1 he
      have hv_mem : v ∈ centers := (hcenters_mem v).2 hv
      obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hv_mem
      have hinc_v : e ∈ inc (linkOf F) v := by
        refine mem_inc_iff.2 ⟨he, ?_⟩
        cases hFv : F v with
        | none => simp [hFv] at hev
        | some p =>
          simp only [hFv, Finset.mem_insert, Finset.mem_singleton] at hev
          rcases hev with rfl | rfl <;> exact Sym2.mem_mk_left _ _
      rw [(horient_spec v hv).2.2.2.1, Finset.mem_insert, Finset.mem_singleton] at hinc_v
      rcases hinc_v with rfl | rfl
      · exact ⟨⟨idx, hidx⟩, false, by dsimp only [edgeOfIdx]; rw [hget]; rfl⟩
      · exact ⟨⟨idx, hidx⟩, true, by dsimp only [edgeOfIdx]; rw [hget]; rfl⟩
    · rintro ⟨j, hi, rfl⟩
      let v := centers[j.1]'j.2
      have hvc : v ∈ xCenters F := (hcenters_mem v).1 (List.getElem_mem _)
      have hmem_inc : edgeOfIdx j hi ∈ inc (linkOf F) v := by
        rw [(horient_spec v hvc).2.2.2.1]
        cases hi <;> simp only [edgeOfIdx, v, Bool.false_eq_true, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] <;> tauto
      exact (mem_inc_iff.1 hmem_inc).1
  let gLink : Sym2 (Fin n) → ℕ := fun e =>
    if h : ∃ p : Fin m × Bool, e = edgeOfIdx p.1 p.2 then
      if h.choose.2 then 2 * m - h.choose.1.1 else h.choose.1.1 + 1
    else 0
  have hgLink_eval : ∀ (j : Fin m) (hi : Bool),
      gLink (edgeOfIdx j hi) = if hi then 2 * m - j.1 else j.1 + 1 := by
    intro j hi
    have hex : ∃ p : Fin m × Bool, edgeOfIdx j hi = edgeOfIdx p.1 p.2 := ⟨(j, hi), rfl⟩
    dsimp only [gLink]
    rw [dif_pos hex]
    have ⟨h1, h2⟩ := hedgeOfIdx_inj j hex.choose.1 hi hex.choose.2 hex.choose_spec
    rw [← h1, ← h2]
  have hgLink_int : IsIntervalLabeling (linkOf F) 0 gLink := by
    refine ⟨fun e he => ?_, fun e₁ he₁ e₂ he₂ hEq => ?_⟩
    · obtain ⟨j, hi, rfl⟩ := (hedgeOfIdx_mem e).1 he
      rw [hgLink_eval, hlink_card]
      cases hi <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
    · obtain ⟨j₁, hi₁, rfl⟩ := (hedgeOfIdx_mem e₁).1 he₁
      obtain ⟨j₂, hi₂, rfl⟩ := (hedgeOfIdx_mem e₂).1 he₂
      rw [hgLink_eval, hgLink_eval] at hEq
      cases hi₁ <;> cases hi₂ <;> simp only [Bool.false_eq_true, ↓reduceIte] at hEq
      · have : j₁ = j₂ := Fin.ext (by omega); rw [this]
      · omega
      · omega
      · have : j₁ = j₂ := Fin.ext (by omega); rw [this]
  -- Assemble all conclusions!
  refine ⟨par, midOf F par, linkOf F, gLink, hPar_ok, hdisj_mid_link, hdisj_mid_sig, hdisj_link_sig,
    hbtwn_part, hgLink_int, ?_, hdegB_cases, ?_⟩
  · intro v hvA
    rcases hdegA_cases v hvA with ⟨h0, hle⟩ | ⟨h2, hmid⟩
    · exact Or.inl ⟨h0, hle⟩
    · right
      refine ⟨h2, hmid, ?_⟩
      have hvc : v ∈ xCenters F := by
        refine Finset.mem_filter.2 ⟨hvA, ?_⟩
        cases hFv : F v with
        | none =>
          have := (hlink_inc_center F hF_out hF_in v hvA).1 hFv
          rw [deg, this, Finset.card_empty] at h2; omega
        | some _ => simp
      obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem ((hcenters_mem v).2 hvc)
      let j : Fin m := ⟨idx, hidx⟩
      have ho := horient_spec v hvc
      have he0 : edgeOfIdx j false = s(v, (orientPair v).1) := by simp [edgeOfIdx, j, hget]
      have he1 : edgeOfIdx j true = s(v, (orientPair v).2) := by simp [edgeOfIdx, j, hget]
      have hne : s(v, (orientPair v).1) ≠ s(v, (orientPair v).2) := by
        intro hEq; rw [← he0, ← he1] at hEq
        exact Bool.false_ne_true (hedgeOfIdx_inj j j false true hEq).2
      rw [sumOf, ho.2.2.2.1, Finset.sum_pair hne, ← he0, ← he1, hgLink_eval, hgLink_eval, hlink_card]
      simp only [Bool.false_eq_true, ↓reduceIte]
      omega
  · intro C hC hCreg hCcov
    have hCbad : IsBadComp F par C := ⟨hC, hCreg, hCcov⟩
    have hfk : k ≤ freeCount F par := hclm23 ⟨C, hCbad⟩
    have hkm : k ≤ m := by
      have : freeCenters.card ≤ (xCenters F).card := Finset.card_le_card (Finset.filter_subset _ _)
      dsimp only [m]; rw [hcenters_len]; exact le_trans hfk this
    refine ⟨by rw [hlink_card]; omega, fun u huB hu_pos => ?_⟩
    have hu_in_bad : InBad F par u := ⟨C, hCbad, hu_pos⟩
    have hu_link1 : deg (linkOf F) u = 1 := hCcov u huB hu_pos
    obtain ⟨e, he_inc⟩ := Finset.card_pos.1 (by omega : 0 < deg (linkOf F) u)
    have hinc_sing : inc (linkOf F) u = {e} :=
      Finset.card_eq_one.1 hu_link1 |>.elim fun e' he' => by
        have hmem : e ∈ ({e'} : Finset (Sym2 (Fin n))) := he' ▸ he_inc
        rw [Finset.mem_singleton] at hmem; rwa [hmem]
    rw [sumOf, hinc_sing, Finset.sum_singleton]
    obtain ⟨j, hi, rfl⟩ := (hedgeOfIdx_mem e).1 (mem_inc_iff.1 he_inc).1
    rw [hgLink_eval, hlink_card]
    by_cases hjk : j.1 < k
    · -- Since `j < k ≤ freeCenters.card`, `centers[j]` is a FREE center, so `hi = false`!
      have hj_free_len : j.1 < freeCenters.toList.length := by
        rw [Finset.length_toList]; exact lt_of_lt_of_le hjk hfk
      have hv_free : IsFreeCenter F par (centers[j.1]'j.2) := by
        have hget : centers[j.1]'j.2 = freeCenters.toList[j.1]'hj_free_len :=
          List.getElem_append_left hj_free_len
        have hmem : centers[j.1]'j.2 ∈ freeCenters := by
          rw [hget, ← Finset.mem_toList]; exact List.getElem_mem _
        exact (Finset.mem_filter.1 hmem).2
      have hvc : centers[j.1]'j.2 ∈ xCenters F := (hcenters_mem _).1 (List.getElem_mem _)
      have hnot_bad2 : ¬ InBad F par (orientPair (centers[j.1]'j.2)).2 :=
        (horient_spec _ hvc).2.2.2.2 hv_free
      have hhi_false : hi = false := by
        cases hi with
        | false => rfl
        | true =>
          exfalso
          have hu_in := (mem_inc_iff.1 he_inc).2
          simp only [edgeOfIdx, ↓reduceIte, Sym2.mem_iff] at hu_in
          rcases hu_in with rfl | rfl
          · exact Finset.disjoint_left.1 hBip.1 (Finset.mem_filter.1 hvc).1 huB
          · exact hnot_bad2 hu_in_bad
      rw [hhi_false]; simp only [Bool.false_eq_true, ↓reduceIte]; omega
    · cases hi <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega

/-- Every connected `(2k + 2)`-regular graph (`k ≥ 1`) on `Fin n` is antimagic. -/
theorem antimagic_of_even_regular {n k : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hConn : G.Connected) (hReg : G.IsRegularOfDegree (2 * k + 2)) (hk : 1 ≤ k) :
    Antimagic G := by
  classical
  let B := mkBFSDecomp G hConn hReg (by omega)
  have hbtwn_degA : ∀ i, 2 ≤ i → i ≤ B.depth → ∀ v ∈ B.layer (i - 1),
      deg (B.betweenEdges i) v ≤ 2 * k + 1 := by
    intro i hi hile v hv
    have hv_ne : v ≠ B.root := by
      intro hEq
      have hlv : B.level v = i - 1 := (Finset.mem_filter.1 hv).2
      rw [(B.level_zero_iff v).2 hEq] at hlv; omega
    obtain ⟨w, hvw, hlw⟩ := B.exists_parent v hv_ne
    have hpar_mem : s(v, w) ∈ inc G.edgeFinset v :=
      mem_inc_iff.2 ⟨(G.mem_edgeFinset).2 hvw, Sym2.mem_mk_left _ _⟩
    have hpar_not : s(v, w) ∉ inc (B.betweenEdges i) v := by
      intro hm
      obtain ⟨a, ha, b, hb, heq⟩ := (B.betweenEdges_bipartite (by omega : 1 ≤ i)).2 _ (mem_inc_iff.1 hm).1
      simp only [BFSDecomp.layer, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      have hlv : B.level v = i - 1 := (Finset.mem_filter.1 hv).2
      simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    have hsub : inc (B.betweenEdges i) v ⊆ (inc G.edgeFinset v).erase s(v, w) := by
      intro e he
      refine Finset.mem_erase.2 ⟨fun hEq => hpar_not (hEq ▸ he), ?_⟩
      rw [mem_inc_iff] at he ⊢; exact ⟨(Finset.mem_filter.1 he.1).1, he.2⟩
    have hcard_v : (inc G.edgeFinset v).card = 2 * k + 2 := by
      rw [inc_edgeFinset_eq, G.card_incidenceFinset_eq_degree, hReg]
    calc deg (B.betweenEdges i) v
        ≤ ((inc G.edgeFinset v).erase s(v, w)).card := Finset.card_le_card hsub
      _ = 2 * k + 1 := by rw [Finset.card_erase_of_mem hpar_mem, hcard_v]; omega
  have hbtwn_degB : ∀ i, 2 ≤ i → i ≤ B.depth → ∀ u ∈ B.layer i,
      deg (B.betweenEdges i) u ≤ 2 * k + 2 := by
    intro i _ _ u _
    have hsub : inc (B.betweenEdges i) u ⊆ inc G.edgeFinset u :=
      Finset.filter_subset_filter _ (Finset.filter_subset _ _)
    calc deg (B.betweenEdges i) u
        ≤ (inc G.edgeFinset u).card := Finset.card_le_card hsub
      _ = 2 * k + 2 := by rw [inc_edgeFinset_eq, G.card_incidenceFinset_eq_degree, hReg]
  have hbtwn_par_ex : ∀ i, 1 ≤ i → i ≤ B.depth → ∀ u ∈ B.layer i,
      ∃ v ∈ B.layer (i - 1), s(u, v) ∈ B.betweenEdges i := by
    intro i hi hile u hu
    have hlu : B.level u = i := (Finset.mem_filter.1 hu).2
    have hu_ne : u ≠ B.root := fun h => by rw [(B.level_zero_iff u).2 h] at hlu; omega
    obtain ⟨w, huw, hlw⟩ := B.exists_parent u hu_ne
    refine ⟨w, Finset.mem_filter.2 ⟨Finset.mem_univ w, by omega⟩, ?_⟩
    exact Finset.mem_filter.2 ⟨(G.mem_edgeFinset).2 huw,
      ⟨w, Sym2.mem_mk_right _ _, by omega⟩, ⟨u, Sym2.mem_mk_left _ _, hlu⟩⟩
  -- For `2 ≤ i ≤ B.depth`, extract `(par_i, midE_i, linkE_i, gLink_i)` via `exists_even_level_decomp`!
  let decomp : ∀ i, 2 ≤ i → i ≤ B.depth →
      (Fin n → Fin n) × Finset (Sym2 (Fin n)) × Finset (Sym2 (Fin n)) × (Sym2 (Fin n) → ℕ) :=
    fun i hi hile =>
      let h1 := exists_even_level_decomp hk (B.layer (i - 1)) (B.layer i) (B.betweenEdges i)
        (B.betweenEdges_bipartite (by omega)) (hbtwn_par_ex i (by omega) hile)
        (hbtwn_degA i hi hile) (hbtwn_degB i hi hile)
      let p := h1.choose
      let h2 := h1.choose_spec
      let mE := h2.choose
      let h3 := h2.choose_spec
      let lE := h3.choose
      let h4 := h3.choose_spec
      let gL := h4.choose
      (p, mE, lE, gL)
  let par : ℕ → Fin n → Fin n := fun i =>
    if h : 2 ≤ i ∧ i ≤ B.depth then (decomp i h.1 h.2).1 else fun _ => B.root
  let midE : ℕ → Finset (Sym2 (Fin n)) := fun i =>
    if h : 2 ≤ i ∧ i ≤ B.depth then (decomp i h.1 h.2).2.1 else ∅
  let linkE : ℕ → Finset (Sym2 (Fin n)) := fun i =>
    if h : 2 ≤ i ∧ i ≤ B.depth then (decomp i h.1 h.2).2.2.1 else ∅
  let gLink : ℕ → Sym2 (Fin n) → ℕ := fun i =>
    if h : 2 ≤ i ∧ i ≤ B.depth then (decomp i h.1 h.2).2.2.2 else fun _ => 0
  have hdecomp_spec : ∀ i (hi : 2 ≤ i) (hile : i ≤ B.depth),
      (∀ u ∈ B.layer i, par i u ∈ B.layer (i - 1) ∧ s(u, par i u) ∈ B.betweenEdges i) ∧
      Disjoint (midE i) (linkE i) ∧
      Disjoint (midE i) ((B.layer i).image (fun u => s(u, par i u))) ∧
      Disjoint (linkE i) ((B.layer i).image (fun u => s(u, par i u))) ∧
      B.betweenEdges i = midE i ∪ linkE i ∪ (B.layer i).image (fun u => s(u, par i u)) ∧
      IsIntervalLabeling (linkE i) 0 (gLink i) ∧
      (∀ v ∈ B.layer (i - 1),
        (deg (linkE i) v = 0 ∧ deg (midE i) v ≤ 2 * k) ∨
        (deg (linkE i) v = 2 ∧ deg (midE i) v = 2 * k - 1 ∧
          sumOf (gLink i) (linkE i) v = (linkE i).card + 1)) ∧
      (∀ u ∈ B.layer i, deg (linkE i) u ≤ 1 ∧ (deg (linkE i) u = 1 → deg (midE i) u ≤ 2 * k)) ∧
      (∀ C ∈ edgeComps (midE i),
        (∀ w, 0 < deg C w → deg C w = 2 * k) →
        (∀ x ∈ B.layer i, 0 < deg C x → deg (linkE i) x = 1) →
        k ≤ (linkE i).card ∧
        ∀ u ∈ B.layer i, 0 < deg C u → sumOf (gLink i) (linkE i) u ≤ (linkE i).card - k) := by
    intro i hi hile
    simp only [par, midE, linkE, gLink, hi, hile, and_self, ↓reduceDIte, decomp]
    let h1 := exists_even_level_decomp hk (B.layer (i - 1)) (B.layer i) (B.betweenEdges i)
      (B.betweenEdges_bipartite (by omega)) (hbtwn_par_ex i (by omega) hile)
      (hbtwn_degA i hi hile) (hbtwn_degB i hi hile)
    exact h1.choose_spec.choose_spec.choose_spec.choose_spec
  have hpar_one : ∀ u ∈ B.layer 1, par 1 u ∈ B.layer 0 ∧ s(u, par 1 u) ∈ B.betweenEdges 1 := by
    intro u hu
    simp only [par, show ¬ (2 ≤ 1 ∧ 1 ≤ B.depth) by omega, ↓reduceDIte]
    obtain ⟨w, hw0, huw⟩ := hbtwn_par_ex 1 (by omega) B.depth_pos u hu
    have hwr : w = B.root := (B.level_zero_iff w).1 (Finset.mem_filter.1 hw0).2
    subst hwr; exact ⟨hw0, huw⟩
  have hbtwn_one : B.betweenEdges 1 = (B.layer 1).image (fun u => s(u, par 1 u)) := by
    ext e; simp only [Finset.mem_image]
    constructor
    · intro he
      obtain ⟨a, ha0, b, hb1, rfl⟩ := (B.betweenEdges_bipartite (by omega : 1 ≤ 1)).2 e he
      have har : a = B.root := (B.level_zero_iff a).1 (Finset.mem_filter.1 ha0).2
      subst har
      refine ⟨b, hb1, ?_⟩
      simp only [par, show ¬ (2 ≤ 1 ∧ 1 ≤ B.depth) by omega, ↓reduceDIte, Sym2.eq_swap]
    · rintro ⟨u, hu1, rfl⟩; exact (hpar_one u hu1).2
  -- Choose start vertex & polarity for each Eulerian component `C` of `midE i` (`2 ≤ i ≤ B.depth`):
  -- (1) Bad component -> `(u₀ ∈ B.layer i, false)`!
  -- (2) Non-bad with `u₀ ∈ B.layer i` having `deg C u₀ ≤ 2k - 2 ∨ deg (linkE i) u₀ = 0` -> `(u₀, true)`!
  -- (3) Non-bad otherwise -> `∃ v₀ ∈ B.layer (i - 1)` with `deg C v₀ ≤ 2k - 2` -> `(v₀, false)`!
  let IsBadE : ℕ → Finset (Sym2 (Fin n)) → Prop := fun i C =>
    (∀ w, 0 < deg C w → deg C w = 2 * k) ∧
    (∀ x ∈ B.layer i, 0 < deg C x → deg (linkE i) x = 1)
  let chooseStartEven : ℕ → Finset (Sym2 (Fin n)) → Fin n × Bool := fun i C =>
    if hb : IsBadE i C ∧ ∃ u ∈ B.layer i, 0 < deg C u then
      (hb.2.choose, false)
    else if hu : ∃ u ∈ B.layer i, 0 < deg C u ∧ (deg C u ≤ 2 * k - 2 ∨ deg (linkE i) u = 0) then
      (hu.choose, true)
    else if hv : ∃ v ∈ B.layer (i - 1), 0 < deg C v ∧ deg C v ≤ 2 * k - 2 then
      (hv.choose, false)
    else (B.root, false)
  have hmid_bip : ∀ i, 2 ≤ i → i ≤ B.depth → IsBipartite (B.layer (i - 1)) (B.layer i) (midE i) := by
    intro i hi hile
    have hsub : midE i ⊆ B.betweenEdges i := by
      rw [(hdecomp_spec i hi hile).2.2.2.2.1]; exact Finset.subset_union_left.trans Finset.subset_union_left
    exact (B.betweenEdges_bipartite (by omega)).subset hsub
  have hStartEven : ∀ i (hi : 2 ≤ i) (hile : i ≤ B.depth),
      ∀ C ∈ edgeComps (midE i), (∀ w, Even (deg C w)) →
        let (u₀, sh) := chooseStartEven i C
        0 < deg C u₀ ∧ (u₀ ∈ B.layer (i - 1) → sh = false) ∧
        (IsBadE i C → u₀ ∈ B.layer i ∧ sh = false) ∧
        (u₀ ∈ B.layer i → sh = true → deg C u₀ ≤ 2 * k - 2 ∨ deg (linkE i) u₀ = 0) ∧
        (u₀ ∈ B.layer (i - 1) → deg C u₀ ≤ 2 * k - 2) := by
    intro i hi hile C hC hCev
    have hC_ne : C.Nonempty := (Finset.mem_filter.1 hC).2
    have hC_sub : C ⊆ midE i := by
      simp only [edgeComps, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and] at hC
      obtain ⟨⟨z, rfl⟩, _⟩ := hC; exact edgeComp_subset _ z
    have hC_deg_eq : ∀ w, 0 < deg C w → deg C w = deg (midE i) w := by
      intro w hw
      simp only [edgeComps, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and] at hC
      obtain ⟨⟨z, rfl⟩, _⟩ := hC
      rcases edgeComp_deg_eq_or_zero (midE i) z w with ⟨_, heq⟩ | ⟨_, h0⟩
      · exact heq
      · rw [h0] at hw; exact False.elim (Nat.lt_irrefl 0 hw)
    obtain ⟨e₀, he₀⟩ := hC_ne
    obtain ⟨a₀, ha₀A, b₀, hb₀B, rfl⟩ := (hmid_bip i hi hile).2 e₀ (hC_sub he₀)
    have hb₀_pos : 0 < deg C b₀ := Finset.card_pos.2 ⟨s(a₀, b₀), mem_inc_iff.2 ⟨he₀, Sym2.mem_mk_right _ _⟩⟩
    have hspec := hdecomp_spec i hi hile
    by_cases hbad : IsBadE i C
    · have hb_cond : IsBadE i C ∧ ∃ u ∈ B.layer i, 0 < deg C u := ⟨hbad, b₀, hb₀B, hb₀_pos⟩
      dsimp only [chooseStartEven]
      rw [dif_pos hb_cond]
      have hch := hb_cond.2.choose_spec
      refine ⟨hch.2, fun _ => rfl, fun _ => ⟨hch.1, rfl⟩, fun _ h => Bool.false_ne_true h |>.elim, fun hA => ?_⟩
      exact False.elim (Finset.disjoint_left.1 (hmid_bip i hi hile).1 hA hch.1)
    · have hnot_b : ¬ (IsBadE i C ∧ ∃ u ∈ B.layer i, 0 < deg C u) := fun h => hbad h.1
      by_cases hu_cond : ∃ u ∈ B.layer i, 0 < deg C u ∧ (deg C u ≤ 2 * k - 2 ∨ deg (linkE i) u = 0)
      · dsimp only [chooseStartEven]
        rw [dif_neg hnot_b, dif_pos hu_cond]
        have hch := hu_cond.choose_spec
        have hnotA : hu_cond.choose ∉ B.layer (i - 1) :=
          Finset.disjoint_right.1 (hmid_bip i hi hile).1 hch.1
        exact ⟨hch.2.1, fun hA => False.elim (hnotA hA), fun hb => False.elim (hbad hb),
          fun _ _ => hch.2.2, fun hA => False.elim (hnotA hA)⟩
      · -- Neither bad nor `hu_cond`: every `u ∈ B.layer i` with `deg C u > 0` has `deg (linkE i) u = 1`
        -- and `deg C u = 2k`; since `¬ IsBadE i C`, some `v ∈ B.layer (i - 1)` has `0 < deg C v ≤ 2k - 2`!
        have hv_cond : ∃ v ∈ B.layer (i - 1), 0 < deg C v ∧ deg C v ≤ 2 * k - 2 := by
          have hallB : ∀ u ∈ B.layer i, 0 < deg C u → deg (linkE i) u = 1 ∧ deg C u = 2 * k := by
            intro u huB hpos
            have hnot : ¬ (deg C u ≤ 2 * k - 2 ∨ deg (linkE i) u = 0) :=
              fun h => hu_cond ⟨u, huB, hpos, h⟩
            push Not at hnot
            have ⟨hle1, hle2k⟩ := hspec.2.2.2.2.2.2.2.1 u huB
            have hlink1 : deg (linkE i) u = 1 := by omega
            have hmid_le : deg (midE i) u ≤ 2 * k := hle2k hlink1
            have hC_eq := hC_deg_eq u hpos
            obtain ⟨m, hm⟩ := hCev u
            exact ⟨hlink1, by omega⟩
          have hex_ne : ∃ w, 0 < deg C w ∧ deg C w ≠ 2 * k := by
            by_contra hreg
            push Not at hreg
            exact hbad ⟨hreg, fun x hx hpos => (hallB x hx hpos).1⟩
          obtain ⟨w, hw_pos, hw_ne⟩ := hex_ne
          have hw_in : w ∈ B.layer (i - 1) ∨ w ∈ B.layer i := by
            obtain ⟨e, he⟩ := Finset.card_pos.1 hw_pos
            obtain ⟨a, haA, b, hbB, rfl⟩ := (hmid_bip i hi hile).2 e (hC_sub (mem_inc_iff.1 he).1)
            have hwm := (mem_inc_iff.1 he).2; simp only [Sym2.mem_iff] at hwm
            rcases hwm with rfl | rfl <;> [exact Or.inl haA; exact Or.inr hbB]
          rcases hw_in with hwA | hwB
          · have hC_eq := hC_deg_eq w hw_pos
            have hmid_le : deg (midE i) w ≤ 2 * k := by
              rcases hspec.2.2.2.2.2.2.1 w hwA with ⟨_, hle⟩ | ⟨_, h2k1, _⟩
              · exact hle
              · omega
            obtain ⟨m, hm⟩ := hCev w
            exact ⟨w, hwA, hw_pos, by omega⟩
          · exact False.elim (hw_ne (hallB w hwB hw_pos).2)
        dsimp only [chooseStartEven]
        rw [dif_neg hnot_b, dif_neg hu_cond, dif_pos hv_cond]
        have hch := hv_cond.choose_spec
        have hnotB : hv_cond.choose ∉ B.layer i :=
          Finset.disjoint_left.1 (hmid_bip i hi hile).1 hch.1
        exact ⟨hch.2.1, fun _ => rfl, fun hb => False.elim (hbad hb),
          fun hB _ => False.elim (hnotB hB), fun _ => hch.2.2⟩
  -- Label `midE i` via `exists_bipartite_alternating_labeling` and `linkE i` via `D + b + gLink i`!
  let fMidEven : ℕ → Sym2 (Fin n) → ℕ := fun i =>
    if h : 2 ≤ i ∧ i ≤ B.depth then
      (exists_bipartite_alternating_labeling (B.layer (i - 1)) (B.layer i) (midE i)
        (hmid_bip i h.1 h.2) (B.baseOffset i + (B.innerEdges i).card) (chooseStartEven i)
        (fun C hC hCev => let hs := hStartEven i h.1 h.2 C hC hCev; ⟨hs.1, hs.2.1⟩)).choose
    else fun _ => 0
  have hfMidEven_spec : ∀ i (hi : 2 ≤ i) (hile : i ≤ B.depth),
      let D := B.baseOffset i + (B.innerEdges i).card
      let b := (midE i).card
      let S := 2 * D + b + 1
      IsIntervalLabeling (midE i) D (fMidEven i) ∧
      (∀ v ∈ B.layer (i - 1),
        (∃ C ∈ edgeComps (midE i), (∀ w, Even (deg C w)) ∧
            chooseStartEven i C = (v, false) ∧
            (deg (midE i) v / 2 - 1) * (S + 1) + (2 * D + 2) ≤ sumOf (fMidEven i) (midE i) v) ∨
        (Even (deg (midE i) v) ∧ (deg (midE i) v / 2) * S ≤ sumOf (fMidEven i) (midE i) v) ∨
        (Odd (deg (midE i) v) ∧ (deg (midE i) v / 2) * S + (D + 1) ≤ sumOf (fMidEven i) (midE i) v)) ∧
      (∀ u ∈ B.layer i,
        (∃ C ∈ edgeComps (midE i), (∀ w, Even (deg C w)) ∧
            chooseStartEven i C = (u, true) ∧
            sumOf (fMidEven i) (midE i) u ≤ (deg (midE i) u / 2 - 1) * (S - 1) + (2 * D + 2 * b)) ∨
        (∃ C ∈ edgeComps (midE i), (∀ w, Even (deg C w)) ∧
            (chooseStartEven i C).1 ∈ B.layer i ∧ (chooseStartEven i C).2 = false ∧ 0 < deg C u ∧
            sumOf (fMidEven i) (midE i) u ≤ (deg (midE i) u / 2) * (S + 1)) ∨
        (Even (deg (midE i) u) ∧ sumOf (fMidEven i) (midE i) u ≤ (deg (midE i) u / 2) * S) ∨
        (Odd (deg (midE i) u) ∧ sumOf (fMidEven i) (midE i) u ≤ (deg (midE i) u / 2) * S + (D + b))) := by
    intro i hi hile
    dsimp only [fMidEven]
    rw [dif_pos ⟨hi, hile⟩]
    exact (exists_bipartite_alternating_labeling (B.layer (i - 1)) (B.layer i) (midE i)
      (hmid_bip i hi hile) (B.baseOffset i + (B.innerEdges i).card) (chooseStartEven i)
      (fun C hC hCev => let hs := hStartEven i hi hile C hC hCev; ⟨hs.1, hs.2.1⟩)).choose_spec
  let fLinkEven : ℕ → Sym2 (Fin n) → ℕ := fun i e =>
    B.baseOffset i + (B.innerEdges i).card + (midE i).card + gLink i e
  have hfLinkEven_int : ∀ i, 1 ≤ i → i ≤ B.depth →
      IsIntervalLabeling (linkE i) (B.baseOffset i + (B.innerEdges i).card + (midE i).card) (fLinkEven i) := by
    intro i hi hile
    by_cases h1 : i = 1
    · subst h1
      have hl1 : linkE 1 = ∅ := by simp [linkE]
      rw [hl1]; exact isIntervalLabeling_empty _ _
    · have hi2 : 2 ≤ i := by omega
      have hg := (hdecomp_spec i hi2 hile).2.2.2.2.2.1
      refine ⟨fun e he => ?_, fun e₁ he₁ e₂ he₂ hEq => ?_⟩
      · have ⟨hlo, hhi⟩ := hg.1 e he
        dsimp only [fLinkEven]; omega
      · dsimp only [fLinkEven] at hEq
        exact hg.2 he₁ he₂ (by omega)
  -- Build `LevelSchemeData` with `thresh i := k * S_i + (D_i + b_i + c_i)`!
  let scheme : LevelSchemeData (d := 2 * k + 2) B := {
    par := par
    par_mem := fun i hi hile => by
      by_cases h1 : i = 1
      · subst h1; exact hpar_one
      · exact (hdecomp_spec i (by omega) hile).1
    midEdges := midE
    linkEdges := linkE
    mid_one := by simp [midE]
    link_one := by simp [linkE]
    disj_mid_link := fun i hi hile => by
      by_cases h1 : i = 1
      · subst h1; simp [midE]
      · exact (hdecomp_spec i (by omega) hile).2.1
    disj_mid_sig := fun i hi hile => by
      by_cases h1 : i = 1
      · subst h1; simp [midE]
      · exact (hdecomp_spec i (by omega) hile).2.2.1
    disj_link_sig := fun i hi hile => by
      by_cases h1 : i = 1
      · subst h1; simp [linkE]
      · exact (hdecomp_spec i (by omega) hile).2.2.2.1
    btwn_eq := fun i hi hile => by
      by_cases h1 : i = 1
      · subst h1; simp [midE, linkE, hbtwn_one]
      · exact (hdecomp_spec i (by omega) hile).2.2.2.2.1
    fMid := fMidEven
    fLink := fLinkEven
    fMid_int := fun i hi hile => by
      by_cases h1 : i = 1
      · subst h1; simp [midE]; exact isIntervalLabeling_empty _ _
      · exact (hfMidEven_spec i (by omega) hile).1
    fLink_int := hfLinkEven_int
    thresh := fun i =>
      k * (2 * (B.baseOffset i + (B.innerEdges i).card) + (midE i).card + 1) +
        (B.baseOffset i + (B.innerEdges i).card + (midE i).card + (linkE i).card)
    upper_bound := fun i hi hile f hfMid hfLink hfSmall u hu => by
      let D := B.baseOffset i + (B.innerEdges i).card
      let b := (midE i).card
      let c := (linkE i).card
      let S := 2 * D + b + 1
      have hspec := hdecomp_spec i hi hile
      have ⟨_, _, hU⟩ := hfMidEven_spec i hi hile
      let Erem := G.edgeFinset.erase s(u, par i u)
      -- Partition `inc Erem u` into `inc (midE i) u`, `inc (linkE i) u`, and `S2` (edges in `innerEdges i ∪ betweenEdges (i + 1)`)!
      have hmid_sub_rem : inc (midE i) u ⊆ inc Erem u := by
        intro e he
        rw [mem_inc_iff] at he ⊢
        have he_btwn : e ∈ B.betweenEdges i := by
          rw [hspec.2.2.2.2.1]; exact Finset.mem_union_left _ (Finset.mem_union_left _ he.1)
        have hne : e ≠ s(u, par i u) := fun hEq =>
          Finset.disjoint_left.1 hspec.2.2.1 he.1 (hEq ▸ Finset.mem_image_of_mem _ hu)
        exact ⟨Finset.mem_erase.2 ⟨hne, (Finset.mem_filter.1 he_btwn).1⟩, he.2⟩
      have hlink_sub_rem : inc (linkE i) u ⊆ inc Erem u := by
        intro e he
        rw [mem_inc_iff] at he ⊢
        have he_btwn : e ∈ B.betweenEdges i := by
          rw [hspec.2.2.2.2.1]; exact Finset.mem_union_left _ (Finset.mem_union_right _ he.1)
        have hne : e ≠ s(u, par i u) := fun hEq =>
          Finset.disjoint_left.1 hspec.2.2.2.1 he.1 (hEq ▸ Finset.mem_image_of_mem _ hu)
        exact ⟨Finset.mem_erase.2 ⟨hne, (Finset.mem_filter.1 he_btwn).1⟩, he.2⟩
      have hdisj_ml : Disjoint (inc (midE i) u) (inc (linkE i) u) :=
        Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hspec.2.1
      let S2 := inc Erem u \ (inc (midE i) u ∪ inc (linkE i) u)
      have hS2_sub : ∀ e ∈ S2, e ∈ B.innerEdges i ∪ B.betweenEdges (i + 1) := by
        intro e he
        rw [Finset.mem_sdiff, mem_inc_iff] at he
        have he_inc : e ∈ inc G.edgeFinset u := mem_inc_iff.2 ⟨Finset.mem_of_mem_erase he.1.1, he.1.2⟩
        rcases B.mem_inc_layer_classify (by omega) hu he_inc with hbt | hin | hnxt
        · exfalso
          rw [hspec.2.2.2.2.1, Finset.mem_union, Finset.mem_union] at hbt
          rcases hbt with (hm | hl) | hsig
          · exact he.2 (Finset.mem_union_left _ (mem_inc_iff.2 ⟨hm, he.1.2⟩))
          · exact he.2 (Finset.mem_union_right _ (mem_inc_iff.2 ⟨hl, he.1.2⟩))
          · obtain ⟨w, hw, hEq⟩ := Finset.mem_image.1 hsig
            have hpw := (hspec.1 w hw).1
            have hlu : B.level u = i := (Finset.mem_filter.1 hu).2
            have hlw : B.level w = i := (Finset.mem_filter.1 hw).2
            have hlpx : B.level (par i w) = i - 1 := (Finset.mem_filter.1 hpw).2
            have hu_in : u ∈ s(w, par i w) := hEq ▸ he.1.2
            simp only [Sym2.mem_iff] at hu_in
            rcases hu_in with rfl | rfl
            · exact (Finset.mem_erase.1 he.1.1).1 hEq.symm
            · omega
        · exact Finset.mem_union_left _ hin
        · exact Finset.mem_union_right _ hnxt
      have hcard_rem : (inc Erem u).card = 2 * k + 1 := by
        have h1 : inc Erem u = (inc G.edgeFinset u).erase s(u, par i u) := by
          ext e; simp only [mem_inc_iff, Erem, Finset.mem_erase]; tauto
        have hmem : s(u, par i u) ∈ inc G.edgeFinset u :=
          mem_inc_iff.2 ⟨(Finset.mem_filter.1 (hspec.1 u hu).2).1, Sym2.mem_mk_left _ _⟩
        rw [h1, Finset.card_erase_of_mem hmem, inc_edgeFinset_eq, G.card_incidenceFinset_eq_degree, hReg]
        omega
      have hS2_card : deg (midE i) u + deg (linkE i) u + S2.card = 2 * k + 1 := by
        have hsub_u : inc (midE i) u ∪ inc (linkE i) u ⊆ inc Erem u :=
          Finset.union_subset hmid_sub_rem hlink_sub_rem
        rw [deg, deg, ← Finset.card_union_of_disjoint hdisj_ml,
          ← Finset.card_union_of_disjoint Finset.disjoint_sdiff,
          Finset.union_sdiff_of_subset hsub_u, hcard_rem]
      have hsum_split : sumOf f Erem u =
          sumOf (fMidEven i) (midE i) u + sumOf (fLinkEven i) (linkE i) u + ∑ e ∈ S2, f e := by
        have hsub_u : inc (midE i) u ∪ inc (linkE i) u ⊆ inc Erem u :=
          Finset.union_subset hmid_sub_rem hlink_sub_rem
        rw [sumOf, ← Finset.union_sdiff_of_subset hsub_u, Finset.sum_union Finset.disjoint_sdiff,
          Finset.sum_union hdisj_ml]
        congr 1; congr 1
        · exact sumOf_congr hfMid u
        · exact sumOf_congr hfLink u
      have hS2_sum : ∑ e ∈ S2, f e ≤ S2.card * D := by
        calc ∑ e ∈ S2, f e ≤ ∑ _e ∈ S2, D := Finset.sum_le_sum fun e he => hfSmall e (hS2_sub e he)
          _ = S2.card * D := by simp
      have hlink_sum_le : sumOf (fLinkEven i) (linkE i) u ≤ deg (linkE i) u * (D + b + c) := by
        calc sumOf (fLinkEven i) (linkE i) u
            ≤ ∑ _e ∈ inc (linkE i) u, (D + b + c) :=
              Finset.sum_le_sum fun e he => (hfLinkEven_int i (by omega) hile).1 e (mem_inc_iff.1 he).1 |>.2
          _ = deg (linkE i) u * (D + b + c) := by simp [deg]
      have ⟨hlink_le1, hlink1_mid⟩ := hspec.2.2.2.2.2.2.2.1 u hu
      rw [hsum_split]
      change sumOf (fMidEven i) (midE i) u + sumOf (fLinkEven i) (linkE i) u + ∑ e ∈ S2, f e ≤
        k * S + (D + b + c)
      -- Split on the 4 cases of `hU u hu`!
      rcases hU u hu with ⟨C, hC, hCev, hch, hbound⟩ | ⟨C, hC, hCev, hch1, hch2, huC_pos, hbound⟩ | ⟨hev, hbound⟩ | ⟨hodd, hbound⟩
      · -- Case U1: `u` is start vertex with `chooseStartEven i C = (u, true)`!
        have hs := hStartEven i hi hile C hC hCev
        rw [hch] at hs
        have hC_deg_eq : deg (midE i) u = deg C u := by
          have hpos : 0 < deg C u := hs.1
          simp only [edgeComps, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and] at hC
          obtain ⟨⟨z, rfl⟩, _⟩ := hC
          rcases edgeComp_deg_eq_or_zero (midE i) z u with ⟨_, heq⟩ | ⟨_, h0⟩
          · exact heq.symm
          · rw [h0] at hpos; exact False.elim (Nat.lt_irrefl 0 hpos)
        obtain ⟨m, hm⟩ := hCev u
        have hm_pos : 1 ≤ m := by have := hs.1; omega
        have hdiv : deg (midE i) u / 2 = m := by omega
        rw [hdiv] at hbound
        change sumOf (fMidEven i) (midE i) u ≤ (m - 1) * (S - 1) + (2 * D + 2 * b) at hbound
        by_cases hdl0 : deg (linkE i) u = 0
        · -- Subcase U1a (`deg (linkE i) u = 0`, `m ≤ k`, `S2.card = 2*(k - m) + 1`)
          have hm_le : m ≤ k := by omega
          have hS2_eq : S2.card = 2 * (k - m) + 1 := by omega
          rw [hdl0, Nat.zero_mul] at hlink_sum_le
          rw [hS2_eq] at hS2_sum
          have h1 : (m - 1) * (S - 1) ≤ (m - 1) * S := Nat.mul_le_mul_left _ (by omega)
          have h2 : (k - m) * (2 * D) ≤ (k - m) * S := Nat.mul_le_mul_left _ (by dsimp only [S]; omega)
          have h3 : (2 * (k - m) + 1) * D = (k - m) * (2 * D) + D := by ring
          have h4 : (m - 1) * S + S + (k - m) * S = k * S := by
            have : (m - 1) + 1 + (k - m) = k := by omega
            calc (m - 1) * S + S + (k - m) * S = ((m - 1) + 1 + (k - m)) * S := by ring
              _ = k * S := by rw [this]
          have h5 : (2 * D + 2 * b) + D ≤ S + (D + b + c) := by dsimp only [S]; omega
          omega
        · -- Subcase U1b (`deg (linkE i) u = 1`, `deg C u ≤ 2k - 2`, `m ≤ k - 1`, `S2.card = 2*(k - m)`)
          have hdl1 : deg (linkE i) u = 1 := by omega
          have hdeg_le : deg C u ≤ 2 * k - 2 := by
            rcases hs.2.2.2.1 hu rfl with h | h
            · exact h
            · omega
          have hm_le : m ≤ k - 1 := by omega
          have hS2_eq : S2.card = 2 * (k - m) := by omega
          rw [hdl1, Nat.one_mul] at hlink_sum_le
          rw [hS2_eq] at hS2_sum
          have h1 : (m - 1) * (S - 1) ≤ (m - 1) * S := Nat.mul_le_mul_left _ (by omega)
          have h2 : (k - m - 1) * (2 * D) ≤ (k - m - 1) * S := Nat.mul_le_mul_left _ (by dsimp only [S]; omega)
          have h3 : 2 * (k - m) * D = 2 * D + (k - m - 1) * (2 * D) := by
            have hkm : k - m = 1 + (k - m - 1) := by omega
            calc 2 * (k - m) * D = 2 * (1 + (k - m - 1)) * D := by conv_lhs => rw [hkm]
              _ = 2 * D + (k - m - 1) * (2 * D) := by ring
          have h4 : (m - 1) * S + 2 * S + (k - m - 1) * S = k * S := by
            have : (m - 1) + 2 + (k - m - 1) = k := by omega
            calc (m - 1) * S + 2 * S + (k - m - 1) * S = ((m - 1) + 2 + (k - m - 1)) * S := by ring
              _ = k * S := by rw [this]
          have h5 : (2 * D + 2 * b) + 2 * D ≤ 2 * S := by dsimp only [S]; omega
          omega
      · -- Case U2: `chooseStartEven i C` is in `B.layer i` with `sh = false` -> `C` MUST be a BAD component!
        have hC_bad : IsBadE i C := by
          by_contra hnot
          have hnot_b : ¬ (IsBadE i C ∧ ∃ x ∈ B.layer i, 0 < deg C x) := fun h => hnot h.1
          dsimp only [chooseStartEven] at hch1 hch2
          rw [dif_neg hnot_b] at hch1 hch2
          by_cases hu_c : ∃ u ∈ B.layer i, 0 < deg C u ∧ (deg C u ≤ 2 * k - 2 ∨ deg (linkE i) u = 0)
          · simp only [hu_c, ↓reduceDIte] at hch2
            exact Bool.noConfusion hch2
          · rw [dif_neg hu_c] at hch1
            by_cases hv_c : ∃ v ∈ B.layer (i - 1), 0 < deg C v ∧ deg C v ≤ 2 * k - 2
            · simp only [hv_c, ↓reduceDIte] at hch1
              exact Finset.disjoint_left.1 (hmid_bip i hi hile).1 hv_c.choose_spec.1 hch1
            · simp only [hv_c, ↓reduceDIte] at hch1
              have hlr : B.level B.root = 0 := (B.level_zero_iff B.root).2 rfl
              have hli : B.level B.root = i := (Finset.mem_filter.1 hch1).2
              omega
        have ⟨hk_le_c, hg_le⟩ := hspec.2.2.2.2.2.2.2.2 C hC hC_bad.1 hC_bad.2
        have hlink1 : deg (linkE i) u = 1 := hC_bad.2 u hu huC_pos
        have hC_deg_eq : deg (midE i) u = 2 * k := by
          have h2k := hC_bad.1 u huC_pos
          simp only [edgeComps, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and] at hC
          obtain ⟨⟨z, rfl⟩, _⟩ := hC
          rcases edgeComp_deg_eq_or_zero (midE i) z u with ⟨_, heq⟩ | ⟨_, h0⟩
          · rw [← heq, h2k]
          · rw [h0] at huC_pos; exact False.elim (Nat.lt_irrefl 0 huC_pos)
        have hS2_0 : S2.card = 0 := by omega
        rw [hS2_0, Nat.zero_mul] at hS2_sum
        have hdiv : deg (midE i) u / 2 = k := by omega
        rw [hdiv] at hbound
        change sumOf (fMidEven i) (midE i) u ≤ k * (S + 1) at hbound
        have hlink_bad : sumOf (fLinkEven i) (linkE i) u ≤ D + b + c - k := by
          have hsum_eq : sumOf (fLinkEven i) (linkE i) u =
              deg (linkE i) u * (D + b) + sumOf (gLink i) (linkE i) u := by
            dsimp only [sumOf, fLinkEven, D, b]
            rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, deg]
          rw [hsum_eq, hlink1, Nat.one_mul]
          have := hg_le u hu huC_pos
          dsimp only [c] at hk_le_c ⊢
          omega
        have hkS : k * (S + 1) = k * S + k := by ring
        omega
      · -- Case U3: `Even (deg (midE i) u)`
        obtain ⟨m, hm⟩ := hev
        have hdiv : deg (midE i) u / 2 = m := by omega
        have hm_le : m ≤ k := by omega
        rw [hdiv] at hbound
        change sumOf (fMidEven i) (midE i) u ≤ m * S at hbound
        by_cases hdl0 : deg (linkE i) u = 0
        · have hS2_eq : S2.card = 2 * (k - m) + 1 := by omega
          rw [hdl0, Nat.zero_mul] at hlink_sum_le
          rw [hS2_eq] at hS2_sum
          have h1 : (k - m) * (2 * D) ≤ (k - m) * S := Nat.mul_le_mul_left _ (by dsimp only [S]; omega)
          have h2 : (2 * (k - m) + 1) * D = (k - m) * (2 * D) + D := by ring
          have h3 : m * S + (k - m) * S = k * S := by
            have : m + (k - m) = k := by omega
            calc m * S + (k - m) * S = (m + (k - m)) * S := by ring
              _ = k * S := by rw [this]
          omega
        · have hdl1 : deg (linkE i) u = 1 := by omega
          have hS2_eq : S2.card = 2 * (k - m) := by omega
          rw [hdl1, Nat.one_mul] at hlink_sum_le
          rw [hS2_eq] at hS2_sum
          have h1 : (k - m) * (2 * D) ≤ (k - m) * S := Nat.mul_le_mul_left _ (by dsimp only [S]; omega)
          have h2 : 2 * (k - m) * D = (k - m) * (2 * D) := by ring
          have h3 : m * S + (k - m) * S = k * S := by
            have : m + (k - m) = k := by omega
            calc m * S + (k - m) * S = (m + (k - m)) * S := by ring
              _ = k * S := by rw [this]
          omega
      · -- Case U4: `Odd (deg (midE i) u)`
        obtain ⟨m, hm⟩ := hodd
        have hdiv : deg (midE i) u / 2 = m := by omega
        rw [hdiv] at hbound
        change sumOf (fMidEven i) (midE i) u ≤ m * S + (D + b) at hbound
        by_cases hdl0 : deg (linkE i) u = 0
        · have hm_le : m ≤ k := by omega
          have hS2_eq : S2.card = 2 * (k - m) := by omega
          rw [hdl0, Nat.zero_mul] at hlink_sum_le
          rw [hS2_eq] at hS2_sum
          have h1 : (k - m) * (2 * D) ≤ (k - m) * S := Nat.mul_le_mul_left _ (by dsimp only [S]; omega)
          have h2 : 2 * (k - m) * D = (k - m) * (2 * D) := by ring
          have h3 : m * S + (k - m) * S = k * S := by
            have : m + (k - m) = k := by omega
            calc m * S + (k - m) * S = (m + (k - m)) * S := by ring
              _ = k * S := by rw [this]
          omega
        · have hdl1 : deg (linkE i) u = 1 := by omega
          have hmid_le : deg (midE i) u ≤ 2 * k := hlink1_mid hdl1
          have hm_lt : m < k := by omega
          have hS2_eq : S2.card = 2 * (k - m - 1) + 1 := by omega
          rw [hdl1, Nat.one_mul] at hlink_sum_le
          rw [hS2_eq] at hS2_sum
          have h1 : (k - m - 1) * (2 * D) ≤ (k - m - 1) * S := Nat.mul_le_mul_left _ (by dsimp only [S]; omega)
          have h2 : (2 * (k - m - 1) + 1) * D = (k - m - 1) * (2 * D) + D := by ring
          have h3 : m * S + S + (k - m - 1) * S = k * S := by
            have : m + 1 + (k - m - 1) = k := by omega
            calc m * S + S + (k - m - 1) * S = (m + 1 + (k - m - 1)) * S := by ring
              _ = k * S := by rw [this]
          have h4 : (D + b) + D ≤ S := by dsimp only [S]; omega
          omega
    lower_bound := fun i hi hile f hfMid hfLink hfBig v hv => by
      let D := B.baseOffset i + (B.innerEdges i).card
      let b := (midE i).card
      let c := (linkE i).card
      let S := 2 * D + b + 1
      have hspec := hdecomp_spec i hi hile
      have ⟨_, hV, _⟩ := hfMidEven_spec i hi hile
      let Erem := G.edgeFinset.erase s(v, par (i - 1) v)
      have hpar_prev : par (i - 1) v ∈ B.layer (i - 1 - 1) ∧ s(v, par (i - 1) v) ∈ B.betweenEdges (i - 1) := by
        by_cases h1 : i - 1 = 1
        · rw [h1]; exact hpar_one v (h1 ▸ hv)
        · exact (hdecomp_spec (i - 1) (by omega) (by omega)).1 v hv
      have hmid_sub_rem : inc (midE i) v ⊆ inc Erem v := by
        intro e he
        rw [mem_inc_iff] at he ⊢
        have he_btwn : e ∈ B.betweenEdges i := by
          rw [hspec.2.2.2.2.1]; exact Finset.mem_union_left _ (Finset.mem_union_left _ he.1)
        have hne : e ≠ s(v, par (i - 1) v) := fun hEq =>
          Finset.disjoint_left.1 (B.disjoint_between_between (by omega) (by omega) (by omega))
            (hEq ▸ he_btwn) hpar_prev.2
        exact ⟨Finset.mem_erase.2 ⟨hne, (Finset.mem_filter.1 he_btwn).1⟩, he.2⟩
      have hlink_sub_rem : inc (linkE i) v ⊆ inc Erem v := by
        intro e he
        rw [mem_inc_iff] at he ⊢
        have he_btwn : e ∈ B.betweenEdges i := by
          rw [hspec.2.2.2.2.1]; exact Finset.mem_union_left _ (Finset.mem_union_right _ he.1)
        have hne : e ≠ s(v, par (i - 1) v) := fun hEq =>
          Finset.disjoint_left.1 (B.disjoint_between_between (by omega) (by omega) (by omega))
            (hEq ▸ he_btwn) hpar_prev.2
        exact ⟨Finset.mem_erase.2 ⟨hne, (Finset.mem_filter.1 he_btwn).1⟩, he.2⟩
      have hdisj_ml : Disjoint (inc (midE i) v) (inc (linkE i) v) :=
        Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hspec.2.1
      let S2 := inc Erem v \ (inc (midE i) v ∪ inc (linkE i) v)
      have hS2_sub : ∀ e ∈ S2,
          e ∈ (B.layer i).image (fun w => s(w, par i w)) ∪
            B.innerEdges (i - 1) ∪ (B.betweenEdges (i - 1) \
              (B.layer (i - 1)).image (fun w => s(w, par (i - 1) w))) := by
        intro e he
        rw [Finset.mem_sdiff, mem_inc_iff] at he
        have he_inc : e ∈ inc G.edgeFinset v := mem_inc_iff.2 ⟨Finset.mem_of_mem_erase he.1.1, he.1.2⟩
        rcases B.mem_inc_layer_classify (by omega : 1 ≤ i - 1) hv he_inc with hprev | hin | hnxt
        · refine Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨hprev, ?_⟩)
          intro hsig
          obtain ⟨w, hw, hEq⟩ := Finset.mem_image.1 hsig
          have hpw : par (i - 1) w ∈ B.layer (i - 1 - 1) := by
            by_cases h1 : i - 1 = 1
            · rw [h1]; exact (hpar_one w (h1 ▸ hw)).1
            · exact ((hdecomp_spec (i - 1) (by omega) (by omega)).1 w hw).1
          have hlv : B.level v = i - 1 := (Finset.mem_filter.1 hv).2
          have hlw : B.level w = i - 1 := (Finset.mem_filter.1 hw).2
          have hlpx : B.level (par (i - 1) w) = i - 1 - 1 := (Finset.mem_filter.1 hpw).2
          have hv_in : v ∈ s(w, par (i - 1) w) := hEq ▸ he.1.2
          simp only [Sym2.mem_iff] at hv_in
          rcases hv_in with rfl | rfl
          · exact (Finset.mem_erase.1 he.1.1).1 hEq.symm
          · omega
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ hin)
        · have hsub1 : i - 1 + 1 = i := by omega
          rw [hsub1, hspec.2.2.2.2.1, Finset.mem_union, Finset.mem_union] at hnxt
          rcases hnxt with (hm | hl) | hsig
          · exact False.elim (he.2 (Finset.mem_union_left _ (mem_inc_iff.2 ⟨hm, he.1.2⟩)))
          · exact False.elim (he.2 (Finset.mem_union_right _ (mem_inc_iff.2 ⟨hl, he.1.2⟩)))
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ hsig)
      have hcard_rem : (inc Erem v).card = 2 * k + 1 := by
        have h1 : inc Erem v = (inc G.edgeFinset v).erase s(v, par (i - 1) v) := by
          ext e; simp only [mem_inc_iff, Erem, Finset.mem_erase]; tauto
        have hmem : s(v, par (i - 1) v) ∈ inc G.edgeFinset v :=
          mem_inc_iff.2 ⟨(Finset.mem_filter.1 hpar_prev.2).1, Sym2.mem_mk_left _ _⟩
        rw [h1, Finset.card_erase_of_mem hmem, inc_edgeFinset_eq, G.card_incidenceFinset_eq_degree, hReg]
        omega
      have hS2_card : deg (midE i) v + deg (linkE i) v + S2.card = 2 * k + 1 := by
        have hsub_v : inc (midE i) v ∪ inc (linkE i) v ⊆ inc Erem v :=
          Finset.union_subset hmid_sub_rem hlink_sub_rem
        rw [deg, deg, ← Finset.card_union_of_disjoint hdisj_ml,
          ← Finset.card_union_of_disjoint Finset.disjoint_sdiff,
          Finset.union_sdiff_of_subset hsub_v, hcard_rem]
      have hsum_split : sumOf f Erem v =
          sumOf (fMidEven i) (midE i) v + sumOf (fLinkEven i) (linkE i) v + ∑ e ∈ S2, f e := by
        have hsub_v : inc (midE i) v ∪ inc (linkE i) v ⊆ inc Erem v :=
          Finset.union_subset hmid_sub_rem hlink_sub_rem
        rw [sumOf, ← Finset.union_sdiff_of_subset hsub_v, Finset.sum_union Finset.disjoint_sdiff,
          Finset.sum_union hdisj_ml]
        congr 1; congr 1
        · exact sumOf_congr hfMid v
        · exact sumOf_congr hfLink v
      have hS2_sum : S2.card * (D + b + c + 1) ≤ ∑ e ∈ S2, f e := by
        calc S2.card * (D + b + c + 1) = ∑ _e ∈ S2, (D + b + c + 1) := by simp
          _ ≤ ∑ e ∈ S2, f e := Finset.sum_le_sum fun e he => hfBig e (hS2_sub e he)
      rw [hsum_split]
      change k * S + (D + b + c) ≤
        sumOf (fMidEven i) (midE i) v + sumOf (fLinkEven i) (linkE i) v + ∑ e ∈ S2, f e
      -- Split on whether `v` is a link center (`deg (linkE i) v = 2`) or not (`deg (linkE i) v = 0`)!
      rcases hspec.2.2.2.2.2.2.1 v hv with ⟨hlink0, hmid_le⟩ | ⟨hlink2, hmid_2k1, hgsum⟩
      · -- Subcase B: `deg (linkE i) v = 0`, `deg (midE i) v ≤ 2 * k`!
        rcases hV v hv with ⟨C, hC, hCev, hch, hbound⟩ | ⟨hev, hbound⟩ | ⟨hodd, hbound⟩
        · -- Case V1: `v` is start vertex with `chooseStartEven i C = (v, false)`, so `deg C v ≤ 2k - 2`!
          have hs := hStartEven i hi hile C hC hCev
          rw [hch] at hs
          have hC_deg_eq : deg (midE i) v = deg C v := by
            have hpos : 0 < deg C v := hs.1
            simp only [edgeComps, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and] at hC
            obtain ⟨⟨z, rfl⟩, _⟩ := hC
            rcases edgeComp_deg_eq_or_zero (midE i) z v with ⟨_, heq⟩ | ⟨_, h0⟩
            · exact heq.symm
            · rw [h0] at hpos; exact False.elim (Nat.lt_irrefl 0 hpos)
          obtain ⟨m, hm⟩ := hCev v
          have hm_pos : 1 ≤ m := by have := hs.1; omega
          have hm_le : m ≤ k - 1 := by have := hs.2.2.2.2 hv; omega
          have hdiv : deg (midE i) v / 2 = m := by omega
          have hS2_eq : S2.card = 2 * (k - m) + 1 := by omega
          rw [hdiv] at hbound
          change (m - 1) * (S + 1) + (2 * D + 2) ≤ sumOf (fMidEven i) (midE i) v at hbound
          rw [hS2_eq] at hS2_sum
          have h1 : (m - 1) * S ≤ (m - 1) * (S + 1) := Nat.mul_le_mul_left _ (by omega)
          have h2 : (k - m - 1) * S ≤ (k - m - 1) * (2 * (D + b + c + 1)) :=
            Nat.mul_le_mul_left _ (by dsimp only [S]; omega)
          have h3 : (2 * (k - m) + 1) * (D + b + c + 1) =
              3 * (D + b + c + 1) + (k - m - 1) * (2 * (D + b + c + 1)) := by
            have hkm : k - m = 1 + (k - m - 1) := by omega
            calc (2 * (k - m) + 1) * (D + b + c + 1)
                = (2 * (1 + (k - m - 1)) + 1) * (D + b + c + 1) := by conv_lhs => rw [hkm]
              _ = 3 * (D + b + c + 1) + (k - m - 1) * (2 * (D + b + c + 1)) := by ring
          have h4 : (m - 1) * S + 2 * S + (k - m - 1) * S = k * S := by
            have : (m - 1) + 2 + (k - m - 1) = k := by omega
            calc (m - 1) * S + 2 * S + (k - m - 1) * S = ((m - 1) + 2 + (k - m - 1)) * S := by ring
              _ = k * S := by rw [this]
          have h5 : 2 * S + (D + b + c) ≤ (2 * D + 2) + 3 * (D + b + c + 1) := by dsimp only [S]; omega
          omega
        · -- Case V2: `Even (deg (midE i) v)`
          obtain ⟨m, hm⟩ := hev
          have hm_le : m ≤ k := by omega
          have hdiv : deg (midE i) v / 2 = m := by omega
          have hS2_eq : S2.card = 2 * (k - m) + 1 := by omega
          rw [hdiv] at hbound
          change m * S ≤ sumOf (fMidEven i) (midE i) v at hbound
          rw [hS2_eq] at hS2_sum
          have h1 : (k - m) * S ≤ (k - m) * (2 * (D + b + c + 1)) :=
            Nat.mul_le_mul_left _ (by dsimp only [S]; omega)
          have h2 : (2 * (k - m) + 1) * (D + b + c + 1) =
              (D + b + c + 1) + (k - m) * (2 * (D + b + c + 1)) := by ring
          have h3 : m * S + (k - m) * S = k * S := by
            have : m + (k - m) = k := by omega
            calc m * S + (k - m) * S = (m + (k - m)) * S := by ring
              _ = k * S := by rw [this]
          omega
        · -- Case V3: `Odd (deg (midE i) v)` -> `m ≤ k - 1`, `S2.card = 2*(k - m)`!
          obtain ⟨m, hm⟩ := hodd
          have hm_lt : m < k := by omega
          have hdiv : deg (midE i) v / 2 = m := by omega
          have hS2_eq : S2.card = 2 * (k - m) := by omega
          rw [hdiv] at hbound
          change m * S + (D + 1) ≤ sumOf (fMidEven i) (midE i) v at hbound
          rw [hS2_eq] at hS2_sum
          have h1 : (k - m - 1) * S ≤ (k - m - 1) * (2 * (D + b + c + 1)) :=
            Nat.mul_le_mul_left _ (by dsimp only [S]; omega)
          have h2 : 2 * (k - m) * (D + b + c + 1) =
              2 * (D + b + c + 1) + (k - m - 1) * (2 * (D + b + c + 1)) := by
            have hkm : k - m = 1 + (k - m - 1) := by omega
            calc 2 * (k - m) * (D + b + c + 1)
                = 2 * (1 + (k - m - 1)) * (D + b + c + 1) := by conv_lhs => rw [hkm]
              _ = 2 * (D + b + c + 1) + (k - m - 1) * (2 * (D + b + c + 1)) := by ring
          have h3 : m * S + S + (k - m - 1) * S = k * S := by
            have : m + 1 + (k - m - 1) = k := by omega
            calc m * S + S + (k - m - 1) * S = (m + 1 + (k - m - 1)) * S := by ring
              _ = k * S := by rw [this]
          have h4 : S + (D + b + c) ≤ (D + 1) + 2 * (D + b + c + 1) := by dsimp only [S]; omega
          omega
      · -- Subcase A: `v` IS a link center (`deg (linkE i) v = 2`, `deg (midE i) v = 2k - 1`, `sumOf gLink = c + 1`)!
        have hlink_sum_eq : sumOf (fLinkEven i) (linkE i) v = 2 * (D + b) + (c + 1) := by
          dsimp only [sumOf, fLinkEven, D, b]
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
          change deg (linkE i) v * (D + b) + sumOf (gLink i) (linkE i) v = 2 * (D + b) + (c + 1)
          rw [hlink2, hgsum]
        have hmid_odd : Odd (deg (midE i) v) := ⟨k - 1, by omega⟩
        have hmid_lb : (k - 1) * S + (D + 1) ≤ sumOf (fMidEven i) (midE i) v := by
          rcases hV v hv with ⟨C, hC, hCev, hch, _⟩ | ⟨hev, _⟩ | ⟨_, hbound⟩
          · exfalso
            have hs := hStartEven i hi hile C hC hCev; rw [hch] at hs
            have hC_deg_eq : deg (midE i) v = deg C v := by
              have hpos : 0 < deg C v := hs.1
              simp only [edgeComps, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and] at hC
              obtain ⟨⟨z, rfl⟩, _⟩ := hC
              rcases edgeComp_deg_eq_or_zero (midE i) z v with ⟨_, heq⟩ | ⟨_, h0⟩
              · exact heq.symm
              · rw [h0] at hpos; exact False.elim (Nat.lt_irrefl 0 hpos)
            obtain ⟨m, hm⟩ := hCev v; omega
          · exact False.elim ((Nat.not_odd_iff_even.2 hev) hmid_odd)
          · have hdiv : deg (midE i) v / 2 = k - 1 := by omega
            rw [hdiv] at hbound
            exact hbound
        have hmul : (k - 1) * S + S = k * S := by
          have : (k - 1) + 1 = k := by omega
          calc (k - 1) * S + S = ((k - 1) + 1) * S := by ring
            _ = k * S := by rw [this]
        have hpair : S + (D + b + c) ≤ (D + 1) + (2 * (D + b) + (c + 1)) := by dsimp only [S]; omega
        omega
  }
  exact antimagic_of_level_scheme hReg (by omega) B scheme

end EvenRegular

end AntimagicRegular

theorem OMA.solution : OMA.R_hartsfield_ringel_antimagic_conjecture_R2.H1 := by
  intro n G _ hConn hNotK2 ⟨d, hReg⟩
  rcases d with _ | _ | _ | d'
  · exact AntimagicRegular.antimagic_of_deg_zero G hConn hReg
  · exact False.elim (hNotK2 (AntimagicRegular.iso_K2_of_deg_one G hConn hReg))
  · exact AntimagicRegular.antimagic_of_deg_two G hConn hReg
  · by_cases hodd : Odd (d' + 3)
    · obtain ⟨r, hr⟩ := hodd
      exact AntimagicRegular.antimagic_of_odd_regular G hConn (by simpa [hr] using hReg) (by omega)
    · obtain ⟨k, hk⟩ := Nat.not_odd_iff_even.1 hodd
      exact AntimagicRegular.antimagic_of_even_regular G hConn (by
        have hrew : d' + 3 = 2 * (k - 1) + 2 := by omega
        simpa [hrew] using hReg) (by omega)
