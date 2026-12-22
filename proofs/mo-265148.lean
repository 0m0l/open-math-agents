import OMAStatements.S_mo_265148

-- Problem mo-265148: Higher dimensional Δ-system lemma
-- Credit: @AgenticEdge-CA
-- Put θ = 2 ^ ℵ₀. The counterexample uses dimension two and the successor of 2 ^ (2 ^ θ).
-- The positive partition relation for triples supplies uniform countable rows.
-- Thinning the rows separates their supports and gives the required enlargement.
-- The adjacent first differences of binary sequences give a bad coloring of quadruples.


open Cardinal Ordinal OMA.S_mo_265148
open scoped Cardinal

namespace OMA.Mo265148

private theorem iUnion_bound {X I : Type} {τ : Cardinal.{0}}
    (hτ : ℵ₀ ≤ τ) {f : I → Set X} (hI : #I ≤ τ)
    (hf : ∀ i, #(f i) ≤ τ) : #(⋃ i, f i) ≤ τ := by
  refine (Cardinal.mk_iUnion_le f).trans ?_
  exact (mul_le_mul' hI (ciSup_le' hf)).trans_eq (Cardinal.mul_eq_self hτ)

private theorem strict_bound {ρ : Cardinal.{0}} (hr : ρ.IsRegular) {I : Type}
    (hI : #I < ρ) (f : I → Points ρ) : ∃ b : Points ρ, ∀ i, f i < b := by
  let ti := Ordinal.typein ((· < ·) : Points ρ → Points ρ → Prop)
  have ht : ti.top = ρ.ord := Ordinal.type_toType _
  let b := ⨆ i, ti (f i) + 1
  have hb : b < ρ.ord := by
    apply Ordinal.iSup_add_one_lt_of_lt_cof
    · rwa [hr.cof_ord]
    · intro i
      exact (ti.lt_top (f i)).trans_le (le_of_eq ht)
  have hbtop : b < ti.top := hb.trans_le (le_of_eq ht.symm)
  obtain ⟨x, hx⟩ := ti.mem_range_of_rel_top hbtop
  refine ⟨x, fun i => ti.map_rel_iff.mp ?_⟩
  rw [hx]
  exact (show ti (f i) < ti (f i) + 1 from Order.lt_succ _).trans_le (Ordinal.le_iSup (fun i => ti (f i) + 1) i)

-- Close a small set under witnesses for all bounded coloring profiles.
private noncomputable def profileClose {X C : Type} [LinearOrder X] [WellFoundedLT X]
    (base : X) (c : Finset X → C) (σ : Cardinal.{0}) (A : Set X) : Set X := by
  classical
  exact A ∪ Set.range (fun p : Σ s : {s : Set X // s ⊆ A ∧ #s ≤ σ}, Finset s.1 → C =>
    let F : Set X := {x | (∀ y ∈ p.1.val, y < x) ∧
      ∀ t : Finset p.1.val, c (insert x (t.map (Function.Embedding.subtype _))) = p.2 t}
    if hF : F.Nonempty then wellFounded_lt.min F hF else base)

private theorem profileClose_bound {X C : Type} [LinearOrder X] [WellFoundedLT X]
    (base : X) (c : Finset X → C) {σ : Cardinal.{0}} (hσ : ℵ₀ ≤ σ) (hC : #C ≤ σ)
    {A : Set X} (hA : #A ≤ 2 ^ σ) : #(profileClose base c σ A) ≤ 2 ^ σ := by
  classical
  let τ := (2 : Cardinal) ^ σ
  have hστ : σ ≤ τ := (Cardinal.cantor σ).le
  have hτ := hσ.trans hστ
  have hpow : τ ^ σ = τ := by
    dsimp [τ]
    rw [← Cardinal.power_mul, Cardinal.mul_eq_self hσ]
  have hsub : #{s : Set X // s ⊆ A ∧ #s ≤ σ} ≤ τ := by
    refine (Cardinal.mk_bounded_subset_le A σ).trans ?_
    exact (Cardinal.power_le_power_right (max_le hA hτ)).trans_eq hpow
  have hfn (s : {s : Set X // s ⊆ A ∧ #s ≤ σ}) : #(Finset s.1 → C) ≤ τ := by
    have hfin : #(Finset s.1) ≤ σ :=
      (Cardinal.mk_le_of_surjective List.toFinset_surjective).trans
        ((Cardinal.mk_list_le_max _).trans (max_le hσ s.2.2))
    rw [Cardinal.mk_arrow]
    simp only [Cardinal.lift_id]
    exact ((Cardinal.power_le_power_right (hC.trans hστ)).trans
      (Cardinal.power_le_power_left (ne_of_gt (Cardinal.aleph0_pos.trans_le hτ)) hfin)).trans_eq hpow
  unfold profileClose
  refine (Cardinal.mk_union_le _ _).trans ((add_le_add hA ?_).trans_eq (Cardinal.add_eq_self hτ))
  refine Cardinal.mk_range_le.trans ?_
  rw [Cardinal.mk_sigma]
  refine (Cardinal.sum_le_mk_mul_iSup _).trans ?_
  exact (mul_le_mul' hsub (ciSup_le' hfn)).trans_eq (Cardinal.mul_eq_self hτ)

private theorem profileClosed {C : Type} {σ : Cardinal.{0}} (hσ : ℵ₀ ≤ σ) (hC : #C ≤ σ)
    (c : Finset (Points (Order.succ (2 ^ σ))) → C) :
    ∃ M : Set (Points (Order.succ (2 ^ σ))), #M ≤ 2 ^ σ ∧
      ∀ (s : Set (Points (Order.succ (2 ^ σ)))) (p : Points (Order.succ (2 ^ σ))),
        s ⊆ M → #s ≤ σ → (∀ y ∈ s, y < p) →
        ∃ x ∈ M, (∀ y ∈ s, y < x) ∧
          ∀ t : Finset s,
            c (insert x (t.map (Function.Embedding.subtype _))) =
              c (insert p (t.map (Function.Embedding.subtype _))) := by
  classical
  let X := Points (Order.succ (2 ^ σ))
  let I := Points (Order.succ σ)
  have hnot : (Order.succ ((2 : Cardinal) ^ σ)) ≠ 0 :=
    ne_of_gt (Cardinal.aleph0_pos.trans_le (hσ.trans ((Cardinal.cantor σ).le.trans (Order.le_succ _))))
  let base : X := Classical.choice (Cardinal.nonempty_ord_toType hnot)
  let grow (A : Set X) := profileClose base c σ A
  have hstep {A : Set X} : #A ≤ 2 ^ σ → #(grow A) ≤ 2 ^ σ :=
    profileClose_bound base c hσ hC
  let layer : I → Set X := wellFounded_lt.fix
    (fun i past => ⋃ j : Set.Iio i, grow (past j j.2))
  have layer_eq (i : I) : layer i = ⋃ j : Set.Iio i, grow (layer j) := by
    exact wellFounded_lt.fix_eq _ _
  have layer_bound (i : I) : #(layer i) ≤ 2 ^ σ := by
    refine wellFounded_lt.induction (C := fun j : I => #(layer j) ≤ (2 : Cardinal) ^ σ) i (fun i ih => ?_)
    rw [layer_eq]
    refine iUnion_bound (hσ.trans (Cardinal.cantor σ).le) ?_ (fun j => hstep (ih j j.2))
    have hsmall : #(Set.Iio i) < Order.succ σ := Cardinal.mk_Iio_toType_ord_lt i
    exact (Order.le_of_lt_succ hsmall).trans (Cardinal.cantor σ).le
  let M : Set X := ⋃ i, grow (layer i)
  refine ⟨M, iUnion_bound (hσ.trans (Cardinal.cantor σ).le) ?_ (fun i => hstep (layer_bound i)), ?_⟩
  · exact (Cardinal.mk_ord_toType _).le.trans (Order.succ_le_of_lt (Cardinal.cantor σ))
  intro s p hs hss hp
  have hmem (y : s) : ∃ i : I, y.val ∈ grow (layer i) := Set.mem_iUnion.mp (hs y.2)
  choose ix hix using hmem
  obtain ⟨i, hi⟩ := strict_bound (Cardinal.isRegular_succ hσ)
    (hss.trans_lt (Order.lt_succ σ)) ix
  have hsub : s ⊆ layer i := by
    intro y hy
    rw [layer_eq]
    exact Set.mem_iUnion.mpr ⟨⟨ix ⟨y, hy⟩, hi ⟨y, hy⟩⟩, hix ⟨y, hy⟩⟩
  let F : Set X := {x | (∀ y ∈ s, y < x) ∧ ∀ t : Finset s,
    c (insert x (t.map (Function.Embedding.subtype _))) =
      c (insert p (t.map (Function.Embedding.subtype _)))}
  have hn : F.Nonempty := ⟨p, hp, fun _ => rfl⟩
  have hchosen := wellFounded_lt.min_mem F hn
  refine ⟨wellFounded_lt.min F hn, Set.mem_iUnion.mpr ⟨i, Or.inr ?_⟩, hchosen⟩
  refine ⟨⟨⟨s, hsub, hss⟩, fun t => c (insert p (t.map (Function.Embedding.subtype _)))⟩, ?_⟩
  change (if hx : F.Nonempty then wellFounded_lt.min F hx else base) = _
  rw [dif_pos hn]

end OMA.Mo265148

namespace OMA.Mo265148

private theorem endHomogeneous {C : Type} {σ : Cardinal.{0}} (hσ : ℵ₀ ≤ σ)
    (hC : #C ≤ σ) (c : Finset (Points (Order.succ (2 ^ σ))) → C) :
    ∃ e : Points (Order.succ σ) ↪o Points (Order.succ (2 ^ σ)),
      ∃ p : Points (Order.succ (2 ^ σ)),
      (∀ i, e i < p) ∧
      ∀ (i : Points (Order.succ σ)) (t : Finset (Points (Order.succ σ))),
        (∀ j ∈ t, j < i) →
        c (insert (e i) (t.map e.toEmbedding)) = c (insert p (t.map e.toEmbedding)) := by
  classical
  let I := Points (Order.succ σ)
  let X := Points (Order.succ (2 ^ σ))
  obtain ⟨M, hM, hc⟩ := profileClosed hσ hC c
  obtain ⟨p, hp⟩ := strict_bound (Cardinal.isRegular_succ (hσ.trans (Cardinal.cantor σ).le))
    (hM.trans_lt (Order.lt_succ _)) (fun x : M => x.val)
  let earlier (i : I) (prev : ∀ j : I, j < i → M) : Set X :=
    Set.range (fun j : Set.Iio i => (prev j j.2).val)
  have ready (i : I) (prev : ∀ j : I, j < i → M) :
      ∃ x ∈ M, (∀ y ∈ earlier i prev, y < x) ∧
      ∀ t : Finset (earlier i prev),
        c (insert x (t.map (Function.Embedding.subtype _))) =
          c (insert p (t.map (Function.Embedding.subtype _))) := by
    refine hc (earlier i prev) p ?_ ?_ ?_
    · rintro _ ⟨j, rfl⟩
      exact (prev j j.2).2
    · exact Cardinal.mk_range_le.trans (Order.le_of_lt_succ (Cardinal.mk_Iio_toType_ord_lt i))
    · rintro _ ⟨j, rfl⟩
      exact hp (prev j j.2)
  let f : I → M := wellFounded_lt.fix fun i prev =>
    ⟨Classical.choose (ready i prev), (Classical.choose_spec (ready i prev)).1⟩
  have prop (i : I) :
      (∀ y ∈ earlier i (fun j _ => f j), y < (f i).val) ∧
      ∀ t : Finset (earlier i (fun j _ => f j)),
        c (insert (f i).val (t.map (Function.Embedding.subtype _))) =
          c (insert p (t.map (Function.Embedding.subtype _))) := by
    let prev : ∀ j : I, j < i → M := fun j _ => f j
    have heq : f i = ⟨Classical.choose (ready i prev), (Classical.choose_spec (ready i prev)).1⟩ :=
      wellFounded_lt.fix_eq _ _
    have hi : (f i).val = Classical.choose (ready i prev) := congrArg Subtype.val heq
    rw [hi]
    exact (Classical.choose_spec (ready i prev)).2
  have hmono : StrictMono (fun i => (f i).val) := fun i j hij =>
    (prop j).1 _ ⟨⟨i, hij⟩, rfl⟩
  let e := OrderEmbedding.ofStrictMono (fun i => (f i).val) hmono
  refine ⟨e, p, fun i => hp (f i), fun i t ht => ?_⟩
  let emb : t ↪ earlier i (fun j _ => f j) :=
    ⟨fun j => ⟨e j, ⟨⟨j, ht j j.2⟩, rfl⟩⟩,
      fun a b h => Subtype.ext (e.injective (congrArg (fun z : earlier i (fun j _ => f j) => z.val) h))⟩
  let sm := t.attach.map emb
  have hm : sm.map (Function.Embedding.subtype _) = t.map e.toEmbedding := by
    have hcomp : emb.trans (Function.Embedding.subtype _) =
        (Function.Embedding.subtype fun j => j ∈ t).trans e.toEmbedding := rfl
    calc
      _ = t.attach.map (emb.trans (Function.Embedding.subtype _)) := Finset.map_map _ _ _
      _ = (t.attach.map (Function.Embedding.subtype _)).map e.toEmbedding := by
        rw [hcomp, Finset.map_map]
      _ = _ := congrArg (Finset.map e.toEmbedding) Finset.attach_map_val
  change c (insert (f i).val (t.map e.toEmbedding)) = _
  simpa only [hm] using (prop i).2 sm

private def HasHomogeneous (μ χ : Cardinal.{0}) (n : ℕ) (C : Type) : Prop :=
  ∀ c : Finset (Points μ) → C, ∃ E : Set (Points μ), #E = χ ∧
    ∀ u v, OnLevel E n u → OnLevel E n v → c u = c v

private theorem homogeneousStep {σ χ : Cardinal.{0}} {n : ℕ} {C : Type}
    (hσ : ℵ₀ ≤ σ) (hC : #C ≤ σ)
    (h : HasHomogeneous (Order.succ σ) χ n C) :
    HasHomogeneous (Order.succ (2 ^ σ)) χ (n + 1) C := by
  classical
  intro c
  obtain ⟨e, p, _, he⟩ := endHomogeneous hσ hC c
  let c' : Finset (Points (Order.succ σ)) → C := fun s => c (insert p (s.map e.toEmbedding))
  obtain ⟨E, hE, hEC⟩ := h c'
  refine ⟨e '' E, (Cardinal.mk_image_eq e.injective).trans hE, ?_⟩
  have represented (u : Finset (Points (Order.succ (2 ^ σ)))) (hu : OnLevel (e '' E) (n + 1) u) :
      ∃ t, OnLevel E n t ∧ c u = c' t := by
    let v := u.preimage e e.injective.injOn
    have hv : v.map e.toEmbedding = u := by
      ext x
      constructor
      · rintro hx
        obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
        exact Finset.mem_preimage.mp hy
      · intro hx
        obtain ⟨y, hy, rfl⟩ := hu.2 hx
        exact Finset.mem_map.mpr ⟨y, Finset.mem_preimage.mpr hx, rfl⟩
    have hvE : (v : Set (Points (Order.succ σ))) ⊆ E := by
      intro x hx
      obtain ⟨y, hy, heq⟩ := hu.2 (Finset.mem_preimage.mp hx)
      exact e.injective heq ▸ hy
    have hvn : v.card = n + 1 := by rw [← Finset.card_map e.toEmbedding, hv, hu.1]
    have hnon : v.Nonempty := Finset.card_pos.mp (by omega)
    let i := v.max' hnon
    have hiv : i ∈ v := Finset.max'_mem v hnon
    let t := v.erase i
    have ht (j : Points (Order.succ σ)) (hj : j ∈ t) : j < i :=
      lt_of_le_of_ne (Finset.le_max' v j (Finset.mem_erase.mp hj).2) (Finset.mem_erase.mp hj).1
    refine ⟨t, ⟨by rw [Finset.card_erase_of_mem hiv, hvn]; omega,
      fun _ hj => hvE (Finset.erase_subset _ _ hj)⟩, ?_⟩
    rw [← hv, ← Finset.insert_erase hiv, Finset.map_insert]
    exact he i t ht
  intro u v hu hv
  obtain ⟨s, hs, hsu⟩ := represented u hu
  obtain ⟨t, ht, htv⟩ := represented v hv
  exact hsu.trans ((hEC s t hs ht).trans htv.symm)

private theorem homOne {θ : Cardinal.{0}} {C : Type} (hθ : ℵ₀ ≤ θ) (hC : #C ≤ θ) :
    HasHomogeneous (Order.succ θ) (Order.succ θ) 1 C := by
  classical
  intro c
  obtain ⟨x, hx⟩ := Cardinal.infinite_pigeonhole (fun i : Points (Order.succ θ) => c {i})
    (by rw [mk_ord_toType]; exact hθ.trans (Order.le_succ _))
    (by rw [mk_ord_toType, (Cardinal.isRegular_succ hθ).cof_ord]; exact hC.trans_lt (Order.lt_succ _))
  refine ⟨_, hx.trans (mk_ord_toType _), ?_⟩
  intro u v hu hv
  obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hu.1
  obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp hv.1
  exact (hu.2 (Finset.mem_singleton_self i)).trans (hv.2 (Finset.mem_singleton_self j)).symm

set_option maxHeartbeats 600000 in
private theorem homogeneousThree {θ : Cardinal.{0}} {C : Type} (hθ : ℵ₀ ≤ θ) (hC : #C ≤ θ) :
    HasHomogeneous (Order.succ ((2 : Cardinal) ^ ((2 : Cardinal) ^ θ))) (Order.succ θ) 3 C :=
  homogeneousStep (hθ.trans (Cardinal.cantor θ).le) (hC.trans (Cardinal.cantor θ).le)
    (homogeneousStep hθ hC (homOne hθ hC))

end OMA.Mo265148



open Cardinal Ordinal OMA.S_mo_265148
open scoped Cardinal

namespace OMA.Mo265148

private abbrev Frame (I : Type) := WithTop (WithBot I)
private def middle {I : Type} (a : I) : Frame I := ((a : WithBot I) : Frame I)

private theorem middle_lt {I : Type} [LinearOrder I] {a b : I} (h : a < b) :
    middle a < middle b := by simpa [middle] using h

private theorem lower_middle {I : Type} [LinearOrder I] (a : I) :
    (⊥ : Frame I) < middle a := by
  change ((⊥ : WithBot I) : WithTop (WithBot I)) < ((a : WithBot I) : WithTop (WithBot I))
  exact WithTop.coe_lt_coe.mpr (WithBot.bot_lt_coe a)

private theorem middle_upper {I : Type} [LinearOrder I] (a : I) :
    middle a < (⊤ : Frame I) := by simp [middle]

private structure UniformRows {I X : Type} [LinearOrder I] [LinearOrder X]
    (r : Frame I → Frame I → ℕ → X) : Prop where
  left_eq :
    ∀ {a b c a' b' c'} (h₁ : a < b) (h₂ : b < c) (h₁' : a' < b') (h₂' : b' < c') i j,
      r a b i = r a c j ↔ r a' b' i = r a' c' j
  right_eq :
    ∀ {a b c a' b' c'} (h₁ : a < b) (h₂ : b < c) (h₁' : a' < b') (h₂' : b' < c') i j,
      r a c i = r b c j ↔ r a' c' i = r b' c' j
  left_lt :
    ∀ {a b c a' b' c'} (h₁ : a < b) (h₂ : b < c) (h₁' : a' < b') (h₂' : b' < c') i j,
      r a b i < r a c j ↔ r a' b' i < r a' c' j
  right_lt :
    ∀ {a b c a' b' c'} (h₁ : a < b) (h₂ : b < c) (h₁' : a' < b') (h₂' : b' < c') i j,
      r a c i < r b c j ↔ r a' c' i < r b' c' j

section
variable {I X : Type} [LinearOrder I] [LinearOrder X]
variable {r : Frame I → Frame I → ℕ → X}

private def LeftFixed (r : Frame I → Frame I → ℕ → X) (n : ℕ) : Prop :=
  ∀ ⦃a b c⦄, a < b → b < c → r a b n = r a c n

private def RightFixed (r : Frame I → Frame I → ℕ → X) (n : ℕ) : Prop :=
  ∀ ⦃a b c⦄, a < b → b < c → r a c n = r b c n

private theorem left_eq_fixed (h : UniformRows r) {l m : I} (hlm : l < m)
    {a b c : Frame I} (hab : a < b) (hbc : b < c) {i j : ℕ}
    (hij : r a b i = r a c j) : LeftFixed r i ∧ LeftFixed r j := by
  have ha := lower_middle l
  have hb := middle_lt hlm
  have hc := middle_upper m
  have h₀ := (h.left_eq hab hbc ha hb i j).mp hij
  have h₁ := (h.left_eq hab hbc ha (hb.trans hc) i j).mp hij
  have h₂ := (h.left_eq hab hbc (ha.trans hb) hc i j).mp hij
  exact ⟨fun _ _ _ hu hv => (h.left_eq ha hb hu hv i i).mp (h₁.trans h₂.symm),
    fun _ _ _ hu hv => (h.left_eq (ha.trans hb) hc hu hv j j).mp (h₀.symm.trans h₁)⟩

private theorem right_eq_fixed (h : UniformRows r) {l m : I} (hlm : l < m)
    {a b c : Frame I} (hab : a < b) (hbc : b < c) {i j : ℕ}
    (hij : r a c i = r b c j) : RightFixed r i ∧ RightFixed r j := by
  have ha := lower_middle l
  have hb := middle_lt hlm
  have hc := middle_upper m
  have h₀ := (h.right_eq hab hbc ha (hb.trans hc) i j).mp hij
  have h₁ := (h.right_eq hab hbc (ha.trans hb) hc i j).mp hij
  have h₂ := (h.right_eq hab hbc hb hc i j).mp hij
  exact ⟨fun _ _ _ hu hv => (h.right_eq ha (hb.trans hc) hu hv i i).mp (h₁.trans h₂.symm),
    fun _ _ _ hu hv => (h.right_eq hb hc hu hv j j).mp (h₀.symm.trans h₁)⟩

private def core (r : Frame I → Frame I → ℕ → X) : Set X :=
  (r ⊥ ⊤) '' {i | LeftFixed r i ∧ RightFixed r i}

private def leftRoot (r : Frame I → Frame I → ℕ → X) (a : I) : Set X :=
  (r (middle a) ⊤) '' {i | LeftFixed r i}

private def rightRoot (r : Frame I → Frame I → ℕ → X) (a : I) : Set X :=
  (r ⊥ (middle a)) '' {i | RightFixed r i}

private def vertex (r : Frame I → Frame I → ℕ → X) (a : I) : Set X :=
  leftRoot r a ∪ rightRoot r a

private def edge (r : Frame I → Frame I → ℕ → X) (a b : I) : Set X :=
  Set.range (r (middle a) (middle b))

private def privateEdge (r : Frame I → Frame I → ℕ → X) (a b : I) : Set X :=
  edge r a b \ (vertex r a ∪ vertex r b)

private theorem core_left (r : Frame I → Frame I → ℕ → X) (a : I) :
    core r ⊆ leftRoot r a := by
  rintro x ⟨i, ⟨hl, hr⟩, rfl⟩
  exact ⟨i, hl, (hr (lower_middle a) (middle_upper a)).symm⟩

private theorem core_right (r : Frame I → Frame I → ℕ → X) (a : I) :
    core r ⊆ rightRoot r a := by
  rintro x ⟨i, ⟨hl, hr⟩, rfl⟩
  exact ⟨i, hr, hl (lower_middle a) (middle_upper a)⟩

private theorem left_edge (r : Frame I → Frame I → ℕ → X) {a b : I} (hab : a < b) :
    leftRoot r a ⊆ edge r a b := by
  rintro x ⟨i, hl, rfl⟩
  exact ⟨i, hl (middle_lt hab) (middle_upper b)⟩

private theorem right_edge (r : Frame I → Frame I → ℕ → X) {a b : I} (hab : a < b) :
    rightRoot r b ⊆ edge r a b := by
  rintro x ⟨i, hr, rfl⟩
  exact ⟨i, (hr (lower_middle a) (middle_lt hab)).symm⟩

private theorem left_roots_inter (h : UniformRows r) {a b : I} (hab : a < b) :
    leftRoot r a ∩ leftRoot r b ⊆ core r := by
  rintro x ⟨⟨i, hi, rfl⟩, ⟨j, hj, heq⟩⟩
  have hr := (right_eq_fixed h hab (middle_lt hab) (middle_upper b) heq.symm).1
  exact ⟨i, ⟨hi, hr⟩, hr (lower_middle a) (middle_upper a)⟩

private theorem right_roots_inter (h : UniformRows r) {a b : I} (hab : a < b) :
    rightRoot r a ∩ rightRoot r b ⊆ core r := by
  rintro x ⟨⟨i, hi, rfl⟩, ⟨j, hj, heq⟩⟩
  have hl := (left_eq_fixed h hab (lower_middle a) (middle_lt hab) heq.symm).1
  exact ⟨i, ⟨hl, hi⟩, (hl (lower_middle a) (middle_upper a)).symm⟩

private theorem common_right_edge (h : UniformRows r) {a b c : I} (hab : a < b) (hbc : b < c) :
    edge r a c ∩ edge r b c ⊆ rightRoot r c := by
  rintro x ⟨⟨i, rfl⟩, ⟨j, heq⟩⟩
  have hr := (right_eq_fixed h hab (middle_lt hab) (middle_lt hbc) heq.symm).1
  exact ⟨i, hr, hr (lower_middle a) (middle_lt (hab.trans hbc))⟩

private theorem common_left_edge (h : UniformRows r) {a b c : I} (hab : a < b) (hbc : b < c) :
    edge r a b ∩ edge r a c ⊆ leftRoot r a := by
  rintro x ⟨⟨i, rfl⟩, ⟨j, heq⟩⟩
  have hl := (left_eq_fixed h hab (middle_lt hab) (middle_lt hbc) heq.symm).1
  exact ⟨i, hl, (hl (middle_lt hab) (middle_upper b)).symm⟩

private theorem vertex_countable (r : Frame I → Frame I → ℕ → X) (a : I) :
    (vertex r a).Countable :=
  (Set.countable_range _).mono (Set.image_subset_range _ _) |>.union
    ((Set.countable_range _).mono (Set.image_subset_range _ _))

private theorem edge_countable (r : Frame I → Frame I → ℕ → X) (a b : I) :
    (edge r a b).Countable := Set.countable_range _

private theorem forbidden_vertex (h : UniformRows r) {U : Set X} (hU : U.Countable) :
    {a | ∃ x ∈ U, x ∉ core r ∧ x ∈ vertex r a}.Countable := by
  classical
  have hsub : {a | ∃ x ∈ U, x ∉ core r ∧ x ∈ vertex r a} ⊆
      ⋃ x : U, ({a | x.val ∉ core r ∧ x.val ∈ leftRoot r a} ∪
        {a | x.val ∉ core r ∧ x.val ∈ rightRoot r a}) := by
    rintro a ⟨x, hx, hn, hl | hr⟩
    exacts [Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Or.inl ⟨hn, hl⟩⟩,
      Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Or.inr ⟨hn, hr⟩⟩]
  letI : Countable U := hU.to_subtype
  refine (Set.countable_iUnion fun x => Set.Countable.union ?_ ?_).mono hsub
  · apply Set.Subsingleton.countable
    intro a ha b hb
    rcases lt_trichotomy a b with hab | hab | hba
    · exact (ha.1 (left_roots_inter h hab ⟨ha.2, hb.2⟩)).elim
    · exact hab
    · exact (ha.1 (left_roots_inter h hba ⟨hb.2, ha.2⟩)).elim
  · apply Set.Subsingleton.countable
    intro a ha b hb
    rcases lt_trichotomy a b with hab | hab | hba
    · exact (ha.1 (right_roots_inter h hab ⟨ha.2, hb.2⟩)).elim
    · exact hab
    · exact (ha.1 (right_roots_inter h hba ⟨hb.2, ha.2⟩)).elim

private theorem forbidden_edge (h : UniformRows r) (a : I) {U : Set X} (hU : U.Countable) :
    {b | a < b ∧ ∃ x ∈ U, x ∉ leftRoot r a ∧ x ∈ edge r a b}.Countable := by
  classical
  have hsub : {b | a < b ∧ ∃ x ∈ U, x ∉ leftRoot r a ∧ x ∈ edge r a b} ⊆
      ⋃ x : U, {b | a < b ∧ x.val ∉ leftRoot r a ∧ x.val ∈ edge r a b} := by
    rintro b ⟨hab, x, hx, hn, he⟩
    exact Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hab, hn, he⟩
  letI : Countable U := hU.to_subtype
  refine (Set.countable_iUnion fun x => ?_).mono hsub
  apply Set.Subsingleton.countable
  intro b hb c hc
  rcases lt_trichotomy b c with hbc | hbc | hcb
  · exact (hb.2.1 (common_left_edge h hb.1 hbc ⟨hb.2.2, hc.2.2⟩)).elim
  · exact hbc
  · exact (hb.2.1 (common_left_edge h hc.1 hcb ⟨hc.2.2, hb.2.2⟩)).elim

end

end OMA.Mo265148

namespace OMA.Mo265148

section
variable {I X : Type} [LinearOrder I] [LinearOrder X] [WellFoundedLT X]
variable [Nonempty I] [NoMaxOrder I]
variable {r : Frame I → Frame I → ℕ → X}

private theorem leftRoot_strict (h : UniformRows r) {n : ℕ} (hn : ¬ RightFixed r n) :
    StrictMono (fun a : I => r (middle a) ⊤ n) := by
  intro a b hab
  rcases lt_trichotomy (r (middle a) ⊤ n) (r (middle b) ⊤ n) with hlt | heq | hgt
  · exact hlt
  · exact (hn (right_eq_fixed h hab (middle_lt hab) (middle_upper b) heq).1).elim
  · have ha : StrictAnti (fun a : I => r (middle a) ⊤ n) := by
      intro u v huv
      have heng := h.right_lt (middle_lt hab) (middle_upper b)
        (middle_lt huv) (middle_upper v) n n
      have hne := (h.right_eq (middle_lt hab) (middle_upper b)
        (middle_lt huv) (middle_upper v) n n).not.mp hgt.ne.symm
      exact lt_of_le_of_ne (le_of_not_gt (heng.not.mp hgt.not_gt)) (fun he => hne he.symm)
    obtain ⟨f, hf⟩ := Nat.exists_strictMono (α := I)
    exact (not_strictAnti_of_wellFoundedLT _ (ha.comp_strictMono hf)).elim

private theorem rightRoot_strict (h : UniformRows r) {n : ℕ} (hn : ¬ LeftFixed r n) :
    StrictMono (fun a : I => r ⊥ (middle a) n) := by
  intro a b hab
  rcases lt_trichotomy (r ⊥ (middle a) n) (r ⊥ (middle b) n) with hlt | heq | hgt
  · exact hlt
  · exact (hn (left_eq_fixed h hab (lower_middle a) (middle_lt hab) heq).1).elim
  · have ha : StrictAnti (fun a : I => r ⊥ (middle a) n) := by
      intro u v huv
      have heng := h.left_lt (lower_middle a) (middle_lt hab)
        (lower_middle u) (middle_lt huv) n n
      have hne := (h.left_eq (lower_middle a) (middle_lt hab)
        (lower_middle u) (middle_lt huv) n n).not.mp hgt.ne.symm
      exact lt_of_le_of_ne (le_of_not_gt (heng.not.mp hgt.not_gt)) (fun he => hne he.symm)
    obtain ⟨f, hf⟩ := Nat.exists_strictMono (α := I)
    exact (not_strictAnti_of_wellFoundedLT _ (ha.comp_strictMono hf)).elim

private def height (x : X) : Ordinal.{0} := Ordinal.typein ((· < ·) : X → X → Prop) x

private theorem height_lt {x y : X} : height x < height y ↔ x < y :=
  (Ordinal.typein ((· < ·) : X → X → Prop)).map_rel_iff

private theorem root_below_sup {f : I → X} (hf : StrictMono f) (a : I) :
    height (f a) < ⨆ b, height (f b) := by
  obtain ⟨b, hab⟩ := exists_gt a
  exact (height_lt.mpr (hf hab)).trans_le (Ordinal.le_iSup _ b)

private theorem root_strictly_above {f : I → X} (hf : StrictMono f) {o : Ordinal.{0}}
    (ho : o < ⨆ b, height (f b)) :
    ∃ a : I, ∀ b > a, o < height (f b) := by
  obtain ⟨a, ha⟩ := Ordinal.lt_iSup_iff.mp ho
  exact ⟨a, fun b hb => ha.trans (height_lt.mpr (hf hb))⟩

end

end OMA.Mo265148

namespace OMA.Mo265148

private abbrev Spine := Points ℵ₁

section
variable {X : Type} [LinearOrder X] [WellFoundedLT X]
variable {r : Frame Spine → Frame Spine → ℕ → X}

private abbrev LLabel (r : Frame Spine → Frame Spine → ℕ → X) :=
  {i : ℕ // LeftFixed r i ∧ ¬ RightFixed r i}

private abbrev RLabel (r : Frame Spine → Frame Spine → ℕ → X) :=
  {i : ℕ // RightFixed r i ∧ ¬ LeftFixed r i}

private noncomputable def supL (r : Frame Spine → Frame Spine → ℕ → X) (i : LLabel r) : Ordinal.{0} :=
  ⨆ a : Spine, height (r (middle a) ⊤ i)

private noncomputable def supR (r : Frame Spine → Frame Spine → ℕ → X) (i : RLabel r) : Ordinal.{0} :=
  ⨆ a : Spine, height (r ⊥ (middle a) i)

private def selectedGood (r : Frame Spine → Frame Spine → ℕ → X) (a : Spine) : Prop :=
  ∀ (i : RLabel r) (j : LLabel r), supL r j < supR r i →
    supL r j < height (r ⊥ (middle a) i)

private def selectedForward (r : Frame Spine → Frame Spine → ℕ → X) (a b : Spine) : Prop :=
  ∀ (i : RLabel r) (j : LLabel r), supR r i ≤ supL r j →
    r ⊥ (middle a) i < r (middle b) ⊤ j

private theorem bound_countable {A : Type} [Countable A] (f : A → Spine) :
    ∃ m : Spine, ∀ a, f a < m :=
  strict_bound Cardinal.isRegular_aleph_one
    ((Cardinal.mk_le_aleph0_iff.mpr inferInstance).trans_lt Cardinal.aleph0_lt_aleph_one) f

private theorem one_good (h : UniformRows r) :
    ∃ b : Spine, ∀ a > b, selectedGood r a := by
  classical
  letI : Nonempty Spine := Cardinal.nonempty_ord_toType (ne_of_gt (Cardinal.aleph0_pos.trans Cardinal.aleph0_lt_aleph_one))
  letI : NoMaxOrder Spine := Cardinal.noMaxOrder Cardinal.aleph0_lt_aleph_one.le
  have H (p : {p : RLabel r × LLabel r // supL r p.2 < supR r p.1}) :
      ∃ a : Spine, ∀ b > a, supL r p.1.2 < height (r ⊥ (middle b) p.1.1) :=
    root_strictly_above (rightRoot_strict h p.1.1.2.2) p.2
  choose f hf using H
  obtain ⟨a, ha⟩ := bound_countable f
  exact ⟨a, fun b hb i j hij => hf ⟨(i,j), hij⟩ b ((ha _).trans hb)⟩

private theorem one_forward (h : UniformRows r) (a : Spine) :
    ∃ b : Spine, ∀ b' > b, selectedForward r a b' := by
  classical
  letI : Nonempty Spine := Cardinal.nonempty_ord_toType (ne_of_gt (Cardinal.aleph0_pos.trans Cardinal.aleph0_lt_aleph_one))
  letI : NoMaxOrder Spine := Cardinal.noMaxOrder Cardinal.aleph0_lt_aleph_one.le
  have H (p : {p : RLabel r × LLabel r // supR r p.1 ≤ supL r p.2}) :
      ∃ u : Spine, ∀ v > u, r ⊥ (middle a) p.1.1 < r (middle v) ⊤ p.1.2 := by
    have hs := (root_below_sup (rightRoot_strict h p.1.1.2.2) a).trans_le p.2
    obtain ⟨u, hu⟩ := root_strictly_above (leftRoot_strict h p.1.2.2.2) hs
    exact ⟨u, fun v hv => height_lt.mp (hu v hv)⟩
  choose f hf using H
  obtain ⟨b, hb⟩ := bound_countable f
  exact ⟨b, fun v hv i j hij => hf ⟨(i,j), hij⟩ v ((hb _).trans hv)⟩

private def usedPoints (r : Frame Spine → Frame Spine → ℕ → X) (s : Finset Spine) : Set X :=
    (⋃ a : s, vertex r a) ∪ (⋃ p : s × s, edge r p.1 p.2)

private theorem used_countable (r : Frame Spine → Frame Spine → ℕ → X) (s : Finset Spine) :
    (usedPoints r s).Countable :=
  (Set.countable_iUnion fun a : s => vertex_countable r a).union
    (Set.countable_iUnion fun p : s × s => edge_countable r p.1 p.2)

private def IsNext (r : Frame Spine → Frame Spine → ℕ → X) (s : Finset Spine) (b : Spine) : Prop :=
  (∀ a ∈ s, a < b ∧ selectedForward r a b) ∧ selectedGood r b ∧
    (∀ x ∈ usedPoints r s, x ∈ vertex r b → x ∈ core r) ∧
    ∀ a ∈ s, ∀ x ∈ usedPoints r s, x ∈ edge r a b → x ∈ leftRoot r a

-- Every next point can avoid the countably many conflicts with previously chosen supports.
private theorem next_exists (h : UniformRows r) (s : Finset Spine) : ∃ b, IsNext r s b := by
  classical
  let U := usedPoints r s
  let F : Set Spine := {b | ∃ x ∈ U, x ∉ core r ∧ x ∈ vertex r b} ∪
    ⋃ a : s, {b | a.val < b ∧ ∃ x ∈ U, x ∉ leftRoot r a ∧ x ∈ edge r a b}
  have hF : F.Countable :=
    (forbidden_vertex h (used_countable r s)).union
      (Set.countable_iUnion fun a : s => forbidden_edge h a (used_countable r s))
  letI : Countable F := hF.to_subtype
  obtain ⟨b₀, hb₀⟩ := bound_countable (fun a : F => a.val)
  obtain ⟨b₁, hb₁⟩ := one_good h
  have HH (a : s) := one_forward h a.val
  choose threshold ht using HH
  obtain ⟨b₂, hb₂⟩ := bound_countable threshold
  obtain ⟨b₃, hb₃⟩ := bound_countable (fun a : s => a.val)
  letI : NoMaxOrder Spine := Cardinal.noMaxOrder Cardinal.aleph0_lt_aleph_one.le
  obtain ⟨b, hb⟩ := exists_gt (max (max b₀ b₁) (max b₂ b₃))
  have ha₀ : b₀ < b := ((le_max_left _ _).trans (le_max_left _ _)).trans_lt hb
  have ha₁ : b₁ < b := ((le_max_right _ _).trans (le_max_left _ _)).trans_lt hb
  have ha₂ : b₂ < b := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hb
  have ha₃ : b₃ < b := ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hb
  have fb : b ∉ F := fun hfb => lt_irrefl b ((hb₀ ⟨b,hfb⟩).trans ha₀)
  refine ⟨b, fun a ha => ⟨(hb₃ ⟨a, ha⟩).trans ha₃, ht ⟨a, ha⟩ b ((hb₂ ⟨a, ha⟩).trans ha₂)⟩,
    hb₁ b ha₁, ?_, ?_⟩
  · intro x hx hv
    by_contra hn
    exact fb (Or.inl ⟨x, hx, hn, hv⟩)
  · intro a ha x hx hy
    by_contra hn
    exact fb (Or.inr (Set.mem_iUnion.mpr ⟨⟨a,ha⟩, (hb₃ ⟨a,ha⟩).trans ha₃, x, hx, hn, hy⟩))

private theorem selectSpine (h : UniformRows r) :
    ∃ f : ℕ ↪o Spine, ∀ n, IsNext r ((Finset.range n).map f.toEmbedding) (f n) := by
  classical
  let next (s : Finset Spine) := Classical.choose (next_exists h s)
  have hn (s : Finset Spine) : IsNext r s (next s) := Classical.choose_spec (next_exists h s)
  let history : ℕ → Finset Spine := Nat.rec ∅ (fun _ s => insert (next s) s)
  let f (n : ℕ) := next (history n)
  have hh (n : ℕ) : history (n + 1) = insert (f n) (history n) := rfl
  have hm (i n : ℕ) (h : i < n) : f i ∈ history n := by
    induction n with
    | zero => omega
    | succ n ih =>
      rw [hh]
      by_cases hib : i = n
      · simp [hib]
      · exact Finset.mem_insert_of_mem (ih (by omega))
  let g := OrderEmbedding.ofStrictMono f (fun i j hij => ((hn (history j)).1 _ (hm i j hij)).1)
  have hx (n : ℕ) : history n = (Finset.range n).map g.toEmbedding := by
    induction n with
    | zero => rfl
    | succ n ih => rw [hh, Finset.range_add_one, Finset.map_insert, ih]; rfl
  exact ⟨g, fun n => hx n ▸ hn (history n)⟩

end

end OMA.Mo265148

namespace OMA.Mo265148

private inductive SupportTag
  | point (i : ℕ)
  | pair (i j : ℕ) (h : i < j)

private theorem tag_countable : Countable SupportTag := by
  apply Function.Injective.countable (f := fun t => match t with
    | .point i => Sum.inl i
    | .pair i j _ => Sum.inr (i,j))
  intro a b h
  all_goals cases a <;> cases b <;> simp_all

private def SupportTag.last : SupportTag → ℕ
  | .point i => i
  | .pair _ j _ => j

private def SupportTag.locations {X : Type} [DecidableEq X] (p : ℕ → X) : SupportTag → Finset X
  | .point i => {p i}
  | .pair i j _ => {p i, p j}

section
variable {X : Type} [LinearOrder X] [WellFoundedLT X]
variable {r : Frame Spine → Frame Spine → ℕ → X}

private def piece (r : Frame Spine → Frame Spine → ℕ → X) (f : ℕ → Spine) :
    SupportTag → Set X
  | .point i => vertex r (f i) \ core r
  | .pair i j _ => privateEdge r (f i) (f j)

private theorem piece_countable (r : Frame Spine → Frame Spine → ℕ → X)
    (f : ℕ → Spine) (t : SupportTag) : (piece r f t).Countable := by
  cases t with
  | point i => exact (vertex_countable r (f i)).mono Set.sdiff_subset
  | pair i j _ => exact (edge_countable r (f i) (f j)).mono Set.sdiff_subset

private theorem piece_not_core (f : ℕ → Spine) (t : SupportTag) {x : X}
    (hx : x ∈ piece r f t) : x ∉ core r := by
  cases t with
  | point i => exact hx.2
  | pair i j _ => exact fun hc => hx.2 (Or.inl (Or.inl (core_left r (f i) hc)))

-- A noncore element has a unique support of size one or two after thinning.
private theorem piece_disjoint (h : UniformRows r) (f : ℕ ↪o Spine)
    (hf : ∀ n, IsNext r ((Finset.range n).map f.toEmbedding) (f n)) :
    Pairwise (fun t u => Disjoint (piece r f t) (piece r f u)) := by
  classical
  have memHist {i n : ℕ} (hi : i < n) :
      f i ∈ (Finset.range n).map f.toEmbedding :=
    Finset.mem_map.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩
  have earlier {t : SupportTag} {n : ℕ} (ht : t.last < n) {x : X}
      (hx : x ∈ piece r f t) : x ∈ usedPoints r ((Finset.range n).map f.toEmbedding) := by
    cases t with
    | point i => exact Or.inl (Set.mem_iUnion.mpr ⟨⟨f i, memHist ht⟩, hx.1⟩)
    | pair i j hij =>
      exact Or.inr (Set.mem_iUnion.mpr ⟨(⟨f i, memHist (hij.trans ht)⟩,
        ⟨f j, memHist ht⟩), hx.1⟩)
  have distinguish {t u : SupportTag} (htu : t.last < u.last) {x : X}
      (ht : x ∈ piece r f t) (hu : x ∈ piece r f u) : False := by
    cases u with
    | point j => exact hu.2 ((hf j).2.2.1 x (earlier htu ht) hu.1)
    | pair i j hij =>
      exact hu.2 (Or.inl (Or.inl ((hf j).2.2.2 _ (memHist hij) x (earlier htu ht) hu.1)))
  intro t u ht
  apply Set.disjoint_left.mpr
  intro x hx hy
  rcases lt_trichotomy t.last u.last with hlt | heq | hgt
  · exact distinguish hlt hx hy
  · cases t with
    | point i =>
      cases u with
      | point j => exact ht (congrArg SupportTag.point heq : _)
      | pair j k hjk =>
        change i = k at heq
        subst k
        exact hy.2 (Or.inr hx.1)
    | pair i j hij =>
      cases u with
      | point k =>
        change j = k at heq
        subst k
        exact hx.2 (Or.inr hy.1)
      | pair k l hkl =>
        change j = l at heq
        subst l
        rcases lt_trichotomy i k with hik | hik | hki
        · exact hx.2 (Or.inr (Or.inr
            (common_right_edge h (f.strictMono hik) (f.strictMono hkl) ⟨hx.1, hy.1⟩)))
        · subst k
          exact ht rfl
        · exact hx.2 (Or.inr (Or.inr
            (common_right_edge h (f.strictMono hki) (f.strictMono hij) ⟨hy.1, hx.1⟩)))
  · exact distinguish hgt hy hx

private def fullPair (r : Frame Spine → Frame Spine → ℕ → X) (a b : Spine) : Set X :=
  edge r a b ∪ (vertex r a ∪ vertex r b)

private def enlargement (r : Frame Spine → Frame Spine → ℕ → X) (f : ℕ → Spine)
    (p : ℕ → X) (u : Finset X) : Set X := by
  classical
  exact core r ∪ ⋃ t : SupportTag, if t.locations p ⊆ u then piece r f t else ∅

private theorem mem_enlargement {f : ℕ → Spine} {p : ℕ → X} {u : Finset X} {x : X} :
    x ∈ enlargement r f p u ↔
      x ∈ core r ∨ ∃ t : SupportTag, t.locations p ⊆ u ∧ x ∈ piece r f t := by
  classical
  simp only [enlargement, Set.mem_union, Set.mem_iUnion]
  apply or_congr Iff.rfl
  apply exists_congr
  intro t
  by_cases ht : t.locations p ⊆ u <;> simp [ht]

private theorem enlargement_bound {f : ℕ → Spine} (p : ℕ → X) (u : Finset X) :
    #(enlargement r f p u) ≤ ℵ₀ := by
  classical
  letI : Countable SupportTag := tag_countable
  have hcore : (core r).Countable :=
    (Set.countable_range _).mono (Set.image_subset_range _ _)
  apply Cardinal.le_aleph0_iff_set_countable.mpr
  refine (hcore.union (Set.countable_iUnion (piece_countable r f))).mono ?_
  intro x hx
  rcases mem_enlargement.mp hx with hr | ⟨t, _, ht⟩
  · exact Or.inl hr
  · exact Or.inr (Set.mem_iUnion.mpr ⟨t, ht⟩)

private theorem enlargement_inter {f : ℕ → Spine} {p : ℕ → X}
    (hd : Pairwise (fun t u => Disjoint (piece r f t) (piece r f u))) (u v : Finset X) :
    enlargement r f p u ∩ enlargement r f p v = enlargement r f p (u ∩ v) := by
  classical
  ext x
  simp only [Set.mem_inter_iff, mem_enlargement]
  constructor
  · rintro ⟨hu, hv⟩
    rcases hu with hr | ⟨s, hs, hxs⟩
    · exact Or.inl hr
    rcases hv with hr | ⟨t, ht, hxt⟩
    · exact Or.inl hr
    have he : s = t := by
      by_contra hne
      exact Set.disjoint_left.mp (hd hne) hxs hxt
    subst t
    exact Or.inr ⟨s, fun y hy => Finset.mem_inter.mpr ⟨hs hy, ht hy⟩, hxs⟩
  · rintro (hr | ⟨t, ht, hxt⟩)
    · exact ⟨Or.inl hr, Or.inl hr⟩
    exact ⟨Or.inr ⟨t, fun y hy => (Finset.mem_inter.mp (ht hy)).1, hxt⟩,
      Or.inr ⟨t, fun y hy => (Finset.mem_inter.mp (ht hy)).2, hxt⟩⟩

private theorem enlargement_empty {f : ℕ → Spine} {p : ℕ → X} :
    enlargement r f p ∅ = core r := by
  classical
  ext x
  simp only [mem_enlargement, or_iff_left_iff_imp]
  rintro ⟨t, ht, _⟩
  cases t <;> simp [SupportTag.locations] at ht

private theorem enlargement_singleton {f : ℕ → Spine} {p : ℕ → X}
    (hinj : Function.Injective p) (i : ℕ) :
    enlargement r f p {p i} = vertex r (f i) := by
  classical
  ext x
  rw [mem_enlargement]
  constructor
  · rintro (hx | ⟨t, ht, hx⟩)
    · exact Or.inl (core_left r (f i) hx)
    cases t with
    | point j =>
      have : j = i := hinj (Finset.mem_singleton.mp (ht (Finset.mem_singleton_self _)))
      exact this ▸ hx.1
    | pair j k hjk =>
      have hj : j = i := hinj (Finset.mem_singleton.mp (ht (by simp [SupportTag.locations])))
      have hk : k = i := hinj (Finset.mem_singleton.mp (ht (by simp [SupportTag.locations])))
      omega
  · intro hx
    by_cases hr : x ∈ core r
    · exact Or.inl hr
    · exact Or.inr ⟨.point i, Finset.Subset.rfl, hx, hr⟩

private theorem enlargement_pair {f : ℕ → Spine} {p : ℕ → X} (hinj : Function.Injective p)
    {i j : ℕ} (hij : i < j) :
    enlargement r f p {p i,p j} = fullPair r (f i) (f j) := by
  classical
  have hindex (k : ℕ) (hk : p k ∈ ({p i,p j} : Finset X)) : k = i ∨ k = j := by
    simpa [hinj.eq_iff] using hk
  ext x
  rw [mem_enlargement]
  constructor
  · rintro (hr | ⟨t, ht, hx⟩)
    · exact Or.inr (Or.inl (Or.inl (core_left r (f i) hr)))
    cases t with
    | point k =>
      rcases hindex k (ht (Finset.mem_singleton_self _)) with rfl | rfl
      · exact Or.inr (Or.inl hx.1)
      · exact Or.inr (Or.inr hx.1)
    | pair a b hab =>
      have ha := hindex a (ht (by simp [SupportTag.locations]))
      have hb := hindex b (ht (by simp [SupportTag.locations]))
      have hai : a = i := by omega
      have hbj : b = j := by omega
      subst a b
      exact Or.inl hx.1
  · intro hx
    by_cases hr : x ∈ core r
    · exact Or.inl hr
    by_cases hi : x ∈ vertex r (f i)
    · exact Or.inr ⟨.point i, by simp [SupportTag.locations], hi, hr⟩
    by_cases hj : x ∈ vertex r (f j)
    · exact Or.inr ⟨.point j, by simp [SupportTag.locations], hj, hr⟩
    exact Or.inr ⟨.pair i j hij, Finset.Subset.rfl,
      hx.elim id (fun hh => (hh.elim hi hj).elim), fun hh => hh.elim hi hj⟩

end

end OMA.Mo265148



open Cardinal Ordinal OMA.S_mo_265148
open scoped Cardinal

namespace OMA.Mo265148

private theorem sort_insert_lt {X : Type} [LinearOrder X] {x : X} {s : Finset X}
    (h : ∀ y ∈ s, x < y) :
    (insert x s).sort (· ≤ ·) = x :: s.sort (· ≤ ·) :=
  Finset.sort_insert _ (fun y hy => (h y hy).le) (fun hx => lt_irrefl x (h x hx))

private theorem sort_two {X : Type} [LinearOrder X] {a b : X} (hab : a < b) :
    ({a, b} : Finset X).sort (· ≤ ·) = [a, b] := by
  rw [sort_insert_lt (by simpa), Finset.sort_singleton]

private theorem sort_three {X : Type} [LinearOrder X] {a b c : X} (hab : a < b) (hbc : b < c) :
    ({a, b, c} : Finset X).sort (· ≤ ·) = [a, b, c] := by
  rw [sort_insert_lt (by simp [hab, hab.trans hbc]), sort_two hbc]

private theorem sort_four {X : Type} [LinearOrder X] {a b c d : X}
    (hab : a < b) (hbc : b < c) (hcd : c < d) :
    ({a, b, c, d} : Finset X).sort (· ≤ ·) = [a, b, c, d] := by
  rw [sort_insert_lt (by simp [hab, hab.trans hbc, hab.trans (hbc.trans hcd)]), sort_three hbc hcd]

private abbrev BinaryLex (I : Type) := Lex (I → Bool)

private noncomputable def firstSplit {I : Type} [LinearOrder I] [WellFoundedLT I] [Nonempty I]
    (x y : BinaryLex I) : I := by
  classical
  exact if h : (ofLex x) ≠ (ofLex y) then
    wellFounded_lt.min {i | ofLex x i ≠ ofLex y i} (Function.ne_iff.mp h)
  else Classical.choice ‹Nonempty I›

private theorem split_comm {I : Type} [LinearOrder I] [WellFoundedLT I] [Nonempty I]
    (x y : BinaryLex I) : firstSplit x y = firstSplit y x := by
  classical
  by_cases h : ofLex x = ofLex y
  · simp [firstSplit, h]
  have hset : {i | ofLex x i ≠ ofLex y i} = {i | ofLex y i ≠ ofLex x i} := by
    ext i
    exact ne_comm
  rw [firstSplit, dif_pos h, firstSplit, dif_pos (Ne.symm h)]
  congr 1

private theorem split_eq {I : Type} [LinearOrder I] [WellFoundedLT I] [Nonempty I]
    {x y : BinaryLex I} {i : I} (hi : ofLex x i < ofLex y i)
    (hprev : ∀ j < i, ofLex x j = ofLex y j) :
    firstSplit x y = i := by
  classical
  have hxy : ofLex x ≠ ofLex y := fun h => hi.ne (congrFun h i)
  rw [firstSplit, dif_pos hxy]
  apply wellFounded_lt.min_eq_of_forall_not_lt
  · exact hi.ne
  · exact fun j hj h => hj (hprev j h)

private theorem split_spec {I : Type} [LinearOrder I] [WellFoundedLT I] [Nonempty I]
    {x y : BinaryLex I} (h : x < y) :
    (∀ i < firstSplit x y, ofLex x i = ofLex y i) ∧
    ofLex x (firstSplit x y) < ofLex y (firstSplit x y) := by
  obtain ⟨i, hprev, hi⟩ := h
  rw [split_eq hi hprev]
  exact ⟨hprev, hi⟩

private theorem split_triple {I : Type} [LinearOrder I] [WellFoundedLT I] [Nonempty I]
    {a b c : BinaryLex I} (hab : a < b) (hbc : b < c) :
    firstSplit a b ≠ firstSplit b c ∧
    firstSplit a c = min (firstSplit a b) (firstSplit b c) := by
  obtain ⟨hp, hs⟩ := split_spec hab
  obtain ⟨hq, ht⟩ := split_spec hbc
  have hne : firstSplit a b ≠ firstSplit b c := by
    intro h
    rw [← h] at ht
    have htt := hs.trans ht
    generalize ofLex a (firstSplit a b) = A at hs
    generalize ofLex b (firstSplit a b) = B at hs ht
    generalize ofLex c (firstSplit a b) = C at ht
    cases A <;> cases B <;> cases C <;> simp_all [Bool.lt_iff]
  refine ⟨hne, ?_⟩
  rcases hne.lt_or_gt with hd | hd
  · rw [min_eq_left hd.le]
    exact split_eq (hq _ hd ▸ hs) (fun i hi => (hp i hi).trans (hq i (hi.trans hd)))
  · rw [min_eq_right hd.le]
    exact split_eq ((hp _ hd).symm ▸ ht) (fun i hi => (hp i (hi.trans hd)).trans (hq i hi))

private noncomputable def binaryCode (σ : Cardinal.{0}) :
    Points (2 ^ σ) ≃ BinaryLex (Points σ) :=
  Classical.choice (Cardinal.eq.mp (by
    change #(Points (2 ^ σ)) = #(Points σ → Bool)
    rw [mk_ord_toType, Cardinal.mk_arrow, Cardinal.lift_id, Cardinal.lift_id,
      Cardinal.mk_bool, mk_ord_toType]))

private noncomputable def pairColor {I : Type} [LinearOrder I] [WellFoundedLT I] [Nonempty I]
    (s : Finset (BinaryLex I)) : I :=
  match s.sort (· ≤ ·) with
  | a :: b :: [] => firstSplit a b
  | _ => Classical.choice ‹Nonempty I›

private theorem pairColor_pair {I : Type} [LinearOrder I] [WellFoundedLT I] [Nonempty I]
    {a b : BinaryLex I} (h : a ≠ b) : pairColor {a, b} = firstSplit a b := by
  classical
  letI : DecidableEq (BinaryLex I) := LinearOrder.toDecidableEq
  rcases h.lt_or_gt with h | h
  · simp [pairColor, sort_two h]
  · have hsort : ({b,a} : Finset (BinaryLex I)).sort (· ≤ ·) = [b,a] := sort_two h
    have hvalue : pairColor ({b,a} : Finset (BinaryLex I)) = firstSplit b a := by
      unfold pairColor
      rw [hsort]
    exact (congrArg pairColor (by ext x; simp [or_comm])).trans (hvalue.trans (split_comm b a))

private theorem no_mono_pair_triangle {I : Type} [LinearOrder I] [WellFoundedLT I] [Nonempty I]
    {a b c : BinaryLex I} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (he₁ : pairColor {a, b} = pairColor {a, c})
    (he₂ : pairColor {a, b} = pairColor {b, c}) : False := by
  classical
  have diff {x y : BinaryLex I} (h : x ≠ y) :
      ofLex x (firstSplit x y) ≠ ofLex y (firstSplit x y) := by
    rcases h.lt_or_gt with h | h
    · exact (split_spec h).2.ne
    · rw [split_comm]
      exact (split_spec h).2.ne.symm
  simp only [pairColor_pair hab, pairColor_pair hbc, pairColor_pair hac] at he₁ he₂
  have d₁ := diff hab
  have d₂ := diff hac
  have d₃ := diff hbc
  rw [← he₁] at d₂
  rw [← he₂] at d₃
  generalize ofLex a (firstSplit a b) = A at d₁ d₂
  generalize ofLex b (firstSplit a b) = B at d₁ d₃
  generalize ofLex c (firstSplit a b) = C at d₂ d₃
  cases A <;> cases B <;> cases C <;> simp_all

private noncomputable def tripleColor {I C : Type} [LinearOrder I] [WellFoundedLT I] [Nonempty I]
    (fallback : C) (q : Finset I → C) (s : Finset (BinaryLex I)) : Prop × C :=
  match s.sort (· ≤ ·) with
  | a :: b :: c :: [] =>
    (firstSplit a b < firstSplit b c, q {firstSplit a b, firstSplit b c})
  | _ => (False, fallback)

private theorem tripleColor_value {I C : Type} [LinearOrder I] [WellFoundedLT I] [Nonempty I]
    {a b c : BinaryLex I} (hab : a < b) (hbc : b < c) (fallback : C) (q : Finset I → C) :
    tripleColor fallback q {a, b, c} =
    (firstSplit a b < firstSplit b c, q {firstSplit a b, firstSplit b c}) := by
  simp [tripleColor, sort_three hab hbc]

private theorem no_mono_triple_four {I C : Type} [LinearOrder I] [WellFoundedLT I] [Nonempty I]
    (fallback : C) (q : Finset I → C)
    (hq : ∀ {a b c : I}, a ≠ b → b ≠ c → a ≠ c →
      q {a, b} = q {a, c} → q {a, b} = q {b, c} → False)
    {a b c d : BinaryLex I} (hab : a < b) (hbc : b < c) (hcd : c < d)
    (h₁ : tripleColor fallback q {a, b, c} = tripleColor fallback q {b, c, d})
    (h₂ : tripleColor fallback q {a, b, c} = tripleColor fallback q {a, b, d})
    (h₃ : tripleColor fallback q {a, b, c} = tripleColor fallback q {a, c, d}) : False := by
  rw [tripleColor_value hab hbc, tripleColor_value hbc hcd] at h₁
  rw [tripleColor_value hab hbc, tripleColor_value hab (hbc.trans hcd)] at h₂
  rw [tripleColor_value hab hbc, tripleColor_value (hab.trans hbc) hcd] at h₃
  let x := firstSplit a b
  let y := firstSplit b c
  let z := firstSplit c d
  have hxy := (split_triple hab hbc).1
  have hyz := (split_triple hbc hcd).1
  have he := congrArg Prod.fst h₁
  change (x < y) = (y < z) at he
  have hpair := congrArg Prod.snd h₁
  change q {x, y} = q {y, z} at hpair
  rcases hxy.lt_or_gt with hl | hl
  · have hu : y < z := he.mp hl
    have hsz := congrArg Prod.snd h₃
    rw [(split_triple hab hbc).2, min_eq_left hl.le] at hsz
    exact hq hl.ne hu.ne (hl.trans hu).ne hsz hpair
  · have hu : z < y := lt_of_le_of_ne (le_of_not_gt (he ▸ hl.not_gt)) hyz.symm
    have hsz := congrArg Prod.snd h₂
    rw [(split_triple hbc hcd).2, min_eq_right hu.le] at hsz
    exact hq hl.ne.symm hu.ne.symm (hu.trans hl).ne.symm hsz hpair

end OMA.Mo265148

namespace OMA.Mo265148

private noncomputable def quadrupleColor {I C : Type}
    [LinearOrder I] [WellFoundedLT I] [Nonempty I]
    (fallback : C) (q : Finset I → C) (s : Finset (BinaryLex I)) : Prop × Prop × C :=
  match s.sort (· ≤ ·) with
  | a :: b :: c :: d :: [] =>
    let x := firstSplit a b
    let y := firstSplit b c
    let z := firstSplit c d
    (x < y, y < z, q {x, y, z})
  | _ => (False, False, fallback)

private theorem quadrupleColor_value {I C : Type}
    [LinearOrder I] [WellFoundedLT I] [Nonempty I]
    {a b c d : BinaryLex I} (hab : a < b) (hbc : b < c) (hcd : c < d)
    (fallback : C) (q : Finset I → C) :
    quadrupleColor fallback q {a, b, c, d} =
      (firstSplit a b < firstSplit b c, firstSplit b c < firstSplit c d,
        q {firstSplit a b, firstSplit b c, firstSplit c d}) := by
  simp [quadrupleColor, sort_four hab hbc hcd]

private theorem no_mono_quad_five {I C : Type}
    [LinearOrder I] [WellFoundedLT I] [Nonempty I]
    (fallback : C) (q : Finset I → C)
    (hq : ∀ {x y z w : I}, x ≠ y → x ≠ z → x ≠ w → y ≠ z → y ≠ w → z ≠ w →
      q {x, y, z} = q {y, z, w} → q {x, y, z} = q {x, y, w} →
      q {x, y, z} = q {x, z, w} → False)
    {a b c d e : BinaryLex I} (hab : a < b) (hbc : b < c) (hcd : c < d) (hde : d < e)
    (h₁ : quadrupleColor fallback q {a, b, c, d} = quadrupleColor fallback q {b, c, d, e})
    (h₂ : quadrupleColor fallback q {a, b, c, d} = quadrupleColor fallback q {a, b, c, e})
    (h₃ : quadrupleColor fallback q {a, b, c, d} = quadrupleColor fallback q {a, b, d, e})
    (h₄ : quadrupleColor fallback q {a, b, c, d} = quadrupleColor fallback q {a, c, d, e}) :
    False := by
  rw [quadrupleColor_value hab hbc hcd, quadrupleColor_value hbc hcd hde] at h₁
  rw [quadrupleColor_value hab hbc hcd, quadrupleColor_value hab hbc (hcd.trans hde)] at h₂
  rw [quadrupleColor_value hab hbc hcd, quadrupleColor_value hab (hbc.trans hcd) hde] at h₃
  rw [quadrupleColor_value hab hbc hcd, quadrupleColor_value (hab.trans hbc) hcd hde] at h₄
  let x := firstSplit a b
  let y := firstSplit b c
  let z := firstSplit c d
  let w := firstSplit d e
  have nxy : x ≠ y := (split_triple hab hbc).1
  have nyz : y ≠ z := (split_triple hbc hcd).1
  have nzw : z ≠ w := (split_triple hcd hde).1
  have hs₁ : (x < y) = (y < z) := congrArg Prod.fst h₁
  have hs₂ : (y < z) = (z < w) := congrArg (fun p => p.2.1) h₁
  have hc₁ : q {x,y,z} = q {y,z,w} := congrArg (fun p => p.2.2) h₁
  have hc₂ := congrArg (fun p => p.2.2) h₂
  have hc₃ := congrArg (fun p => p.2.2) h₃
  have hc₄ := congrArg (fun p => p.2.2) h₄
  rcases nxy.lt_or_gt with hl | hl
  · have hy : y < z := hs₁ ▸ hl
    have hz : z < w := hs₂ ▸ hy
    rw [(split_triple hbc hcd).2, min_eq_left hy.le] at hc₃
    rw [(split_triple hab hbc).2, min_eq_left hl.le] at hc₄
    exact hq hl.ne (hl.trans hy).ne (hl.trans (hy.trans hz)).ne hy.ne (hy.trans hz).ne hz.ne
      hc₁ hc₃ hc₄
  · have hy : z < y := lt_of_le_of_ne (le_of_not_gt (hs₁ ▸ hl.not_gt)) nyz.symm
    have hz : w < z := lt_of_le_of_ne (le_of_not_gt (hs₂ ▸ hy.not_gt)) nzw.symm
    rw [(split_triple hcd hde).2, min_eq_right hz.le] at hc₂
    rw [(split_triple hbc hcd).2, min_eq_right hy.le] at hc₃
    exact hq hl.ne.symm (hy.trans hl).ne.symm (hz.trans (hy.trans hl)).ne.symm hy.ne.symm
      (hz.trans hy).ne.symm hz.ne.symm hc₁ hc₂ hc₃

end OMA.Mo265148

namespace OMA.Mo265148

private theorem mapped_preimage {A B : Type} [DecidableEq B] {f : A ↪ B} {s : Finset B}
    (h : ∀ x ∈ s, x ∈ Set.range f) : (s.preimage f f.injective.injOn).map f = s := by
  ext x
  constructor
  · rintro hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
    exact Finset.mem_preimage.mp hy
  · intro hx
    obtain ⟨y, rfl⟩ := h x hx
    exact Finset.mem_map.mpr ⟨y, Finset.mem_preimage.mpr hx, rfl⟩

private theorem three_card {A : Type} [DecidableEq A] {a b c : A}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : ({a,b,c} : Finset A).card = 3 := by
  rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc]

private theorem four_card {A : Type} [DecidableEq A] {a b c d : A}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
    (hcd : c ≠ d) : ({a,b,c,d} : Finset A).card = 4 := by
  rw [Finset.card_insert_of_notMem (by simp [hab, hac, had]), three_card hbc hbd hcd]

private noncomputable def stageThree (θ : Cardinal.{0}) [Nonempty (Points θ)]
    [Nonempty (Points (2 ^ θ))] (s : Finset (Points ((2 : Cardinal.{0}) ^ ((2 : Cardinal.{0}) ^ θ)))) : Prop × Points θ :=
  tripleColor (Classical.choice inferInstance)
    (fun p => pairColor (p.map (binaryCode θ).toEmbedding))
    (s.map (binaryCode (2 ^ θ)).toEmbedding)

set_option maxHeartbeats 1200000 in
private theorem triple_after_embedding_bad {I Z C : Type} [LinearOrder I]
    [WellFoundedLT I] [Nonempty I] [DecidableEq Z]
    (e : Z ↪ BinaryLex I) (fallback : C) (q : Finset I → C)
    (hq : ∀ {x y z : I}, x ≠ y → y ≠ z → x ≠ z →
      q {x,y} = q {x,z} → q {x,y} = q {y,z} → False)
    {a b c d : Z} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (h₁ : tripleColor fallback q (({a,b,c} : Finset Z).map e) =
      tripleColor fallback q (({b,c,d} : Finset Z).map e))
    (h₂ : tripleColor fallback q (({a,b,c} : Finset Z).map e) =
      tripleColor fallback q (({a,b,d} : Finset Z).map e))
    (h₃ : tripleColor fallback q (({a,b,c} : Finset Z).map e) =
      tripleColor fallback q (({a,c,d} : Finset Z).map e)) : False := by
  classical
  letI : DecidableEq (BinaryLex I) := LinearOrder.toDecidableEq
  let col (s : Finset Z) := tripleColor fallback q (s.map e)
  change col {a,b,c} = col {b,c,d} at h₁
  change col {a,b,c} = col {a,b,d} at h₂
  change col {a,b,c} = col {a,c,d} at h₃
  let T := ({a,b,c,d} : Finset Z).map e
  have hcT : T.card = 4 := (Finset.card_map _).trans (four_card hab hac had hbc hbd hcd)
  let f := T.orderEmbOfFin hcT
  have H (u : Finset (BinaryLex I)) (hu : u ⊆ T) (hc : u.card = 3) :
      tripleColor fallback q u = col {a,b,c} := by
    let v := u.preimage e e.injective.injOn
    have hv : v.map e = u := mapped_preimage fun x hx => by
      obtain ⟨j, hj, he⟩ := Finset.mem_map.mp (hu hx)
      exact ⟨j, he⟩
    have hvs : v ⊆ {a,b,c,d} := by
      intro x hx
      rcases Finset.mem_map.mp (hu (Finset.mem_preimage.mp hx)) with ⟨j, hj, he⟩
      exact e.injective he ▸ hj
    have hvcard : v.card = 3 := by rw [← Finset.card_map e, hv, hc]
    have hmiss : ∃ j ∈ ({a,b,c,d} : Finset _), j ∉ v := by
      by_contra! hn
      have hvle := Finset.card_le_card (show ({a,b,c,d} : Finset _) ⊆ v from hn)
      rw [four_card hab hac had hbc hbd hcd, hvcard] at hvle
      omega
    obtain ⟨j, hj, hjv⟩ := hmiss
    have hve : v = ({a,b,c,d} : Finset _).erase j := by
      apply Finset.eq_of_subset_of_card_le
      · exact fun x hx => Finset.mem_erase.mpr ⟨fun he => hjv (he ▸ hx), hvs hx⟩
      · rw [Finset.card_erase_of_mem hj, four_card hab hac had hbc hbd hcd, hvcard]
    have hvcolor : col v = col {a,b,c} := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl | rfl | rfl
      · rw [hve, Finset.erase_insert (by simp [hab, hac, had])]
        exact h₁.symm
      · rw [hve, Finset.erase_insert_of_ne hab, Finset.erase_insert (by simp [hbc, hbd])]
        exact h₃.symm
      · rw [hve, Finset.erase_insert_of_ne hac, Finset.erase_insert_of_ne hbc,
          Finset.erase_insert (by simp [hcd])]
        exact h₂.symm
      · rw [hve, Finset.erase_insert_of_ne had, Finset.erase_insert_of_ne hbd,
          Finset.erase_insert_of_ne hcd, Finset.erase_singleton]
        rfl
    change tripleColor _ q (v.map e) = _ at hvcolor
    rwa [hv] at hvcolor
  have h01 : f 0 < f 1 := f.strictMono (by decide)
  have h12 : f 1 < f 2 := f.strictMono (by decide)
  have h23 : f 2 < f 3 := f.strictMono (by decide)
  have hm (i : Fin 4) : f i ∈ T := Finset.orderEmbOfFin_mem T hcT i
  have H' (i j k : Fin 4) (hij : i < j) (hjk : j < k) :
      tripleColor fallback q {f i, f j, f k} =
        col {a,b,c} :=
    H _ (by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl <;> exact hm _)
      (three_card (f.strictMono hij).ne (f.strictMono (hij.trans hjk)).ne (f.strictMono hjk).ne)
  have HH := H' 0 1 2 (by decide) (by decide)
  exact no_mono_triple_four _ q hq h01 h12 h23
    (HH.trans (H' 1 2 3 (by decide) (by decide)).symm)
    (HH.trans (H' 0 1 3 (by decide) (by decide)).symm)
    (HH.trans (H' 0 2 3 (by decide) (by decide)).symm)

private theorem stageThree_bad (θ : Cardinal.{0}) [Nonempty (Points θ)]
    [Nonempty (Points (2 ^ θ))] {a b c d : Points ((2 : Cardinal.{0}) ^ ((2 : Cardinal.{0}) ^ θ))}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
    (hcd : c ≠ d)
    (h₁ : stageThree θ {a,b,c} = stageThree θ {b,c,d})
    (h₂ : stageThree θ {a,b,c} = stageThree θ {a,b,d})
    (h₃ : stageThree θ {a,b,c} = stageThree θ {a,c,d}) : False := by
  classical
  let g := (binaryCode θ).toEmbedding
  letI : DecidableEq (BinaryLex (Points θ)) := LinearOrder.toDecidableEq
  let q (s : Finset (Points (2 ^ θ))) := pairColor (s.map g)
  apply triple_after_embedding_bad (binaryCode (2 ^ θ)).toEmbedding
    (Classical.choice inferInstance) q ?_ hab hac had hbc hbd hcd h₁ h₂ h₃
  intro x y z hxy hyz hxz hxyxz hxyyz
  exact no_mono_pair_triangle (g.injective.ne hxy) (g.injective.ne hyz) (g.injective.ne hxz)
    (by simpa [q, g, Finset.map_insert, Finset.map_singleton] using hxyxz)
    (by simpa [q, g, Finset.map_insert, Finset.map_singleton] using hxyyz)

private theorem noArrowFour {θ μ : Cardinal.{0}} (hθ : ℵ₀ ≤ θ)
    (hμ : μ ≤ 2 ^ ((2 : Cardinal.{0}) ^ ((2 : Cardinal.{0}) ^ θ))) : ¬ Arrow μ ℵ₀ 4 θ := by
  classical
  let γ : Cardinal := 2 ^ θ
  let η : Cardinal.{0} := 2 ^ γ
  letI : DecidableEq (BinaryLex (Points η)) := LinearOrder.toDecidableEq
  have hγ := hθ.trans (Cardinal.cantor θ).le
  have hη := hγ.trans (Cardinal.cantor γ).le
  letI : Nonempty (Points θ) := Cardinal.nonempty_ord_toType
    (ne_of_gt (Cardinal.aleph0_pos.trans_le hθ))
  letI : Nonempty (Points γ) := Cardinal.nonempty_ord_toType
    (ne_of_gt (Cardinal.aleph0_pos.trans_le hγ))
  letI : Nonempty (Points η) := Cardinal.nonempty_ord_toType
    (ne_of_gt (Cardinal.aleph0_pos.trans_le hη))
  have hle : #(Points μ) ≤ #(Points (2 ^ η)) := by simpa only [mk_ord_toType] using hμ
  obtain ⟨k⟩ : Nonempty (Points μ ↪ Points (2 ^ η)) := (Cardinal.le_def _ _).mp hle
  let g := k.trans (binaryCode η).toEmbedding
  let C := Prop × Prop × Prop × Points θ
  have hmul : (2 : Cardinal) * θ = θ :=
    Cardinal.mul_eq_right hθ (Cardinal.natCast_le_aleph0.trans hθ) (by simp)
  have hc : #C = #(Points θ) := by
    simp only [C, Cardinal.mk_prod, Cardinal.lift_id, Cardinal.mk_Prop, Cardinal.mk_ord_toType, hmul]
  let code : C ≃ Points θ := Classical.choice (Cardinal.eq.mp hc)
  let fallback : Prop × Points θ := (False, Classical.choice inferInstance)
  let col := quadrupleColor fallback (stageThree θ)
  intro hArrow
  obtain ⟨E, hE, hhom⟩ := hArrow (fun u => code (col (u.map g)))
  have hG : #(g '' E) = ℵ₀ := (Cardinal.mk_image_eq g.injective).trans hE
  have hInf : (g '' E).Infinite := Set.infinite_coe_iff.mp (Cardinal.aleph0_le_mk_iff.mp hG.ge)
  have homog (u v : Finset (BinaryLex (Points η)))
      (hu : OnLevel (g '' E) 4 u) (hv : OnLevel (g '' E) 4 v) : col u = col v := by
    let u' := u.preimage g g.injective.injOn
    let v' := v.preimage g g.injective.injOn
    have hu' : u'.map g = u := mapped_preimage fun x hx => by
      obtain ⟨y, hy, he⟩ := hu.2 hx
      exact ⟨y, he⟩
    have hv' : v'.map g = v := mapped_preimage fun x hx => by
      obtain ⟨y, hy, he⟩ := hv.2 hx
      exact ⟨y, he⟩
    have sub {s : Finset (BinaryLex (Points η))} (hs : (s : Set _) ⊆ g '' E) :
        ((s.preimage g g.injective.injOn : Finset (Points μ)) : Set _) ⊆ E := by
      intro x hx
      obtain ⟨y, hy, he⟩ := hs (Finset.mem_preimage.mp hx)
      exact g.injective he ▸ hy
    have hx := hhom u' v'
      ⟨by rw [← Finset.card_map g, hu', hu.1], sub hu.2⟩
      ⟨by rw [← Finset.card_map g, hv', hv.1], sub hv.2⟩
    exact code.injective (by simpa [hu', hv'] using hx)
  obtain ⟨T, hT, hcard⟩ := hInf.exists_subset_card_eq 5
  let f := T.orderEmbOfFin hcard
  have H (i j k l : Fin 5) (h₁ : i < j) (h₂ : j < k) (h₃ : k < l) :
      OnLevel (g '' E) 4 {f i, f j, f k, f l} := by
    refine ⟨four_card (f.strictMono h₁).ne (f.strictMono (h₁.trans h₂)).ne
      (f.strictMono (h₁.trans (h₂.trans h₃))).ne (f.strictMono h₂).ne
      (f.strictMono (h₂.trans h₃)).ne (f.strictMono h₃).ne, ?_⟩
    intro x hx
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> exact hT (Finset.orderEmbOfFin_mem T hcard _)
  have H₀ := H 0 1 2 3 (by decide) (by decide) (by decide)
  exact no_mono_quad_five _ (stageThree θ) (stageThree_bad θ)
    (f.strictMono (by decide : (0 : Fin 5) < 1))
    (f.strictMono (by decide : (1 : Fin 5) < 2))
    (f.strictMono (by decide : (2 : Fin 5) < 3))
    (f.strictMono (by decide : (3 : Fin 5) < 4))
    (homog _ _ H₀ (H 1 2 3 4 (by decide) (by decide) (by decide)))
    (homog _ _ H₀ (H 0 1 2 4 (by decide) (by decide) (by decide)))
    (homog _ _ H₀ (H 0 1 3 4 (by decide) (by decide) (by decide)))
    (homog _ _ H₀ (H 0 2 3 4 (by decide) (by decide) (by decide)))

end OMA.Mo265148



open Cardinal Ordinal OMA.S_mo_265148
open scoped Cardinal

namespace OMA.Mo265148

private noncomputable def rangeIso {L X Y : Type} [LinearOrder X] [LinearOrder Y]
    (F : L → X) (G : L → Y) (h : ∀ i j, F i < F j ↔ G i < G j) :
    Set.range F ≃o Set.range G := by
  classical
  let I (x : Set.range F) : L := Classical.choose x.2
  have hI (x : Set.range F) : F (I x) = x := Classical.choose_spec x.2
  let e (x : Set.range F) : Set.range G := ⟨G (I x), I x, rfl⟩
  have he (i : L) : e ⟨F i, i, rfl⟩ = ⟨G i, i, rfl⟩ := by
    apply Subtype.ext
    exact le_antisymm
      (le_of_not_gt (fun hp => Eq.not_lt (hI ⟨F i, i, rfl⟩).symm ((h i _).mpr hp)))
      (le_of_not_gt (fun hp => Eq.not_lt (hI ⟨F i, i, rfl⟩) ((h _ i).mpr hp)))
  have hl (x y : Set.range F) : e x < e y ↔ x < y := by
    change G (I x) < G (I y) ↔ x.val < y.val
    rw [← h, hI, hI]
  have hinj : Function.Injective e := fun x y heq =>
    le_antisymm (le_of_not_gt fun hp => Eq.not_lt heq.symm ((hl _ _).mpr hp))
      (le_of_not_gt fun hp => Eq.not_lt heq ((hl _ _).mpr hp))
  have hsurj : Function.Surjective e := by
    rintro ⟨y, i, rfl⟩
    exact ⟨⟨F i, i, rfl⟩, he i⟩
  exact { Equiv.ofBijective e ⟨hinj, hsurj⟩ with
    map_rel_iff' := by
      intro x y
      change e x ≤ e y ↔ x ≤ y
      simpa only [not_lt] using not_congr (hl y x) }

private theorem rangeIso_at {L X Y : Type} [LinearOrder X] [LinearOrder Y]
    {F : L → X} {G : L → Y} (h : ∀ i j, F i < F j ↔ G i < G j) (i : L) :
    (rangeIso F G h ⟨F i, i, rfl⟩).val = G i := by
  classical
  let j := Classical.choose (show F i ∈ Set.range F from ⟨i,rfl⟩)
  have hj : F j = F i := Classical.choose_spec (show F i ∈ Set.range F from ⟨i,rfl⟩)
  change G j = G i
  exact le_antisymm (le_of_not_gt (fun hp => Eq.not_lt hj.symm ((h i j).mpr hp)))
    (le_of_not_gt (fun hp => Eq.not_lt hj ((h j i).mpr hp)))

private theorem marks_of_iff {X : Type} [LinearOrder X] {a b p q : Set X}
    (e : a ≃o b) (hp : p ⊆ a) (hq : q ⊆ b)
    (hm : ∀ x : a, x.val ∈ p ↔ (e x).val ∈ q) :
    Carries e p q := by
  let f : p ≃o q := {
    toFun := fun x => ⟨(e ⟨x.val, hp x.2⟩).val, (hm _).mp x.2⟩
    invFun := fun y => ⟨(e.symm ⟨y.val, hq y.2⟩).val, (hm _).mpr (by simp [y.2])⟩
    left_inv := by intro x; apply Subtype.ext; exact congrArg (fun z : a => z.val) (e.symm_apply_apply _)
    right_inv := by intro y; apply Subtype.ext; exact congrArg (fun z : b => z.val) (e.apply_symm_apply _)
    map_rel_iff' := by intro x y; exact e.le_iff_le }
  exact ⟨hp, hq, f, fun _ => rfl⟩

private theorem rangeIso_marks {L X : Type} [LinearOrder X]
    {F G : L → X} (h : ∀ i j, F i < F j ↔ G i < G j) (Q : Set L) :
    Carries (rangeIso F G h) (F '' Q) (G '' Q) := by
  apply marks_of_iff (rangeIso F G h) (Set.image_subset_range _ _) (Set.image_subset_range _ _)
  intro x
  obtain ⟨i, hi⟩ := x.2
  have hfx : (rangeIso F G h x).val = G i := by
    have hx : x = ⟨F i, i, rfl⟩ := Subtype.ext hi.symm
    simpa only [← hx] using rangeIso_at h i
  constructor
  · rintro ⟨j, hj, hji⟩
    have eq : x = ⟨F j, j, rfl⟩ := Subtype.ext hji.symm
    exact ⟨j, hj, by simpa only [eq] using (rangeIso_at h j).symm⟩
  · rintro ⟨j, hj, hji⟩
    have he : rangeIso F G h x = rangeIso F G h ⟨F j, j, rfl⟩ :=
      Subtype.ext (hji.symm.trans (rangeIso_at h j).symm)
    exact ⟨j, hj, congrArg Subtype.val ((rangeIso F G h).injective he).symm⟩

private abbrev Profile := Set ((Fin 6 × ℕ) × (Fin 6 × ℕ)) × Set (Fin 3 × ℕ)

private theorem profile_card : #Profile ≤ (2 : Cardinal.{0}) ^ ℵ₀ := by
  have hp {A : Type} [Countable A] : #(Set A) ≤ (2 : Cardinal) ^ ℵ₀ := by
    rw [Cardinal.mk_set]
    exact Cardinal.power_le_power_left (by simp) (Cardinal.mk_le_aleph0_iff.mpr inferInstance)
  rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id]
  exact (mul_le_mul' hp hp).trans_eq (Cardinal.mul_eq_self
    (Cardinal.cantor ℵ₀).le)

private def rowValues {X : Type} (r : X → X → ℕ → X) (a b c : X) : Fin 6 → ℕ → X :=
  ![r a b, r a c, r b c, fun _ => a, fun _ => b, fun _ => c]

private def tripleProfile {X : Type} [LinearOrder X] (r : X → X → ℕ → X)
    (raw : Finset X → Set X) (a b c : X) : Profile :=
  ({z | rowValues r a b c z.1.1 z.1.2 < rowValues r a b c z.2.1 z.2.2},
   {z | rowValues r a b c (Fin.castLE (by decide) z.1) z.2 ∈
      (![raw {a,b}, raw {a,c}, raw {b,c}] : Fin 3 → Set X) z.1})

private noncomputable def profileColor {X : Type} [LinearOrder X] (r : X → X → ℕ → X)
    (raw : Finset X → Set X) (s : Finset X) : Profile :=
  match s.sort (· ≤ ·) with
  | a :: b :: c :: [] => tripleProfile r raw a b c
  | _ => (∅, ∅)

private theorem profileColor_triple {X : Type} [LinearOrder X] (r : X → X → ℕ → X)
    (raw : Finset X → Set X) {a b c : X} (hab : a < b) (hbc : b < c) :
    profileColor r raw {a,b,c} = tripleProfile r raw a b c := by
  simp [profileColor, sort_three hab hbc]

private theorem frameEmbedding {X : Type} [LinearOrder X] [WellFoundedLT X]
    (hX : ℵ₁ < #X) : Nonempty (Frame Spine ↪o X) := by
  have hc : #(Frame Spine) = ℵ₁ := by
    change #(Option (Option Spine)) = ℵ₁
    simp [Cardinal.mk_option, mk_ord_toType, Cardinal.add_one_eq Cardinal.aleph0_lt_aleph_one.le]
  have ht : Ordinal.type ((· < ·) : Frame Spine → Frame Spine → Prop) <
      Cardinal.ord #X := by
    rw [Cardinal.lt_ord, Ordinal.card_type, hc]
    exact hX
  obtain ⟨f⟩ := Ordinal.type_lt_iff.mp (ht.trans_le (Cardinal.ord_le_type ((· < ·) : X → X → Prop)))
  exact ⟨f.toRelEmbedding.orderEmbeddingOfLTEmbedding⟩

end OMA.Mo265148

namespace OMA.Mo265148

section
variable {X : Type} [LinearOrder X] [WellFoundedLT X]

private noncomputable def Lifted (r : X → X → ℕ → X) (e : Frame Spine ↪o X) (a b : Frame Spine) :=
  r (e a) (e b)

private noncomputable def HomProfiles (r : X → X → ℕ → X) (raw : Finset X → Set X)
    (e : Frame Spine ↪o X) : Prop :=
  ∀ ⦃a b c a' b' c'⦄, a < b → b < c → a' < b' → b' < c' →
    tripleProfile r raw (e a) (e b) (e c) = tripleProfile r raw (e a') (e b') (e c')

private theorem hom_cmp {r : X → X → ℕ → X} {raw : Finset X → Set X}
    {e : Frame Spine ↪o X} (h : HomProfiles r raw e)
    {a b c a' b' c'} (ha : a < b) (hb : b < c) (ha' : a' < b') (hb' : b' < c')
    (s t : Fin 6) (i j : ℕ) :
    rowValues r (e a) (e b) (e c) s i < rowValues r (e a) (e b) (e c) t j ↔
    rowValues r (e a') (e b') (e c') s i < rowValues r (e a') (e b') (e c') t j :=
  (congrArg (fun P : Profile => ((s,i),(t,j)) ∈ P.1) (h ha hb ha' hb')).to_iff

private theorem hom_cmp_eq {r : X → X → ℕ → X} {raw : Finset X → Set X}
    {e : Frame Spine ↪o X} (h : HomProfiles r raw e)
    {a b c a' b' c'} (ha : a < b) (hb : b < c) (ha' : a' < b') (hb' : b' < c')
    (s t : Fin 6) (i j : ℕ) :
    rowValues r (e a) (e b) (e c) s i = rowValues r (e a) (e b) (e c) t j ↔
    rowValues r (e a') (e b') (e c') s i = rowValues r (e a') (e b') (e c') t j := by
  simp only [eq_iff_le_not_lt, not_lt]
  simpa only [not_lt] using and_congr (hom_cmp h ha hb ha' hb' t s j i).not
    ((hom_cmp h ha hb ha' hb' s t i j).not)

private theorem uniform_of_profiles {r : X → X → ℕ → X} {raw : Finset X → Set X}
    {e : Frame Spine ↪o X} (h : HomProfiles r raw e) : UniformRows (Lifted r e) where
  left_eq ha hb ha' hb' i j := by simpa [rowValues, Lifted] using hom_cmp_eq h ha hb ha' hb' 0 1 i j
  right_eq ha hb ha' hb' i j := by simpa [rowValues, Lifted] using hom_cmp_eq h ha hb ha' hb' 1 2 i j
  left_lt ha hb ha' hb' i j := by simpa [rowValues, Lifted] using hom_cmp h ha hb ha' hb' 0 1 i j
  right_lt ha hb ha' hb' i j := by simpa [rowValues, Lifted] using hom_cmp h ha hb ha' hb' 1 2 i j

private abbrev Label (r : Frame Spine → Frame Spine → ℕ → X) := ℕ ⊕ (RLabel r ⊕ LLabel r)

private def pack (r : Frame Spine → Frame Spine → ℕ → X) (a b : Spine) : Label r → X
  | .inl i => r (middle a) (middle b) i
  | .inr (.inl i) => r ⊥ (middle a) i
  | .inr (.inr i) => r (middle b) ⊤ i

private theorem packed_core {r : Frame Spine → Frame Spine → ℕ → X}
    {a b : Spine} (hab : a < b) :
    pack r a b '' (Sum.inl '' {i | LeftFixed r i ∧ RightFixed r i}) = core r := by
  have equal i (hi : LeftFixed r i ∧ RightFixed r i) :
      r (middle a) (middle b) i = r ⊥ ⊤ i :=
    (hi.1 (middle_lt hab) (middle_upper b)).trans
      (hi.2 (lower_middle a) (middle_upper a)).symm
  rw [Set.image_image]
  exact Set.image_congr (fun i hi => equal i hi)

private def leftLabels (r : Frame Spine → Frame Spine → ℕ → X) : Set (Label r) :=
  (Sum.inl '' {i | LeftFixed r i}) ∪ Set.range (fun i : RLabel r => Sum.inr (Sum.inl i))

private def rightLabels (r : Frame Spine → Frame Spine → ℕ → X) : Set (Label r) :=
  (Sum.inl '' {i | RightFixed r i}) ∪ Set.range (fun i : LLabel r => Sum.inr (Sum.inr i))

private theorem packed_left {r : Frame Spine → Frame Spine → ℕ → X}
    {a b : Spine} (hab : a < b) :
    pack r a b '' leftLabels r = vertex r a := by
  ext x
  constructor
  · rintro ⟨_, (⟨i, hi, rfl⟩ | ⟨i, rfl⟩), rfl⟩
    · exact Or.inl ⟨i, hi, (hi (middle_lt hab) (middle_upper b)).symm⟩
    · exact Or.inr ⟨i, i.2.1, rfl⟩
  · rintro (⟨i, hi, hix⟩ | ⟨i, hi, hix⟩)
    · exact ⟨Sum.inl i, Or.inl ⟨i, hi, rfl⟩, (hi (middle_lt hab) (middle_upper b)).trans hix⟩
    · by_cases hl : LeftFixed r i
      · refine ⟨Sum.inl i, Or.inl ⟨i, hl, rfl⟩, ?_⟩
        exact ((hl (middle_lt hab) (middle_upper b)).trans
          (hi (lower_middle a) (middle_upper a)).symm).trans
          ((hl (lower_middle a) (middle_upper a)).symm.trans hix)
      · exact ⟨Sum.inr (Sum.inl ⟨i,hi,hl⟩), Or.inr ⟨_,rfl⟩, hix⟩

private theorem packed_right {r : Frame Spine → Frame Spine → ℕ → X}
    {a b : Spine} (hab : a < b) :
    pack r a b '' rightLabels r = vertex r b := by
  ext x
  constructor
  · rintro ⟨_, (⟨i, hi, rfl⟩ | ⟨i, rfl⟩), rfl⟩
    · exact Or.inr ⟨i, hi, hi (lower_middle a) (middle_lt hab)⟩
    · exact Or.inl ⟨i, i.2.1, rfl⟩
  · rintro (⟨i, hi, hix⟩ | ⟨i, hi, hix⟩)
    · by_cases hr : RightFixed r i
      · refine ⟨Sum.inl i, Or.inl ⟨i, hr, rfl⟩, ?_⟩
        exact ((hr (lower_middle a) (middle_lt hab)).symm.trans
          (hi (lower_middle b) (middle_upper b))).trans
          ((hr (lower_middle b) (middle_upper b)).trans hix)
      · exact ⟨Sum.inr (Sum.inr ⟨i,hi,hr⟩), Or.inr ⟨_,rfl⟩, hix⟩
    · exact ⟨Sum.inl i, Or.inl ⟨i, hi, rfl⟩, (hi (lower_middle a) (middle_lt hab)).symm.trans hix⟩

private theorem packed_range {r : Frame Spine → Frame Spine → ℕ → X} {a b : Spine}
    (hab : a < b) : Set.range (pack r a b) = fullPair r a b := by
  ext x
  constructor
  · rintro ⟨i | (i | i), rfl⟩
    · exact Or.inl ⟨i,rfl⟩
    · exact Or.inr (Or.inl (Or.inr ⟨i, i.2.1, rfl⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨i, i.2.1, rfl⟩))
  · rintro (⟨i,rfl⟩ | h | h)
    · exact ⟨Sum.inl i, rfl⟩
    · rw [← packed_left hab] at h
      exact Set.image_subset_range _ _ h
    · rw [← packed_right hab] at h
      exact Set.image_subset_range _ _ h

-- Triple profiles determine all label comparisons except those between the two added roots.
-- The choice of the sequence makes those comparisons depend only on the suprema.
private theorem packed_lt {r : X → X → ℕ → X} {raw : Finset X → Set X}
    {e : Frame Spine ↪o X} (h : HomProfiles r raw e)
    {a b c d : Spine} (hab : a < b) (hcd : c < d)
    (ha : selectedGood (Lifted r e) a) (hc : selectedGood (Lifted r e) c)
    (hf : selectedForward (Lifted r e) a b) (hg : selectedForward (Lifted r e) c d)
    (i j : Label (Lifted r e)) :
    pack (Lifted r e) a b i < pack (Lifted r e) a b j ↔
      pack (Lifted r e) c d i < pack (Lifted r e) c d j := by
  let r' := Lifted r e
  have forward (i : RLabel r') (j : LLabel r') :
      (r' ⊥ (middle a) i < r' (middle b) ⊤ j ↔ supR r' i ≤ supL r' j) ∧
      (r' (middle b) ⊤ j < r' ⊥ (middle a) i ↔ supL r' j < supR r' i) := by
    letI : Nonempty Spine := Cardinal.nonempty_ord_toType (ne_of_gt (Cardinal.aleph0_pos.trans Cardinal.aleph0_lt_aleph_one))
    letI : NoMaxOrder Spine := Cardinal.noMaxOrder Cardinal.aleph0_lt_aleph_one.le
    have backward (hs : supL r' j < supR r' i) : r' (middle b) ⊤ j < r' ⊥ (middle a) i :=
      height_lt.mp ((root_below_sup (leftRoot_strict (uniform_of_profiles h) j.2.2) b).trans
        (ha i j hs))
    exact ⟨⟨fun hh => le_of_not_gt fun hs => hh.asymm (backward hs), hf i j⟩,
      ⟨fun hh => lt_of_not_ge fun hs => hh.asymm (hf i j hs), backward⟩⟩
  have forward' (i : RLabel r') (j : LLabel r') :
      (r' ⊥ (middle c) i < r' (middle d) ⊤ j ↔ supR r' i ≤ supL r' j) ∧
      (r' (middle d) ⊤ j < r' ⊥ (middle c) i ↔ supL r' j < supR r' i) := by
    letI : Nonempty Spine := Cardinal.nonempty_ord_toType (ne_of_gt (Cardinal.aleph0_pos.trans Cardinal.aleph0_lt_aleph_one))
    letI : NoMaxOrder Spine := Cardinal.noMaxOrder Cardinal.aleph0_lt_aleph_one.le
    have backward (hs : supL r' j < supR r' i) : r' (middle d) ⊤ j < r' ⊥ (middle c) i :=
      height_lt.mp ((root_below_sup (leftRoot_strict (uniform_of_profiles h) j.2.2) d).trans
        (hc i j hs))
    exact ⟨⟨fun hh => le_of_not_gt fun hs => hh.asymm (backward hs), hg i j⟩,
      ⟨fun hh => lt_of_not_ge fun hs => hh.asymm (hg i j hs), backward⟩⟩
  have h₀ := hom_cmp h (lower_middle a) (middle_lt hab) (lower_middle c) (middle_lt hcd)
  have h₁ := hom_cmp h (middle_lt hab) (middle_upper b) (middle_lt hcd) (middle_upper d)
  rcases i with i | (i | i) <;> rcases j with j | (j | j)
  · simpa [pack, rowValues, Lifted] using h₀ 2 2 i j
  · simpa [pack, rowValues, Lifted] using h₀ 2 0 i j
  · simpa [pack, rowValues, Lifted] using h₁ 0 2 i j
  · simpa [pack, rowValues, Lifted] using h₀ 0 2 i j
  · simpa [pack, rowValues, Lifted] using h₀ 0 0 i j
  · exact (forward i j).1.trans (forward' i j).1.symm
  · simpa [pack, rowValues, Lifted] using h₁ 2 0 i j
  · exact (forward j i).2.trans (forward' j i).2.symm
  · simpa [pack, rowValues, Lifted] using h₁ 2 2 i j

end

end OMA.Mo265148

namespace OMA.Mo265148

section
variable {X : Type} [LinearOrder X] [WellFoundedLT X]

private theorem carries_iff_mem {a b p q : Set X} {e : a ≃o b} (h : Carries e p q) (x : a) :
    x.val ∈ p ↔ (e x).val ∈ q := by
  obtain ⟨hp,hq,f,hf⟩ := h
  constructor
  · intro hx
    exact (hf ⟨x,hx⟩).symm ▸ (f ⟨x,hx⟩).2
  · intro hx
    obtain ⟨z,hz⟩ := f.surjective ⟨(e x).val,hx⟩
    have he : e ⟨z.val,hp z.2⟩ = e x := Subtype.ext ((hf z).trans (congrArg Subtype.val hz))
    exact congrArg Subtype.val (e.injective he) ▸ z.2

private theorem base_pair_mask {a b c d : X} {s t : Finset X}
    (hab : a < b) (hcd : c < d)
    (h : MarkedIso (({a,b} : Finset X) : Set X) (s : Set X)
      (({c,d} : Finset X) : Set X) (t : Set X)) :
    (a ∈ s ↔ c ∈ t) ∧ (b ∈ s ↔ d ∈ t) := by
  classical
  obtain ⟨e,hm⟩ := h
  let x : (({a,b} : Finset X) : Set X) := ⟨a,by simp⟩
  let y : (({a,b} : Finset X) : Set X) := ⟨b,by simp⟩
  have hxy : (e x).val < (e y).val := e.strictMono hab
  have hx : (e x).val = c ∨ (e x).val = d := by simpa using (e x).2
  have hy : (e y).val = c ∨ (e y).val = d := by simpa using (e y).2
  have ex : (e x).val = c := by rcases hx with h | h <;> rcases hy with h' | h' <;> grind
  have ey : (e y).val = d := by rcases hy with h | h <;> grind
  exact ⟨by simpa [x,ex] using carries_iff_mem hm x,
    by simpa [y,ey] using carries_iff_mem hm y⟩

private theorem subset_pair_shape {a b : X} (hab : a ≠ b) {s : Finset X}
    (hs : s ⊆ {a,b}) :
    s = if a ∈ s then (if b ∈ s then {a,b} else {a})
      else (if b ∈ s then {b} else ∅) := by
  classical
  by_cases ha : a ∈ s <;> by_cases hb : b ∈ s <;>
    simp only [ha,hb,if_true,if_false] <;> ext x <;> constructor
  all_goals
    intro hx
    first
    | have hxy := hs hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxy
      rcases hxy with rfl | rfl <;> simp_all
    | rcases hx with rfl | rfl <;> assumption
    | simp_all
  all_goals rcases hx with rfl | rfl <;> assumption

private theorem enlarge_marked {r : Frame Spine → Frame Spine → ℕ → X}
    {f : ℕ ↪o Spine} {p : ℕ ↪o X}
    {i j k l : ℕ} (hij : i < j) (hkl : k < l)
    (h : ∀ a b, pack r (f i) (f j) a < pack r (f i) (f j) b ↔
      pack r (f k) (f l) a < pack r (f k) (f l) b)
    {s t : Finset X} (hs : s ⊆ {p i,p j}) (ht : t ⊆ {p k,p l})
    (hm : MarkedIso (({p i,p j} : Finset X) : Set X) (s : Set X)
      (({p k,p l} : Finset X) : Set X) (t : Set X)) :
    ∃ Q : Set (Label r), pack r (f i) (f j) '' Q = enlargement r f p s ∧
      pack r (f k) (f l) '' Q = enlargement r f p t := by
  classical
  obtain ⟨h₁,h₂⟩ := base_pair_mask (p.strictMono hij) (p.strictMono hkl) hm
  have hs' := subset_pair_shape ((p.strictMono hij).ne) hs
  have ht' := subset_pair_shape ((p.strictMono hkl).ne) ht
  by_cases hi : p i ∈ s <;> by_cases hj : p j ∈ s
  · have hs₀ : s = {p i,p j} := by simpa [hi,hj] using hs'
    have ht₀ : t = {p k,p l} := by simpa [h₁.mp hi,h₂.mp hj] using ht'
    exact ⟨Set.univ, by rw [hs₀, enlargement_pair p.injective hij, Set.image_univ,
      packed_range (f.strictMono hij)], by rw [ht₀, enlargement_pair p.injective hkl, Set.image_univ,
      packed_range (f.strictMono hkl)]⟩
  · have hs₀ : s = {p i} := by simpa [hi,hj] using hs'
    have ht₀ : t = {p k} := by simpa [h₁.mp hi,h₂.not.mp hj] using ht'
    exact ⟨leftLabels r, by rw [hs₀, enlargement_singleton p.injective, packed_left (f.strictMono hij)],
      by rw [ht₀, enlargement_singleton p.injective, packed_left (f.strictMono hkl)]⟩
  · have hs₀ : s = {p j} := by simpa [hi,hj] using hs'
    have ht₀ : t = {p l} := by simpa [h₁.not.mp hi,h₂.mp hj] using ht'
    exact ⟨rightLabels r, by rw [hs₀, enlargement_singleton p.injective, packed_right (f.strictMono hij)],
      by rw [ht₀, enlargement_singleton p.injective, packed_right (f.strictMono hkl)]⟩
  · have hs₀ : s = ∅ := by simpa [hi,hj] using hs'
    have ht₀ : t = ∅ := by simpa [h₁.not.mp hi,h₂.not.mp hj] using ht'
    exact ⟨Sum.inl '' {i | LeftFixed r i ∧ RightFixed r i},
      by rw [hs₀,enlargement_empty,packed_core (f.strictMono hij)],
      by rw [ht₀,enlargement_empty,packed_core (f.strictMono hkl)]⟩

private theorem raw_and_indices_labels {r : X → X → ℕ → X} {raw : Finset X → Set X}
    {e : Frame Spine ↪o X} (h : HomProfiles r raw e)
    (hrow : ∀ a b, Set.range (r a b) = raw {a,b} ∪ (({a,b} : Finset X) : Set X))
    {a b c d : Spine} (hab : a < b) (hcd : c < d) :
    let F := pack (Lifted r e) a b
    let G := pack (Lifted r e) c d
    let i : Finset X := {e (middle a),e (middle b)}
    let j : Finset X := {e (middle c),e (middle d)}
    (∃ Q : Set _, F '' Q = (i : Set X) ∧ G '' Q = (j : Set X)) ∧
    (∃ Q : Set _, F '' Q = raw i ∧ G '' Q = raw j) := by
  classical
  let fa := r (e (middle a)) (e (middle b))
  let fb := r (e (middle c)) (e (middle d))
  let u : Finset X := {e (middle a),e (middle b)}
  let v : Finset X := {e (middle c),e (middle d)}
  have hu : Set.range fa = raw u ∪ (u : Set X) := hrow _ _
  have hv : Set.range fb = raw v ∪ (v : Set X) := hrow _ _
  have frepr (S : Set X) (hS : S ⊆ Set.range fa) :
      pack (Lifted r e) a b '' (Sum.inl '' (fa ⁻¹' S)) = S := by
    rw [Set.image_image]
    exact Set.image_preimage_eq_of_subset hS
  have grepr (S : Set X) (hS : S ⊆ Set.range fb) :
      pack (Lifted r e) c d '' (Sum.inl '' (fb ⁻¹' S)) = S := by
    rw [Set.image_image]
    exact Set.image_preimage_eq_of_subset hS
  have hbase := h (middle_lt hab) (middle_upper b) (middle_lt hcd) (middle_upper d)
  have huv : fa ⁻¹' (u : Set X) = fb ⁻¹' (v : Set X) := by
    ext i
    have h₀ := hom_cmp_eq h (middle_lt hab) (middle_upper b) (middle_lt hcd) (middle_upper d) 0 3 i 0
    have h₁ := hom_cmp_eq h (middle_lt hab) (middle_upper b) (middle_lt hcd) (middle_upper d) 0 4 i 0
    simp only [Set.mem_preimage, u, v, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
    exact or_congr (by simpa [fa,fb,rowValues] using h₀) (by simpa [fa,fb,rowValues] using h₁)
  have hraw : fa ⁻¹' raw u = fb ⁻¹' raw v := by
    ext i
    exact (congrArg (fun P : Profile => ((0,i) : Fin 3 × ℕ) ∈ P.2) hbase).to_iff
  refine ⟨⟨_, frepr u (by rw [hu]; exact Set.subset_union_right), ?_⟩,
    ⟨_, frepr (raw u) (by rw [hu]; exact Set.subset_union_left), ?_⟩⟩
  · rw [huv]
    exact grepr v (by rw [hv]; exact Set.subset_union_right)
  · rw [hraw]
    exact grepr (raw v) (by rw [hv]; exact Set.subset_union_left)

end

end OMA.Mo265148



open Cardinal Ordinal OMA.S_mo_265148
open scoped Cardinal

namespace OMA.Mo265148

private theorem choose_enumerations {X : Type} [LinearOrder X]
    (raw : Finset X → Set X) (hraw : ∀ u, (raw u).Countable) :
    ∃ r : X → X → ℕ → X, ∀ a b,
      Set.range (r a b) = raw {a,b} ∪ (({a,b} : Finset X) : Set X) := by
  classical
  let W (a b : X) := raw {a,b} ∪ (({a,b} : Finset X) : Set X)
  have hr (a b : X) : ∃ f : ℕ → X, Set.range f = W a b := by
    letI : Nonempty (W a b) := ⟨⟨a,Or.inr (by simp)⟩⟩
    letI : Countable (W a b) := ((hraw _).union (Finset.finite_toSet _).countable).to_subtype
    obtain ⟨f,hf⟩ := exists_surjective_nat (W a b)
    refine ⟨fun n => (f n).val, ?_⟩
    ext x
    constructor
    · rintro ⟨n,rfl⟩
      exact (f n).2
    · intro hx
      obtain ⟨n,hn⟩ := hf ⟨x,hx⟩
      exact ⟨n,congrArg Subtype.val hn⟩
  choose f hf using hr
  exact ⟨f,hf⟩

private theorem pack_restrict {L X : Type} [LinearOrder X] {F G : L → X}
    (h : ∀ i j, F i < F j ↔ G i < G j) {A B : Set X}
    (ha : Set.range F = A) (hb : Set.range G = B) :
    ∃ e : A ≃o B, ∀ Q : Set L, Carries e (F '' Q) (G '' Q) := by
  subst A B
  exact ⟨rangeIso F G h, rangeIso_marks h⟩

private abbrev BaseColors : Cardinal.{0} := 2 ^ ℵ₀
private noncomputable abbrev CounterCard : Cardinal.{0} := Order.succ ((2 : Cardinal.{0}) ^ ((2 : Cardinal.{0}) ^ BaseColors))

set_option maxHeartbeats 1000000 in
private theorem delta_at_counter_card : Delta 2 ℵ₀ CounterCard := by
  classical
  intro raw hraw
  let X := Points CounterCard
  let cut (u : Finset X) := if u.card = 2 then raw u else ∅
  have hc (u : Finset X) : (cut u).Countable := by
    apply Cardinal.le_aleph0_iff_set_countable.mp
    by_cases h : u.card = 2
    · simpa [cut,h] using hraw u h
    · simp [cut,h]
  obtain ⟨r, hrow⟩ := choose_enumerations cut hc
  have hθ : ℵ₀ ≤ BaseColors := (Cardinal.cantor ℵ₀).le
  obtain ⟨H,hH,hom⟩ := homogeneousThree hθ profile_card (profileColor r cut)
  have hH' : ℵ₁ < #H := by
    rw [hH]
    exact (by simpa [BaseColors,Cardinal.succ_aleph0] using
      Order.succ_le_of_lt (Cardinal.cantor (ℵ₀ : Cardinal.{0})) :
      ℵ₁ ≤ BaseColors).trans_lt (Order.lt_succ _)
  obtain ⟨eH⟩ := frameEmbedding hH'
  let e : Frame Spine ↪o X := eH.trans (OrderEmbedding.subtype _)
  have memH (a : Frame Spine) : e a ∈ H := (eH a).2
  have hprofile : HomProfiles r cut e := by
    intro a b c a' b' c' ha hb ha' hb'
    have level (u v w : Frame Spine) (huv : u < v) (hvw : v < w) :
        OnLevel H 3 {e u, e v, e w} :=
      ⟨three_card (e.strictMono huv).ne (e.strictMono (huv.trans hvw)).ne (e.strictMono hvw).ne,
        by intro x hx; simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx
           rcases hx with rfl | rfl | rfl <;> exact memH _⟩
    have HH := hom _ _ (level a b c ha hb) (level a' b' c' ha' hb')
    rw [profileColor_triple r cut (e.strictMono ha) (e.strictMono hb),
      profileColor_triple r cut (e.strictMono ha') (e.strictMono hb')] at HH
    exact HH
  let r' := Lifted r e
  obtain ⟨f,hf⟩ := selectSpine (uniform_of_profiles hprofile)
  let g : Spine ↪o Frame Spine := OrderEmbedding.ofStrictMono middle (fun _ _ => middle_lt)
  let p : ℕ ↪o X := f.trans (g.trans e)
  let A := enlargement r' f p
  let E := Set.range p
  have hE : #E = ℵ₀ := by simpa [E] using Cardinal.mk_range_eq_of_injective p.injective
  have pair_rep (u : Finset X) (hu : OnLevel E 2 u) : ∃ i j : ℕ, i < j ∧ u = {p i,p j} := by
    obtain ⟨x,y,hn,rfl⟩ := Finset.card_eq_two.mp hu.1
    have hx : x ∈ E := hu.2 (show x ∈ ({x,y} : Finset X) by simp)
    have hy : y ∈ E := hu.2 (show y ∈ ({x,y} : Finset X) by simp)
    obtain ⟨i,rfl⟩ := hx
    obtain ⟨j,rfl⟩ := hy
    have hne : i ≠ j := fun hh => hn (congrArg (fun n => p n) hh)
    rcases hne.lt_or_gt with h | h
    · exact ⟨i,j,h,rfl⟩
    · exact ⟨j,i,h,by ext x; simp [or_comm]⟩
  have comparisons {i j k l : ℕ} (hij : i < j) (hkl : k < l) :
      ∃ iso : A {p i,p j} ≃o A {p k,p l},
        ∀ Q : Set (Label r'), Carries iso (pack r' (f i) (f j) '' Q) (pack r' (f k) (f l) '' Q) := by
    have hm {a b : ℕ} (h : a < b) : f a ∈ (Finset.range b).map f.toEmbedding :=
      Finset.mem_map.mpr ⟨a, Finset.mem_range.mpr h, rfl⟩
    refine pack_restrict (packed_lt hprofile (f.strictMono hij) (f.strictMono hkl)
      (hf i).2.1 (hf k).2.1 ((hf j).1 _ (hm hij)).2 ((hf l).1 _ (hm hkl)).2) ?_ ?_
    · exact (packed_range (f.strictMono hij)).trans (enlargement_pair p.injective hij).symm
    · exact (packed_range (f.strictMono hkl)).trans (enlargement_pair p.injective hkl).symm
  refine ⟨E,hE,A,fun u _ => enlargement_bound p u,?_,?_,?_,?_⟩
  · intro u hu
    obtain ⟨i,j,hij,rfl⟩ := pair_rep u hu
    change raw {p i,p j} ⊆ enlargement r' f p {p i,p j}
    rw [enlargement_pair p.injective hij]
    have hq : Set.range (r' (middle (f i)) (middle (f j))) =
        cut {p i,p j} ∪ (({p i,p j} : Finset X) : Set X) := hrow _ _
    have hu' : ({p i,p j} : Finset X).card = 2 := hu.1
    intro x hx
    apply Or.inl
    change x ∈ Set.range (r' (middle (f i)) (middle (f j)))
    rw [hq]
    exact Or.inl (by simpa [cut,hu'] using hx)
  · intro u v hu hv
    obtain ⟨i,j,hij,rfl⟩ := pair_rep u hu
    obtain ⟨k,l,hkl,rfl⟩ := pair_rep v hv
    obtain ⟨o,hο⟩ := comparisons hij hkl
    obtain ⟨⟨Q,hQ,hQ'⟩,⟨R,hR,hR'⟩⟩ := raw_and_indices_labels hprofile hrow
      (f.strictMono hij) (f.strictMono hkl)
    refine ⟨o,?_,?_⟩
    · have hq := hο Q
      rw [hQ,hQ'] at hq
      exact hq
    · have hu' : ({p i,p j} : Finset X).card = 2 := hu.1
      have hv' : ({p k,p l} : Finset X).card = 2 := hv.1
      have hr := hο R
      rw [hR,hR'] at hr
      change Carries o (cut {p i,p j}) (cut {p k,p l}) at hr
      simpa only [cut,hu',hv',if_true] using hr
  · intro u v _ _
    exact enlargement_inter (piece_disjoint (uniform_of_profiles hprofile) f hf) u v
  · intro u v hu hv s hs t ht hm
    obtain ⟨i,j,hij,rfl⟩ := pair_rep u hu
    obtain ⟨k,l,hkl,rfl⟩ := pair_rep v hv
    obtain ⟨o,hο⟩ := comparisons hij hkl
    obtain ⟨Q,hQ,hQ'⟩ := enlarge_marked hij hkl
      (fun _ _ => packed_lt hprofile (f.strictMono hij) (f.strictMono hkl)
        (hf i).2.1 (hf k).2.1 ((hf j).1 _ (Finset.mem_map.mpr ⟨i,Finset.mem_range.mpr hij,rfl⟩)).2
        ((hf l).1 _ (Finset.mem_map.mpr ⟨k,Finset.mem_range.mpr hkl,rfl⟩)).2 _ _) hs ht hm
    have hq := hο Q
    rw [hQ,hQ'] at hq
    exact ⟨o,hq⟩

end OMA.Mo265148

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_265148.main) := by
  intro h
  have hc : OMA.Mo265148.CounterCard ≤ (2 : Cardinal.{0}) ^ ((2 : Cardinal.{0}) ^
      ((2 : Cardinal.{0}) ^ OMA.Mo265148.BaseColors)) :=
    Order.succ_le_of_lt (Cardinal.cantor _)
  have hp : ℵ₀ < OMA.Mo265148.CounterCard := by
    exact (Cardinal.cantor (ℵ₀ : Cardinal.{0})).trans
      (((Cardinal.cantor OMA.Mo265148.BaseColors).le.trans
        (Cardinal.cantor ((2 : Cardinal.{0}) ^ OMA.Mo265148.BaseColors)).le).trans_lt (Order.lt_succ _))
  exact OMA.Mo265148.noArrowFour (Cardinal.cantor (ℵ₀ : Cardinal.{0})).le hc
    (h 2 ℵ₀ OMA.Mo265148.CounterCard le_rfl le_rfl hp OMA.Mo265148.delta_at_counter_card)

