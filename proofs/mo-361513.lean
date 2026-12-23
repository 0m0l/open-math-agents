import OMAStatements.S_mo_361513

open OMA.S_mo_361513

namespace OMA.P_mo_361513

section
open scoped Classical

variable {Y : Type} [TopologicalSpace Y] (y : Y)

private lemma continuous_plug {m n : ℕ} (e : Fin m ↪ Fin n) :
    Continuous (fun p : Box n × Box m => plug e p.1 p.2) := by
  refine continuous_pi fun j => ?_
  by_cases h : ∃ k, e k = j
  · have : (fun p : Box n × Box m => plug e p.1 p.2 j) = fun p => p.2 h.choose := by
      funext p
      simp [plug, h]
    rw [this]
    exact (continuous_apply h.choose).comp continuous_snd
  · have : (fun p : Box n × Box m => plug e p.1 p.2 j) = fun p => p.1 j := by
      funext p
      simp [plug, h]
    rw [this]
    exact (continuous_apply j).comp continuous_fst

private lemma plug_apply_emb {m n : ℕ} (e : Fin m ↪ Fin n) (t : Box n) (s : Box m) (k : Fin m) :
    plug e t s (e k) = s k := by
  have h : ∃ k', e k' = e k := ⟨k, rfl⟩
  simp only [plug, dif_pos h]
  congr 1
  exact e.injective h.choose_spec

private lemma plug_comp_self {m n : ℕ} (e : Fin m ↪ Fin n) (t : Box n) :
    plug e t (t ∘ e) = t := by
  funext j
  by_cases h : ∃ k, e k = j
  · simp [plug, h, h.choose_spec]
  · simp [plug, h]

private lemma plug_refl {n : ℕ} (t s : Box n) :
    plug (Function.Embedding.refl (Fin n)) t s = s := by
  funext j
  have h : ∃ k, Function.Embedding.refl (Fin n) k = j := ⟨j, rfl⟩
  simp only [plug, dif_pos h]
  congr 1
  exact h.choose_spec

private lemma plug_trans {l m n : ℕ} (e : Fin l ↪ Fin m) (a : Fin m ↪ Fin n)
    (t : Box n) (s : Box l) :
    plug a t (plug e (t ∘ a) s) = plug (e.trans a) t s := by
  funext j
  by_cases ha : ∃ k, a k = j
  · simp only [plug, dif_pos ha]
    by_cases he : ∃ i, e i = ha.choose
    · have htr : ∃ i, (e.trans a) i = j := ⟨he.choose, by
        simp [Function.Embedding.trans_apply, he.choose_spec, ha.choose_spec]⟩
      simp only [dif_pos he, dif_pos htr]
      congr 1
      apply (e.trans a).injective
      rw [htr.choose_spec, Function.Embedding.trans_apply, he.choose_spec, ha.choose_spec]
    · have htr : ¬ ∃ i, (e.trans a) i = j := by
        rintro ⟨i, hi⟩
        apply he
        refine ⟨i, a.injective ?_⟩
        rw [ha.choose_spec]
        simpa [Function.Embedding.trans_apply] using hi
      simp only [plug, dif_neg he, dif_neg htr, Function.comp_apply, ha.choose_spec]
  · have htr : ¬ ∃ i, (e.trans a) i = j := by
      rintro ⟨i, hi⟩
      exact ha ⟨e i, by simpa [Function.Embedding.trans_apply] using hi⟩
    simp only [plug, dif_neg ha, dif_neg htr]

private lemma edge_plug {m n : ℕ} (e : Fin m ↪ Fin n) (t : Box n) {s : Box m} (hs : edge s) :
    edge (plug e t s) := by
  rcases hs with ⟨k, hk⟩
  refine ⟨e k, ?_⟩
  rw [plug_apply_emb]
  exact hk

private lemma edge_plug_of_not_edge {m n : ℕ} (e : Fin m ↪ Fin n) {t : Box n}
    (ht : edge t) (hne : ¬ edge (t ∘ e)) (s : Box m) :
    edge (plug e t s) := by
  rcases ht with ⟨j, hj⟩
  have hnot : ¬ ∃ k, e k = j := by
    rintro ⟨k, rfl⟩
    exact hne ⟨k, hj⟩
  refine ⟨j, ?_⟩
  simpa [plug, dif_neg hnot] using hj

private noncomputable def mapLoop {m n : ℕ} (e : Fin m ↪ Fin n) (x : Pair y n) : Loops y m :=
  ⟨⟨fun s => x.2.val (plug e x.1 s),
    x.2.val.continuous.comp ((continuous_plug e).comp (continuous_const.prodMk continuous_id))⟩,
   fun s hs => x.2.property _ (edge_plug e x.1 hs)⟩

private noncomputable def mapPair {m n : ℕ} (e : Fin m ↪ Fin n) (x : Pair y n) : Pair y m :=
  (x.1 ∘ e, mapLoop y e x)

private lemma continuous_mapPair {m n : ℕ} (e : Fin m ↪ Fin n) :
    Continuous (mapPair y e) := by
  refine Continuous.prodMk ?_ ?_
  · refine continuous_pi fun k => (continuous_apply (e k)).comp continuous_fst
  · refine Continuous.subtype_mk ?_ _
    refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    have hcomp : Continuous (fun p : Pair y n × Box m =>
        (p.1.2.val, plug e p.1.1 p.2)) := by
      refine Continuous.prodMk ?_ ?_
      · exact continuous_subtype_val.comp (continuous_snd.comp continuous_fst)
      · exact (continuous_plug e).comp
          ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
    exact continuous_eval.comp hcomp

private lemma wedge_mapPair {m n : ℕ} (e : Fin m ↪ Fin n) {x : Pair y n} (hx : wedge y x) :
    wedge y (mapPair y e x) := by
  rcases hx with ht | hf
  · by_cases hte : edge (x.1 ∘ e)
    · exact Or.inl hte
    · right
      intro s
      exact x.2.property _ (edge_plug_of_not_edge e ht hte s)
  · right
    intro s
    exact hf _

private noncomputable def diag : Diagram y := fun m n e =>
  ⟨Quot.lift (fun x => point y (mapPair y e x)) fun _ _ h =>
      Quot.sound ⟨wedge_mapPair y e h.1, wedge_mapPair y e h.2⟩,
   continuous_quot_lift _ (continuous_quot_mk.comp (continuous_mapPair y e))⟩

private noncomputable def evalLevel (n : ℕ) : C(Level y n, Y) :=
  ⟨Quot.lift (fun x : Pair y n => x.2.val x.1) fun a b h => by
      have ha : a.2.val a.1 = y := by
        rcases h.1 with ht | hf
        · exact a.2.property _ ht
        · exact hf _
      have hb : b.2.val b.1 = y := by
        rcases h.2 with ht | hf
        · exact b.2.property _ ht
        · exact hf _
      exact ha.trans hb.symm,
   continuous_quot_lift _ <| continuous_eval.comp <|
     (continuous_subtype_val.comp continuous_snd).prodMk continuous_fst⟩

private noncomputable def evalPieces : C(Pieces y, Y) :=
  ⟨fun s => evalLevel y (s.1 + 1) s.2.2,
   continuous_sigma fun p => (evalLevel y (p + 1)).continuous.comp continuous_snd⟩

private noncomputable def evalQuot : C(Quot (Glue y (diag y)), Y) :=
  ⟨Quot.lift (evalPieces y) fun _ _ h => by
      cases h with
      | face e _ u v _ _ x =>
        induction x using Quot.ind with
        | _ p =>
          change p.2.val p.1 = p.2.val (plug e p.1 (p.1 ∘ e))
          rw [plug_comp_self],
   continuous_quot_lift _ (evalPieces y).continuous⟩

end

end OMA.P_mo_361513

open OMA.P_mo_361513 in
theorem OMA.solution : type_of% @OMA.S_mo_361513.main := by
  intro Y _ y
  refine ⟨diag y, ?_, ?_, ?_, evalQuot y, ?_⟩
  · intro m n e x
    exact ⟨mapLoop y e x, fun _ => rfl, rfl⟩
  · intro n x
    induction x using Quot.ind with
    | _ p =>
      change point y (mapPair y (Function.Embedding.refl _) p) = point y p
      congr 1
      apply Prod.ext
      · funext j; rfl
      · apply Subtype.ext
        apply ContinuousMap.ext
        intro s
        change p.2.val (plug (Function.Embedding.refl _) p.1 s) = p.2.val s
        rw [plug_refl]
  · intro l m n e a x
    induction x using Quot.ind with
    | _ p =>
      change point y (mapPair y e (mapPair y a p)) = point y (mapPair y (e.trans a) p)
      congr 1
      apply Prod.ext
      · funext j; rfl
      · apply Subtype.ext
        apply ContinuousMap.ext
        intro s
        change p.2.val (plug a p.1 (plug e (p.1 ∘ a) s)) = p.2.val (plug (e.trans a) p.1 s)
        rw [plug_trans]
  · intro p u x
    rfl
