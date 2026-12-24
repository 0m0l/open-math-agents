import OMAStatements.S_mo_361513
import Mathlib

namespace OMA.P_mo_361513
noncomputable section
open OMA.S_mo_361513

theorem plug_emb {m n : ℕ} (e : Fin m ↪ Fin n) (t : Box n) (s : Box m) (k : Fin m) :
    plug e t s (e k) = s k := by
  have h : ∃ k', e k' = e k := ⟨k, rfl⟩
  unfold plug
  rw [dif_pos h]
  congr 1
  exact e.injective h.choose_spec

theorem plug_not {m n : ℕ} (e : Fin m ↪ Fin n) (t : Box n) (s : Box m) (j : Fin n)
    (hj : ¬ ∃ k, e k = j) : plug e t s j = t j := by
  unfold plug
  rw [dif_neg hj]

theorem plug_self {m n : ℕ} (e : Fin m ↪ Fin n) (t : Box n) : plug e t (t ∘ e) = t := by
  funext j
  by_cases h : ∃ k, e k = j
  · obtain ⟨k, rfl⟩ := h
    rw [plug_emb]; rfl
  · rw [plug_not e t _ j h]

theorem plug_continuous {m n : ℕ} (e : Fin m ↪ Fin n) :
    Continuous (fun p : Box n × Box m => plug e p.1 p.2) := by
  apply continuous_pi
  intro j
  by_cases h : ∃ k, e k = j
  · have : (fun p : Box n × Box m => plug e p.1 p.2 j) = fun p => p.2 h.choose := by
      funext p; unfold plug; rw [dif_pos h]
    rw [this]
    exact (continuous_apply _).comp continuous_snd
  · have : (fun p : Box n × Box m => plug e p.1 p.2 j) = fun p => p.1 j := by
      funext p; unfold plug; rw [dif_neg h]
    rw [this]
    exact (continuous_apply _).comp continuous_fst

variable {X : Type} [TopologicalSpace X] (b : X)

def gmap {m n : ℕ} (e : Fin m ↪ Fin n) (x : Pair b n) : Loops b m :=
  ⟨⟨fun s => x.2.val (plug e x.1 s),
    x.2.val.continuous.comp
      ((plug_continuous e).comp (Continuous.prodMk continuous_const continuous_id))⟩,
    fun s hs => by
      obtain ⟨i, hi⟩ := hs
      apply x.2.property
      exact ⟨e i, by rw [plug_emb]; exact hi⟩⟩

def dpair {m n : ℕ} (e : Fin m ↪ Fin n) (x : Pair b n) : Pair b m := (x.1 ∘ e, gmap b e x)

theorem wedge_dpair {m n : ℕ} (e : Fin m ↪ Fin n) (x : Pair b n) (hx : wedge b x) :
    wedge b (dpair b e x) := by
  rcases hx with ⟨i, hi⟩ | hf
  · by_cases h : ∃ k, e k = i
    · obtain ⟨k, rfl⟩ := h
      exact Or.inl ⟨k, hi⟩
    · right
      intro s
      apply x.2.property
      exact ⟨i, by rw [plug_not e _ _ i h]; exact hi⟩
  · right
    intro s
    exact hf _

theorem dpair_continuous {m n : ℕ} (e : Fin m ↪ Fin n) : Continuous (dpair b e) := by
  refine Continuous.prodMk (continuous_pi fun k => (continuous_apply (e k)).comp continuous_fst) ?_
  apply Continuous.subtype_mk
  let F : C(Pair b n × Box m, X) :=
    ⟨fun p => p.1.2.val (plug e p.1.1 p.2),
      continuous_eval.comp (Continuous.prodMk
        (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))
        ((plug_continuous e).comp
          (Continuous.prodMk (continuous_fst.comp continuous_fst) continuous_snd)))⟩
  exact F.curry.continuous

def dmap {m n : ℕ} (e : Fin m ↪ Fin n) : C(Level b n, Level b m) :=
  ⟨Quot.lift (fun x => point b (dpair b e x))
    (fun _ _ h => Quot.sound ⟨wedge_dpair b e _ h.1, wedge_dpair b e _ h.2⟩),
    continuous_quot_lift _ (continuous_quot_mk.comp (dpair_continuous b e))⟩

def evL (n : ℕ) : Level b n → X :=
  Quot.lift (fun x : Pair b n => x.2.val x.1) (fun x y h => by
    have hw : ∀ z : Pair b n, wedge b z → z.2.val z.1 = b := by
      intro z hz
      rcases hz with he | hf
      · exact z.2.property _ he
      · exact hf _
    rw [hw x h.1, hw y h.2])

theorem evL_continuous (n : ℕ) : Continuous (evL b n) :=
  continuous_quot_lift _ (continuous_eval.comp
    (Continuous.prodMk (continuous_subtype_val.comp continuous_snd) continuous_fst))

end
end OMA.P_mo_361513

open OMA.S_mo_361513 OMA.P_mo_361513 in
/-- d restricts the cube along e and plugs the remaining coordinates into the loop; ε evaluates the loop, compatible with faces since plug e t (t ∘ e) = t. -/
theorem OMA.solution : type_of% @OMA.S_mo_361513.main := by
  intro Y _ y
  refine ⟨fun m n e => dmap y e, ?_, ?_, ?_, ?_⟩
  · intro m n e x
    exact ⟨gmap y e x, fun s => rfl, rfl⟩
  · intro n x
    induction x using Quot.ind with
    | mk x =>
      show point y (dpair y (Function.Embedding.refl _) x) = point y x
      congr 1
      refine Prod.ext rfl (Subtype.ext (ContinuousMap.ext fun s => ?_))
      show x.2.val (plug (Function.Embedding.refl _) x.1 s) = x.2.val s
      congr 1
      funext j
      exact plug_emb (Function.Embedding.refl _) x.1 s j
  · intro l m n e a x
    induction x using Quot.ind with
    | mk x =>
      show point y (dpair y e (dpair y a x)) = point y (dpair y (e.trans a) x)
      congr 1
      refine Prod.ext rfl (Subtype.ext (ContinuousMap.ext fun r => ?_))
      show x.2.val (plug a x.1 (plug e (x.1 ∘ a) r)) = x.2.val (plug (e.trans a) x.1 r)
      congr 1
      funext j
      by_cases h : ∃ i, a i = j
      · obtain ⟨i, rfl⟩ := h
        rw [plug_emb]
        by_cases h2 : ∃ k, e k = i
        · obtain ⟨k, rfl⟩ := h2
          rw [plug_emb]
          exact (plug_emb (e.trans a) x.1 r k).symm
        · rw [plug_not e _ _ i h2]
          have h3 : ¬ ∃ k, (e.trans a) k = a i := by
            rintro ⟨k, hk⟩
            exact h2 ⟨k, a.injective hk⟩
          rw [plug_not (e.trans a) _ _ _ h3]
          rfl
      · rw [plug_not a _ _ j h]
        have h3 : ¬ ∃ k, (e.trans a) k = j := by
          rintro ⟨k, hk⟩
          exact h ⟨e k, hk⟩
        rw [plug_not (e.trans a) _ _ _ h3]
  · let εP : Pieces y → Y := fun p => evL y (p.1 + 1) p.2.2
    have hεP : Continuous εP :=
      continuous_sigma fun p => (evL_continuous y (p + 1)).comp continuous_snd
    have resp : ∀ a a' : Pieces y, Glue y (fun m n e => dmap y e) a a' → εP a = εP a' := by
      intro a a' h
      cases h with
      | face e he u v h1 h2 x =>
        show evL y _ x = evL y _ (dmap y e x)
        induction x using Quot.ind with
        | mk x =>
          show x.2.val x.1 = x.2.val (plug e x.1 (x.1 ∘ e))
          rw [plug_self]
    exact ⟨⟨Quot.lift εP resp, continuous_quot_lift _ hεP⟩, fun p u x => rfl⟩
