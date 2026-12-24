import OMAStatements.S_wpc_list_edge_colouring_conjecture

-- Credit: @KOTATOYADA
/- A local palette reduction. First minimize the number of edges, then
the sum of the labels in their lists. A colour can be lowered on a whole
component of its support if the smaller colour never occurs there.
Separately Hall peeling forces strict expansion on the colour side.
The chromatic index in the reduction is that of the ambient graph. -/

namespace OMA.R_wpc_list_edge_colouring_conjecture_R3
open Finset OMA.S_wpc_list_edge_colouring_conjecture
open scoped Classical

/-- A thin subpalette permits removal of a nonempty set of edges by
private, distinct representatives. This lemma involves no graph. -/
def H1 : Prop :=
  ∀ (E : Type) (S : Finset E) (L : E → Finset ℕ) (D : Finset ℕ),
    D.Nonempty → D ⊆ S.biUnion L →
    (S.filter (fun e => (L e ∩ D).Nonempty)).card ≤ D.card →
    ∃ T : Finset E, T.Nonempty ∧ T ⊆ S ∧ ∃ c : E → ℕ,
      Set.InjOn c T ∧ ∀ e ∈ T, c e ∈ L e ∧ ∀ f ∈ S, f ∉ T → c e ∉ L f

/-- Strict expansion and componentwise palette saturation, with no
unsupported list entries. The last premise ranges over all nonempty
unions of components of the subgraph of conflicts carrying b. -/
def H2 : Prop :=
  ∀ (V E : Type) [Fintype E] (ends : E → Sym2 V), (∀ e, ¬ (ends e).IsDiag) →
    ∀ (S : Finset E) (L : E → Finset ℕ), (∀ e ∈ S, (L e).card = chromaticIndex ends) →
    (∀ D : Finset ℕ, D.Nonempty → D ⊆ S.biUnion L →
      D.card < (S.filter (fun e => (L e ∩ D).Nonempty)).card) →
    (∀ e ∈ S, ∀ a ∈ L e, ∃ f ∈ S, Adj ends e f ∧ a ∈ L f) →
    (∀ a b : ℕ, a < b → ∀ U : Finset E, U.Nonempty → U ⊆ S →
      (∀ e ∈ U, b ∈ L e) →
      (∀ e ∈ U, ∀ f ∈ S, Adj ends e f → b ∈ L f → f ∈ U) →
      ∃ e ∈ U, a ∈ L e) →
    ∃ c : E → ℕ, (∀ e ∈ S, c e ∈ L e) ∧ ∀ e ∈ S, ∀ f ∈ S, Adj ends e f → c e ≠ c f

variable {V E : Type} {ends : E → Sym2 V} {S : Finset E} {L : E → Finset ℕ}

private lemma flip_adj {e f : E} (h : Adj ends e f) : Adj ends f e :=
  ⟨h.1.symm,by obtain ⟨v,hv,hw⟩ := h.2; exact ⟨v,hw,hv⟩⟩

/-- Merge b into a only on U. Equality of old colours on conflicting
edges implies equality of the transformed colours, even at the cut. -/
private lemma lower_labels (a b : ℕ) (lt : a < b) (U : Finset E) (ne : U.Nonempty)
    (sub : U ⊆ S) (has : ∀ e ∈ U, b ∈ L e)
    (closed : ∀ e ∈ U, ∀ f ∈ S, Adj ends e f → b ∈ L f → f ∈ U)
    (missing : ¬ ∃ e ∈ U, a ∈ L e)
    (bad : ¬ ∃ c : E → ℕ, (∀ e ∈ S, c e ∈ L e) ∧
      ∀ e ∈ S, ∀ f ∈ S, Adj ends e f → c e ≠ c f) :
    ∃ M : E → Finset ℕ, (∀ e, (M e).card = (L e).card) ∧
      (∑ e ∈ S, ∑ x ∈ M e, x) < (∑ e ∈ S, ∑ x ∈ L e, x) ∧
      ¬ ∃ c : E → ℕ, (∀ e ∈ S, c e ∈ M e) ∧
        ∀ e ∈ S, ∀ f ∈ S, Adj ends e f → c e ≠ c f := by
  let g := fun (e : E) (x : ℕ) => if e ∈ U ∧ x = b then a else x
  have inj : ∀ e, Set.InjOn (g e) (L e) := by
    intro e x hx y hy h
    change x ∈ L e at hx
    change y ∈ L e at hy
    unfold g at h
    split at h <;> split at h
    · exact (by grind)
    · subst y; exact (missing ⟨e,by grind,hy⟩).elim
    · subst x; exact (missing ⟨e,by grind,hx⟩).elim
    · exact h
  have weak (e : E) (x : ℕ) : g e x ≤ x := by unfold g; split <;> omega
  refine ⟨fun e => (L e).image (g e),fun e => card_image_iff.mpr (inj e),?_,?_⟩
  · simp only [sum_image (inj _)]
    obtain ⟨e,he⟩ := ne
    exact sum_lt_sum (fun z _ => sum_le_sum (fun x _ => weak z x))
      ⟨e,sub he,sum_lt_sum (fun x _ => weak e x) ⟨b,has e he,by simpa [g,he]⟩⟩
  · rintro ⟨c,hc,proper⟩
    have sel : ∀ e, ∃ x, e ∈ S → x ∈ L e ∧ g e x = c e := by
      intro e
      by_cases h : e ∈ S
      · obtain ⟨x,hx,hg⟩ := mem_image.mp (hc e h)
        exact ⟨x,fun _ => ⟨hx,hg⟩⟩
      exact ⟨0,fun he => (h he).elim⟩
    choose d hd using sel
    apply bad
    refine ⟨d,fun e he => (hd e he).1,?_⟩
    intro e he f hf adj eq
    apply proper e he f hf adj
    rw [← (hd e he).2,← (hd f hf).2,eq]
    by_cases h : d f = b
    · have iffU : e ∈ U ↔ f ∈ U := by
        constructor
        · exact fun z => closed e z f hf adj (h ▸ (hd f hf).1)
        · exact fun z => closed f z e he (flip_adj adj) (by rw [← h,← eq]; exact (hd e he).1)
      simp [g,h,iffU]
    simp [g,h]


theorem main : H1 → H2 → type_of% @OMA.S_wpc_list_edge_colouring_conjecture.main := by
  intro peel core V E _ ends loop L₀ size₀
  classical
  let Good := fun (S : Finset E) (L : E → Finset ℕ) =>
    ∃ c : E → ℕ, (∀ e ∈ S, c e ∈ L e) ∧ ∀ e ∈ S, ∀ f ∈ S, Adj ends e f → c e ≠ c f
  let Bad := fun S L => (∀ e ∈ S, (L e : Finset ℕ).card = chromaticIndex ends) ∧ ¬ Good S L
  by_contra fail
  have ex : ∃ S, ∃ L, Bad S L := by
    refine ⟨univ,L₀,fun e _ => size₀ e,?_⟩
    rintro ⟨c,hc,hp⟩
    exact fail ⟨c,fun e f => hp e (mem_univ e) f (mem_univ f),fun e => hc e (mem_univ e)⟩
  obtain ⟨S,⟨L₁,h₁⟩,ms⟩ := exists_minimalFor_of_wellFoundedLT (fun S => ∃ L, Bad S L) card ex
  obtain ⟨L,⟨size,bad⟩,ml⟩ := exists_minimalFor_of_wellFoundedLT (Bad S)
    (fun L => ∑ e ∈ S, ∑ x ∈ L e, x) ⟨L₁,h₁⟩
  have smaller : ∀ T : Finset E, T ⊂ S → Good T L := by
    intro T h
    by_contra b
    exact (not_le_of_gt (card_lt_card h)) (ms ⟨L,fun e he => size e (h.1 he),b⟩ (card_lt_card h).le)
  have avoid : ∀ T : Finset E, T.Nonempty → T ⊆ S → ∀ d : E → ℕ, Set.InjOn d T →
      (∀ e ∈ T, d e ∈ L e ∧ ∀ f ∈ S, f ∉ T → Adj ends e f → d e ∉ L f) → False := by
    intro T ne sub d inj ok
    obtain ⟨c,hc,hp⟩ := smaller _ (sdiff_ssubset sub ne)
    apply bad
    refine ⟨fun e => if e ∈ T then d e else c e,?_,?_⟩
    · intro e he
      dsimp only
      split
      · exact (ok e ‹_›).1
      · exact hc e (mem_sdiff.mpr ⟨he,‹_›⟩)
    intro e he f hf adj
    dsimp only
    split <;> split
    · exact fun eq => adj.1 (inj ‹_› ‹_› eq)
    · exact fun eq => (ok e ‹_›).2 f hf ‹_› adj (eq.symm ▸ hc f (mem_sdiff.mpr ⟨hf,‹_›⟩))
    · exact fun eq => (ok f ‹_›).2 e he ‹_› (flip_adj adj) (eq ▸ hc e (mem_sdiff.mpr ⟨he,‹_›⟩))
    · exact hp e (mem_sdiff.mpr ⟨he,‹_›⟩) f (mem_sdiff.mpr ⟨hf,‹_›⟩) adj
  apply bad
  refine core V E ends loop S L size ?_ ?_ ?_
  · intro D ne sub
    by_contra! small
    obtain ⟨T,nt,ts,d,inj,ok⟩ := peel E S L D ne sub small
    exact avoid T nt ts d inj fun e he => ⟨(ok e he).1,fun f hf hn _ => (ok e he).2 f hf hn⟩
  · intro e he a ha
    by_contra b
    refine avoid {e} (singleton_nonempty _) (singleton_subset_iff.mpr he) (fun _ => a) ?_ ?_
    · intro x hx y hy _
      exact (mem_singleton.mp hx).trans (mem_singleton.mp hy).symm
    · intro x hx
      obtain rfl := mem_singleton.mp hx
      exact ⟨ha,fun f hf _ adj h => b ⟨f,hf,adj,h⟩⟩
  · intro a b lt U ne sub has closed
    by_contra missing
    obtain ⟨M,same,cheaper,bM⟩ := lower_labels a b lt U ne sub has closed missing bad
    exact (not_le_of_gt cheaper) (ml ⟨fun e he => (same e).trans (size e he),bM⟩ cheaper.le)

end OMA.R_wpc_list_edge_colouring_conjecture_R3
