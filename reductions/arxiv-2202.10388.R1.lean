import OMAStatements.S_arxiv_2202_10388

/-!
Remove pendant trees from the pattern graph. Deleting a degree-one vertex
preserves connectedness and edge excess. For a host graph on at least
L+d*n vertices, either it contains an independent n-set or some induced
subgraph of at least L vertices has minimum degree at least d (greedily
delete a low-degree vertex and its neighbours). Thus any copy of the
pruned pattern extends across its missing leaf in this high-degree host.
Induction on the number of vertices settles all pendant-tree attachments
and the one-vertex core. Only connected minimum-degree-at-least-two
patterns remain, split into known small exponents and the open k >= 4 case.
-/

namespace OMA.R_arxiv_2202_10388_R1
open OMA.S_arxiv_2202_10388
open SimpleGraph

private theorem host_core {V : Type} (G : SimpleGraph V) (d L n : ℕ) [DecidableEq V]
    [DecidableRel G.Adj] (S : Finset V) (hS : L+d*n ≤ S.card) :
    (∃ T : Finset V, T⊆S ∧ L≤T.card ∧ ∀ v∈T, d≤(T.filter (G.Adj v)).card) ∨
      ∃ T : Finset V, T⊆S ∧ Gᶜ.IsNClique n T := by
  induction n generalizing S with
  | zero => right; exact ⟨∅,Finset.empty_subset _,by simp⟩
  | succ n ih =>
    by_cases hg : ∀ v∈S, d≤(S.filter (G.Adj v)).card
    · exact Or.inl ⟨S,le_rfl,by omega,hg⟩
    push Not at hg
    obtain ⟨v,hv,hvdeg⟩ := hg
    let R := insert v (S.filter (G.Adj v))
    let S' := S \ R
    have hR : R⊆S := Finset.insert_subset hv (Finset.filter_subset _ _)
    have hc : R.card≤d := by
      rw [Finset.card_insert_of_notMem]
      · omega
      · simp
    have hh := Finset.card_sdiff_add_card_eq_card hR
    have hs' : L+d*n ≤ S'.card := by
      change S'.card + R.card = S.card at hh
      rw [Nat.mul_succ] at hS
      omega
    rcases ih S' hs' with ⟨T,hT,hcT,hdegT⟩ | ⟨T,hT,hcl⟩
    · left
      exact ⟨T,hT.trans (Finset.sdiff_subset),hcT,hdegT⟩
    · right
      refine ⟨insert v T,Finset.insert_subset hv (hT.trans Finset.sdiff_subset),?_⟩
      apply hcl.insert
      intro b hb
      have hbb := Finset.mem_sdiff.mp (hT hb)
      rw [SimpleGraph.compl_adj]
      refine ⟨?_,?_⟩
      · intro e
        apply hbb.2
        simp [R,e]
      · intro hadj
        exact hbb.2 (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hbb.1,hadj⟩))


private theorem card_compl_point {V : Type} [Fintype V] [DecidableEq V] (v : V) :
    Fintype.card (↥({v}ᶜ : Set V)) = Fintype.card V - 1 := by
  rw [Fintype.card_compl_set]
  simp

private theorem lift_leaf {V W : Type} [Fintype V] [DecidableEq V]
    [DecidableEq W] (H : SimpleGraph V) (G : SimpleGraph W) [DecidableRel H.Adj]
    [DecidableRel G.Adj] (v : V) (hv : H.degree v=1)
    (T : Finset W) (hT : ∀ w∈T, Fintype.card V ≤ (T.filter (G.Adj w)).card)
    (f : ↥({v}ᶜ : Set V) → W) (hf : Function.Injective f)
    (hft : ∀ x, f x∈T) (ha : ∀ x y : ↥({v}ᶜ : Set V), H.Adj x.val y.val → G.Adj (f x) (f y)) :
    ∃ g : V→W, Function.Injective g ∧ ∀ x y, H.Adj x y → G.Adj (g x) (g y) := by
  classical
  obtain ⟨u,hu,huu⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hv
  have hun : u≠v := (H.ne_of_adj hu).symm
  let u' : ↥({v}ᶜ : Set V) := ⟨u,by simp [hun]⟩
  let used := Finset.univ.image f
  have hused : used.card ≤ Fintype.card V-1 := by
    calc
      used.card ≤ (Finset.univ : Finset (↥({v}ᶜ : Set V))).card := Finset.card_image_le
      _ = _ := by rw [Finset.card_univ, card_compl_point]
  have hn : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
  have hdeg := hT (f u') (hft u')
  obtain ⟨w,hw,hwused⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show used.card < (T.filter (G.Adj (f u'))).card by omega)
  have hwa := (Finset.mem_filter.mp hw).2
  let g : V→W := fun x => if hx : x=v then w else f ⟨x,by simp [hx]⟩
  have hneq (x : ↥({v}ᶜ : Set V)) : w≠f x := by
    intro he
    exact hwused (Finset.mem_image.mpr ⟨x,Finset.mem_univ _,he.symm⟩)
  have hval (x : V) (hx : x≠v) : g x=f ⟨x,by simp [hx]⟩ := by simp [g,hx]
  have hgv : g v=w := by simp [g]
  refine ⟨g,?_,?_⟩
  · intro x y h
    by_cases hx : x=v
    · subst x
      by_cases hy : y=v
      · exact hy.symm
      · rw [hgv,hval y hy] at h
        exact False.elim (hneq _ h)
    · by_cases hy : y=v
      · subst y
        rw [hval x hx,hgv] at h
        exact False.elim (hneq _ h.symm)
      · rw [hval x hx,hval y hy] at h
        exact congrArg Subtype.val (hf h)
  · intro x y hxy
    by_cases hx : x=v
    · subst x
      have hy : y=u := huu y hxy
      subst y
      rw [hgv,hval u hun]
      exact hwa.symm
    · by_cases hy : y=v
      · subst y
        have hx' : x=u := huu x hxy.symm
        subst x
        rw [hval u hun,hgv]
        exact hwa
      · rw [hval x hx,hval y hy]
        exact ha _ _ hxy

private theorem leaf_excess {V : Type} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (v : V) (hv : H.degree v=1) :
    ((H.induce ({v}ᶜ : Set V)).edgeSet.ncard:ℤ) -
      (Fintype.card (↥({v}ᶜ : Set V)):ℤ) =
      (H.edgeSet.ncard:ℤ) - (Fintype.card V:ℤ) := by
  classical
  have he := H.card_edgeFinset_induce_compl_singleton v
  rw [H.card_edgeFinset_deleteIncidenceSet,hv] at he
  have hle : 1≤H.edgeFinset.card := by
    have h := H.degree_le_card_edgeFinset v
    omega
  have hn : 1≤Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
  rw [card_compl_point]
  have hx : H.edgeSet.ncard = H.edgeFinset.card := by
    rw [Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
    simp [SimpleGraph.edgeFinset]
  have hy : (H.induce ({v}ᶜ : Set V)).edgeSet.ncard =
      (H.induce ({v}ᶜ : Set V)).edgeFinset.card := by
    rw [Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
    simp [SimpleGraph.edgeFinset]
  rw [hx,hy,he,Nat.cast_sub hle,Nat.cast_sub hn]
  ring


def H1 : Prop :=
  ∀ k : ℕ, 1 ≤ k → k ≤ 3 → ∀ (V : Type) [Fintype V] (H : SimpleGraph V), H.Connected →
    ((H.edgeSet.ncard:ℤ) - (Fintype.card V:ℤ) ≤ ((k + 1).choose 2 : ℤ) - 2) →
    (∀ v : V, 2 ≤ (H.neighborSet v).ncard) →
    ∃ C : ℕ, ∀ (n : ℕ), 1 ≤ n → ∀ (W : Type) [Fintype W] (G : SimpleGraph W),
      C*n^k ≤ Fintype.card W →
        (∃ f : V → W, Function.Injective f ∧ ∀ a b, H.Adj a b → G.Adj (f a) (f b)) ∨
        ∃ s : Finset W, Gᶜ.IsNClique n s

def H2 : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∀ (V : Type) [Fintype V] (H : SimpleGraph V), H.Connected →
    ((H.edgeSet.ncard:ℤ) - (Fintype.card V:ℤ) ≤ ((k + 1).choose 2 : ℤ) - 2) →
    (∀ v : V, 2 ≤ (H.neighborSet v).ncard) →
    ∃ C : ℕ, ∀ (n : ℕ), 1 ≤ n → ∀ (W : Type) [Fintype W] (G : SimpleGraph W),
      C*n^k ≤ Fintype.card W →
        (∃ f : V → W, Function.Injective f ∧ ∀ a b, H.Adj a b → G.Adj (f a) (f b)) ∨
        ∃ s : Finset W, Gᶜ.IsNClique n s

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2202_10388.main := by
  intro h1 h2 k hk
  let Good (V : Type) [Fintype V] (H : SimpleGraph V) : Prop :=
    ∃ C : ℕ, ∀ (n : ℕ), 1 ≤ n → ∀ (W : Type) [Fintype W] (G : SimpleGraph W),
      C*n^k ≤ Fintype.card W →
        (∃ f : V → W, Function.Injective f ∧ ∀ a b, H.Adj a b → G.Adj (f a) (f b)) ∨
        ∃ s : Finset W, Gᶜ.IsNClique n s
  have all : ∀ M : ℕ, ∀ (V : Type) [Fintype V] (H : SimpleGraph V),
      Fintype.card V = M → H.Connected →
      ((H.edgeSet.ncard:ℤ) - (Fintype.card V:ℤ) ≤ ((k+1).choose 2:ℤ) - 2) →
      Good V H := by
    intro M
    induction M using Nat.strong_induction_on with
    | h M ih =>
      intro V _ H hm hconn hex
      classical
      have hpos : 0 < M := by
        rw [←hm]
        exact Fintype.card_pos_iff.mpr hconn.nonempty
      by_cases hM : M = 1
      · refine ⟨1,?_⟩
        intro n hn W _ G hW
        have hpow : 0 < n^k := pow_pos (by omega) _
        have hwpos : 0 < Fintype.card W := by omega
        obtain ⟨w⟩ := Fintype.card_pos_iff.mp hwpos
        obtain ⟨v,hv⟩ := Fintype.card_eq_one_iff.mp (hm.trans hM)
        left
        refine ⟨fun _ => w, fun a b _ => (hv a).trans (hv b).symm, ?_⟩
        intro a b hab
        exact False.elim (H.ne_of_adj hab ((hv a).trans (hv b).symm))
      by_cases hdeg : ∀ v : V, 2 ≤ (H.neighborSet v).ncard
      · by_cases hsmall : k ≤ 3
        · exact h1 k hk hsmall V H hconn hex hdeg
        · exact h2 k (by omega) V H hconn hex hdeg
      · push Not at hdeg
        obtain ⟨v,hv⟩ := hdeg
        letI : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
        have hdpos := hconn.preconnected.degree_pos_of_nontrivial v
        have hdn : (H.neighborSet v).ncard = H.degree v := by
          rw [Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
          simp [SimpleGraph.degree, SimpleGraph.neighborFinset]
        rw [hdn] at hv
        have hd : H.degree v = 1 := by omega
        let V' := ↥({v}ᶜ : Set V)
        let H' := H.induce ({v}ᶜ : Set V)
        have hcard' : Fintype.card V' = M-1 := by rw [card_compl_point,hm]
        have hconn' : H'.Connected := hconn.induce_compl_singleton_of_degree_eq_one hd
        have hex' : ((H'.edgeSet.ncard:ℤ) - (Fintype.card V':ℤ) ≤ ((k+1).choose 2:ℤ)-2) := by
          change ((H.induce ({v}ᶜ : Set V)).edgeSet.ncard:ℤ) -
            (Fintype.card (↥({v}ᶜ : Set V)):ℤ) ≤ _
          rw [leaf_excess H v hd]
          exact hex
        obtain ⟨C,hC⟩ := ih (M-1) (by omega) V' H' hcard' hconn' hex'
        refine ⟨C+Fintype.card V,?_⟩
        intro n hn W _ G hW
        have hnp : n ≤ n^k := Nat.le_self_pow (by omega) n
        have hsize : C*n^k + Fintype.card V*n ≤ (Finset.univ : Finset W).card := by
          rw [Finset.card_univ]
          have hh : (C+Fintype.card V)*n^k = C*n^k+Fintype.card V*n^k := by ring
          rw [hh] at hW
          exact (Nat.add_le_add_left (Nat.mul_le_mul_left _ hnp) _).trans hW
        rcases host_core G (Fintype.card V) (C*n^k) n Finset.univ hsize with
          ⟨T,_,hTc,hTdeg⟩ | ⟨T,_,hcl⟩
        · let G' := G.induce (T : Set W)
          have hTsize : C*n^k ≤ Fintype.card (↥(T : Set W)) := by simpa using hTc
          rcases hC n hn (↥(T : Set W)) G' hTsize with ⟨f,hf,hfa⟩ | ⟨s,hs⟩
          · left
            apply lift_leaf H G v hd T hTdeg (fun x => (f x).val)
            · exact Subtype.val_injective.comp hf
            · intro x; exact (f x).property
            · intro x y ha; exact hfa x y ha
          · right
            let e : (↥(T : Set W)) ↪ W := Function.Embedding.subtype _
            refine ⟨s.map e,?_⟩
            exact IsNClique.mono (by
              intro x y hxy
              obtain ⟨a,b,hab,rfl,rfl⟩ := (SimpleGraph.map_adj e G'ᶜ x y).mp hxy
              simpa [SimpleGraph.compl_adj,G',e] using hab) hs.map
        · exact Or.inr ⟨T,hcl⟩
  intro m H hconn hex
  have hex' : ((H.edgeSet.ncard:ℤ)-(Fintype.card (Fin m):ℤ) ≤ ((k+1).choose 2:ℤ)-2) := by simpa using hex
  obtain ⟨C,hC⟩ := all m (Fin m) H (Fintype.card_fin m) hconn hex'
  apply Asymptotics.isBigO_iff.mpr
  refine ⟨(C:ℝ),?_⟩
  filter_upwards [Filter.eventually_ge_atTop (1:ℕ)] with n hn
  have hr : ramsey H n ≤ C*n^k := by
    apply Nat.sInf_le
    intro G
    exact hC n hn (Fin (C*n^k)) G (by simp)
  rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity)]
  exact_mod_cast hr

end OMA.R_arxiv_2202_10388_R1
