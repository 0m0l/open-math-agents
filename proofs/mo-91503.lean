import OMAStatements.S_mo_91503
import Mathlib

namespace OMA.P_mo_91503

open OMA.S_mo_91503 Finset Classical

noncomputable section

/-! ## Tree decompositions with a star tree -/

lemma star_induce_connected {m : ℕ} (s : Set (Fin (m+1))) (hr : Fin.last m ∈ s) :
    ((SimpleGraph.starGraph (Fin.last m)).induce s).Connected := by
  have hpre : ((SimpleGraph.starGraph (Fin.last m)).induce s).Preconnected := by
    have key : ∀ x : s, ((SimpleGraph.starGraph (Fin.last m)).induce s).Reachable x ⟨_, hr⟩ := by
      intro x
      by_cases hx : (x : Fin (m+1)) = Fin.last m
      · have : x = ⟨_, hr⟩ := Subtype.ext hx
        rw [this]
      · apply SimpleGraph.Adj.reachable
        simp [SimpleGraph.starGraph_adj, hx]
    intro x y
    exact (key x).trans (key y).symm
  have : Nonempty s := ⟨⟨_, hr⟩⟩
  exact ⟨hpre⟩

lemma single_induce_connected {m : ℕ} (T : SimpleGraph (Fin m)) (s : Set (Fin m)) (a : Fin m)
    (hs : s = {a}) : (T.induce s).Connected := by
  subst hs
  have : Nonempty ({a} : Set (Fin m)) := ⟨⟨a, rfl⟩⟩
  refine ⟨fun x y => ?_⟩
  have : x = y := Subtype.ext (by rw [x.2, y.2])
  rw [this]

/-- If every edge of H meets a set S of at most w vertices, H has treewidth at most w. -/
lemma tw_of_cover {n w : ℕ} (H : SimpleGraph (Fin n)) (S : Finset (Fin n)) (hS : S.card ≤ w)
    (hH : ∀ u v, H.Adj u v → u ∈ S ∨ v ∈ S) : HasTreewidthAtMost H w := by
  refine ⟨n+1, SimpleGraph.starGraph (Fin.last n), SimpleGraph.isTree_starGraph _,
    fun i => if h : (i : ℕ) < n then insert ⟨i, h⟩ S else S, ?_, ?_, ?_⟩
  · intro i
    dsimp only
    split_ifs
    · exact (Finset.card_insert_le _ _).trans (by omega)
    · omega
  · intro u v huv
    rcases hH u v huv with hu | hv
    · refine ⟨Fin.castSucc v, ?_, ?_⟩ <;> simp [hu]
    · refine ⟨Fin.castSucc u, ?_, ?_⟩ <;> simp [hv]
  · intro v
    by_cases hv : v ∈ S
    · apply star_induce_connected
      simp [hv]
    · apply single_induce_connected _ _ (Fin.castSucc v)
      ext i
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · intro hi
        split_ifs at hi with h
        · rw [Finset.mem_insert] at hi
          rcases hi with hi | hi
          · ext; simp [hi]
          · exact absurd hi hv
        · exact absurd hi hv
      · rintro rfl
        simp

lemma tw_bot (n w : ℕ) : HasTreewidthAtMost (⊥ : SimpleGraph (Fin n)) w :=
  tw_of_cover ⊥ ∅ (by simp) (by simp)

/-! ## Edge bound for treewidth at most w -/

lemma priv {n w : ℕ} {β : Type} (H : SimpleGraph (Fin n)) (bag : β → Finset (Fin n))
    (U : Finset (Fin n)) (hcard : ∀ i, (bag i).card ≤ w + 1)
    (hcov : ∀ u ∈ U, ∀ v ∈ U, H.Adj u v → ∃ i, u ∈ bag i ∧ v ∈ bag i)
    (x : Fin n) (hxU : x ∈ U) (l : β) (hxl : x ∈ bag l) (hx : ∀ i, x ∈ bag i → i = l) :
    (U.filter (H.Adj x)).card ≤ w := by
  have hsub : U.filter (H.Adj x) ⊆ (bag l).erase x := by
    intro y hy
    rw [Finset.mem_filter] at hy
    obtain ⟨i, hxi, hyi⟩ := hcov x hxU y hy.1 hy.2
    rw [hx i hxi] at hyi
    exact Finset.mem_erase.2 ⟨(H.ne_of_adj hy.2).symm, hyi⟩
  have := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem hxl] at this
  have := hcard l
  omega

theorem low {n w : ℕ} (H : SimpleGraph (Fin n)) (U : Finset (Fin n)) (hU : U.Nonempty) :
    ∀ (m : ℕ) (β : Type) [Fintype β], Fintype.card β = m → ∀ (T : SimpleGraph β), T.IsTree →
      ∀ (bag : β → Finset (Fin n)), (∀ i, (bag i).card ≤ w + 1) →
      (∀ u ∈ U, ∀ v ∈ U, H.Adj u v → ∃ i, u ∈ bag i ∧ v ∈ bag i) →
      (∀ x ∈ U, (T.induce {i | x ∈ bag i}).Connected) →
      ∃ v ∈ U, (U.filter (H.Adj v)).card ≤ w := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro β _ hm T hT bag hcard hcov hconn
  obtain ⟨x0, hx0⟩ := hU
  by_cases hnt : Nontrivial β
  · obtain ⟨l, hl⟩ := hT.exists_vert_degree_one_of_nontrivial
    obtain ⟨q, hlq, hq⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hl
    by_cases hcase : ∃ x ∈ U, x ∈ bag l ∧ x ∉ bag q
    · obtain ⟨x, hxU, hxl, hxq⟩ := hcase
      refine ⟨x, hxU, priv H bag U hcard hcov x hxU l hxl ?_⟩
      intro i hxi
      by_contra hil
      have hr := (hconn x hxU).preconnected ⟨l, hxl⟩ ⟨i, hxi⟩
      obtain ⟨p⟩ := hr
      cases p with
      | nil => exact hil rfl
      | @cons _ j _ h _ =>
        have hTj : T.Adj l j.1 := h
        have := hq j.1 hTj
        exact hxq (this ▸ j.2)
    · push Not at hcase
      have hql : q ≠ l := (T.ne_of_adj hlq).symm
      have hcardS : Fintype.card (({l}ᶜ : Set β)) < m := by
        rw [Fintype.card_compl_set, ← hm]
        simp only [Set.card_singleton]
        have : 0 < Fintype.card β := Fintype.card_pos_iff.2 ⟨l⟩
        omega
      refine ih _ hcardS (({l}ᶜ : Set β)) rfl (T.induce {l}ᶜ)
        ⟨hT.connected.induce_compl_singleton_of_degree_eq_one hl, hT.isAcyclic.induce _⟩
        (fun i => bag i.1) (fun i => hcard i.1) ?_ ?_
      · intro u hu v hv huv
        obtain ⟨i, hui, hvi⟩ := hcov u hu v hv huv
        by_cases hil : i = l
        · subst hil
          exact ⟨⟨q, hql⟩, hcase u hu hui, hcase v hv hvi⟩
        · exact ⟨⟨i, hil⟩, hui, hvi⟩
      · intro x hxU
        have hSx := hconn x hxU
        by_cases hxl : x ∈ bag l
        · have hxq := hcase x hxU hxl
          let L : ({i | x ∈ bag i} : Set β) := ⟨l, hxl⟩
          have hdeg : (T.induce {i | x ∈ bag i}).degree L = 1 := by
            rw [SimpleGraph.degree_eq_one_iff_existsUnique_adj]
            refine ⟨⟨q, hxq⟩, hlq, fun j hj => Subtype.ext (hq j.1 hj)⟩
          have h1 := hSx.induce_compl_singleton_of_degree_eq_one hdeg
          let e : ((T.induce {i | x ∈ bag i}).induce {L}ᶜ) ≃g
              ((T.induce {l}ᶜ).induce {i' : ({l}ᶜ : Set β) | x ∈ bag i'.1}) :=
            { toFun := fun a => ⟨⟨a.1.1, fun h => a.2 (Subtype.ext h)⟩, a.1.2⟩
              invFun := fun b => ⟨⟨b.1.1, b.2⟩, fun h => b.1.2 (congrArg Subtype.val h)⟩
              left_inv := fun a => rfl
              right_inv := fun b => rfl
              map_rel_iff' := Iff.rfl }
          exact e.connected_iff.1 h1
        · let e : (T.induce {i | x ∈ bag i}) ≃g
              ((T.induce {l}ᶜ).induce {i' : ({l}ᶜ : Set β) | x ∈ bag i'.1}) :=
            { toFun := fun a => ⟨⟨a.1, fun h => hxl ((Set.mem_singleton_iff.1 h) ▸ a.2)⟩, a.2⟩
              invFun := fun b => ⟨b.1.1, b.2⟩
              left_inv := fun a => rfl
              right_inv := fun b => rfl
              map_rel_iff' := Iff.rfl }
          exact e.connected_iff.1 hSx
  · -- one node
    rw [not_nontrivial_iff_subsingleton] at hnt
    obtain ⟨⟨l, hl⟩⟩ := (hconn x0 hx0).nonempty
    refine ⟨x0, hx0, priv H bag U hcard hcov x0 hx0 l hl ?_⟩
    intro i _
    exact Subsingleton.elim _ _

/-- A graph of treewidth at most w has, inside every nonempty vertex set U, a vertex with at
most w neighbours in U (induction on the tree: a leaf bag either contains a vertex of U lying in
no other bag, whose neighbours in U all lie in that bag, or its U-part lies in the neighbouring
bag and the leaf node can be deleted). -/
lemma lowdeg {n w : ℕ} (H : SimpleGraph (Fin n)) (hH : HasTreewidthAtMost H w)
    (U : Finset (Fin n)) (hU : U.Nonempty) : ∃ v ∈ U, (U.filter (H.Adj v)).card ≤ w := by
  obtain ⟨m, T, hT, bag, hc, hcov, hconn⟩ := hH
  exact low H U hU m (Fin m) (Fintype.card_fin m) T hT bag hc (fun u _ v _ h => hcov u v h)
    (fun x _ => hconn x)

/-- edges of H with both ends in U -/
def eU {n : ℕ} (H : SimpleGraph (Fin n)) (U : Finset (Fin n)) : ℕ :=
  (H.edgeFinset.filter (fun e => ∀ x ∈ e, x ∈ U)).card

lemma eU_split {n : ℕ} (H : SimpleGraph (Fin n)) (U : Finset (Fin n)) (v : Fin n) (hv : v ∈ U) :
    eU H U = eU H (U.erase v) + (U.filter (H.Adj v)).card := by
  unfold eU
  have hinj : Function.Injective (fun x : Fin n => s(v, x)) := fun a b h =>
    Sym2.congr_right.1 h
  rw [← Finset.card_image_of_injective _ hinj, ← Finset.card_union_of_disjoint]
  · congr 1
    ext e
    induction e using Sym2.ind with
    | h a b =>
    simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
      Sym2.mem_iff, forall_eq_or_imp, forall_eq, Finset.mem_union, Finset.mem_image,
      Finset.mem_erase, Sym2.eq_iff]
    constructor
    · rintro ⟨hab, ha, hb⟩
      by_cases hav : a = v
      · subst hav; right; exact ⟨b, ⟨hb, hab⟩, Or.inl ⟨rfl, rfl⟩⟩
      · by_cases hbv : b = v
        · subst hbv; right; exact ⟨a, ⟨ha, hab.symm⟩, Or.inr ⟨rfl, rfl⟩⟩
        · left; exact ⟨hab, ⟨hav, ha⟩, ⟨hbv, hb⟩⟩
    · rintro (⟨hab, ⟨_, ha⟩, ⟨_, hb⟩⟩ | ⟨x, ⟨hx, hvx⟩, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩)
      · exact ⟨hab, ha, hb⟩
      · exact ⟨hvx, hv, hx⟩
      · exact ⟨hvx.symm, hx, hv⟩
  · rw [Finset.disjoint_left]
    intro e he he'
    simp only [Finset.mem_image] at he'
    obtain ⟨x, _, rfl⟩ := he'
    simp only [Finset.mem_filter] at he
    have := he.2 v (Sym2.mem_mk_left v x)
    simp at this

lemma eU_bound {n w : ℕ} (H : SimpleGraph (Fin n)) (hH : HasTreewidthAtMost H w) :
    ∀ k, ∀ U : Finset (Fin n), U.card = k → eU H U + (k - w).choose 2 ≤ k.choose 2 := by
  intro k
  induction k with
  | zero =>
    intro U hU
    rw [Finset.card_eq_zero] at hU
    subst hU
    have : eU H ∅ = 0 := by
      unfold eU
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro e _ h
      induction e using Sym2.ind with
      | h a b => exact absurd (h a (Sym2.mem_mk_left a b)) (Finset.notMem_empty a)
    simp [this]
  | succ k ih =>
    intro U hU
    have hne : U.Nonempty := by rw [← Finset.card_pos]; omega
    obtain ⟨v, hv, hdeg⟩ := lowdeg H hH U hne
    have h1 := ih (U.erase v) (by rw [Finset.card_erase_of_mem hv]; omega)
    have hdeg2 : (U.filter (H.Adj v)).card ≤ k := by
      have : U.filter (H.Adj v) ⊆ U.erase v := by
        intro x hx
        simp only [Finset.mem_filter] at hx
        exact Finset.mem_erase.2 ⟨(H.ne_of_adj hx.2).symm, hx.1⟩
      have := Finset.card_le_card this
      rw [Finset.card_erase_of_mem hv] at this
      omega
    rw [eU_split H U v hv]
    have hk : (k + 1).choose 2 = k + k.choose 2 := by
      rw [Nat.choose_succ_succ', Nat.choose_one_right]
    rw [hk]
    by_cases hkw : k + 1 ≤ w
    · rw [show k + 1 - w = 0 by omega, show k - w = 0 by omega] at *
      simp at h1 ⊢
      omega
    · have : (k + 1 - w).choose 2 = (k - w) + (k - w).choose 2 := by
        rw [show k + 1 - w = (k - w) + 1 by omega, Nat.choose_succ_succ', Nat.choose_one_right]
      rw [this]
      omega

lemma edge_bound (n w : ℕ) (H : SimpleGraph (Fin n)) (hH : HasTreewidthAtMost H w) :
    H.edgeFinset.card + (n - w).choose 2 ≤ n.choose 2 := by
  have := eU_bound H hH n univ (by simp)
  have e : eU H univ = H.edgeFinset.card := by
    unfold eU
    congr 1
    exact Finset.filter_true_of_mem (fun e _ x _ => Finset.mem_univ x)
  rw [e] at this
  exact this

/-! ## Part A: the random w-set construction -/

lemma worst_mem (n w : ℕ) : worstCaseRetention n w ∈ Set.Icc (0 : ℝ) 1 := by
  unfold worstCaseRetention
  have h1 : ((n - w).choose 2 : ℝ) ≤ (n.choose 2 : ℝ) := by
    exact_mod_cast Nat.choose_le_choose 2 (Nat.sub_le n w)
  have h0 : (0 : ℝ) ≤ ((n - w).choose 2 : ℝ) / (n.choose 2 : ℝ) := by positivity
  constructor
  · rcases (Nat.cast_nonneg (n.choose 2) : (0:ℝ) ≤ _).eq_or_lt with h | h
    · rw [← h]; simp
    · have : ((n - w).choose 2 : ℝ) / (n.choose 2 : ℝ) ≤ 1 := (div_le_one h).2 h1
      linarith
  · linarith

/-- the edges of G meeting S -/
def HS {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) : SimpleGraph (Fin n) where
  Adj u v := G.Adj u v ∧ (u ∈ S ∨ v ∈ S)
  symm := ⟨fun u v h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun u h => G.loopless.irrefl u h.1⟩

lemma HS_adj {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (u v : Fin n) :
    (HS G S).Adj u v ↔ G.Adj u v ∧ (u ∈ S ∨ v ∈ S) := Iff.rfl

lemma fiber_sum {n : ℕ} (G : SimpleGraph (Fin n)) (P : Finset (Finset (Fin n)))
    (F : SimpleGraph (Fin n) → ℝ) :
    ∑ H : SimpleGraph (Fin n), F H * (∑ S ∈ P, if HS G S = H then (1 : ℝ) else 0) =
      ∑ S ∈ P, F (HS G S) := by
  simp_rw [Finset.mul_sum, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [Finset.sum_ite_eq]
  simp

lemma choose_identity (n w : ℕ) (hw : w ≤ n) :
    (n - 2).choose w * n.choose 2 = (n - w).choose 2 * n.choose w := by
  by_cases h2 : 2 ≤ n - w
  · have := Nat.choose_mul (n := n) (k := n - w) (s := 2) h2
    rw [Nat.choose_symm hw] at this
    have e : (n - 2).choose (n - w - 2) = (n - 2).choose w := by
      rw [show n - w - 2 = (n - 2) - w by omega, Nat.choose_symm (by omega)]
    rw [e] at this
    rw [mul_comm ((n - w).choose 2), this]; ring
  · rcases Nat.lt_or_ge n 2 with hn | hn
    · rw [Nat.choose_eq_zero_of_lt (n := n - w) (by omega), Nat.choose_eq_zero_of_lt hn]
      simp
    · rw [Nat.choose_eq_zero_of_lt (n := n - w) (by omega),
        Nat.choose_eq_zero_of_lt (n := n - 2) (by omega)]
      simp

theorem partA (n w : ℕ) (G : SimpleGraph (Fin n)) : CanRetain G w (worstCaseRetention n w) := by
  unfold CanRetain
  refine ⟨worst_mem n w, ?_⟩
  by_cases hwn : n ≤ w
  · refine ⟨fun H => if H = G then 1 else 0, ?_, ?_, ?_, ?_⟩
    · intro H; dsimp only; split_ifs <;> norm_num
    · simp
    · intro H hH
      have : H = G := by by_contra h; simp [h] at hH
      subst this
      exact ⟨le_rfl, tw_of_cover H univ (by simpa using hwn) (fun u _ _ => Or.inl (mem_univ u))⟩
    · intro e he
      rw [Finset.sum_eq_single G]
      · simp only [if_pos he, if_true]
        exact (worst_mem n w).2
      · intro b _ hb; simp [hb]
      · simp
  · push Not at hwn
    set P := powersetCard w (univ : Finset (Fin n))
    have hC : (0 : ℝ) < (n.choose w : ℝ) := by exact_mod_cast Nat.choose_pos hwn.le
    have hP : (P.card : ℝ) = (n.choose w : ℝ) := by simp [P]
    refine ⟨fun H => (1 / (n.choose w : ℝ)) * ∑ S ∈ P, if HS G S = H then (1 : ℝ) else 0,
      ?_, ?_, ?_, ?_⟩
    · intro H
      refine mul_nonneg (by positivity) (Finset.sum_nonneg fun S _ => ?_)
      split_ifs <;> norm_num
    · have := fiber_sum G P (fun _ => 1 / (n.choose w : ℝ))
      rw [this, Finset.sum_const, nsmul_eq_mul, hP]
      field_simp
    · intro H hH
      obtain ⟨S, hS, hSH⟩ : ∃ S ∈ P, HS G S = H := by
        by_contra hne
        push Not at hne
        apply hH
        dsimp only
        rw [Finset.sum_eq_zero (fun S hS => if_neg (hne S hS)), mul_zero]
      subst hSH
      refine ⟨fun u v h => ((HS_adj G S u v).1 h).1,
        tw_of_cover _ S ?_ (fun u v h => ((HS_adj G S u v).1 h).2)⟩
      rw [Finset.mem_powersetCard] at hS
      omega
    · intro e he
      have := fiber_sum G P (fun H => if e ∈ H.edgeSet then 1 / (n.choose w : ℝ) else 0)
      have e1 : ∀ H : SimpleGraph (Fin n), (if e ∈ H.edgeSet then
          (1 / (n.choose w : ℝ)) * ∑ S ∈ P, (if HS G S = H then (1 : ℝ) else 0) else 0) =
          (if e ∈ H.edgeSet then 1 / (n.choose w : ℝ) else 0) *
            ∑ S ∈ P, (if HS G S = H then (1 : ℝ) else 0) := by
        intro H; split_ifs <;> simp
      simp only [e1, this]
      induction e using Sym2.ind with
      | h u v =>
      have huv : G.Adj u v := he
      have hne : u ≠ v := G.ne_of_adj huv
      have hmem : ∀ S, (s(u, v) ∈ (HS G S).edgeSet ↔ (u ∈ S ∨ v ∈ S)) := by
        intro S
        simp only [SimpleGraph.mem_edgeSet, HS]
        exact ⟨fun h => h.2, fun h => ⟨huv, h⟩⟩
      simp only [hmem]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hsplit : (P.filter fun S => u ∈ S ∨ v ∈ S).card +
          (P.filter fun S => ¬ (u ∈ S ∨ v ∈ S)).card = P.card :=
        Finset.card_filter_add_card_filter_not _
      have havoid : (P.filter fun S => ¬ (u ∈ S ∨ v ∈ S)) =
          powersetCard w (univ \ {u, v}) := by
        ext S
        simp only [P, Finset.mem_filter, Finset.mem_powersetCard, not_or]
        constructor
        · rintro ⟨⟨-, hc⟩, hu, hv⟩
          refine ⟨fun x hx => ?_, hc⟩
          simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
            Finset.mem_singleton, true_and]
          rintro (rfl | rfl) <;> contradiction
        · rintro ⟨hsub, hc⟩
          refine ⟨⟨Finset.subset_univ _, hc⟩, fun hu => ?_, fun hv => ?_⟩
          · have := hsub hu; simp at this
          · have := hsub hv; simp at this
      have hcard : (powersetCard w (univ \ {u, v} : Finset (Fin n))).card = (n - 2).choose w := by
        rw [Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ _),
          Finset.card_univ, Fintype.card_fin, Finset.card_pair hne]
      rw [havoid, hcard] at hsplit
      have hPc : P.card = n.choose w := by simp [P]
      rw [hPc] at hsplit
      have hn2 : 2 ≤ n := by
        have := Finset.card_le_univ ({u, v} : Finset (Fin n))
        rw [Finset.card_pair hne, Fintype.card_fin] at this
        exact this
      have hN : (0 : ℝ) < (n.choose 2 : ℝ) := by exact_mod_cast Nat.choose_pos hn2
      have hid := choose_identity n w hwn.le
      have hidR : ((n - 2).choose w : ℝ) * (n.choose 2 : ℝ) =
          ((n - w).choose 2 : ℝ) * (n.choose w : ℝ) := by exact_mod_cast hid
      have hsR : ((P.filter fun S => u ∈ S ∨ v ∈ S).card : ℝ) + ((n - 2).choose w : ℝ) =
          (n.choose w : ℝ) := by exact_mod_cast hsplit
      unfold worstCaseRetention
      rw [show ((P.filter fun S => u ∈ S ∨ v ∈ S).card : ℝ) =
        (n.choose w : ℝ) - ((n - 2).choose w : ℝ) by linarith]
      rw [div_eq_mul_inv, div_eq_mul_inv, one_mul]
      field_simp
      nlinarith [hidR]

/-! ## Part B: optimality for the complete graph -/

theorem partB (n w : ℕ) (p : ℝ) (h : CanRetain (⊤ : SimpleGraph (Fin n)) w p) :
    p ≤ worstCaseRetention n w := by
  unfold CanRetain at h
  obtain ⟨hp, μ, hμ0, hμ1, hμs, hret⟩ := h
  set N : ℕ := n.choose 2
  set B : ℝ := (N : ℝ) - ((n - w).choose 2 : ℝ)
  have key : ∀ H : SimpleGraph (Fin n), μ H * (H.edgeFinset.card : ℝ) ≤ μ H * B := by
    intro H
    by_cases h0 : μ H = 0
    · simp [h0]
    · have := edge_bound n w H (hμs H h0).2
      have : (H.edgeFinset.card : ℝ) ≤ B := by
        simp only [B, N]
        have : (H.edgeFinset.card : ℝ) + ((n - w).choose 2 : ℝ) ≤ (n.choose 2 : ℝ) := by
          exact_mod_cast this
        linarith
      exact mul_le_mul_of_nonneg_left this (hμ0 H)
  have swap : ∑ e ∈ (⊤ : SimpleGraph (Fin n)).edgeFinset,
      (∑ H : SimpleGraph (Fin n), if e ∈ H.edgeSet then μ H else 0) =
      ∑ H : SimpleGraph (Fin n), μ H * (H.edgeFinset.card : ℝ) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun H _ => ?_
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]
    have hf : (⊤ : SimpleGraph (Fin n)).edgeFinset.filter (fun e => e ∈ H.edgeSet) =
        H.edgeFinset := by
      ext e
      simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset]
      constructor
      · exact fun h => h.2
      · exact fun h => ⟨SimpleGraph.edgeSet_mono le_top h, h⟩
    simp only [hf]
  have lower : (N : ℝ) * p ≤ ∑ e ∈ (⊤ : SimpleGraph (Fin n)).edgeFinset,
      (∑ H : SimpleGraph (Fin n), if e ∈ H.edgeSet then μ H else 0) := by
    have : ∑ e ∈ (⊤ : SimpleGraph (Fin n)).edgeFinset, p ≤ ∑ e ∈ (⊤ : SimpleGraph (Fin n)).edgeFinset,
        (∑ H : SimpleGraph (Fin n), if e ∈ H.edgeSet then μ H else 0) :=
      Finset.sum_le_sum fun e he => hret e (SimpleGraph.mem_edgeFinset.1 he)
    rw [Finset.sum_const, SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin,
      nsmul_eq_mul] at this
    exact this
  have up : ∑ H : SimpleGraph (Fin n), μ H * (H.edgeFinset.card : ℝ) ≤ B := by
    calc _ ≤ ∑ H : SimpleGraph (Fin n), μ H * B := Finset.sum_le_sum fun H _ => key H
      _ = B := by rw [← Finset.sum_mul, hμ1, one_mul]
  have hNB : (N : ℝ) * p ≤ B := by linarith
  unfold worstCaseRetention
  rcases (Nat.cast_nonneg N : (0:ℝ) ≤ N).eq_or_lt with h0 | h0
  · rw [← h0]; simp; exact hp.2
  · have h0' : (0 : ℝ) < (n.choose 2 : ℝ) := h0
    rw [le_sub_comm, div_le_iff₀ h0']
    simp only [B, N] at hNB
    linarith

/-! ## Part C: minimax criterion -/

lemma sum_dite_sub {n : ℕ} (P : SimpleGraph (Fin n) → Prop) [DecidablePred P] (g : {H // P H} → ℝ) :
    ∑ H, (if h : P H then g ⟨H, h⟩ else 0) = ∑ a, g a := by
  rw [← Finset.sum_subset (Finset.subset_univ (univ.filter P))]
  · rw [Finset.sum_subtype (p := P) (univ.filter P) (by simp)]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [dif_pos a.2]
  · intro H _ hH
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hH
    rw [dif_neg hH]

lemma partC_rev (n w : ℕ) (G : SimpleGraph (Fin n)) (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (h : ∀ weights, IsEdgeDistribution G weights →
          ∃ H : SimpleGraph (Fin n), H ≤ G ∧ HasTreewidthAtMost H w ∧
            p ≤ edgeMass H weights) : CanRetain G w p := by
  unfold CanRetain
  refine ⟨hp, ?_⟩
  let P : SimpleGraph (Fin n) → Prop := fun H => H ≤ G ∧ HasTreewidthAtMost H w
  let vec : SimpleGraph (Fin n) → (Sym2 (Fin n) → ℝ) := fun H e => if e ∈ H.edgeSet then 1 else 0
  let L : ({H // P H} → ℝ) →ₗ[ℝ] (Sym2 (Fin n) → ℝ) :=
    { toFun := fun l => ∑ a, l a • vec a.1
      map_add' := by intro x y; simp [add_smul, Finset.sum_add_distrib]
      map_smul' := by intro r x; simp [Finset.smul_sum, smul_smul] }
  have hL : ∀ l e, L l e = ∑ a, l a * vec a.1 e := by
    intro l e; simp [L, Finset.sum_apply]
  let sS : Set (Sym2 (Fin n) → ℝ) := L '' stdSimplex ℝ {H // P H}
  let tS : Set (Sym2 (Fin n) → ℝ) := {y | ∀ e ∈ G.edgeSet, p ≤ y e}
  by_cases hst : (sS ∩ tS).Nonempty
  · obtain ⟨x, ⟨l, hl, rfl⟩, hxt⟩ := hst
    refine ⟨fun H => if h : P H then l ⟨H, h⟩ else 0, ?_, ?_, ?_, ?_⟩
    · intro H; dsimp only; split_ifs
      · exact hl.1 _
      · exact le_rfl
    · show ∑ H, (if h : P H then l ⟨H, h⟩ else 0) = 1
      rw [sum_dite_sub P l]; exact hl.2
    · intro H hH
      by_contra hn
      exact hH (dif_neg hn)
    · intro e he
      have h1 := hxt e he
      rw [hL] at h1
      have : ∀ H : SimpleGraph (Fin n), (if e ∈ H.edgeSet then
          (if h : P H then l ⟨H, h⟩ else 0) else 0) =
          (if h : P H then l ⟨H, h⟩ * vec H e else 0) := by
        intro H; by_cases hP : P H <;> by_cases hE : e ∈ H.edgeSet <;> simp [hP, hE, vec]
      simp only [this]
      rw [sum_dite_sub P (fun a => l a * vec a.1 e)]
      exact h1
  · exfalso
    have hdisj : Disjoint sS tS :=
      Set.disjoint_iff_inter_eq_empty.2 (Set.not_nonempty_iff_eq_empty.1 hst)
    have hsc : Convex ℝ sS := (convex_stdSimplex ℝ _).linear_image L
    have hsk : IsCompact sS := (isCompact_stdSimplex ℝ _).image (LinearMap.continuous_of_finiteDimensional L)
    have htc : Convex ℝ tS := by
      intro x hx y hy a b ha hb hab e he
      have h1 := mul_le_mul_of_nonneg_left (hx e he) ha
      have h2 := mul_le_mul_of_nonneg_left (hy e he) hb
      have h3 : p = a * p + b * p := by rw [← add_mul, hab, one_mul]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linarith
    have htk : IsClosed tS := by
      have : tS = ⋂ e ∈ G.edgeSet, {y : Sym2 (Fin n) → ℝ | p ≤ y e} := by
        ext y; simp [tS]
      rw [this]
      exact isClosed_biInter fun e _ => isClosed_le continuous_const (continuous_apply e)
    obtain ⟨f, u, v, hfu, huv, hfv⟩ := geometric_hahn_banach_compact_closed hsc hsk htc htk hdisj
    let c : Sym2 (Fin n) → ℝ := fun e => f (Pi.single e 1)
    have hf : ∀ y, f y = ∑ e, y e * c e := by
      intro y
      conv_lhs => rw [← Finset.univ_sum_single y]
      rw [map_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      have : (Pi.single e (y e) : Sym2 (Fin n) → ℝ) = y e • Pi.single e 1 := by
        ext x; by_cases hx : x = e
        · subst hx; simp
        · simp [Pi.single_apply, hx]
      rw [this, map_smul, smul_eq_mul]
    let y0 : Sym2 (Fin n) → ℝ := fun e => if e ∈ G.edgeSet then p else 0
    have hy0 : y0 ∈ tS := by intro e he; simp [y0, he]
    have hc : ∀ e ∈ G.edgeSet, 0 ≤ c e := by
      intro e he
      by_contra hneg
      push Not at hneg
      set τ := (f y0 - v + 1) / (-c e)
      have hfy0 := hfv y0 hy0
      let y := y0 + τ • Pi.single e 1
      have hτ : 0 ≤ τ := div_nonneg (by linarith) (by linarith)
      have hy : y ∈ tS := by
        intro e' he'
        simp only [y, y0, Pi.add_apply, Pi.smul_apply, smul_eq_mul, if_pos he']
        have : (0 : ℝ) ≤ τ * (Pi.single e (1 : ℝ) : Sym2 (Fin n) → ℝ) e' := by
          by_cases h : e' = e
          · subst h; simp [hτ]
          · simp [Pi.single_apply, h]
        linarith
      have hfy : f y = f y0 + τ * c e := by
        simp only [y, map_add, map_smul, smul_eq_mul, c]
      have hce : c e ≠ 0 := ne_of_lt hneg
      have : τ * c e = -(f y0 - v + 1) := by
        simp only [τ]; field_simp
      have := hfv y hy
      linarith
    let S : ℝ := ∑ e, if e ∈ G.edgeSet then c e else 0
    have hfy0 : f y0 = p * S := by
      rw [hf]; simp only [y0, S, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      split_ifs <;> ring
    let a0 : {H // P H} := ⟨⊥, bot_le, tw_bot n w⟩
    have hvec : ∀ a : {H // P H}, L (Pi.single a 1) = vec a.1 := by
      intro a; ext e
      rw [hL]
      rw [Finset.sum_eq_single a]
      · simp
      · intro b _ hb; simp [Pi.single_apply, hb]
      · simp
    have hbot : f (vec ⊥) < u := by
      rw [← show L (Pi.single a0 1) = vec ⊥ from hvec a0]
      exact hfu _ ⟨_, single_mem_stdSimplex ℝ a0, rfl⟩
    have hvbot : vec (⊥ : SimpleGraph (Fin n)) = 0 := by ext e; simp [vec]
    rw [hvbot, map_zero] at hbot
    have hS : 0 < S := by
      have := hfv y0 hy0
      rw [hfy0] at this
      by_contra hS; push Not at hS
      have : p * S ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hp.1 hS
      linarith
    let weights : Sym2 (Fin n) → ℝ := fun e => if e ∈ G.edgeSet then c e / S else 0
    have hw : IsEdgeDistribution G weights := by
      refine ⟨fun e => ?_, fun e he => by simp [weights, he], ?_⟩
      · simp only [weights]; split_ifs with he
        · exact div_nonneg (hc e he) hS.le
        · exact le_rfl
      · simp only [weights]
        rw [show (∑ e, if e ∈ G.edgeSet then c e / S else 0) = S / S by
          simp only [S, Finset.sum_div]; refine Finset.sum_congr rfl fun e _ => ?_
          split_ifs <;> simp]
        exact div_self hS.ne'
    obtain ⟨H, hHG, hHw, hpH⟩ := h weights hw
    have hfH : f (vec H) < u := by
      rw [← hvec ⟨H, hHG, hHw⟩]
      exact hfu _ ⟨_, single_mem_stdSimplex ℝ _, rfl⟩
    have hem : S * edgeMass H weights = f (vec H) := by
      rw [hf]; unfold edgeMass
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      by_cases he : e ∈ H.edgeSet
      · have heG : e ∈ G.edgeSet := SimpleGraph.edgeSet_mono hHG he
        simp only [if_pos he, weights, if_pos heG, vec]
        field_simp
      · simp [he, vec]
    have : p * S ≤ S * edgeMass H weights := by
      rw [mul_comm p S]; exact mul_le_mul_of_nonneg_left hpH hS.le
    have := hfv y0 hy0
    linarith

theorem partC (n w : ℕ) (G : SimpleGraph (Fin n)) (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    (CanRetain G w p ↔
        ∀ weights, IsEdgeDistribution G weights →
          ∃ H : SimpleGraph (Fin n), H ≤ G ∧ HasTreewidthAtMost H w ∧
            p ≤ edgeMass H weights) := by
  constructor
  · intro h weights hw
    unfold CanRetain at h
    obtain ⟨_, μ, hμ0, hμ1, hμs, hret⟩ := h
    obtain ⟨hw0, hwG, hw1⟩ := hw
    by_contra hne
    push Not at hne
    have swap : ∑ H : SimpleGraph (Fin n), μ H * edgeMass H weights =
        ∑ e, weights e * (∑ H : SimpleGraph (Fin n), if e ∈ H.edgeSet then μ H else 0) := by
      unfold edgeMass
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun H _ => ?_
      split_ifs <;> ring
    have lower : p ≤ ∑ e, weights e * (∑ H : SimpleGraph (Fin n), if e ∈ H.edgeSet then μ H else 0) := by
      calc p = ∑ e, weights e * p := by rw [← Finset.sum_mul, hw1, one_mul]
        _ ≤ _ := by
          refine Finset.sum_le_sum fun e _ => ?_
          by_cases he : e ∈ G.edgeSet
          · exact mul_le_mul_of_nonneg_left (hret e he) (hw0 e)
          · simp [hwG e he]
    have upper : ∑ H : SimpleGraph (Fin n), μ H * edgeMass H weights <
        ∑ H : SimpleGraph (Fin n), μ H * p := by
      obtain ⟨H0, hH0⟩ : ∃ H, μ H ≠ 0 := by
        by_contra hall
        push Not at hall
        simp [hall] at hμ1
      refine Finset.sum_lt_sum (fun H _ => ?_) ⟨H0, Finset.mem_univ _, ?_⟩
      · by_cases h0 : μ H = 0
        · simp [h0]
        · exact mul_le_mul_of_nonneg_left
            (hne H (hμs H h0).1 (hμs H h0).2).le (hμ0 H)
      · exact mul_lt_mul_of_pos_left (hne H0 (hμs H0 hH0).1 (hμs H0 hH0).2)
          (lt_of_le_of_ne (hμ0 H0) (Ne.symm hH0))
    rw [← Finset.sum_mul, hμ1, one_mul] at upper
    linarith
  · intro h
    exact partC_rev n w G p hp h

theorem main_aux : type_of% @OMA.S_mo_91503.main :=
  ⟨fun n w => ⟨partA n w, partB n w⟩, partC⟩

end

end OMA.P_mo_91503

theorem OMA.solution : type_of% @OMA.S_mo_91503.main := OMA.P_mo_91503.main_aux
