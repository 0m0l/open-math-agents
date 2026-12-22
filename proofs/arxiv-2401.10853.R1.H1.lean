import OMAReductions.R_arxiv_2401_10853_R1

-- Step arxiv-2401.10853.R1.H1: hypothesis H1 of reduction arxiv-2401.10853.R1
-- Credit: @longvvy
-- Proves bounded edge density for (K_{s,s}, induced H)-free graphs for every tree H,
-- following Scott, Seymour, and Spirkl (arXiv:2104.07927, Sections 2–3), and combines this with
-- the linear matching lower bound n / 2 ≤ extremalNumber n H.

open SimpleGraph
open scoped Classical

namespace OMA.Proof_arxiv_2401_10853_R1_H1

/-! ### Helper combinatorics -/

private lemma card_filter_add_not {α : Type*} (s : Finset α) (p : α → Prop)
    [DecidablePred p] [DecidablePred (fun x => ¬ p x)] :
    (s.filter p).card + (s.filter fun x => ¬ p x).card = s.card := by
  classical
  have hd : Disjoint (s.filter p) (s.filter fun x => ¬ p x) := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  have hu : s.filter p ∪ s.filter (fun x => ¬ p x) = s := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter]
    tauto
  rw [← Finset.card_union_of_disjoint hd, hu]

private lemma card_sdiff_univ {α : Type*} [Fintype α] [DecidableEq α] (s : Finset α) :
    (Finset.univ \ s).card = Fintype.card α - s.card := by
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ s), Finset.card_univ]

private lemma exists_emb_of_card_ge {α : Type*} {s : Finset α} {k : ℕ}
    (h : k ≤ s.card) : ∃ f : Fin k ↪ α, ∀ i, f i ∈ s := by
  obtain ⟨t, hts, htcard⟩ := Finset.exists_subset_card_eq h
  let e : Fin k ≃ t := (Fin.castOrderIso htcard.symm).toEquiv.trans t.equivFin.symm
  exact ⟨⟨fun i => (e i).1, fun _ _ hab => e.injective (Subtype.ext hab)⟩, fun i => hts (e i).2⟩

private lemma ktt_copy_of_bipartite {V : Type*} {G : SimpleGraph V} {t : ℕ}
    (u w : Fin t ↪ V) (hdisj : ∀ a b, u a ≠ w b) (hadj : ∀ a b, G.Adj (u a) (w b)) :
    Nonempty ((completeBipartiteGraph (Fin t) (Fin t)).Copy G) := by
  refine ⟨⟨⟨Sum.elim u w, ?_⟩, ?_⟩⟩
  · rintro (a | a) (b | b) hab
    · simp [completeBipartiteGraph] at hab
    · exact hadj a b
    · exact (hadj b a).symm
    · simp [completeBipartiteGraph] at hab
  · rintro (a | a) (b | b) hab
    · exact congrArg Sum.inl (u.injective hab)
    · exact absurd hab (hdisj a b)
    · exact absurd hab.symm (hdisj b a)
    · exact congrArg Sum.inr (w.injective hab)

private lemma free_induce {V : Type*} {G : SimpleGraph V} {s : ℕ}
    (hfree : (completeBipartiteGraph (Fin s) (Fin s)).Free G) (S : Set V) :
    (completeBipartiteGraph (Fin s) (Fin s)).Free (G.induce S) := by
  rintro ⟨c⟩
  exact hfree ⟨(SimpleGraph.Embedding.induce S).toCopy.comp c⟩

/-! ### Uniform path-induced rooted trees (`UTree`) -/

private inductive UTree (V : Type*) (ζ : ℕ) : ℕ → Type _
  | leaf (r : V) : UTree V ζ 0
  | node {η : ℕ} (r : V) (ch : Fin ζ → UTree V ζ η) : UTree V ζ (η + 1)

private def UTree.root {V : Type*} {ζ η : ℕ} : UTree V ζ η → V
  | .leaf r => r
  | .node r _ => r

private noncomputable def UTree.verts {V : Type*} {ζ : ℕ} : ∀ {η : ℕ}, UTree V ζ η → Finset V
  | 0, .leaf r => {r}
  | _ + 1, .node r ch => insert r (Finset.univ.biUnion fun i => (ch i).verts)

private lemma UTree.root_mem_verts {V : Type*} {ζ : ℕ} :
    ∀ {η : ℕ} (T : UTree V ζ η), T.root ∈ T.verts
  | 0, .leaf r => Finset.mem_singleton_self r
  | _ + 1, .node r _ => Finset.mem_insert_self r _

private lemma UTree.card_verts_succ_le {V : Type*} {ζ : ℕ} (hζ : 2 ≤ ζ) :
    ∀ {η : ℕ} (T : UTree V ζ η), T.verts.card + 1 ≤ 2 * ζ ^ η
  | 0, .leaf r => by simp [UTree.verts]
  | η + 1, .node r ch => by
    have h1 : (UTree.node r ch).verts.card ≤ 1 + (Finset.univ.biUnion fun i => (ch i).verts).card := by
      simpa [UTree.verts, add_comm] using Finset.card_insert_le r (Finset.univ.biUnion fun i => (ch i).verts)
    have h2 : (Finset.univ.biUnion fun i => (ch i).verts).card ≤ ∑ i : Fin ζ, (ch i).verts.card :=
      Finset.card_biUnion_le
    have h3 : ∑ i : Fin ζ, (ch i).verts.card ≤ ∑ _i : Fin ζ, (2 * ζ ^ η - 1) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hi := UTree.card_verts_succ_le hζ (ch i)
      omega
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h3
    have hpos : 1 ≤ 2 * ζ ^ η := by
      have : 1 ≤ ζ ^ η := Nat.one_le_pow η ζ (by omega)
      omega
    have h4 : ζ * (2 * ζ ^ η - 1) + 2 ≤ 2 * ζ ^ (η + 1) := by
      rw [pow_succ']
      zify [hpos]
      nlinarith
    omega

private lemma UTree.card_verts_le_pow {V : Type*} {ζ : ℕ} (hζ : 2 ≤ ζ) {η : ℕ}
    (T : UTree V ζ η) : T.verts.card ≤ ζ ^ (η + 1) := by
  have h1 := T.card_verts_succ_le hζ
  have h2 : 2 * ζ ^ η ≤ ζ * ζ ^ η := Nat.mul_le_mul_right _ hζ
  rw [pow_succ']
  omega

private def UTree.IsValid {V : Type*} (G : SimpleGraph V) {ζ : ℕ} :
    ∀ {η : ℕ}, UTree V ζ η → Prop
  | 0, .leaf _ => True
  | _ + 1, .node r ch =>
    (∀ i, r ∉ (ch i).verts) ∧
    (∀ i j, i ≠ j → Disjoint (ch i).verts (ch j).verts) ∧
    (∀ i, G.Adj r (ch i).root) ∧
    (∀ i, ∀ v ∈ (ch i).verts, v ≠ (ch i).root → ¬ G.Adj r v) ∧
    (∀ i, (ch i).IsValid G)

private def UTree.castHeight {V : Type*} {ζ η₁ η₂ : ℕ} (heq : η₁ = η₂) (T : UTree V ζ η₁) :
    UTree V ζ η₂ := heq ▸ T

private lemma UTree.castHeight_root {V : Type*} {ζ η₁ η₂ : ℕ} (heq : η₁ = η₂) (T : UTree V ζ η₁) :
    (T.castHeight heq).root = T.root := by
  subst heq; rfl

private lemma UTree.castHeight_verts {V : Type*} {ζ η₁ η₂ : ℕ} (heq : η₁ = η₂) (T : UTree V ζ η₁) :
    (T.castHeight heq).verts = T.verts := by
  subst heq; rfl

private lemma UTree.castHeight_isValid {V : Type*} {G : SimpleGraph V} {ζ η₁ η₂ : ℕ}
    (heq : η₁ = η₂) (T : UTree V ζ η₁) :
    (T.castHeight heq).IsValid G ↔ T.IsValid G := by
  subst heq; exact Iff.rfl

private def UTree.map {V W : Type*} {ζ : ℕ} (e : V ↪ W) :
    ∀ {η : ℕ}, UTree V ζ η → UTree W ζ η
  | 0, .leaf r => .leaf (e r)
  | _ + 1, .node r ch => .node (e r) (fun i => (ch i).map e)

private lemma UTree.map_root {V W : Type*} {ζ : ℕ} (e : V ↪ W) :
    ∀ {η : ℕ} (T : UTree V ζ η), (T.map e).root = e T.root
  | 0, .leaf _ => rfl
  | _ + 1, .node _ _ => rfl

private lemma UTree.map_verts {V W : Type*} {ζ : ℕ} (e : V ↪ W) :
    ∀ {η : ℕ} (T : UTree V ζ η), (T.map e).verts = T.verts.map e
  | 0, .leaf r => by simp [UTree.map, UTree.verts]
  | _ + 1, .node r ch => by
    ext w
    simp only [UTree.map, UTree.verts, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_univ,
      true_and, Finset.mem_map]
    constructor
    · rintro (rfl | ⟨i, hi⟩)
      · exact ⟨r, Or.inl rfl, rfl⟩
      · rw [UTree.map_verts e (ch i)] at hi
        obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hi
        exact ⟨v, Or.inr ⟨i, hv⟩, rfl⟩
    · rintro ⟨v, rfl | ⟨i, hv⟩, rfl⟩
      · exact Or.inl rfl
      · right
        refine ⟨i, ?_⟩
        rw [UTree.map_verts e (ch i)]
        exact Finset.mem_map.mpr ⟨v, hv, rfl⟩

private lemma UTree.map_isValid {V W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W}
    {ζ : ℕ} (e : V ↪ W) (he : ∀ u v, G'.Adj (e u) (e v) ↔ G.Adj u v) :
    ∀ {η : ℕ} {T : UTree V ζ η}, T.IsValid G → (T.map e).IsValid G'
  | 0, .leaf _, _ => trivial
  | _ + 1, .node r ch, hvalid => by
    obtain ⟨hnot, hdisj, hadj, hno, hval⟩ := hvalid
    change (∀ i, e r ∉ ((ch i).map e).verts) ∧ _ ∧ _ ∧ _ ∧ _
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro i hi
      rw [UTree.map_verts] at hi
      obtain ⟨v, hv, hveq⟩ := Finset.mem_map.mp hi
      exact hnot i (e.injective hveq ▸ hv)
    · intro i j hij
      rw [UTree.map_verts, UTree.map_verts, Finset.disjoint_left]
      intro w hwi hwj
      obtain ⟨v₁, hv₁, rfl⟩ := Finset.mem_map.mp hwi
      obtain ⟨v₂, hv₂, hv12⟩ := Finset.mem_map.mp hwj
      exact Finset.disjoint_left.mp (hdisj i j hij) hv₁ (e.injective hv12.symm ▸ hv₂)
    · intro i
      rw [UTree.map_root]
      exact (he r (ch i).root).mpr (hadj i)
    · intro i w hw hne hadjw
      rw [UTree.map_verts] at hw
      rw [UTree.map_root] at hne
      obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hw
      exact hno i v hv (fun h => hne (congrArg e h)) ((he r v).mp hadjw)
    · intro i
      exact UTree.map_isValid e he (hval i)

private def UTree.restrict {V : Type*} {ζ₁ ζ₂ : ℕ} (σ : Fin ζ₁ ↪ Fin ζ₂) :
    ∀ {η : ℕ}, UTree V ζ₂ η → UTree V ζ₁ η
  | 0, .leaf r => .leaf r
  | _ + 1, .node r ch => .node r (fun i => (ch (σ i)).restrict σ)

private lemma UTree.restrict_root {V : Type*} {ζ₁ ζ₂ : ℕ} (σ : Fin ζ₁ ↪ Fin ζ₂) :
    ∀ {η : ℕ} (T : UTree V ζ₂ η), (T.restrict σ).root = T.root
  | 0, .leaf _ => rfl
  | _ + 1, .node _ _ => rfl

private lemma UTree.restrict_verts_subset {V : Type*} {ζ₁ ζ₂ : ℕ} (σ : Fin ζ₁ ↪ Fin ζ₂) :
    ∀ {η : ℕ} (T : UTree V ζ₂ η), (T.restrict σ).verts ⊆ T.verts
  | 0, .leaf _ => Finset.Subset.refl _
  | _ + 1, .node r ch => by
    intro v hv
    simp only [UTree.restrict, UTree.verts, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_univ,
      true_and] at hv ⊢
    rcases hv with rfl | ⟨i, hi⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨σ i, UTree.restrict_verts_subset σ (ch (σ i)) hi⟩

private lemma UTree.restrict_isValid {V : Type*} {G : SimpleGraph V} {ζ₁ ζ₂ : ℕ}
    (σ : Fin ζ₁ ↪ Fin ζ₂) :
    ∀ {η : ℕ} {T : UTree V ζ₂ η}, T.IsValid G → (T.restrict σ).IsValid G
  | 0, .leaf _, _ => trivial
  | _ + 1, .node r ch, hvalid => by
    obtain ⟨hnot, hdisj, hadj, hno, hval⟩ := hvalid
    change (∀ i, r ∉ ((ch (σ i)).restrict σ).verts) ∧ _ ∧ _ ∧ _ ∧ _
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro i hi
      exact hnot (σ i) (UTree.restrict_verts_subset σ (ch (σ i)) hi)
    · intro i j hij
      exact (hdisj (σ i) (σ j) (fun h => hij (σ.injective h))).mono
        (UTree.restrict_verts_subset σ _) (UTree.restrict_verts_subset σ _)
    · intro i
      rw [UTree.restrict_root]
      exact hadj (σ i)
    · intro i v hv hne
      rw [UTree.restrict_root] at hne
      exact hno (σ i) v (UTree.restrict_verts_subset σ _ hv) hne
    · intro i
      exact UTree.restrict_isValid σ (hval (σ i))

private lemma UTree.castHeight_restrict {V : Type*} {ζ₁ ζ₂ η₁ η₂ : ℕ}
    (σ : Fin ζ₁ ↪ Fin ζ₂) (heq : η₁ = η₂) (T : UTree V ζ₂ η₁) :
    ((T.castHeight heq).restrict σ).verts = (T.restrict σ).verts := by
  subst heq; rfl

/-! ### Avoiding a vertex set & finding pairwise disjoint subtrees (Lemma 2.1) -/

private lemma UTree.avoid_set {V : Type*} {G : SimpleGraph V} {ζ ζ' : ℕ} :
    ∀ {η : ℕ} (T : UTree V ζ' η), T.IsValid G →
      ∀ (X : Finset V), T.root ∉ X → X.card + ζ ≤ ζ' →
        ∃ T' : UTree V ζ η, T'.IsValid G ∧ T'.root = T.root ∧ T'.verts ⊆ T.verts ∧
          Disjoint T'.verts X
  | 0, .leaf r, _, X, hrX, _ => by
    refine ⟨.leaf r, trivial, rfl, Finset.Subset.refl _, ?_⟩
    rw [UTree.verts, Finset.disjoint_singleton_left]
    exact hrX
  | η + 1, .node r ch, hvalid, X, hrX, hcard => by
    obtain ⟨hnot, hdisj, hadj, hno, hval⟩ := hvalid
    have hinj : Function.Injective (fun i : Fin ζ' => (ch i).root) := by
      intro i j hij
      dsimp only at hij
      by_contra hne
      have hj : (ch i).root ∈ (ch j).verts := by rw [hij]; exact (ch j).root_mem_verts
      exact Finset.disjoint_left.mp (hdisj i j hne) (ch i).root_mem_verts hj
    let badIdx : Finset (Fin ζ') := Finset.univ.filter fun i => (ch i).root ∈ X
    have hbad_le : badIdx.card ≤ X.card := by
      calc badIdx.card = (badIdx.image (fun i => (ch i).root)).card :=
            (Finset.card_image_of_injective badIdx hinj).symm
        _ ≤ X.card := Finset.card_le_card (fun v hv => by
            obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
            exact (Finset.mem_filter.mp hi).2)
    let goodIdx : Finset (Fin ζ') := Finset.univ.filter fun i => (ch i).root ∉ X
    have hsplit : badIdx.card + goodIdx.card = ζ' := by
      simpa [badIdx, goodIdx] using card_filter_add_not (Finset.univ : Finset (Fin ζ'))
        (fun i => (ch i).root ∈ X)
    obtain ⟨σ, hσ⟩ := exists_emb_of_card_ge (show ζ ≤ goodIdx.card by omega)
    have hrec : ∀ j : Fin ζ, ∃ S : UTree V ζ η, S.IsValid G ∧ S.root = (ch (σ j)).root ∧
        S.verts ⊆ (ch (σ j)).verts ∧ Disjoint S.verts X := fun j =>
      UTree.avoid_set (ch (σ j)) (hval (σ j)) X (Finset.mem_filter.mp (hσ j)).2 hcard
    choose ch' hch'_val hch'_root hch'_sub hch'_disj using hrec
    refine ⟨.node r ch', ?_, rfl, ?_, ?_⟩
    · refine ⟨?_, ?_, ?_, ?_, hch'_val⟩
      · intro j hj; exact hnot (σ j) (hch'_sub j hj)
      · intro i j hij
        exact (hdisj (σ i) (σ j) (fun h => hij (σ.injective h))).mono (hch'_sub i) (hch'_sub j)
      · intro j; rw [hch'_root j]; exact hadj (σ j)
      · intro j v hv hne; rw [hch'_root j] at hne; exact hno (σ j) v (hch'_sub j hv) hne
    · intro v hv
      simp only [UTree.verts, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_univ, true_and] at hv ⊢
      rcases hv with rfl | ⟨j, hj⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨σ j, hch'_sub j hj⟩
    · rw [Finset.disjoint_left]
      intro v hv hvX
      simp only [UTree.verts, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_univ, true_and] at hv
      rcases hv with rfl | ⟨j, hj⟩
      · exact hrX hvX
      · exact Finset.disjoint_left.mp (hch'_disj j) hj hvX

private lemma UTree.getdisjt {V : Type*} {G : SimpleGraph V} {ζ η : ℕ} (hζ : 2 ≤ ζ) :
    ∀ {k : ℕ} (T : Fin k → UTree V (k * ζ ^ (η + 1)) η),
      (∀ i, (T i).IsValid G) →
      (∀ i j, i ≠ j → (T i).root ∉ (T j).verts) →
      ∃ T' : Fin k → UTree V ζ η,
        (∀ i, (T' i).IsValid G) ∧
        (∀ i, (T' i).root = (T i).root) ∧
        (∀ i, (T' i).verts ⊆ (T i).verts) ∧
        (∀ i j, i ≠ j → Disjoint (T' i).verts (T' j).verts) := by
  intro k T hval hroots
  suffices hstep : ∀ (m : ℕ) (hm : m ≤ k), ∃ T' : Fin m → UTree V ζ η,
      (∀ i : Fin m, (T' i).IsValid G) ∧
      (∀ i : Fin m, (T' i).root = (T ⟨i.1, Nat.lt_of_lt_of_le i.2 hm⟩).root) ∧
      (∀ i : Fin m, (T' i).verts ⊆ (T ⟨i.1, Nat.lt_of_lt_of_le i.2 hm⟩).verts) ∧
      (∀ i j : Fin m, i ≠ j → Disjoint (T' i).verts (T' j).verts) by
    obtain ⟨T', h1, h2, h3, h4⟩ := hstep k le_rfl
    exact ⟨T', h1, h2, h3, h4⟩
  intro m hm
  induction m with
  | zero => exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i,
      fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ m ih =>
    obtain ⟨T', h1, h2, h3, h4⟩ := ih (by omega)
    let X : Finset V := Finset.univ.biUnion fun i : Fin m => (T' i).verts
    have hXcard : X.card ≤ m * ζ ^ (η + 1) := by
      calc X.card ≤ ∑ i : Fin m, (T' i).verts.card := Finset.card_biUnion_le
        _ ≤ ∑ _i : Fin m, ζ ^ (η + 1) := Finset.sum_le_sum fun i _ => (T' i).card_verts_le_pow hζ
        _ = m * ζ ^ (η + 1) := by simp
    have hrX : (T ⟨m, by omega⟩).root ∉ X := by
      intro hr
      obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hr
      have hilt : i.1 < m := i.2
      exact hroots ⟨m, by omega⟩ ⟨i.1, by omega⟩
        (by intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega) (h3 i hi)
    have hζ_le : ζ ≤ ζ ^ (η + 1) := Nat.le_self_pow (Nat.succ_ne_zero η) ζ
    have hcard_ok : X.card + ζ ≤ k * ζ ^ (η + 1) := by
      have hm1 : (m + 1) * ζ ^ (η + 1) ≤ k * ζ ^ (η + 1) := Nat.mul_le_mul_right _ hm
      have : m * ζ ^ (η + 1) + ζ ^ (η + 1) = (m + 1) * ζ ^ (η + 1) := by ring
      omega
    obtain ⟨S, hSval, hSroot, hSsub, hSdisj⟩ :=
      UTree.avoid_set (T ⟨m, by omega⟩) (hval ⟨m, by omega⟩) X hrX hcard_ok
    let T'' : Fin (m + 1) → UTree V ζ η := fun i =>
      if h : i.1 < m then T' ⟨i.1, h⟩ else S
    refine ⟨T'', ?_, ?_, ?_, ?_⟩
    · intro i; dsimp only [T'']; split_ifs with hi
      · exact h1 ⟨i.1, hi⟩
      · exact hSval
    · intro i; dsimp only [T'']; split_ifs with hi
      · exact h2 ⟨i.1, hi⟩
      · have him : i.1 = m := by have := i.2; omega
        have hfin : (⟨i.1, Nat.lt_of_lt_of_le i.2 hm⟩ : Fin k) = ⟨m, by omega⟩ := Fin.ext him
        rw [hfin]; exact hSroot
    · intro i; dsimp only [T'']; split_ifs with hi
      · exact h3 ⟨i.1, hi⟩
      · have him : i.1 = m := by have := i.2; omega
        have hfin : (⟨i.1, Nat.lt_of_lt_of_le i.2 hm⟩ : Fin k) = ⟨m, by omega⟩ := Fin.ext him
        rw [hfin]; exact hSsub
    · intro i j hij
      dsimp only [T'']
      by_cases hi : i.1 < m <;> by_cases hj : j.1 < m <;> simp only [hi, hj, ↓reduceDIte]
      · refine h4 ⟨i.1, hi⟩ ⟨j.1, hj⟩ (fun h => hij (Fin.ext ?_))
        have hv := congrArg Fin.val h
        exact hv
      · exact hSdisj.symm.mono_left (Finset.subset_biUnion_of_mem (fun a : Fin m => (T' a).verts)
          (Finset.mem_univ (⟨i.1, hi⟩ : Fin m)))
      · exact hSdisj.mono_right (Finset.subset_biUnion_of_mem (fun a : Fin m => (T' a).verts)
          (Finset.mem_univ (⟨j.1, hj⟩ : Fin m)))
      · exfalso
        have hi2 := i.2; have hj2 := j.2
        exact hij (Fin.ext (by omega))

/-! ### `t`-bad vertices, shrinking, and counting (Lemmas 2.2 & 2.3) -/

private def UTree.IsBad {V : Type*} (G : SimpleGraph V) (t : ℕ) (u : V) {ζ : ℕ} :
    ∀ {η : ℕ}, UTree V ζ η → Prop
  | 0, .leaf _ => False
  | _ + 1, .node _ ch =>
    (t * (Finset.univ.filter fun i : Fin ζ => ¬ G.Adj u (ch i).root).card < ζ) ∨
    (∃ i : Fin ζ, (ch i).IsBad G t u)

private lemma UTree.shrink {V : Type*} {G : SimpleGraph V} {t ζ : ℕ} (ht : 1 ≤ t) (u : V) :
    ∀ {η : ℕ} (T : UTree V (t * ζ) η), T.IsValid G → ¬ T.IsBad G t u →
      ∃ S : UTree V ζ η, S.IsValid G ∧ S.root = T.root ∧ S.verts ⊆ T.verts ∧
        ∀ v ∈ S.verts, v ≠ S.root → ¬ G.Adj u v
  | 0, .leaf r, _, _ => ⟨.leaf r, trivial, rfl, Finset.Subset.refl _, fun v hv hne => by
      simp [UTree.verts, UTree.root] at hv hne; exact absurd hv hne⟩
  | η + 1, .node r ch, hvalid, hnbad => by
    obtain ⟨hnot, hdisj, hadj, hno, hval⟩ := hvalid
    simp only [UTree.IsBad, not_or, not_lt, not_exists] at hnbad
    obtain ⟨hgood_card, hchild_nbad⟩ := hnbad
    have hge : ζ ≤ (Finset.univ.filter fun i : Fin (t * ζ) => ¬ G.Adj u (ch i).root).card :=
      Nat.le_of_mul_le_mul_left hgood_card (by omega)
    obtain ⟨σ, hσ⟩ := exists_emb_of_card_ge hge
    have hrec : ∀ j : Fin ζ, ∃ S : UTree V ζ η, S.IsValid G ∧ S.root = (ch (σ j)).root ∧
        S.verts ⊆ (ch (σ j)).verts ∧ ∀ v ∈ S.verts, v ≠ S.root → ¬ G.Adj u v := fun j =>
      UTree.shrink ht u (ch (σ j)) (hval (σ j)) (hchild_nbad (σ j))
    choose S hSval hSroot hSsub hSno using hrec
    refine ⟨.node r S, ?_, rfl, ?_, ?_⟩
    · refine ⟨?_, ?_, ?_, ?_, hSval⟩
      · intro j hj; exact hnot (σ j) (hSsub j hj)
      · intro i j hij
        exact (hdisj (σ i) (σ j) (fun h => hij (σ.injective h))).mono (hSsub i) (hSsub j)
      · intro j; rw [hSroot j]; exact hadj (σ j)
      · intro j v hv hne; rw [hSroot j] at hne; exact hno (σ j) v (hSsub j hv) hne
    · intro v hv
      simp only [UTree.verts, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_univ, true_and] at hv ⊢
      rcases hv with rfl | ⟨j, hj⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨σ j, hSsub j hj⟩
    · intro v hv hne
      simp only [UTree.verts, UTree.root, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_univ,
        true_and] at hv hne
      rcases hv with rfl | ⟨j, hj⟩
      · exact absurd rfl hne
      · by_cases hvr : v = (S j).root
        · rw [hvr, hSroot j]
          exact (Finset.mem_filter.mp (hσ j)).2
        · exact hSno j v hj hvr

private def internalBound (M : ℕ) : ℕ → ℕ
  | 0 => 0
  | η + 1 => 1 + M * internalBound M η

private lemma internalBound_mono {M : ℕ} {a b : ℕ} (h : a ≤ b) :
    internalBound M a ≤ internalBound M b := by
  induction h with
  | refl => exact le_rfl
  | @step k _ ih =>
    have h1 : ∀ n, internalBound M n ≤ internalBound M (n + 1) := by
      intro n
      induction n with
      | zero => simp [internalBound]
      | succ n ihn =>
        simp only [internalBound]
        exact Nat.add_le_add_left (Nat.mul_le_mul_left M ihn) 1
    exact ih.trans (h1 k)

private lemma card_bad_at_children {V : Type*} [Fintype V] {G : SimpleGraph V} {t m : ℕ}
    (ht : 1 ≤ t) (hm : 1 ≤ m) (hfree : (completeBipartiteGraph (Fin t) (Fin t)).Free G)
    (c : Fin (t * m) ↪ V) :
    (Finset.univ.filter fun u : V => u ∉ Set.range c ∧
      t * (Finset.univ.filter fun i : Fin (t * m) => ¬ G.Adj u (c i)).card < t * m).card ≤ t - 1 := by
  by_contra hgt
  have hge : t ≤ (Finset.univ.filter fun u : V => u ∉ Set.range c ∧
      t * (Finset.univ.filter fun i : Fin (t * m) => ¬ G.Adj u (c i)).card < t * m).card := by omega
  obtain ⟨u, hu⟩ := exists_emb_of_card_ge hge
  let N : Fin t → Finset (Fin (t * m)) := fun a =>
    Finset.univ.filter fun i => ¬ G.Adj (u a) (c i)
  have hNcard : ∀ a : Fin t, (N a).card ≤ m - 1 := by
    intro a
    have hlt := (Finset.mem_filter.mp (hu a)).2.2
    have : (N a).card < m := Nat.lt_of_mul_lt_mul_left hlt
    omega
  let U : Finset (Fin (t * m)) := Finset.univ.biUnion N
  have hUcard : U.card ≤ t * (m - 1) := by
    calc U.card ≤ ∑ a : Fin t, (N a).card := Finset.card_biUnion_le
      _ ≤ ∑ _a : Fin t, (m - 1) := Finset.sum_le_sum fun a _ => hNcard a
      _ = t * (m - 1) := by simp
  let Good : Finset (Fin (t * m)) := Finset.univ \ U
  have hGood_card : t ≤ Good.card := by
    have h1 : Good.card = t * m - U.card := by
      simpa using card_sdiff_univ U
    have h2 : t * (m - 1) + t = t * m := by
      zify [hm]; ring
    omega
  obtain ⟨w, hw⟩ := exists_emb_of_card_ge hGood_card
  have hcopy : Nonempty ((completeBipartiteGraph (Fin t) (Fin t)).Copy G) := by
    refine ktt_copy_of_bipartite u (w.trans c) ?_ ?_
    · intro a b hab
      have hnot := (Finset.mem_filter.mp (hu a)).2.1
      exact hnot ⟨w b, hab.symm⟩
    · intro a b
      have hwb : w b ∉ U := (Finset.mem_sdiff.mp (hw b)).2
      have hnotN : w b ∉ N a := fun h => hwb (Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ a, h⟩)
      simp only [N, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnotN
      exact hnotN
  exact hfree hcopy

private lemma UTree.card_bad_le {V : Type*} [Fintype V] {G : SimpleGraph V} {t m : ℕ}
    (ht : 1 ≤ t) (hm : 1 ≤ m) (hfree : (completeBipartiteGraph (Fin t) (Fin t)).Free G) :
    ∀ {η : ℕ} (T : UTree V (t * m) η), T.IsValid G →
      (Finset.univ.filter fun u : V => u ∉ T.verts ∧ T.IsBad G t u).card ≤
        (t - 1) * internalBound (t * m) η
  | 0, .leaf _, _ => by simp [UTree.IsBad, internalBound]
  | η + 1, .node r ch, hvalid => by
    obtain ⟨_, hdisj, _, _, hval⟩ := hvalid
    let c : Fin (t * m) ↪ V :=
      ⟨fun i => (ch i).root, fun i j hij => by
        dsimp only at hij
        by_contra hne
        have hj : (ch i).root ∈ (ch j).verts := by rw [hij]; exact (ch j).root_mem_verts
        exact Finset.disjoint_left.mp (hdisj i j hne) (ch i).root_mem_verts hj⟩
    let S0 : Finset V := Finset.univ.filter fun u => u ∉ Set.range c ∧
      t * (Finset.univ.filter fun i : Fin (t * m) => ¬ G.Adj u (c i)).card < t * m
    let Si : Fin (t * m) → Finset V := fun i =>
      Finset.univ.filter fun u => u ∉ (ch i).verts ∧ (ch i).IsBad G t u
    have hsub : (Finset.univ.filter fun u : V => u ∉ (UTree.node r ch).verts ∧ (UTree.node r ch).IsBad G t u) ⊆
        S0 ∪ Finset.univ.biUnion Si := by
      intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, UTree.IsBad] at hu
      obtain ⟨hu_not, hbad | ⟨i, hi⟩⟩ := hu
      · refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ u, ?_, hbad⟩)
        rintro ⟨i, rfl⟩
        exact hu_not (Finset.mem_insert_of_mem
          (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, (ch i).root_mem_verts⟩))
      · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
          Finset.mem_filter.mpr ⟨Finset.mem_univ u, ?_, hi⟩⟩)
        intro hmem
        exact hu_not (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hmem⟩))
    have h0 : S0.card ≤ t - 1 := card_bad_at_children ht hm hfree c
    have hi_le : ∀ i, (Si i).card ≤ (t - 1) * internalBound (t * m) η :=
      fun i => UTree.card_bad_le ht hm hfree (ch i) (hval i)
    calc (Finset.univ.filter fun u : V => u ∉ (UTree.node r ch).verts ∧ (UTree.node r ch).IsBad G t u).card
        ≤ (S0 ∪ Finset.univ.biUnion Si).card := Finset.card_le_card hsub
      _ ≤ S0.card + (Finset.univ.biUnion Si).card := Finset.card_union_le _ _
      _ ≤ (t - 1) + ∑ i : Fin (t * m), (Si i).card :=
          Nat.add_le_add h0 Finset.card_biUnion_le
      _ ≤ (t - 1) + ∑ _i : Fin (t * m), ((t - 1) * internalBound (t * m) η) :=
          Nat.add_le_add_left (Finset.sum_le_sum fun i _ => hi_le i) _
      _ = (t - 1) * internalBound (t * m) (η + 1) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, internalBound]
          ring

/-! ### Edge bound without path-induced uniform trees (Theorem 2.4) -/

private def vertBound (t : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | 1, ζ => ζ
  | η + 2, ζ =>
    let ζ' := t * (ζ * ζ ^ (η + 2))
    vertBound t (η + 1) ζ' + ζ + (t - 1) * internalBound ζ' (η + 1) + 2 * ζ' ^ (η + 1)

private lemma edge_bound_of_no_utree {t : ℕ} (ht : 2 ≤ t) :
    ∀ (η : ℕ), 1 ≤ η → ∀ (ζ : ℕ), 2 ≤ ζ →
      ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
        (completeBipartiteGraph (Fin t) (Fin t)).Free G →
        (∀ T : UTree V ζ η, ¬ T.IsValid G) →
        G.edgeFinset.card ≤ vertBound t η ζ * Fintype.card V := by
  intro η
  induction η with
  | zero => intro h; omega
  | succ η ih =>
    cases η with
    | zero =>
      intro _ ζ _ V _ G _ hno
      have hdeg : ∀ v : V, G.degree v < ζ := by
        intro v
        by_contra hge
        have hge' : ζ ≤ (G.neighborFinset v).card := by
          simpa [SimpleGraph.card_neighborFinset_eq_degree] using not_lt.mp hge
        obtain ⟨w, hw⟩ := exists_emb_of_card_ge hge'
        let T : UTree V ζ 1 := .node v (fun i => .leaf (w i))
        refine hno T ⟨?_, ?_, ?_, ?_, fun _ => trivial⟩
        · intro i hi
          simp only [UTree.verts, Finset.mem_singleton] at hi
          exact G.ne_of_adj ((G.mem_neighborFinset v (w i)).mp (hw i)) hi
        · intro i j hij
          simp only [UTree.verts, Finset.disjoint_singleton]
          exact fun heq => hij (w.injective heq)
        · intro i
          exact (G.mem_neighborFinset v (w i)).mp (hw i)
        · intro i x hx hne
          simp only [UTree.verts, UTree.root, Finset.mem_singleton] at hx hne
          exact absurd hx hne
      have h2 : 2 * G.edgeFinset.card ≤ ζ * Fintype.card V := by
        rw [← SimpleGraph.sum_degrees_eq_twice_card_edges]
        calc ∑ v : V, G.degree v ≤ ∑ _v : V, ζ := Finset.sum_le_sum fun v _ => (hdeg v).le
          _ = ζ * Fintype.card V := by simp [mul_comm]
      dsimp only [vertBound]
      omega
    | succ η =>
      intro _ ζ hζ V _ G hfree hno
      let m0 : ℕ := ζ * ζ ^ (η + 2)
      let ζ' : ℕ := t * m0
      have hm0 : 1 ≤ m0 := by
        have : 1 ≤ ζ ^ (η + 2) := Nat.one_le_pow _ _ (by omega)
        dsimp only [m0]; nlinarith
      have hζ'2 : 2 ≤ ζ' := by dsimp only [ζ']; nlinarith
      have hclaim1 : ∀ u : V, (Finset.univ.filter fun v : V =>
          G.Adj u v ∧ ∃ J : UTree V ζ' (η + 1), J.IsValid G ∧ J.root = v ∧
            u ∉ J.verts ∧ ¬ J.IsBad G t u).card ≤ ζ - 1 := by
        intro u
        by_contra hgt
        have hge : ζ ≤ (Finset.univ.filter fun v : V =>
            G.Adj u v ∧ ∃ J : UTree V ζ' (η + 1), J.IsValid G ∧ J.root = v ∧
              u ∉ J.verts ∧ ¬ J.IsBad G t u).card := by omega
        obtain ⟨v, hv⟩ := exists_emb_of_card_ge hge
        have hexJ : ∀ i : Fin ζ, ∃ J : UTree V ζ' (η + 1), J.IsValid G ∧ J.root = v i ∧
            u ∉ J.verts ∧ ¬ J.IsBad G t u := fun i => (Finset.mem_filter.mp (hv i)).2.2
        choose J hJval hJroot hJu hJnbad using hexJ
        have hshrink : ∀ i : Fin ζ, ∃ J' : UTree V m0 (η + 1),
            J'.IsValid G ∧ J'.root = v i ∧ J'.verts ⊆ (J i).verts ∧
            ∀ x ∈ J'.verts, x ≠ v i → ¬ G.Adj u x := by
          intro i
          obtain ⟨J', h1, h2, h3, h4⟩ := UTree.shrink (by omega : 1 ≤ t) u (J i) (hJval i) (hJnbad i)
          rw [hJroot i] at h2
          exact ⟨J', h1, h2, h3, fun x hx hne => h4 x hx (h2.symm ▸ hne)⟩
        choose J' hJ'val hJ'root hJ'sub hJ'nadj using hshrink
        have hroots_disj : ∀ i j : Fin ζ, i ≠ j → (J' i).root ∉ (J' j).verts := by
          intro i j hij hmem
          rw [hJ'root i] at hmem
          have hvij : v i ≠ v j := fun h => hij (v.injective h)
          exact hJ'nadj j (v i) hmem hvij (Finset.mem_filter.mp (hv i)).2.1
        obtain ⟨H', hH'val, hH'root, hH'sub, hH'disj⟩ :=
          UTree.getdisjt hζ J' hJ'val hroots_disj
        refine hno (.node u H') ⟨?_, hH'disj, ?_, ?_, hH'val⟩
        · intro i huH
          exact hJu i (hJ'sub i (hH'sub i huH))
        · intro i
          rw [hH'root i, hJ'root i]
          exact (Finset.mem_filter.mp (hv i)).2.1
        · intro i x hx hne
          rw [hH'root i, hJ'root i] at hne
          exact hJ'nadj i x (hH'sub i hx) hne
      let P : Finset V := Finset.univ.filter fun v : V =>
        ∃ J : UTree V ζ' (η + 1), J.IsValid G ∧ J.root = v
      let Q : Finset V := Finset.univ.filter fun v : V => v ∉ P
      have hlim : ∀ v : P, ∃ J : UTree V ζ' (η + 1), J.IsValid G ∧ J.root = v.1 :=
        fun v => (Finset.mem_filter.mp v.2).2
      choose Jv hJv_val hJv_root using hlim
      let GQ := G.induce (Q : Set V)
      have hGQ_no : ∀ T : UTree (Q : Set V) ζ' (η + 1), ¬ T.IsValid GQ := by
        intro T hT
        let eQ : (Q : Set V) ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
        have hlift : (T.map eQ).IsValid G :=
          UTree.map_isValid eQ (fun _ _ => Iff.rfl) hT
        have hrP : T.root.1 ∈ P :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, T.map eQ, hlift, UTree.map_root eQ T⟩
        exact (Finset.mem_filter.mp T.root.2).2 hrP
      have hGQ_edges : GQ.edgeFinset.card ≤ vertBound t (η + 1) ζ' * Fintype.card (Q : Set V) :=
        ih (by omega) ζ' hζ'2 (Q : Set V) GQ (free_induce hfree (Q : Set V)) hGQ_no
      have hQcard_le : Fintype.card (Q : Set V) ≤ Fintype.card V := by
        simpa [Fintype.card_coe] using Q.card_le_univ
      let EQ : Finset (Sym2 V) := G.edgeFinset.filter fun e => ∀ x ∈ e, x ∈ Q
      let EP : Finset (Sym2 V) := G.edgeFinset.filter fun e => ¬ (∀ x ∈ e, x ∈ Q)
      have hEsplit : G.edgeFinset.card = EQ.card + EP.card :=
        (card_filter_add_not G.edgeFinset (fun e => ∀ x ∈ e, x ∈ Q)).symm
      have hEQ_le : EQ.card ≤ GQ.edgeFinset.card := by
        have hsub : EQ ⊆ GQ.edgeFinset.map ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩ := by
          intro e he
          obtain ⟨heG, heQ⟩ := Finset.mem_filter.mp he
          induction e using Sym2.ind with
          | _ x y =>
            have hx : x ∈ Q := heQ x (Sym2.mem_mk_left x y)
            have hy : y ∈ Q := heQ y (Sym2.mem_mk_right x y)
            rw [Finset.mem_map]
            refine ⟨s(⟨x, hx⟩, ⟨y, hy⟩), ?_, rfl⟩
            rw [SimpleGraph.mem_edgeFinset] at heG ⊢
            exact heG
        exact (Finset.card_le_card hsub).trans (by rw [Finset.card_map])
      let DirP : Finset (V × V) := Finset.univ.filter fun p : V × V => G.Adj p.1 p.2 ∧ p.2 ∈ P
      have hEP_le : EP.card ≤ DirP.card := by
        have hsurj : EP ⊆ DirP.image (fun p => s(p.1, p.2)) := by
          intro e he
          obtain ⟨heG, heNotQ⟩ := Finset.mem_filter.mp he
          rw [SimpleGraph.mem_edgeFinset] at heG
          induction e using Sym2.ind with
          | _ x y =>
            have hadj : G.Adj x y := heG
            by_cases hyP : y ∈ P
            · exact Finset.mem_image.mpr ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj, hyP⟩, rfl⟩
            · have hyQ : y ∈ Q := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyP⟩
              have hxP : x ∈ P := by
                by_contra hxnotP
                have hxQ : x ∈ Q := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxnotP⟩
                apply heNotQ
                intro z hz
                rcases Sym2.mem_iff.mp hz with rfl | rfl <;> assumption
              exact Finset.mem_image.mpr ⟨(y, x),
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj.symm, hxP⟩, Sym2.eq_swap⟩
        exact (Finset.card_le_card hsurj).trans Finset.card_image_le
      let Bset : Finset (V × V) := DirP.filter fun p =>
        ∃ hp : p.2 ∈ P, p.1 ∉ (Jv ⟨p.2, hp⟩).verts ∧ ¬ (Jv ⟨p.2, hp⟩).IsBad G t p.1
      let Cset : Finset (V × V) := DirP.filter fun p =>
        ∃ hp : p.2 ∈ P, p.1 ∉ (Jv ⟨p.2, hp⟩).verts ∧ (Jv ⟨p.2, hp⟩).IsBad G t p.1
      let Dset : Finset (V × V) := DirP.filter fun p =>
        ∃ hp : p.2 ∈ P, p.1 ∈ (Jv ⟨p.2, hp⟩).verts
      have hDirP_sub : DirP ⊆ Bset ∪ Cset ∪ Dset := by
        intro p hp
        have hpP : p.2 ∈ P := (Finset.mem_filter.mp hp).2.2
        by_cases hmem : p.1 ∈ (Jv ⟨p.2, hpP⟩).verts
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, hpP, hmem⟩)
        · by_cases hbad : (Jv ⟨p.2, hpP⟩).IsBad G t p.1
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, hpP, hmem, hbad⟩))
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, hpP, hmem, hbad⟩))
      have hBcard : Bset.card ≤ ζ * Fintype.card V := by
        have hfib : Bset.card = ∑ u : V, (Bset.filter fun p => p.1 = u).card := by
          rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (fun _ _ => Finset.mem_univ _)]
        rw [hfib]
        calc ∑ u : V, (Bset.filter fun p => p.1 = u).card
            ≤ ∑ _u : V, ζ := by
              refine Finset.sum_le_sum fun u _ => ?_
              let F : Finset V := Finset.univ.filter fun v : V =>
                G.Adj u v ∧ ∃ J : UTree V ζ' (η + 1), J.IsValid G ∧ J.root = v ∧
                  u ∉ J.verts ∧ ¬ J.IsBad G t u
              have hsubF : (Bset.filter fun p => p.1 = u) ⊆ F.image (fun v => (u, v)) := by
                intro p hp
                obtain ⟨hpB, rfl⟩ := Finset.mem_filter.mp hp
                obtain ⟨hpDir, hpP, hnot, hnbad⟩ := Finset.mem_filter.mp hpB
                obtain ⟨_, hadj, _⟩ := Finset.mem_filter.mp hpDir
                exact Finset.mem_image.mpr ⟨p.2, Finset.mem_filter.mpr
                  ⟨Finset.mem_univ _, hadj, Jv ⟨p.2, hpP⟩, hJv_val ⟨p.2, hpP⟩, hJv_root ⟨p.2, hpP⟩,
                    hnot, hnbad⟩, rfl⟩
              have hle1 : (Bset.filter fun p => p.1 = u).card ≤ F.card :=
                (Finset.card_le_card hsubF).trans Finset.card_image_le
              have hle2 : F.card ≤ ζ - 1 := hclaim1 u
              omega
          _ = ζ * Fintype.card V := by simp [mul_comm]
      have hCcard : Cset.card ≤ (t - 1) * internalBound ζ' (η + 1) * Fintype.card V := by
        have hfib : Cset.card = ∑ v : V, (Cset.filter fun p => p.2 = v).card := by
          rw [Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (fun _ _ => Finset.mem_univ _)]
        rw [hfib]
        calc ∑ v : V, (Cset.filter fun p => p.2 = v).card
            ≤ ∑ _v : V, ((t - 1) * internalBound ζ' (η + 1)) := by
              refine Finset.sum_le_sum fun v _ => ?_
              by_cases hvP : v ∈ P
              · let F : Finset V := Finset.univ.filter fun u : V =>
                  u ∉ (Jv ⟨v, hvP⟩).verts ∧ (Jv ⟨v, hvP⟩).IsBad G t u
                have hsubF : (Cset.filter fun p => p.2 = v) ⊆ F.image (fun u => (u, v)) := by
                  intro p hp
                  obtain ⟨hpC, rfl⟩ := Finset.mem_filter.mp hp
                  obtain ⟨_, hpP, hnot, hbad⟩ := Finset.mem_filter.mp hpC
                  exact Finset.mem_image.mpr ⟨p.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot, hbad⟩, rfl⟩
                exact ((Finset.card_le_card hsubF).trans Finset.card_image_le).trans
                  (UTree.card_bad_le (by omega : 1 ≤ t) hm0 hfree (Jv ⟨v, hvP⟩) (hJv_val ⟨v, hvP⟩))
              · have hempty : Cset.filter (fun p => p.2 = v) = ∅ := by
                  rw [Finset.filter_eq_empty_iff]
                  intro p hp hEq
                  exact hvP (hEq ▸ (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.2)
                rw [hempty, Finset.card_empty]
                exact Nat.zero_le _
          _ = (t - 1) * internalBound ζ' (η + 1) * Fintype.card V := by simp [mul_comm]
      have hDcard : Dset.card ≤ 2 * ζ' ^ (η + 1) * Fintype.card V := by
        have hfib : Dset.card = ∑ v : V, (Dset.filter fun p => p.2 = v).card := by
          rw [Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (fun _ _ => Finset.mem_univ _)]
        rw [hfib]
        calc ∑ v : V, (Dset.filter fun p => p.2 = v).card
            ≤ ∑ _v : V, (2 * ζ' ^ (η + 1)) := by
              refine Finset.sum_le_sum fun v _ => ?_
              by_cases hvP : v ∈ P
              · have hsubF : (Dset.filter fun p => p.2 = v) ⊆ (Jv ⟨v, hvP⟩).verts.image (fun u => (u, v)) := by
                  intro p hp
                  obtain ⟨hpD, rfl⟩ := Finset.mem_filter.mp hp
                  obtain ⟨_, hpP, hmem⟩ := Finset.mem_filter.mp hpD
                  exact Finset.mem_image.mpr ⟨p.1, hmem, rfl⟩
                have hle1 : (Dset.filter fun p => p.2 = v).card ≤ (Jv ⟨v, hvP⟩).verts.card :=
                  (Finset.card_le_card hsubF).trans Finset.card_image_le
                have hle2 := (Jv ⟨v, hvP⟩).card_verts_succ_le hζ'2
                omega
              · have hempty : Dset.filter (fun p => p.2 = v) = ∅ := by
                  rw [Finset.filter_eq_empty_iff]
                  intro p hp hEq
                  exact hvP (hEq ▸ (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.2)
                rw [hempty, Finset.card_empty]
                exact Nat.zero_le _
          _ = 2 * ζ' ^ (η + 1) * Fintype.card V := by simp [mul_comm]
      have hDirP_le : DirP.card ≤ Bset.card + Cset.card + Dset.card :=
        (Finset.card_le_card hDirP_sub).trans
          ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
      have hGQ_le : GQ.edgeFinset.card ≤ vertBound t (η + 1) ζ' * Fintype.card V :=
        hGQ_edges.trans (Nat.mul_le_mul_left _ hQcard_le)
      calc G.edgeFinset.card
          = EQ.card + EP.card := hEsplit
        _ ≤ GQ.edgeFinset.card + DirP.card := Nat.add_le_add hEQ_le hEP_le
        _ ≤ vertBound t (η + 1) ζ' * Fintype.card V +
              (ζ * Fintype.card V + (t - 1) * internalBound ζ' (η + 1) * Fintype.card V +
                2 * ζ' ^ (η + 1) * Fintype.card V) := by omega
        _ = (vertBound t (η + 1) ζ' + ζ + (t - 1) * internalBound ζ' (η + 1) +
              2 * ζ' ^ (η + 1)) * Fintype.card V := by ring
        _ = vertBound t (η + 2) ζ * Fintype.card V := rfl

/-! ### Tree depth & parent structure for `H.IsTree` -/

private lemma walk_getVert_concat_length {V : Type*} {H : SimpleGraph V} :
    ∀ {u v w : V} (p : H.Walk u v) (h : H.Adj v w), (p.concat h).getVert p.length = v
  | _, _, _, .nil, _ => rfl
  | _, _, _, .cons _ q, h => walk_getVert_concat_length q h

private lemma path_length_eq_dist {h : ℕ} {H : SimpleGraph (Fin h)} (hTree : H.IsTree)
    (r₀ x : Fin h) (p : H.Path r₀ x) : p.1.length = H.dist r₀ x := by
  have hreach : H.Reachable r₀ x := hTree.connected r₀ x
  obtain ⟨w, hw⟩ := hreach.exists_walk_length_eq_dist
  have huniq := (hTree.existsUnique_path r₀ x).unique p.2 w.bypass_isPath
  have hle1 : p.1.length ≤ H.dist r₀ x := by
    rw [huniq, ← hw]
    exact w.length_bypass_le_length
  have hle2 : H.dist r₀ x ≤ p.1.length := SimpleGraph.dist_le p.1
  omega

private lemma dist_lt_card {h : ℕ} {H : SimpleGraph (Fin h)} (hTree : H.IsTree)
    (r₀ x : Fin h) : H.dist r₀ x < h := by
  obtain ⟨p, hp, _⟩ := hTree.existsUnique_path r₀ x
  have hlen : p.length = H.dist r₀ x := path_length_eq_dist hTree r₀ x ⟨p, hp⟩
  have hcard : p.support.length ≤ h := by
    have h1 := List.toFinset_card_of_nodup hp.support_nodup
    have h2 : p.support.toFinset.card ≤ Fintype.card (Fin h) := Finset.card_le_univ _
    simp only [Fintype.card_fin] at h2
    omega
  have hsupp : p.support.length = p.length + 1 := p.length_support
  omega

private lemma tree_adj_dist_cases {h : ℕ} {H : SimpleGraph (Fin h)} (hTree : H.IsTree)
    (r₀ x y : Fin h) (hadj : H.Adj x y) :
    H.dist r₀ y = H.dist r₀ x + 1 ∨ H.dist r₀ x = H.dist r₀ y + 1 := by
  obtain ⟨px, hpx, _⟩ := hTree.existsUnique_path r₀ x
  obtain ⟨py, hpy, _⟩ := hTree.existsUnique_path r₀ y
  have hdx : px.length = H.dist r₀ x := path_length_eq_dist hTree r₀ x ⟨px, hpx⟩
  have hdy : py.length = H.dist r₀ y := path_length_eq_dist hTree r₀ y ⟨py, hpy⟩
  by_cases hyx : y ∈ px.support
  · by_cases hxy : x ∈ py.support
    · exfalso
      have htake_y : (px.takeUntil y hyx).IsPath := hpx.takeUntil hyx
      have htake_x : (py.takeUntil x hxy).IsPath := hpy.takeUntil hxy
      have hpy_eq : py = px.takeUntil y hyx := (hTree.existsUnique_path r₀ y).unique hpy htake_y
      have hpx_eq : px = py.takeUntil x hxy := (hTree.existsUnique_path r₀ x).unique hpx htake_x
      have hle1 : py.length ≤ px.length := by rw [hpy_eq]; exact px.length_takeUntil_le_length hyx
      have hle2 : px.length ≤ py.length := by rw [hpx_eq]; exact py.length_takeUntil_le_length hxy
      have hdrop : (px.dropUntil y hyx).length = 0 := by
        have := congrArg SimpleGraph.Walk.length (px.take_spec hyx)
        rw [SimpleGraph.Walk.length_append, ← hpy_eq] at this
        omega
      exact H.ne_of_adj hadj (SimpleGraph.Walk.eq_of_length_eq_zero hdrop).symm
    · right
      have hcat : (py.concat hadj.symm).IsPath := hpy.concat hxy hadj.symm
      have hlen := path_length_eq_dist hTree r₀ x ⟨py.concat hadj.symm, hcat⟩
      rw [SimpleGraph.Walk.length_concat, hdy] at hlen
      exact hlen.symm
  · left
    have hcat : (px.concat hadj).IsPath := hpx.concat hyx hadj
    have hlen := path_length_eq_dist hTree r₀ y ⟨px.concat hadj, hcat⟩
    rw [SimpleGraph.Walk.length_concat, hdx] at hlen
    exact hlen.symm

private lemma tree_parent_unique {h : ℕ} {H : SimpleGraph (Fin h)} (hTree : H.IsTree)
    (r₀ x y₁ y₂ : Fin h)
    (h1 : H.Adj y₁ x) (hd1 : H.dist r₀ y₁ < H.dist r₀ x)
    (h2 : H.Adj y₂ x) (hd2 : H.dist r₀ y₂ < H.dist r₀ x) : y₁ = y₂ := by
  obtain ⟨p1, hp1, _⟩ := hTree.existsUnique_path r₀ y₁
  obtain ⟨p2, hp2, _⟩ := hTree.existsUnique_path r₀ y₂
  have hlen1 : p1.length = H.dist r₀ y₁ := path_length_eq_dist hTree r₀ y₁ ⟨p1, hp1⟩
  have hlen2 : p2.length = H.dist r₀ y₂ := path_length_eq_dist hTree r₀ y₂ ⟨p2, hp2⟩
  have hx1 : x ∉ p1.support := by
    intro hx
    have hle : H.dist r₀ x ≤ H.dist r₀ y₁ := by
      rw [← hlen1]
      exact (SimpleGraph.dist_le (p1.takeUntil x hx)).trans (p1.length_takeUntil_le_length hx)
    omega
  have hx2 : x ∉ p2.support := by
    intro hx
    have hle : H.dist r₀ x ≤ H.dist r₀ y₂ := by
      rw [← hlen2]
      exact (SimpleGraph.dist_le (p2.takeUntil x hx)).trans (p2.length_takeUntil_le_length hx)
    omega
  have hc1 : (p1.concat h1).IsPath := hp1.concat hx1 h1
  have hc2 : (p2.concat h2).IsPath := hp2.concat hx2 h2
  have heq : p1.concat h1 = p2.concat h2 := (hTree.existsUnique_path r₀ x).unique hc1 hc2
  have hlen_eq : p1.length = p2.length := by
    have := congrArg SimpleGraph.Walk.length heq
    simp only [SimpleGraph.Walk.length_concat] at this
    omega
  have hv1 : (p1.concat h1).getVert p1.length = y₁ := walk_getVert_concat_length p1 h1
  have hv2 : (p2.concat h2).getVert p2.length = y₂ := walk_getVert_concat_length p2 h2
  rw [← hv1, ← hv2, heq, hlen_eq]

private lemma tree_exists_parent {h : ℕ} {H : SimpleGraph (Fin h)} (hTree : H.IsTree)
    (r₀ x : Fin h) (hx : x ≠ r₀) :
    ∃ p : Fin h, H.Adj p x ∧ H.dist r₀ p + 1 = H.dist r₀ x := by
  obtain ⟨px, hpx, _⟩ := hTree.existsUnique_path r₀ x
  have hlen : px.length = H.dist r₀ x := path_length_eq_dist hTree r₀ x ⟨px, hpx⟩
  have hrev_path : px.reverse.IsPath := hpx.reverse
  cases hrev : px.reverse with
  | nil => exact absurd rfl hx
  | @cons _ p _ hadj rest =>
    refine ⟨p, hadj.symm, ?_⟩
    have hrest_path : rest.reverse.IsPath := by
      have : (SimpleGraph.Walk.cons hadj rest).IsPath := hrev ▸ hrev_path
      exact this.of_cons.reverse
    have hdp : rest.reverse.length = H.dist r₀ p :=
      path_length_eq_dist hTree r₀ p ⟨rest.reverse, hrest_path⟩
    have hlen_rev : px.reverse.length = rest.length + 1 := by rw [hrev]; rfl
    rw [SimpleGraph.Walk.length_reverse] at hlen_rev hdp
    omega

/-! ### Decorated subtrees & growing one vertex at a time (Section 3) -/

private structure Decorated {V : Type*} {h : ℕ} (G : SimpleGraph V) (H : SimpleGraph (Fin h))
    (r₀ : Fin h) (S : Finset (Fin h)) (ζ : ℕ) where
  f : Fin h → V
  inj : Set.InjOn f S
  induced : ∀ x ∈ S, ∀ y ∈ S, G.Adj (f x) (f y) ↔ H.Adj x y
  T : ∀ x ∈ S, UTree V ζ (h - H.dist r₀ x)
  valid : ∀ x (hx : x ∈ S), (T x hx).IsValid G
  root_eq : ∀ x (hx : x ∈ S), (T x hx).root = f x
  disj : ∀ x (hx : x ∈ S), ∀ y (hy : y ∈ S), x ≠ y → Disjoint (T x hx).verts (T y hy).verts
  no_cross : ∀ x ∈ S, ∀ y (hy : y ∈ S), x ≠ y →
    ∀ w ∈ (T y hy).verts, w ≠ f y → ¬ G.Adj (f x) w

private lemma grow_decorated {V : Type*} [Fintype V] {h t ζ ζ' : ℕ}
    {G : SimpleGraph V} {H : SimpleGraph (Fin h)} {r₀ p z : Fin h} {S : Finset (Fin h)}
    (ht : 2 ≤ t) (hfree : (completeBipartiteGraph (Fin t) (Fin t)).Free G)
    (hζ : 2 ≤ ζ)
    (hζ' : t * ζ + S.card * (t - 1) * internalBound (t * ζ) h + 1 ≤ ζ')
    (hz_not : z ∉ S) (hp : p ∈ S)
    (hpz : H.Adj p z) (hdz : H.dist r₀ z = H.dist r₀ p + 1) (hdz_lt : H.dist r₀ z < h)
    (huniq_nbr : ∀ x ∈ S, H.Adj x z → x = p)
    (D : Decorated G H r₀ S ζ') :
    Nonempty (Decorated G H r₀ (insert z S) ζ) := by
  have htz_le : t * ζ ≤ ζ' := by omega
  have hζ_le_tz : ζ ≤ t * ζ := Nat.le_mul_of_pos_left ζ (by omega)
  let σ₀ : Fin (t * ζ) ↪ Fin ζ' :=
    ⟨fun i => ⟨i.1, by omega⟩, fun a b hab => Fin.ext (by
      have hv := congrArg Fin.val hab; exact hv)⟩
  let σ₁ : Fin ζ ↪ Fin ζ' :=
    ⟨fun i => ⟨i.1, by omega⟩, fun a b hab => Fin.ext (by
      have hv := congrArg Fin.val hab; exact hv)⟩
  let Sv : ∀ v (hv : v ∈ S), UTree V (t * ζ) (h - H.dist r₀ v) :=
    fun v hv => (D.T v hv).restrict σ₀
  have hSv_val : ∀ v (hv : v ∈ S), (Sv v hv).IsValid G :=
    fun v hv => UTree.restrict_isValid σ₀ (D.valid v hv)
  have hSv_root : ∀ v (hv : v ∈ S), (Sv v hv).root = D.f v :=
    fun v hv => (UTree.restrict_root σ₀ (D.T v hv)).trans (D.root_eq v hv)
  have hSv_sub : ∀ v (hv : v ∈ S), (Sv v hv).verts ⊆ (D.T v hv).verts :=
    fun v hv => UTree.restrict_verts_subset σ₀ (D.T v hv)
  have hhp : h - H.dist r₀ p = (h - H.dist r₀ z) + 1 := by omega
  let Tp_cast : UTree V ζ' ((h - H.dist r₀ z) + 1) := (D.T p hp).castHeight hhp
  cases hTp : Tp_cast with
  | node rp chp =>
    have hrp_eq : rp = D.f p := by
      have h1 : (UTree.node rp chp).root = (D.T p hp).root := by
        rw [← hTp]; exact UTree.castHeight_root hhp (D.T p hp)
      exact h1.trans (D.root_eq p hp)
    have hTp_verts : (UTree.node rp chp).verts = (D.T p hp).verts := by
      rw [← hTp]; exact UTree.castHeight_verts hhp (D.T p hp)
    have hTp_val : (UTree.node rp chp).IsValid G := by
      rw [← hTp]; exact (UTree.castHeight_isValid hhp (D.T p hp)).mpr (D.valid p hp)
    obtain ⟨hch_not, hch_disj, hch_adj, hch_no, hch_val⟩ := hTp_val
    have hSp_cast : (Sv p hp).verts = ((UTree.node rp chp).restrict σ₀).verts := by
      rw [← hTp]; exact (UTree.castHeight_restrict σ₀ hhp (D.T p hp)).symm
    have hdisj_tail : ∀ i : Fin ζ', t * ζ ≤ i.1 → Disjoint (chp i).verts (Sv p hp).verts := by
      intro i hi
      rw [hSp_cast, Finset.disjoint_left]
      intro w hw hwS
      simp only [UTree.restrict, UTree.verts, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_univ,
        true_and] at hwS
      rcases hwS with rfl | ⟨j, hj⟩
      · exact hch_not i hw
      · have hij : i ≠ σ₀ j := by
          intro heq
          have hv : i.1 = j.1 := congrArg Fin.val heq
          have hjlt := j.2
          omega
        exact Finset.disjoint_left.mp (hch_disj i (σ₀ j) hij) hw (UTree.restrict_verts_subset σ₀ _ hj)
    let tailIdx : Finset (Fin ζ') := Finset.univ.filter fun i => t * ζ ≤ i.1
    have htail_card : tailIdx.card = ζ' - t * ζ := by
      have h1 : (Finset.univ.filter fun i : Fin ζ' => i.1 < t * ζ).card = t * ζ := by
        let e : Fin (t * ζ) ≃ {i : Fin ζ' // i.1 < t * ζ} :=
          { toFun := fun a => ⟨⟨a.1, by omega⟩, a.2⟩
            invFun := fun b => ⟨b.1.1, b.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        have hfc := Fintype.card_congr e
        rw [Fintype.card_fin, Fintype.card_subtype] at hfc
        exact hfc.symm
      have h2 := card_filter_add_not (Finset.univ : Finset (Fin ζ')) (fun i : Fin ζ' => i.1 < t * ζ)
      have hge_eq : (Finset.univ.filter fun i : Fin ζ' => ¬ i.1 < t * ζ) = tailIdx := by
        ext i; simp [tailIdx]
      rw [hge_eq, Finset.card_univ, Fintype.card_fin] at h2
      omega
    have hch_inj : Function.Injective (fun i : Fin ζ' => (chp i).root) := by
      intro i j hij
      dsimp only at hij
      by_contra hne
      have hj : (chp i).root ∈ (chp j).verts := by rw [hij]; exact (chp j).root_mem_verts
      exact Finset.disjoint_left.mp (hch_disj i j hne) (chp i).root_mem_verts hj
    let badAll : Finset V := S.attach.biUnion fun v =>
      Finset.univ.filter fun u : V => u ∉ (Sv v.1 v.2).verts ∧ (Sv v.1 v.2).IsBad G t u
    have hbadAll_card : badAll.card ≤ S.card * ((t - 1) * internalBound (t * ζ) h) := by
      calc badAll.card
          ≤ ∑ v ∈ S.attach, (Finset.univ.filter fun u : V => u ∉ (Sv v.1 v.2).verts ∧ (Sv v.1 v.2).IsBad G t u).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _v ∈ S.attach, ((t - 1) * internalBound (t * ζ) h) := by
            refine Finset.sum_le_sum fun v _ => ?_
            have h1 := UTree.card_bad_le (by omega : 1 ≤ t) (by omega : 1 ≤ ζ) hfree (Sv v.1 v.2) (hSv_val v.1 v.2)
            exact h1.trans (Nat.mul_le_mul_left _ (internalBound_mono (Nat.sub_le h _)))
        _ = S.card * ((t - 1) * internalBound (t * ζ) h) := by simp
    let badTail : Finset (Fin ζ') := tailIdx.filter fun i => (chp i).root ∈ badAll
    have hbadTail_le : badTail.card ≤ badAll.card := by
      calc badTail.card = (badTail.image (fun i => (chp i).root)).card :=
            (Finset.card_image_of_injective badTail hch_inj).symm
        _ ≤ badAll.card := Finset.card_le_card (fun u hu => by
            obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hu
            exact (Finset.mem_filter.mp hi).2)
    have hgood_nonempty : (tailIdx.filter fun i => (chp i).root ∉ badAll).Nonempty := by
      have hsplit := card_filter_add_not tailIdx (fun i => (chp i).root ∈ badAll)
      have hbad_bound : badTail.card ≤ S.card * (t - 1) * internalBound (t * ζ) h := by
        have : S.card * ((t - 1) * internalBound (t * ζ) h) = S.card * (t - 1) * internalBound (t * ζ) h := by ring
        omega
      have hpos : 0 < (tailIdx.filter fun i => (chp i).root ∉ badAll).card := by
        dsimp only [badTail] at hbad_bound; omega
      exact Finset.card_pos.mp hpos
    obtain ⟨i₀, hi₀⟩ := hgood_nonempty
    obtain ⟨hi₀_tail, hi₀_nbadAll⟩ := Finset.mem_filter.mp hi₀
    have hi₀_ge : t * ζ ≤ i₀.1 := (Finset.mem_filter.mp hi₀_tail).2
    let q : V := (chp i₀).root
    have hq_in_Tp : q ∈ (D.T p hp).verts := by
      rw [← hTp_verts]
      exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨i₀, Finset.mem_univ _, (chp i₀).root_mem_verts⟩)
    have hq_ne_fp : q ≠ D.f p := by
      rw [← hrp_eq]
      exact fun h => hch_not i₀ (h ▸ (chp i₀).root_mem_verts)
    have hq_not_Sv : ∀ v (hv : v ∈ S), q ∉ (Sv v hv).verts := by
      intro v hv
      by_cases hvp : v = p
      · subst hvp
        exact Finset.disjoint_left.mp (hdisj_tail i₀ hi₀_ge) (chp i₀).root_mem_verts
      · exact fun hmem => Finset.disjoint_left.mp (D.disj p hp v hv (Ne.symm hvp))
          hq_in_Tp (hSv_sub v hv hmem)
    have hq_nbad : ∀ v (hv : v ∈ S), ¬ (Sv v hv).IsBad G t q := by
      intro v hv hbad
      exact hi₀_nbadAll (Finset.mem_biUnion.mpr ⟨⟨v, hv⟩, Finset.mem_attach S _,
        Finset.mem_filter.mpr ⟨Finset.mem_univ q, hq_not_Sv v hv, hbad⟩⟩)
    have hshrink : ∀ v (hv : v ∈ S), ∃ R : UTree V ζ (h - H.dist r₀ v),
        R.IsValid G ∧ R.root = D.f v ∧ R.verts ⊆ (Sv v hv).verts ∧
        ∀ w ∈ R.verts, w ≠ D.f v → ¬ G.Adj q w := by
      intro v hv
      obtain ⟨R, h1, h2, h3, h4⟩ := UTree.shrink (by omega : 1 ≤ t) q (Sv v hv) (hSv_val v hv) (hq_nbad v hv)
      rw [hSv_root v hv] at h2
      exact ⟨R, h1, h2, h3, fun w hw hne => h4 w hw (h2.symm ▸ hne)⟩
    choose Rv hRv_val hRv_root hRv_sub hRv_nadj using hshrink
    let Rq : UTree V ζ (h - H.dist r₀ z) := (chp i₀).restrict σ₁
    have hRq_val : Rq.IsValid G := UTree.restrict_isValid σ₁ (hch_val i₀)
    have hRq_root : Rq.root = q := UTree.restrict_root σ₁ (chp i₀)
    have hRq_sub_ch : Rq.verts ⊆ (chp i₀).verts := UTree.restrict_verts_subset σ₁ (chp i₀)
    have hRq_sub_Tp : Rq.verts ⊆ (D.T p hp).verts := fun w hw => by
      rw [← hTp_verts]
      exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨i₀, Finset.mem_univ _, hRq_sub_ch hw⟩)
    let f' : Fin h → V := fun x => if x = z then q else D.f x
    have hq_not_fS : ∀ x ∈ S, D.f x ≠ q := by
      intro x hx heq
      have hxin : q ∈ (Sv x hx).verts := by
        rw [← heq, ← hSv_root x hx]
        exact (Sv x hx).root_mem_verts
      exact hq_not_Sv x hx hxin
    let T' : ∀ x ∈ insert z S, UTree V ζ (h - H.dist r₀ x) := fun x hx =>
      if hxz : x = z then hxz ▸ Rq
      else Rv x (by rcases Finset.mem_insert.mp hx with rfl | hxS; exact absurd rfl hxz; exact hxS)
    have hT'_z : ∀ (hx : z ∈ insert z S), T' z hx = Rq := fun hx => dif_pos rfl
    have hT'_S : ∀ x (hx : x ∈ S) (hx' : x ∈ insert z S), T' x hx' = Rv x hx := by
      intro x hx hx'
      have hxz : x ≠ z := fun h => hz_not (h ▸ hx)
      exact dif_neg hxz
    refine ⟨⟨f', ?_, ?_, T', ?_, ?_, ?_, ?_⟩⟩
    · -- inj
      intro x hx y hy hxy
      rcases Finset.mem_insert.mp (Finset.mem_coe.mp hx) with hxz | hxS <;>
        rcases Finset.mem_insert.mp (Finset.mem_coe.mp hy) with hyz | hyS
      · exact hxz.trans hyz.symm
      · exfalso
        have hyne : y ≠ z := fun h => hz_not (h ▸ hyS)
        simp only [f', hxz, hyne, ↓reduceIte] at hxy
        exact hq_not_fS y hyS hxy.symm
      · exfalso
        have hxne : x ≠ z := fun h => hz_not (h ▸ hxS)
        simp only [f', hxne, hyz, ↓reduceIte] at hxy
        exact hq_not_fS x hxS hxy
      · have hxne : x ≠ z := fun h => hz_not (h ▸ hxS)
        have hyne : y ≠ z := fun h => hz_not (h ▸ hyS)
        simp only [f', hxne, hyne, ↓reduceIte] at hxy
        exact D.inj hxS hyS hxy
    · -- induced
      intro x hx y hy
      rcases Finset.mem_insert.mp hx with hxz | hxS <;>
        rcases Finset.mem_insert.mp hy with hyz | hyS
      · rw [hxz, hyz]; simp
      · have hyne : y ≠ z := fun h => hz_not (h ▸ hyS)
        rw [hxz]
        simp only [f', ↓reduceIte, hyne]
        by_cases hyp : y = p
        · rw [hyp]
          have hadjG : G.Adj q (D.f p) := (hrp_eq ▸ hch_adj i₀).symm
          exact iff_of_true hadjG hpz.symm
        · have hnotH : ¬ H.Adj z y := fun h => hyp (huniq_nbr y hyS h.symm)
          have hnotG : ¬ G.Adj q (D.f y) := fun h =>
            D.no_cross y hyS p hp hyp q hq_in_Tp hq_ne_fp h.symm
          exact iff_of_false hnotG hnotH
      · have hxne : x ≠ z := fun h => hz_not (h ▸ hxS)
        rw [hyz]
        simp only [f', ↓reduceIte, hxne]
        by_cases hxp : x = p
        · rw [hxp]
          have hadjG : G.Adj (D.f p) q := hrp_eq ▸ hch_adj i₀
          exact iff_of_true hadjG hpz
        · have hnotH : ¬ H.Adj x z := fun h => hxp (huniq_nbr x hxS h)
          have hnotG : ¬ G.Adj (D.f x) q := D.no_cross x hxS p hp hxp q hq_in_Tp hq_ne_fp
          exact iff_of_false hnotG hnotH
      · have hxne : x ≠ z := fun h => hz_not (h ▸ hxS)
        have hyne : y ≠ z := fun h => hz_not (h ▸ hyS)
        simp only [f', hxne, hyne, ↓reduceIte]
        exact D.induced x hxS y hyS
    · -- valid
      intro x hx
      rcases Finset.mem_insert.mp hx with hxz | hxS
      · subst hxz; rw [hT'_z hx]; exact hRq_val
      · rw [hT'_S x hxS hx]; exact hRv_val x hxS
    · -- root_eq
      intro x hx
      rcases Finset.mem_insert.mp hx with hxz | hxS
      · subst hxz; rw [hT'_z hx]; simp [f', hRq_root]
      · have hxne : x ≠ z := fun h => hz_not (h ▸ hxS)
        rw [hT'_S x hxS hx]; simp [f', hxne, hRv_root x hxS]
    · -- disj
      intro x hx y hy hxy
      rcases Finset.mem_insert.mp hx with hxz | hxS <;>
        rcases Finset.mem_insert.mp hy with hyz | hyS
      · exact absurd (hxz.trans hyz.symm) hxy
      · subst hxz
        rw [hT'_z hx, hT'_S y hyS hy]
        by_cases hyp : y = p
        · subst hyp
          exact (hdisj_tail i₀ hi₀_ge).mono hRq_sub_ch (hRv_sub y hyS)
        · exact (D.disj p hp y hyS (Ne.symm hyp)).mono hRq_sub_Tp ((hRv_sub y hyS).trans (hSv_sub y hyS))
      · subst hyz
        rw [hT'_S x hxS hx, hT'_z hy]
        by_cases hxp : x = p
        · subst hxp
          exact (hdisj_tail i₀ hi₀_ge).symm.mono (hRv_sub x hxS) hRq_sub_ch
        · exact (D.disj x hxS p hp hxp).mono ((hRv_sub x hxS).trans (hSv_sub x hxS)) hRq_sub_Tp
      · rw [hT'_S x hxS hx, hT'_S y hyS hy]
        exact (D.disj x hxS y hyS hxy).mono ((hRv_sub x hxS).trans (hSv_sub x hxS))
          ((hRv_sub y hyS).trans (hSv_sub y hyS))
    · -- no_cross
      intro x hx y hy hxy w hw hne
      rcases Finset.mem_insert.mp hx with hxz | hxS <;>
        rcases Finset.mem_insert.mp hy with hyz | hyS
      · exact absurd (hxz.trans hyz.symm) hxy
      · have hyne : y ≠ z := fun h => hz_not (h ▸ hyS)
        rw [hT'_S y hyS hy] at hw
        simp only [f', hxz, hyne, ↓reduceIte] at hne ⊢
        exact hRv_nadj y hyS w hw hne
      · have hxne : x ≠ z := fun h => hz_not (h ▸ hxS)
        have hw' : w ∈ Rq.verts := by
          have : T' y hy = hyz ▸ Rq := dif_pos hyz
          rw [this] at hw
          cases hyz; exact hw
        simp only [f', hxne, hyz, ↓reduceIte] at hne ⊢
        by_cases hxp : x = p
        · rw [hxp, ← hrp_eq]
          exact hch_no i₀ w (hRq_sub_ch hw') hne
        · have hw_ne_fp : w ≠ D.f p := by
            rw [← hrp_eq]
            exact fun h => hch_not i₀ (h ▸ hRq_sub_ch hw')
          exact D.no_cross x hxS p hp hxp w (hRq_sub_Tp hw') hw_ne_fp
      · have hxne : x ≠ z := fun h => hz_not (h ▸ hxS)
        have hyne : y ≠ z := fun h => hz_not (h ▸ hyS)
        simp only [f', hxne, hyne, ↓reduceIte] at hne ⊢
        rw [hT'_S y hyS hy] at hw
        exact D.no_cross x hxS y hyS hxy w ((hSv_sub y hyS) ((hRv_sub y hyS) hw)) hne

private def ζSeq (t h : ℕ) : ℕ → ℕ
  | 0 => 2
  | k + 1 =>
    let z := ζSeq t h k
    t * z + h * (t - 1) * internalBound (t * z) h + 1

private lemma ζSeq_ge_two {t : ℕ} (ht : 1 ≤ t) (h k : ℕ) : 2 ≤ ζSeq t h k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    simp only [ζSeq]
    have hmul : 2 ≤ t * ζSeq t h k := by nlinarith
    omega

private lemma grow_all_decorated {V : Type*} [Fintype V] {h t : ℕ}
    {G : SimpleGraph V} {H : SimpleGraph (Fin h)} (hTree : H.IsTree) (r₀ : Fin h)
    (ht : 2 ≤ t) (hfree : (completeBipartiteGraph (Fin t) (Fin t)).Free G) :
    ∀ (k : ℕ) (S : Finset (Fin h)),
      r₀ ∈ S →
      (∀ x ∈ S, ∀ y, H.Adj x y → H.dist r₀ y < H.dist r₀ x → y ∈ S) →
      S.card + k = h →
      Decorated G H r₀ S (ζSeq t h k) →
      Nonempty (H ↪g G) := by
  intro k
  induction k with
  | zero =>
    intro S _ _ hcard D
    have hSuniv : S = Finset.univ := Finset.eq_univ_of_card S (by simp; omega)
    refine ⟨⟨⟨D.f, fun a b hab => D.inj (hSuniv ▸ Finset.mem_univ a) (hSuniv ▸ Finset.mem_univ b) hab⟩,
      fun {a b} => D.induced a (hSuniv ▸ Finset.mem_univ a) b (hSuniv ▸ Finset.mem_univ b)⟩⟩
  | succ k ih =>
    intro S hr₀ hdown hcard D
    let Sc : Finset (Fin h) := Finset.univ \ S
    have hSc_ne : Sc.Nonempty := by
      have h1 : Sc.card = h - S.card := by
        simpa [Sc] using card_sdiff_univ S
      exact Finset.card_pos.mp (by omega)
    obtain ⟨z, hzSc, hzMin⟩ := Finset.exists_min_image Sc (fun x => H.dist r₀ x) hSc_ne
    have hz_not : z ∉ S := (Finset.mem_sdiff.mp hzSc).2
    have hz_ne_r₀ : z ≠ r₀ := fun h => hz_not (h ▸ hr₀)
    obtain ⟨p, hpz, hdz⟩ := tree_exists_parent hTree r₀ z hz_ne_r₀
    have hpS : p ∈ S := by
      by_contra hpnot
      have hpSc : p ∈ Sc := Finset.mem_sdiff.mpr ⟨Finset.mem_univ p, hpnot⟩
      have hle := hzMin p hpSc
      omega
    have huniq_nbr : ∀ x ∈ S, H.Adj x z → x = p := by
      intro x hxS hxz
      rcases tree_adj_dist_cases hTree r₀ x z hxz with h1 | h2
      · exact tree_parent_unique hTree r₀ z x p hxz (by omega) hpz (by omega)
      · exfalso
        exact hz_not (hdown x hxS z hxz (by omega))
    have hζ'_ok : t * ζSeq t h k + S.card * (t - 1) * internalBound (t * ζSeq t h k) h + 1 ≤
        ζSeq t h (k + 1) := by
      simp only [ζSeq]
      have hSle : S.card ≤ h := by omega
      have hmul : S.card * (t - 1) * internalBound (t * ζSeq t h k) h ≤
          h * (t - 1) * internalBound (t * ζSeq t h k) h :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hSle)
      omega
    obtain ⟨D'⟩ := grow_decorated ht hfree (ζSeq_ge_two (by omega : 1 ≤ t) h k) hζ'_ok hz_not hpS hpz hdz.symm
      (dist_lt_card hTree r₀ z) huniq_nbr D
    refine ih (insert z S) (Finset.mem_insert_of_mem hr₀) ?_ ?_ D'
    · intro x hx y hxy hdy
      rcases Finset.mem_insert.mp hx with hxz | hxS
      · rw [hxz] at hxy hdy
        have hyp : y = p := tree_parent_unique hTree r₀ z y p hxy.symm hdy hpz (by omega)
        exact Finset.mem_insert_of_mem (hyp ▸ hpS)
      · exact Finset.mem_insert_of_mem (hdown x hxS y hxy hdy)
    · rw [Finset.card_insert_of_notMem hz_not]; omega

private lemma no_utree_of_no_induced_tree {V : Type*} [Fintype V] {h t : ℕ}
    {G : SimpleGraph V} {H : SimpleGraph (Fin h)} (hh : 1 ≤ h) (hTree : H.IsTree)
    (ht : 2 ≤ t) (hfree : (completeBipartiteGraph (Fin t) (Fin t)).Free G)
    (hnoH : ¬ Nonempty (H ↪g G)) :
    ∀ T : UTree V (ζSeq t h (h - 1)) h, ¬ T.IsValid G := by
  intro T hT
  let r₀ : Fin h := ⟨0, by omega⟩
  have hdr₀ : H.dist r₀ r₀ = 0 := SimpleGraph.dist_self
  have hsub0 : h = h - H.dist r₀ r₀ := by rw [hdr₀]; omega
  let T₀ : UTree V (ζSeq t h (h - 1)) (h - H.dist r₀ r₀) := T.castHeight hsub0
  have hT₀_val : T₀.IsValid G := (UTree.castHeight_isValid hsub0 T).mpr hT
  have hT₀_root : T₀.root = T.root := UTree.castHeight_root hsub0 T
  let D₀ : Decorated G H r₀ {r₀} (ζSeq t h (h - 1)) :=
    { f := fun _ => T.root
      inj := fun x hx y hy _ => by
        rw [Finset.mem_coe, Finset.mem_singleton] at hx hy
        rw [hx, hy]
      induced := fun x hx y hy => by
        rw [Finset.mem_singleton] at hx hy
        subst hx; subst hy
        simp
      T := fun x hx => (Finset.mem_singleton.mp hx) ▸ T₀
      valid := fun x hx => by
        have hxr : x = r₀ := Finset.mem_singleton.mp hx
        subst hxr; exact hT₀_val
      root_eq := fun x hx => by
        have hxr : x = r₀ := Finset.mem_singleton.mp hx
        subst hxr; exact hT₀_root
      disj := fun x hx y hy hne => by
        rw [Finset.mem_singleton] at hx hy
        exact absurd (hx.trans hy.symm) hne
      no_cross := fun x hx y hy hne => by
        rw [Finset.mem_singleton] at hx hy
        exact absurd (hx.trans hy.symm) hne }
  exact hnoH (grow_all_decorated hTree r₀ ht hfree (h - 1) {r₀} (Finset.mem_singleton_self r₀)
    (fun x hx y _ hdy => by
      rw [Finset.mem_singleton] at hx; subst hx; rw [hdr₀] at hdy; omega)
    (by simp; omega) D₀)

/-! ### Linear lower bound on `extremalNumber n H` for trees with `h ≥ 3` -/

private lemma adj_of_deg_le_one_path {V : Type*} {H : SimpleGraph V}
    (huniq : ∀ v u₁ u₂, H.Adj v u₁ → H.Adj v u₂ → u₁ = u₂)
    {u v : V} (p : H.Walk u v) (hp : p.IsPath) (huv : u ≠ v) : H.Adj u v := by
  cases p with
  | nil => exact absurd rfl huv
  | @cons _ x _ hux rest =>
    cases rest with
    | nil => exact hux
    | @cons _ z _ hxz rest2 =>
      have hzu : z = u := huniq x z u hxz hux.symm
      subst hzu
      have hnodup := hp.support_nodup
      simp at hnodup

private lemma exists_deg_ge_two_of_connected {h : ℕ} {H : SimpleGraph (Fin h)}
    (hh : 3 ≤ h) (hconn : H.Connected) :
    ∃ v u₁ u₂ : Fin h, u₁ ≠ u₂ ∧ H.Adj v u₁ ∧ H.Adj v u₂ := by
  let a : Fin h := ⟨0, by omega⟩
  let b : Fin h := ⟨1, by omega⟩
  let c : Fin h := ⟨2, by omega⟩
  have hab : a ≠ b := by intro h; have := congrArg Fin.val h; simp [a, b] at this
  have hac : a ≠ c := by intro h; have := congrArg Fin.val h; simp [a, c] at this
  have hbc : b ≠ c := by intro h; have := congrArg Fin.val h; simp [b, c] at this
  by_contra hnone
  push Not at hnone
  have huniq : ∀ v u₁ u₂, H.Adj v u₁ → H.Adj v u₂ → u₁ = u₂ := by
    intro v u₁ u₂ h1 h2
    by_contra hne
    exact hnone v u₁ u₂ hne h1 h2
  obtain ⟨wab⟩ := hconn a b
  obtain ⟨wac⟩ := hconn a c
  have hadj_ab : H.Adj a b := adj_of_deg_le_one_path huniq wab.bypass wab.bypass_isPath hab
  have hadj_ac : H.Adj a c := adj_of_deg_le_one_path huniq wac.bypass wac.bypass_isPath hac
  exact hbc (huniq a b c hadj_ab hadj_ac)

private lemma half_le_extremalNumber {h : ℕ} {H : SimpleGraph (Fin h)}
    (hh : 3 ≤ h) (hconn : H.Connected) (n : ℕ) :
    n / 2 ≤ extremalNumber n H := by
  obtain ⟨v, u₁, u₂, h12, hv1, hv2⟩ := exists_deg_ge_two_of_connected hh hconn
  let M : SimpleGraph (Fin n) :=
    { Adj := fun i j => i.val / 2 = j.val / 2 ∧ i ≠ j
      symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩⟩
      loopless := ⟨fun _ ⟨_, h⟩ => h rfl⟩ }
  have hMfree : H.Free M := by
    rintro ⟨c⟩
    have ha1 : M.Adj (c v) (c u₁) := c.toHom.map_rel hv1
    have ha2 : M.Adj (c v) (c u₂) := c.toHom.map_rel hv2
    have hneq1 : (c v).val ≠ (c u₁).val := fun h => ha1.2 (Fin.ext h)
    have hneq2 : (c v).val ≠ (c u₂).val := fun h => ha2.2 (Fin.ext h)
    have hneq12 : (c u₁).val ≠ (c u₂).val := fun h => h12 (c.injective (Fin.ext h))
    have hd1 : (c v).val / 2 = (c u₁).val / 2 := ha1.1
    have hd2 : (c v).val / 2 = (c u₂).val / 2 := ha2.1
    omega
  have hMcard : n / 2 ≤ M.edgeFinset.card := by
    let pairEdge : Fin (n / 2) → Sym2 (Fin n) := fun i =>
      s(⟨2 * i.val, by omega⟩, ⟨2 * i.val + 1, by omega⟩)
    have hinj : Function.Injective pairEdge := by
      intro i j hij
      simp only [pairEdge, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at hij
      rcases hij with ⟨h1, _⟩ | ⟨h1, _⟩
      · have := congrArg Fin.val h1; exact Fin.ext (by simp at this; omega)
      · have := congrArg Fin.val h1; simp at this; omega
    have hmaps : ∀ i ∈ (Finset.univ : Finset (Fin (n / 2))), pairEdge i ∈ M.edgeFinset := by
      intro i _
      rw [SimpleGraph.mem_edgeFinset]
      show M.Adj ⟨2 * i.val, by omega⟩ ⟨2 * i.val + 1, by omega⟩
      refine ⟨by simp; omega, fun h => by have := congrArg Fin.val h; simp at this⟩
    have hle := Finset.card_le_card_of_injOn pairEdge (fun i hi => hmaps i hi)
      (fun a _ b _ h => hinj h)
    simpa using hle
  exact hMcard.trans (by simpa using SimpleGraph.card_edgeFinset_le_extremalNumber hMfree)

end OMA.Proof_arxiv_2401_10853_R1_H1

theorem OMA.solution : OMA.R_arxiv_2401_10853_R1.H1 := by
  intro h H hh hTree _ _ s hs _
  open OMA.Proof_arxiv_2401_10853_R1_H1 in
  let D : ℕ := vertBound s h (ζSeq s h (h - 1))
  refine ⟨(3 * D + 1 : ℝ), by positivity, fun n G hfree hnoH => ?_⟩
  have hncard : G.edgeSet.ncard = G.edgeFinset.card := by
    rw [← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset]
  rw [hncard]
  by_cases hn2 : n < 2
  · have hempty : G.edgeFinset = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro e he
      rw [SimpleGraph.mem_edgeFinset] at he
      induction e using Sym2.ind with
      | _ u v =>
        have hne : u ≠ v := G.ne_of_adj he
        have : u.1 = v.1 := by omega
        exact hne (Fin.ext this)
    rw [hempty, Finset.card_empty, Nat.cast_zero]
    positivity
  · have hnoUT := no_utree_of_no_induced_tree (by omega : 1 ≤ h) hTree hs hfree hnoH
    have hedge : G.edgeFinset.card ≤ D * n := by
      simpa [D] using edge_bound_of_no_utree hs h (by omega : 1 ≤ h) (ζSeq s h (h - 1))
        (ζSeq_ge_two (by omega : 1 ≤ s) h (h - 1)) (Fin n) G hfree hnoUT
    have hex : n / 2 ≤ extremalNumber n H := half_le_extremalNumber hh hTree.connected n
    have hn3 : n ≤ 3 * (n / 2) := by omega
    have hle : G.edgeFinset.card ≤ (3 * D + 1) * extremalNumber n H := by
      calc G.edgeFinset.card ≤ D * n := hedge
        _ ≤ D * (3 * (n / 2)) := Nat.mul_le_mul_left D hn3
        _ = (3 * D) * (n / 2) := by ring
        _ ≤ (3 * D + 1) * (n / 2) := Nat.mul_le_mul_right _ (by omega)
        _ ≤ (3 * D + 1) * extremalNumber n H := Nat.mul_le_mul_left _ hex
    exact_mod_cast hle
