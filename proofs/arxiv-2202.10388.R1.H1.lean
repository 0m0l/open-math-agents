-- Credit: @longvvy
import OMAReductions.R_arxiv_2202_10388_R1

namespace OMA.Proof_arxiv_2202_10388_R1_H1

open SimpleGraph

/-! ### Section 1: Basic `RamseyPoly` API -/

def HasCopy {V W : Type} (H : SimpleGraph V) (G : SimpleGraph W) : Prop :=
  ∃ f : V → W, Function.Injective f ∧ ∀ a b, H.Adj a b → G.Adj (f a) (f b)

def RamseyPoly (k : ℕ) {V : Type} [Fintype V] (H : SimpleGraph V) : Prop :=
  ∃ C : ℕ, ∀ (n : ℕ), 1 ≤ n → ∀ (W : Type) [Fintype W] (G : SimpleGraph W),
    C * n ^ k ≤ Fintype.card W →
      HasCopy H G ∨ ∃ s : Finset W, Gᶜ.IsNClique n s

lemma ramseyPoly_mono_le {k : ℕ} {V : Type} [Fintype V] {H₁ H₂ : SimpleGraph V}
    (hle : H₁ ≤ H₂) (h2 : RamseyPoly k H₂) : RamseyPoly k H₁ := by
  obtain ⟨C, hC⟩ := h2
  refine ⟨C, fun n hn W _ G hW => ?_⟩
  rcases hC n hn W G hW with ⟨f, hf, hadj⟩ | hind
  · exact Or.inl ⟨f, hf, fun a b hab => hadj a b (hle hab)⟩
  · exact Or.inr hind

lemma ramseyPoly_of_embedding {k : ℕ} {V₁ V₂ : Type} [Fintype V₁] [Fintype V₂]
    {H₁ : SimpleGraph V₁} {H₂ : SimpleGraph V₂}
    (e : V₁ → V₂) (he : Function.Injective e) (hadj : ∀ a b, H₁.Adj a b → H₂.Adj (e a) (e b))
    (h2 : RamseyPoly k H₂) : RamseyPoly k H₁ := by
  obtain ⟨C, hC⟩ := h2
  refine ⟨C, fun n hn W _ G hW => ?_⟩
  rcases hC n hn W G hW with ⟨f, hf, hfadj⟩ | hind
  · exact Or.inl ⟨f ∘ e, hf.comp he, fun a b hab => hfadj _ _ (hadj a b hab)⟩
  · exact Or.inr hind

lemma ramseyPoly_mono_exp {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) {V : Type} [Fintype V]
    {H : SimpleGraph V} (h : RamseyPoly k₁ H) : RamseyPoly k₂ H := by
  obtain ⟨C, hC⟩ := h
  refine ⟨C, fun n hn W _ G hW => hC n hn W G (le_trans ?_ hW)⟩
  exact Nat.mul_le_mul_left C (Nat.pow_le_pow_right hn hk)

lemma card_edgeSet_eq_edgeFinset {V : Type} [Fintype V] (H : SimpleGraph V)
    [DecidableRel H.Adj] : H.edgeSet.ncard = H.edgeFinset.card := by
  rw [Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
  simp [SimpleGraph.edgeFinset]

lemma neighborSet_ncard_eq_degree {V : Type} [Fintype V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (v : V) : (H.neighborSet v).ncard = H.degree v := by
  rw [Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
  simp [SimpleGraph.degree, SimpleGraph.neighborFinset]

lemma isNClique_compl_of_induce {W : Type} {G : SimpleGraph W} {S : Finset W} {n : ℕ}
    {s : Finset ↥(S : Set W)} (hs : (G.induce (S : Set W))ᶜ.IsNClique n s) :
    ∃ t : Finset W, t ⊆ S ∧ Gᶜ.IsNClique n t := by
  classical
  let e : ↥(S : Set W) ↪ W := Function.Embedding.subtype _
  refine ⟨s.map e, ?_, ?_⟩
  · intro x hx
    obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hx
    exact a.2
  · refine ⟨?_, by simp [hs.card_eq]⟩
    intro x hx y hy hxy
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hy
    have hab : a ≠ b := fun h => hxy (congrArg Subtype.val h)
    have hadj := hs.isClique ha hb hab
    simpa [SimpleGraph.compl_adj, e] using hadj

/-! ### Section 2: Turán's Independent Set Bound (Pure `ℕ`) -/

lemma turan_indep {W : Type} [DecidableEq W] (G : SimpleGraph W) [DecidableRel G.Adj] :
    ∀ (k : ℕ) (S : Finset W), (∀ I ⊆ S, ¬ Gᶜ.IsNClique k I) →
      S.card ^ 2 ≤ k * (S.card + ∑ u ∈ S, (S.filter (G.Adj u)).card) := by
  intro k
  induction k with
  | zero =>
    intro S hno
    exfalso
    exact hno ∅ (Finset.empty_subset _) (by simp)
  | succ k ih =>
    intro S hno
    by_cases hS : S.Nonempty
    · by_cases hk0 : k = 0
      · subst hk0
        obtain ⟨v, hv⟩ := hS
        exfalso
        exact hno {v} (Finset.singleton_subset_iff.mpr hv) (by simp [SimpleGraph.isNClique_iff])
      · have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
        obtain ⟨v, hv, hvmin⟩ := Finset.exists_min_image S (fun u => (S.filter (G.Adj u)).card) hS
        let Nv := S.filter (G.Adj v)
        let R := insert v Nv
        let S' := S \ R
        have hRsub : R ⊆ S := Finset.insert_subset hv (Finset.filter_subset _ _)
        have hvnot : v ∉ Nv := by simp [Nv]
        have hRcard : R.card = Nv.card + 1 := Finset.card_insert_of_notMem hvnot
        have hScard : S.card = R.card + S'.card := by
          have := Finset.card_sdiff_add_card_eq_card hRsub
          dsimp [S']
          omega
        have hno' : ∀ I ⊆ S', ¬ Gᶜ.IsNClique k I := by
          intro I hIS' hI
          have hvI : v ∉ I := fun h => (Finset.mem_sdiff.mp (hIS' h)).2 (Finset.mem_insert_self _ _)
          have hsub : insert v I ⊆ S :=
            Finset.insert_subset hv (hIS'.trans Finset.sdiff_subset)
          refine hno (insert v I) hsub ⟨?_, ?_⟩
          · intro x hx y hy hxy
            rcases Finset.mem_insert.mp hx with hxv | hxI <;>
            rcases Finset.mem_insert.mp hy with hyv | hyI
            · exact (hxy (hxv.trans hyv.symm)).elim
            · rw [hxv] at hxy ⊢
              have hyS' := Finset.mem_sdiff.mp (hIS' hyI)
              have hnotadj : ¬ G.Adj v y := fun hadj =>
                hyS'.2 (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hyS'.1, hadj⟩))
              exact ⟨hxy, hnotadj⟩
            · rw [hyv] at hxy ⊢
              have hxS' := Finset.mem_sdiff.mp (hIS' hxI)
              have hnotadj : ¬ G.Adj x v := fun hadj =>
                hxS'.2 (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hxS'.1, hadj.symm⟩))
              exact ⟨hxy, hnotadj⟩
            · exact hI.isClique hxI hyI hxy
          · rw [Finset.card_insert_of_notMem hvI, hI.card_eq]
        have hIH := ih S' hno'
        have hE : R.card * Nv.card + ∑ u ∈ S', (S'.filter (G.Adj u)).card ≤
            ∑ u ∈ S, (S.filter (G.Adj u)).card := by
          have hsplit : ∑ u ∈ S, (S.filter (G.Adj u)).card =
              ∑ u ∈ R, (S.filter (G.Adj u)).card + ∑ u ∈ S', (S.filter (G.Adj u)).card := by
            have := Finset.sum_sdiff hRsub (f := fun u => (S.filter (G.Adj u)).card)
            dsimp [S']
            omega
          rw [hsplit]
          apply Nat.add_le_add
          · calc R.card * Nv.card = ∑ _u ∈ R, Nv.card := by simp
              _ ≤ ∑ u ∈ R, (S.filter (G.Adj u)).card :=
                Finset.sum_le_sum fun u hu => hvmin u (hRsub hu)
          · apply Finset.sum_le_sum
            intro u _
            exact Finset.card_le_card (Finset.filter_subset_filter _ Finset.sdiff_subset)
        have hA : R.card ^ 2 + (S'.card + ∑ u ∈ S', (S'.filter (G.Adj u)).card) ≤
            S.card + ∑ u ∈ S, (S.filter (G.Adj u)).card := by
          have : R.card ^ 2 = R.card * Nv.card + R.card := by rw [hRcard]; ring
          omega
        have hZ : ((k : ℤ) * (S.card : ℤ) ^ 2) ≤
            (k : ℤ) * (((k : ℤ) + 1) * ((S.card : ℤ) + (∑ u ∈ S, (S.filter (G.Adj u)).card : ℤ))) := by
          have hA' : (R.card : ℤ) ^ 2 + ((S'.card : ℤ) + (∑ u ∈ S', (S'.filter (G.Adj u)).card : ℤ)) ≤
              (S.card : ℤ) + (∑ u ∈ S, (S.filter (G.Adj u)).card : ℤ) := by exact_mod_cast hA
          have hIH' : (S'.card : ℤ) ^ 2 ≤
              (k : ℤ) * ((S'.card : ℤ) + (∑ u ∈ S', (S'.filter (G.Adj u)).card : ℤ)) := by
            exact_mod_cast hIH
          have hSc : (S.card : ℤ) = (R.card : ℤ) + (S'.card : ℤ) := by exact_mod_cast hScard
          have hsq : 0 ≤ ((k : ℤ) * (R.card : ℤ) - (S'.card : ℤ)) ^ 2 := sq_nonneg _
          have h1 : (k : ℤ) * ((k : ℤ) + 1) * ((R.card : ℤ) ^ 2 + ((S'.card : ℤ) + (∑ u ∈ S', (S'.filter (G.Adj u)).card : ℤ))) ≤
              (k : ℤ) * ((k : ℤ) + 1) * ((S.card : ℤ) + (∑ u ∈ S, (S.filter (G.Adj u)).card : ℤ)) :=
            mul_le_mul_of_nonneg_left hA' (by positivity)
          have h2 : ((k : ℤ) + 1) * (S'.card : ℤ) ^ 2 ≤
              ((k : ℤ) + 1) * ((k : ℤ) * ((S'.card : ℤ) + (∑ u ∈ S', (S'.filter (G.Adj u)).card : ℤ))) :=
            mul_le_mul_of_nonneg_left hIH' (by positivity)
          have hid : (k : ℤ) * ((k : ℤ) + 1) * (R.card : ℤ) ^ 2 + ((k : ℤ) + 1) * (S'.card : ℤ) ^ 2 =
              (k : ℤ) * ((R.card : ℤ) + (S'.card : ℤ)) ^ 2 + ((k : ℤ) * (R.card : ℤ) - (S'.card : ℤ)) ^ 2 := by ring
          rw [hSc] at h1 ⊢
          ring_nf at h1 h2 hsq ⊢
          linarith
        have hN : k * S.card ^ 2 ≤ k * ((k + 1) * (S.card + ∑ u ∈ S, (S.filter (G.Adj u)).card)) := by
          exact_mod_cast hZ
        exact Nat.le_of_mul_le_mul_left hN hkpos
    · rw [Finset.not_nonempty_iff_eq_empty.mp hS]
      simp

lemma turan_indep_two_mul {W : Type} [DecidableEq W] (G : SimpleGraph W) [DecidableRel G.Adj]
    (n : ℕ) (S : Finset W) (hno : ∀ I ⊆ S, ¬ Gᶜ.IsNClique n I) (h2n : 2 * n ≤ S.card) :
    S.card ^ 2 ≤ 2 * n * ∑ u ∈ S, (S.filter (G.Adj u)).card := by
  have h := turan_indep G n S hno
  nlinarith

lemma turan_deg_exists {W : Type} [Fintype W] [DecidableEq W] (G : SimpleGraph W)
    [DecidableRel G.Adj] (n D : ℕ) (hn : 1 ≤ n)
    (hno : ¬ ∃ I : Finset W, Gᶜ.IsNClique n I)
    (hW : n * (D + 1) < Fintype.card W) :
    ∃ v : W, D ≤ (Finset.univ.filter (G.Adj v)).card := by
  by_contra hlt
  push Not at hlt
  have ht := turan_indep G n Finset.univ (fun I _ hI => hno ⟨I, hI⟩)
  rw [Finset.card_univ] at ht
  have hpos : 0 < Fintype.card W := by nlinarith
  have hne : (Finset.univ : Finset W).Nonempty := Finset.card_pos.mp hpos
  have hstrict : ∑ u : W, (Finset.univ.filter (G.Adj u)).card < Fintype.card W * D := by
    calc ∑ u : W, (Finset.univ.filter (G.Adj u)).card
        < ∑ _u : W, D := Finset.sum_lt_sum_of_nonempty hne fun u _ => hlt u
      _ = Fintype.card W * D := by simp
  nlinarith

lemma ramseyPoly_add_vertex {k : ℕ} {V : Type} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) (v : V) (hsub : RamseyPoly k (H.induce ({v}ᶜ : Set V))) :
    RamseyPoly (k + 1) H := by
  classical
  obtain ⟨C, hC⟩ := hsub
  refine ⟨C + 2, fun n hn W _ G hW => ?_⟩
  by_cases hind : ∃ s : Finset W, Gᶜ.IsNClique n s
  · exact Or.inr hind
  · have hlt : n * (C * n ^ k + 1) < Fintype.card W := by
      have h1 : n * (C * n ^ k) = C * n ^ (k + 1) := by ring
      have h2 : n ≤ n ^ (k + 1) := Nat.le_self_pow (by omega) n
      have h3 : (C + 2) * n ^ (k + 1) = C * n ^ (k + 1) + 2 * n ^ (k + 1) := by ring
      have h4 : 1 ≤ n ^ (k + 1) := Nat.one_le_pow _ _ hn
      nlinarith
    obtain ⟨x, hx⟩ := turan_deg_exists G n (C * n ^ k) hn hind hlt
    let Nx := Finset.univ.filter (G.Adj x)
    have hNx : C * n ^ k ≤ Fintype.card ↥(Nx : Set W) := by simpa [Nx] using hx
    rcases hC n hn ↥(Nx : Set W) (G.induce (Nx : Set W)) hNx with ⟨f, hf, hfadj⟩ | ⟨s, hs⟩
    · left
      refine ⟨fun u => if hu : u = v then x else (f ⟨u, hu⟩).1, ?_, ?_⟩
      · intro a b hab
        by_cases ha : a = v <;> by_cases hb : b = v
        · exact ha.trans hb.symm
        · simp only [ha, hb, dite_true, dite_false] at hab
          have hmem := (f ⟨b, hb⟩).2
          simp only [Nx, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
          rw [← hab] at hmem
          exact (G.loopless.irrefl x hmem).elim
        · simp only [ha, hb, dite_true, dite_false] at hab
          have hmem := (f ⟨a, ha⟩).2
          simp only [Nx, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
          rw [hab] at hmem
          exact (G.loopless.irrefl x hmem).elim
        · simp only [ha, hb, dite_false] at hab
          have := hf (Subtype.ext hab)
          exact congrArg Subtype.val this
      · intro a b hab
        by_cases ha : a = v <;> by_cases hb : b = v
        · subst ha hb; exact (H.loopless.irrefl _ hab).elim
        · subst ha
          simp only [dite_true, hb, dite_false]
          have hmem := (f ⟨b, hb⟩).2
          simpa [Nx] using hmem
        · subst hb
          simp only [ha, dite_false, dite_true]
          have hmem := (f ⟨a, ha⟩).2
          exact (by simpa [Nx] using hmem : G.Adj x _).symm
        · simp only [ha, hb, dite_false]
          exact hfadj ⟨a, ha⟩ ⟨b, hb⟩ hab
    · obtain ⟨t, _, ht⟩ := isNClique_compl_of_induce hs
      exact Or.inr ⟨t, ht⟩

/-! ### Section 3: Clique Density (`lem:r-cliques`) and `k`-Tree Ramsey Bound (`prop:tw`) -/

noncomputable def cliques {W : Type} [Fintype W] (G : SimpleGraph W) (r : ℕ) : Finset (Finset W) := by
  classical
  exact Finset.univ.filter (fun s : Finset W => G.IsNClique r s)

lemma cliques_one_card {W : Type} [Fintype W] (G : SimpleGraph W) :
    (cliques G 1).card = Fintype.card W := by
  classical
  have h : cliques G 1 = Finset.univ.image (fun v : W => ({v} : Finset W)) := by
    ext s
    simp only [cliques, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hs
      obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hs.card_eq
      exact ⟨v, rfl⟩
    · rintro ⟨v, rfl⟩
      simp [SimpleGraph.isNClique_iff]
  rw [h, Finset.card_image_of_injective _ Finset.singleton_injective, Finset.card_univ]

lemma two_mul_cliques_two_card {W : Type} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj] :
    2 * (cliques G 2).card = ∑ u : W, (Finset.univ.filter (G.Adj u)).card := by
  classical
  let pairs := (Finset.univ : Finset W).biUnion fun u =>
    (Finset.univ.filter (G.Adj u)).image fun v => (u, v)
  have hpairs_card : pairs.card = ∑ u : W, (Finset.univ.filter (G.Adj u)).card := by
    rw [Finset.card_biUnion]
    · apply Finset.sum_congr rfl
      intro u _
      exact Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).2)
    · intro u _ v _ huv
      exact Finset.disjoint_left.mpr fun p hp1 hp2 => by
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hp1
        obtain ⟨_, _, h2⟩ := Finset.mem_image.mp hp2
        exact huv (Prod.mk.inj h2).1.symm
  rw [← hpairs_card]
  have hfib : pairs.card = ∑ s ∈ cliques G 2, (pairs.filter fun p => ({p.1, p.2} : Finset W) = s).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext p
      simp only [Finset.mem_biUnion, Finset.mem_filter, pairs, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨u, v, huv, rfl⟩
        refine ⟨{u, v}, ?_, ⟨u, v, huv, rfl⟩, rfl⟩
        simp only [cliques, Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.isNClique_iff]
        refine ⟨?_, Finset.card_pair (G.ne_of_adj huv)⟩
        intro a ha b hb hab
        simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact (hab rfl).elim
        · exact huv
        · exact huv.symm
        · exact (hab rfl).elim
      · rintro ⟨_, _, hp, _⟩
        exact hp
    · intro s₁ _ s₂ _ hne
      exact Finset.disjoint_left.mpr fun p hp1 hp2 =>
        hne ((Finset.mem_filter.mp hp1).2.symm.trans (Finset.mem_filter.mp hp2).2)
  rw [hfib]
  have h2 : ∀ s ∈ cliques G 2, (pairs.filter fun p => ({p.1, p.2} : Finset W) = s).card = 2 := by
    intro s hs
    have hs' : G.IsNClique 2 s := by
      simp only [cliques, Finset.mem_filter, Finset.mem_univ, true_and] at hs
      exact hs
    obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hs'.card_eq
    have hadj : G.Adj u v := hs'.isClique (Finset.mem_insert_self _ _)
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) huv
    have hset : (pairs.filter fun p => ({p.1, p.2} : Finset W) = {u, v}) = {(u, v), (v, u)} := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, pairs, Finset.mem_biUnion, Finset.mem_univ, true_and,
        Finset.mem_image, Prod.mk.injEq, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨x, y, hxy, rfl, rfl⟩, hpair⟩
        have ha : x ∈ ({u, v} : Finset W) := hpair ▸ Finset.mem_insert_self _ _
        have hb : y ∈ ({u, v} : Finset W) := hpair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        have hne : x ≠ y := G.ne_of_adj hxy
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact (hne rfl).elim
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩
        · exact (hne rfl).elim
      · rintro (⟨ha, hb⟩ | ⟨ha, hb⟩)
        · rw [ha, hb]; exact ⟨⟨u, v, hadj, rfl, rfl⟩, rfl⟩
        · rw [ha, hb]; exact ⟨⟨v, u, hadj.symm, rfl, rfl⟩, Finset.pair_comm v u⟩
    rw [hset, Finset.card_pair (by intro h; exact huv (Prod.mk.inj h).1)]
  rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm]

lemma clique_density_const (r : ℕ) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ (n : ℕ), 1 ≤ n → ∀ (W : Type) [Fintype W] (G : SimpleGraph W),
      (¬ ∃ I : Finset W, Gᶜ.IsNClique n I) →
      C * n ^ (r + 1) ≤ Fintype.card W →
      0 < (cliques G (r + 1)).card ∧
      Fintype.card W * (cliques G (r + 1)).card ≤ C * n ^ (r + 1) * (cliques G (r + 2)).card := by
  classical
  induction r with
  | zero =>
    refine ⟨4, by omega, fun n hn W _ G hno hW => ?_⟩
    have h2n : 2 * n ≤ Fintype.card W := by
      have : 4 * n ≤ Fintype.card W := by simpa using hW
      omega
    have ht := turan_indep_two_mul G n Finset.univ (fun I _ hI => hno ⟨I, hI⟩) (by simpa using h2n)
    rw [Finset.card_univ, ← two_mul_cliques_two_card G] at ht
    rw [cliques_one_card G]
    refine ⟨by omega, ?_⟩
    simp only [Nat.zero_add, pow_one]
    rw [sq] at ht
    linarith
  | succ r ih =>
    obtain ⟨C, hC1, hC⟩ := ih
    refine ⟨8 * (r + 3) * C, by nlinarith, fun n hn W _ G hno hW => ?_⟩
    let N := Fintype.card W
    let M := C * n ^ (r + 1)
    have hMpos : 0 < M := by positivity
    have hNbig : M ≤ N := by
      have h1 : C * n ^ (r + 1) ≤ C * n ^ (r + 2) :=
        Nat.mul_le_mul_left C (Nat.pow_le_pow_right hn (by omega))
      have h2 : C * n ^ (r + 2) ≤ 8 * (r + 3) * C * n ^ (r + 2) :=
        Nat.mul_le_mul_right _ (by nlinarith)
      exact h1.trans (h2.trans hW)
    obtain ⟨hKpos_prev, hIH⟩ := hC n hn W G hno hNbig
    have hKpos : 0 < (cliques G (r + 2)).card := by
      have hNpos : 0 < N := lt_of_lt_of_le hMpos hNbig
      have hprod : 0 < N * (cliques G (r + 1)).card := Nat.mul_pos hNpos hKpos_prev
      by_contra h0
      have h0' : (cliques G (r + 2)).card = 0 := by omega
      rw [h0', mul_zero] at hIH
      dsimp [N] at hprod
      omega
    refine ⟨hKpos, ?_⟩
    let ext (X : Finset W) : Finset W := Finset.univ.filter fun y => y ∉ X ∧ insert y X ∈ cliques G (r + 2)
    have hdouble1 : ∑ X ∈ cliques G (r + 1), (ext X).card = (r + 2) * (cliques G (r + 2)).card := by
      let pairs := (cliques G (r + 1)).biUnion fun X => (ext X).image fun y => (X, y)
      have h1 : pairs.card = ∑ X ∈ cliques G (r + 1), (ext X).card := by
        rw [Finset.card_biUnion]
        · apply Finset.sum_congr rfl
          intro X _
          exact Finset.card_image_of_injective _ fun a b h => (Prod.mk.inj h).2
        · intro X₁ _ X₂ _ hne
          exact Finset.disjoint_left.mpr fun p hp1 hp2 => by
            obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hp1
            obtain ⟨_, _, h2⟩ := Finset.mem_image.mp hp2
            exact hne (Prod.mk.inj h2).1.symm
      rw [← h1]
      have h2 : pairs.card = ∑ Y ∈ cliques G (r + 2),
          (pairs.filter fun p => insert p.2 p.1 = Y).card := by
        rw [← Finset.card_biUnion]
        · congr 1
          ext p
          simp only [Finset.mem_biUnion, Finset.mem_filter, pairs, Finset.mem_image]
          constructor
          · rintro ⟨X, hX, y, hy, rfl⟩
            exact ⟨insert y X, (Finset.mem_filter.mp hy).2.2, ⟨X, hX, y, hy, rfl⟩, rfl⟩
          · rintro ⟨_, _, hp, _⟩
            exact hp
        · intro Y₁ _ Y₂ _ hne
          exact Finset.disjoint_left.mpr fun p hp1 hp2 =>
            hne ((Finset.mem_filter.mp hp1).2.symm.trans (Finset.mem_filter.mp hp2).2)
      rw [h2]
      have h3 : ∀ Y ∈ cliques G (r + 2), (pairs.filter fun p => insert p.2 p.1 = Y).card = r + 2 := by
        intro Y hY
        have hY' : G.IsNClique (r + 2) Y := (Finset.mem_filter.mp hY).2
        have hbij : (pairs.filter fun p => insert p.2 p.1 = Y) = Y.image (fun y => (Y.erase y, y)) := by
          ext ⟨X, y⟩
          simp only [Finset.mem_filter, pairs, Finset.mem_biUnion, Finset.mem_image, ext,
            Finset.mem_univ, true_and, Prod.mk.injEq]
          constructor
          · rintro ⟨⟨X', _, y', ⟨hy'not, _⟩, rfl, rfl⟩, hins⟩
            have hyY : y' ∈ Y := hins ▸ Finset.mem_insert_self _ _
            refine ⟨y', hyY, ?_, rfl⟩
            rw [← hins, Finset.erase_insert hy'not]
          · rintro ⟨y', hy'Y, rfl, rfl⟩
            have hins : insert y' (Y.erase y') = Y := Finset.insert_erase hy'Y
            have hX'cl : Y.erase y' ∈ cliques G (r + 1) := by
              simp only [cliques, Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.isNClique_iff]
              refine ⟨hY'.isClique.subset (Finset.erase_subset _ _), ?_⟩
              rw [Finset.card_erase_of_mem hy'Y, hY'.card_eq]
              omega
            exact ⟨⟨Y.erase y', hX'cl, y', ⟨Finset.notMem_erase _ _, hins.symm ▸ hY⟩, rfl, rfl⟩, hins⟩
        rw [hbij, Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).2), hY'.card_eq]
      rw [Finset.sum_congr rfl h3, Finset.sum_const, smul_eq_mul, mul_comm]
    let heavy := (cliques G (r + 1)).filter fun X => (r + 2) * N ≤ 2 * M * (ext X).card
    let light := (cliques G (r + 1)).filter fun X => ¬ ((r + 2) * N ≤ 2 * M * (ext X).card)
    have hlight : 2 * M * ∑ X ∈ light, (ext X).card ≤ (r + 2) * N * (cliques G (r + 1)).card := by
      rw [Finset.mul_sum]
      calc ∑ X ∈ light, 2 * M * (ext X).card
          ≤ ∑ _X ∈ light, (r + 2) * N := by
            apply Finset.sum_le_sum
            intro X hX
            have := (Finset.mem_filter.mp hX).2
            omega
        _ = light.card * ((r + 2) * N) := by simp
        _ ≤ (cliques G (r + 1)).card * ((r + 2) * N) :=
            Nat.mul_le_mul_right _ (Finset.card_le_card (Finset.filter_subset _ _))
        _ = (r + 2) * N * (cliques G (r + 1)).card := by ring
    have hlight2 : 2 * ∑ X ∈ light, (ext X).card ≤ (r + 2) * (cliques G (r + 2)).card := by
      have : M * (2 * ∑ X ∈ light, (ext X).card) ≤ M * ((r + 2) * (cliques G (r + 2)).card) := by
        calc M * (2 * ∑ X ∈ light, (ext X).card)
            = 2 * M * ∑ X ∈ light, (ext X).card := by ring
          _ ≤ (r + 2) * N * (cliques G (r + 1)).card := hlight
          _ = (r + 2) * (N * (cliques G (r + 1)).card) := by ring
          _ ≤ (r + 2) * (M * (cliques G (r + 2)).card) := Nat.mul_le_mul_left _ hIH
          _ = M * ((r + 2) * (cliques G (r + 2)).card) := by ring
      exact Nat.le_of_mul_le_mul_left this hMpos
    have hsplit : ∑ X ∈ heavy, (ext X).card + ∑ X ∈ light, (ext X).card =
        ∑ X ∈ cliques G (r + 1), (ext X).card :=
      Finset.sum_filter_add_sum_filter_not _ _ _
    have hheavy_sum : (r + 2) * (cliques G (r + 2)).card ≤ 2 * ∑ X ∈ heavy, (ext X).card := by
      omega
    have hTuran_heavy : ∀ X ∈ heavy,
        (ext X).card ^ 2 ≤ 2 * n * ∑ u ∈ ext X, ((ext X).filter (G.Adj u)).card := by
      intro X hX
      have hbig : (r + 2) * N ≤ 2 * M * (ext X).card := (Finset.mem_filter.mp hX).2
      have h2n : 2 * n ≤ (ext X).card := by
        have hN2 : 8 * (r + 3) * M * n ≤ N := by
          have : 8 * (r + 3) * C * n ^ (r + 2) = 8 * (r + 3) * M * n := by
            dsimp [M]; rw [pow_succ]; ring
          dsimp [N]
          linarith
        have hmul : 2 * M * (2 * n) ≤ (r + 2) * N := by
          have h1 : 4 * (M * n) ≤ 8 * (r + 3) * (M * n) := Nat.mul_le_mul_right _ (by omega)
          have h2 : 1 * (8 * (r + 3) * M * n) ≤ (r + 2) * (8 * (r + 3) * M * n) := Nat.mul_le_mul_right _ (by omega)
          have h3 : (r + 2) * (8 * (r + 3) * M * n) ≤ (r + 2) * N := Nat.mul_le_mul_left _ hN2
          linarith
        have : 2 * M * (2 * n) ≤ 2 * M * (ext X).card := hmul.trans hbig
        exact Nat.le_of_mul_le_mul_left this (by omega)
      exact turan_indep_two_mul G n (ext X) (fun I _ hI => hno ⟨I, hI⟩) h2n
    have hdouble2 : ∑ X ∈ heavy, ∑ u ∈ ext X, ((ext X).filter (G.Adj u)).card ≤
        (r + 3) * (r + 2) * (cliques G (r + 3)).card := by
      let triples := heavy.biUnion fun X =>
        (ext X).biUnion fun u =>
          ((ext X).filter (G.Adj u)).image fun v => (X, u, v)
      have hcard1 : triples.card = ∑ X ∈ heavy, ∑ u ∈ ext X, ((ext X).filter (G.Adj u)).card := by
        rw [Finset.card_biUnion]
        · apply Finset.sum_congr rfl
          intro X _
          rw [Finset.card_biUnion]
          · apply Finset.sum_congr rfl
            intro u _
            exact Finset.card_image_of_injective _ fun a b h => by
              simp only [Prod.mk.injEq] at h; exact h.2.2
          · intro u₁ _ u₂ _ hne
            exact Finset.disjoint_left.mpr fun t ht1 ht2 => by
              obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp ht1
              obtain ⟨_, _, h2⟩ := Finset.mem_image.mp ht2
              simp only [Prod.mk.injEq] at h2
              exact hne h2.2.1.symm
        · intro X₁ _ X₂ _ hne
          exact Finset.disjoint_left.mpr fun t ht1 ht2 => by
            obtain ⟨_, _, ht1'⟩ := Finset.mem_biUnion.mp ht1
            obtain ⟨_, _, ht2'⟩ := Finset.mem_biUnion.mp ht2
            obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp ht1'
            obtain ⟨_, _, h2⟩ := Finset.mem_image.mp ht2'
            simp only [Prod.mk.injEq] at h2
            exact hne h2.1.symm
      rw [← hcard1]
      have hmap : ∀ t ∈ triples, insert t.2.2 (insert t.2.1 t.1) ∈ cliques G (r + 3) := by
        intro ⟨X, u, v⟩ ht
        obtain ⟨X', hX', ht1⟩ := Finset.mem_biUnion.mp ht
        obtain ⟨u', hu', ht2⟩ := Finset.mem_biUnion.mp ht1
        obtain ⟨v', hv', hEq⟩ := Finset.mem_image.mp ht2
        simp only [Prod.mk.injEq] at hEq
        rcases hEq with ⟨hXeq, hueq, hveq⟩
        rw [← hXeq, ← hueq, ← hveq]
        have hXcl : G.IsNClique (r + 1) X' := (Finset.mem_filter.mp (Finset.mem_filter.mp hX').1).2
        have hu1 := Finset.mem_filter.mp hu'
        have hucl : G.IsNClique (r + 2) (insert u' X') := (Finset.mem_filter.mp hu1.2.2).2
        have hv1 := Finset.mem_filter.mp hv'
        have hv2 := Finset.mem_filter.mp hv1.1
        have hvcl : G.IsNClique (r + 2) (insert v' X') := (Finset.mem_filter.mp hv2.2.2).2
        have huv : G.Adj u' v' := hv1.2
        have huvne : u' ≠ v' := G.ne_of_adj huv
        simp only [cliques, Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.isNClique_iff]
        refine ⟨?_, ?_⟩
        · intro a ha b hb hab
          simp only [Finset.mem_coe, Finset.mem_insert] at ha hb
          rcases ha with rfl | rfl | haX <;> rcases hb with rfl | rfl | hbX
          · exact (hab rfl).elim
          · exact huv.symm
          · exact hvcl.isClique (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem hbX) hab
          · exact huv
          · exact (hab rfl).elim
          · exact hucl.isClique (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem hbX) hab
          · exact hvcl.isClique (Finset.mem_insert_of_mem haX) (Finset.mem_insert_self _ _) hab
          · exact hucl.isClique (Finset.mem_insert_of_mem haX) (Finset.mem_insert_self _ _) hab
          · exact hXcl.isClique haX hbX hab
        · have hvnot : v' ∉ insert u' X' := by
            simp [huvne.symm, hv2.2.1]
          rw [Finset.card_insert_of_notMem hvnot, hucl.card_eq]
      have hfib : triples.card = ∑ Y ∈ cliques G (r + 3),
          (triples.filter fun t => insert t.2.2 (insert t.2.1 t.1) = Y).card := by
        rw [← Finset.card_biUnion]
        · congr 1
          ext t
          simp only [Finset.mem_biUnion, Finset.mem_filter]
          constructor
          · intro ht; exact ⟨_, hmap t ht, ht, rfl⟩
          · rintro ⟨_, _, ht, _⟩; exact ht
        · intro Y₁ _ Y₂ _ hne
          exact Finset.disjoint_left.mpr fun t ht1 ht2 =>
            hne ((Finset.mem_filter.mp ht1).2.symm.trans (Finset.mem_filter.mp ht2).2)
      rw [hfib]
      calc ∑ Y ∈ cliques G (r + 3), (triples.filter fun t => insert t.2.2 (insert t.2.1 t.1) = Y).card
          ≤ ∑ _Y ∈ cliques G (r + 3), (r + 3) * (r + 2) := by
            apply Finset.sum_le_sum
            intro Y hY
            have hY' : G.IsNClique (r + 3) Y := (Finset.mem_filter.mp hY).2
            let S_Y := Y.biUnion fun u => (Y.erase u).image fun v => ((Y.erase u).erase v, u, v)
            have hsub : (triples.filter fun t => insert t.2.2 (insert t.2.1 t.1) = Y) ⊆ S_Y := by
              intro ⟨X, u, v⟩ ht
              obtain ⟨ht1, hEq⟩ := Finset.mem_filter.mp ht
              obtain ⟨X', _, ht2⟩ := Finset.mem_biUnion.mp ht1
              obtain ⟨u', hu', ht3⟩ := Finset.mem_biUnion.mp ht2
              obtain ⟨v', hv', hEq'⟩ := Finset.mem_image.mp ht3
              simp only [Prod.mk.injEq] at hEq'
              rcases hEq' with ⟨hXeq, hueq, hveq⟩
              rw [← hXeq, ← hueq, ← hveq] at hEq ⊢
              have huNot : u' ∉ X' := (Finset.mem_filter.mp hu').2.1
              have hvNot : v' ∉ X' := (Finset.mem_filter.mp (Finset.mem_filter.mp hv').1).2.1
              have huvne : u' ≠ v' := G.ne_of_adj (Finset.mem_filter.mp hv').2
              have huY : u' ∈ Y := hEq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
              have hvY : v' ∈ Y.erase u' := Finset.mem_erase.mpr ⟨huvne.symm, hEq ▸ Finset.mem_insert_self _ _⟩
              simp only [S_Y, Finset.mem_biUnion, Finset.mem_image, Prod.mk.injEq]
              refine ⟨u', huY, v', hvY, ?_, rfl, rfl⟩
              rw [← hEq]
              ext z
              simp only [Finset.mem_erase, Finset.mem_insert]
              constructor
              · rintro ⟨hzv, hzu, rfl | rfl | hzX⟩
                · exact (hzv rfl).elim
                · exact (hzu rfl).elim
                · exact hzX
              · intro hzX
                exact ⟨fun h => hvNot (h ▸ hzX), fun h => huNot (h ▸ hzX), Or.inr (Or.inr hzX)⟩
            calc (triples.filter fun t => insert t.2.2 (insert t.2.1 t.1) = Y).card
                ≤ S_Y.card := Finset.card_le_card hsub
              _ ≤ ∑ u ∈ Y, ((Y.erase u).image fun v => ((Y.erase u).erase v, u, v)).card :=
                  Finset.card_biUnion_le
              _ ≤ ∑ u ∈ Y, (Y.erase u).card :=
                  Finset.sum_le_sum fun u _ => Finset.card_image_le
              _ = ∑ _u ∈ Y, (r + 2) := by
                  apply Finset.sum_congr rfl
                  intro u hu
                  rw [Finset.card_erase_of_mem hu, hY'.card_eq]
                  omega
              _ = (r + 3) * (r + 2) := by rw [Finset.sum_const, smul_eq_mul, hY'.card_eq]
        _ = (r + 3) * (r + 2) * (cliques G (r + 3)).card := by
            rw [Finset.sum_const, smul_eq_mul, mul_comm]
    have hchain : (r + 2) * (r + 2) * N * (cliques G (r + 2)).card ≤
        8 * n * M * ((r + 3) * (r + 2) * (cliques G (r + 3)).card) := by
      have h1 : (r + 2) * N * ∑ X ∈ heavy, (ext X).card ≤ 2 * M * ∑ X ∈ heavy, (ext X).card ^ 2 := by
        rw [Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_le_sum
        intro X hX
        have hbig : (r + 2) * N ≤ 2 * M * (ext X).card := (Finset.mem_filter.mp hX).2
        calc (r + 2) * N * (ext X).card
            ≤ (2 * M * (ext X).card) * (ext X).card := Nat.mul_le_mul_right _ hbig
          _ = 2 * M * (ext X).card ^ 2 := by ring
      have h2 : ∑ X ∈ heavy, (ext X).card ^ 2 ≤
          2 * n * ∑ X ∈ heavy, ∑ u ∈ ext X, ((ext X).filter (G.Adj u)).card := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum hTuran_heavy
      calc (r + 2) * (r + 2) * N * (cliques G (r + 2)).card
          = (r + 2) * N * ((r + 2) * (cliques G (r + 2)).card) := by ring
        _ ≤ (r + 2) * N * (2 * ∑ X ∈ heavy, (ext X).card) := Nat.mul_le_mul_left _ hheavy_sum
        _ = 2 * ((r + 2) * N * ∑ X ∈ heavy, (ext X).card) := by ring
        _ ≤ 2 * (2 * M * ∑ X ∈ heavy, (ext X).card ^ 2) := Nat.mul_le_mul_left _ h1
        _ ≤ 2 * (2 * M * (2 * n * ∑ X ∈ heavy, ∑ u ∈ ext X, ((ext X).filter (G.Adj u)).card)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h2)
        _ = 8 * n * M * ∑ X ∈ heavy, ∑ u ∈ ext X, ((ext X).filter (G.Adj u)).card := by ring
        _ ≤ 8 * n * M * ((r + 3) * (r + 2) * (cliques G (r + 3)).card) :=
            Nat.mul_le_mul_left _ hdouble2
    have hcancel : (r + 2) * (N * (cliques G (r + 2)).card) ≤
        (r + 2) * (8 * (r + 3) * C * n ^ (r + 2) * (cliques G (r + 3)).card) := by
      have hpow : 8 * n * M * ((r + 3) * (r + 2) * (cliques G (r + 3)).card) =
          (r + 2) * (8 * (r + 3) * C * n ^ (r + 2) * (cliques G (r + 3)).card) := by
        dsimp [M]; rw [pow_succ]; ring
      have hlhs : (r + 2) * (N * (cliques G (r + 2)).card) ≤
          (r + 2) * (r + 2) * N * (cliques G (r + 2)).card := by
        calc (r + 2) * (N * (cliques G (r + 2)).card)
            = 1 * ((r + 2) * N * (cliques G (r + 2)).card) := by ring
          _ ≤ (r + 2) * ((r + 2) * N * (cliques G (r + 2)).card) :=
              Nat.mul_le_mul_right _ (by omega)
          _ = (r + 2) * (r + 2) * N * (cliques G (r + 2)).card := by ring
      exact hlhs.trans (hchain.trans_eq hpow)
    exact Nat.le_of_mul_le_mul_left hcancel (by omega)

/-- A `k`-tree supergraph ordering of `H`: `H ≤ H'` and an enumeration `e : Fin m ≃ V` such that
the first `min m (k+1)` vertices form a clique in `H'`, and every later vertex `e i` (`i ≥ k+1`)
has its earlier neighbors forming a `k`-clique in `H'`. -/
def HasKTreeOrder (k : ℕ) {V : Type} [Fintype V] (H : SimpleGraph V) : Prop :=
  ∃ (H' : SimpleGraph V) (e : Fin (Fintype.card V) ≃ V),
    H ≤ H' ∧
    (∀ (i j : Fin (Fintype.card V)), i.val < k + 1 → j.val < k + 1 → i ≠ j → H'.Adj (e i) (e j)) ∧
    (∀ (i : Fin (Fintype.card V)), k + 1 ≤ i.val →
      ∃ S : Finset (Fin (Fintype.card V)),
        S.card = k ∧
        (∀ j ∈ S, j.val < i.val) ∧
        (∀ j : Fin (Fintype.card V), j.val < i.val → (H'.Adj (e j) (e i) ↔ j ∈ S)) ∧
        (∀ j₁ ∈ S, ∀ j₂ ∈ S, j₁ ≠ j₂ → H'.Adj (e j₁) (e j₂)))

lemma exists_dense_clique_family {W : Type} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) (k m : ℕ) :
    ∀ (N : ℕ) (Ck Ck1 : Finset (Finset W)),
      Ck.card = N →
      (∀ Y ∈ Ck1, G.IsNClique (k + 1) Y) →
      (∀ Y ∈ Ck1, ∀ X ⊆ Y, X.card = k → X ∈ Ck) →
      m * Ck.card < Ck1.card →
      ∃ D : Finset (Finset W), D.Nonempty ∧ D ⊆ Ck1 ∧
        ∀ Y ∈ D, ∀ X ⊆ Y, X.card = k → m < (D.filter fun Y' => X ⊆ Y').card := by
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro Ck Ck1 hN hcl hsub hcard
    by_cases hgood : ∀ X ∈ Ck, m < (Ck1.filter fun Y => X ⊆ Y).card
    · refine ⟨Ck1, Finset.card_pos.mp (by omega), Finset.Subset.refl _, ?_⟩
      intro Y hY X hXY hXc
      exact hgood X (hsub Y hY X hXY hXc)
    · push Not at hgood
      obtain ⟨X₀, hX₀, hX₀le⟩ := hgood
      let Ck' := Ck.erase X₀
      let Ck1' := Ck1.filter fun Y => ¬ (X₀ ⊆ Y)
      have hCk'_card : Ck'.card < N := by
        rw [Finset.card_erase_of_mem hX₀, hN]
        have : 0 < Ck.card := Finset.card_pos.mpr ⟨X₀, hX₀⟩
        omega
      have hCk1'_card : m * Ck'.card < Ck1'.card := by
        have hpart : (Ck1.filter fun Y => X₀ ⊆ Y).card + Ck1'.card = Ck1.card :=
          Finset.card_filter_add_card_filter_not (s := Ck1) (p := fun Y => X₀ ⊆ Y)
        have hCk'c : Ck'.card + 1 = Ck.card := by
          rw [Finset.card_erase_of_mem hX₀]
          have : 0 < Ck.card := Finset.card_pos.mpr ⟨X₀, hX₀⟩
          omega
        have : m * Ck'.card + m = m * Ck.card := by rw [← hCk'c]; ring
        omega
      obtain ⟨D, hDne, hDsub, hDgood⟩ := ih Ck'.card hCk'_card Ck' Ck1' rfl
        (fun Y hY => hcl Y (Finset.mem_filter.mp hY).1)
        (fun Y hY X hXY hXc => by
          have hY1 := Finset.mem_filter.mp hY
          refine Finset.mem_erase.mpr ⟨?_, hsub Y hY1.1 X hXY hXc⟩
          rintro rfl
          exact hY1.2 hXY)
        hCk1'_card
      exact ⟨D, hDne, hDsub.trans (Finset.filter_subset _ _), hDgood⟩

lemma ramseyPoly_of_kTreeOrder {k : ℕ} (hk : 1 ≤ k) {V : Type} [Fintype V]
    {H : SimpleGraph V} (hkt : HasKTreeOrder k H) : RamseyPoly k H := by
  classical
  obtain ⟨H', e, hle, hinit, hstep⟩ := hkt
  apply ramseyPoly_mono_le hle
  obtain ⟨r, rfl⟩ : ∃ r, k = r + 1 := ⟨k - 1, by omega⟩
  obtain ⟨Cr, hCr1, hCr⟩ := clique_density_const r
  let m := Fintype.card V
  refine ⟨(m + 2) * Cr, fun n hn W _ G hW => ?_⟩
  by_cases hind : ∃ s : Finset W, Gᶜ.IsNClique n s
  · exact Or.inr hind
  · left
    have hCrW : Cr * n ^ (r + 1) ≤ Fintype.card W := by
      have : Cr * n ^ (r + 1) ≤ (m + 2) * Cr * n ^ (r + 1) :=
        Nat.mul_le_mul_right _ (by nlinarith)
      exact this.trans hW
    obtain ⟨hKpos, hdens⟩ := hCr n hn W G hind hCrW
    have hgt : (m + 1) * (cliques G (r + 1)).card < (cliques G (r + 2)).card := by
      have h1 : (m + 2) * (Cr * n ^ (r + 1)) * (cliques G (r + 1)).card ≤
          Cr * n ^ (r + 1) * (cliques G (r + 2)).card := by
        calc (m + 2) * (Cr * n ^ (r + 1)) * (cliques G (r + 1)).card
            = (m + 2) * Cr * n ^ (r + 1) * (cliques G (r + 1)).card := by ring
          _ ≤ Fintype.card W * (cliques G (r + 1)).card := Nat.mul_le_mul_right _ hW
          _ ≤ Cr * n ^ (r + 1) * (cliques G (r + 2)).card := hdens
      have hpos : 0 < Cr * n ^ (r + 1) := by positivity
      have h2 : (m + 2) * (cliques G (r + 1)).card ≤ (cliques G (r + 2)).card := by
        have : (Cr * n ^ (r + 1)) * ((m + 2) * (cliques G (r + 1)).card) ≤
            (Cr * n ^ (r + 1)) * (cliques G (r + 2)).card := by
          linarith
        exact Nat.le_of_mul_le_mul_left this hpos
      nlinarith
    obtain ⟨D, hDne, hDsub, hDgood⟩ := exists_dense_clique_family G (r + 1) (m + 1)
      (cliques G (r + 1)).card (cliques G (r + 1)) (cliques G (r + 2)) rfl
      (fun Y hY => (Finset.mem_filter.mp hY).2)
      (fun Y hY X hXY hXc => by
        have hYcl : G.IsNClique (r + 2) Y := (Finset.mem_filter.mp hY).2
        simp only [cliques, Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.isNClique_iff]
        exact ⟨hYcl.isClique.subset hXY, hXc⟩)
      hgt
    obtain ⟨Y₀, hY₀D⟩ := hDne
    have hDcl : ∀ Y ∈ D, G.IsNClique (r + 2) Y := fun Y hY => (Finset.mem_filter.mp (hDsub hY)).2
    -- Build partial embeddings on prefixes `Fin t` by induction on `t ≤ m`
    have hprefix : ∀ (t : ℕ) (ht : t ≤ m),
        ∃ f : Fin t → W,
          Function.Injective f ∧
          (∀ a b : Fin t, H'.Adj (e ⟨a.1, lt_of_lt_of_le a.2 ht⟩)
            (e ⟨b.1, lt_of_lt_of_le b.2 ht⟩) → G.Adj (f a) (f b)) ∧
          (∀ a : Fin t, a.1 < r + 2 → f a ∈ Y₀) ∧
          (∀ a : Fin t, r + 2 ≤ a.1 →
            ∃ Y ∈ D, f a ∈ Y ∧ ∀ b : Fin t, b.1 < a.1 →
              H'.Adj (e ⟨b.1, lt_of_lt_of_le b.2 ht⟩)
                (e ⟨a.1, lt_of_lt_of_le a.2 ht⟩) → f b ∈ Y) := by
      intro t
      induction t with
      | zero =>
        intro _
        exact ⟨Fin.elim0, fun a => a.elim0, fun a => a.elim0, fun a => a.elim0, fun a => a.elim0⟩
      | succ t iht =>
        intro ht
        obtain ⟨f, hfinj, hfadj, hfinit, hfbags⟩ := iht (by omega)
        let used : Finset W := Finset.univ.image f
        have hused_card : used.card = t := by
          rw [Finset.card_image_of_injective _ hfinj, Finset.card_fin]
        by_cases hsmall : t < r + 2
        · -- Pick a fresh vertex from Y₀
          have hY₀card : Y₀.card = r + 2 := (hDcl Y₀ hY₀D).card_eq
          have hrem : (Y₀ \ used).Nonempty := by
            apply Finset.card_pos.mp
            have := Finset.card_sdiff_add_card_inter Y₀ used
            have hinter : (Y₀ ∩ used).card ≤ used.card := Finset.card_le_card Finset.inter_subset_right
            omega
          obtain ⟨w, hw⟩ := hrem
          have hwY₀ : w ∈ Y₀ := (Finset.mem_sdiff.mp hw).1
          have hwnot : w ∉ used := (Finset.mem_sdiff.mp hw).2
          let f' : Fin (t + 1) → W := Fin.snoc f w
          refine ⟨f', ?_, ?_, ?_, ?_⟩
          · intro a b hab
            cases a using Fin.lastCases <;> cases b using Fin.lastCases
            · rfl
            · simp only [f', Fin.snoc_last, Fin.snoc_castSucc] at hab
              exact (hwnot (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, hab.symm⟩)).elim
            · simp only [f', Fin.snoc_last, Fin.snoc_castSucc] at hab
              exact (hwnot (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, hab⟩)).elim
            · simp only [f', Fin.snoc_castSucc] at hab
              exact congrArg Fin.castSucc (hfinj hab)
          · intro a b hab
            cases a using Fin.lastCases <;> cases b using Fin.lastCases
            · exact (H'.loopless.irrefl _ hab).elim
            · rename_i b
              simp only [f', Fin.snoc_last, Fin.snoc_castSucc]
              have hbY₀ : f b ∈ Y₀ := hfinit b (lt_trans b.2 hsmall)
              have hne : w ≠ f b := fun h => hwnot (Finset.mem_image.mpr ⟨b, Finset.mem_univ _, h.symm⟩)
              exact (hDcl Y₀ hY₀D).isClique hwY₀ hbY₀ hne
            · rename_i a
              simp only [f', Fin.snoc_last, Fin.snoc_castSucc]
              have haY₀ : f a ∈ Y₀ := hfinit a (lt_trans a.2 hsmall)
              have hne : f a ≠ w := fun h => hwnot (Finset.mem_image.mpr ⟨a, Finset.mem_univ _, h⟩)
              exact (hDcl Y₀ hY₀D).isClique haY₀ hwY₀ hne
            · rename_i a b
              simp only [f', Fin.snoc_castSucc]
              exact hfadj a b hab
          · intro a ha
            cases a using Fin.lastCases
            · simpa [f'] using hwY₀
            · rename_i a
              simpa [f'] using hfinit a ha
          · intro a ha
            have : a.1 < r + 2 := lt_of_le_of_lt (Nat.le_of_lt_succ a.2) hsmall
            omega
        · -- Case r + 2 ≤ t: find clique bag containing image of S
          have hbig : r + 2 ≤ t := by omega
          let idx : Fin m := ⟨t, ht⟩
          obtain ⟨S, hScard, hSlt, hSiff, hScl⟩ := hstep idx hbig
          have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
          let fS : Finset W := S.attach.image fun j => f ⟨j.1.1, hSlt j.1 j.2⟩
          have hfS_card : fS.card = r + 1 := by
            rw [Finset.card_image_of_injective]
            · simp [hScard]
            · intro a b hab
              have := hfinj hab
              exact Subtype.ext (Fin.ext (congrArg (fun x : Fin t => x.1) this))
          -- Find a clique Y_prev ∈ D containing fS
          obtain ⟨jmax, hjmaxS, hjmax⟩ := Finset.exists_max_image S (fun j => j.1) hSne
          have hXsubD : ∃ Y ∈ D, fS ⊆ Y := by
            by_cases hjm : jmax.1 < r + 2
            · refine ⟨Y₀, hY₀D, ?_⟩
              intro x hx
              obtain ⟨⟨j, hj⟩, _, rfl⟩ := Finset.mem_image.mp hx
              exact hfinit ⟨j.1, hSlt j hj⟩ (lt_of_le_of_lt (hjmax j hj) hjm)
            · have hjm' : r + 2 ≤ jmax.1 := by omega
              obtain ⟨Y, hYD, hjmaxY, hbag⟩ := hfbags ⟨jmax.1, hSlt jmax hjmaxS⟩ hjm'
              refine ⟨Y, hYD, ?_⟩
              intro x hx
              obtain ⟨⟨j, hj⟩, _, rfl⟩ := Finset.mem_image.mp hx
              by_cases hjeq : j = jmax
              · subst hjeq; exact hjmaxY
              · have hjlt : j.1 < jmax.1 := lt_of_le_of_ne (hjmax j hj) (fun h => hjeq (Fin.ext h))
                exact hbag ⟨j.1, hSlt j hj⟩ hjlt (hScl j hj jmax hjmaxS hjeq)
          obtain ⟨Yprev, hYprevD, hXsubY⟩ := hXsubD
          have hmany : m + 1 < (D.filter fun Y' => fS ⊆ Y').card :=
            hDgood Yprev hYprevD fS hXsubY hfS_card
          -- Each Y' ∈ D with fS ⊆ Y' has a unique vertex outside fS; distinct Y' yield distinct vertices
          let exts := D.filter fun Y' => fS ⊆ Y'
          have hexist_fresh : ∃ Y' ∈ exts, ∃ w ∈ Y', w ∉ fS ∧ w ∉ used := by
            by_contra hno_fresh
            push Not at hno_fresh
            -- Then for every Y' ∈ exts, Y' ⊆ fS ∪ used = used (actually we inject exts into used!)
            have hchoose : ∀ Y' ∈ exts, ∃ w ∈ used, Y' = insert w fS := by
              intro Y' hY'
              have hY'D : Y' ∈ D := (Finset.mem_filter.mp hY').1
              have hsub' : fS ⊆ Y' := (Finset.mem_filter.mp hY').2
              have hcard_sdiff : (Y' \ fS).card = 1 := by
                have := Finset.card_sdiff_add_card_eq_card hsub'
                have hYc : Y'.card = r + 2 := (hDcl Y' hY'D).card_eq
                omega
              obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hcard_sdiff
              have hwmem : w ∈ Y' \ fS := hw ▸ Finset.mem_singleton_self w
              have hwY' : w ∈ Y' := (Finset.mem_sdiff.mp hwmem).1
              have hwnfS : w ∉ fS := (Finset.mem_sdiff.mp hwmem).2
              have hwused : w ∈ used := hno_fresh Y' hY' w hwY' hwnfS
              refine ⟨w, hwused, ?_⟩
              ext z
              simp only [Finset.mem_insert]
              constructor
              · intro hz
                by_cases hzf : z ∈ fS
                · exact Or.inr hzf
                · have : z ∈ ({w} : Finset W) := hw ▸ Finset.mem_sdiff.mpr ⟨hz, hzf⟩
                  exact Or.inl (Finset.mem_singleton.mp this)
              · rintro (rfl | hzf)
                · exact hwY'
                · exact hsub' hzf
            have hle_used : exts.card ≤ used.card := by
              have hsub_img : exts ⊆ used.image (fun w => insert w fS) := by
                intro Y' hY'
                obtain ⟨w, hw, rfl⟩ := hchoose Y' hY'
                exact Finset.mem_image.mpr ⟨w, hw, rfl⟩
              exact (Finset.card_le_card hsub_img).trans Finset.card_image_le
            dsimp [exts, m] at hle_used hmany
            omega
          obtain ⟨Y', hY'ext, w, hwY', hwnfS, hwnot⟩ := hexist_fresh
          have hY'D : Y' ∈ D := (Finset.mem_filter.mp hY'ext).1
          have hfSsubY' : fS ⊆ Y' := (Finset.mem_filter.mp hY'ext).2
          let f' : Fin (t + 1) → W := Fin.snoc f w
          refine ⟨f', ?_, ?_, ?_, ?_⟩
          · intro a b hab
            cases a using Fin.lastCases <;> cases b using Fin.lastCases
            · rfl
            · simp only [f', Fin.snoc_last, Fin.snoc_castSucc] at hab
              exact (hwnot (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, hab.symm⟩)).elim
            · simp only [f', Fin.snoc_last, Fin.snoc_castSucc] at hab
              exact (hwnot (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, hab⟩)).elim
            · simp only [f', Fin.snoc_castSucc] at hab
              exact congrArg Fin.castSucc (hfinj hab)
          · intro a b hab
            cases a using Fin.lastCases <;> cases b using Fin.lastCases
            · exact (H'.loopless.irrefl _ hab).elim
            · rename_i b
              simp only [f', Fin.snoc_last, Fin.snoc_castSucc]
              have hbS : (⟨b.1, lt_of_lt_of_le b.2 (by omega)⟩ : Fin m) ∈ S :=
                (hSiff ⟨b.1, lt_of_lt_of_le b.2 (by omega)⟩ b.2).mp hab.symm
              have hbfS : f b ∈ fS := Finset.mem_image.mpr ⟨⟨⟨b.1, _⟩, hbS⟩, Finset.mem_attach _ _, rfl⟩
              have hne : w ≠ f b := fun h => hwnfS (h ▸ hbfS)
              exact (hDcl Y' hY'D).isClique hwY' (hfSsubY' hbfS) hne
            · rename_i a
              simp only [f', Fin.snoc_last, Fin.snoc_castSucc]
              have haS : (⟨a.1, lt_of_lt_of_le a.2 (by omega)⟩ : Fin m) ∈ S :=
                (hSiff ⟨a.1, lt_of_lt_of_le a.2 (by omega)⟩ a.2).mp hab
              have hafS : f a ∈ fS := Finset.mem_image.mpr ⟨⟨⟨a.1, _⟩, haS⟩, Finset.mem_attach _ _, rfl⟩
              have hne : f a ≠ w := fun h => hwnfS (h ▸ hafS)
              exact (hDcl Y' hY'D).isClique (hfSsubY' hafS) hwY' hne
            · rename_i a b
              simp only [f', Fin.snoc_castSucc]
              exact hfadj a b hab
          · intro a ha
            cases a using Fin.lastCases
            · simp only [Fin.val_last] at ha; omega
            · rename_i a
              simpa [f'] using hfinit a ha
          · intro a ha
            cases a using Fin.lastCases
            · refine ⟨Y', hY'D, by simpa [f'] using hwY', ?_⟩
              intro b hb hab
              cases b using Fin.lastCases
              · simp at hb
              · rename_i b
                simp only [f', Fin.snoc_castSucc]
                have hbS : (⟨b.1, lt_of_lt_of_le b.2 (by omega)⟩ : Fin m) ∈ S :=
                  (hSiff ⟨b.1, lt_of_lt_of_le b.2 (by omega)⟩ b.2).mp hab
                exact hfSsubY' (Finset.mem_image.mpr ⟨⟨⟨b.1, _⟩, hbS⟩, Finset.mem_attach _ _, rfl⟩)
            · rename_i a
              obtain ⟨Y, hYD, haY, hbag⟩ := hfbags a ha
              refine ⟨Y, hYD, by simpa [f'] using haY, ?_⟩
              intro b hb hab
              cases b using Fin.lastCases
              · simp only [Fin.val_last, Fin.val_castSucc] at hb
                omega
              · rename_i b
                simpa [f'] using hbag b hb hab
    obtain ⟨f, hfinj, hfadj, _, _⟩ := hprefix m le_rfl
    refine ⟨fun v => f (e.symm v), hfinj.comp e.symm.injective, ?_⟩
    intro a b hab
    have h1 := hfadj (e.symm a) (e.symm b)
    simpa [Equiv.apply_symm_apply] using h1 (by simpa [Equiv.apply_symm_apply] using hab)

lemma hasKTreeOrder_of_card_le {k : ℕ} {V : Type} [Fintype V] (H : SimpleGraph V)
    (hcard : Fintype.card V ≤ k + 1) : HasKTreeOrder k H := by
  classical
  refine ⟨⊤, (Fintype.equivFin V).symm, le_top, ?_, ?_⟩
  · intro i j _ _ hij
    exact (Fintype.equivFin V).symm.injective.ne hij
  · intro i hi
    omega

lemma ramseyPoly_of_card_le_two {k : ℕ} (hk : 1 ≤ k) {V : Type} [Fintype V]
    (H : SimpleGraph V) (hcard : Fintype.card V ≤ 2) : RamseyPoly k H :=
  ramseyPoly_mono_exp hk (ramseyPoly_of_kTreeOrder le_rfl (hasKTreeOrder_of_card_le H hcard))

/-! ### Section 4: Gluing along a Cut Vertex (`lem:2-connected`) -/

lemma ramseyPoly_glue {k : ℕ} {V : Type} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) (V₁ V₂ : Finset V) (v : V)
    (hun : V₁ ∪ V₂ = Finset.univ) (hint : V₁ ∩ V₂ = {v})
    (hnoedge : ∀ a ∈ V₁, ∀ b ∈ V₂, a ≠ v → b ≠ v → ¬ H.Adj a b)
    (h1 : RamseyPoly k (H.induce (V₁ : Set V)))
    (h2 : RamseyPoly k (H.induce (V₂ : Set V))) :
    RamseyPoly k H := by
  classical
  have hv₁ : v ∈ V₁ := (Finset.mem_inter.mp (hint ▸ Finset.mem_singleton_self v)).1
  have hv₂ : v ∈ V₂ := (Finset.mem_inter.mp (hint ▸ Finset.mem_singleton_self v)).2
  obtain ⟨C₁, hC₁⟩ := h1
  obtain ⟨C₂, hC₂⟩ := h2
  refine ⟨V₁.card * C₂ + C₁, fun n hn W _ G hW => ?_⟩
  by_cases hind : ∃ s : Finset W, Gᶜ.IsNClique n s
  · exact Or.inr hind
  · left
    let M := C₂ * n ^ k
    -- Greedily find M pairwise vertex-disjoint copies of H[V₁] in G
    have hcopies : ∀ t ≤ M, ∃ g : Fin t → ↥(V₁ : Set V) → W,
        (∀ i, Function.Injective (g i)) ∧
        (∀ i a b, H.Adj a.1 b.1 → G.Adj (g i a) (g i b)) ∧
        (∀ i j, i ≠ j → ∀ a b, g i a ≠ g j b) := by
      intro t
      induction t with
      | zero =>
        intro _
        exact ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
      | succ t iht =>
        intro ht
        obtain ⟨g, hginj, hgadj, hgdisj⟩ := iht (by omega)
        let used : Finset W := Finset.univ.biUnion fun i : Fin t =>
          Finset.univ.image fun a : ↥(V₁ : Set V) => g i a
        have hused_le : used.card ≤ t * V₁.card := by
          calc used.card
              ≤ ∑ i : Fin t, (Finset.univ.image fun a : ↥(V₁ : Set V) => g i a).card :=
                Finset.card_biUnion_le
            _ ≤ ∑ _i : Fin t, V₁.card := by
                apply Finset.sum_le_sum
                intro i _
                exact Finset.card_image_le.trans (by simp)
            _ = t * V₁.card := by simp
        let rem : Finset W := Finset.univ \ used
        have hrem_card : C₁ * n ^ k ≤ Fintype.card ↥(rem : Set W) := by
          have hrem_eq : Fintype.card ↥(rem : Set W) = rem.card := Fintype.card_coe rem
          rw [hrem_eq]
          have h1' : rem.card + used.card = Fintype.card W := by
            have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ used)
            simpa [rem] using this
          have h2' : t * V₁.card ≤ V₁.card * M := by
            calc t * V₁.card ≤ M * V₁.card := Nat.mul_le_mul_right _ (by omega)
              _ = V₁.card * M := by ring
          have h3' : (V₁.card * C₂ + C₁) * n ^ k = V₁.card * M + C₁ * n ^ k := by
            dsimp [M]; ring
          omega
        rcases hC₁ n hn ↥(rem : Set W) (G.induce (rem : Set W)) hrem_card with ⟨f, hfinj, hfadj⟩ | ⟨s, hs⟩
        · let g' : Fin (t + 1) → ↥(V₁ : Set V) → W := Fin.snoc g (fun a => (f a).1)
          refine ⟨g', ?_, ?_, ?_⟩
          · intro i
            cases i using Fin.lastCases
            · intro a b hab
              simp only [g', Fin.snoc_last] at hab
              exact hfinj (Subtype.ext hab)
            · simpa [g'] using hginj _
          · intro i a b hab
            cases i using Fin.lastCases
            · simpa [g'] using hfadj a b hab
            · simpa [g'] using hgadj _ a b hab
          · intro i j hij a b
            have hnotused : ∀ x : ↥(V₁ : Set V), (f x).1 ∉ used := fun x =>
              (Finset.mem_sdiff.mp (f x).2).2
            cases i using Fin.lastCases <;> cases j using Fin.lastCases
            · exact (hij rfl).elim
            · rename_i j
              simp only [g', Fin.snoc_last, Fin.snoc_castSucc]
              intro heq
              apply hnotused a
              rw [heq]
              exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _,
                Finset.mem_image.mpr ⟨b, Finset.mem_univ _, rfl⟩⟩
            · rename_i i
              simp only [g', Fin.snoc_last, Fin.snoc_castSucc]
              intro heq
              apply hnotused b
              rw [← heq]
              exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
                Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩⟩
            · rename_i i j
              simp only [g', Fin.snoc_castSucc]
              exact hgdisj i j (fun h => hij (congrArg Fin.castSucc h)) a b
        · obtain ⟨s', _, hs'⟩ := isNClique_compl_of_induce hs
          exact (hind ⟨s', hs'⟩).elim
    obtain ⟨g, hginj, hgadj, hgdisj⟩ := hcopies M le_rfl
    let center (i : Fin M) : W := g i ⟨v, hv₁⟩
    have hcinj : Function.Injective center := by
      intro i j hij
      by_contra hne
      exact hgdisj i j hne ⟨v, hv₁⟩ ⟨v, hv₁⟩ hij
    let S : Finset W := Finset.univ.image center
    have hScard : C₂ * n ^ k ≤ Fintype.card ↥(S : Set W) := by
      have hS_eq : Fintype.card ↥(S : Set W) = S.card := Fintype.card_coe S
      rw [hS_eq, Finset.card_image_of_injective _ hcinj, Finset.card_fin]
    rcases hC₂ n hn ↥(S : Set W) (G.induce (S : Set W)) hScard with ⟨f₂, hf₂inj, hf₂adj⟩ | ⟨s, hs⟩
    · have hvmem : (f₂ ⟨v, hv₂⟩).1 ∈ S := (f₂ ⟨v, hv₂⟩).2
      obtain ⟨i₀, _, hi₀⟩ := Finset.mem_image.mp hvmem
      let φ : V → W := fun x =>
        if hx : x ∈ V₁ then g i₀ ⟨x, hx⟩
        else (f₂ ⟨x, by
          have : x ∈ V₁ ∪ V₂ := hun ▸ Finset.mem_univ x
          rcases Finset.mem_union.mp this with h | h
          · exact (hx h).elim
          · exact h⟩).1
      have hφV₂ : ∀ x (hx : x ∈ V₂), φ x = (f₂ ⟨x, hx⟩).1 := by
        intro x hx
        by_cases hx1 : x ∈ V₁
        · have hxv : x = v := Finset.mem_singleton.mp (hint ▸ Finset.mem_inter.mpr ⟨hx1, hx⟩)
          subst hxv
          simp only [φ, hx1, dite_true]
          exact hi₀
        · simp only [φ, hx1, dite_false]
      refine ⟨φ, ?_, ?_⟩
      · intro a b hab
        by_cases ha1 : a ∈ V₁ <;> by_cases hb1 : b ∈ V₁
        · simp only [φ, ha1, hb1, dite_true] at hab
          exact congrArg Subtype.val (hginj i₀ hab)
        · have hb2 : b ∈ V₂ := by
            rcases Finset.mem_union.mp (hun ▸ Finset.mem_univ b) with h | h
            · exact (hb1 h).elim
            · exact h
          simp only [φ, ha1, hb1, dite_true, dite_false] at hab
          obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (f₂ ⟨b, hb2⟩).2
          have hji₀ : j ≠ i₀ := by
            rintro rfl
            have : (f₂ ⟨b, hb2⟩) = (f₂ ⟨v, hv₂⟩) := Subtype.ext (hj.symm.trans hi₀)
            have hbv : b = v := congrArg Subtype.val (hf₂inj this)
            exact hb1 (hbv ▸ hv₁)
          exact (hgdisj i₀ j hji₀.symm ⟨a, ha1⟩ ⟨v, hv₁⟩ (hab.trans hj.symm)).elim
        · have ha2 : a ∈ V₂ := by
            rcases Finset.mem_union.mp (hun ▸ Finset.mem_univ a) with h | h
            · exact (ha1 h).elim
            · exact h
          simp only [φ, ha1, hb1, dite_true, dite_false] at hab
          obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (f₂ ⟨a, ha2⟩).2
          have hji₀ : j ≠ i₀ := by
            rintro rfl
            have : (f₂ ⟨a, ha2⟩) = (f₂ ⟨v, hv₂⟩) := Subtype.ext (hj.symm.trans hi₀)
            have hav : a = v := congrArg Subtype.val (hf₂inj this)
            exact ha1 (hav ▸ hv₁)
          exact (hgdisj i₀ j hji₀.symm ⟨b, hb1⟩ ⟨v, hv₁⟩ (hab.symm.trans hj.symm)).elim
        · have ha2 : a ∈ V₂ := by
            rcases Finset.mem_union.mp (hun ▸ Finset.mem_univ a) with h | h
            · exact (ha1 h).elim
            · exact h
          have hb2 : b ∈ V₂ := by
            rcases Finset.mem_union.mp (hun ▸ Finset.mem_univ b) with h | h
            · exact (hb1 h).elim
            · exact h
          rw [hφV₂ a ha2, hφV₂ b hb2] at hab
          exact congrArg Subtype.val (hf₂inj (Subtype.ext hab))
      · intro a b hab
        by_cases ha1 : a ∈ V₁ <;> by_cases hb1 : b ∈ V₁
        · simp only [φ, ha1, hb1, dite_true]
          exact hgadj i₀ ⟨a, ha1⟩ ⟨b, hb1⟩ hab
        · have hb2 : b ∈ V₂ := by
            rcases Finset.mem_union.mp (hun ▸ Finset.mem_univ b) with h | h
            · exact (hb1 h).elim
            · exact h
          have hbv : b ≠ v := fun h => hb1 (h ▸ hv₁)
          have hav : a = v := by
            by_contra hne
            exact hnoedge a ha1 b hb2 hne hbv hab
          rw [hav, hφV₂ v hv₂, hφV₂ b hb2]
          exact hf₂adj ⟨v, hv₂⟩ ⟨b, hb2⟩ (hav ▸ hab)
        · have ha2 : a ∈ V₂ := by
            rcases Finset.mem_union.mp (hun ▸ Finset.mem_univ a) with h | h
            · exact (ha1 h).elim
            · exact h
          have hav : a ≠ v := fun h => ha1 (h ▸ hv₁)
          have hbv : b = v := by
            by_contra hne
            exact hnoedge b hb1 a ha2 hne hav hab.symm
          rw [hbv, hφV₂ a ha2, hφV₂ v hv₂]
          exact hf₂adj ⟨a, ha2⟩ ⟨v, hv₂⟩ (hbv ▸ hab)
        · have ha2 : a ∈ V₂ := by
            rcases Finset.mem_union.mp (hun ▸ Finset.mem_univ a) with h | h
            · exact (ha1 h).elim
            · exact h
          have hb2 : b ∈ V₂ := by
            rcases Finset.mem_union.mp (hun ▸ Finset.mem_univ b) with h | h
            · exact (hb1 h).elim
            · exact h
          rw [hφV₂ a ha2, hφV₂ b hb2]
          exact hf₂adj ⟨a, ha2⟩ ⟨b, hb2⟩ hab
    · obtain ⟨s', _, hs'⟩ := isNClique_compl_of_induce hs
      exact (hind ⟨s', hs'⟩).elim

/-! ### Section 5: `k = 2` via 2-Tree Suppression (`e(H) - v(H) ≤ 1 → HasKTreeOrder 2 H`) -/

lemma card_compl_singleton {V : Type} [Fintype V] [DecidableEq V] (v : V) :
    Fintype.card ↥({v}ᶜ : Set V) = Fintype.card V - 1 := by
  classical
  have h := Fintype.card_subtype_compl (fun x : V => x = v)
  have h1 : Fintype.card {x : V // x = v} = 1 := Fintype.card_unique
  have h2 : Fintype.card ↥({v}ᶜ : Set V) = Fintype.card {x : V // ¬ x = v} := rfl
  omega

lemma hasKTreeOrder_append_deg_two {V : Type} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) (v u w : V) (huv : u ≠ v) (hwv : w ≠ v) (huw : u ≠ w)
    (hnb : ∀ x, H.Adj v x → x = u ∨ x = w)
    (H₁ : SimpleGraph ↥({v}ᶜ : Set V))
    (hsub : ∀ a b : ↥({v}ᶜ : Set V), H.Adj a.1 b.1 → H₁.Adj a b)
    (hadd : H₁.Adj ⟨u, huv⟩ ⟨w, hwv⟩)
    (hkt : HasKTreeOrder 2 H₁) :
    HasKTreeOrder 2 H := by
  classical
  obtain ⟨H₁', e₁, hle₁, hinit₁, hstep₁⟩ := hkt
  have hcardV : Fintype.card ↥({v}ᶜ : Set V) = Fintype.card V - 1 := card_compl_singleton v
  have hm3 : 3 ≤ Fintype.card V := by
    have h3 : ({v, u, w} : Finset V).card = 3 := by
      simp [Finset.card_insert_of_notMem, huv.symm, hwv.symm, huw]
    exact h3 ▸ Finset.card_le_univ _
  let m := Fintype.card V
  have hcard1 : Fintype.card ↥({v}ᶜ : Set V) = m - 1 := hcardV
  let e : Fin m ≃ V :=
    { toFun := fun i =>
        if hi : i.1 < m - 1 then (e₁ ⟨i.1, by omega⟩).1 else v
      invFun := fun x =>
        if hx : x = v then ⟨m - 1, by omega⟩
        else ⟨(e₁.symm ⟨x, hx⟩).1, by have := (e₁.symm ⟨x, hx⟩).2; omega⟩
      left_inv := by
        intro i
        by_cases hi : i.1 < m - 1
        · have hne : (e₁ ⟨i.1, by omega⟩).1 ≠ v := (e₁ ⟨i.1, by omega⟩).2
          simp only [hi, dite_true, hne, dite_false]
          ext
          simp
        · simp only [hi, dite_false, dite_true]
          ext
          dsimp
          omega
      right_inv := by
        intro x
        by_cases hx : x = v
        · subst hx
          simp
        · have hlt : (e₁.symm ⟨x, hx⟩).1 < m - 1 := by
            have := (e₁.symm ⟨x, hx⟩).2; omega
          simp [hx, hlt] }
  let H' : SimpleGraph V :=
    { Adj := fun a b =>
        if ha : a = v then b = u ∨ b = w
        else if hb : b = v then a = u ∨ a = w
        else H₁'.Adj ⟨a, ha⟩ ⟨b, hb⟩
      symm := ⟨fun a b hab => by
        by_cases ha : a = v <;> by_cases hb : b = v
        · subst ha hb
          simp only [dite_true] at hab
          rcases hab with h | h
          · exact (huv h.symm).elim
          · exact (hwv h.symm).elim
        · subst ha; simpa [hb] using hab
        · subst hb; simpa [ha] using hab
        · simp only [ha, hb, dite_false] at hab ⊢; exact hab.symm⟩
      loopless := ⟨fun a ha => by
        by_cases hav : a = v
        · subst hav; simp only [dite_true] at ha
          rcases ha with h | h
          · exact huv h.symm
          · exact hwv h.symm
        · simp only [hav, dite_false] at ha; exact H₁'.loopless.irrefl _ ha⟩ }
  have he_lt : ∀ (i : Fin m) (hi : i.1 < m - 1), e i = (e₁ ⟨i.1, by omega⟩).1 := fun i hi => by
    simp [e, hi]
  have he_last : ∀ (i : Fin m), i.1 = m - 1 → e i = v := fun i hi => by
    have : ¬ (i.1 < m - 1) := by omega
    simp [e, this]
  have hH'_old : ∀ (a b : ↥({v}ᶜ : Set V)), H'.Adj a.1 b.1 ↔ H₁'.Adj a b := fun a b => by
    have ha : a.1 ≠ v := a.2
    have hb : b.1 ≠ v := b.2
    simp [H', ha, hb]
  refine ⟨H', e, ?_, ?_, ?_⟩
  · intro a b hab
    by_cases ha : a = v
    · subst ha
      simpa [H'] using hnb b hab
    · by_cases hb : b = v
      · subst hb
        simpa [H', ha] using hnb a hab.symm
      · simp only [H', ha, hb, dite_false]
        exact hle₁ (hsub ⟨a, ha⟩ ⟨b, hb⟩ hab)
  · intro i j hi hj hij
    by_cases hm3eq : m = 3
    · have hVset : ({u, w} : Finset V) = (Finset.univ : Finset V).erase v := by
        apply Finset.eq_of_subset_of_card_le
        · intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact Finset.mem_erase.mpr ⟨huv, Finset.mem_univ _⟩
          · exact Finset.mem_erase.mpr ⟨hwv, Finset.mem_univ _⟩
        · rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Finset.card_pair huw]
          omega
      by_cases hi' : i.1 < m - 1 <;> by_cases hj' : j.1 < m - 1
      · rw [he_lt i hi', he_lt j hj', hH'_old]
        exact hinit₁ ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ hi hj (fun h => hij (Fin.ext (by simpa using congrArg Fin.val h)))
      · rw [he_lt i hi', he_last j (by omega)]
        have hne_i : (e₁ ⟨i.1, by omega⟩).1 ≠ v := (e₁ ⟨i.1, by omega⟩).2
        have hmem : (e₁ ⟨i.1, by omega⟩).1 ∈ ({u, w} : Finset V) := by
          rw [hVset]; exact Finset.mem_erase.mpr ⟨hne_i, Finset.mem_univ _⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        simp [H', hne_i, hmem]
      · rw [he_last i (by omega), he_lt j hj']
        have hne_j : (e₁ ⟨j.1, by omega⟩).1 ≠ v := (e₁ ⟨j.1, by omega⟩).2
        have hmem : (e₁ ⟨j.1, by omega⟩).1 ∈ ({u, w} : Finset V) := by
          rw [hVset]; exact Finset.mem_erase.mpr ⟨hne_j, Finset.mem_univ _⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        simp [H', hmem]
      · exfalso; apply hij; ext; omega
    · have hi' : i.1 < m - 1 := by omega
      have hj' : j.1 < m - 1 := by omega
      rw [he_lt i hi', he_lt j hj', hH'_old]
      exact hinit₁ ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ hi hj (fun h => hij (Fin.ext (by simpa using congrArg Fin.val h)))
  · intro i hi
    by_cases hilast : i.1 = m - 1
    · let iu : Fin m := ⟨(e₁.symm ⟨u, huv⟩).1, by have := (e₁.symm ⟨u, huv⟩).2; omega⟩
      let iw : Fin m := ⟨(e₁.symm ⟨w, hwv⟩).1, by have := (e₁.symm ⟨w, hwv⟩).2; omega⟩
      have hiu_lt : iu.1 < m - 1 := by dsimp [iu]; have := (e₁.symm ⟨u, huv⟩).2; omega
      have hiw_lt : iw.1 < m - 1 := by dsimp [iw]; have := (e₁.symm ⟨w, hwv⟩).2; omega
      have hiu_ne : iu ≠ iw := by
        intro h
        have hv1 : iu.1 = iw.1 := congrArg Fin.val h
        have h2 := e₁.symm.injective (Fin.ext hv1)
        exact huw (congrArg Subtype.val h2)
      have he_iu : e iu = u := by
        rw [he_lt iu hiu_lt]
        have : (⟨iu.1, by omega⟩ : Fin _) = e₁.symm ⟨u, huv⟩ := Fin.ext rfl
        rw [this, Equiv.apply_symm_apply]
      have he_iw : e iw = w := by
        rw [he_lt iw hiw_lt]
        have : (⟨iw.1, by omega⟩ : Fin _) = e₁.symm ⟨w, hwv⟩ := Fin.ext rfl
        rw [this, Equiv.apply_symm_apply]
      have he_i : e i = v := he_last i hilast
      refine ⟨{iu, iw}, Finset.card_pair hiu_ne, ?_, ?_, ?_⟩
      · intro j hj
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with rfl | rfl <;> omega
      · intro j hj
        have hj' : j.1 < m - 1 := by omega
        have hne_j : e j ≠ v := by rw [he_lt j hj']; exact (e₁ ⟨j.1, by omega⟩).2
        rw [he_i]
        simp only [H', hne_j, dite_false, dite_true, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro (h | h)
          · left; exact e.injective (h.trans he_iu.symm)
          · right; exact e.injective (h.trans he_iw.symm)
        · rintro (rfl | rfl)
          · exact Or.inl he_iu
          · exact Or.inr he_iw
      · intro j₁ hj₁ j₂ hj₂ hne
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj₁ hj₂
        rcases hj₁ with rfl | rfl <;> rcases hj₂ with rfl | rfl
        · exact (hne rfl).elim
        · rw [he_iu, he_iw]; simp [H', huv, hwv]; exact hle₁ hadd
        · rw [he_iu, he_iw]; simp [H', huv, hwv]; exact (hle₁ hadd).symm
        · exact (hne rfl).elim
    · have hi' : i.1 < m - 1 := by omega
      obtain ⟨S₁, hS₁c, hS₁lt, hS₁iff, hS₁cl⟩ := hstep₁ ⟨i.1, by omega⟩ hi
      let emb : Fin (Fintype.card ↥({v}ᶜ : Set V)) ↪ Fin m :=
        ⟨fun j => ⟨j.1, by omega⟩, fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩
      refine ⟨S₁.map emb, by simp [hS₁c], ?_, ?_, ?_⟩
      · intro j hj
        obtain ⟨j₁, hj₁, rfl⟩ := Finset.mem_map.mp hj
        exact hS₁lt j₁ hj₁
      · intro j hj
        have hj' : j.1 < m - 1 := by omega
        rw [he_lt j hj', he_lt i hi', hH'_old, hS₁iff ⟨j.1, by omega⟩ hj]
        simp only [Finset.mem_map]
        constructor
        · intro h; exact ⟨⟨j.1, by omega⟩, h, Fin.ext rfl⟩
        · rintro ⟨j₁, hj₁, hEq⟩
          have hval : j.1 = j₁.1 := congrArg Fin.val hEq.symm
          have : (⟨j.1, by omega⟩ : Fin _) = j₁ := Fin.ext hval
          exact this ▸ hj₁
      · intro j₁ hj₁ j₂ hj₂ hne
        obtain ⟨a₁, ha₁, rfl⟩ := Finset.mem_map.mp hj₁
        obtain ⟨a₂, ha₂, rfl⟩ := Finset.mem_map.mp hj₂
        have ha₁lt : (emb a₁).1 < m - 1 := lt_of_lt_of_eq a₁.2 hcard1
        have ha₂lt : (emb a₂).1 < m - 1 := lt_of_lt_of_eq a₂.2 hcard1
        rw [he_lt (emb a₁) ha₁lt, he_lt (emb a₂) ha₂lt, hH'_old]
        exact hS₁cl a₁ ha₁ a₂ ha₂ (fun h => hne (by subst h; rfl))

lemma hasKTreeOrder_two_of_e_sub_v_le_one :
    ∀ (M : ℕ) (V : Type) [Fintype V] (H : SimpleGraph V),
      Fintype.card V = M → H.Connected →
      ((H.edgeSet.ncard : ℤ) - (Fintype.card V : ℤ) ≤ 1) →
      HasKTreeOrder 2 H := by
  intro M
  induction M using Nat.strong_induction_on with
  | h M ih =>
    intro V _ H hM hconn hex
    classical
    by_cases hM3 : M ≤ 3
    · exact hasKTreeOrder_of_card_le H (by omega)
    · have hM4 : 4 ≤ M := by omega
      have hcard_edge : H.edgeSet.ncard = H.edgeFinset.card := card_edgeSet_eq_edgeFinset H
      have hsum_deg : ∑ v : V, H.degree v = 2 * H.edgeFinset.card := H.sum_degrees_eq_twice_card_edges
      have hex_le : 2 * H.edgeFinset.card ≤ 2 * M + 2 := by omega
      have hexists_low : ∃ v : V, H.degree v ≤ 2 := by
        by_contra hall
        push Not at hall
        have hge : 3 * M ≤ ∑ v : V, H.degree v := by
          calc 3 * M = ∑ _v : V, 3 := by simp [hM, mul_comm]
            _ ≤ ∑ v : V, H.degree v := Finset.sum_le_sum fun v _ => hall v
        omega
      obtain ⟨v, hvdeg⟩ := hexists_low
      have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      have hvpos : 0 < H.degree v := hconn.preconnected.degree_pos_of_nontrivial v
      have hcard_compl : Fintype.card ↥({v}ᶜ : Set V) = M - 1 := by
        rw [card_compl_singleton v, hM]
      by_cases hdeg1 : H.degree v = 1
      · obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hdeg1
        have huv_adj : H.Adj v u :=
          (H.mem_neighborFinset v u).mp (hu ▸ Finset.mem_singleton_self u)
        have huv : u ≠ v := (H.ne_of_adj huv_adj).symm
        let H₁ := H.induce ({v}ᶜ : Set V)
        have hconn₁ : H₁.Connected := hconn.induce_compl_singleton_of_degree_eq_one hdeg1
        have hedge₁ : H₁.edgeFinset.card = H.edgeFinset.card - 1 := by
          have := H.card_edgeFinset_induce_compl_singleton v
          rw [H.card_edgeFinset_deleteIncidenceSet, hdeg1] at this
          exact this
        have hle1 : 1 ≤ H.edgeFinset.card := by
          have := H.degree_le_card_edgeFinset v; omega
        have hex₁ : (H₁.edgeSet.ncard : ℤ) - (Fintype.card ↥({v}ᶜ : Set V) : ℤ) ≤ 1 := by
          rw [card_edgeSet_eq_edgeFinset, hedge₁, hcard_compl]
          rw [hcard_edge, hM] at hex
          omega
        have hkt₁ := ih (M - 1) (by omega) ↥({v}ᶜ : Set V) H₁ hcard_compl hconn₁ hex₁
        have : Nontrivial ↥({v}ᶜ : Set V) := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
        have hudeg : 0 < H₁.degree ⟨u, huv⟩ := hconn₁.preconnected.degree_pos_of_nontrivial ⟨u, huv⟩
        obtain ⟨⟨w, hwv⟩, hwmem⟩ := Finset.card_pos.mp hudeg
        have huw_adj : H₁.Adj ⟨u, huv⟩ ⟨w, hwv⟩ := (H₁.mem_neighborFinset _ _).mp hwmem
        have huw : u ≠ w := fun h => H₁.ne_of_adj huw_adj (Subtype.ext h)
        exact hasKTreeOrder_append_deg_two H v u w huv hwv huw
          (fun x hx => Or.inl (Finset.mem_singleton.mp (hu ▸ (H.mem_neighborFinset v x).mpr hx)))
          H₁ (fun a b hab => hab) huw_adj hkt₁
      · have hdeg2 : H.degree v = 2 := by omega
        obtain ⟨u, w, huw, huw_set⟩ := Finset.card_eq_two.mp hdeg2
        have huv_adj : H.Adj v u :=
          (H.mem_neighborFinset v u).mp (huw_set ▸ Finset.mem_insert_self _ _)
        have hwv_adj : H.Adj v w :=
          (H.mem_neighborFinset v w).mp (huw_set ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        have huv : u ≠ v := (H.ne_of_adj huv_adj).symm
        have hwv : w ≠ v := (H.ne_of_adj hwv_adj).symm
        let u' : ↥({v}ᶜ : Set V) := ⟨u, huv⟩
        let w' : ↥({v}ᶜ : Set V) := ⟨w, hwv⟩
        let H₀ := H.induce ({v}ᶜ : Set V)
        let H₁ : SimpleGraph ↥({v}ᶜ : Set V) := H₀ ⊔ SimpleGraph.fromEdgeSet {s(u', w')}
        have hconn₁ : H₁.Connected := by
          refine ⟨fun a b => ?_⟩
          obtain ⟨p⟩ := hconn a.1 b.1
          suffices ∀ (L : ℕ) (x y : V) (q : H.Walk x y), q.length = L →
              ∀ (hx : x ≠ v) (hy : y ≠ v), H₁.Reachable ⟨x, hx⟩ ⟨y, hy⟩ from
            this p.length a.1 b.1 p rfl a.2 b.2
          intro L
          induction L using Nat.strong_induction_on with
          | h L ihL =>
            intro x y q hqL hx hy
            cases q with
            | nil => exact SimpleGraph.Reachable.refl _
            | @cons _ z _ hxz q₁ =>
              by_cases hz : z = v
              · cases hz
                cases q₁ with
                | nil => exact (hy rfl).elim
                | @cons _ z₂ _ hvz₂ q₂ =>
                  have hz₂ : z₂ ≠ v := (H.ne_of_adj hvz₂).symm
                  have hlen : q₂.length < L := by simp [← hqL]
                  have htail := ihL q₂.length hlen z₂ y q₂ rfl hz₂ hy
                  have hx_nb : x = u ∨ x = w := by
                    have hm : x ∈ ({u, w} : Finset V) := huw_set ▸ (H.mem_neighborFinset v x).mpr hxz.symm
                    simpa using hm
                  have hz₂_nb : z₂ = u ∨ z₂ = w := by
                    have hm : z₂ ∈ ({u, w} : Finset V) := huw_set ▸ (H.mem_neighborFinset v z₂).mpr hvz₂
                    simpa using hm
                  have hstep : H₁.Reachable ⟨x, hx⟩ ⟨z₂, hz₂⟩ := by
                    rcases hx_nb with rfl | rfl <;> rcases hz₂_nb with rfl | rfl
                    · exact SimpleGraph.Reachable.refl _
                    · exact SimpleGraph.Adj.reachable (Or.inr ⟨by simp [u', w'], fun h => huw (congrArg Subtype.val h)⟩)
                    · exact SimpleGraph.Adj.reachable (Or.inr ⟨by simp [u', w', Sym2.eq_swap], fun h => huw (congrArg Subtype.val h).symm⟩)
                    · exact SimpleGraph.Reachable.refl _
                  exact hstep.trans htail
              · have hlen : q₁.length < L := by simp [← hqL]
                exact (SimpleGraph.Adj.reachable (Or.inl hxz)).trans (ihL q₁.length hlen z y q₁ rfl hz hy)
        have hedge₀ : H₀.edgeFinset.card = H.edgeFinset.card - 2 := by
          have := H.card_edgeFinset_induce_compl_singleton v
          rw [H.card_edgeFinset_deleteIncidenceSet, hdeg2] at this
          exact this
        have hedge₁ : H₁.edgeFinset.card ≤ H₀.edgeFinset.card + 1 := by
          have hsub : H₁.edgeFinset ⊆ insert s(u', w') H₀.edgeFinset := by
            intro e he
            induction e using Sym2.ind with
            | _ a b =>
              rw [SimpleGraph.mem_edgeFinset] at he
              change H₀.Adj a b ∨ (s(a, b) ∈ ({s(u', w')} : Set _) ∧ a ≠ b) at he
              rcases he with he0 | he1
              · exact Finset.mem_insert_of_mem ((SimpleGraph.mem_edgeFinset).mpr he0)
              · exact Finset.mem_insert.mpr (Or.inl (Set.mem_singleton_iff.mp he1.1))
          exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
        have hle2 : 2 ≤ H.edgeFinset.card := by
          have := H.degree_le_card_edgeFinset v; omega
        have hcard_H₁ : H₁.edgeSet.ncard = H₁.edgeFinset.card := by
          rw [Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
          simp [SimpleGraph.edgeFinset]
        have hex₁ : (H₁.edgeSet.ncard : ℤ) - (Fintype.card ↥({v}ᶜ : Set V) : ℤ) ≤ 1 := by
          rw [hcard_H₁, hcard_compl]
          rw [hcard_edge, hM] at hex
          omega
        have hkt₁ := ih (M - 1) (by omega) ↥({v}ᶜ : Set V) H₁ hcard_compl hconn₁ hex₁
        have huw_adj : H₁.Adj u' w' :=
          Or.inr ⟨by simp [u', w'], fun h => huw (congrArg Subtype.val h)⟩
        exact hasKTreeOrder_append_deg_two H v u w huv hwv huw
          (fun x hx => by
            have hm : x ∈ ({u, w} : Finset V) := huw_set ▸ (H.mem_neighborFinset v x).mpr hx
            simpa using hm)
          H₁ (fun a b hab => Or.inl hab) huw_adj hkt₁

lemma ramseyPoly_of_e_sub_v_le_one {V : Type} [Fintype V] (H : SimpleGraph V)
    (hconn : H.Connected) (hex : (H.edgeSet.ncard : ℤ) - (Fintype.card V : ℤ) ≤ 1) :
    RamseyPoly 2 H :=
  ramseyPoly_of_kTreeOrder (by omega) (hasKTreeOrder_two_of_e_sub_v_le_one (Fintype.card V) V H rfl hconn hex)

/-! ### Section 6: `K_4`-Subdivisions on ≥ 6 Vertices (`thm:K4 subdivisions` for `K_n`) -/

def k4Pair : Fin 6 → Fin 4 × Fin 4
  | 0 => (0, 1)
  | 1 => (0, 2)
  | 2 => (0, 3)
  | 3 => (1, 2)
  | 4 => (1, 3)
  | 5 => (2, 3)

lemma k4Pair_ne (e : Fin 6) : (k4Pair e).1 ≠ (k4Pair e).2 := by
  fin_cases e <;> decide

def ChainAdj {V : Type*} (L : List V) (a b : V) : Prop :=
  ∃ (i : ℕ) (h1 : i < L.length) (h2 : i + 1 < L.length),
    (L[i] = a ∧ L[i + 1] = b) ∨ (L[i] = b ∧ L[i + 1] = a)

lemma chainAdj_reverse {V : Type*} {L : List V} {a b : V} (h : ChainAdj L a b) :
    ChainAdj L.reverse a b := by
  obtain ⟨i, h1, h2, hor⟩ := h
  refine ⟨L.length - 2 - i, by simp; omega, by simp; omega, ?_⟩
  have heq1 : L.reverse[L.length - 2 - i]'(by simp; omega) = L[i + 1]'h2 := by
    rw [List.getElem_reverse]
    congr 1; omega
  have heq2 : L.reverse[L.length - 2 - i + 1]'(by simp; omega) = L[i]'h1 := by
    rw [List.getElem_reverse]
    congr 1; omega
  rw [heq1, heq2]
  rcases hor with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact Or.inr ⟨hb, ha⟩
  · exact Or.inl ⟨hb, ha⟩

structure K4Subdiv (V : Type) [Fintype V] (H : SimpleGraph V) where
  br : Fin 4 → V
  br_inj : Function.Injective br
  mid : Fin 6 → List V
  mid_nodup : ∀ e, (mid e).Nodup
  mid_disj_br : ∀ e k, br k ∉ mid e
  mid_disj_mid : ∀ e₁ e₂, e₁ ≠ e₂ → ∀ x ∈ mid e₁, x ∉ mid e₂
  cover : ∀ v : V, (∃ k, br k = v) ∨ (∃ e, v ∈ mid e)
  adj_iff : ∀ a b : V, H.Adj a b ↔
    ∃ e : Fin 6, ChainAdj (br (k4Pair e).1 :: mid e ++ [br (k4Pair e).2]) a b

lemma k4Subdiv_card {V : Type} [Fintype V] {H : SimpleGraph V} (S : K4Subdiv V H) :
    Fintype.card V = 4 + ∑ e : Fin 6, (S.mid e).length := by
  classical
  let B : Finset V := Finset.univ.image S.br
  let M : Finset V := Finset.univ.biUnion fun e : Fin 6 => (S.mid e).toFinset
  have hBM : Disjoint B M := by
    refine Finset.disjoint_left.mpr fun x hxB hxM => ?_
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hxB
    obtain ⟨e, _, hxe⟩ := Finset.mem_biUnion.mp hxM
    exact S.mid_disj_br e k (List.mem_toFinset.mp hxe)
  have hun : B ∪ M = Finset.univ := by
    ext x
    simp only [Finset.mem_union, Finset.mem_univ, iff_true]
    rcases S.cover x with ⟨k, rfl⟩ | ⟨e, hxe⟩
    · exact Or.inl (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩)
    · exact Or.inr (Finset.mem_biUnion.mpr ⟨e, Finset.mem_univ _, List.mem_toFinset.mpr hxe⟩)
  have hBcard : B.card = 4 := by
    rw [Finset.card_image_of_injective _ S.br_inj, Finset.card_fin]
  have hMcard : M.card = ∑ e : Fin 6, (S.mid e).length := by
    rw [Finset.card_biUnion]
    · apply Finset.sum_congr rfl
      intro e _
      exact List.toFinset_card_of_nodup (S.mid_nodup e)
    · intro e₁ _ e₂ _ hne
      exact Finset.disjoint_left.mpr fun x hx1 hx2 =>
        S.mid_disj_mid e₁ e₂ hne x (List.mem_toFinset.mp hx1) (List.mem_toFinset.mp hx2)
  rw [← Finset.card_univ, ← hun, Finset.card_union_of_disjoint hBM, hBcard, hMcard]

/-- Permute the 4 branch vertices of a `K4Subdiv`. -/
def k4Subdiv_perm {V : Type} [Fintype V] {H : SimpleGraph V}
    (S : K4Subdiv V H) (σ : Equiv.Perm (Fin 4)) : K4Subdiv V H := by
  -- For each e : Fin 6 with endpoints (a, b) = k4Pair e, find the unique e' with
  -- {σ a, σ b} = {(k4Pair e').1, (k4Pair e').2}
  let findEdge (a b : Fin 4) : Fin 6 :=
    if a = 0 ∧ b = 1 ∨ a = 1 ∧ b = 0 then 0
    else if a = 0 ∧ b = 2 ∨ a = 2 ∧ b = 0 then 1
    else if a = 0 ∧ b = 3 ∨ a = 3 ∧ b = 0 then 2
    else if a = 1 ∧ b = 2 ∨ a = 2 ∧ b = 1 then 3
    else if a = 1 ∧ b = 3 ∨ a = 3 ∧ b = 1 then 4
    else 5
  have hfind_pair : ∀ (a b : Fin 4), a ≠ b →
      (k4Pair (findEdge a b) = (a, b) ∨ k4Pair (findEdge a b) = (b, a)) := by
    intro a b hab; fin_cases a <;> fin_cases b <;> first | exact (hab rfl).elim | decide
  have hfind_inj : ∀ e₁ e₂ : Fin 6,
      findEdge (σ (k4Pair e₁).1) (σ (k4Pair e₁).2) =
      findEdge (σ (k4Pair e₂).1) (σ (k4Pair e₂).2) → e₁ = e₂ := by
    intro e₁ e₂ h
    have h1 := hfind_pair (σ (k4Pair e₁).1) (σ (k4Pair e₁).2) (σ.injective.ne (k4Pair_ne e₁))
    have h2 := hfind_pair (σ (k4Pair e₂).1) (σ (k4Pair e₂).2) (σ.injective.ne (k4Pair_ne e₂))
    rw [h] at h1
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · have hp := h1.symm.trans h2
      have ha := σ.injective (Prod.mk.inj hp).1
      have hb := σ.injective (Prod.mk.inj hp).2
      fin_cases e₁ <;> fin_cases e₂ <;> simp_all [k4Pair]
    · have hp := h1.symm.trans h2
      have ha := σ.injective (Prod.mk.inj hp).1
      have hb := σ.injective (Prod.mk.inj hp).2
      fin_cases e₁ <;> fin_cases e₂ <;> simp_all [k4Pair]
    · have hp := h1.symm.trans h2
      have ha := σ.injective (Prod.mk.inj hp).1
      have hb := σ.injective (Prod.mk.inj hp).2
      fin_cases e₁ <;> fin_cases e₂ <;> simp_all [k4Pair]
    · have hp := h1.symm.trans h2
      have ha := σ.injective (Prod.mk.inj hp).1
      have hb := σ.injective (Prod.mk.inj hp).2
      fin_cases e₁ <;> fin_cases e₂ <;> simp_all [k4Pair]
  let f : Fin 6 → Fin 6 := fun e => findEdge (σ (k4Pair e).1) (σ (k4Pair e).2)
  have hf_bij : Function.Bijective f := (Finite.injective_iff_bijective).mp hfind_inj
  let mid' : Fin 6 → List V := fun e =>
    if k4Pair (f e) = (σ (k4Pair e).1, σ (k4Pair e).2) then S.mid (f e) else (S.mid (f e)).reverse
  refine
    { br := fun k => S.br (σ k)
      br_inj := S.br_inj.comp σ.injective
      mid := mid'
      mid_nodup := fun e => by
        dsimp [mid']
        split_ifs
        · exact S.mid_nodup (f e)
        · exact List.nodup_reverse.mpr (S.mid_nodup (f e))
      mid_disj_br := fun e k => by
        dsimp [mid']
        split_ifs
        · exact S.mid_disj_br (f e) (σ k)
        · rw [List.mem_reverse]; exact S.mid_disj_br (f e) (σ k)
      mid_disj_mid := fun e₁ e₂ hne x hx => by
        have hfe : f e₁ ≠ f e₂ := fun h => hne (hfind_inj e₁ e₂ h)
        dsimp [mid'] at hx ⊢
        have hx' : x ∈ S.mid (f e₁) := by
          split_ifs at hx
          · exact hx
          · exact List.mem_reverse.mp hx
        split_ifs
        · exact S.mid_disj_mid (f e₁) (f e₂) hfe x hx'
        · rw [List.mem_reverse]; exact S.mid_disj_mid (f e₁) (f e₂) hfe x hx'
      cover := fun v => by
        rcases S.cover v with ⟨k, rfl⟩ | ⟨e₀, he₀⟩
        · exact Or.inl ⟨σ.symm k, by simp⟩
        · obtain ⟨e, rfl⟩ := hf_bij.2 e₀
          right; refine ⟨e, ?_⟩
          dsimp [mid']
          split_ifs
          · exact he₀
          · exact List.mem_reverse.mpr he₀
      adj_iff := fun a b => by
        rw [S.adj_iff]
        constructor
        · rintro ⟨e₀, hch⟩
          obtain ⟨e, rfl⟩ := hf_bij.2 e₀
          refine ⟨e, ?_⟩
          dsimp [mid']
          have hp := hfind_pair (σ (k4Pair e).1) (σ (k4Pair e).2) (σ.injective.ne (k4Pair_ne e))
          split_ifs with hdir
          · have h1 : (k4Pair (f e)).1 = σ (k4Pair e).1 := (Prod.mk.inj hdir).1
            have h2 : (k4Pair (f e)).2 = σ (k4Pair e).2 := (Prod.mk.inj hdir).2
            rwa [h1, h2] at hch
          · have hrev : k4Pair (f e) = (σ (k4Pair e).2, σ (k4Pair e).1) :=
              hp.resolve_left hdir
            have h1 : (k4Pair (f e)).1 = σ (k4Pair e).2 := (Prod.mk.inj hrev).1
            have h2 : (k4Pair (f e)).2 = σ (k4Pair e).1 := (Prod.mk.inj hrev).2
            rw [h1, h2] at hch
            have hcr := chainAdj_reverse hch
            simpa [List.reverse_cons, List.reverse_append] using hcr
        · rintro ⟨e, hch⟩
          refine ⟨f e, ?_⟩
          dsimp [mid'] at hch
          have hp := hfind_pair (σ (k4Pair e).1) (σ (k4Pair e).2) (σ.injective.ne (k4Pair_ne e))
          split_ifs at hch with hdir
          · have h1 : (k4Pair (f e)).1 = σ (k4Pair e).1 := (Prod.mk.inj hdir).1
            have h2 : (k4Pair (f e)).2 = σ (k4Pair e).2 := (Prod.mk.inj hdir).2
            rwa [h1, h2]
          · have hrev : k4Pair (f e) = (σ (k4Pair e).2, σ (k4Pair e).1) :=
              hp.resolve_left hdir
            have h1 : (k4Pair (f e)).1 = σ (k4Pair e).2 := (Prod.mk.inj hrev).1
            have h2 : (k4Pair (f e)).2 = σ (k4Pair e).1 := (Prod.mk.inj hrev).2
            rw [h1, h2]
            have hcr := chainAdj_reverse hch
            simpa [List.reverse_cons, List.reverse_append] using hcr }

lemma k4Subdiv_perm_mid_length {V : Type} [Fintype V] {H : SimpleGraph V}
    (S : K4Subdiv V H) (σ : Equiv.Perm (Fin 4)) (e : Fin 6)
    (e' : Fin 6) (he' : k4Pair e' = (σ (k4Pair e).1, σ (k4Pair e).2) ∨
      k4Pair e' = (σ (k4Pair e).2, σ (k4Pair e).1)) :
    ((k4Subdiv_perm S σ).mid e).length = (S.mid e').length := by
  dsimp [k4Subdiv_perm]
  have hfe : (if σ (k4Pair e).1 = 0 ∧ σ (k4Pair e).2 = 1 ∨ σ (k4Pair e).1 = 1 ∧ σ (k4Pair e).2 = 0 then (0 : Fin 6)
    else if σ (k4Pair e).1 = 0 ∧ σ (k4Pair e).2 = 2 ∨ σ (k4Pair e).1 = 2 ∧ σ (k4Pair e).2 = 0 then 1
    else if σ (k4Pair e).1 = 0 ∧ σ (k4Pair e).2 = 3 ∨ σ (k4Pair e).1 = 3 ∧ σ (k4Pair e).2 = 0 then 2
    else if σ (k4Pair e).1 = 1 ∧ σ (k4Pair e).2 = 2 ∨ σ (k4Pair e).1 = 2 ∧ σ (k4Pair e).2 = 1 then 3
    else if σ (k4Pair e).1 = 1 ∧ σ (k4Pair e).2 = 3 ∨ σ (k4Pair e).1 = 3 ∧ σ (k4Pair e).2 = 1 then 4
    else 5) = e' := by
    have hne := σ.injective.ne (k4Pair_ne e)
    generalize σ (k4Pair e).1 = a at hne he' ⊢
    generalize σ (k4Pair e).2 = b at hne he' ⊢
    fin_cases e' <;> fin_cases a <;> fin_cases b <;> simp_all [k4Pair]
  simp only [hfe]
  split_ifs <;> simp

lemma hasCopy_of_k4Subdiv_lists {V W : Type} [Fintype V] {H : SimpleGraph V}
    (S : K4Subdiv V H) (G : SimpleGraph W)
    (brW : Fin 4 → W) (hbr_inj : Function.Injective brW)
    (midW : Fin 6 → List W)
    (hlen : ∀ e, (midW e).length = (S.mid e).length)
    (hnodup : ∀ e, (midW e).Nodup)
    (hdisj_br : ∀ e k, brW k ∉ midW e)
    (hdisj_mid : ∀ e₁ e₂, e₁ ≠ e₂ → ∀ x ∈ midW e₁, x ∉ midW e₂)
    (hchain : ∀ e (i : ℕ) (h1 : i < (brW (k4Pair e).1 :: midW e ++ [brW (k4Pair e).2]).length)
      (h2 : i + 1 < (brW (k4Pair e).1 :: midW e ++ [brW (k4Pair e).2]).length),
      G.Adj ((brW (k4Pair e).1 :: midW e ++ [brW (k4Pair e).2])[i]'h1)
            ((brW (k4Pair e).1 :: midW e ++ [brW (k4Pair e).2])[i + 1]'h2)) :
    HasCopy H G := by
  classical
  -- Map each v ∈ V to W via its unique location in br or mid e
  let f : V → W := fun v =>
    if h1 : ∃ k, S.br k = v then brW (Classical.choose h1)
    else
      have h2 : ∃ e, v ∈ S.mid e := (S.cover v).resolve_left h1
      let e := Classical.choose h2
      have hmem : v ∈ S.mid e := Classical.choose_spec h2
      let idx := (S.mid e).idxOf v
      have hlt : idx < (midW e).length := by rw [hlen e]; exact List.idxOf_lt_length_of_mem hmem
      (midW e)[idx]'hlt
  have hf_br : ∀ k, f (S.br k) = brW k := by
    intro k
    have hex : ∃ k', S.br k' = S.br k := ⟨k, rfl⟩
    simp only [f, hex, dite_true]
    rw [S.br_inj (Classical.choose_spec hex)]
  have hf_mid : ∀ e (i : ℕ) (hi : i < (S.mid e).length),
      f ((S.mid e)[i]'hi) = (midW e)[i]'(by rw [hlen e]; exact hi) := by
    intro e i hi
    have hmem : (S.mid e)[i]'hi ∈ S.mid e := List.getElem_mem hi
    have hnotbr : ¬ ∃ k, S.br k = (S.mid e)[i]'hi := by
      rintro ⟨k, hk⟩
      exact S.mid_disj_br e k (hk ▸ hmem)
    simp only [f, hnotbr, dite_false]
    have h2 : ∃ e', (S.mid e)[i]'hi ∈ S.mid e' := ⟨e, hmem⟩
    have heq_e : Classical.choose h2 = e := by
      by_contra hne
      exact S.mid_disj_mid _ e hne _ (Classical.choose_spec h2) hmem
    have hidx : (S.mid e).idxOf ((S.mid e)[i]'hi) = i :=
      ((S.mid_nodup e).getElem_inj_iff (i := (S.mid e).idxOf ((S.mid e)[i]'hi)) (j := i)).mp
        (List.getElem_idxOf (List.idxOf_lt_length_of_mem hmem))
    have hsubst : ∀ (e' : Fin 6) (he' : e' = e) (hm' : (S.mid e)[i]'hi ∈ S.mid e'),
        (midW e')[(S.mid e').idxOf ((S.mid e)[i]'hi)]'(by rw [hlen e']; exact List.idxOf_lt_length_of_mem hm') =
        (midW e)[i]'(by rw [hlen e]; exact hi) := by
      rintro _ rfl _; simp [hidx]
    exact hsubst (Classical.choose h2) heq_e (Classical.choose_spec h2)
  have hf_chain : ∀ e (i : ℕ) (hi : i < (S.br (k4Pair e).1 :: S.mid e ++ [S.br (k4Pair e).2]).length),
      f ((S.br (k4Pair e).1 :: S.mid e ++ [S.br (k4Pair e).2])[i]'hi) =
      (brW (k4Pair e).1 :: midW e ++ [brW (k4Pair e).2])[i]'(by simp [hlen e] at hi ⊢; exact hi) := by
    intro e i hi
    cases i with
    | zero => simpa using hf_br (k4Pair e).1
    | succ i =>
      by_cases hilt : i < (S.mid e).length
      · have h1 : (S.br (k4Pair e).1 :: S.mid e ++ [S.br (k4Pair e).2])[i + 1]'hi = (S.mid e)[i]'hilt := by
          simp [List.getElem_append_left hilt]
        have h2 : (brW (k4Pair e).1 :: midW e ++ [brW (k4Pair e).2])[i + 1]'(by simp [hlen e] at hi ⊢; exact hi) =
            (midW e)[i]'(by rw [hlen e]; exact hilt) := by
          simp [List.getElem_append_left (by rw [hlen e]; exact hilt : i < (midW e).length)]
        rw [h1, h2, hf_mid e i hilt]
      · have hieq : i = (S.mid e).length := by simp at hi; omega
        subst hieq
        have h1 : (S.br (k4Pair e).1 :: S.mid e ++ [S.br (k4Pair e).2])[(S.mid e).length + 1]'hi =
            S.br (k4Pair e).2 := by
          simp [List.getElem_append_right (le_refl _)]
        have h2 : (brW (k4Pair e).1 :: midW e ++ [brW (k4Pair e).2])[(S.mid e).length + 1]'(by simp [hlen e]) =
            brW (k4Pair e).2 := by
          simp [hlen e]
        rw [h1, h2, hf_br (k4Pair e).2]
  refine ⟨f, ?_, ?_⟩
  · intro a b hab
    rcases S.cover a with ⟨ka, rfl⟩ | ⟨ea, ha⟩ <;> rcases S.cover b with ⟨kb, rfl⟩ | ⟨eb, hb⟩
    · rw [hf_br ka, hf_br kb] at hab
      rw [hbr_inj hab]
    · obtain ⟨ib, hib, rfl⟩ := List.getElem_of_mem hb
      rw [hf_br ka, hf_mid eb ib hib] at hab
      exact (hdisj_br eb ka (hab ▸ List.getElem_mem _)).elim
    · obtain ⟨ia, hia, rfl⟩ := List.getElem_of_mem ha
      rw [hf_mid ea ia hia, hf_br kb] at hab
      exact (hdisj_br ea kb (hab.symm ▸ List.getElem_mem _)).elim
    · obtain ⟨ia, hia, rfl⟩ := List.getElem_of_mem ha
      obtain ⟨ib, hib, rfl⟩ := List.getElem_of_mem hb
      rw [hf_mid ea ia hia, hf_mid eb ib hib] at hab
      have hea : ea = eb := by
        by_contra hne
        have hmem_a : (midW ea)[ia]'(by rw [hlen ea]; exact hia) ∈ midW ea := List.getElem_mem _
        have hmem_b : (midW eb)[ib]'(by rw [hlen eb]; exact hib) ∈ midW eb := List.getElem_mem _
        exact hdisj_mid ea eb hne _ hmem_a (hab ▸ hmem_b)
      subst hea
      have hiaib : ia = ib := (List.Nodup.getElem_inj_iff (hnodup ea)).mp hab
      subst hiaib; rfl
  · intro a b hab
    obtain ⟨e, i, h1, h2, hor⟩ := (S.adj_iff a b).mp hab
    have hadj := hchain e i (by simp [hlen e] at h1 ⊢; exact h1) (by simp [hlen e] at h2 ⊢; exact h2)
    rw [← hf_chain e i h1, ← hf_chain e (i + 1) h2] at hadj
    rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hadj
    · exact hadj.symm

/-! #### Triangle Elimination (`G_+` and `G_-`, Properties (a) and (b)) -/

/-- Number of common neighbors of `u` and `v` in `G`. -/
def commonDeg {W : Type} [Fintype W] (G : SimpleGraph W) [DecidableRel G.Adj] (u v : W) : ℕ :=
  (Finset.univ.filter fun z : W => G.Adj u z ∧ G.Adj v z).card

/-- Number of unordered triangles of `G` (represented as 3-cliques) not completely contained in `Gplus`. -/
noncomputable def badTriangles {W : Type} [Fintype W] (G Gplus : SimpleGraph W) : Finset (Finset W) := by
  classical
  exact (cliques G 3).filter fun T => ¬ Gplus.IsNClique 3 T

open scoped Classical in
lemma elim_triangles {W : Type} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj] (C₀ : ℕ) :
    ∃ Gp : SimpleGraph W, Gp ≤ G ∧
      (∀ u v, Gp.Adj u v → C₀ ≤ (Finset.univ.filter fun z : W => Gp.Adj u z ∧ Gp.Adj v z).card) ∧
      (∀ B : SimpleGraph W, B ≤ G \ Gp → (∃ u v, B.Adj u v) →
        ∃ u v, B.Adj u v ∧
          (Finset.univ.filter fun z : W => (B ⊔ Gp).Adj u z ∧ (B ⊔ Gp).Adj v z).card ≤ C₀) ∧
      (badTriangles G Gp).card ≤ C₀ * (cliques G 2).card := by
  classical
  suffices ∀ (E : ℕ) (Gp : SimpleGraph W),
      Gp ≤ G → (cliques Gp 2).card = E →
      (∀ B : SimpleGraph W, B ≤ G \ Gp → (∃ u v, B.Adj u v) →
        ∃ u v, B.Adj u v ∧
          (Finset.univ.filter fun z : W => (B ⊔ Gp).Adj u z ∧ (B ⊔ Gp).Adj v z).card ≤ C₀) →
      (badTriangles G Gp).card ≤ C₀ * ((cliques G 2).card - (cliques Gp 2).card) →
      ∃ Gp' : SimpleGraph W, Gp' ≤ G ∧
        (∀ u v, Gp'.Adj u v → C₀ ≤ (Finset.univ.filter fun z : W => Gp'.Adj u z ∧ Gp'.Adj v z).card) ∧
        (∀ B : SimpleGraph W, B ≤ G \ Gp' → (∃ u v, B.Adj u v) →
          ∃ u v, B.Adj u v ∧
            (Finset.univ.filter fun z : W => (B ⊔ Gp').Adj u z ∧ (B ⊔ Gp').Adj v z).card ≤ C₀) ∧
        (badTriangles G Gp').card ≤ C₀ * (cliques G 2).card by
    refine this (cliques G 2).card G le_rfl rfl ?_ ?_
    · intro B hB ⟨u, v, huv⟩
      have := hB huv
      simp at this
    · have hemp : badTriangles G G = ∅ := by
        ext T
        simp [badTriangles, cliques]
      rw [hemp]; simp
  intro E
  induction E using Nat.strong_induction_on with
  | h E ih =>
    intro Gp hle hE hpropB hbad
    by_cases hgood : ∀ u v, Gp.Adj u v →
        C₀ ≤ (Finset.univ.filter fun z : W => Gp.Adj u z ∧ Gp.Adj v z).card
    · refine ⟨Gp, hle, hgood, hpropB, hbad.trans (Nat.mul_le_mul_left C₀ (Nat.sub_le _ _))⟩
    · push Not at hgood
      obtain ⟨u₀, v₀, huv₀, hlt₀⟩ := hgood
      let eGraph : SimpleGraph W := SimpleGraph.fromEdgeSet {s(u₀, v₀)}
      let Gp' : SimpleGraph W := Gp \ eGraph
      have hGp'_le : Gp' ≤ Gp := sdiff_le
      have hGp'_le_G : Gp' ≤ G := hGp'_le.trans hle
      have huv₀_ne : u₀ ≠ v₀ := Gp.ne_of_adj huv₀
      have hGp'_adj : ∀ x y, Gp'.Adj x y ↔ Gp.Adj x y ∧ s(x, y) ≠ s(u₀, v₀) := by
        intro x y
        simp only [Gp', eGraph, SimpleGraph.sdiff_adj, SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff]
        constructor
        · rintro ⟨h1, h2⟩
          exact ⟨h1, fun hs => h2 ⟨hs, Gp.ne_of_adj h1⟩⟩
        · rintro ⟨h1, h2⟩
          exact ⟨h1, fun h => h2 h.1⟩
      have hcl_sub : cliques Gp' 2 = (cliques Gp 2).erase {u₀, v₀} := by
        ext T
        simp only [cliques, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
        constructor
        · intro hT
          refine ⟨?_, hT.mono hGp'_le⟩
          rintro rfl
          have := hT.isClique (Finset.mem_insert_self _ _)
            (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) huv₀_ne
          exact ((hGp'_adj u₀ v₀).mp this).2 rfl
        · rintro ⟨hne, hT⟩
          refine ⟨?_, hT.card_eq⟩
          intro x hx y hy hxy
          refine (hGp'_adj x y).mpr ⟨hT.isClique hx hy hxy, ?_⟩
          intro hs
          apply hne
          have hpair : ({x, y} : Finset W) = {u₀, v₀} := by
            rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · rfl
            · exact Finset.pair_comm _ _
          exact (Finset.eq_of_subset_of_card_le
            (fun z hz => by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl <;> assumption)
            (by rw [hT.card_eq, Finset.card_pair hxy])).symm.trans hpair
      have huv₀_mem : ({u₀, v₀} : Finset W) ∈ cliques Gp 2 := by
        simp only [cliques, Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.isNClique_iff]
        refine ⟨?_, Finset.card_pair huv₀_ne⟩
        intro x hx y hy hxy
        simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · exact (hxy rfl).elim
        · exact huv₀
        · exact huv₀.symm
        · exact (hxy rfl).elim
      have hcard_lt : (cliques Gp' 2).card < E := by
        rw [hcl_sub, Finset.card_erase_of_mem huv₀_mem, hE]
        have := Finset.card_pos.mpr ⟨_, huv₀_mem⟩
        omega
      have hcard_eq : (cliques Gp' 2).card + 1 = (cliques Gp 2).card := by
        rw [hcl_sub, Finset.card_erase_of_mem huv₀_mem]
        have := Finset.card_pos.mpr ⟨_, huv₀_mem⟩
        omega
      have hcl_le_G : (cliques Gp 2).card ≤ (cliques G 2).card := by
        apply Finset.card_le_card
        intro T hT
        simp only [cliques, Finset.mem_filter, Finset.mem_univ, true_and] at hT ⊢
        exact hT.mono hle
      have hpropB' : ∀ B : SimpleGraph W, B ≤ G \ Gp' → (∃ u v, B.Adj u v) →
          ∃ u v, B.Adj u v ∧
            (Finset.univ.filter fun z : W => (B ⊔ Gp').Adj u z ∧ (B ⊔ Gp').Adj v z).card ≤ C₀ := by
        intro B hB hBne
        let B' : SimpleGraph W := B \ eGraph
        have hB'_le : B' ≤ G \ Gp := by
          intro x y hxy
          have h1 : B.Adj x y ∧ ¬ eGraph.Adj x y := hxy
          have h2 : G.Adj x y ∧ ¬ Gp'.Adj x y := hB h1.1
          refine ⟨h2.1, fun hgp => h2.2 ((hGp'_adj x y).mpr ⟨hgp, fun hs => h1.2 ⟨hs, G.ne_of_adj h2.1⟩⟩)⟩
        by_cases hB'ne : ∃ u v, B'.Adj u v
        · obtain ⟨u, v, huv, hcnt⟩ := hpropB B' hB'_le hB'ne
          have hsup_le : B ⊔ Gp' ≤ B' ⊔ Gp := by
            intro x y hxy
            rcases hxy with hbx | hgpx
            · by_cases he : eGraph.Adj x y
              · right
                rcases Sym2.eq_iff.mp he.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact huv₀
                · exact huv₀.symm
              · exact Or.inl ⟨hbx, he⟩
            · exact Or.inr (hGp'_le hgpx)
          refine ⟨u, v, huv.1, le_trans ?_ hcnt⟩
          apply Finset.card_le_card
          intro z hz
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
          exact ⟨hsup_le hz.1, hsup_le hz.2⟩
        · -- Every edge of B is in eGraph, so B = eGraph and B ⊔ Gp' = Gp
          obtain ⟨u, v, huv⟩ := hBne
          have he : eGraph.Adj u v := by
            by_contra hnot
            exact hB'ne ⟨u, v, huv, hnot⟩
          have hB_le_Gp : B ≤ Gp := by
            intro x y hxy
            have hxe : eGraph.Adj x y := by
              by_contra hnot; exact hB'ne ⟨x, y, hxy, hnot⟩
            rcases Sym2.eq_iff.mp hxe.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact huv₀
            · exact huv₀.symm
          have hsup_le : B ⊔ Gp' ≤ Gp := sup_le hB_le_Gp hGp'_le
          have hcnt_uv : (Finset.univ.filter fun z : W => Gp.Adj u z ∧ Gp.Adj v z).card ≤ C₀ := by
            rcases Sym2.eq_iff.mp he.1 with ⟨hu, hv⟩ | ⟨hu, hv⟩
            · rw [hu, hv]; omega
            · rw [hu, hv]
              have : (Finset.univ.filter fun z : W => Gp.Adj v₀ z ∧ Gp.Adj u₀ z) =
                  (Finset.univ.filter fun z : W => Gp.Adj u₀ z ∧ Gp.Adj v₀ z) := by
                ext z; simp [and_comm]
              rw [this]; omega
          refine ⟨u, v, huv, le_trans ?_ hcnt_uv⟩
          apply Finset.card_le_card
          intro z hz
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
          exact ⟨hsup_le hz.1, hsup_le hz.2⟩
      have hbad' : (badTriangles G Gp').card ≤ C₀ * ((cliques G 2).card - (cliques Gp' 2).card) := by
        let newBad := (Finset.univ.filter fun z : W => Gp.Adj u₀ z ∧ Gp.Adj v₀ z).image
          fun z => ({u₀, v₀, z} : Finset W)
        have hsub : badTriangles G Gp' ⊆ badTriangles G Gp ∪ newBad := by
          intro T hT
          simp only [badTriangles, Finset.mem_filter] at hT
          by_cases hTgp : Gp.IsNClique 3 T
          · refine Finset.mem_union_right _ ?_
            -- T is a 3-clique in Gp but not in Gp', so {u₀, v₀} ⊆ T
            have hnotcl : ¬ Gp'.IsClique (T : Set W) := fun h => hT.2 ⟨h, hTgp.card_eq⟩
            simp only [SimpleGraph.IsClique, Set.Pairwise] at hnotcl
            push Not at hnotcl
            obtain ⟨x, hx, y, hy, hxy, hnotadj⟩ := hnotcl
            have hgp_xy : Gp.Adj x y := hTgp.isClique hx hy hxy
            have hseq : s(x, y) = s(u₀, v₀) := by
              by_contra hne
              exact hnotadj ((hGp'_adj x y).mpr ⟨hgp_xy, hne⟩)
            have huT : u₀ ∈ T := by
              rcases Sym2.eq_iff.mp hseq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
            have hvT : v₀ ∈ T := by
              rcases Sym2.eq_iff.mp hseq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
            have hrem : (T \ {u₀, v₀}).card = 1 := by
              have hsub2 : ({u₀, v₀} : Finset W) ⊆ T := by
                intro a ha; simp only [Finset.mem_insert, Finset.mem_singleton] at ha
                rcases ha with rfl | rfl <;> assumption
              have := Finset.card_sdiff_add_card_eq_card hsub2
              rw [hTgp.card_eq, Finset.card_pair huv₀_ne] at this
              omega
            obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hrem
            have hzmem : z ∈ T \ {u₀, v₀} := hz ▸ Finset.mem_singleton_self z
            have hzT : z ∈ T := (Finset.mem_sdiff.mp hzmem).1
            have hzneu : z ≠ u₀ := fun h => (Finset.mem_sdiff.mp hzmem).2 (by simp [h])
            have hznev : z ≠ v₀ := fun h => (Finset.mem_sdiff.mp hzmem).2 (by simp [h])
            refine Finset.mem_image.mpr ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              hTgp.isClique huT hzT hzneu.symm, hTgp.isClique hvT hzT hznev.symm⟩, ?_⟩
            ext a
            simp only [Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro (rfl | rfl | rfl) <;> assumption
            · intro haT
              by_cases hau : a = u₀
              · exact Or.inl hau
              · by_cases hav : a = v₀
                · exact Or.inr (Or.inl hav)
                · have : a ∈ ({z} : Finset W) := hz ▸ Finset.mem_sdiff.mpr ⟨haT, by simp [hau, hav]⟩
                  exact Or.inr (Or.inr (Finset.mem_singleton.mp this))
          · exact Finset.mem_union_left _ (by simp only [badTriangles, Finset.mem_filter]; exact ⟨hT.1, hTgp⟩)
        have hnew_le : newBad.card ≤ C₀ := Finset.card_image_le.trans (by omega)
        have hcard_un : (badTriangles G Gp').card ≤ (badTriangles G Gp).card + newBad.card :=
          (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        have hdiff : (cliques G 2).card - (cliques Gp' 2).card =
            ((cliques G 2).card - (cliques Gp 2).card) + 1 := by omega
        rw [hdiff, mul_add, mul_one]
        omega
      exact ih (cliques Gp' 2).card hcard_lt Gp' hGp'_le_G rfl
        (fun B hB hne => by
          obtain ⟨u, v, huv, hc⟩ := hpropB' B hB hne
          exact ⟨u, v, huv, by convert hc⟩) hbad'

/-! #### Extending a `G_+` Edge to a Path Avoiding a Forbidden Set -/

lemma find_subdiv_list {W : Type} [Fintype W] [DecidableEq W]
    (Gp : SimpleGraph W) [DecidableRel Gp.Adj] (C₀ : ℕ)
    (hGp : ∀ u v, Gp.Adj u v → C₀ ≤ (Finset.univ.filter fun z : W => Gp.Adj u z ∧ Gp.Adj v z).card)
    (x y : W) (hxy : Gp.Adj x y) (Forbid : Finset W) (ℓ : ℕ)
    (hC₀ : Forbid.card + ℓ + 2 ≤ C₀) :
    ∃ L : List W, L.length = ℓ ∧ L.Nodup ∧
      (∀ z ∈ L, z ∉ Forbid ∧ z ≠ x ∧ z ≠ y) ∧
      (∀ (i : ℕ) (h1 : i < (x :: L ++ [y]).length) (h2 : i + 1 < (x :: L ++ [y]).length),
        Gp.Adj ((x :: L ++ [y])[i]'h1) ((x :: L ++ [y])[i + 1]'h2)) := by
  -- Build a list R of length ℓ inside N_+(y) \ (Forbid ∪ {x, y}) with chain adjacency from x
  suffices ∀ t ≤ ℓ, ∃ R : List W, R.length = t ∧ R.Nodup ∧
      (∀ z ∈ R, z ∉ Forbid ∧ z ≠ x ∧ z ≠ y ∧ Gp.Adj z y) ∧
      (∀ (i : ℕ) (h1 : i < (x :: R).length) (h2 : i + 1 < (x :: R).length),
        Gp.Adj ((x :: R)[i]'h1) ((x :: R)[i + 1]'h2)) by
    obtain ⟨R, hRlen, hRnodup, hRprop, hRchain⟩ := this ℓ le_rfl
    refine ⟨R, hRlen, hRnodup, fun z hz => ⟨(hRprop z hz).1, (hRprop z hz).2.1, (hRprop z hz).2.2.1⟩, ?_⟩
    intro i h1 h2
    by_cases hilt : i + 1 < (x :: R).length
    · have hlt_i : i < (x :: R).length := by omega
      have hA : ((x :: R) ++ [y])[i]'(by simpa using h1) = (x :: R)[i]'hlt_i :=
        List.getElem_append_left hlt_i
      have hB : ((x :: R) ++ [y])[i + 1]'(by simpa using h2) = (x :: R)[i + 1]'hilt :=
        List.getElem_append_left hilt
      have ha : (x :: R ++ [y])[i]'h1 = (x :: R)[i]'hlt_i := by simpa [List.cons_append] using hA
      have hb : (x :: R ++ [y])[i + 1]'h2 = (x :: R)[i + 1]'hilt := by simpa [List.cons_append] using hB
      rw [ha, hb]
      exact hRchain i hlt_i hilt
    · have hieq : i = R.length := by simp at h2 hilt; omega
      have hb : (x :: R ++ [y])[i + 1]'h2 = y := by
        subst hieq; simp
      rw [hb]
      by_cases hR0 : R.length = 0
      · have hRnil : R = [] := List.eq_nil_of_length_eq_zero hR0
        have hi0 : i = 0 := by omega
        subst hRnil hi0
        simpa using hxy
      · have hlt_i : i < (x :: R).length := by simp [hieq]
        have hA : ((x :: R) ++ [y])[i]'(by simpa using h1) = (x :: R)[i]'hlt_i :=
          List.getElem_append_left hlt_i
        have ha : (x :: R ++ [y])[i]'h1 = (x :: R)[i]'hlt_i := by simpa [List.cons_append] using hA
        have hlast_eq : (x :: R)[i]'hlt_i = R[R.length - 1]'(by omega) := by
          have : i = (R.length - 1) + 1 := by omega
          simp [this]
        rw [ha, hlast_eq]
        exact (hRprop _ (List.getElem_mem (by omega))).2.2.2
  intro t
  induction t with
  | zero =>
    intro _
    refine ⟨[], rfl, List.nodup_nil, fun z hz => (List.not_mem_nil hz).elim, ?_⟩
    intro i h1 h2; simp at h2
  | succ t iht =>
    intro ht
    obtain ⟨R, hRlen, hRnodup, hRprop, hRchain⟩ := iht (by omega)
    let last : W := (x :: R)[t]'(by simp [hRlen])
    have hlast_adj : Gp.Adj last y := by
      cases t with
      | zero => simpa [last] using hxy
      | succ t' =>
        have hmem : last ∈ R := by
          have hlt : t' < R.length := by omega
          have : last = R[t']'hlt := rfl
          rw [this]; exact List.getElem_mem hlt
        exact (hRprop last hmem).2.2.2
    let avoid : Finset W := Forbid ∪ {x, y} ∪ R.toFinset
    have havoid_le : avoid.card ≤ Forbid.card + 2 + t := by
      calc avoid.card
          ≤ (Forbid ∪ {x, y}).card + R.toFinset.card := Finset.card_union_le _ _
        _ ≤ (Forbid.card + ({x, y} : Finset W).card) + R.length :=
            Nat.add_le_add (Finset.card_union_le _ _) (List.toFinset_card_le R)
        _ ≤ Forbid.card + 2 + t := by
            have := Finset.card_insert_le x {y}
            simp at this; omega
    let cand := Finset.univ.filter fun z : W => Gp.Adj last z ∧ Gp.Adj y z
    have hcand : C₀ ≤ cand.card := hGp last y hlast_adj
    have hrem : (cand \ avoid).Nonempty := by
      apply Finset.card_pos.mp
      have := Finset.card_sdiff_add_card_inter cand avoid
      have hinter : (cand ∩ avoid).card ≤ avoid.card := Finset.card_le_card Finset.inter_subset_right
      omega
    obtain ⟨z, hz⟩ := hrem
    have hzcand := Finset.mem_filter.mp (Finset.mem_sdiff.mp hz).1
    have hznot := (Finset.mem_sdiff.mp hz).2
    have hznF : z ∉ Forbid := fun h => hznot (Finset.mem_union_left _ (Finset.mem_union_left _ h))
    have hznx : z ≠ x := fun h => hznot (Finset.mem_union_left _ (Finset.mem_union_right _ (by simp [h])))
    have hzny : z ≠ y := fun h => hznot (Finset.mem_union_left _ (Finset.mem_union_right _ (by simp [h])))
    have hznR : z ∉ R := fun h => hznot (Finset.mem_union_right _ (List.mem_toFinset.mpr h))
    refine ⟨R ++ [z], by simp [hRlen], ?_, ?_, ?_⟩
    · exact List.nodup_append.mpr ⟨hRnodup, List.nodup_singleton z, fun a ha b hb hEq => by
        simp only [List.mem_singleton] at hb; subst hb; subst hEq; exact hznR ha⟩
    · intro w hw
      rcases List.mem_append.mp hw with hwR | hwz
      · exact hRprop w hwR
      · simp only [List.mem_singleton] at hwz; subst hwz
        exact ⟨hznF, hznx, hzny, hzcand.2.2.symm⟩
    · intro i h1 h2
      by_cases hilt : i + 1 < (x :: R).length
      · have hlt_i : i < (x :: R).length := by omega
        have hA : ((x :: R) ++ [z])[i]'(by simpa using h1) = (x :: R)[i]'hlt_i :=
          List.getElem_append_left hlt_i
        have hB : ((x :: R) ++ [z])[i + 1]'(by simpa using h2) = (x :: R)[i + 1]'hilt :=
          List.getElem_append_left hilt
        have ha : (x :: (R ++ [z]))[i]'h1 = (x :: R)[i]'hlt_i := by simpa [List.cons_append] using hA
        have hb : (x :: (R ++ [z]))[i + 1]'h2 = (x :: R)[i + 1]'hilt := by simpa [List.cons_append] using hB
        rw [ha, hb]
        exact hRchain i hlt_i hilt
      · have hieq : i = t := by simp [hRlen] at h2 hilt; omega
        have ha : (x :: (R ++ [z]))[i]'h1 = last := by
          have hlt_i : i < (x :: R).length := by simp [hRlen, hieq]
          have hA : ((x :: R) ++ [z])[i]'(by simpa using h1) = (x :: R)[i]'hlt_i :=
            List.getElem_append_left hlt_i
          have h1' : (x :: (R ++ [z]))[i]'h1 = (x :: R)[i]'hlt_i := by simpa [List.cons_append] using hA
          rw [h1']
          dsimp [last]
          congr 1
        have hb : (x :: (R ++ [z]))[i + 1]'h2 = z := by
          simp [hieq, hRlen]
        rw [ha, hb]
        exact hzcand.2.1

/-- Given a `K_4`-subdivision `S` and a skeleton `(brW, base)` in `G` where every chain whose length
needs to grow has its first edge in `G_+`, greedily extend every chain to match `S`. -/
lemma hasCopy_of_k4Subdiv_skeleton {V W : Type} [Fintype V] [Fintype W] [DecidableEq W]
    {H : SimpleGraph V} (S : K4Subdiv V H)
    (G Gp : SimpleGraph W) [DecidableRel Gp.Adj] (hGp_le : Gp ≤ G) (C₀ : ℕ)
    (hGp : ∀ u v, Gp.Adj u v → C₀ ≤ (Finset.univ.filter fun z : W => Gp.Adj u z ∧ Gp.Adj v z).card)
    (hC₀ : 2 * Fintype.card V + 2 ≤ C₀)
    (brW : Fin 4 → W) (hbr_inj : Function.Injective brW)
    (base : Fin 6 → List W)
    (hble : ∀ e, (base e).length ≤ (S.mid e).length)
    (hbnodup : ∀ e, (base e).Nodup)
    (hbdisj_br : ∀ e k, brW k ∉ base e)
    (hbdisj_mid : ∀ e₁ e₂, e₁ ≠ e₂ → ∀ x ∈ base e₁, x ∉ base e₂)
    (hbchain : ∀ e (i : ℕ)
      (h1 : i < (brW (k4Pair e).1 :: base e ++ [brW (k4Pair e).2]).length)
      (h2 : i + 1 < (brW (k4Pair e).1 :: base e ++ [brW (k4Pair e).2]).length),
      G.Adj ((brW (k4Pair e).1 :: base e ++ [brW (k4Pair e).2])[i]'h1)
            ((brW (k4Pair e).1 :: base e ++ [brW (k4Pair e).2])[i + 1]'h2))
    (hbgood : ∀ e, (base e).length < (S.mid e).length →
      Gp.Adj (brW (k4Pair e).1) ((base e ++ [brW (k4Pair e).2])[0]'(by simp))) :
    HasCopy H G := by
  classical
  -- Extend edges one by one for t = 0, 1, ..., 6
  have hstep : ∀ t ≤ 6, ∃ midW : Fin 6 → List W,
      (∀ e : Fin 6, e.1 < t → (midW e).length = (S.mid e).length) ∧
      (∀ e : Fin 6, t ≤ e.1 → midW e = base e) ∧
      (∀ e, (midW e).Nodup) ∧
      (∀ e k, brW k ∉ midW e) ∧
      (∀ e₁ e₂, e₁ ≠ e₂ → ∀ x ∈ midW e₁, x ∉ midW e₂) ∧
      (∀ e (i : ℕ)
        (h1 : i < (brW (k4Pair e).1 :: midW e ++ [brW (k4Pair e).2]).length)
        (h2 : i + 1 < (brW (k4Pair e).1 :: midW e ++ [brW (k4Pair e).2]).length),
        G.Adj ((brW (k4Pair e).1 :: midW e ++ [brW (k4Pair e).2])[i]'h1)
              ((brW (k4Pair e).1 :: midW e ++ [brW (k4Pair e).2])[i + 1]'h2)) := by
    intro t
    induction t with
    | zero =>
      intro _
      exact ⟨base, fun e h => by omega, fun _ _ => rfl, hbnodup, hbdisj_br, hbdisj_mid, hbchain⟩
    | succ t iht =>
      intro ht
      obtain ⟨midW, hlen_lt, hge_base, hnd, hdbr, hdmid, hch⟩ := iht (by omega)
      let e₀ : Fin 6 := ⟨t, by omega⟩
      have he₀_base : midW e₀ = base e₀ := hge_base e₀ le_rfl
      by_cases heq_len : (base e₀).length = (S.mid e₀).length
      · refine ⟨midW, ?_, ?_, hnd, hdbr, hdmid, hch⟩
        · intro e he
          by_cases hlt : e.1 < t
          · exact hlen_lt e hlt
          · have : e = e₀ := Fin.ext (by dsimp [e₀]; omega)
            subst this; rw [he₀_base, heq_len]
        · intro e he
          exact hge_base e (by omega)
      · have hlt_len : (base e₀).length < (S.mid e₀).length := lt_of_le_of_ne (hble e₀) heq_len
        let x := brW (k4Pair e₀).1
        let y := (base e₀ ++ [brW (k4Pair e₀).2])[0]'(by simp)
        have hxy : Gp.Adj x y := hbgood e₀ hlt_len
        let Forbid : Finset W :=
          (Finset.univ.image brW) ∪ (Finset.univ.biUnion fun e : Fin 6 => (midW e).toFinset)
        have hForbid_le : Forbid.card ≤ Fintype.card V := by
          rw [k4Subdiv_card S]
          calc Forbid.card
              ≤ (Finset.univ.image brW).card +
                (Finset.univ.biUnion fun e : Fin 6 => (midW e).toFinset).card :=
                Finset.card_union_le _ _
            _ ≤ 4 + ∑ e : Fin 6, (midW e).toFinset.card :=
                Nat.add_le_add (Finset.card_image_le.trans (by simp)) Finset.card_biUnion_le
            _ ≤ 4 + ∑ e : Fin 6, (S.mid e).length := by
                apply Nat.add_le_add_left
                apply Finset.sum_le_sum
                intro e _
                calc (midW e).toFinset.card ≤ (midW e).length := List.toFinset_card_le _
                  _ ≤ (S.mid e).length := by
                      by_cases hlt : e.1 < t
                      · exact (hlen_lt e hlt).le
                      · rw [hge_base e (by omega)]; exact hble e
        have hdiff_le : (S.mid e₀).length - (base e₀).length ≤ Fintype.card V := by
          rw [k4Subdiv_card S]
          have h1 : (S.mid e₀).length ≤ ∑ e : Fin 6, (S.mid e).length :=
            Finset.single_le_sum (f := fun e : Fin 6 => (S.mid e).length) (fun _ _ => Nat.zero_le _) (Finset.mem_univ e₀)
          omega
        obtain ⟨extra, hex_len, hex_nd, hex_prop, hex_ch⟩ :=
          find_subdiv_list Gp C₀ hGp x y hxy Forbid ((S.mid e₀).length - (base e₀).length) (by omega)
        have hex_not_br : ∀ z ∈ extra, ∀ k, z ≠ brW k := by
          intro z hz k hEq
          exact (hex_prop z hz).1 (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, hEq.symm⟩))
        have hex_not_mid : ∀ z ∈ extra, ∀ e, z ∉ midW e := by
          intro z hz e hmem
          exact (hex_prop z hz).1 (Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨e, Finset.mem_univ _, List.mem_toFinset.mpr hmem⟩))
        let midW' : Fin 6 → List W := Function.update midW e₀ (extra ++ base e₀)
        refine ⟨midW', ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro e he
          by_cases hee : e = e₀
          · subst hee
            simp only [midW', Function.update_self, List.length_append, hex_len]
            omega
          · simp only [midW', Function.update_of_ne hee]
            exact hlen_lt e (by have : e.1 ≠ t := fun h => hee (Fin.ext h); omega)
        · intro e he
          have hee : e ≠ e₀ := fun h => by subst h; simp [e₀] at he
          simp only [midW', Function.update_of_ne hee]
          exact hge_base e (by omega)
        · intro e
          by_cases hee : e = e₀
          · subst hee
            simp only [midW', Function.update_self]
            refine List.nodup_append.mpr ⟨hex_nd, hbnodup e₀, fun a ha b hb hEq => ?_⟩
            subst hEq
            exact hex_not_mid a ha e₀ (he₀_base ▸ hb)
          · simp only [midW', Function.update_of_ne hee]; exact hnd e
        · intro e k
          by_cases hee : e = e₀
          · subst hee
            simp only [midW', Function.update_self, List.mem_append, not_or]
            exact ⟨fun h => hex_not_br _ h k rfl, hbdisj_br e₀ k⟩
          · simp only [midW', Function.update_of_ne hee]; exact hdbr e k
        · intro e₁ e₂ hne z hz₁ hz₂
          by_cases h1 : e₁ = e₀
          · subst h1
            have h2 : e₂ ≠ e₀ := hne.symm
            simp only [midW', Function.update_self, Function.update_of_ne h2, List.mem_append] at hz₁ hz₂
            rcases hz₁ with hzex | hzb
            · exact hex_not_mid z hzex e₂ hz₂
            · exact hdmid e₀ e₂ hne z (he₀_base ▸ hzb) hz₂
          · by_cases h2 : e₂ = e₀
            · subst h2
              simp only [midW', Function.update_of_ne h1, Function.update_self, List.mem_append] at hz₁ hz₂
              rcases hz₂ with hzex | hzb
              · exact hex_not_mid z hzex e₁ hz₁
              · exact hdmid e₁ e₀ hne z hz₁ (he₀_base ▸ hzb)
            · simp only [midW', Function.update_of_ne h1, Function.update_of_ne h2] at hz₁ hz₂
              exact hdmid e₁ e₂ hne z hz₁ hz₂
        · intro e i h1 h2
          by_cases hee : e = e₀
          · subst hee
            simp only [midW', Function.update_self] at h1 h2 ⊢
            -- The chain is `x :: extra ++ (base e₀ ++ [brW (k4Pair e₀).2])`
            let tail := base e₀ ++ [brW (k4Pair e₀).2]
            have htail_ne : 0 < tail.length := by simp [tail]
            have hfull : (brW (k4Pair e₀).1 :: (extra ++ base e₀) ++ [brW (k4Pair e₀).2]) =
                (x :: extra) ++ tail := by
              simp [x, tail, List.append_assoc]
            by_cases hi1 : i + 1 < (x :: extra).length
            · have hi0 : i < (x :: extra).length := by omega
              have ha : (brW (k4Pair e₀).1 :: (extra ++ base e₀) ++ [brW (k4Pair e₀).2])[i]'h1 =
                  (x :: extra ++ [y])[i]'(by simp; simp at hi1; omega) := by
                have hA : ((x :: extra) ++ tail)[i]'(by rw [← hfull]; exact h1) = (x :: extra)[i]'hi0 :=
                  List.getElem_append_left hi0
                have hB : ((x :: extra) ++ [y])[i]'(by simp; simp at hi1; omega) = (x :: extra)[i]'hi0 :=
                  List.getElem_append_left hi0
                simpa [hfull, List.cons_append] using hA.trans hB.symm
              have hb : (brW (k4Pair e₀).1 :: (extra ++ base e₀) ++ [brW (k4Pair e₀).2])[i + 1]'h2 =
                  (x :: extra ++ [y])[i + 1]'(by simp; simp at hi1; omega) := by
                have hA : ((x :: extra) ++ tail)[i + 1]'(by rw [← hfull]; exact h2) = (x :: extra)[i + 1]'hi1 :=
                  List.getElem_append_left hi1
                have hB : ((x :: extra) ++ [y])[i + 1]'(by simp; simp at hi1; omega) = (x :: extra)[i + 1]'hi1 :=
                  List.getElem_append_left hi1
                simpa [hfull, List.cons_append] using hA.trans hB.symm
              rw [ha, hb]
              exact hGp_le (hex_ch i _ _)
            · by_cases hi2 : i < (x :: extra).length
              · have hieq : i = extra.length := by simp at hi1 hi2; omega
                have ha : (brW (k4Pair e₀).1 :: (extra ++ base e₀) ++ [brW (k4Pair e₀).2])[i]'h1 =
                    (x :: extra ++ [y])[i]'(by simp [hieq]) := by
                  have hA : ((x :: extra) ++ tail)[i]'(by rw [← hfull]; exact h1) = (x :: extra)[i]'hi2 :=
                    List.getElem_append_left hi2
                  have hB : ((x :: extra) ++ [y])[i]'(by simp [hieq]) = (x :: extra)[i]'hi2 :=
                    List.getElem_append_left hi2
                  simpa [hfull, List.cons_append] using hA.trans hB.symm
                have hb : (brW (k4Pair e₀).1 :: (extra ++ base e₀) ++ [brW (k4Pair e₀).2])[i + 1]'h2 =
                    (x :: extra ++ [y])[i + 1]'(by simp [hieq]) := by
                  have hge : (x :: extra).length ≤ i + 1 := by simp [hieq]
                  have hA : ((x :: extra) ++ tail)[i + 1]'(by rw [← hfull]; exact h2) =
                      tail[i + 1 - (x :: extra).length]'(by simp [hieq]; exact htail_ne) :=
                    List.getElem_append_right hge
                  have hB : ((x :: extra) ++ [y])[i + 1]'(by simp [hieq]) =
                      ([y] : List W)[i + 1 - (x :: extra).length]'(by simp [hieq]) :=
                    List.getElem_append_right hge
                  simp [hfull, List.cons_append, hieq, tail, y]
                rw [ha, hb]
                exact hGp_le (hex_ch i _ _)
              · let j := i - extra.length
                have hj1 : 1 ≤ j := by simp at hi2; omega
                have hj_lt1 : j < (brW (k4Pair e₀).1 :: base e₀ ++ [brW (k4Pair e₀).2]).length := by
                  simp at h1 ⊢; omega
                have hj_lt2 : j + 1 < (brW (k4Pair e₀).1 :: base e₀ ++ [brW (k4Pair e₀).2]).length := by
                  simp at h2 ⊢; omega
                have hge1 : (x :: extra).length ≤ i := by omega
                have hge2 : (x :: extra).length ≤ i + 1 := by omega
                have ha : (brW (k4Pair e₀).1 :: (extra ++ base e₀) ++ [brW (k4Pair e₀).2])[i]'h1 =
                    (brW (k4Pair e₀).1 :: base e₀ ++ [brW (k4Pair e₀).2])[j]'hj_lt1 := by
                  have hA : ((x :: extra) ++ tail)[i]'(by rw [← hfull]; exact h1) =
                      tail[i - (x :: extra).length]'(by simp [tail] at h1 ⊢; omega) :=
                    List.getElem_append_right hge1
                  have hsub : i - (x :: extra).length = j - 1 := by simp; omega
                  have hB : (brW (k4Pair e₀).1 :: base e₀ ++ [brW (k4Pair e₀).2])[j]'hj_lt1 =
                      tail[j - 1]'(by simp [tail] at hj_lt1 ⊢; omega) := by
                    obtain ⟨j', hj'⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
                    simp [hj', tail]
                  rw [hB]
                  have hA' : (brW (k4Pair e₀).1 :: (extra ++ base e₀) ++ [brW (k4Pair e₀).2])[i]'h1 =
                      tail[i - (x :: extra).length]'(by simp [tail] at h1 ⊢; omega) := by
                    simpa [hfull] using hA
                  rw [hA']
                  congr 1
                have hb : (brW (k4Pair e₀).1 :: (extra ++ base e₀) ++ [brW (k4Pair e₀).2])[i + 1]'h2 =
                    (brW (k4Pair e₀).1 :: base e₀ ++ [brW (k4Pair e₀).2])[j + 1]'hj_lt2 := by
                  have hA : ((x :: extra) ++ tail)[i + 1]'(by rw [← hfull]; exact h2) =
                      tail[i + 1 - (x :: extra).length]'(by simp [tail] at h2 ⊢; omega) :=
                    List.getElem_append_right hge2
                  have hsub : i + 1 - (x :: extra).length = j := by simp; omega
                  have hB : (brW (k4Pair e₀).1 :: base e₀ ++ [brW (k4Pair e₀).2])[j + 1]'hj_lt2 =
                      tail[j]'(by simp [tail] at hj_lt2 ⊢; omega) := by
                    simp [tail]
                  rw [hB]
                  have hA' : (brW (k4Pair e₀).1 :: (extra ++ base e₀) ++ [brW (k4Pair e₀).2])[i + 1]'h2 =
                      tail[i + 1 - (x :: extra).length]'(by simp [tail] at h2 ⊢; omega) := by
                    simpa [hfull] using hA
                  rw [hA']
                  congr 1
                rw [ha, hb]
                exact hbchain e₀ j hj_lt1 hj_lt2
          · simp only [midW', Function.update_of_ne hee] at h1 h2 ⊢
            exact hch e i h1 h2
  obtain ⟨midW, hlen, _, hnd, hdbr, hdmid, hch⟩ := hstep 6 le_rfl
  exact hasCopy_of_k4Subdiv_lists S G brW hbr_inj midW (fun e => hlen e e.2) hnd hdbr hdmid hch

/-! #### `Claim claim:good edges`: `2 * e(G_+) ≥ e(G)` when `N ≥ C * n^2` and `α(G) < n` -/

lemma sum_bad_edges_in_nbhd {W : Type} [Fintype W] [DecidableEq W]
    (G Gp : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel Gp.Adj] :
    ∑ v : W, ∑ u ∈ Finset.univ.filter (G.Adj v),
      (Finset.univ.filter fun w => G.Adj v w ∧ (G \ Gp).Adj u w).card ≤
      6 * (badTriangles G Gp).card := by
  classical
  let Gm := G \ Gp
  let triples := (Finset.univ : Finset W).biUnion fun v =>
    (Finset.univ.filter (G.Adj v)).biUnion fun u =>
      (Finset.univ.filter fun w => G.Adj v w ∧ Gm.Adj u w).image fun w => (v, u, w)
  have hcard : triples.card = ∑ v : W, ∑ u ∈ Finset.univ.filter (G.Adj v),
      (Finset.univ.filter fun w => G.Adj v w ∧ Gm.Adj u w).card := by
    rw [Finset.card_biUnion]
    · apply Finset.sum_congr rfl
      intro v _
      rw [Finset.card_biUnion]
      · apply Finset.sum_congr rfl
        intro u _
        exact Finset.card_image_of_injective _ fun a b h => by
          simp only [Prod.mk.injEq] at h; exact h.2.2
      · intro u₁ _ u₂ _ hne
        exact Finset.disjoint_left.mpr fun t ht1 ht2 => by
          obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp ht1
          obtain ⟨_, _, h2⟩ := Finset.mem_image.mp ht2
          simp only [Prod.mk.injEq] at h2
          exact hne h2.2.1.symm
    · intro v₁ _ v₂ _ hne
      exact Finset.disjoint_left.mpr fun t ht1 ht2 => by
        obtain ⟨_, _, ht1'⟩ := Finset.mem_biUnion.mp ht1
        obtain ⟨_, _, ht2'⟩ := Finset.mem_biUnion.mp ht2
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp ht1'
        obtain ⟨_, _, h2⟩ := Finset.mem_image.mp ht2'
        simp only [Prod.mk.injEq] at h2
        exact hne h2.1.symm
  rw [← hcard]
  have hmap : ∀ t ∈ triples, ({t.1, t.2.1, t.2.2} : Finset W) ∈ badTriangles G Gp := by
    intro ⟨v, u, w⟩ ht
    obtain ⟨v', _, ht1⟩ := Finset.mem_biUnion.mp ht
    obtain ⟨u', hu', ht2⟩ := Finset.mem_biUnion.mp ht1
    obtain ⟨w', hw', hEq⟩ := Finset.mem_image.mp ht2
    simp only [Prod.mk.injEq] at hEq
    rcases hEq with ⟨hv, hu, hw⟩
    rw [← hv, ← hu, ← hw]
    have hvu : G.Adj v' u' := (Finset.mem_filter.mp hu').2
    have hvw : G.Adj v' w' := (Finset.mem_filter.mp hw').2.1
    have huwm : Gm.Adj u' w' := (Finset.mem_filter.mp hw').2.2
    have huw : G.Adj u' w' := huwm.1
    have hnotgp : ¬ Gp.Adj u' w' := huwm.2
    have h1 : v' ≠ u' := G.ne_of_adj hvu
    have h2 : v' ≠ w' := G.ne_of_adj hvw
    have h3 : u' ≠ w' := G.ne_of_adj huw
    simp only [badTriangles, cliques, Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.isNClique_iff]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro a ha b hb hab
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
      · exact (hab rfl).elim
      · exact hvu
      · exact hvw
      · exact hvu.symm
      · exact (hab rfl).elim
      · exact huw
      · exact hvw.symm
      · exact huw.symm
      · exact (hab rfl).elim
    · simp [Finset.card_insert_of_notMem, h1, h2, h3]
    · intro hcl
      exact hnotgp (hcl.1 (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
        (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))) h3)
  have hfib : triples.card = ∑ T ∈ badTriangles G Gp,
      (triples.filter fun t => ({t.1, t.2.1, t.2.2} : Finset W) = T).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext t
      simp only [Finset.mem_biUnion, Finset.mem_filter]
      constructor
      · intro ht; exact ⟨_, hmap t ht, ht, rfl⟩
      · rintro ⟨_, _, ht, _⟩; exact ht
    · intro T₁ _ T₂ _ hne
      exact Finset.disjoint_left.mpr fun t ht1 ht2 =>
        hne ((Finset.mem_filter.mp ht1).2.symm.trans (Finset.mem_filter.mp ht2).2)
  rw [hfib]
  calc ∑ T ∈ badTriangles G Gp, (triples.filter fun t => ({t.1, t.2.1, t.2.2} : Finset W) = T).card
      ≤ ∑ _T ∈ badTriangles G Gp, 6 := by
        apply Finset.sum_le_sum
        intro T hT
        have hT3 : T.card = 3 := by
          simp only [badTriangles, cliques, Finset.mem_filter, Finset.mem_univ, true_and] at hT
          exact hT.1.card_eq
        let perms := T.biUnion fun a => (T.erase a).biUnion fun b => ((T.erase a).erase b).image fun c => (a, b, c)
        have hsub : (triples.filter fun t => ({t.1, t.2.1, t.2.2} : Finset W) = T) ⊆ perms := by
          intro ⟨a, b, c⟩ ht
          obtain ⟨ht1, hEq⟩ := Finset.mem_filter.mp ht
          obtain ⟨v', _, ht2⟩ := Finset.mem_biUnion.mp ht1
          obtain ⟨u', hu', ht3⟩ := Finset.mem_biUnion.mp ht2
          obtain ⟨w', hw', hEq'⟩ := Finset.mem_image.mp ht3
          simp only [Prod.mk.injEq] at hEq'
          rcases hEq' with ⟨hv, hu, hw⟩
          rw [← hv, ← hu, ← hw] at hEq ⊢
          have hab : v' ≠ u' := G.ne_of_adj (Finset.mem_filter.mp hu').2
          have hac : v' ≠ w' := G.ne_of_adj (Finset.mem_filter.mp hw').2.1
          have hbc : u' ≠ w' := G.ne_of_adj (Finset.mem_filter.mp hw').2.2.1
          have haT : v' ∈ T := hEq ▸ Finset.mem_insert_self _ _
          have hbT : u' ∈ T.erase v' := Finset.mem_erase.mpr ⟨hab.symm, hEq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩
          have hcT : w' ∈ (T.erase v').erase u' :=
            Finset.mem_erase.mpr ⟨hbc.symm, Finset.mem_erase.mpr ⟨hac.symm, hEq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩⟩
          exact Finset.mem_biUnion.mpr ⟨v', haT, Finset.mem_biUnion.mpr ⟨u', hbT, Finset.mem_image.mpr ⟨w', hcT, rfl⟩⟩⟩
        calc (triples.filter fun t => ({t.1, t.2.1, t.2.2} : Finset W) = T).card
            ≤ perms.card := Finset.card_le_card hsub
          _ ≤ ∑ a ∈ T, ((T.erase a).biUnion fun b => ((T.erase a).erase b).image fun c => (a, b, c)).card :=
              Finset.card_biUnion_le
          _ ≤ ∑ a ∈ T, ∑ b ∈ T.erase a, (((T.erase a).erase b).image fun c => (a, b, c)).card :=
              Finset.sum_le_sum fun a _ => Finset.card_biUnion_le
          _ ≤ ∑ a ∈ T, ∑ b ∈ T.erase a, ((T.erase a).erase b).card :=
              Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => Finset.card_image_le
          _ = ∑ a ∈ T, ∑ _b ∈ T.erase a, 1 := by
              apply Finset.sum_congr rfl; intro a ha
              apply Finset.sum_congr rfl; intro b hb
              rw [Finset.card_erase_of_mem hb, Finset.card_erase_of_mem ha, hT3]
          _ = 6 := by
              have : ∀ a ∈ T, (∑ _b ∈ T.erase a, (1 : ℕ)) = 2 := by
                intro a ha; simp [Finset.card_erase_of_mem ha, hT3]
              rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul, hT3]
    _ = 6 * (badTriangles G Gp).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

lemma edges_of_degenerate {W : Type} [DecidableEq W] (G : SimpleGraph W) [DecidableRel G.Adj]
    (D : ℕ) : ∀ (M : ℕ) (A : Finset W), A.card = M →
      (∀ S ⊆ A, S.Nonempty → ∃ u ∈ S, (S.filter (G.Adj u)).card ≤ D) →
      ∑ u ∈ A, (A.filter (G.Adj u)).card ≤ 2 * D * A.card := by
  intro M
  induction M using Nat.strong_induction_on with
  | h M ih =>
    intro A hM hdeg
    by_cases hA : A.Nonempty
    · obtain ⟨u, huA, hudeg⟩ := hdeg A Finset.Subset.rfl hA
      let A' := A.erase u
      have hA'card : A'.card < M := by
        rw [Finset.card_erase_of_mem huA, hM]
        have := Finset.card_pos.mpr hA; omega
      have hIH := ih A'.card hA'card A' rfl (fun S hS => hdeg S (hS.trans (Finset.erase_subset _ _)))
      have hsplit : ∑ x ∈ A, (A.filter (G.Adj x)).card =
          (A.filter (G.Adj u)).card + ∑ x ∈ A', (A.filter (G.Adj x)).card :=
        (Finset.add_sum_erase A _ huA).symm
      have hstep : ∑ x ∈ A', (A.filter (G.Adj x)).card ≤
          (A.filter (G.Adj u)).card + ∑ x ∈ A', (A'.filter (G.Adj x)).card := by
        have hpt : ∀ x ∈ A', (A.filter (G.Adj x)).card ≤
            (A'.filter (G.Adj x)).card + if G.Adj u x then 1 else 0 := by
          intro x _
          by_cases hux : G.Adj u x
          · rw [if_pos hux]
            have hsub : A.filter (G.Adj x) ⊆ insert u (A'.filter (G.Adj x)) := by
              intro z hz
              obtain ⟨hzA, hxz⟩ := Finset.mem_filter.mp hz
              by_cases hzu : z = u
              · exact Finset.mem_insert.mpr (Or.inl hzu)
              · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hzu, hzA⟩, hxz⟩))
            exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
          · rw [if_neg hux, add_zero]
            have hsub : A.filter (G.Adj x) ⊆ A'.filter (G.Adj x) := by
              intro z hz
              obtain ⟨hzA, hxz⟩ := Finset.mem_filter.mp hz
              have hzu : z ≠ u := fun h => hux (h ▸ hxz.symm)
              exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hzu, hzA⟩, hxz⟩
            exact Finset.card_le_card hsub
        have hsum := Finset.sum_le_sum hpt
        rw [Finset.sum_add_distrib] at hsum
        have hind : ∑ x ∈ A', (if G.Adj u x then 1 else 0) ≤ (A.filter (G.Adj u)).card := by
          rw [← Finset.card_filter]
          exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.erase_subset _ _))
        omega
      have hA'eq : A'.card + 1 = A.card := by
        rw [Finset.card_erase_of_mem huA]; have := Finset.card_pos.mpr hA; omega
      have : 2 * D * A'.card + 2 * D = 2 * D * A.card := by rw [← hA'eq]; ring
      omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hA]; simp

open scoped Classical in
lemma good_edges_ge_half {W : Type} [Fintype W] [DecidableEq W]
    (G Gp : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel Gp.Adj]
    (hGp_le : Gp ≤ G) (C₀ n : ℕ) (hC₀ : 1 ≤ C₀) (hn : 1 ≤ n)
    (hno : ¬ ∃ I : Finset W, Gᶜ.IsNClique n I)
    (hpropB : ∀ B : SimpleGraph W, B ≤ G \ Gp → (∃ u v, B.Adj u v) →
      ∃ u v, B.Adj u v ∧
        (Finset.univ.filter fun z : W => (B ⊔ Gp).Adj u z ∧ (B ⊔ Gp).Adj v z).card ≤ C₀)
    (hbad : (badTriangles G Gp).card ≤ C₀ * (cliques G 2).card)
    (hNbig : 32 * (12 * C₀ + 1) * (2 * C₀ + 1) * n ^ 2 ≤ Fintype.card W) :
    (cliques G 2).card ≤ 2 * (cliques Gp 2).card := by
  classical
  by_contra hlt
  push Not at hlt
  let N := Fintype.card W
  let E := (cliques G 2).card
  let Gm := G \ Gp
  have h2n : 2 * n ≤ N := by
    have hsq : n ≤ n ^ 2 := Nat.le_self_pow (by omega) n
    have hcoeff : 2 ≤ 32 * (12 * C₀ + 1) * (2 * C₀ + 1) := by nlinarith
    exact (Nat.mul_le_mul hcoeff hsq).trans hNbig
  have hE_turan : N ^ 2 ≤ 4 * n * E := by
    have ht := turan_indep_two_mul G n Finset.univ (fun I _ hI => hno ⟨I, hI⟩) (by simpa [N] using h2n)
    rw [Finset.card_univ, ← two_mul_cliques_two_card G] at ht
    dsimp [N, E]; linarith
  have hEpos : 0 < E := by
    by_contra h0
    have h0' : E = 0 := by omega
    rw [h0', mul_zero] at hE_turan
    have : 0 < N := by omega
    nlinarith
  have hGm_edges : E < 2 * (cliques Gm 2).card := by
    have hdisj : Disjoint (cliques Gp 2) (cliques Gm 2) := by
      refine Finset.disjoint_left.mpr fun T hT1 hT2 => ?_
      have h1 : Gp.IsNClique 2 T := by simp only [cliques, Finset.mem_filter, Finset.mem_univ, true_and] at hT1; exact hT1
      have h2 : Gm.IsNClique 2 T := by simp only [cliques, Finset.mem_filter, Finset.mem_univ, true_and] at hT2; exact hT2
      obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp h1.card_eq
      have hadj1 := h1.isClique (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) huv
      have hadj2 := h2.isClique (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) huv
      exact hadj2.2 hadj1
    have hun : cliques Gp 2 ∪ cliques Gm 2 = cliques G 2 := by
      ext T
      simp only [Finset.mem_union, cliques, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro (h | h)
        · exact h.mono hGp_le
        · exact h.mono sdiff_le
      · intro hT
        obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hT.card_eq
        have hadj := hT.isClique (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) huv
        by_cases hgp : Gp.Adj u v
        · left
          refine ⟨?_, Finset.card_pair huv⟩
          intro a ha b hb hab
          simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at ha hb
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
          · exact (hab rfl).elim
          · exact hgp
          · exact hgp.symm
          · exact (hab rfl).elim
        · right
          refine ⟨?_, Finset.card_pair huv⟩
          intro a ha b hb hab
          simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at ha hb
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
          · exact (hab rfl).elim
          · exact ⟨hadj, hgp⟩
          · exact ⟨hadj.symm, fun h => hgp h.symm⟩
          · exact (hab rfl).elim
    have hsum : (cliques Gp 2).card + (cliques Gm 2).card = E := by
      rw [← Finset.card_union_of_disjoint hdisj, hun]
    omega
  -- Define d_-(v) and b2(v) = ∑_{u ∈ N_-(v)} |N_-(v) ∩ N_-(u)|
  let dm (v : W) : ℕ := (Finset.univ.filter (Gm.Adj v)).card
  let b2 (v : W) : ℕ := ∑ u ∈ Finset.univ.filter (Gm.Adj v),
    ((Finset.univ.filter (Gm.Adj v)).filter (Gm.Adj u)).card
  have hsum_dm : E < ∑ v : W, dm v := by
    have := two_mul_cliques_two_card Gm
    dsimp [dm]; omega
  have hsum_b2 : ∑ v : W, b2 v ≤ 6 * C₀ * E := by
    have h1 : ∑ v : W, b2 v ≤ ∑ v : W, ∑ u ∈ Finset.univ.filter (G.Adj v),
        (Finset.univ.filter fun w => G.Adj v w ∧ Gm.Adj u w).card := by
      apply Finset.sum_le_sum; intro v _
      calc ∑ u ∈ Finset.univ.filter (Gm.Adj v), ((Finset.univ.filter (Gm.Adj v)).filter (Gm.Adj u)).card
          ≤ ∑ u ∈ Finset.univ.filter (Gm.Adj v), (Finset.univ.filter fun w => G.Adj v w ∧ Gm.Adj u w).card := by
            apply Finset.sum_le_sum; intro u _
            apply Finset.card_le_card; intro w hw
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
            exact ⟨hw.1.1, hw.2⟩
        _ ≤ ∑ u ∈ Finset.univ.filter (G.Adj v), (Finset.univ.filter fun w => G.Adj v w ∧ Gm.Adj u w).card := by
            apply Finset.sum_le_sum_of_subset
            intro u hu; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢; exact hu.1
    have h2 := sum_bad_edges_in_nbhd G Gp
    calc ∑ v : W, b2 v ≤ 6 * (badTriangles G Gp).card := h1.trans h2
      _ ≤ 6 * (C₀ * E) := Nat.mul_le_mul_left 6 hbad
      _ = 6 * C₀ * E := by ring
  -- Averaging: ∑_v 12*C₀*N*dm(v) > 12*C₀*N*E ≥ ∑_v (N*b2(v) + 6*C₀*E)
  have hex_v : ∃ v : W, N * b2 v + 6 * C₀ * E ≤ 12 * C₀ * N * dm v := by
    by_contra hall
    push Not at hall
    have hNpos : 0 < N := by omega
    have hne : (Finset.univ : Finset W).Nonempty := Finset.card_pos.mp hNpos
    have hlt_sum : ∑ v : W, (12 * C₀ * N * dm v) < ∑ v : W, (N * b2 v + 6 * C₀ * E) :=
      Finset.sum_lt_sum_of_nonempty hne fun v _ => hall v
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, smul_eq_mul] at hlt_sum
    have h1 : 12 * C₀ * N * E < 12 * C₀ * N * ∑ v : W, dm v :=
      Nat.mul_lt_mul_of_pos_left hsum_dm (by positivity)
    have h2 : N * ∑ v : W, b2 v ≤ 6 * C₀ * N * E := by
      calc N * ∑ v : W, b2 v ≤ N * (6 * C₀ * E) := Nat.mul_le_mul_left N hsum_b2
        _ = 6 * C₀ * N * E := by ring
    have h3 : N * (6 * C₀ * E) = 6 * C₀ * N * E := by ring
    dsimp [N] at h1 h2 h3 hlt_sum
    linarith
  obtain ⟨v, hv⟩ := hex_v
  have hNpos : 0 < N := by omega
  have hb2_le : b2 v ≤ 12 * C₀ * dm v := by
    have : N * b2 v ≤ N * (12 * C₀ * dm v) := by
      calc N * b2 v ≤ N * b2 v + 6 * C₀ * E := Nat.le_add_right _ _
        _ ≤ 12 * C₀ * N * dm v := hv
        _ = N * (12 * C₀ * dm v) := by ring
    exact Nat.le_of_mul_le_mul_left this hNpos
  have hdm_ge : E ≤ 2 * N * dm v := by
    have : 6 * C₀ * E ≤ 6 * C₀ * (2 * N * dm v) := by
      calc 6 * C₀ * E ≤ N * b2 v + 6 * C₀ * E := Nat.le_add_left _ _
        _ ≤ 12 * C₀ * N * dm v := hv
        _ = 6 * C₀ * (2 * N * dm v) := by ring
    exact Nat.le_of_mul_le_mul_left this (by positivity)
  have hdm_big : 4 * (12 * C₀ + 1) * (2 * C₀ + 1) * n ≤ dm v := by
    have h1 : N ^ 2 ≤ 8 * n * N * dm v := by
      calc N ^ 2 ≤ 4 * n * E := hE_turan
        _ ≤ 4 * n * (2 * N * dm v) := Nat.mul_le_mul_left _ hdm_ge
        _ = 8 * n * N * dm v := by ring
    have h2 : N * N ≤ N * (8 * n * dm v) := by nlinarith
    have h3 : N ≤ 8 * n * dm v := Nat.le_of_mul_le_mul_left h2 hNpos
    have h4 : 8 * n * (4 * (12 * C₀ + 1) * (2 * C₀ + 1) * n) ≤ 8 * n * dm v := by
      have : 8 * n * (4 * (12 * C₀ + 1) * (2 * C₀ + 1) * n) =
          32 * (12 * C₀ + 1) * (2 * C₀ + 1) * n ^ 2 := by ring
      dsimp [N] at h3; linarith
    exact Nat.le_of_mul_le_mul_left h4 (by omega)
  -- Find an independent set A ⊆ N_-(v) in Gm of size (2*C₀ + 1)*n + 1 via contrapositive of turan_indep
  let Nv := Finset.univ.filter (Gm.Adj v)
  let kA := (2 * C₀ + 1) * n + 1
  have hex_A : ∃ A ⊆ Nv, Gmᶜ.IsNClique kA A := by
    by_contra hnoA
    push Not at hnoA
    have ht := turan_indep Gm kA Nv hnoA
    have hcard_Nv : Nv.card = dm v := rfl
    have hsum_Nv : ∑ u ∈ Nv, (Nv.filter (Gm.Adj u)).card = b2 v := rfl
    rw [hcard_Nv, hsum_Nv] at ht
    have h1 : dm v ^ 2 ≤ kA * (dm v + 12 * C₀ * dm v) :=
      ht.trans (Nat.mul_le_mul_left kA (Nat.add_le_add_left hb2_le _))
    have h2 : dm v * dm v ≤ dm v * (kA * (12 * C₀ + 1)) := by
      rw [sq] at h1; linarith
    have hdmpos : 0 < dm v := by
      have : 0 < 4 * (12 * C₀ + 1) * (2 * C₀ + 1) * n := by positivity
      omega
    have h3 : dm v ≤ kA * (12 * C₀ + 1) := Nat.le_of_mul_le_mul_left h2 hdmpos
    have h4 : kA * (12 * C₀ + 1) < 4 * (12 * C₀ + 1) * (2 * C₀ + 1) * n := by
      dsimp [kA]
      have hpos1 : 1 ≤ (12 * C₀ + 1) := by omega
      have hpos2 : 1 ≤ (2 * C₀ + 1) * n := by nlinarith
      nlinarith
    omega
  obtain ⟨A, hAsub, hAcl⟩ := hex_A
  -- G[A] is C₀-degenerate!
  have hAdeg : ∀ S ⊆ A, S.Nonempty → ∃ u ∈ S, (S.filter (G.Adj u)).card ≤ C₀ := by
    intro S hSA hSne
    -- Star graph B of edges {v, u} for u ∈ S
    let B : SimpleGraph W :=
      { Adj := fun a b => (a = v ∧ b ∈ S) ∨ (b = v ∧ a ∈ S)
        symm := ⟨fun a b h => h.symm⟩
        loopless := ⟨fun a ha => by
          rcases ha with ⟨hav, hmem⟩ | ⟨hav, hmem⟩
          · have hvadj : Gm.Adj v v := hav ▸ (Finset.mem_filter.mp (hAsub (hSA hmem))).2
            exact Gm.loopless.irrefl v hvadj
          · have hvadj : Gm.Adj v v := hav ▸ (Finset.mem_filter.mp (hAsub (hSA hmem))).2
            exact Gm.loopless.irrefl v hvadj⟩ }
    have hB_le : B ≤ Gm := by
      intro a b hab
      rcases hab with ⟨rfl, hbS⟩ | ⟨rfl, haS⟩
      · exact (Finset.mem_filter.mp (hAsub (hSA hbS))).2
      · exact (Finset.mem_filter.mp (hAsub (hSA haS))).2.symm
    obtain ⟨u₀, hu₀S⟩ := hSne
    obtain ⟨a, b, hab, hcnt⟩ := hpropB B hB_le ⟨v, u₀, Or.inl ⟨rfl, hu₀S⟩⟩
    have hcase : ∃ u ∈ S, (Finset.univ.filter fun z : W => (B ⊔ Gp).Adj v z ∧ (B ⊔ Gp).Adj u z).card ≤ C₀ := by
      rcases hab with ⟨rfl, hbS⟩ | ⟨rfl, haS⟩
      · exact ⟨b, hbS, by convert hcnt⟩
      · refine ⟨a, haS, ?_⟩
        convert hcnt using 1
        congr 1
        ext z; simp [and_comm]
    obtain ⟨u, huS, hcnt'⟩ := hcase
    refine ⟨u, huS, le_trans ?_ hcnt'⟩
    apply Finset.card_le_card
    intro w hw
    obtain ⟨hwS, huw⟩ := Finset.mem_filter.mp hw
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl (Or.inl ⟨rfl, hwS⟩), Or.inr ?_⟩
    -- Since A is independent in Gm = G \ Gp, G.Adj u w implies Gp.Adj u w!
    by_contra hnotgp
    have hne : u ≠ w := G.ne_of_adj huw
    have hcl := hAcl.isClique (hSA huS) (hSA hwS) hne
    exact hcl.2 ⟨huw, hnotgp⟩
  have hAedges := edges_of_degenerate G C₀ A.card A rfl hAdeg
  have htA := turan_indep G n A (fun I _ hI => hno ⟨I, hI⟩)
  rw [hAcl.card_eq] at htA hAedges
  have hfinal : kA ^ 2 ≤ n * (kA + 2 * C₀ * kA) :=
    htA.trans (Nat.mul_le_mul_left n (Nat.add_le_add_left hAedges _))
  have hkApos : 0 < kA := by dsimp [kA]; positivity
  have hfinal2 : kA * kA ≤ kA * ((2 * C₀ + 1) * n) := by rw [sq] at hfinal; linarith
  have hfinal3 : kA ≤ (2 * C₀ + 1) * n := Nat.le_of_mul_le_mul_left hfinal2 hkApos
  dsimp [kA] at hfinal3
  omega

/-! #### Cases 1, 2, 3 of `Theorem thm:K4 subdivisions` (for `K_n`) -/

/-- Helper: Cauchy-Schwarz on `ℕ`: `S.card * ∑ x ∈ S, (f x)^2 ≥ (∑ x ∈ S, f x)^2`. -/
lemma nat_sq_sum_le_card_mul_sum_sq {α : Type*} (S : Finset α) (f : α → ℕ) :
    (∑ x ∈ S, f x) ^ 2 ≤ S.card * ∑ x ∈ S, (f x) ^ 2 := by
  have hZ : (∑ x ∈ S, (f x : ℤ)) ^ 2 ≤ (S.card : ℤ) * ∑ x ∈ S, (f x : ℤ) ^ 2 := by
    have hnonneg : (0 : ℤ) ≤ ∑ x ∈ S, ∑ y ∈ S, ((f x : ℤ) - (f y : ℤ)) ^ 2 :=
      Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => sq_nonneg _
    have hexpand : ∑ x ∈ S, ∑ y ∈ S, ((f x : ℤ) - (f y : ℤ)) ^ 2 =
        2 * (S.card : ℤ) * (∑ x ∈ S, (f x : ℤ) ^ 2) - 2 * (∑ x ∈ S, (f x : ℤ)) ^ 2 := by
      have h1 : ∀ x ∈ S, ∑ y ∈ S, ((f x : ℤ) - (f y : ℤ)) ^ 2 =
          (S.card : ℤ) * (f x : ℤ) ^ 2 - 2 * (f x : ℤ) * (∑ y ∈ S, (f y : ℤ)) + ∑ y ∈ S, (f y : ℤ) ^ 2 := by
        intro x _
        have : ∀ y ∈ S, ((f x : ℤ) - (f y : ℤ)) ^ 2 = (f x : ℤ) ^ 2 - 2 * (f x : ℤ) * (f y : ℤ) + (f y : ℤ) ^ 2 := by
          intro y _; ring
        rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul]
      have h2f : ∑ x ∈ S, (2 : ℤ) * (f x : ℤ) = 2 * ∑ x ∈ S, (f x : ℤ) := (Finset.mul_sum _ _ _).symm
      rw [h2f]
      ring
    linarith
  exact_mod_cast hZ

/-- Case 1 (`H_1`): find 6 distinct vertices `v, u₁, u₂, w, z₁, z₂` forming `H_1` in `G_+`. -/
lemma find_H1_in_Gp {W : Type} [Fintype W] [DecidableEq W]
    (G Gp : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel Gp.Adj]
    (hGp_le : Gp ≤ G) (C₀ n : ℕ) (hC₀ : 10 ≤ C₀) (hn : 1 ≤ n)
    (hno : ¬ ∃ I : Finset W, Gᶜ.IsNClique n I)
    (hgood_edges : (cliques G 2).card ≤ 2 * (cliques Gp 2).card)
    (hbad : (badTriangles G Gp).card ≤ C₀ * (cliques G 2).card)
    (hNbig : 4096 * (C₀ + 1) ^ 2 * n ^ 2 ≤ Fintype.card W) :
    ∃ v u₁ u₂ w z₁ z₂ : W,
      ({v, u₁, u₂, w, z₁, z₂} : Finset W).card = 6 ∧
      Gp.Adj v u₁ ∧ Gp.Adj v u₂ ∧ Gp.Adj v w ∧ Gp.Adj u₁ u₂ ∧
      Gp.Adj w z₁ ∧ Gp.Adj z₁ u₁ ∧ Gp.Adj w z₂ ∧ Gp.Adj z₂ u₂ := by
  classical
  let N := Fintype.card W
  let E := (cliques G 2).card
  let Gm := G \ Gp
  have h2n : 2 * n ≤ N := by
    have h1 : 2 ≤ 4096 * (C₀ + 1) ^ 2 := by nlinarith
    have h2 : n ≤ n ^ 2 := Nat.le_self_pow (by omega) n
    exact (Nat.mul_le_mul h1 h2).trans hNbig
  have hNpos : 0 < N := by omega
  have hE_turan : N ^ 2 ≤ 4 * n * E := by
    have ht := turan_indep_two_mul G n Finset.univ (fun I _ hI => hno ⟨I, hI⟩) (by simpa [N] using h2n)
    rw [Finset.card_univ, ← two_mul_cliques_two_card G] at ht
    dsimp [N, E]; linarith
  have hEpos : 0 < E := by
    by_contra h0
    have h0' : E = 0 := by omega
    rw [h0', mul_zero] at hE_turan
    nlinarith
  let Np (v : W) : Finset W := Finset.univ.filter (Gp.Adj v)
  let dp (v : W) : ℕ := (Np v).card
  let b2p (v : W) : ℕ := ∑ u ∈ Np v, ((Np v).filter (Gm.Adj u)).card
  let isBadPair (u w : W) : Prop :=
    u ≠ w ∧ (Finset.univ.filter fun z : W => Gp.Adj u z ∧ Gp.Adj w z).card ≤ C₀
  let p2 (v : W) : ℕ := ∑ u ∈ Np v, ((Np v).filter fun w => isBadPair u w).card
  have hsum_dp : E ≤ ∑ v : W, dp v := by
    have := two_mul_cliques_two_card Gp
    dsimp [dp, Np, E]; omega
  have hsum_b2p : ∑ v : W, b2p v ≤ 6 * C₀ * E := by
    have h1 : ∑ v : W, b2p v ≤ ∑ v : W, ∑ u ∈ Finset.univ.filter (G.Adj v),
        (Finset.univ.filter fun w => G.Adj v w ∧ Gm.Adj u w).card := by
      apply Finset.sum_le_sum; intro v _
      calc ∑ u ∈ Np v, ((Np v).filter (Gm.Adj u)).card
          ≤ ∑ u ∈ Np v, (Finset.univ.filter fun w => G.Adj v w ∧ Gm.Adj u w).card := by
            apply Finset.sum_le_sum; intro u _
            apply Finset.card_le_card; intro w hw
            simp only [Np, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
            exact ⟨hGp_le hw.1, hw.2⟩
        _ ≤ ∑ u ∈ Finset.univ.filter (G.Adj v), (Finset.univ.filter fun w => G.Adj v w ∧ Gm.Adj u w).card := by
            apply Finset.sum_le_sum_of_subset
            intro u hu; simp only [Np, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢; exact hGp_le hu
    calc ∑ v : W, b2p v ≤ 6 * (badTriangles G Gp).card := h1.trans (sum_bad_edges_in_nbhd G Gp)
      _ ≤ 6 * (C₀ * E) := Nat.mul_le_mul_left 6 hbad
      _ = 6 * C₀ * E := by ring
  have hsum_p2 : ∑ v : W, p2 v ≤ C₀ * N ^ 2 := by
    -- Swap sums: ∑_v ∑_{u ∈ Np v} |{w ∈ Np v | isBadPair u w}|
    -- = ∑_{u : W} ∑_{w : W} (if isBadPair u w then |{v : W | Gp.Adj v u ∧ Gp.Adj v w}| else 0)
    have hswap : ∑ v : W, p2 v =
        ∑ u : W, ∑ w : W, if isBadPair u w then (Finset.univ.filter fun v : W => Gp.Adj u v ∧ Gp.Adj w v).card else 0 := by
      have h1 : ∀ v : W, p2 v = ∑ u : W, ∑ w : W,
          if Gp.Adj v u ∧ Gp.Adj v w ∧ isBadPair u w then 1 else 0 := by
        intro v
        dsimp [p2, Np]
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl; intro u _
        by_cases hvu : Gp.Adj v u
        · rw [if_pos hvu, Finset.card_filter, Finset.sum_filter]
          apply Finset.sum_congr rfl; intro w _
          by_cases hvw : Gp.Adj v w <;> by_cases hb : isBadPair u w <;> simp [hvu, hvw, hb]
        · rw [if_neg hvu]
          symm; apply Finset.sum_eq_zero; intro w _; simp [hvu]
      simp_rw [h1]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro u _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro w _
      by_cases hb : isBadPair u w
      · simp only [if_pos hb, Finset.card_filter]
        apply Finset.sum_congr rfl; intro v _
        have : (Gp.Adj v u ∧ Gp.Adj v w ∧ isBadPair u w) ↔ (Gp.Adj u v ∧ Gp.Adj w v) := by
          simp [hb, Gp.adj_comm]
        simp [this]
      · simp only [if_neg hb]
        apply Finset.sum_eq_zero; intro v _; simp [hb]
    rw [hswap]
    calc ∑ u : W, ∑ w : W, (if isBadPair u w then (Finset.univ.filter fun v : W => Gp.Adj u v ∧ Gp.Adj w v).card else 0)
        ≤ ∑ _u : W, ∑ _w : W, C₀ := by
          apply Finset.sum_le_sum; intro u _
          apply Finset.sum_le_sum; intro w _
          split_ifs with hb
          · exact hb.2
          · exact Nat.zero_le _
      _ = C₀ * N ^ 2 := by simp [N, sq]; ring
  -- Average over v: find v with 3*C₀*N*E + N^2*b2p v + 3*E*p2 v ≤ 12*C₀*N^2*dp v
  have hex_v : ∃ v : W, 3 * C₀ * N * E + N ^ 2 * b2p v + 3 * E * p2 v ≤ 12 * C₀ * N ^ 2 * dp v := by
    by_contra hall
    push Not at hall
    have hne : (Finset.univ : Finset W).Nonempty := Finset.card_pos.mp hNpos
    have hlt_sum := Finset.sum_lt_sum_of_nonempty hne fun v _ => hall v
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hlt_sum
    have hL : 12 * C₀ * N ^ 2 * E ≤ 12 * C₀ * N ^ 2 * ∑ v : W, dp v :=
      Nat.mul_le_mul_left _ hsum_dp
    have hR1 : N * (3 * C₀ * N * E) = 3 * C₀ * N ^ 2 * E := by ring
    have hR2 : N ^ 2 * ∑ v : W, b2p v ≤ 6 * C₀ * N ^ 2 * E := by
      calc N ^ 2 * ∑ v : W, b2p v ≤ N ^ 2 * (6 * C₀ * E) := Nat.mul_le_mul_left _ hsum_b2p
        _ = 6 * C₀ * N ^ 2 * E := by ring
    have hR3 : 3 * E * ∑ v : W, p2 v ≤ 3 * C₀ * N ^ 2 * E := by
      calc 3 * E * ∑ v : W, p2 v ≤ 3 * E * (C₀ * N ^ 2) := Nat.mul_le_mul_left _ hsum_p2
        _ = 3 * C₀ * N ^ 2 * E := by ring
    dsimp [N] at hL hR1 hR2 hR3 hlt_sum
    linarith
  obtain ⟨v, hv⟩ := hex_v
  have hdp_E : E ≤ 4 * N * dp v := by
    have h1 : 3 * C₀ * N * E ≤ 3 * C₀ * N * (4 * N * dp v) := by
      calc 3 * C₀ * N * E ≤ 3 * C₀ * N * E + N ^ 2 * b2p v + 3 * E * p2 v := by omega
        _ ≤ 12 * C₀ * N ^ 2 * dp v := hv
        _ = 3 * C₀ * N * (4 * N * dp v) := by ring
    exact Nat.le_of_mul_le_mul_left h1 (by positivity)
  have hdp_big : 256 * (C₀ + 1) ^ 2 * n ≤ dp v := by
    have h1 : N ^ 2 ≤ 16 * n * N * dp v := by
      calc N ^ 2 ≤ 4 * n * E := hE_turan
        _ ≤ 4 * n * (4 * N * dp v) := Nat.mul_le_mul_left _ hdp_E
        _ = 16 * n * N * dp v := by ring
    have h2 : N ≤ 16 * n * dp v := Nat.le_of_mul_le_mul_left (by rw [sq] at h1; linarith) hNpos
    have h3 : 16 * n * (256 * (C₀ + 1) ^ 2 * n) ≤ 16 * n * dp v := by
      have : 16 * n * (256 * (C₀ + 1) ^ 2 * n) = 4096 * (C₀ + 1) ^ 2 * n ^ 2 := by ring
      dsimp [N] at h2; linarith
    exact Nat.le_of_mul_le_mul_left h3 (by omega)
  have hb2p_v : b2p v ≤ 12 * C₀ * dp v := by
    have h1 : N ^ 2 * b2p v ≤ N ^ 2 * (12 * C₀ * dp v) := by
      calc N ^ 2 * b2p v ≤ 3 * C₀ * N * E + N ^ 2 * b2p v + 3 * E * p2 v := by omega
        _ ≤ 12 * C₀ * N ^ 2 * dp v := hv
        _ = N ^ 2 * (12 * C₀ * dp v) := by ring
    exact Nat.le_of_mul_le_mul_left h1 (by positivity)
  have hp2_v : p2 v ≤ 16 * C₀ * n * dp v := by
    have h1 : 3 * E * p2 v ≤ 12 * C₀ * N ^ 2 * dp v := by omega
    have h2 : 3 * E * p2 v ≤ 3 * E * (16 * C₀ * n * dp v) := by
      calc 3 * E * p2 v ≤ 12 * C₀ * N ^ 2 * dp v := h1
        _ = 12 * C₀ * dp v * N ^ 2 := by ring
        _ ≤ 12 * C₀ * dp v * (4 * n * E) := Nat.mul_le_mul_left _ hE_turan
        _ = 3 * E * (16 * C₀ * n * dp v) := by ring
    exact Nat.le_of_mul_le_mul_left h2 (by positivity)
  -- Good subset A ⊆ Np v
  let badDeg (u : W) : ℕ := ((Np v).filter fun w => isBadPair u w).card
  let A : Finset W := (Np v).filter fun u => 2 * badDeg u + 3 ≤ dp v
  have hA_card : dp v ≤ 2 * A.card := by
    let B := (Np v).filter fun u => ¬ (2 * badDeg u + 3 ≤ dp v)
    have hpart : A.card + B.card = dp v := Finset.card_filter_add_card_filter_not _
    have hB_sum : B.card * (dp v - 2) ≤ 2 * p2 v := by
      calc B.card * (dp v - 2)
          = ∑ _u ∈ B, (dp v - 2) := by simp
        _ ≤ ∑ u ∈ B, 2 * badDeg u := by
            apply Finset.sum_le_sum; intro u hu
            have := (Finset.mem_filter.mp hu).2; omega
        _ = 2 * ∑ u ∈ B, badDeg u := (Finset.mul_sum _ _ _).symm
        _ ≤ 2 * ∑ u ∈ Np v, badDeg u :=
            Nat.mul_le_mul_left 2 (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _))
        _ = 2 * p2 v := rfl
    have hdp_ge_100 : 100 ≤ dp v := by
      have : 100 ≤ 256 * (C₀ + 1) ^ 2 * n := by nlinarith
      omega
    have hhalf : dp v ≤ 2 * (dp v - 2) := by omega
    have hB_bound : B.card * dp v ≤ 64 * C₀ * n * dp v := by
      calc B.card * dp v
          ≤ B.card * (2 * (dp v - 2)) := Nat.mul_le_mul_left _ hhalf
        _ = 2 * (B.card * (dp v - 2)) := by ring
        _ ≤ 2 * (2 * p2 v) := Nat.mul_le_mul_left 2 hB_sum
        _ = 4 * p2 v := by ring
        _ ≤ 4 * (16 * C₀ * n * dp v) := Nat.mul_le_mul_left 4 hp2_v
        _ = 64 * C₀ * n * dp v := by ring
    have hB_le : B.card ≤ 64 * C₀ * n := Nat.le_of_mul_le_mul_right hB_bound (by omega)
    have h64 : 128 * C₀ * n ≤ dp v := by
      have : 128 * C₀ * n ≤ 256 * (C₀ + 1) ^ 2 * n := by
        have h1 : 128 * C₀ ≤ 256 * (C₀ + 1) ^ 2 := by nlinarith
        exact Nat.mul_le_mul_right n h1
      omega
    have h2B : 2 * B.card ≤ dp v := by linarith
    dsimp [A, B, dp] at hpart h2B ⊢
    omega
  have hA_big : 128 * (C₀ + 1) ^ 2 * n ≤ A.card := by linarith
  have hA_2n : 2 * n ≤ A.card := by
    have : 2 ≤ 128 * (C₀ + 1) ^ 2 := by nlinarith
    exact (Nat.mul_le_mul_right n this).trans hA_big
  have hA_turan := turan_indep_two_mul G n A (fun I _ hI => hno ⟨I, hI⟩) hA_2n
  have hA_bad_le : ∑ u ∈ A, (A.filter (Gm.Adj u)).card ≤ 24 * C₀ * A.card := by
    have h1 : ∑ u ∈ A, (A.filter (Gm.Adj u)).card ≤ b2p v := by
      calc ∑ u ∈ A, (A.filter (Gm.Adj u)).card
          ≤ ∑ u ∈ A, ((Np v).filter (Gm.Adj u)).card :=
            Finset.sum_le_sum fun u _ => Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _))
        _ ≤ ∑ u ∈ Np v, ((Np v).filter (Gm.Adj u)).card :=
            Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    calc ∑ u ∈ A, (A.filter (Gm.Adj u)).card
        ≤ 12 * C₀ * dp v := h1.trans hb2p_v
      _ ≤ 12 * C₀ * (2 * A.card) := Nat.mul_le_mul_left _ hA_card
      _ = 24 * C₀ * A.card := by ring
  have hA_strict : ∑ u ∈ A, (A.filter (Gm.Adj u)).card < ∑ u ∈ A, (A.filter (G.Adj u)).card := by
    have h1 : 2 * n * (24 * C₀ * A.card) < A.card ^ 2 := by
      have hApos : 0 < A.card := by omega
      have hlt_c : 48 * C₀ * n < A.card := by
        have : 48 * C₀ < 128 * (C₀ + 1) ^ 2 := by nlinarith
        have : 48 * C₀ * n < 128 * (C₀ + 1) ^ 2 * n := Nat.mul_lt_mul_of_pos_right this (by omega)
        omega
      calc 2 * n * (24 * C₀ * A.card)
          = (48 * C₀ * n) * A.card := by ring
        _ < A.card * A.card := Nat.mul_lt_mul_of_pos_right hlt_c hApos
        _ = A.card ^ 2 := (sq _).symm
    have h2 : 2 * n * ∑ u ∈ A, (A.filter (Gm.Adj u)).card < 2 * n * ∑ u ∈ A, (A.filter (G.Adj u)).card :=
      lt_of_le_of_lt (Nat.mul_le_mul_left _ hA_bad_le) (lt_of_lt_of_le h1 hA_turan)
    exact Nat.lt_of_mul_lt_mul_left h2
  -- Extract a Gp-edge (u₁, u₂) inside A
  have hex_edge : ∃ u₁ ∈ A, ∃ u₂ ∈ A, Gp.Adj u₁ u₂ := by
    by_contra hno_e
    push Not at hno_e
    have hle_sum : ∑ u ∈ A, (A.filter (G.Adj u)).card ≤ ∑ u ∈ A, (A.filter (Gm.Adj u)).card := by
      apply Finset.sum_le_sum; intro u hu
      apply Finset.card_le_card; intro w hw
      obtain ⟨hwA, huw⟩ := Finset.mem_filter.mp hw
      exact Finset.mem_filter.mpr ⟨hwA, huw, hno_e u hu w hwA⟩
    omega
  obtain ⟨u₁, hu₁A, u₂, hu₂A, hu₁u₂⟩ := hex_edge
  have hu₁Np : u₁ ∈ Np v := (Finset.mem_filter.mp hu₁A).1
  have hu₂Np : u₂ ∈ Np v := (Finset.mem_filter.mp hu₂A).1
  have hu₁bad : 2 * badDeg u₁ + 3 ≤ dp v := (Finset.mem_filter.mp hu₁A).2
  have hu₂bad : 2 * badDeg u₂ + 3 ≤ dp v := (Finset.mem_filter.mp hu₂A).2
  have hu₁ne₂ : u₁ ≠ u₂ := Gp.ne_of_adj hu₁u₂
  -- Pick w ∈ Np v \ {u₁, u₂} such that neither (u₁, w) nor (u₂, w) is bad
  let badW := ((Np v).filter fun w => isBadPair u₁ w) ∪ ((Np v).filter fun w => isBadPair u₂ w) ∪ {u₁, u₂}
  have hbadW_lt : badW.card < (Np v).card := by
    calc badW.card
        ≤ (((Np v).filter fun w => isBadPair u₁ w) ∪ ((Np v).filter fun w => isBadPair u₂ w)).card +
            ({u₁, u₂} : Finset W).card := Finset.card_union_le _ _
      _ ≤ badDeg u₁ + badDeg u₂ + 2 := by
          have h1 := Finset.card_union_le ((Np v).filter fun w => isBadPair u₁ w)
            ((Np v).filter fun w => isBadPair u₂ w)
          have h2 : ({u₁, u₂} : Finset W).card = 2 := Finset.card_pair hu₁ne₂
          dsimp [badDeg]; omega
      _ < dp v := by omega
  have hw_ex : (Np v \ badW).Nonempty := by
    apply Finset.card_pos.mp
    have := Finset.card_sdiff_add_card_inter (Np v) badW
    have hinter : (Np v ∩ badW).card ≤ badW.card := Finset.card_le_card Finset.inter_subset_right
    omega
  obtain ⟨w, hwmem⟩ := hw_ex
  have hwNp : w ∈ Np v := (Finset.mem_sdiff.mp hwmem).1
  have hwnot : w ∉ badW := (Finset.mem_sdiff.mp hwmem).2
  have hwu₁ : w ≠ u₁ := fun h => hwnot (Finset.mem_union_right _ (by simp [h]))
  have hwu₂ : w ≠ u₂ := fun h => hwnot (Finset.mem_union_right _ (by simp [h]))
  have hgood₁ : C₀ < (Finset.univ.filter fun z : W => Gp.Adj u₁ z ∧ Gp.Adj w z).card := by
    by_contra hle
    exact hwnot (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_filter.mpr ⟨hwNp, hwu₁.symm, Nat.le_of_not_lt hle⟩)))
  have hgood₂ : C₀ < (Finset.univ.filter fun z : W => Gp.Adj u₂ z ∧ Gp.Adj w z).card := by
    by_contra hle
    exact hwnot (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_filter.mpr ⟨hwNp, hwu₂.symm, Nat.le_of_not_lt hle⟩)))
  -- Pick z₁ ∈ N_+(u₁, w) \ {v, u₁, u₂, w} and z₂ ∈ N_+(u₂, w) \ {v, u₁, u₂, w, z₁}
  have hz₁_ex : ((Finset.univ.filter fun z : W => Gp.Adj u₁ z ∧ Gp.Adj w z) \ {v, u₁, u₂, w}).Nonempty := by
    apply Finset.card_pos.mp
    have := Finset.card_sdiff_add_card_inter (Finset.univ.filter fun z : W => Gp.Adj u₁ z ∧ Gp.Adj w z) {v, u₁, u₂, w}
    have h4 : ({v, u₁, u₂, w} : Finset W).card ≤ 4 := by
      exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
        ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right (Finset.card_insert_le _ _) 1)) 1)
    have hinter : ((Finset.univ.filter fun z : W => Gp.Adj u₁ z ∧ Gp.Adj w z) ∩ {v, u₁, u₂, w}).card ≤ 4 :=
      (Finset.card_le_card Finset.inter_subset_right).trans h4
    omega
  obtain ⟨z₁, hz₁mem⟩ := hz₁_ex
  have hz₁adj := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hz₁mem).1).2
  have hz₁not := (Finset.mem_sdiff.mp hz₁mem).2
  have hz₂_ex : ((Finset.univ.filter fun z : W => Gp.Adj u₂ z ∧ Gp.Adj w z) \ {v, u₁, u₂, w, z₁}).Nonempty := by
    apply Finset.card_pos.mp
    have := Finset.card_sdiff_add_card_inter (Finset.univ.filter fun z : W => Gp.Adj u₂ z ∧ Gp.Adj w z) {v, u₁, u₂, w, z₁}
    have h5 : ({v, u₁, u₂, w, z₁} : Finset W).card ≤ 5 := by
      exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
        ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right
          ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right (Finset.card_insert_le _ _) 1)) 1)) 1)
    have hinter : ((Finset.univ.filter fun z : W => Gp.Adj u₂ z ∧ Gp.Adj w z) ∩ {v, u₁, u₂, w, z₁}).card ≤ 5 :=
      (Finset.card_le_card Finset.inter_subset_right).trans h5
    omega
  obtain ⟨z₂, hz₂mem⟩ := hz₂_ex
  have hz₂adj := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hz₂mem).1).2
  have hz₂not := (Finset.mem_sdiff.mp hz₂mem).2
  have hvu₁ : Gp.Adj v u₁ := (Finset.mem_filter.mp hu₁Np).2
  have hvu₂ : Gp.Adj v u₂ := (Finset.mem_filter.mp hu₂Np).2
  have hvw : Gp.Adj v w := (Finset.mem_filter.mp hwNp).2
  have hcard6 : ({v, u₁, u₂, w, z₁, z₂} : Finset W).card = 6 := by
    have h1 : v ≠ u₁ := Gp.ne_of_adj hvu₁
    have h2 : v ≠ u₂ := Gp.ne_of_adj hvu₂
    have h3 : v ≠ w := Gp.ne_of_adj hvw
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz₁not hz₂not
    simp [Finset.card_insert_of_notMem, h1, h2, h3, hu₁ne₂, hwu₁.symm, hwu₂.symm,
      Ne.symm hz₁not.1, Ne.symm hz₁not.2.1, Ne.symm hz₁not.2.2.1, Ne.symm hz₁not.2.2.2,
      Ne.symm hz₂not.1, Ne.symm hz₂not.2.1, Ne.symm hz₂not.2.2.1, Ne.symm hz₂not.2.2.2.1, Ne.symm hz₂not.2.2.2.2]
  exact ⟨v, u₁, u₂, w, z₁, z₂, hcard6, hvu₁, hvu₂, hvw, hu₁u₂, hz₁adj.2, hz₁adj.1.symm, hz₂adj.2, hz₂adj.1.symm⟩

/-- Case 2 (`H_2`): find 6 distinct vertices `v₁, v₂, u₁, u₂, u₃, w` forming `H_2` in `G_+`. -/
lemma find_H2_in_Gp {W : Type} [Fintype W] [DecidableEq W]
    (G Gp : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel Gp.Adj]
    (C₀ n : ℕ) (hC₀ : 10 ≤ C₀) (hn : 1 ≤ n)
    (hno : ¬ ∃ I : Finset W, Gᶜ.IsNClique n I)
    (hgood_edges : (cliques G 2).card ≤ 2 * (cliques Gp 2).card)
    (hNbig : 4096 * (C₀ + 1) ^ 2 * n ^ 2 ≤ Fintype.card W) :
    ∃ v₁ v₂ u₁ u₂ u₃ w : W,
      ({v₁, v₂, u₁, u₂, u₃, w} : Finset W).card = 6 ∧
      Gp.Adj v₁ u₁ ∧ Gp.Adj v₁ u₂ ∧ Gp.Adj v₁ u₃ ∧
      Gp.Adj v₂ u₁ ∧ Gp.Adj v₂ u₂ ∧ Gp.Adj v₂ u₃ ∧
      Gp.Adj u₁ w ∧ Gp.Adj w u₂ := by
  classical
  let N := Fintype.card W
  let E := (cliques G 2).card
  have h2n : 2 * n ≤ N := by
    have h1 : 2 ≤ 4096 * (C₀ + 1) ^ 2 := by nlinarith
    have h2 : n ≤ n ^ 2 := Nat.le_self_pow (by omega) n
    exact (Nat.mul_le_mul h1 h2).trans hNbig
  have hNpos : 0 < N := by omega
  have hE_turan : N ^ 2 ≤ 4 * n * E := by
    have ht := turan_indep_two_mul G n Finset.univ (fun I _ hI => hno ⟨I, hI⟩) (by simpa [N] using h2n)
    rw [Finset.card_univ, ← two_mul_cliques_two_card G] at ht
    dsimp [N, E]; linarith
  let dp (u : W) : ℕ := (Finset.univ.filter (Gp.Adj u)).card
  have hsum_dp : E ≤ ∑ u : W, dp u := by
    have := two_mul_cliques_two_card Gp; dsimp [dp, E]; omega
  let pairs := (Finset.univ : Finset (W × W)).filter fun p => p.1 ≠ p.2
  have hpairs_le : pairs.card ≤ N ^ 2 := by
    calc pairs.card ≤ (Finset.univ : Finset (W × W)).card := Finset.card_le_card (Finset.filter_subset _ _)
      _ = N ^ 2 := by simp [N, sq]
  let A (p : W × W) : Finset W := Finset.univ.filter fun u : W => Gp.Adj p.1 u ∧ Gp.Adj p.2 u
  let isBadPair (u₁ u₂ : W) : Prop :=
    u₁ ≠ u₂ ∧ (Finset.univ.filter fun z : W => Gp.Adj u₁ z ∧ Gp.Adj u₂ z).card ≤ C₀
  let P (p : W × W) : Finset (W × W) :=
    (A p ×ˢ A p).filter fun q => isBadPair q.1 q.2
  -- Double count ∑_{p ∈ pairs} (A p).card = ∑ u, dp u * (dp u - 1)
  have hsum_A : ∑ p ∈ pairs, (A p).card = ∑ u : W, dp u * (dp u - 1) := by
    have h1 : ∀ p ∈ pairs, (A p).card = ∑ u : W, if Gp.Adj p.1 u ∧ Gp.Adj p.2 u then 1 else 0 := by
      intro p _; dsimp [A]; rw [Finset.card_filter]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    apply Finset.sum_congr rfl; intro u _
    rw [← Finset.card_filter]
    let Nu := Finset.univ.filter (Gp.Adj u)
    have hbij : (pairs.filter fun p => Gp.Adj p.1 u ∧ Gp.Adj p.2 u) =
        Nu.biUnion fun v₁ => (Nu.erase v₁).image fun v₂ => (v₁, v₂) := by
      ext ⟨v₁, v₂⟩
      simp only [Finset.mem_filter, pairs, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_image, Finset.mem_erase, Nu, Prod.mk.injEq]
      constructor
      · rintro ⟨hne, h1, h2⟩
        exact ⟨v₁, h1.symm, v₂, ⟨hne.symm, h2.symm⟩, rfl, rfl⟩
      · rintro ⟨a, ha, b, ⟨hba, hb⟩, rfl, rfl⟩
        exact ⟨hba.symm, ha.symm, hb.symm⟩
    rw [hbij, Finset.card_biUnion]
    · have : ∀ v₁ ∈ Nu, ((Nu.erase v₁).image fun v₂ => (v₁, v₂)).card = dp u - 1 := by
        intro v₁ hv₁
        rw [Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).2), Finset.card_erase_of_mem hv₁]
      rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul]
    · intro v₁ _ v₂ _ hne
      exact Finset.disjoint_left.mpr fun p hp1 hp2 => by
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hp1
        obtain ⟨_, _, h2⟩ := Finset.mem_image.mp hp2
        exact hne (Prod.mk.inj h2).1.symm
  -- Lower bound ∑_{p ∈ pairs} (A p).card using Cauchy-Schwarz
  have hsum_A_lb : (C₀ ^ 2 + 4) * N ^ 2 ≤ ∑ p ∈ pairs, (A p).card := by
    have hcs := nat_sq_sum_le_card_mul_sum_sq (Finset.univ : Finset W) dp
    rw [Finset.card_univ] at hcs
    have hsq_eq : ∑ u : W, dp u ^ 2 = ∑ u : W, dp u * (dp u - 1) + ∑ u : W, dp u := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro u _
      cases h : dp u with
      | zero => simp
      | succ k => simp [sq]; ring
    have hdp_le_N2 : ∑ u : W, dp u ≤ N ^ 2 := by
      calc ∑ u : W, dp u ≤ ∑ _u : W, N := Finset.sum_le_sum fun u _ =>
            (Finset.card_le_card (Finset.filter_subset _ _)).trans (by simp [N])
        _ = N ^ 2 := by simp [N, sq]
    have hE2 : 4096 * (C₀ + 1) ^ 2 * N ^ 3 ≤ 16 * E ^ 2 := by
      have h1 : N ^ 4 ≤ 16 * n ^ 2 * E ^ 2 := by
        have hsq := Nat.pow_le_pow_left hE_turan 2
        calc N ^ 4 = (N ^ 2) ^ 2 := by ring
          _ ≤ (4 * n * E) ^ 2 := hsq
          _ = 16 * n ^ 2 * E ^ 2 := by ring
      have h2 : n ^ 2 * (4096 * (C₀ + 1) ^ 2 * N ^ 3) ≤ n ^ 2 * (16 * E ^ 2) := by
        calc n ^ 2 * (4096 * (C₀ + 1) ^ 2 * N ^ 3)
            = (4096 * (C₀ + 1) ^ 2 * n ^ 2) * N ^ 3 := by ring
          _ ≤ N * N ^ 3 := Nat.mul_le_mul_right _ hNbig
          _ = N ^ 4 := by ring
          _ ≤ 16 * n ^ 2 * E ^ 2 := h1
          _ = n ^ 2 * (16 * E ^ 2) := by ring
      exact Nat.le_of_mul_le_mul_left h2 (by positivity)
    have h3 : 16 * E ^ 2 ≤ 16 * (N * ∑ u : W, dp u * (dp u - 1) + N ^ 3) := by
      have h1 : E ^ 2 ≤ (∑ u : W, dp u) ^ 2 := Nat.pow_le_pow_left hsum_dp 2
      have h2 : (∑ u : W, dp u) ^ 2 ≤ N * (∑ u : W, dp u * (dp u - 1) + ∑ u : W, dp u) := by
        rw [← hsq_eq]; exact hcs
      have h3' : N * ∑ u : W, dp u ≤ N ^ 3 := by
        calc N * ∑ u : W, dp u ≤ N * N ^ 2 := Nat.mul_le_mul_left N hdp_le_N2
          _ = N ^ 3 := by ring
      nlinarith
    have h4 : 16 * N * ((C₀ ^ 2 + 4) * N ^ 2) ≤ 16 * N * ∑ u : W, dp u * (dp u - 1) := by
      have hc : 16 * (C₀ ^ 2 + 4) + 16 ≤ 4096 * (C₀ + 1) ^ 2 := by nlinarith
      have h5 : (16 * (C₀ ^ 2 + 4) + 16) * N ^ 3 ≤ 4096 * (C₀ + 1) ^ 2 * N ^ 3 :=
        Nat.mul_le_mul_right _ hc
      have h6 : 16 * N * ((C₀ ^ 2 + 4) * N ^ 2) + 16 * N ^ 3 = (16 * (C₀ ^ 2 + 4) + 16) * N ^ 3 := by ring
      linarith
    rw [hsum_A]
    exact Nat.le_of_mul_le_mul_left h4 (by positivity)
  -- Upper bound ∑_{p ∈ pairs} (P p).card ≤ C₀^2 * N^2
  have hsum_P_ub : ∑ p ∈ pairs, (P p).card ≤ C₀ ^ 2 * N ^ 2 := by
    have h1 : ∀ p ∈ pairs, (P p).card = ∑ q : W × W,
        if isBadPair q.1 q.2 ∧ Gp.Adj p.1 q.1 ∧ Gp.Adj p.2 q.1 ∧ Gp.Adj p.1 q.2 ∧ Gp.Adj p.2 q.2 then 1 else 0 := by
      intro p _
      dsimp [P]
      rw [Finset.card_filter]
      rw [← Finset.sum_subset (Finset.subset_univ (A p ×ˢ A p))]
      · apply Finset.sum_congr rfl; intro q hq
        obtain ⟨hq1, hq2⟩ := Finset.mem_product.mp hq
        have ha1 := (Finset.mem_filter.mp hq1).2
        have ha2 := (Finset.mem_filter.mp hq2).2
        simp [ha1, ha2]
      · intro q _ hqnot
        simp only [Finset.mem_product, A, Finset.mem_filter, Finset.mem_univ, true_and] at hqnot
        have : ¬ (isBadPair q.1 q.2 ∧ Gp.Adj p.1 q.1 ∧ Gp.Adj p.2 q.1 ∧ Gp.Adj p.1 q.2 ∧ Gp.Adj p.2 q.2) := by
          rintro ⟨_, h1, h2, h3, h4⟩; exact hqnot ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
        rw [if_neg this]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    calc ∑ q : W × W, ∑ p ∈ pairs,
          (if isBadPair q.1 q.2 ∧ Gp.Adj p.1 q.1 ∧ Gp.Adj p.2 q.1 ∧ Gp.Adj p.1 q.2 ∧ Gp.Adj p.2 q.2 then 1 else 0)
        ≤ ∑ _q : W × W, C₀ ^ 2 := by
          apply Finset.sum_le_sum; intro q _
          by_cases hb : isBadPair q.1 q.2
          · rw [← Finset.card_filter]
            let Cq := Finset.univ.filter fun z : W => Gp.Adj q.1 z ∧ Gp.Adj q.2 z
            have hsub : (pairs.filter fun p => isBadPair q.1 q.2 ∧
                Gp.Adj p.1 q.1 ∧ Gp.Adj p.2 q.1 ∧ Gp.Adj p.1 q.2 ∧ Gp.Adj p.2 q.2) ⊆ Cq ×ˢ Cq := by
              intro p hp
              have h2 := (Finset.mem_filter.mp hp).2.2
              exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2.1.symm, h2.2.2.1.symm⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2.2.1.symm, h2.2.2.2.symm⟩⟩
            calc (pairs.filter _).card ≤ (Cq ×ˢ Cq).card := Finset.card_le_card hsub
              _ = Cq.card ^ 2 := by rw [Finset.card_product, sq]
              _ ≤ C₀ ^ 2 := Nat.pow_le_pow_left hb.2 2
          · have h0 : ∑ p ∈ pairs, (if isBadPair q.1 q.2 ∧
                Gp.Adj p.1 q.1 ∧ Gp.Adj p.2 q.1 ∧ Gp.Adj p.1 q.2 ∧ Gp.Adj p.2 q.2 then 1 else 0) = 0 :=
              Finset.sum_eq_zero fun p _ => if_neg fun h => hb h.1
            rw [h0]; exact Nat.zero_le _
      _ = C₀ ^ 2 * N ^ 2 := by simp [N, sq]; ring
  -- Pigeonhole over p ∈ pairs: some p has (P p).card + 3 ≤ (A p).card
  have hpairs_ne : pairs.Nonempty := by
    have hN2 : 2 ≤ N := by omega
    have : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨a, b, hab⟩ := exists_pair_ne W
    exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩⟩
  have hex_p : ∃ p ∈ pairs, (P p).card + 3 ≤ (A p).card := by
    by_contra hall
    push Not at hall
    have hlt := Finset.sum_lt_sum_of_nonempty hpairs_ne hall
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul] at hlt
    have : pairs.card * 3 ≤ 3 * N ^ 2 := by nlinarith
    linarith
  obtain ⟨⟨v₁, v₂⟩, hp_mem, hp_good⟩ := hex_p
  have hv₁v₂ : v₁ ≠ v₂ := (Finset.mem_filter.mp hp_mem).2
  -- Delete Prod.fst of every bad pair in P (v₁, v₂)
  let A' := A (v₁, v₂) \ (P (v₁, v₂)).image Prod.fst
  have hA'_card : 3 ≤ A'.card := by
    have h1 := Finset.card_sdiff_add_card_inter (A (v₁, v₂)) ((P (v₁, v₂)).image Prod.fst)
    have h2 : (A (v₁, v₂) ∩ (P (v₁, v₂)).image Prod.fst).card ≤ (P (v₁, v₂)).card :=
      (Finset.card_le_card Finset.inter_subset_right).trans Finset.card_image_le
    dsimp [A']
    omega
  obtain ⟨u₁, hu₁, u₂, hu₂, u₃, hu₃, h12, h13, h23⟩ :
      ∃ u₁ ∈ A', ∃ u₂ ∈ A', ∃ u₃ ∈ A', u₁ ≠ u₂ ∧ u₁ ≠ u₃ ∧ u₂ ≠ u₃ := by
    obtain ⟨u₁, hu₁⟩ := Finset.card_pos.mp (by omega : 0 < A'.card)
    have hc1 : 2 ≤ (A'.erase u₁).card := by rw [Finset.card_erase_of_mem hu₁]; omega
    obtain ⟨u₂, hu₂⟩ := Finset.card_pos.mp (by omega : 0 < (A'.erase u₁).card)
    have hc2 : 1 ≤ ((A'.erase u₁).erase u₂).card := by rw [Finset.card_erase_of_mem hu₂]; omega
    obtain ⟨u₃, hu₃⟩ := Finset.card_pos.mp (by omega : 0 < ((A'.erase u₁).erase u₂).card)
    exact ⟨u₁, hu₁, u₂, (Finset.mem_erase.mp hu₂).2, u₃,
      (Finset.mem_erase.mp (Finset.mem_erase.mp hu₃).2).2,
      (Finset.mem_erase.mp hu₂).1.symm,
      (Finset.mem_erase.mp (Finset.mem_erase.mp hu₃).2).1.symm,
      (Finset.mem_erase.mp hu₃).1.symm⟩
  have hu₁A : u₁ ∈ A (v₁, v₂) := (Finset.mem_sdiff.mp hu₁).1
  have hu₂A : u₂ ∈ A (v₁, v₂) := (Finset.mem_sdiff.mp hu₂).1
  have hu₃A : u₃ ∈ A (v₁, v₂) := (Finset.mem_sdiff.mp hu₃).1
  have hu₁not : u₁ ∉ (P (v₁, v₂)).image Prod.fst := (Finset.mem_sdiff.mp hu₁).2
  have hgood_u₁u₂ : C₀ < (Finset.univ.filter fun z : W => Gp.Adj u₁ z ∧ Gp.Adj u₂ z).card := by
    by_contra hle
    apply hu₁not
    exact Finset.mem_image.mpr ⟨(u₁, u₂), Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨hu₁A, hu₂A⟩, h12, Nat.le_of_not_lt hle⟩, rfl⟩
  have hw_ex : ((Finset.univ.filter fun z : W => Gp.Adj u₁ z ∧ Gp.Adj u₂ z) \ {v₁, v₂, u₁, u₂, u₃}).Nonempty := by
    apply Finset.card_pos.mp
    have := Finset.card_sdiff_add_card_inter
      (Finset.univ.filter fun z : W => Gp.Adj u₁ z ∧ Gp.Adj u₂ z) {v₁, v₂, u₁, u₂, u₃}
    have h5 : ({v₁, v₂, u₁, u₂, u₃} : Finset W).card ≤ 5 :=
      (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
        ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right
          ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right (Finset.card_insert_le _ _) 1)) 1)) 1)
    have hinter : ((Finset.univ.filter fun z : W => Gp.Adj u₁ z ∧ Gp.Adj u₂ z) ∩ {v₁, v₂, u₁, u₂, u₃}).card ≤ 5 :=
      (Finset.card_le_card Finset.inter_subset_right).trans h5
    omega
  obtain ⟨w, hwmem⟩ := hw_ex
  have hwadj := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hwmem).1).2
  have hwnot := (Finset.mem_sdiff.mp hwmem).2
  have h1 := (Finset.mem_filter.mp hu₁A).2
  have h2 := (Finset.mem_filter.mp hu₂A).2
  have h3 := (Finset.mem_filter.mp hu₃A).2
  have hcard6 : ({v₁, v₂, u₁, u₂, u₃, w} : Finset W).card = 6 := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hwnot
    simp [Finset.card_insert_of_notMem, hv₁v₂,
      Gp.ne_of_adj h1.1, Gp.ne_of_adj h2.1, Gp.ne_of_adj h3.1,
      Gp.ne_of_adj h1.2, Gp.ne_of_adj h2.2, Gp.ne_of_adj h3.2,
      h12, h13, h23,
      Ne.symm hwnot.1, Ne.symm hwnot.2.1, Ne.symm hwnot.2.2.1, Ne.symm hwnot.2.2.2.1, Ne.symm hwnot.2.2.2.2]
  exact ⟨v₁, v₂, u₁, u₂, u₃, w, hcard6, h1.1, h2.1, h3.1, h1.2, h2.2, h3.2, hwadj.1, hwadj.2.symm⟩

/-- Case 3 (`H_3`): find either a `K_4` in `G` with a `G_+` edge, a `K_4^*` in `G_+`, or an `H_3`
with 7 edges in `G_+` and 1 edge in `G`. -/
lemma find_H3_skeleton {W : Type} [Fintype W] [DecidableEq W]
    (G Gp : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel Gp.Adj]
    (hGp_le : Gp ≤ G) (C₀ n : ℕ) (hC₀ : 10 ≤ C₀) (hn : 1 ≤ n)
    (hno : ¬ ∃ I : Finset W, Gᶜ.IsNClique n I)
    (hGp : ∀ u v, Gp.Adj u v → C₀ ≤ (Finset.univ.filter fun z : W => Gp.Adj u z ∧ Gp.Adj v z).card)
    (hgood_edges : (cliques G 2).card ≤ 2 * (cliques Gp 2).card)
    (hNbig : 4096 * (C₀ + 1) ^ 2 * n ^ 2 ≤ Fintype.card W) :
    (∃ a b c d : W, ({a, b, c, d} : Finset W).card = 4 ∧
      Gp.Adj a b ∧ G.Adj a c ∧ G.Adj a d ∧ G.Adj b c ∧ G.Adj b d ∧ G.Adj c d) ∨
    (∃ a b c d x : W, ({a, b, c, d, x} : Finset W).card = 5 ∧
      Gp.Adj a c ∧ Gp.Adj a d ∧ Gp.Adj b c ∧ Gp.Adj b d ∧ Gp.Adj c d ∧
      Gp.Adj a x ∧ Gp.Adj x b) ∨
    (∃ a b c d x y : W, ({a, b, c, d, x, y} : Finset W).card = 6 ∧
      Gp.Adj a c ∧ Gp.Adj a d ∧ Gp.Adj b c ∧ Gp.Adj b d ∧ Gp.Adj c d ∧
      Gp.Adj a x ∧ Gp.Adj x y ∧ G.Adj y b) := by
  classical
  let N := Fintype.card W
  let E := (cliques G 2).card
  have h2n : 2 * n ≤ N := by
    have h1 : 2 ≤ 4096 * (C₀ + 1) ^ 2 := by nlinarith
    have h2 : n ≤ n ^ 2 := Nat.le_self_pow (by omega) n
    exact (Nat.mul_le_mul h1 h2).trans hNbig
  have hNpos : 0 < N := by omega
  have hE_turan : N ^ 2 ≤ 4 * n * E := by
    have ht := turan_indep_two_mul G n Finset.univ (fun I _ hI => hno ⟨I, hI⟩) (by simpa [N] using h2n)
    rw [Finset.card_univ, ← two_mul_cliques_two_card G] at ht
    dsimp [N, E]; linarith
  -- For each vertex v, let D v be the set of pairs (e, u) where e ∈ cliques Gp 2, v, u are common
  -- Gp-neighbors of e, and u ≠ v
  let commonOf (e : Finset W) : Finset W := Finset.univ.filter fun z : W => ∀ w ∈ e, Gp.Adj w z
  let D (v : W) : Finset (Finset W × W) :=
    (cliques Gp 2).biUnion fun e =>
      if v ∈ commonOf e then ((commonOf e).erase v).image fun u => (e, u) else ∅
  have hsum_D : 2 * (cliques Gp 2).card ≤ ∑ v : W, (D v).card := by
    have h1 : ∀ v : W, (D v).card = ∑ e ∈ cliques Gp 2,
        if v ∈ commonOf e then ((commonOf e).erase v).card else 0 := by
      intro v
      dsimp [D]
      rw [Finset.card_biUnion]
      · apply Finset.sum_congr rfl; intro e _
        split_ifs
        · exact Finset.card_image_of_injective _ fun a b h => (Prod.mk.inj h).2
        · simp
      · intro e₁ _ e₂ _ hne
        exact Finset.disjoint_left.mpr fun p hp1 hp2 => by
          by_cases hc1 : v ∈ commonOf e₁ <;> by_cases hc2 : v ∈ commonOf e₂ <;>
            simp only [hc1, hc2, ite_true, ite_false] at hp1 hp2
          · obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hp1
            obtain ⟨_, _, h2⟩ := Finset.mem_image.mp hp2
            exact hne (Prod.mk.inj h2).1.symm
          · exact Finset.notMem_empty _ hp2
          · exact Finset.notMem_empty _ hp1
          · exact Finset.notMem_empty _ hp1
    rw [Finset.sum_congr rfl (fun v _ => h1 v), Finset.sum_comm]
    calc 2 * (cliques Gp 2).card = ∑ _e ∈ cliques Gp 2, 2 := by simp [mul_comm]
      _ ≤ ∑ e ∈ cliques Gp 2, ∑ v : W, (if v ∈ commonOf e then ((commonOf e).erase v).card else 0) := by
          apply Finset.sum_le_sum; intro e he
          have he' : Gp.IsNClique 2 e := by
            simp only [cliques, Finset.mem_filter, Finset.mem_univ, true_and] at he; exact he
          obtain ⟨c, d, hcd, rfl⟩ := Finset.card_eq_two.mp he'.card_eq
          have hcd_adj : Gp.Adj c d := he'.isClique (Finset.mem_insert_self _ _)
            (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) hcd
          have hcomm_eq : commonOf {c, d} = Finset.univ.filter fun z : W => Gp.Adj c z ∧ Gp.Adj d z := by
            ext z; simp [commonOf]
          have hcomm_ge : 10 ≤ (commonOf {c, d}).card := hC₀.trans (hcomm_eq ▸ hGp c d hcd_adj)
          rw [← Finset.sum_filter]
          have hfilt : (Finset.univ : Finset W).filter (fun v => v ∈ commonOf {c, d}) = commonOf {c, d} := by
            ext v; simp
          rw [hfilt]
          have hterm : ∀ v ∈ commonOf {c, d}, ((commonOf {c, d}).erase v).card = (commonOf {c, d}).card - 1 :=
            fun v hv => Finset.card_erase_of_mem hv
          rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
          have hsub : 9 ≤ (commonOf {c, d}).card - 1 := by omega
          nlinarith
  have hex_v : ∃ v : W, n ≤ (D v).card := by
    by_contra hall
    push Not at hall
    have hsum_lt : ∑ v : W, (D v).card < N * n := by
      have hne : (Finset.univ : Finset W).Nonempty := Finset.card_pos.mp hNpos
      calc ∑ v : W, (D v).card < ∑ _v : W, n := Finset.sum_lt_sum_of_nonempty hne fun v _ => hall v
        _ = N * n := by simp [N]
    have h1 : E < N * n := lt_of_le_of_lt (hgood_edges.trans hsum_D) hsum_lt
    have h2 : N ^ 2 < 4 * N * n ^ 2 := by nlinarith
    have h3 : N < 4 * n ^ 2 := Nat.lt_of_mul_lt_mul_left (by rw [sq] at h2; linarith : N * N < N * (4 * n ^ 2))
    have h4 : 4 * n ^ 2 ≤ 4096 * (C₀ + 1) ^ 2 * n ^ 2 := Nat.mul_le_mul_right _ (by nlinarith)
    dsimp [N] at h3; omega
  obtain ⟨v, hvD⟩ := hex_v
  have hD_spec : ∀ p ∈ D v, p.1 ∈ cliques Gp 2 ∧ v ∈ commonOf p.1 ∧ p.2 ∈ commonOf p.1 ∧ p.2 ≠ v := by
    intro ⟨e, u⟩ hp
    obtain ⟨e', he', hp'⟩ := Finset.mem_biUnion.mp hp
    split_ifs at hp' with hv_in
    · obtain ⟨u', hu', hEq⟩ := Finset.mem_image.mp hp'
      simp only [Prod.mk.injEq] at hEq
      rcases hEq with ⟨heq, hueq⟩
      rw [← heq, ← hueq]
      exact ⟨he', hv_in, (Finset.mem_erase.mp hu').2, (Finset.mem_erase.mp hu').1⟩
    · simp at hp'
  -- Subcase 1: some (e, u) ∈ D v has G.Adj v u
  by_cases hsub1 : ∃ p ∈ D v, G.Adj v p.2
  · obtain ⟨⟨e, u⟩, hp, hvu⟩ := hsub1
    obtain ⟨he, hv_in, hu_in, huv⟩ := hD_spec (e, u) hp
    have he' : Gp.IsNClique 2 e := by
      simp only [cliques, Finset.mem_filter, Finset.mem_univ, true_and] at he; exact he
    obtain ⟨c, d, hcd, rfl⟩ := Finset.card_eq_two.mp he'.card_eq
    have hcd_adj : Gp.Adj c d := he'.isClique (Finset.mem_insert_self _ _)
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) hcd
    have hvc : Gp.Adj c v := (Finset.mem_filter.mp hv_in).2 c (Finset.mem_insert_self _ _)
    have hvd : Gp.Adj d v := (Finset.mem_filter.mp hv_in).2 d (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    have huc : Gp.Adj c u := (Finset.mem_filter.mp hu_in).2 c (Finset.mem_insert_self _ _)
    have hud : Gp.Adj d u := (Finset.mem_filter.mp hu_in).2 d (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    left
    refine ⟨v, c, d, u, ?_, hvc.symm, hGp_le hvd.symm, hvu, hGp_le hcd_adj, hGp_le huc, hGp_le hud⟩
    simp [Finset.card_insert_of_notMem, Gp.ne_of_adj hvc.symm, Gp.ne_of_adj hvd.symm, huv.symm,
      hcd, Gp.ne_of_adj huc, Gp.ne_of_adj hud]
  · push Not at hsub1
    -- Subcase 2: two distinct elements of D v share the same u
    by_cases hsub2 : ∃ p₁ ∈ D v, ∃ p₂ ∈ D v, p₁ ≠ p₂ ∧ p₁.2 = p₂.2
    · obtain ⟨⟨e₁, u⟩, hp₁, ⟨e₂, u'⟩, hp₂, hne, hu_eq⟩ := hsub2
      dsimp at hu_eq; subst hu_eq
      have he_ne : e₁ ≠ e₂ := fun h => hne (by subst h; rfl)
      obtain ⟨he₁, hv₁, hu₁, huv⟩ := hD_spec (e₁, u) hp₁
      obtain ⟨he₂, hv₂, hu₂, _⟩ := hD_spec (e₂, u) hp₂
      have he₁' : Gp.IsNClique 2 e₁ := by
        simp only [cliques, Finset.mem_filter, Finset.mem_univ, true_and] at he₁; exact he₁
      have he₂' : Gp.IsNClique 2 e₂ := by
        simp only [cliques, Finset.mem_filter, Finset.mem_univ, true_and] at he₂; exact he₂
      have hex_x : (e₂ \ e₁).Nonempty := by
        by_contra hemp
        have hsub : e₂ ⊆ e₁ := Finset.sdiff_eq_empty_iff_subset.mp (Finset.not_nonempty_iff_eq_empty.mp hemp)
        exact he_ne (Finset.eq_of_subset_of_card_le hsub (by rw [he₁'.card_eq, he₂'.card_eq])).symm
      obtain ⟨x, hxmem⟩ := hex_x
      have hxe₂ : x ∈ e₂ := (Finset.mem_sdiff.mp hxmem).1
      have hxne₁ : x ∉ e₁ := (Finset.mem_sdiff.mp hxmem).2
      obtain ⟨c, d, hcd, rfl⟩ := Finset.card_eq_two.mp he₁'.card_eq
      have hcd_adj : Gp.Adj c d := he₁'.isClique (Finset.mem_insert_self _ _)
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) hcd
      have hvc : Gp.Adj c v := (Finset.mem_filter.mp hv₁).2 c (Finset.mem_insert_self _ _)
      have hvd : Gp.Adj d v := (Finset.mem_filter.mp hv₁).2 d (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      have huc : Gp.Adj c u := (Finset.mem_filter.mp hu₁).2 c (Finset.mem_insert_self _ _)
      have hud : Gp.Adj d u := (Finset.mem_filter.mp hu₁).2 d (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      have hvx : Gp.Adj x v := (Finset.mem_filter.mp hv₂).2 x hxe₂
      have hux : Gp.Adj x u := (Finset.mem_filter.mp hu₂).2 x hxe₂
      have hxc : x ≠ c := fun h => hxne₁ (by simp [h])
      have hxd : x ≠ d := fun h => hxne₁ (by simp [h])
      right; left
      refine ⟨v, u, c, d, x, ?_, hvc.symm, hvd.symm, huc.symm, hud.symm, hcd_adj, hvx.symm, hux⟩
      simp [Finset.card_insert_of_notMem, huv.symm, Gp.ne_of_adj hvc.symm, Gp.ne_of_adj hvd.symm,
        Gp.ne_of_adj hvx.symm, Gp.ne_of_adj huc.symm, Gp.ne_of_adj hud.symm, Gp.ne_of_adj hux.symm,
        hcd, hxc.symm, hxd.symm]
    · -- Subcase 3: Prod.snd is injective on D v, so U = (D v).image Prod.snd has card ≥ n
      push Not at hsub2
      let U := (D v).image Prod.snd
      have hU_card : U.card = (D v).card := Finset.card_image_of_injOn fun p₁ hp₁ p₂ hp₂ hEq => by
        by_contra hne; exact hsub2 p₁ hp₁ p₂ hp₂ hne hEq
      have hU_not_indep : ¬ Gᶜ.IsClique (U : Set W) := by
        intro hcl
        obtain ⟨U', hU'sub, hU'card⟩ := Finset.exists_subset_card_eq (by omega : n ≤ U.card)
        exact hno ⟨U', hcl.subset hU'sub, hU'card⟩
      simp only [SimpleGraph.IsClique, Set.Pairwise] at hU_not_indep
      push Not at hU_not_indep
      obtain ⟨u₁, hu₁U, u₂, hu₂U, hu₁u₂_ne, hnot_compl⟩ := hU_not_indep
      have hu₁u₂_adj : G.Adj u₁ u₂ := by
        by_contra hnadj; exact hnot_compl ⟨hu₁u₂_ne, hnadj⟩
      obtain ⟨⟨e₁, u₁'⟩, hp₁, hu₁eq⟩ := Finset.mem_image.mp hu₁U
      obtain ⟨⟨e₂, u₂'⟩, hp₂, hu₂eq⟩ := Finset.mem_image.mp hu₂U
      dsimp at hu₁eq hu₂eq
      rw [hu₁eq] at hp₁
      rw [hu₂eq] at hp₂
      obtain ⟨he₁, hv₁, hu₁, huv₁⟩ := hD_spec (e₁, u₁) hp₁
      obtain ⟨he₂, hv₂, hu₂, huv₂⟩ := hD_spec (e₂, u₂) hp₂
      have he₁' : Gp.IsNClique 2 e₁ := by
        simp only [cliques, Finset.mem_filter, Finset.mem_univ, true_and] at he₁; exact he₁
      have he₂' : Gp.IsNClique 2 e₂ := by
        simp only [cliques, Finset.mem_filter, Finset.mem_univ, true_and] at he₂; exact he₂
      by_cases he_eq : e₁ = e₂
      · -- Same middle edge: {u₁, c, d, u₂} is K_4 in G with u₁ ~ c ∈ G_+
        subst he_eq
        obtain ⟨c, d, hcd, rfl⟩ := Finset.card_eq_two.mp he₁'.card_eq
        have hcd_adj : Gp.Adj c d := he₁'.isClique (Finset.mem_insert_self _ _)
          (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) hcd
        have hu₁c : Gp.Adj c u₁ := (Finset.mem_filter.mp hu₁).2 c (Finset.mem_insert_self _ _)
        have hu₁d : Gp.Adj d u₁ := (Finset.mem_filter.mp hu₁).2 d (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        have hu₂c : Gp.Adj c u₂ := (Finset.mem_filter.mp hu₂).2 c (Finset.mem_insert_self _ _)
        have hu₂d : Gp.Adj d u₂ := (Finset.mem_filter.mp hu₂).2 d (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        left
        refine ⟨u₁, c, d, u₂, ?_, hu₁c.symm, hGp_le hu₁d.symm, hu₁u₂_adj, hGp_le hcd_adj, hGp_le hu₂c, hGp_le hu₂d⟩
        simp [Finset.card_insert_of_notMem, Gp.ne_of_adj hu₁c.symm, Gp.ne_of_adj hu₁d.symm, hu₁u₂_ne,
          hcd, Gp.ne_of_adj hu₂c, Gp.ne_of_adj hu₂d]
      · -- Distinct middle edges: pick x ∈ e₂ \ e₁ -> H_3 on {v, u₁, c, d, x, u₂}
        have hex_x : (e₂ \ e₁).Nonempty := by
          by_contra hemp
          have hsub : e₂ ⊆ e₁ := Finset.sdiff_eq_empty_iff_subset.mp (Finset.not_nonempty_iff_eq_empty.mp hemp)
          exact he_eq (Finset.eq_of_subset_of_card_le hsub (by rw [he₁'.card_eq, he₂'.card_eq])).symm
        obtain ⟨x, hxmem⟩ := hex_x
        have hxe₂ : x ∈ e₂ := (Finset.mem_sdiff.mp hxmem).1
        have hxne₁ : x ∉ e₁ := (Finset.mem_sdiff.mp hxmem).2
        obtain ⟨c, d, hcd, rfl⟩ := Finset.card_eq_two.mp he₁'.card_eq
        have hcd_adj : Gp.Adj c d := he₁'.isClique (Finset.mem_insert_self _ _)
          (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) hcd
        have hvc : Gp.Adj c v := (Finset.mem_filter.mp hv₁).2 c (Finset.mem_insert_self _ _)
        have hvd : Gp.Adj d v := (Finset.mem_filter.mp hv₁).2 d (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        have hu₁c : Gp.Adj c u₁ := (Finset.mem_filter.mp hu₁).2 c (Finset.mem_insert_self _ _)
        have hu₁d : Gp.Adj d u₁ := (Finset.mem_filter.mp hu₁).2 d (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        have hvx : Gp.Adj x v := (Finset.mem_filter.mp hv₂).2 x hxe₂
        have hxu₂ : Gp.Adj x u₂ := (Finset.mem_filter.mp hu₂).2 x hxe₂
        have hxc : x ≠ c := fun h => hxne₁ (by simp [h])
        have hxd : x ≠ d := fun h => hxne₁ (by simp [h])
        have hu₁x : u₁ ≠ x := fun h => hsub1 _ hp₁ (h ▸ hGp_le hvx.symm)
        have hu₂c : u₂ ≠ c := fun h => hsub1 _ hp₂ (h ▸ hGp_le hvc.symm)
        have hu₂d : u₂ ≠ d := fun h => hsub1 _ hp₂ (h ▸ hGp_le hvd.symm)
        right; right
        refine ⟨v, u₁, c, d, x, u₂, ?_, hvc.symm, hvd.symm, hu₁c.symm, hu₁d.symm, hcd_adj, hvx.symm, hxu₂, hu₁u₂_adj.symm⟩
        simp [Finset.card_insert_of_notMem, huv₁.symm, Gp.ne_of_adj hvc.symm, Gp.ne_of_adj hvd.symm,
          Gp.ne_of_adj hvx.symm, huv₂.symm, Gp.ne_of_adj hu₁c.symm, Gp.ne_of_adj hu₁d.symm, hu₁x, hu₁u₂_ne,
          hcd, hxc.symm, hu₂c.symm, hxd.symm, hu₂d.symm, Gp.ne_of_adj hxu₂]

def permMoveToZero : Fin 6 → Equiv.Perm (Fin 4)
  | 0 => 1
  | 1 => Equiv.swap 1 2
  | 2 => Equiv.swap 1 3
  | 3 => Equiv.swap 0 2
  | 4 => Equiv.swap 0 3
  | 5 => Equiv.swap 0 2 * Equiv.swap 1 3

lemma k4Subdiv_canonical_ge_six {V : Type} [Fintype V] {H : SimpleGraph V}
    (S : K4Subdiv V H) (hcard : 6 ≤ Fintype.card V) :
    (∃ S' : K4Subdiv V H, 1 ≤ (S'.mid 0).length ∧ 1 ≤ (S'.mid 1).length) ∨
    (∃ S' : K4Subdiv V H, 1 ≤ (S'.mid 0).length ∧ 1 ≤ (S'.mid 5).length) ∨
    (∃ S' : K4Subdiv V H, 2 ≤ (S'.mid 0).length ∧ ∀ e : Fin 6, e ≠ 0 → (S'.mid e).length = 0) := by
  have hsum_len : 2 ≤ ∑ e : Fin 6, (S.mid e).length := by
    have := k4Subdiv_card S; omega
  have hex₀ : ∃ e₀ : Fin 6, 1 ≤ (S.mid e₀).length := by
    by_contra h0
    push Not at h0
    have : ∑ e : Fin 6, (S.mid e).length = 0 :=
      Finset.sum_eq_zero fun e _ => Nat.lt_one_iff.mp (h0 e)
    omega
  obtain ⟨e₀, he₀⟩ := hex₀
  -- First move e₀ to edge 0! That reduces 30 pairs to ONLY 5 pairs (0, e₂)!
  let S0 := k4Subdiv_perm S (permMoveToZero e₀)
  have hS0_0 : 1 ≤ (S0.mid 0).length := by
    dsimp [S0]
    fin_cases e₀
    · rw [k4Subdiv_perm_mid_length S _ 0 0 (by decide)]; exact he₀
    · rw [k4Subdiv_perm_mid_length S _ 0 1 (by decide)]; exact he₀
    · rw [k4Subdiv_perm_mid_length S _ 0 2 (by decide)]; exact he₀
    · rw [k4Subdiv_perm_mid_length S _ 0 3 (by decide)]; exact he₀
    · rw [k4Subdiv_perm_mid_length S _ 0 4 (by decide)]; exact he₀
    · rw [k4Subdiv_perm_mid_length S _ 0 5 (by decide)]; exact he₀
  by_cases hother : ∃ e : Fin 6, e ≠ 0 ∧ 1 ≤ (S0.mid e).length
  · obtain ⟨e, hne, he1⟩ := hother
    fin_cases e
    · exact (hne rfl).elim
    · exact Or.inl ⟨S0, hS0_0, he1⟩
    · left
      refine ⟨k4Subdiv_perm S0 (Equiv.swap 2 3), ?_, ?_⟩
      · rw [k4Subdiv_perm_mid_length S0 _ 0 0 (by decide)]; exact hS0_0
      · rw [k4Subdiv_perm_mid_length S0 _ 1 2 (by decide)]; exact he1
    · left
      refine ⟨k4Subdiv_perm S0 (Equiv.swap 0 1), ?_, ?_⟩
      · rw [k4Subdiv_perm_mid_length S0 _ 0 0 (by decide)]; exact hS0_0
      · rw [k4Subdiv_perm_mid_length S0 _ 1 3 (by decide)]; exact he1
    · left
      refine ⟨k4Subdiv_perm S0 (Equiv.swap 0 1 * Equiv.swap 2 3), ?_, ?_⟩
      · rw [k4Subdiv_perm_mid_length S0 _ 0 0 (by decide)]; exact hS0_0
      · rw [k4Subdiv_perm_mid_length S0 _ 1 4 (by decide)]; exact he1
    · exact Or.inr (Or.inl ⟨S0, hS0_0, he1⟩)
  · push Not at hother
    have hrest : ∀ e : Fin 6, e ≠ 0 → (S0.mid e).length = 0 := fun e hne =>
      Nat.lt_one_iff.mp (hother e hne)
    have hS0_sum : 2 ≤ ∑ e : Fin 6, (S0.mid e).length := by
      have := k4Subdiv_card S0; omega
    have hS0_ge2 : 2 ≤ (S0.mid 0).length := by
      have hsum_eq : ∑ e : Fin 6, (S0.mid e).length = (S0.mid 0).length :=
        Finset.sum_eq_single 0 (fun e _ hne => hrest e hne) (fun h => (h (Finset.mem_univ _)).elim)
      omega
    exact Or.inr (Or.inr ⟨S0, hS0_ge2, hrest⟩)

lemma inj_of_card_image_eq {k : ℕ} {W : Type} [DecidableEq W]
    (f : Fin k → W) (S : Finset W) (himg : Finset.univ.image f = S) (hcard : S.card = k) :
    Function.Injective f := by
  have h1 : (Finset.univ.image f).card = (Finset.univ : Finset (Fin k)).card := by
    rw [himg, hcard, Finset.card_fin]
  intro a b hab
  exact Finset.card_image_iff.mp h1 (Finset.mem_univ a) (Finset.mem_univ b) hab

/-- Every subdivision of `K_4` on at least 6 vertices satisfies `RamseyPoly 2`. -/
lemma ramseyPoly_of_k4Subdiv_ge_six {V : Type} [Fintype V] {H : SimpleGraph V}
    (S : K4Subdiv V H) (hcard : 6 ≤ Fintype.card V) : RamseyPoly 2 H := by
  classical
  have hcases := k4Subdiv_canonical_ge_six S hcard
  let C₀ := 2 * Fintype.card V + 10
  have hC₀_ge : 10 ≤ C₀ := by dsimp [C₀]; omega
  have hC₀_skel : 2 * Fintype.card V + 2 ≤ C₀ := by dsimp [C₀]; omega
  refine ⟨4096 * (C₀ + 1) ^ 2, fun n hn W _ G hW => ?_⟩
  by_cases hind : ∃ s : Finset W, Gᶜ.IsNClique n s
  · exact Or.inr hind
  · left
    obtain ⟨Gp, hGp_le, hGp_deg, hpropB, hbad⟩ := elim_triangles G C₀
    have hgood_N : 32 * (12 * C₀ + 1) * (2 * C₀ + 1) * n ^ 2 ≤ Fintype.card W := by
      have : 32 * (12 * C₀ + 1) * (2 * C₀ + 1) ≤ 4096 * (C₀ + 1) ^ 2 := by nlinarith
      exact (Nat.mul_le_mul_right _ this).trans hW
    have hgood_edges := good_edges_ge_half G Gp hGp_le C₀ n (by omega) hn hind hpropB hbad hgood_N
    rcases hcases with ⟨S', h0, h1⟩ | ⟨S', h0, h5⟩ | ⟨S', h0, hrest⟩
    · -- Case 1: H_1
      obtain ⟨v, u₁, u₂, w, z₁, z₂, hc6, hvu₁, hvu₂, hvw, hu₁u₂, hwz₁, hz₁u₁, hwz₂, hz₂u₂⟩ :=
        find_H1_in_Gp G Gp hGp_le C₀ n hC₀_ge hn hind hgood_edges hbad hW
      let f6 : Fin 6 → W := ![w, u₁, u₂, v, z₁, z₂]
      have hf6_inj : Function.Injective f6 :=
        inj_of_card_image_eq f6 {v, u₁, u₂, w, z₁, z₂} (by
          ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨i, rfl⟩; fin_cases i <;> simp [f6]
          · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
            · exact ⟨3, rfl⟩
            · exact ⟨1, rfl⟩
            · exact ⟨2, rfl⟩
            · exact ⟨0, rfl⟩
            · exact ⟨4, rfl⟩
            · exact ⟨5, rfl⟩) hc6
      let brW : Fin 4 → W := fun k => f6 ⟨k.1, by omega⟩
      let base : Fin 6 → List W := ![[f6 4], [f6 5], [], [], [], []]
      refine hasCopy_of_k4Subdiv_skeleton S' G Gp hGp_le C₀ hGp_deg hC₀_skel brW ?_ base ?_ ?_ ?_ ?_ ?_ ?_
      · intro a b hab; exact Fin.ext (congrArg (fun x : Fin 6 => x.1) (hf6_inj hab))
      · intro e; fin_cases e <;> simp [base] <;> omega
      · intro e; fin_cases e <;> simp [base]
      · intro e k
        fin_cases e <;> simp [base, brW]
        · exact hf6_inj.ne (fun h => by have := congrArg (fun x : Fin 6 => x.1) h; dsimp at this; omega)
        · exact hf6_inj.ne (fun h => by have := congrArg (fun x : Fin 6 => x.1) h; dsimp at this; omega)
      · intro e₁ e₂ hne' x hx
        fin_cases e₁ <;> fin_cases e₂ <;> first | exact (hne' rfl).elim | simp [base] at hx ⊢
        · subst hx; exact hf6_inj.ne (show (4 : Fin 6) ≠ 5 by decide)
        · subst hx; exact hf6_inj.ne (show (5 : Fin 6) ≠ 4 by decide)
      · intro e i h1' h2'
        fin_cases e
        · have hilt : i < 2 := by simp [brW, base, k4Pair] at h2'; omega
          interval_cases i
          · simpa [brW, base, k4Pair, f6] using hGp_le hwz₁
          · simpa [brW, base, k4Pair, f6] using hGp_le hz₁u₁
        · have hilt : i < 2 := by simp [brW, base, k4Pair] at h2'; omega
          interval_cases i
          · simpa [brW, base, k4Pair, f6] using hGp_le hwz₂
          · simpa [brW, base, k4Pair, f6] using hGp_le hz₂u₂
        · have hi0 : i = 0 := by simp [brW, base, k4Pair] at h2'; omega
          subst hi0; simpa [brW, base, k4Pair, f6] using hGp_le hvw.symm
        · have hi0 : i = 0 := by simp [brW, base, k4Pair] at h2'; omega
          subst hi0; simpa [brW, base, k4Pair, f6] using hGp_le hu₁u₂
        · have hi0 : i = 0 := by simp [brW, base, k4Pair] at h2'; omega
          subst hi0; simpa [brW, base, k4Pair, f6] using hGp_le hvu₁.symm
        · have hi0 : i = 0 := by simp [brW, base, k4Pair] at h2'; omega
          subst hi0; simpa [brW, base, k4Pair, f6] using hGp_le hvu₂.symm
      · intro e _
        fin_cases e <;> simp [brW, base, k4Pair, f6]
        · exact hwz₁
        · exact hwz₂
        · exact hvw.symm
        · exact hu₁u₂
        · exact hvu₁.symm
        · exact hvu₂.symm
    · -- Case 2: H_2
      obtain ⟨v₁, v₂, u₁, u₂, u₃, w, hc6, hv₁u₁, hv₁u₂, hv₁u₃, hv₂u₁, hv₂u₂, hv₂u₃, hu₁w, hwu₂⟩ :=
        find_H2_in_Gp G Gp C₀ n hC₀_ge hn hind hgood_edges hW
      let f6 : Fin 6 → W := ![v₁, v₂, u₁, u₂, u₃, w]
      have hf6_inj : Function.Injective f6 :=
        inj_of_card_image_eq f6 {v₁, v₂, u₁, u₂, u₃, w} (by
          ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨i, rfl⟩; fin_cases i <;> simp [f6]
          · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
            · exact ⟨0, rfl⟩
            · exact ⟨1, rfl⟩
            · exact ⟨2, rfl⟩
            · exact ⟨3, rfl⟩
            · exact ⟨4, rfl⟩
            · exact ⟨5, rfl⟩) hc6
      let brW : Fin 4 → W := fun k => f6 ⟨k.1, by omega⟩
      let base : Fin 6 → List W := ![[f6 4], [], [], [], [], [f6 5]]
      refine hasCopy_of_k4Subdiv_skeleton S' G Gp hGp_le C₀ hGp_deg hC₀_skel brW ?_ base ?_ ?_ ?_ ?_ ?_ ?_
      · intro a b hab; exact Fin.ext (congrArg (fun x : Fin 6 => x.1) (hf6_inj hab))
      · intro e; fin_cases e <;> simp [base] <;> omega
      · intro e; fin_cases e <;> simp [base]
      · intro e k
        fin_cases e <;> simp [base, brW]
        · exact hf6_inj.ne (fun h => by have := congrArg (fun x : Fin 6 => x.1) h; dsimp at this; omega)
        · exact hf6_inj.ne (fun h => by have := congrArg (fun x : Fin 6 => x.1) h; dsimp at this; omega)
      · intro e₁ e₂ hne' x hx
        fin_cases e₁ <;> fin_cases e₂ <;> first | exact (hne' rfl).elim | simp [base] at hx ⊢
        · subst hx; exact hf6_inj.ne (show (4 : Fin 6) ≠ 5 by decide)
        · subst hx; exact hf6_inj.ne (show (5 : Fin 6) ≠ 4 by decide)
      · intro e i h1' h2'
        fin_cases e
        · have hilt : i < 2 := by simp [brW, base, k4Pair] at h2'; omega
          interval_cases i
          · simpa [brW, base, k4Pair, f6] using hGp_le hv₁u₃
          · simpa [brW, base, k4Pair, f6] using hGp_le hv₂u₃.symm
        · have hi0 : i = 0 := by simp [brW, base, k4Pair] at h2'; omega
          subst hi0; simpa [brW, base, k4Pair, f6] using hGp_le hv₁u₁
        · have hi0 : i = 0 := by simp [brW, base, k4Pair] at h2'; omega
          subst hi0; simpa [brW, base, k4Pair, f6] using hGp_le hv₁u₂
        · have hi0 : i = 0 := by simp [brW, base, k4Pair] at h2'; omega
          subst hi0; simpa [brW, base, k4Pair, f6] using hGp_le hv₂u₁
        · have hi0 : i = 0 := by simp [brW, base, k4Pair] at h2'; omega
          subst hi0; simpa [brW, base, k4Pair, f6] using hGp_le hv₂u₂
        · have hilt : i < 2 := by simp [brW, base, k4Pair] at h2'; omega
          interval_cases i
          · simpa [brW, base, k4Pair, f6] using hGp_le hu₁w
          · simpa [brW, base, k4Pair, f6] using hGp_le hwu₂
      · intro e _
        fin_cases e <;> simp [brW, base, k4Pair, f6]
        · exact hv₁u₃
        · exact hv₁u₁
        · exact hv₁u₂
        · exact hv₂u₁
        · exact hv₂u₂
        · exact hu₁w
    · -- Case 3: H_3
      rcases find_H3_skeleton G Gp hGp_le C₀ n hC₀_ge hn hind hGp_deg hgood_edges hW with
        ⟨a, b, c, d, hc4, hab, hac, had, hbc, hbd, hcd⟩ |
        ⟨a, b, c, d, x, hc5, hac, had, hbc, hbd, hcd, hax, hxb⟩ |
        ⟨a, b, c, d, x, y, hc6, hac, had, hbc, hbd, hcd, hax, hxy, hyb⟩
      · let f4 : Fin 4 → W := ![a, b, c, d]
        have hf4_inj : Function.Injective f4 :=
          inj_of_card_image_eq f4 {a, b, c, d} (by
            ext z; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨i, rfl⟩; fin_cases i <;> simp [f4]
            · rintro (rfl | rfl | rfl | rfl)
              · exact ⟨0, rfl⟩
              · exact ⟨1, rfl⟩
              · exact ⟨2, rfl⟩
              · exact ⟨3, rfl⟩) hc4
        let base : Fin 6 → List W := fun _ => []
        refine hasCopy_of_k4Subdiv_skeleton S' G Gp hGp_le C₀ hGp_deg hC₀_skel f4 hf4_inj base ?_ ?_ ?_ ?_ ?_ ?_
        · intro e; simp [base]
        · intro e; simp [base]
        · intro e k; simp [base]
        · intro e₁ e₂ _ z hz; simp [base] at hz
        · intro e i h1' h2'
          have hi0 : i = 0 := by simp [base] at h2'; omega
          subst hi0
          fin_cases e
          · simpa [f4, base, k4Pair] using hGp_le hab
          · simpa [f4, base, k4Pair] using hac
          · simpa [f4, base, k4Pair] using had
          · simpa [f4, base, k4Pair] using hbc
          · simpa [f4, base, k4Pair] using hbd
          · simpa [f4, base, k4Pair] using hcd
        · intro e hlt
          have he0 : e = 0 := by by_contra hne'; have := hrest e hne'; simp [base] at hlt; omega
          subst he0; simpa [f4, base, k4Pair] using hab
      · let f5 : Fin 5 → W := ![a, b, c, d, x]
        have hf5_inj : Function.Injective f5 :=
          inj_of_card_image_eq f5 {a, b, c, d, x} (by
            ext z; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨i, rfl⟩; fin_cases i <;> simp [f5]
            · rintro (rfl | rfl | rfl | rfl | rfl)
              · exact ⟨0, rfl⟩
              · exact ⟨1, rfl⟩
              · exact ⟨2, rfl⟩
              · exact ⟨3, rfl⟩
              · exact ⟨4, rfl⟩) hc5
        let brW : Fin 4 → W := fun k => f5 ⟨k.1, by omega⟩
        let base : Fin 6 → List W := ![[f5 4], [], [], [], [], []]
        refine hasCopy_of_k4Subdiv_skeleton S' G Gp hGp_le C₀ hGp_deg hC₀_skel brW ?_ base ?_ ?_ ?_ ?_ ?_ ?_
        · intro p q hpq; exact Fin.ext (congrArg (fun x : Fin 5 => x.1) (hf5_inj hpq))
        · intro e; fin_cases e <;> simp [base]; omega
        · intro e; fin_cases e <;> simp [base]
        · intro e k
          fin_cases e <;> simp [base, brW]
          exact hf5_inj.ne (fun h => by have := congrArg (fun x : Fin 5 => x.1) h; dsimp at this; omega)
        · intro e₁ e₂ hne' z hz; fin_cases e₁ <;> fin_cases e₂ <;> first | exact (hne' rfl).elim | simp [base] at hz ⊢
        · intro e i h1' h2'
          fin_cases e
          · have hilt : i < 2 := by simp [brW, base, k4Pair] at h2'; omega
            interval_cases i
            · simpa [brW, base, k4Pair, f5] using hGp_le hax
            · simpa [brW, base, k4Pair, f5] using hGp_le hxb
          · have hi0 : i = 0 := by simp [brW, base, k4Pair] at h2'; omega
            subst hi0; simpa [brW, base, k4Pair, f5] using hGp_le hac
          · have hi0 : i = 0 := by simp [brW, base, k4Pair] at h2'; omega
            subst hi0; simpa [brW, base, k4Pair, f5] using hGp_le had
          · have hi0 : i = 0 := by simp [brW, base, k4Pair] at h2'; omega
            subst hi0; simpa [brW, base, k4Pair, f5] using hGp_le hbc
          · have hi0 : i = 0 := by simp [brW, base, k4Pair] at h2'; omega
            subst hi0; simpa [brW, base, k4Pair, f5] using hGp_le hbd
          · have hi0 : i = 0 := by simp [brW, base, k4Pair] at h2'; omega
            subst hi0; simpa [brW, base, k4Pair, f5] using hGp_le hcd
        · intro e hlt
          have he0 : e = 0 := by by_contra hne'; have h0' := hrest e hne'; omega
          subst he0; simpa [brW, base, k4Pair, f5] using hax
      · let f6 : Fin 6 → W := ![a, b, c, d, x, y]
        have hf6_inj : Function.Injective f6 :=
          inj_of_card_image_eq f6 {a, b, c, d, x, y} (by
            ext z; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨i, rfl⟩; fin_cases i <;> simp [f6]
            · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
              · exact ⟨0, rfl⟩
              · exact ⟨1, rfl⟩
              · exact ⟨2, rfl⟩
              · exact ⟨3, rfl⟩
              · exact ⟨4, rfl⟩
              · exact ⟨5, rfl⟩) hc6
        let brW : Fin 4 → W := fun k => f6 ⟨k.1, by omega⟩
        let base : Fin 6 → List W := ![[f6 4, f6 5], [], [], [], [], []]
        refine hasCopy_of_k4Subdiv_skeleton S' G Gp hGp_le C₀ hGp_deg hC₀_skel brW ?_ base ?_ ?_ ?_ ?_ ?_ ?_
        · intro p q hpq; exact Fin.ext (congrArg (fun x : Fin 6 => x.1) (hf6_inj hpq))
        · intro e; fin_cases e <;> simp [base]; omega
        · intro e
          fin_cases e <;> simp [base]
          exact hf6_inj.ne (by decide)
        · intro e k
          fin_cases e <;> simp [base, brW]
          exact ⟨hf6_inj.ne (fun h => by have := congrArg (fun x : Fin 6 => x.1) h; dsimp at this; omega),
            hf6_inj.ne (fun h => by have := congrArg (fun x : Fin 6 => x.1) h; dsimp at this; omega)⟩
        · intro e₁ e₂ hne' z hz; fin_cases e₁ <;> fin_cases e₂ <;> first | exact (hne' rfl).elim | simp [base] at hz ⊢
        · intro e i h1' h2'
          fin_cases e
          · have hilt : i < 3 := by simp [brW, base, k4Pair] at h2'; omega
            interval_cases i
            · simpa [brW, base, k4Pair, f6] using hGp_le hax
            · simpa [brW, base, k4Pair, f6] using hGp_le hxy
            · simpa [brW, base, k4Pair, f6] using hyb
          · have hi0 : i = 0 := by simp [brW, base, k4Pair] at h2'; omega
            subst hi0; simpa [brW, base, k4Pair, f6] using hGp_le hac
          · have hi0 : i = 0 := by simp [brW, base, k4Pair] at h2'; omega
            subst hi0; simpa [brW, base, k4Pair, f6] using hGp_le had
          · have hi0 : i = 0 := by simp [brW, base, k4Pair] at h2'; omega
            subst hi0; simpa [brW, base, k4Pair, f6] using hGp_le hbc
          · have hi0 : i = 0 := by simp [brW, base, k4Pair] at h2'; omega
            subst hi0; simpa [brW, base, k4Pair, f6] using hGp_le hbd
          · have hi0 : i = 0 := by simp [brW, base, k4Pair] at h2'; omega
            subst hi0; simpa [brW, base, k4Pair, f6] using hGp_le hcd
        · intro e hlt
          have he0 : e = 0 := by by_contra hne'; have h0' := hrest e hne'; omega
          subst he0; simpa [brW, base, k4Pair, f6] using hax

/-! ### Section 7: Structure of `e - v ≤ 2, Δ ≤ 3` (Theorem 4B) and `k = 3` -/

lemma connected_card_le_edgeFinset_add_one {V : Type} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (hconn : H.Connected) :
    Fintype.card V ≤ H.edgeFinset.card + 1 := by
  classical
  have hne : Nonempty V := hconn.nonempty
  obtain ⟨v₀⟩ := hne
  have hbuild : ∀ t, 1 ≤ t → t ≤ Fintype.card V →
      ∃ S : Finset V, S.card = t ∧
        t - 1 ≤ (H.edgeFinset.filter fun e : Sym2 V => ∀ u ∈ e, u ∈ S).card := by
    intro t
    induction t with
    | zero => intro h1; omega
    | succ t iht =>
      intro _ ht
      by_cases ht0 : t = 0
      · subst ht0
        exact ⟨{v₀}, Finset.card_singleton v₀, Nat.zero_le _⟩
      · obtain ⟨S, hSc, hSe⟩ := iht (by omega) (by omega)
        have hSnotuniv : S ≠ Finset.univ := by
          intro h; rw [h, Finset.card_univ] at hSc; omega
        have hex_out : ∃ b : V, b ∉ S := by
          by_contra hall; push Not at hall
          exact hSnotuniv (Finset.eq_univ_iff_forall.mpr hall)
        obtain ⟨a, haS⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
        obtain ⟨b, hbnot⟩ := hex_out
        obtain ⟨p⟩ := hconn a b
        -- Find an edge crossing from S to Sᶜ along walk p
        have hcross : ∀ (x y : V) (q : H.Walk x y), x ∈ S → y ∉ S →
            ∃ u ∈ S, ∃ w ∉ S, H.Adj u w := by
          intro x y q
          induction q with
          | nil => intro hx hy; exact (hy hx).elim
          | @cons x z y hxz q ihq =>
            intro hx hy
            by_cases hz : z ∈ S
            · exact ihq hz hy
            · exact ⟨x, hx, z, hz, hxz⟩
        obtain ⟨u, huS, w, hwnot, huw⟩ := hcross a b p haS hbnot
        let S' := insert w S
        have hS'c : S'.card = t + 1 := by rw [Finset.card_insert_of_notMem hwnot, hSc]
        let E_S := H.edgeFinset.filter fun e : Sym2 V => ∀ z ∈ e, z ∈ S
        let E_S' := H.edgeFinset.filter fun e : Sym2 V => ∀ z ∈ e, z ∈ S'
        have hsub : insert s(u, w) E_S ⊆ E_S' := by
          intro e he
          rcases Finset.mem_insert.mp he with rfl | heS
          · refine Finset.mem_filter.mpr ⟨(SimpleGraph.mem_edgeFinset).mpr huw, ?_⟩
            intro z hz
            rcases Sym2.mem_iff.mp hz with rfl | rfl
            · exact Finset.mem_insert_of_mem huS
            · exact Finset.mem_insert_self _ _
          · obtain ⟨heH, hallS⟩ := Finset.mem_filter.mp heS
            exact Finset.mem_filter.mpr ⟨heH, fun z hz => Finset.mem_insert_of_mem (hallS z hz)⟩
        have hnotmem : s(u, w) ∉ E_S := by
          intro hm
          exact hwnot ((Finset.mem_filter.mp hm).2 w (Sym2.mem_mk_right u w))
        have hcard_ge : E_S.card + 1 ≤ E_S'.card := by
          calc E_S.card + 1 = (insert s(u, w) E_S).card := (Finset.card_insert_of_notMem hnotmem).symm
            _ ≤ E_S'.card := Finset.card_le_card hsub
        have hSe' : t - 1 ≤ E_S.card := hSe
        exact ⟨S', hS'c, by change t + 1 - 1 ≤ E_S'.card; omega⟩
  have hpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨v₀⟩
  obtain ⟨S, hSc, hSe⟩ := hbuild (Fintype.card V) hpos le_rfl
  have hle : (H.edgeFinset.filter fun e : Sym2 V => ∀ u ∈ e, u ∈ S).card ≤ H.edgeFinset.card :=
    Finset.card_le_card (Finset.filter_subset _ _)
  omega

lemma exists_cut_split {V : Type} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) (hconn : H.Connected) (hcard : 3 ≤ Fintype.card V)
    (hcut : ∃ v : V, ¬ (H.induce ({v}ᶜ : Set V)).Connected) :
    ∃ (v : V) (V₁ V₂ : Finset V),
      V₁ ∪ V₂ = Finset.univ ∧ V₁ ∩ V₂ = {v} ∧
      V₁.card < Fintype.card V ∧ V₂.card < Fintype.card V ∧
      (∀ a ∈ V₁, ∀ b ∈ V₂, a ≠ v → b ≠ v → ¬ H.Adj a b) ∧
      (H.induce (V₁ : Set V)).Connected ∧ (H.induce (V₂ : Set V)).Connected ∧
      ((H.induce (V₁ : Set V)).edgeSet.ncard : ℤ) - (Fintype.card ↥(V₁ : Set V) : ℤ) ≤
        (H.edgeSet.ncard : ℤ) - (Fintype.card V : ℤ) ∧
      ((H.induce (V₂ : Set V)).edgeSet.ncard : ℤ) - (Fintype.card ↥(V₂ : Set V) : ℤ) ≤
        (H.edgeSet.ncard : ℤ) - (Fintype.card V : ℤ) := by
  classical
  obtain ⟨v, hvnot⟩ := hcut
  let H' := H.induce ({v}ᶜ : Set V)
  have hH'ne : Nonempty ↥({v}ᶜ : Set V) := by
    have : 0 < Fintype.card ↥({v}ᶜ : Set V) := by rw [card_compl_singleton v]; omega
    exact Fintype.card_pos_iff.mp this
  have hnotpre : ¬ H'.Preconnected := fun hp => hvnot ⟨hp⟩
  simp only [SimpleGraph.Preconnected] at hnotpre
  push Not at hnotpre
  obtain ⟨a, b, hab⟩ := hnotpre
  let C : Finset V := Finset.univ.filter fun z : V => ∃ hz : z ≠ v, H'.Reachable a ⟨z, hz⟩
  have haC : a.1 ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.2, SimpleGraph.Reachable.refl a⟩
  have hbC : b.1 ∉ C := by
    intro hm
    obtain ⟨_, hreach⟩ := (Finset.mem_filter.mp hm).2
    exact hab hreach
  have hvC : v ∉ C := by
    intro hm; obtain ⟨hz, _⟩ := (Finset.mem_filter.mp hm).2; exact hz rfl
  let V₁ : Finset V := insert v C
  let V₂ : Finset V := Finset.univ \ C
  have hun : V₁ ∪ V₂ = Finset.univ := by
    ext x; simp only [V₁, V₂, Finset.mem_union, Finset.mem_insert, Finset.mem_sdiff, Finset.mem_univ, true_and, iff_true]
    by_cases hx : x ∈ C <;> simp [hx]
  have hint : V₁ ∩ V₂ = {v} := by
    ext x
    simp only [V₁, V₂, Finset.mem_inter, Finset.mem_insert, Finset.mem_sdiff, Finset.mem_univ,
      true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | hxC, hxnot⟩
      · rfl
      · exact (hxnot hxC).elim
    · rintro rfl; exact ⟨Or.inl rfl, hvC⟩
  have hV₁lt : V₁.card < Fintype.card V := by
    have hbnotV₁ : b.1 ∉ V₁ := by
      simp only [V₁, Finset.mem_insert, not_or]; exact ⟨b.2, hbC⟩
    have : V₁ ⊂ Finset.univ := Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.subset_univ _, fun h => hbnotV₁ (h ▸ Finset.mem_univ _)⟩
    simpa using Finset.card_lt_card this
  have hV₂lt : V₂.card < Fintype.card V := by
    have hanotV₂ : a.1 ∉ V₂ := by simp [V₂, haC]
    have : V₂ ⊂ Finset.univ := Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.subset_univ _, fun h => hanotV₂ (h ▸ Finset.mem_univ _)⟩
    simpa using Finset.card_lt_card this
  have hnoedge : ∀ x ∈ V₁, ∀ y ∈ V₂, x ≠ v → y ≠ v → ¬ H.Adj x y := by
    intro x hx y hy hxv hyv hxy
    have hxC : x ∈ C := (Finset.mem_insert.mp hx).resolve_left hxv
    have hyC : y ∉ C := (Finset.mem_sdiff.mp hy).2
    obtain ⟨_, hreach⟩ := (Finset.mem_filter.mp hxC).2
    have hstep : H'.Adj ⟨x, hxv⟩ ⟨y, hyv⟩ := hxy
    exact hyC (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyv, hreach.trans hstep.reachable⟩)
  -- Helper: any walk in H from x to v has a prefix up to first visit of v
  have hwalk_to_v : ∀ (L : ℕ) (x : V) (q : H.Walk x v), q.length = L →
      (∀ hxC : x ∈ C, (H.induce (V₁ : Set V)).Reachable ⟨x, Finset.mem_insert_of_mem hxC⟩
        ⟨v, Finset.mem_insert_self _ _⟩) ∧
      (∀ hxnotC : x ∉ C, (H.induce (V₂ : Set V)).Reachable ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hxnotC⟩⟩
        ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hvC⟩⟩) := by
    intro L
    induction L using Nat.strong_induction_on with
    | h L ihL =>
      intro x q hqL
      cases q with
      | nil =>
        refine ⟨fun hxC => (hvC hxC).elim, fun _ => SimpleGraph.Reachable.refl _⟩
      | @cons _ z _ hxz q₁ =>
        constructor
        · intro hxC
          have hxv : x ≠ v := fun h => hvC (h ▸ hxC)
          by_cases hzv : z = v
          · have hstep : (H.induce (V₁ : Set V)).Adj ⟨x, Finset.mem_insert_of_mem hxC⟩
                ⟨v, Finset.mem_insert_self _ _⟩ := hzv ▸ hxz
            exact hstep.reachable
          · have hzC : z ∈ C := by
              obtain ⟨_, hreach⟩ := (Finset.mem_filter.mp hxC).2
              have hstep : H'.Adj ⟨x, hxv⟩ ⟨z, hzv⟩ := hxz
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzv, hreach.trans hstep.reachable⟩
            have hstep : (H.induce (V₁ : Set V)).Adj ⟨x, Finset.mem_insert_of_mem hxC⟩
                ⟨z, Finset.mem_insert_of_mem hzC⟩ := hxz
            exact hstep.reachable.trans ((ihL q₁.length (by simp [← hqL]) z q₁ rfl).1 hzC)
        · intro hxnotC
          by_cases hxv : x = v
          · have hx_eq : (⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hxnotC⟩⟩ : ↥(V₂ : Set V)) =
                ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hvC⟩⟩ := Subtype.ext hxv
            rw [hx_eq]
          · by_cases hzv : z = v
            · have hstep : (H.induce (V₂ : Set V)).Adj
                  ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hxnotC⟩⟩
                  ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hvC⟩⟩ := hzv ▸ hxz
              exact hstep.reachable
            · have hznotC : z ∉ C := fun hzC =>
                hnoedge z (Finset.mem_insert_of_mem hzC) x
                  (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hxnotC⟩) hzv hxv hxz.symm
              have hstep : (H.induce (V₂ : Set V)).Adj
                  ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hxnotC⟩⟩
                  ⟨z, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hznotC⟩⟩ := hxz
              exact hstep.reachable.trans ((ihL q₁.length (by simp [← hqL]) z q₁ rfl).2 hznotC)
  have hconn₁ : (H.induce (V₁ : Set V)).Connected := by
    have hv1 : v ∈ V₁ := Finset.mem_insert_self _ _
    have hall : ∀ x : ↥(V₁ : Set V), (H.induce (V₁ : Set V)).Reachable x ⟨v, hv1⟩ := by
      intro ⟨x, hx⟩
      rcases Finset.mem_insert.mp hx with rfl | hxC
      · exact SimpleGraph.Reachable.refl _
      · obtain ⟨p⟩ := hconn x v
        exact (hwalk_to_v p.length x p rfl).1 hxC
    exact { preconnected := fun x y => (hall x).trans (hall y).symm, nonempty := ⟨⟨v, hv1⟩⟩ }
  have hconn₂ : (H.induce (V₂ : Set V)).Connected := by
    have hv2 : v ∈ V₂ := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hvC⟩
    have hall : ∀ x : ↥(V₂ : Set V), (H.induce (V₂ : Set V)).Reachable x ⟨v, hv2⟩ := by
      intro ⟨x, hx⟩
      have hxnotC : x ∉ C := (Finset.mem_sdiff.mp hx).2
      obtain ⟨p⟩ := hconn x v
      exact (hwalk_to_v p.length x p rfl).2 hxnotC
    exact { preconnected := fun x y => (hall x).trans (hall y).symm, nonempty := ⟨⟨v, hv2⟩⟩ }
  -- Edge count identity: e(H) = e(H[V₁]) + e(H[V₂])
  let E₁ := H.edgeFinset.filter fun e : Sym2 V => ∀ u ∈ e, u ∈ V₁
  let E₂ := H.edgeFinset.filter fun e : Sym2 V => ∀ u ∈ e, u ∈ V₂
  have hEdisj : Disjoint E₁ E₂ := by
    refine Finset.disjoint_left.mpr fun e he1 he2 => ?_
    induction e using Sym2.ind with
    | _ x y =>
      have hxy : H.Adj x y := (SimpleGraph.mem_edgeFinset).mp (Finset.mem_filter.mp he1).1
      have hx1 : x ∈ V₁ := (Finset.mem_filter.mp he1).2 x (Sym2.mem_mk_left x y)
      have hy1 : y ∈ V₁ := (Finset.mem_filter.mp he1).2 y (Sym2.mem_mk_right x y)
      have hx2 : x ∈ V₂ := (Finset.mem_filter.mp he2).2 x (Sym2.mem_mk_left x y)
      have hy2 : y ∈ V₂ := (Finset.mem_filter.mp he2).2 y (Sym2.mem_mk_right x y)
      have hxv : x = v := Finset.mem_singleton.mp (hint ▸ Finset.mem_inter.mpr ⟨hx1, hx2⟩)
      have hyv : y = v := Finset.mem_singleton.mp (hint ▸ Finset.mem_inter.mpr ⟨hy1, hy2⟩)
      exact H.ne_of_adj hxy (hxv.trans hyv.symm)
  have hEun : E₁ ∪ E₂ = H.edgeFinset := by
    ext e
    induction e using Sym2.ind with
    | _ x y =>
      simp only [E₁, E₂, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro he
        have hxy : H.Adj x y := (SimpleGraph.mem_edgeFinset).mp he
        by_cases hx1 : x ∈ V₁ <;> by_cases hy1 : y ∈ V₁
        · left; refine ⟨he, fun u hu => ?_⟩
          rcases Sym2.mem_iff.mp hu with rfl | rfl <;> assumption
        · have hy2 : y ∈ V₂ := (Finset.mem_union.mp (hun ▸ Finset.mem_univ y)).resolve_left hy1
          have hyv : y ≠ v := fun h => hy1 (h ▸ Finset.mem_insert_self _ _)
          have hxv : x = v := by by_contra hne; exact hnoedge x hx1 y hy2 hne hyv hxy
          have hx2 : x ∈ V₂ := hxv ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hvC⟩
          right; refine ⟨he, fun u hu => ?_⟩
          rcases Sym2.mem_iff.mp hu with rfl | rfl <;> assumption
        · have hx2 : x ∈ V₂ := (Finset.mem_union.mp (hun ▸ Finset.mem_univ x)).resolve_left hx1
          have hxv : x ≠ v := fun h => hx1 (h ▸ Finset.mem_insert_self _ _)
          have hyv : y = v := by by_contra hne; exact hnoedge y hy1 x hx2 hne hxv hxy.symm
          have hy2 : y ∈ V₂ := hyv ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hvC⟩
          right; refine ⟨he, fun u hu => ?_⟩
          rcases Sym2.mem_iff.mp hu with rfl | rfl <;> assumption
        · have hx2 : x ∈ V₂ := (Finset.mem_union.mp (hun ▸ Finset.mem_univ x)).resolve_left hx1
          have hy2 : y ∈ V₂ := (Finset.mem_union.mp (hun ▸ Finset.mem_univ y)).resolve_left hy1
          right; refine ⟨he, fun u hu => ?_⟩
          rcases Sym2.mem_iff.mp hu with rfl | rfl <;> assumption
  have hE1_eq : (H.induce (V₁ : Set V)).edgeFinset.card = E₁.card := by
    have hbij : E₁ = (H.induce (V₁ : Set V)).edgeFinset.image (Sym2.map Subtype.val) := by
      ext e
      induction e using Sym2.ind with
      | _ x y =>
        simp only [E₁, Finset.mem_filter, SimpleGraph.mem_edgeFinset, Finset.mem_image]
        constructor
        · rintro ⟨hxy, hall⟩
          have hx : x ∈ V₁ := hall x (Sym2.mem_mk_left x y)
          have hy : y ∈ V₁ := hall y (Sym2.mem_mk_right x y)
          exact ⟨s(⟨x, hx⟩, ⟨y, hy⟩), hxy, rfl⟩
        · rintro ⟨e', he', hEq⟩
          induction e' using Sym2.ind with
          | _ a b =>
            have hab : H.Adj a.1 b.1 := he'
            have h1 : s(a.1, b.1) = s(x, y) := hEq
            rcases Sym2.eq_iff.mp h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨hab, fun u hu => by rcases Sym2.mem_iff.mp hu with rfl | rfl; exact a.2; exact b.2⟩
            · exact ⟨hab.symm, fun u hu => by rcases Sym2.mem_iff.mp hu with rfl | rfl; exact b.2; exact a.2⟩
    rw [hbij, Finset.card_image_of_injective _ (Sym2.map.injective Subtype.val_injective)]
  have hE2_eq : (H.induce (V₂ : Set V)).edgeFinset.card = E₂.card := by
    have hbij : E₂ = (H.induce (V₂ : Set V)).edgeFinset.image (Sym2.map Subtype.val) := by
      ext e
      induction e using Sym2.ind with
      | _ x y =>
        simp only [E₂, Finset.mem_filter, SimpleGraph.mem_edgeFinset, Finset.mem_image]
        constructor
        · rintro ⟨hxy, hall⟩
          have hx : x ∈ V₂ := hall x (Sym2.mem_mk_left x y)
          have hy : y ∈ V₂ := hall y (Sym2.mem_mk_right x y)
          exact ⟨s(⟨x, hx⟩, ⟨y, hy⟩), hxy, rfl⟩
        · rintro ⟨e', he', hEq⟩
          induction e' using Sym2.ind with
          | _ a b =>
            have hab : H.Adj a.1 b.1 := he'
            have h1 : s(a.1, b.1) = s(x, y) := hEq
            rcases Sym2.eq_iff.mp h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨hab, fun u hu => by rcases Sym2.mem_iff.mp hu with rfl | rfl; exact a.2; exact b.2⟩
            · exact ⟨hab.symm, fun u hu => by rcases Sym2.mem_iff.mp hu with rfl | rfl; exact b.2; exact a.2⟩
    rw [hbij, Finset.card_image_of_injective _ (Sym2.map.injective Subtype.val_injective)]
  have hEsum : (H.induce (V₁ : Set V)).edgeFinset.card + (H.induce (V₂ : Set V)).edgeFinset.card =
      H.edgeFinset.card := by
    rw [hE1_eq, hE2_eq, ← Finset.card_union_of_disjoint hEdisj, hEun]
  have hVsum : V₁.card + V₂.card = Fintype.card V + 1 := by
    have := Finset.card_union_add_card_inter V₁ V₂
    rw [hun, hint, Finset.card_univ, Finset.card_singleton] at this
    exact this.symm
  have hc1_ge := connected_card_le_edgeFinset_add_one (H.induce (V₁ : Set V)) hconn₁
  have hc2_ge := connected_card_le_edgeFinset_add_one (H.induce (V₂ : Set V)) hconn₂
  have hcard1 : Fintype.card ↥(V₁ : Set V) = V₁.card := Fintype.card_coe V₁
  have hcard2 : Fintype.card ↥(V₂ : Set V) = V₂.card := Fintype.card_coe V₂
  refine ⟨v, V₁, V₂, hun, hint, hV₁lt, hV₂lt, hnoedge, hconn₁, hconn₂, ?_, ?_⟩
  · rw [card_edgeSet_eq_edgeFinset, card_edgeSet_eq_edgeFinset, hcard1]
    rw [hcard1] at hc1_ge; rw [hcard2] at hc2_ge
    omega
  · rw [card_edgeSet_eq_edgeFinset, card_edgeSet_eq_edgeFinset, hcard2]
    rw [hcard1] at hc1_ge; rw [hcard2] at hc2_ge
    omega

lemma min_deg_two_of_two_conn {V : Type} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (hconn : H.Connected) (hcard : 3 ≤ Fintype.card V)
    (h2conn : ∀ v : V, (H.induce ({v}ᶜ : Set V)).Connected) :
    ∀ v : V, 2 ≤ H.degree v := by
  intro v
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hpos : 0 < H.degree v := hconn.preconnected.degree_pos_of_nontrivial v
  by_contra hlt
  have hdeg1 : H.degree v = 1 := by omega
  obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hdeg1
  have huv_adj : H.Adj v u := (H.mem_neighborFinset v u).mp (hu ▸ Finset.mem_singleton_self u)
  have huv : v ≠ u := H.ne_of_adj huv_adj
  -- There is a third vertex w ∉ {u, v}
  have hex_w : ∃ w : V, w ≠ u ∧ w ≠ v := by
    have hlt2 : ({u, v} : Finset V).card < (Finset.univ : Finset V).card := by
      rw [Finset.card_pair huv.symm, Finset.card_univ]; omega
    obtain ⟨w, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt2
    exact ⟨w, fun h => hw.2 (by simp [h]), fun h => hw.2 (by simp [h])⟩
  obtain ⟨w, hwu, hwv⟩ := hex_w
  -- In H - u, v has NO neighbors, so v cannot reach w!
  obtain ⟨p⟩ := (h2conn u) ⟨v, huv⟩ ⟨w, hwu⟩
  cases p with
  | nil => exact hwv rfl
  | @cons _ z _ hvz _ =>
    have hzu : z.1 = u := Finset.mem_singleton.mp (hu ▸ (H.mem_neighborFinset v z.1).mpr hvz)
    exact z.2 hzu

lemma exists_k4Pair (i j : Fin 4) (h : i ≠ j) :
    ∃ e : Fin 6, k4Pair e = (i, j) ∨ k4Pair e = (j, i) := by
  fin_cases i <;> fin_cases j <;>
    (first | exact (h rfl).elim | exact ⟨0, by decide⟩ | exact ⟨1, by decide⟩ |
      exact ⟨2, by decide⟩ | exact ⟨3, by decide⟩ | exact ⟨4, by decide⟩ | exact ⟨5, by decide⟩)

lemma k4Pair_eq_or_swap_imp_eq (e₁ e₂ : Fin 6)
    (h : k4Pair e₁ = k4Pair e₂ ∨ k4Pair e₁ = ((k4Pair e₂).2, (k4Pair e₂).1)) : e₁ = e₂ := by
  revert e₁ e₂ h; decide

lemma k4Subdiv_of_card_four_deg_three {V : Type} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (hcard : Fintype.card V = 4)
    (hdeg : ∀ v : V, H.degree v = 3) : Nonempty (K4Subdiv V H) := by
  have htop : ∀ a b : V, H.Adj a b ↔ a ≠ b := by
    intro a b
    constructor
    · exact H.ne_of_adj
    · intro hab
      have hnb : H.neighborFinset a = Finset.univ.erase a := by
        apply Finset.eq_of_subset_of_card_le
        · intro x hx
          exact Finset.mem_erase.mpr ⟨(H.ne_of_adj ((H.mem_neighborFinset a x).mp hx)).symm, Finset.mem_univ _⟩
        · rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, hcard]
          exact (hdeg a).ge
      exact (H.mem_neighborFinset a b).mp (hnb ▸ Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ _⟩)
  refine ⟨{
    br := (Fintype.equivFin V).symm ∘ finCongr hcard.symm
    br_inj := (Fintype.equivFin V).symm.injective.comp (finCongr hcard.symm).injective
    mid := fun _ => []
    mid_nodup := fun _ => List.nodup_nil
    mid_disj_br := fun _ _ => List.not_mem_nil
    mid_disj_mid := fun _ _ _ _ h => (List.not_mem_nil h).elim
    cover := fun v => Or.inl ⟨(finCongr hcard) (Fintype.equivFin V v), by simp⟩
    adj_iff := fun a b => by
      rw [htop a b]
      let g : Fin 4 ≃ V := (finCongr hcard.symm).trans (Fintype.equivFin V).symm
      change a ≠ b ↔ ∃ e : Fin 6, ChainAdj [g (k4Pair e).1, g (k4Pair e).2] a b
      constructor
      · intro hab
        let i := g.symm a
        let j := g.symm b
        have hij : i ≠ j := fun h => hab (by simpa [i, j] using congrArg g h)
        obtain ⟨e, he⟩ := exists_k4Pair i j hij
        refine ⟨e, 0, by simp, by simp, ?_⟩
        rcases he with he | he
        · left; simp [he, i, j]
        · right; simp [he, i, j]
      · rintro ⟨e, i, _, h2, hor⟩
        have hi0 : i = 0 := by simp at h2; omega
        subst hi0
        rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact g.injective.ne (k4Pair_ne e)
        · exact g.injective.ne (k4Pair_ne e).symm }⟩

/-- Inserting a fresh vertex `v` between `L₀[idx]` and `L₀[idx+1]` in a nodup chain `L₀` replaces
the single adjacency `{u, w} = {L₀[idx], L₀[idx+1]}` with `{v, u}` and `{v, w}`. -/
lemma chainAdj_insert_mid {V : Type} (L₀ : List V) (idx : ℕ) (v u w : V)
    (hi1 : idx < L₀.length) (hi2 : idx + 1 < L₀.length)
    (huv_idx : (L₀[idx]'hi1 = u ∧ L₀[idx + 1]'hi2 = w) ∨ (L₀[idx]'hi1 = w ∧ L₀[idx + 1]'hi2 = u))
    (hL₀_nodup : L₀.Nodup) (a b : V) :
    ChainAdj (L₀.take (idx + 1) ++ [v] ++ L₀.drop (idx + 1)) a b ↔
    (ChainAdj L₀ a b ∧ s(a, b) ≠ s(u, w)) ∨ (a = v ∧ (b = u ∨ b = w)) ∨ (b = v ∧ (a = u ∨ a = w)) := by
  let P := L₀.take (idx + 1)
  let Q := L₀.drop (idx + 1)
  change ChainAdj (P ++ [v] ++ Q) a b ↔ _
  have hPlen : P.length = idx + 1 := List.length_take_of_le (by omega)
  have hQlen : Q.length = L₀.length - (idx + 1) := List.length_drop
  have htot : (P ++ [v] ++ Q).length = L₀.length + 1 := by
    simp only [List.length_append, List.length_singleton, hPlen, hQlen]; omega
  have hPQ_get : ∀ (j : ℕ) (hj : j < (P ++ [v] ++ Q).length),
      (∀ _hlt : j < idx + 1, (P ++ [v] ++ Q)[j]'hj = L₀[j]'(by omega)) ∧
      (j = idx + 1 → (P ++ [v] ++ Q)[j]'hj = v) ∧
      (∀ _hgt : idx + 1 < j, (P ++ [v] ++ Q)[j]'hj = L₀[j - 1]'(by omega)) := by
    intro j hj
    refine ⟨fun hlt => ?_, fun heq => ?_, fun hgt => ?_⟩
    · have h0 : (P ++ [v] ++ Q)[j]'hj = (P ++ ([v] ++ Q))[j]'(by simpa [List.append_assoc] using hj) := by
        simp [List.append_assoc]
      have h1 : (P ++ ([v] ++ Q))[j]'(by simpa [List.append_assoc] using hj) = P[j]'(by omega) :=
        List.getElem_append_left (by omega)
      have h2 : P[j]'(by omega) = L₀[j]'(by omega) := List.getElem_take
      exact h0.trans (h1.trans h2)
    · have h0 : (P ++ [v] ++ Q)[j]'hj = (P ++ ([v] ++ Q))[j]'(by simpa [List.append_assoc] using hj) := by
        simp [List.append_assoc]
      have h1 : (P ++ ([v] ++ Q))[j]'(by simpa [List.append_assoc] using hj) =
          ([v] ++ Q)[j - P.length]'(by simp [hPlen]; omega) :=
        List.getElem_append_right (by omega)
      have hsub : j - P.length = 0 := by omega
      have h2 : ([v] ++ Q)[j - P.length]'(by simp [hPlen]; omega) = v := by simp [hsub]
      exact h0.trans (h1.trans h2)
    · have h0 : (P ++ [v] ++ Q)[j]'hj = (P ++ ([v] ++ Q))[j]'(by simpa [List.append_assoc] using hj) := by
        simp [List.append_assoc]
      have h1 : (P ++ ([v] ++ Q))[j]'(by simpa [List.append_assoc] using hj) =
          ([v] ++ Q)[j - P.length]'(by simp [hPlen, hQlen]; omega) :=
        List.getElem_append_right (by omega)
      have hsub : j - P.length = (j - 1 - (idx + 1)) + 1 := by omega
      have h2 : ([v] ++ Q)[j - P.length]'(by simp [hPlen, hQlen]; omega) =
          Q[j - 1 - (idx + 1)]'(by omega) := by simp [hsub]
      have h3 : Q[j - 1 - (idx + 1)]'(by omega) = L₀[j - 1]'(by omega) := by
        simp only [Q, List.getElem_drop]; congr 1; omega
      exact h0.trans (h1.trans (h2.trans h3))
  constructor
  · rintro ⟨j, hj1, hj2, hjor⟩
    by_cases h1 : j < idx
    · left
      have ha := (hPQ_get j hj1).1 (by omega)
      have hb := (hPQ_get (j + 1) hj2).1 (by omega)
      rw [ha, hb] at hjor
      refine ⟨⟨j, by omega, by omega, hjor⟩, ?_⟩
      intro hs
      have hpair : s(L₀[j]'(by omega), L₀[j + 1]'(by omega)) = s(L₀[idx]'hi1, L₀[idx + 1]'hi2) := by
        have hL : s(a, b) = s(L₀[j]'(by omega), L₀[j + 1]'(by omega)) := by
          rcases hjor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rfl
          · exact Sym2.eq_swap
        have hR : s(u, w) = s(L₀[idx]'hi1, L₀[idx + 1]'hi2) := by
          rcases huv_idx with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
          · rw [h1', h2']
          · rw [h1', h2', Sym2.eq_swap]
        exact hL.symm.trans (hs.trans hR)
      rcases Sym2.eq_iff.mp hpair with ⟨he1, _⟩ | ⟨he1, _⟩
      · have := hL₀_nodup.getElem_inj_iff.mp he1; omega
      · have := hL₀_nodup.getElem_inj_iff.mp he1; omega
    · by_cases h2 : j = idx
      · have ha : (P ++ [v] ++ Q)[j]'hj1 = L₀[idx]'hi1 :=
          ((hPQ_get j hj1).1 (by omega)).trans (by congr 1)
        have hb : (P ++ [v] ++ Q)[j + 1]'hj2 = v := (hPQ_get (j + 1) hj2).2.1 (by omega)
        rw [ha, hb] at hjor
        rcases hjor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · right; right; exact ⟨rfl, by rcases huv_idx with ⟨h', _⟩ | ⟨h', _⟩ <;> [exact Or.inl h'; exact Or.inr h']⟩
        · right; left; exact ⟨rfl, by rcases huv_idx with ⟨h', _⟩ | ⟨h', _⟩ <;> [exact Or.inl h'; exact Or.inr h']⟩
      · by_cases h3 : j = idx + 1
        · have ha : (P ++ [v] ++ Q)[j]'hj1 = v := (hPQ_get j hj1).2.1 h3
          have hb : (P ++ [v] ++ Q)[j + 1]'hj2 = L₀[idx + 1]'hi2 := by
            have := (hPQ_get (j + 1) hj2).2.2 (by omega)
            have hsub1 : j + 1 - 1 = idx + 1 := by omega
            simp only [hsub1] at this; exact this
          rw [ha, hb] at hjor
          rcases hjor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · right; left; exact ⟨rfl, by rcases huv_idx with ⟨_, h'⟩ | ⟨_, h'⟩ <;> [exact Or.inr h'; exact Or.inl h']⟩
          · right; right; exact ⟨rfl, by rcases huv_idx with ⟨_, h'⟩ | ⟨_, h'⟩ <;> [exact Or.inr h'; exact Or.inl h']⟩
        · left
          have hgt : idx + 1 < j := by omega
          have ha := (hPQ_get j hj1).2.2 hgt
          have hb := (hPQ_get (j + 1) hj2).2.2 (by omega)
          rw [ha, hb] at hjor
          have hj_eq : j + 1 - 1 = (j - 1) + 1 := by omega
          simp only [hj_eq] at hjor
          refine ⟨⟨j - 1, by omega, by omega, hjor⟩, ?_⟩
          intro hs
          have hpair : s(L₀[j - 1]'(by omega), L₀[j - 1 + 1]'(by omega)) = s(L₀[idx]'hi1, L₀[idx + 1]'hi2) := by
            have hL : s(a, b) = s(L₀[j - 1]'(by omega), L₀[j - 1 + 1]'(by omega)) := by
              rcases hjor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · rfl
              · exact Sym2.eq_swap
            have hR : s(u, w) = s(L₀[idx]'hi1, L₀[idx + 1]'hi2) := by
              rcases huv_idx with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
              · rw [h1', h2']
              · rw [h1', h2', Sym2.eq_swap]
            exact hL.symm.trans (hs.trans hR)
          rcases Sym2.eq_iff.mp hpair with ⟨he1, _⟩ | ⟨_, he2⟩
          · have := hL₀_nodup.getElem_inj_iff.mp he1; omega
          · have := hL₀_nodup.getElem_inj_iff.mp he2; omega
  · rintro (⟨⟨j, hj1, hj2, hjor⟩, hne_uw⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩)
    · have hjne : j ≠ idx := by
        intro hEq
        apply hne_uw
        have hL : s(a, b) = s(L₀[idx]'hi1, L₀[idx + 1]'hi2) := by
          simp only [hEq] at hjor
          rcases hjor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rfl
          · exact Sym2.eq_swap
        have hR : s(u, w) = s(L₀[idx]'hi1, L₀[idx + 1]'hi2) := by
          rcases huv_idx with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
          · rw [h1', h2']
          · rw [h1', h2', Sym2.eq_swap]
        exact hL.trans hR.symm
      by_cases hlt : j < idx
      · refine ⟨j, by omega, by omega, ?_⟩
        rw [(hPQ_get j _).1 (by omega), (hPQ_get (j + 1) _).1 (by omega)]
        exact hjor
      · refine ⟨j + 1, by omega, by omega, ?_⟩
        rw [(hPQ_get (j + 1) _).2.2 (by omega), (hPQ_get (j + 1 + 1) _).2.2 (by omega)]
        simpa using hjor
    · rcases huv_idx with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
      · refine ⟨idx, by omega, by omega, ?_⟩
        rw [(hPQ_get idx _).1 (by omega), (hPQ_get (idx + 1) _).2.1 rfl]
        exact Or.inr ⟨h1', rfl⟩
      · refine ⟨idx + 1, by omega, by omega, ?_⟩
        rw [(hPQ_get (idx + 1) _).2.1 rfl, (hPQ_get (idx + 1 + 1) _).2.2 (by omega)]
        exact Or.inl ⟨rfl, by simpa using h2'⟩
    · rcases huv_idx with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
      · refine ⟨idx + 1, by omega, by omega, ?_⟩
        rw [(hPQ_get (idx + 1) _).2.1 rfl, (hPQ_get (idx + 1 + 1) _).2.2 (by omega)]
        exact Or.inl ⟨rfl, by simpa using h2'⟩
      · refine ⟨idx, by omega, by omega, ?_⟩
        rw [(hPQ_get idx _).1 (by omega), (hPQ_get (idx + 1) _).2.1 rfl]
        exact Or.inr ⟨h1', rfl⟩
    · rcases huv_idx with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
      · refine ⟨idx, by omega, by omega, ?_⟩
        rw [(hPQ_get idx _).1 (by omega), (hPQ_get (idx + 1) _).2.1 rfl]
        exact Or.inl ⟨h1', rfl⟩
      · refine ⟨idx + 1, by omega, by omega, ?_⟩
        rw [(hPQ_get (idx + 1) _).2.1 rfl, (hPQ_get (idx + 1 + 1) _).2.2 (by omega)]
        exact Or.inr ⟨rfl, by simpa using h2'⟩
    · rcases huv_idx with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
      · refine ⟨idx + 1, by omega, by omega, ?_⟩
        rw [(hPQ_get (idx + 1) _).2.1 rfl, (hPQ_get (idx + 1 + 1) _).2.2 (by omega)]
        exact Or.inr ⟨rfl, by simpa using h2'⟩
      · refine ⟨idx, by omega, by omega, ?_⟩
        rw [(hPQ_get idx _).1 (by omega), (hPQ_get (idx + 1) _).2.1 rfl]
        exact Or.inl ⟨h1', rfl⟩

/-- Subdividing an edge `u ~ w` of a `K_4`-subdivision `B₁` by inserting a degree-2 vertex `v` yields
a `K_4`-subdivision of `B`. -/
lemma k4Subdiv_insert_deg_two {V : Type} [Fintype V] [DecidableEq V]
    (B : SimpleGraph V) (v u w : V) (huv : u ≠ v) (hwv : w ≠ v) (huw : u ≠ w)
    (hnotadj : ¬ B.Adj u w)
    (hnb : ∀ x, B.Adj v x ↔ x = u ∨ x = w)
    (B₁ : SimpleGraph ↥({v}ᶜ : Set V))
    (hB₁_adj : ∀ a b : ↥({v}ᶜ : Set V), B₁.Adj a b ↔ B.Adj a.1 b.1 ∨ s(a.1, b.1) = s(u, w))
    (S₁ : K4Subdiv ↥({v}ᶜ : Set V) B₁) :
    Nonempty (K4Subdiv V B) := by
  classical
  have huw₁ : B₁.Adj ⟨u, huv⟩ ⟨w, hwv⟩ := (hB₁_adj _ _).mpr (Or.inr rfl)
  obtain ⟨e₀, idx, hi1, hi2, hor⟩ := (S₁.adj_iff ⟨u, huv⟩ ⟨w, hwv⟩).mp huw₁
  let L₀ : List V := (S₁.br (k4Pair e₀).1).1 :: (S₁.mid e₀).map Subtype.val ++ [(S₁.br (k4Pair e₀).2).1]
  have hL₀_eq : L₀ = (S₁.br (k4Pair e₀).1 :: S₁.mid e₀ ++ [S₁.br (k4Pair e₀).2]).map Subtype.val := by
    simp [L₀]
  have hL₀_len : L₀.length = (S₁.br (k4Pair e₀).1 :: S₁.mid e₀ ++ [S₁.br (k4Pair e₀).2]).length := by
    rw [hL₀_eq, List.length_map]
  have hi_le : idx ≤ (S₁.mid e₀).length := by simp at hi2; omega
  let m₀ : List V := (S₁.mid e₀).map Subtype.val
  let newMid0 : List V := m₀.take idx ++ [v] ++ m₀.drop idx
  let mid' : Fin 6 → List V := fun e => if e = e₀ then newMid0 else (S₁.mid e).map Subtype.val
  let br' : Fin 4 → V := fun k => (S₁.br k).1
  have hL₀_i : L₀[idx]'(by omega) = (S₁.br (k4Pair e₀).1 :: S₁.mid e₀ ++ [S₁.br (k4Pair e₀).2])[idx].1 := by
    simp only [hL₀_eq, List.getElem_map]
  have hL₀_i1 : L₀[idx + 1]'(by omega) = (S₁.br (k4Pair e₀).1 :: S₁.mid e₀ ++ [S₁.br (k4Pair e₀).2])[idx + 1].1 := by
    simp only [hL₀_eq, List.getElem_map]
  have huv_idx : (L₀[idx]'(by omega) = u ∧ L₀[idx + 1]'(by omega) = w) ∨
      (L₀[idx]'(by omega) = w ∧ L₀[idx + 1]'(by omega) = u) := by
    rw [hL₀_i, hL₀_i1]
    rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩
    · exact Or.inr ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩
  have hv_not_map : ∀ e, v ∉ (S₁.mid e).map Subtype.val := by
    intro e hm
    obtain ⟨x, _, hxv⟩ := List.mem_map.mp hm
    exact x.2 hxv
  have hnew_chain : br' (k4Pair e₀).1 :: newMid0 ++ [br' (k4Pair e₀).2] =
      L₀.take (idx + 1) ++ [v] ++ L₀.drop (idx + 1) := by
    have hm₀_len : idx ≤ m₀.length := by simp [m₀]; omega
    have htake : L₀.take (idx + 1) = br' (k4Pair e₀).1 :: m₀.take idx := by
      show ((br' (k4Pair e₀).1 :: m₀) ++ [br' (k4Pair e₀).2]).take (idx + 1) = _
      rw [List.cons_append, List.take_succ_cons, List.take_append_of_le_length hm₀_len]
    have hdrop : L₀.drop (idx + 1) = m₀.drop idx ++ [br' (k4Pair e₀).2] := by
      show ((br' (k4Pair e₀).1 :: m₀) ++ [br' (k4Pair e₀).2]).drop (idx + 1) = _
      rw [List.cons_append, List.drop_succ_cons, List.drop_append_of_le_length hm₀_len]
    rw [htake, hdrop]
    simp [newMid0, List.append_assoc]
  have hL₀_nodup : L₀.Nodup := by
    rw [hL₀_eq]
    apply List.Nodup.map Subtype.val_injective
    rw [List.cons_append]
    refine List.nodup_cons.mpr ⟨?_, ?_⟩
    · simp only [List.mem_append, List.mem_singleton, not_or]
      exact ⟨S₁.mid_disj_br e₀ _, S₁.br_inj.ne (k4Pair_ne e₀)⟩
    · exact List.nodup_append.mpr ⟨S₁.mid_nodup e₀, List.nodup_singleton _, fun x hx y hy hEq => by
        simp only [List.mem_singleton] at hy; subst hy; subst hEq; exact S₁.mid_disj_br e₀ _ hx⟩
  have hchain_subdiv : ∀ a b : V,
      ChainAdj (L₀.take (idx + 1) ++ [v] ++ L₀.drop (idx + 1)) a b ↔
      (ChainAdj L₀ a b ∧ s(a, b) ≠ s(u, w)) ∨ (a = v ∧ (b = u ∨ b = w)) ∨ (b = v ∧ (a = u ∨ a = w)) :=
    fun a b => chainAdj_insert_mid L₀ idx v u w (by omega) (by omega) huv_idx hL₀_nodup a b
  -- Helper: ChainAdj on mapped list ↔ ChainAdj on original list
  have hchain_map : ∀ (e : Fin 6) (a b : ↥({v}ᶜ : Set V)),
      ChainAdj (br' (k4Pair e).1 :: (S₁.mid e).map Subtype.val ++ [br' (k4Pair e).2]) a.1 b.1 ↔
      ChainAdj (S₁.br (k4Pair e).1 :: S₁.mid e ++ [S₁.br (k4Pair e).2]) a b := by
    intro e a b
    have hmap : br' (k4Pair e).1 :: (S₁.mid e).map Subtype.val ++ [br' (k4Pair e).2] =
        (S₁.br (k4Pair e).1 :: S₁.mid e ++ [S₁.br (k4Pair e).2]).map Subtype.val := by simp [br']
    rw [hmap]
    constructor
    · rintro ⟨j, hj1, hj2, hjor⟩
      refine ⟨j, by simpa using hj1, by simpa using hj2, ?_⟩
      simp only [List.getElem_map] at hjor
      rcases hjor with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨Subtype.ext h1, Subtype.ext h2⟩
      · exact Or.inr ⟨Subtype.ext h1, Subtype.ext h2⟩
    · rintro ⟨j, hj1, hj2, hjor⟩
      refine ⟨j, by simpa using hj1, by simpa using hj2, ?_⟩
      simp only [List.getElem_map]
      rcases hjor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
  -- Also no other edge e ≠ e₀ can have u ~ w!
  have hother_no_uw : ∀ e : Fin 6, e ≠ e₀ →
      ¬ ChainAdj (br' (k4Pair e).1 :: (S₁.mid e).map Subtype.val ++ [br' (k4Pair e).2]) u w := by
    intro e hne hch
    have hch' := (hchain_map e ⟨u, huv⟩ ⟨w, hwv⟩).mp hch
    obtain ⟨j, hj1, hj2, hjor⟩ := hch'
    have hu_in0 : (⟨u, huv⟩ : ↥({v}ᶜ : Set V)) ∈ S₁.br (k4Pair e₀).1 :: S₁.mid e₀ ++ [S₁.br (k4Pair e₀).2] := by
      rcases hor with ⟨h1, _⟩ | ⟨_, h2⟩
      · rw [← h1]; exact List.getElem_mem hi1
      · rw [← h2]; exact List.getElem_mem hi2
    have hw_in0 : (⟨w, hwv⟩ : ↥({v}ᶜ : Set V)) ∈ S₁.br (k4Pair e₀).1 :: S₁.mid e₀ ++ [S₁.br (k4Pair e₀).2] := by
      rcases hor with ⟨_, h2⟩ | ⟨h1, _⟩
      · rw [← h2]; exact List.getElem_mem hi2
      · rw [← h1]; exact List.getElem_mem hi1
    have hu_ine : (⟨u, huv⟩ : ↥({v}ᶜ : Set V)) ∈ S₁.br (k4Pair e).1 :: S₁.mid e ++ [S₁.br (k4Pair e).2] := by
      rcases hjor with ⟨h1, _⟩ | ⟨_, h2⟩
      · rw [← h1]; exact List.getElem_mem hj1
      · rw [← h2]; exact List.getElem_mem hj2
    have hw_ine : (⟨w, hwv⟩ : ↥({v}ᶜ : Set V)) ∈ S₁.br (k4Pair e).1 :: S₁.mid e ++ [S₁.br (k4Pair e).2] := by
      rcases hjor with ⟨_, h2⟩ | ⟨h1, _⟩
      · rw [← h2]; exact List.getElem_mem hj2
      · rw [← h1]; exact List.getElem_mem hj1
    have hmem_both : ∀ x : ↥({v}ᶜ : Set V),
        x ∈ S₁.br (k4Pair e₀).1 :: S₁.mid e₀ ++ [S₁.br (k4Pair e₀).2] →
        x ∈ S₁.br (k4Pair e).1 :: S₁.mid e ++ [S₁.br (k4Pair e).2] →
        (x = S₁.br (k4Pair e₀).1 ∨ x = S₁.br (k4Pair e₀).2) ∧
        (x = S₁.br (k4Pair e).1 ∨ x = S₁.br (k4Pair e).2) := by
      intro x hx0 hxe
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx0 hxe
      rcases hx0 with (rfl | hx0m) | rfl
      · rcases hxe with (h | hxem) | h
        · exact ⟨Or.inl rfl, Or.inl h⟩
        · exact (S₁.mid_disj_br e _ hxem).elim
        · exact ⟨Or.inl rfl, Or.inr h⟩
      · rcases hxe with (rfl | hxem) | rfl
        · exact (S₁.mid_disj_br e₀ _ hx0m).elim
        · exact (S₁.mid_disj_mid e₀ e hne.symm _ hx0m hxem).elim
        · exact (S₁.mid_disj_br e₀ _ hx0m).elim
      · rcases hxe with (h | hxem) | h
        · exact ⟨Or.inr rfl, Or.inl h⟩
        · exact (S₁.mid_disj_br e _ hxem).elim
        · exact ⟨Or.inr rfl, Or.inr h⟩
    have huB := hmem_both ⟨u, huv⟩ hu_in0 hu_ine
    have hwB := hmem_both ⟨w, hwv⟩ hw_in0 hw_ine
    have huw_sub : (⟨u, huv⟩ : ↥({v}ᶜ : Set V)) ≠ ⟨w, hwv⟩ := fun h => huw (congrArg Subtype.val h)
    have hpeq : k4Pair e₀ = k4Pair e ∨ k4Pair e₀ = ((k4Pair e).2, (k4Pair e).1) := by
      rcases huB.1 with h1 | h1 <;> rcases hwB.1 with h2 | h2
      · exact (huw_sub (h1.trans h2.symm)).elim
      · rcases huB.2 with h3 | h3 <;> rcases hwB.2 with h4 | h4
        · exact (huw_sub (h3.trans h4.symm)).elim
        · left; exact Prod.ext (S₁.br_inj (h1.symm.trans h3)) (S₁.br_inj (h2.symm.trans h4))
        · right; exact Prod.ext (S₁.br_inj (h1.symm.trans h3)) (S₁.br_inj (h2.symm.trans h4))
        · exact (huw_sub (h3.trans h4.symm)).elim
      · rcases huB.2 with h3 | h3 <;> rcases hwB.2 with h4 | h4
        · exact (huw_sub (h3.trans h4.symm)).elim
        · right; exact Prod.ext (S₁.br_inj (h2.symm.trans h4)) (S₁.br_inj (h1.symm.trans h3))
        · left; exact Prod.ext (S₁.br_inj (h2.symm.trans h4)) (S₁.br_inj (h1.symm.trans h3))
        · exact (huw_sub (h3.trans h4.symm)).elim
      · exact (huw_sub (h1.trans h2.symm)).elim
    exact hne (k4Pair_eq_or_swap_imp_eq e₀ e hpeq).symm
  refine ⟨{
    br := br'
    br_inj := Subtype.val_injective.comp S₁.br_inj
    mid := mid'
    mid_nodup := fun e => by
      dsimp [mid']
      split_ifs with he
      · have hm₀_nd : m₀.Nodup := List.Nodup.map Subtype.val_injective (S₁.mid_nodup e₀)
        have hsplit : m₀.take idx ++ m₀.drop idx = m₀ := List.take_append_drop idx m₀
        have hnd2 := List.nodup_append.mp (hsplit ▸ hm₀_nd)
        refine List.nodup_append.mpr ⟨?_, hnd2.2.1, ?_⟩
        · refine List.nodup_append.mpr ⟨hnd2.1, List.nodup_singleton v, fun a ha b hb hEq => ?_⟩
          simp only [List.mem_singleton] at hb; subst hb; subst hEq
          exact hv_not_map e₀ (List.mem_of_mem_take ha)
        · intro a ha b hb hEq
          subst hEq
          rcases List.mem_append.mp ha with ha1 | ha2
          · exact hnd2.2.2 a ha1 a hb rfl
          · simp only [List.mem_singleton] at ha2; subst ha2
            exact hv_not_map e₀ (List.mem_of_mem_drop hb)
      · exact List.Nodup.map Subtype.val_injective (S₁.mid_nodup e)
    mid_disj_br := fun e k => by
      dsimp [mid', br']
      split_ifs with he
      · simp only [newMid0, List.mem_append, List.mem_singleton, not_or]
        refine ⟨⟨fun hm => ?_, (S₁.br k).2⟩, fun hm => ?_⟩
        · obtain ⟨x, hx, hEq⟩ := List.mem_map.mp (List.mem_of_mem_take hm)
          exact S₁.mid_disj_br e₀ k (Subtype.ext hEq ▸ hx)
        · obtain ⟨x, hx, hEq⟩ := List.mem_map.mp (List.mem_of_mem_drop hm)
          exact S₁.mid_disj_br e₀ k (Subtype.ext hEq ▸ hx)
      · intro hm; obtain ⟨x, hx, hEq⟩ := List.mem_map.mp hm
        exact S₁.mid_disj_br e k (Subtype.ext hEq ▸ hx)
    mid_disj_mid := fun e₁ e₂ hne x hx₁ hx₂ => by
      have hmem_new : ∀ z ∈ newMid0, z = v ∨ z ∈ (S₁.mid e₀).map Subtype.val := by
        intro z hz
        simp only [newMid0, List.mem_append, List.mem_singleton] at hz
        rcases hz with (h | rfl) | h
        · exact Or.inr (List.mem_of_mem_take h)
        · exact Or.inl rfl
        · exact Or.inr (List.mem_of_mem_drop h)
      dsimp [mid'] at hx₁ hx₂
      split_ifs at hx₁ hx₂ with h1 h2 h2
      · exact hne (h1.trans h2.symm)
      · rw [h1] at hne
        rcases hmem_new x hx₁ with rfl | hx1'
        · exact hv_not_map e₂ hx₂
        · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx1'
          obtain ⟨b, hb, hEq⟩ := List.mem_map.mp hx₂
          exact S₁.mid_disj_mid e₀ e₂ hne a ha (Subtype.ext hEq ▸ hb)
      · rw [h2] at hne
        rcases hmem_new x hx₂ with rfl | hx2'
        · exact hv_not_map e₁ hx₁
        · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx₁
          obtain ⟨b, hb, hEq⟩ := List.mem_map.mp hx2'
          exact S₁.mid_disj_mid e₁ e₀ hne a ha (Subtype.ext hEq ▸ hb)
      · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx₁
        obtain ⟨b, hb, hEq⟩ := List.mem_map.mp hx₂
        exact S₁.mid_disj_mid e₁ e₂ hne a ha (Subtype.ext hEq ▸ hb)
    cover := fun x => by
      by_cases hxv : x = v
      · subst hxv
        right; refine ⟨e₀, ?_⟩
        simp [mid', newMid0]
      · rcases S₁.cover ⟨x, hxv⟩ with ⟨k, hk⟩ | ⟨e, he⟩
        · exact Or.inl ⟨k, congrArg Subtype.val hk⟩
        · right; refine ⟨e, ?_⟩
          dsimp [mid']
          split_ifs with hee
          · rw [hee] at he
            have hm : x ∈ m₀ := List.mem_map.mpr ⟨⟨x, hxv⟩, he, rfl⟩
            have hsplit : m₀.take idx ++ m₀.drop idx = m₀ := List.take_append_drop idx m₀
            rcases List.mem_append.mp (hsplit.symm ▸ hm) with h | h
            · exact List.mem_append_left _ (List.mem_append_left _ h)
            · exact List.mem_append_right _ h
          · exact List.mem_map.mpr ⟨⟨x, hxv⟩, he, rfl⟩
    adj_iff := fun a b => by
      have hmid'_e₀ : mid' e₀ = newMid0 := if_pos rfl
      have hv_not_chain : ∀ e : Fin 6, v ∉ br' (k4Pair e).1 :: (S₁.mid e).map Subtype.val ++ [br' (k4Pair e).2] := by
        intro e hm
        simp only [br', List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with (h' | h') | h'
        · exact (S₁.br _).2 h'.symm
        · exact hv_not_map e h'
        · exact (S₁.br _).2 h'.symm
      constructor
      · intro hab
        by_cases hav : a = v
        · have hb := (hnb b).mp (hav ▸ hab)
          refine ⟨e₀, ?_⟩
          rw [hmid'_e₀, hnew_chain, hchain_subdiv]
          exact Or.inr (Or.inl ⟨hav, hb⟩)
        · by_cases hbv : b = v
          · have ha := (hnb a).mp (hbv ▸ hab.symm)
            refine ⟨e₀, ?_⟩
            rw [hmid'_e₀, hnew_chain, hchain_subdiv]
            exact Or.inr (Or.inr ⟨hbv, ha⟩)
          · have hab₁ : B₁.Adj ⟨a, hav⟩ ⟨b, hbv⟩ := (hB₁_adj _ _).mpr (Or.inl hab)
            obtain ⟨e, hch⟩ := (S₁.adj_iff ⟨a, hav⟩ ⟨b, hbv⟩).mp hab₁
            refine ⟨e, ?_⟩
            by_cases hee : e = e₀
            · rw [hee] at hch ⊢
              rw [hmid'_e₀, hnew_chain, hchain_subdiv]
              left
              refine ⟨(hchain_map e₀ ⟨a, hav⟩ ⟨b, hbv⟩).mpr hch, ?_⟩
              intro hs
              rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hnotadj hab
              · exact hnotadj hab.symm
            · change ChainAdj (br' (k4Pair e).1 :: (if e = e₀ then newMid0 else (S₁.mid e).map Subtype.val) ++ [br' (k4Pair e).2]) a b
              rw [if_neg hee]
              exact (hchain_map e ⟨a, hav⟩ ⟨b, hbv⟩).mpr hch
      · rintro ⟨e, hch⟩
        by_cases hee : e = e₀
        · rw [hee] at hch
          rw [hmid'_e₀, hnew_chain, hchain_subdiv] at hch
          rcases hch with ⟨hch0, hne_uw⟩ | ⟨rfl, hb⟩ | ⟨rfl, ha⟩
          · have hav : a ≠ v := by
              intro h
              obtain ⟨j, hj1, hj2, hjor⟩ := hch0
              rcases hjor with ⟨h1, _⟩ | ⟨_, h2⟩
              · have hm := List.getElem_mem hj1; rw [h1, h] at hm; exact hv_not_chain e₀ hm
              · have hm := List.getElem_mem hj2; rw [h2, h] at hm; exact hv_not_chain e₀ hm
            have hbv : b ≠ v := by
              intro h
              obtain ⟨j, hj1, hj2, hjor⟩ := hch0
              rcases hjor with ⟨_, h2⟩ | ⟨h1, _⟩
              · have hm := List.getElem_mem hj2; rw [h2, h] at hm; exact hv_not_chain e₀ hm
              · have hm := List.getElem_mem hj1; rw [h1, h] at hm; exact hv_not_chain e₀ hm
            have hab₁ : B₁.Adj ⟨a, hav⟩ ⟨b, hbv⟩ :=
              (S₁.adj_iff _ _).mpr ⟨e₀, (hchain_map e₀ ⟨a, hav⟩ ⟨b, hbv⟩).mp hch0⟩
            exact ((hB₁_adj _ _).mp hab₁).resolve_right hne_uw
          · exact (hnb b).mpr hb
          · exact ((hnb a).mpr ha).symm
        · change ChainAdj (br' (k4Pair e).1 :: (if e = e₀ then newMid0 else (S₁.mid e).map Subtype.val) ++ [br' (k4Pair e).2]) a b at hch
          rw [if_neg hee] at hch
          have hav : a ≠ v := by
            intro h
            obtain ⟨j, hj1, hj2, hjor⟩ := hch
            rcases hjor with ⟨h1, _⟩ | ⟨_, h2⟩
            · have hm := List.getElem_mem hj1; rw [h1, h] at hm; exact hv_not_chain e hm
            · have hm := List.getElem_mem hj2; rw [h2, h] at hm; exact hv_not_chain e hm
          have hbv : b ≠ v := by
            intro h
            obtain ⟨j, hj1, hj2, hjor⟩ := hch
            rcases hjor with ⟨_, h2⟩ | ⟨h1, _⟩
            · have hm := List.getElem_mem hj2; rw [h2, h] at hm; exact hv_not_chain e hm
            · have hm := List.getElem_mem hj1; rw [h1, h] at hm; exact hv_not_chain e hm
          have hab₁ : B₁.Adj ⟨a, hav⟩ ⟨b, hbv⟩ :=
            (S₁.adj_iff _ _).mpr ⟨e, (hchain_map e ⟨a, hav⟩ ⟨b, hbv⟩).mp hch⟩
          rcases (hB₁_adj _ _).mp hab₁ with hB | hs
          · exact hB
          · exfalso
            rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hother_no_uw e hee hch
            · exact hother_no_uw e hee (by
                obtain ⟨j, hj1, hj2, hjor⟩ := hch
                exact ⟨j, hj1, hj2, hjor.symm⟩) }⟩

/-- **Theorem 4B**: Every connected graph `B` with `e(B) - v(B) ≤ 2`, `Δ(B) ≤ 3`, and `δ(B) ≥ 2`
either has a 2-tree ordering or is a subdivision of `K_4`. -/
lemma classify_le_two_maxDeg_three :
    ∀ (M : ℕ) (V : Type) [Fintype V] [DecidableEq V] (B : SimpleGraph V) [DecidableRel B.Adj],
      Fintype.card V = M → B.Connected →
      ((B.edgeSet.ncard : ℤ) - (Fintype.card V : ℤ) ≤ 2) →
      (∀ v : V, B.degree v ≤ 3) → (∀ v : V, 2 ≤ B.degree v) →
      HasKTreeOrder 2 B ∨ Nonempty (K4Subdiv V B) := by
  intro M
  induction M using Nat.strong_induction_on with
  | h M ih =>
    intro V _ _ B _ hM hconn hex hmax hmin
    classical
    by_cases hex1 : (B.edgeSet.ncard : ℤ) - (Fintype.card V : ℤ) ≤ 1
    · exact Or.inl (hasKTreeOrder_two_of_e_sub_v_le_one M V B hM hconn hex1)
    · have hex2 : (B.edgeSet.ncard : ℤ) - (Fintype.card V : ℤ) = 2 := by omega
      have hcard_edge : B.edgeSet.ncard = B.edgeFinset.card := card_edgeSet_eq_edgeFinset B
      have hsum_deg : ∑ v : V, B.degree v = 2 * B.edgeFinset.card := B.sum_degrees_eq_twice_card_edges
      by_cases hall3 : ∀ v : V, B.degree v = 3
      · have h3M : 3 * M = 2 * B.edgeFinset.card := by
          have : ∑ v : V, B.degree v = 3 * M := by
            rw [Finset.sum_congr rfl (fun v _ => hall3 v), Finset.sum_const, Finset.card_univ, smul_eq_mul, hM, mul_comm]
          omega
        have hM4 : Fintype.card V = 4 := by omega
        exact Or.inr (k4Subdiv_of_card_four_deg_three B hM4 hall3)
      · push Not at hall3
        obtain ⟨v, hvne3⟩ := hall3
        have hvdeg2 : B.degree v = 2 := by have := hmin v; have := hmax v; omega
        obtain ⟨u, w, huw, huw_set⟩ := Finset.card_eq_two.mp hvdeg2
        have huv_adj : B.Adj v u := (B.mem_neighborFinset v u).mp (huw_set ▸ Finset.mem_insert_self _ _)
        have hwv_adj : B.Adj v w := (B.mem_neighborFinset v w).mp (huw_set ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        have huv : u ≠ v := (B.ne_of_adj huv_adj).symm
        have hwv : w ≠ v := (B.ne_of_adj hwv_adj).symm
        have hnb_iff : ∀ x, B.Adj v x ↔ x = u ∨ x = w := fun x => by
          rw [← B.mem_neighborFinset, huw_set, Finset.mem_insert, Finset.mem_singleton]
        let u' : ↥({v}ᶜ : Set V) := ⟨u, huv⟩
        let w' : ↥({v}ᶜ : Set V) := ⟨w, hwv⟩
        let B₀ := B.induce ({v}ᶜ : Set V)
        have hcard_compl : Fintype.card ↥({v}ᶜ : Set V) = M - 1 := by rw [card_compl_singleton v, hM]
        have hMpos : 3 ≤ M := by
          have h3 : ({v, u, w} : Finset V).card = 3 := by
            simp [Finset.card_insert_of_notMem, huv.symm, hwv.symm, huw]
          have := h3 ▸ Finset.card_le_univ ({v, u, w} : Finset V)
          omega
        have hedge₀ : B₀.edgeFinset.card = B.edgeFinset.card - 2 := by
          have := B.card_edgeFinset_induce_compl_singleton v
          rw [B.card_edgeFinset_deleteIncidenceSet, hvdeg2] at this
          exact this
        have hle2 : 2 ≤ B.edgeFinset.card := by have := B.degree_le_card_edgeFinset v; omega
        by_cases hadj_uw : B.Adj u w
        · -- Subcase 1: u ~ w already in B! Delete v -> B₀ has e - v = 1 -> HasKTreeOrder 2 B₀ -> append v!
          have hconn₀ : B₀.Connected := by
            refine { preconnected := fun a b => ?_, nonempty := ⟨u'⟩ }
            obtain ⟨p⟩ := hconn a.1 b.1
            suffices ∀ (L : ℕ) (x y : V) (q : B.Walk x y), q.length = L →
                ∀ (hx : x ≠ v) (hy : y ≠ v), B₀.Reachable ⟨x, hx⟩ ⟨y, hy⟩ from
              this p.length a.1 b.1 p rfl a.2 b.2
            intro L
            induction L using Nat.strong_induction_on with
            | h L ihL =>
              intro x y q hqL hx hy
              cases q with
              | nil => exact SimpleGraph.Reachable.refl _
              | @cons _ z _ hxz q₁ =>
                by_cases hz : z = v
                · cases hz
                  cases q₁ with
                  | nil => exact (hy rfl).elim
                  | @cons _ z₂ _ hvz₂ q₂ =>
                    have hz₂ : z₂ ≠ v := (B.ne_of_adj hvz₂).symm
                    have htail := ihL q₂.length (by simp [← hqL]) z₂ y q₂ rfl hz₂ hy
                    have hx_nb := (hnb_iff x).mp hxz.symm
                    have hz₂_nb := (hnb_iff z₂).mp hvz₂
                    have hstep : B₀.Reachable ⟨x, hx⟩ ⟨z₂, hz₂⟩ := by
                      rcases hx_nb with rfl | rfl <;> rcases hz₂_nb with rfl | rfl
                      · exact SimpleGraph.Reachable.refl _
                      · exact SimpleGraph.Adj.reachable hadj_uw
                      · exact SimpleGraph.Adj.reachable hadj_uw.symm
                      · exact SimpleGraph.Reachable.refl _
                    exact hstep.trans htail
                · exact (SimpleGraph.Adj.reachable (show B₀.Adj ⟨x, hx⟩ ⟨z, hz⟩ from hxz)).trans
                    (ihL q₁.length (by simp [← hqL]) z y q₁ rfl hz hy)
          have hex₀ : (B₀.edgeSet.ncard : ℤ) - (Fintype.card ↥({v}ᶜ : Set V) : ℤ) ≤ 1 := by
            rw [card_edgeSet_eq_edgeFinset, hedge₀, hcard_compl]
            rw [hcard_edge, hM] at hex2
            omega
          have hkt₀ := hasKTreeOrder_two_of_e_sub_v_le_one (M - 1) _ B₀ hcard_compl hconn₀ hex₀
          exact Or.inl (hasKTreeOrder_append_deg_two B v u w huv hwv huw
            (fun x hx => (hnb_iff x).mp hx) B₀ (fun _ _ h => h) hadj_uw hkt₀)
        · -- Subcase 2: ¬ B.Adj u w! Suppress v -> B₁ = B₀ ⊔ {u'w'} preserves ALL degrees!
          let B₁ : SimpleGraph ↥({v}ᶜ : Set V) := B₀ ⊔ SimpleGraph.fromEdgeSet {s(u', w')}
          have hB₁_adj : ∀ a b : ↥({v}ᶜ : Set V), B₁.Adj a b ↔ B.Adj a.1 b.1 ∨ s(a.1, b.1) = s(u, w) := by
            intro a b
            simp only [B₁, B₀, SimpleGraph.sup_adj, SimpleGraph.induce_adj, SimpleGraph.fromEdgeSet_adj,
              Set.mem_singleton_iff]
            constructor
            · rintro (h | ⟨hs, _⟩)
              · exact Or.inl h
              · right
                rcases Sym2.eq_iff.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · rw [congrArg Subtype.val h1, congrArg Subtype.val h2]
                · rw [congrArg Subtype.val h1, congrArg Subtype.val h2, Sym2.eq_swap]
            · rintro (h | hs)
              · exact Or.inl h
              · right
                rcases Sym2.eq_iff.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · have ha : a = u' := Subtype.ext h1
                  have hb : b = w' := Subtype.ext h2
                  subst ha; subst hb
                  exact ⟨rfl, fun h => huw (congrArg Subtype.val h)⟩
                · have ha : a = w' := Subtype.ext h1
                  have hb : b = u' := Subtype.ext h2
                  subst ha; subst hb
                  exact ⟨Sym2.eq_swap, fun h => huw (congrArg Subtype.val h).symm⟩
          have hconn₁ : B₁.Connected := by
            refine { preconnected := fun a b => ?_, nonempty := ⟨u'⟩ }
            obtain ⟨p⟩ := hconn a.1 b.1
            suffices ∀ (L : ℕ) (x y : V) (q : B.Walk x y), q.length = L →
                ∀ (hx : x ≠ v) (hy : y ≠ v), B₁.Reachable ⟨x, hx⟩ ⟨y, hy⟩ from
              this p.length a.1 b.1 p rfl a.2 b.2
            intro L
            induction L using Nat.strong_induction_on with
            | h L ihL =>
              intro x y q hqL hx hy
              cases q with
              | nil => exact SimpleGraph.Reachable.refl _
              | @cons _ z _ hxz q₁ =>
                by_cases hz : z = v
                · cases hz
                  cases q₁ with
                  | nil => exact (hy rfl).elim
                  | @cons _ z₂ _ hvz₂ q₂ =>
                    have hz₂ : z₂ ≠ v := (B.ne_of_adj hvz₂).symm
                    have htail := ihL q₂.length (by simp [← hqL]) z₂ y q₂ rfl hz₂ hy
                    have hx_nb := (hnb_iff x).mp hxz.symm
                    have hz₂_nb := (hnb_iff z₂).mp hvz₂
                    have hstep : B₁.Reachable ⟨x, hx⟩ ⟨z₂, hz₂⟩ := by
                      rcases hx_nb with rfl | rfl <;> rcases hz₂_nb with rfl | rfl
                      · exact SimpleGraph.Reachable.refl _
                      · exact SimpleGraph.Adj.reachable ((hB₁_adj _ _).mpr (Or.inr rfl))
                      · exact SimpleGraph.Adj.reachable ((hB₁_adj _ _).mpr (Or.inr Sym2.eq_swap))
                      · exact SimpleGraph.Reachable.refl _
                    exact hstep.trans htail
                · exact (SimpleGraph.Adj.reachable ((hB₁_adj _ _).mpr (Or.inl hxz))).trans
                    (ihL q₁.length (by simp [← hqL]) z y q₁ rfl hz hy)
          -- Every vertex a ∈ V \ {v} has the exact same degree in B₁ as in B!
          have hdeg_eq : ∀ a : ↥({v}ᶜ : Set V), B₁.degree a = B.degree a.1 := by
            intro a
            by_cases hau : a.1 = u
            · have ha_eq : a = u' := Subtype.ext hau
              subst ha_eq
              have hmap : (B.neighborFinset u).erase v = ((B₁.neighborFinset u').erase w').image Subtype.val := by
                ext x
                simp only [Finset.mem_erase, SimpleGraph.mem_neighborFinset, Finset.mem_image]
                constructor
                · rintro ⟨hxv, hux⟩
                  have hxw : x ≠ w := fun h => hadj_uw (h ▸ hux)
                  refine ⟨⟨x, hxv⟩, ⟨fun h => hxw (congrArg Subtype.val h), (hB₁_adj u' ⟨x, hxv⟩).mpr (Or.inl hux)⟩, rfl⟩
                · rintro ⟨⟨x, hxv⟩, ⟨hxw, hux₁⟩, rfl⟩
                  refine ⟨hxv, ((hB₁_adj u' ⟨x, hxv⟩).mp hux₁).resolve_right fun hs => ?_⟩
                  rcases Sym2.eq_iff.mp hs with ⟨_, h2⟩ | ⟨h1, _⟩
                  · exact hxw (Subtype.ext h2)
                  · exact huw h1
              have hv_mem : v ∈ B.neighborFinset u := (B.mem_neighborFinset u v).mpr huv_adj.symm
              have hw_mem : w' ∈ B₁.neighborFinset u' := (B₁.mem_neighborFinset u' w').mpr ((hB₁_adj u' w').mpr (Or.inr rfl))
              have hc1 := congrArg Finset.card hmap
              rw [Finset.card_erase_of_mem hv_mem, Finset.card_image_of_injective _ Subtype.val_injective,
                Finset.card_erase_of_mem hw_mem] at hc1
              have hpos1 : 0 < (B.neighborFinset u).card := Finset.card_pos.mpr ⟨v, hv_mem⟩
              have hpos2 : 0 < (B₁.neighborFinset u').card := Finset.card_pos.mpr ⟨w', hw_mem⟩
              change (B₁.neighborFinset u').card = (B.neighborFinset u).card
              omega
            · by_cases haw : a.1 = w
              · have ha_eq : a = w' := Subtype.ext haw
                subst ha_eq
                have hmap : (B.neighborFinset w).erase v = ((B₁.neighborFinset w').erase u').image Subtype.val := by
                  ext x
                  simp only [Finset.mem_erase, SimpleGraph.mem_neighborFinset, Finset.mem_image]
                  constructor
                  · rintro ⟨hxv, hwx⟩
                    have hxu : x ≠ u := fun h => hadj_uw (h ▸ hwx).symm
                    refine ⟨⟨x, hxv⟩, ⟨fun h => hxu (congrArg Subtype.val h), (hB₁_adj w' ⟨x, hxv⟩).mpr (Or.inl hwx)⟩, rfl⟩
                  · rintro ⟨⟨x, hxv⟩, ⟨hxu, hwx₁⟩, rfl⟩
                    refine ⟨hxv, ((hB₁_adj w' ⟨x, hxv⟩).mp hwx₁).resolve_right fun hs => ?_⟩
                    rcases Sym2.eq_iff.mp hs with ⟨h1, _⟩ | ⟨_, h2⟩
                    · exact huw h1.symm
                    · exact hxu (Subtype.ext h2)
                have hv_mem : v ∈ B.neighborFinset w := (B.mem_neighborFinset w v).mpr hwv_adj.symm
                have hu_mem : u' ∈ B₁.neighborFinset w' := (B₁.mem_neighborFinset w' u').mpr ((hB₁_adj w' u').mpr (Or.inr Sym2.eq_swap))
                have hc1 := congrArg Finset.card hmap
                rw [Finset.card_erase_of_mem hv_mem, Finset.card_image_of_injective _ Subtype.val_injective,
                  Finset.card_erase_of_mem hu_mem] at hc1
                have hpos1 : 0 < (B.neighborFinset w).card := Finset.card_pos.mpr ⟨v, hv_mem⟩
                have hpos2 : 0 < (B₁.neighborFinset w').card := Finset.card_pos.mpr ⟨u', hu_mem⟩
                change (B₁.neighborFinset w').card = (B.neighborFinset w).card
                omega
              · have hmap : B.neighborFinset a.1 = (B₁.neighborFinset a).image Subtype.val := by
                  ext x
                  simp only [SimpleGraph.mem_neighborFinset, Finset.mem_image]
                  constructor
                  · intro hax
                    have hxv : x ≠ v := by
                      rintro rfl
                      rcases (hnb_iff a.1).mp hax.symm with h | h
                      · exact hau h
                      · exact haw h
                    exact ⟨⟨x, hxv⟩, (hB₁_adj a ⟨x, hxv⟩).mpr (Or.inl hax), rfl⟩
                  · rintro ⟨⟨x, hxv⟩, hax₁, rfl⟩
                    exact ((hB₁_adj a ⟨x, hxv⟩).mp hax₁).resolve_right fun hs => by
                      rcases Sym2.eq_iff.mp hs with ⟨h1, _⟩ | ⟨h1, _⟩
                      · exact hau h1
                      · exact haw h1
                have hc := congrArg Finset.card hmap
                rw [Finset.card_image_of_injective _ Subtype.val_injective] at hc
                exact hc.symm
          have hedge₁ : B₁.edgeFinset.card ≤ B₀.edgeFinset.card + 1 := by
            have hsub : B₁.edgeFinset ⊆ insert s(u', w') B₀.edgeFinset := by
              intro e he
              induction e using Sym2.ind with
              | _ a b =>
                rw [SimpleGraph.mem_edgeFinset] at he
                change B₀.Adj a b ∨ (s(a, b) ∈ ({s(u', w')} : Set _) ∧ a ≠ b) at he
                rcases he with he0 | he1
                · exact Finset.mem_insert_of_mem ((SimpleGraph.mem_edgeFinset).mpr he0)
                · exact Finset.mem_insert.mpr (Or.inl (Set.mem_singleton_iff.mp he1.1))
            exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
          have hcard_B₁ : B₁.edgeSet.ncard = B₁.edgeFinset.card := by
            rw [Set.ncard_eq_toFinset_card _ (Set.toFinite _)]; simp [SimpleGraph.edgeFinset]
          have hex₁ : (B₁.edgeSet.ncard : ℤ) - (Fintype.card ↥({v}ᶜ : Set V) : ℤ) ≤ 2 := by
            rw [hcard_B₁, hcard_compl]; rw [hcard_edge, hM] at hex2; omega
          rcases ih (M - 1) (by omega) ↥({v}ᶜ : Set V) B₁ hcard_compl hconn₁ hex₁
              (fun a => (hdeg_eq a).symm ▸ hmax a.1) (fun a => (hdeg_eq a).symm ▸ hmin a.1) with
              hkt₁ | hS₁
          · exact Or.inl (hasKTreeOrder_append_deg_two B v u w huv hwv huw
              (fun x hx => (hnb_iff x).mp hx) B₁ (fun a b h => (hB₁_adj a b).mpr (Or.inl h))
              ((hB₁_adj u' w').mpr (Or.inr rfl)) hkt₁)
          · obtain ⟨S₁⟩ := hS₁
            exact Or.inr (k4Subdiv_insert_deg_two B v u w huv hwv huw hadj_uw hnb_iff B₁ hB₁_adj S₁)

/-- Helper for `k4Subdiv_branch_deg_three`: the 3 incident edges of vertex `k` in `K_4`. -/
def k4Inc : Fin 4 → Fin 3 → Fin 6
  | 0 => ![0, 1, 2]
  | 1 => ![0, 3, 4]
  | 2 => ![1, 3, 5]
  | 3 => ![2, 4, 5]

/-- The "other" endpoint of edge `e` relative to vertex `k`. -/
def k4Other (k : Fin 4) (e : Fin 6) : Fin 4 :=
  if (k4Pair e).1 = k then (k4Pair e).2 else (k4Pair e).1

lemma k4Inc_mem_iff (k : Fin 4) (e : Fin 6) :
    ((k4Pair e).1 = k ∨ (k4Pair e).2 = k) ↔ ∃ r : Fin 3, k4Inc k r = e := by
  revert k e; decide

lemma k4Inc_inj (k : Fin 4) (r₁ r₂ : Fin 3) (h : k4Inc k r₁ = k4Inc k r₂) : r₁ = r₂ := by
  revert k r₁ r₂ h; decide

lemma k4Other_inj (k : Fin 4) (r₁ r₂ : Fin 3) (h : k4Other k (k4Inc k r₁) = k4Other k (k4Inc k r₂)) :
    r₁ = r₂ := by
  revert k r₁ r₂ h; decide

/-- In a `K_4`-subdivision `S`, every branch vertex has degree 3! -/
lemma k4Subdiv_branch_deg_three {V : Type} [Fintype V] [DecidableEq V]
    {B : SimpleGraph V} [DecidableRel B.Adj] (S : K4Subdiv V B) (k : Fin 4) :
    B.degree (S.br k) = 3 := by
  classical
  let nbOf (e : Fin 6) : V :=
    if (k4Pair e).1 = k then (S.mid e ++ [S.br (k4Pair e).2])[0]'(by simp)
    else ((S.br (k4Pair e).1 :: S.mid e)[(S.mid e).length]'(by simp))
  have hnb_eq : B.neighborFinset (S.br k) = (Finset.univ : Finset (Fin 3)).image fun r => nbOf (k4Inc k r) := by
    ext x
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_image, Finset.mem_univ, true_and]
    rw [S.adj_iff]
    constructor
    · rintro ⟨e, i, hi1, hi2, hor⟩
      have hbr_end : (k4Pair e).1 = k ∨ (k4Pair e).2 = k := by
        have hm : S.br k ∈ S.br (k4Pair e).1 :: S.mid e ++ [S.br (k4Pair e).2] := by
          rcases hor with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact h1 ▸ List.getElem_mem hi1
          · exact h2 ▸ List.getElem_mem hi2
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with (h | h) | h
        · exact Or.inl (S.br_inj h.symm)
        · exact (S.mid_disj_br e k h).elim
        · exact Or.inr (S.br_inj h.symm)
      obtain ⟨r, rfl⟩ := (k4Inc_mem_iff k e).mp hbr_end
      refine ⟨r, ?_⟩
      have hnd : (S.br (k4Pair (k4Inc k r)).1 :: S.mid (k4Inc k r) ++ [S.br (k4Pair (k4Inc k r)).2]).Nodup := by
        rw [List.cons_append]
        refine List.nodup_cons.mpr ⟨?_, ?_⟩
        · simp only [List.mem_append, List.mem_singleton, not_or]
          exact ⟨S.mid_disj_br _ _, S.br_inj.ne (k4Pair_ne _)⟩
        · exact List.nodup_append.mpr ⟨S.mid_nodup _, List.nodup_singleton _, fun a ha b hb hEq => by
            simp only [List.mem_singleton] at hb; subst hb; subst hEq; exact S.mid_disj_br _ _ ha⟩
      rcases hbr_end with h1 | h2
      · have hi0 : i = 0 := by
          rcases hor with ⟨ha, _⟩ | ⟨_, hb⟩
          · have h0 : (S.br (k4Pair (k4Inc k r)).1 :: S.mid (k4Inc k r) ++ [S.br (k4Pair (k4Inc k r)).2])[0]'(by simp) = S.br k := by
              simp [h1]
            exact hnd.getElem_inj_iff.mp (ha.trans h0.symm)
          · have h0 : (S.br (k4Pair (k4Inc k r)).1 :: S.mid (k4Inc k r) ++ [S.br (k4Pair (k4Inc k r)).2])[0]'(by simp) = S.br k := by
              simp [h1]
            have := hnd.getElem_inj_iff.mp (hb.trans h0.symm); omega
        subst hi0
        have hx : x = (S.mid (k4Inc k r) ++ [S.br (k4Pair (k4Inc k r)).2])[0]'(by simp) := by
          rcases hor with ⟨_, hb⟩ | ⟨_, hb⟩
          · simpa using hb.symm
          · have h01 : (S.br (k4Pair (k4Inc k r)).1 :: S.mid (k4Inc k r) ++ [S.br (k4Pair (k4Inc k r)).2])[0]'(by simp) =
                (S.br (k4Pair (k4Inc k r)).1 :: S.mid (k4Inc k r) ++ [S.br (k4Pair (k4Inc k r)).2])[1]'(by simp) := by
              simpa [h1] using hb.symm
            have := hnd.getElem_inj_iff.mp h01; omega
        simp [nbOf, h1, hx]
      · have hne1 : (k4Pair (k4Inc k r)).1 ≠ k := fun h => k4Pair_ne (k4Inc k r) (h.trans h2.symm)
        have hi_last : i = (S.mid (k4Inc k r)).length := by
          rcases hor with ⟨ha, _⟩ | ⟨_, hb⟩
          · have hL : (S.br (k4Pair (k4Inc k r)).1 :: S.mid (k4Inc k r) ++ [S.br (k4Pair (k4Inc k r)).2])[(S.mid (k4Inc k r)).length + 1]'(by simp) = S.br k := by
              simp [h2]
            have := hnd.getElem_inj_iff.mp (ha.trans hL.symm); simp at hi2; omega
          · have hL : (S.br (k4Pair (k4Inc k r)).1 :: S.mid (k4Inc k r) ++ [S.br (k4Pair (k4Inc k r)).2])[(S.mid (k4Inc k r)).length + 1]'(by simp) = S.br k := by
              simp [h2]
            have := hnd.getElem_inj_iff.mp (hb.trans hL.symm); omega
        subst hi_last
        have hx : x = (S.br (k4Pair (k4Inc k r)).1 :: S.mid (k4Inc k r))[(S.mid (k4Inc k r)).length]'(by simp) := by
          rcases hor with ⟨ha, _⟩ | ⟨ha, _⟩
          · have hL : (S.br (k4Pair (k4Inc k r)).1 :: S.mid (k4Inc k r) ++ [S.br (k4Pair (k4Inc k r)).2])[(S.mid (k4Inc k r)).length + 1]'(by simp) = S.br k := by
              simp [h2]
            have := hnd.getElem_inj_iff.mp (ha.trans hL.symm); omega
          · have hA : ((S.br (k4Pair (k4Inc k r)).1 :: S.mid (k4Inc k r)) ++ [S.br (k4Pair (k4Inc k r)).2])[(S.mid (k4Inc k r)).length]'(by simp) =
                (S.br (k4Pair (k4Inc k r)).1 :: S.mid (k4Inc k r))[(S.mid (k4Inc k r)).length]'(by simp) :=
              List.getElem_append_left (by simp)
            simpa [List.cons_append] using ha.symm.trans hA
        simp [nbOf, hne1, hx]
    · rintro ⟨r, rfl⟩
      refine ⟨k4Inc k r, ?_⟩
      have hbr_end : (k4Pair (k4Inc k r)).1 = k ∨ (k4Pair (k4Inc k r)).2 = k := (k4Inc_mem_iff k _).mpr ⟨r, rfl⟩
      by_cases h1 : (k4Pair (k4Inc k r)).1 = k
      · refine ⟨0, by simp, by simp, Or.inl ⟨by simp [h1], by simp [nbOf, h1]⟩⟩
      · have h2 : (k4Pair (k4Inc k r)).2 = k := hbr_end.resolve_left h1
        refine ⟨(S.mid (k4Inc k r)).length, by simp, by simp, Or.inr ⟨?_, by simp [h2]⟩⟩
        have hA : ((S.br (k4Pair (k4Inc k r)).1 :: S.mid (k4Inc k r)) ++ [S.br (k4Pair (k4Inc k r)).2])[(S.mid (k4Inc k r)).length]'(by simp) =
            (S.br (k4Pair (k4Inc k r)).1 :: S.mid (k4Inc k r))[(S.mid (k4Inc k r)).length]'(by simp) :=
          List.getElem_append_left (by simp)
        simpa [nbOf, h1, List.cons_append] using hA
  have hnb_inj : Function.Injective (fun r : Fin 3 => nbOf (k4Inc k r)) := by
    intro r₁ r₂ hEq
    dsimp only at hEq
    by_contra hne
    have he_ne : k4Inc k r₁ ≠ k4Inc k r₂ := fun h => hne (k4Inc_inj k r₁ r₂ h)
    have hnb_mem : ∀ r : Fin 3,
        (nbOf (k4Inc k r) ∈ S.mid (k4Inc k r)) ∨
        (nbOf (k4Inc k r) = S.br (k4Other k (k4Inc k r))) := by
      intro r
      dsimp [nbOf, k4Other]
      split_ifs with h1
      · cases hm : S.mid (k4Inc k r) with
        | nil => exact Or.inr (by simp)
        | cons a tl => exact Or.inl (by simp)
      · cases hm : S.mid (k4Inc k r) with
        | nil => exact Or.inr (by simp)
        | cons a tl =>
          left; simp only [List.length_cons, List.getElem_cons_succ]; exact List.getElem_mem (by simp)
    rcases hnb_mem r₁ with h1m | h1b <;> rcases hnb_mem r₂ with h2m | h2b
    · rw [← hEq] at h2m
      exact S.mid_disj_mid _ _ he_ne _ h1m h2m
    · rw [hEq, h2b] at h1m
      exact S.mid_disj_br _ _ h1m
    · rw [← hEq, h1b] at h2m
      exact S.mid_disj_br _ _ h2m
    · have hbr := S.br_inj (h1b.symm.trans (hEq.trans h2b))
      exact hne (k4Other_inj k r₁ r₂ hbr)
  change (B.neighborFinset (S.br k)).card = 3
  rw [hnb_eq, Finset.card_image_of_injective _ hnb_inj, Finset.card_fin]

/-- Any proper connected induced subgraph `H[U]` of a 2-connected graph `H` with `Δ(H) ≤ 3` and
`e(H[U]) - |U| ≤ 2` satisfies `RamseyPoly 2`. -/
lemma ramseyPoly_two_of_proper_induced_in_2conn {V : Type} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (hconn : H.Connected) (h2conn : ∀ v : V, (H.induce ({v}ᶜ : Set V)).Connected)
    (hmax : ∀ v : V, H.degree v ≤ 3) :
    ∀ (M : ℕ) (U : Finset V), U.card = M → M < Fintype.card V →
      (H.induce (U : Set V)).Connected →
      (((H.induce (U : Set V)).edgeSet.ncard : ℤ) - (Fintype.card ↥(U : Set V) : ℤ) ≤ 2) →
      RamseyPoly 2 (H.induce (U : Set V)) := by
  intro M
  induction M using Nat.strong_induction_on with
  | h M ih =>
    intro U hM hMlt hUconn hUex
    classical
    let B := H.induce (U : Set V)
    have hcardB : Fintype.card ↥(U : Set V) = M := (Fintype.card_coe U).trans hM
    by_cases hM2 : M ≤ 2
    · exact ramseyPoly_of_card_le_two (by omega) B (by omega)
    · by_cases hB2conn : ∀ v : ↥(U : Set V), (B.induce ({v}ᶜ : Set ↥(U : Set V))).Connected
      · -- B is 2-connected with |U| ≥ 3, so δ(B) ≥ 2 and Δ(B) ≤ Δ(H) ≤ 3
        have hBmin : ∀ v : ↥(U : Set V), 2 ≤ B.degree v :=
          min_deg_two_of_two_conn B hUconn (by omega) hB2conn
        have hBmax : ∀ v : ↥(U : Set V), B.degree v ≤ 3 := by
          intro v
          have hle : B.degree v ≤ H.degree v.1 := by
            have hsub : (B.neighborFinset v).image Subtype.val ⊆ H.neighborFinset v.1 := by
              intro x hx
              obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
              exact (H.mem_neighborFinset v.1 y.1).mpr ((B.mem_neighborFinset v y).mp hy)
            calc B.degree v = ((B.neighborFinset v).image Subtype.val).card :=
                  (Finset.card_image_of_injective _ Subtype.val_injective).symm
              _ ≤ (H.neighborFinset v.1).card := Finset.card_le_card hsub
          exact hle.trans (hmax v.1)
        rcases classify_le_two_maxDeg_three M ↥(U : Set V) B hcardB hUconn hUex hBmax hBmin with
          hkt | hS
        · exact ramseyPoly_of_kTreeOrder (by omega) hkt
        · obtain ⟨S⟩ := hS -- S is a K_4-subdivision! Exclude |U| = 4 and |U| = 5 using 2-connectedness of H!
          have hM4 : 4 ≤ M := by have := k4Subdiv_card S; omega
          by_cases hM6 : 6 ≤ M
          · exact ramseyPoly_of_k4Subdiv_ge_six S (by omega)
          · -- Every branch vertex of S has degree 3 in B, hence NO edges in H outside U!
            have hbr_no_out : ∀ k : Fin 4, ∀ w : V, w ∉ U → ¬ H.Adj (S.br k).1 w := by
              intro k w hw hadj
              have hdeg3 : B.degree (S.br k) = 3 := k4Subdiv_branch_deg_three S k
              have hsub : insert w ((B.neighborFinset (S.br k)).image Subtype.val) ⊆ H.neighborFinset (S.br k).1 := by
                intro x hx
                rcases Finset.mem_insert.mp hx with rfl | hx'
                · exact (H.mem_neighborFinset _ _).mpr hadj
                · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx'
                  exact (H.mem_neighborFinset _ _).mpr ((B.mem_neighborFinset _ _).mp hy)
              have hwnot : w ∉ (B.neighborFinset (S.br k)).image Subtype.val := by
                intro hm; obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hm; exact hw y.2
              have h4 : 4 ≤ H.degree (S.br k).1 := by
                have h1 := Finset.card_le_card hsub
                rw [Finset.card_insert_of_notMem hwnot, Finset.card_image_of_injective _ Subtype.val_injective] at h1
                change (B.neighborFinset (S.br k)).card = 3 at hdeg3
                change _ ≤ H.degree (S.br k).1 at h1
                omega
              have := hmax (S.br k).1; omega
            have hex_out : ∃ w : V, w ∉ U := by
              have : U.card < (Finset.univ : Finset V).card := by rw [Finset.card_univ]; omega
              obtain ⟨w, _, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card this
              exact ⟨w, hw⟩
            obtain ⟨w₀, hw₀⟩ := hex_out
            by_cases hMeq4 : M = 4
            · -- All vertices of U are branch vertices, so NO edge leaves U -> contradicts H.Connected!
              exfalso
              have hall_br : ∀ x : ↥(U : Set V), ∃ k : Fin 4, S.br k = x := by
                intro x
                rcases S.cover x with ⟨k, hk⟩ | ⟨e, he⟩
                · exact ⟨k, hk⟩
                · have hsum0 : ∑ e' : Fin 6, (S.mid e').length = 0 := by have := k4Subdiv_card S; omega
                  have h0 : (S.mid e).length = 0 :=
                    Nat.eq_zero_of_le_zero ((Finset.single_le_sum (f := fun e' : Fin 6 => (S.mid e').length)
                      (fun _ _ => Nat.zero_le _) (Finset.mem_univ e)).trans hsum0.le)
                  have := List.eq_nil_of_length_eq_zero h0
                  rw [this] at he; exact (List.not_mem_nil he).elim
              obtain ⟨p⟩ := hconn (S.br 0).1 w₀
              have hcross : ∀ (x y : V) (q : H.Walk x y), x ∈ U → y ∉ U →
                  ∃ a ∈ U, ∃ b ∉ U, H.Adj a b := by
                intro x y q
                induction q with
                | nil => intro hx hy; exact (hy hx).elim
                | @cons x z y hxz q ihq =>
                  intro hx hy
                  by_cases hz : z ∈ U
                  · exact ihq hz hy
                  · exact ⟨x, hx, z, hz, hxz⟩
              obtain ⟨a, haU, b, hbnot, hab⟩ := hcross (S.br 0).1 w₀ p (S.br 0).2 hw₀
              obtain ⟨k, hk⟩ := hall_br ⟨a, haU⟩
              exact hbr_no_out k b hbnot (by simpa [hk] using hab)
            · -- M = 5: there is a unique non-branch vertex u₀ ∈ U; deleting u₀ disconnects S.br 0 from w₀!
              exfalso
              have hMeq5 : M = 5 := by omega
              have hsum1 : ∑ e : Fin 6, (S.mid e).length = 1 := by have := k4Subdiv_card S; omega
              have hex_u₀ : ∃ u₀ : ↥(U : Set V), ∀ x : ↥(U : Set V), x ≠ u₀ → ∃ k : Fin 4, S.br k = x := by
                have hex_e : ∃ e₀ : Fin 6, (S.mid e₀).length = 1 := by
                  by_contra hno1
                  push Not at hno1
                  have hge2 : ∀ e : Fin 6, (S.mid e).length = 0 ∨ 2 ≤ (S.mid e).length := fun e => by
                    have := hno1 e; omega
                  by_cases hall0 : ∀ e : Fin 6, (S.mid e).length = 0
                  · have : ∑ e : Fin 6, (S.mid e).length = 0 := Finset.sum_eq_zero fun e _ => hall0 e
                    omega
                  · push Not at hall0
                    obtain ⟨e, he⟩ := hall0
                    have h2 : 2 ≤ (S.mid e).length := (hge2 e).resolve_left he
                    have hle := Finset.single_le_sum (f := fun e' : Fin 6 => (S.mid e').length)
                      (fun _ _ => Nat.zero_le _) (Finset.mem_univ e)
                    omega
                obtain ⟨e₀, he₀⟩ := hex_e
                have hothers : ∀ e : Fin 6, e ≠ e₀ → (S.mid e).length = 0 := by
                  intro e hne
                  have h1 : (S.mid e₀).length + (S.mid e).length ≤ ∑ e' : Fin 6, (S.mid e').length := by
                    have hsub : ({e₀, e} : Finset (Fin 6)) ⊆ Finset.univ := Finset.subset_univ _
                    have := Finset.sum_le_sum_of_subset (f := fun e' : Fin 6 => (S.mid e').length) hsub
                    rwa [Finset.sum_pair hne.symm] at this
                  omega
                obtain ⟨u₀, hu₀⟩ := List.length_eq_one_iff.mp he₀
                refine ⟨u₀, fun x hne => ?_⟩
                rcases S.cover x with ⟨k, hk⟩ | ⟨e, he⟩
                · exact ⟨k, hk⟩
                · by_cases hee : e = e₀
                  · subst hee; rw [hu₀] at he
                    exact (hne (List.mem_singleton.mp he)).elim
                  · rw [List.eq_nil_of_length_eq_zero (hothers e hee)] at he
                    exact (List.not_mem_nil he).elim
              obtain ⟨u₀, hu₀_spec⟩ := hex_u₀
              have hex_k₀ : ∃ k₀ : Fin 4, S.br k₀ ≠ u₀ := by
                by_cases h0 : S.br 0 = u₀
                · exact ⟨1, fun h1 => S.br_inj.ne (by decide : (1 : Fin 4) ≠ 0) (h1.trans h0.symm)⟩
                · exact ⟨0, h0⟩
              obtain ⟨k₀, hk₀⟩ := hex_k₀
              have hk₀v : (S.br k₀).1 ≠ u₀.1 := fun h => hk₀ (Subtype.ext h)
              have hw₀v : w₀ ≠ u₀.1 := fun h => hw₀ (h ▸ u₀.2)
              obtain ⟨p⟩ := (h2conn u₀.1) ⟨(S.br k₀).1, hk₀v⟩ ⟨w₀, hw₀v⟩
              have hcross : ∀ (x y : ↥({u₀.1}ᶜ : Set V)) (q : (H.induce ({u₀.1}ᶜ : Set V)).Walk x y),
                  x.1 ∈ U → y.1 ∉ U → ∃ a : ↥({u₀.1}ᶜ : Set V), a.1 ∈ U ∧ ∃ b : ↥({u₀.1}ᶜ : Set V), b.1 ∉ U ∧ H.Adj a.1 b.1 := by
                intro x y q
                induction q with
                | nil => intro hx hy; exact (hy hx).elim
                | @cons x z y hxz q ihq =>
                  intro hx hy
                  by_cases hz : z.1 ∈ U
                  · exact ihq hz hy
                  · exact ⟨x, hx, z, hz, hxz⟩
              obtain ⟨a, haU, b, hbnot, hab⟩ := hcross ⟨(S.br k₀).1, hk₀v⟩ ⟨w₀, hw₀v⟩ p (S.br k₀).2 hw₀
              have hane : (⟨a.1, haU⟩ : ↥(U : Set V)) ≠ u₀ := fun h => a.2 (congrArg Subtype.val h)
              obtain ⟨k, hk⟩ := hu₀_spec ⟨a.1, haU⟩ hane
              exact hbr_no_out k b.1 hbnot (by simpa [hk] using hab)
      · -- B has a cut vertex! Split B into B₁, B₂ and recurse on U₁, U₂ ⊂ U!
        push Not at hB2conn
        obtain ⟨v, V₁, V₂, hun, hint, hV₁lt, hV₂lt, hnoedge, hconn₁, hconn₂, hex₁, hex₂⟩ :=
          exists_cut_split B hUconn (by omega) hB2conn
        let U₁ : Finset V := V₁.image Subtype.val
        let U₂ : Finset V := V₂.image Subtype.val
        have hU₁card : U₁.card = V₁.card := Finset.card_image_of_injective _ Subtype.val_injective
        have hU₂card : U₂.card = V₂.card := Finset.card_image_of_injective _ Subtype.val_injective
        -- Graph equivalence between B.induce Vᵢ and H.induce Uᵢ
        have heq_iso : ∀ (Vi : Finset ↥(U : Set V)),
            let Ui : Finset V := Vi.image Subtype.val
            ∃ e : ↥(Vi : Set ↥(U : Set V)) ≃ ↥(Ui : Set V),
              ∀ a b, (B.induce (Vi : Set ↥(U : Set V))).Adj a b ↔ (H.induce (Ui : Set V)).Adj (e a) (e b) := by
          intro Vi Ui
          refine ⟨{
            toFun := fun x => ⟨x.1.1, Finset.mem_image.mpr ⟨x.1, x.2, rfl⟩⟩
            invFun := fun y =>
              ⟨Classical.choose (Finset.mem_image.mp y.2), (Classical.choose_spec (Finset.mem_image.mp y.2)).1⟩
            left_inv := fun x => Subtype.ext (Subtype.ext (Classical.choose_spec (Finset.mem_image.mp (Finset.mem_image.mpr ⟨x.1, x.2, rfl⟩))).2)
            right_inv := fun y => Subtype.ext (Classical.choose_spec (Finset.mem_image.mp y.2)).2 }, fun a b => Iff.rfl⟩
        obtain ⟨e₁, he₁⟩ := heq_iso V₁
        obtain ⟨e₂, he₂⟩ := heq_iso V₂
        have hU₁conn : (H.induce (U₁ : Set V)).Connected := by
          refine { preconnected := fun a b => ?_, nonempty := ⟨e₁ (Classical.choice hconn₁.nonempty)⟩ }
          obtain ⟨p⟩ := hconn₁ (e₁.symm a) (e₁.symm b)
          have hmap : (H.induce (U₁ : Set V)).Reachable (e₁ (e₁.symm a)) (e₁ (e₁.symm b)) :=
            p.map ⟨e₁, fun {x y} h => (he₁ x y).mp h⟩ |> SimpleGraph.Walk.reachable
          simpa using hmap
        have hU₂conn : (H.induce (U₂ : Set V)).Connected := by
          refine { preconnected := fun a b => ?_, nonempty := ⟨e₂ (Classical.choice hconn₂.nonempty)⟩ }
          obtain ⟨p⟩ := hconn₂ (e₂.symm a) (e₂.symm b)
          have hmap : (H.induce (U₂ : Set V)).Reachable (e₂ (e₂.symm a)) (e₂ (e₂.symm b)) :=
            p.map ⟨e₂, fun {x y} h => (he₂ x y).mp h⟩ |> SimpleGraph.Walk.reachable
          simpa using hmap
        have hedge_iso : ∀ (Vi : Finset ↥(U : Set V)) (ei : ↥(Vi : Set ↥(U : Set V)) ≃ ↥((Vi.image Subtype.val) : Set V)),
            (∀ a b, (B.induce (Vi : Set ↥(U : Set V))).Adj a b ↔ (H.induce ((Vi.image Subtype.val) : Set V)).Adj (ei a) (ei b)) →
            (H.induce ((Vi.image Subtype.val) : Set V)).edgeSet.ncard = (B.induce (Vi : Set ↥(U : Set V))).edgeSet.ncard := by
          intro Vi ei hei
          rw [card_edgeSet_eq_edgeFinset, card_edgeSet_eq_edgeFinset]
          have hbij : (H.induce ((Vi.image Subtype.val) : Set V)).edgeFinset =
              (B.induce (Vi : Set ↥(U : Set V))).edgeFinset.image (Sym2.map ei) := by
            ext e
            induction e using Sym2.ind with
            | _ x y =>
              simp only [SimpleGraph.mem_edgeFinset, Finset.mem_image]
              constructor
              · intro hxy
                exact ⟨s(ei.symm x, ei.symm y), (hei _ _).mpr (by simpa using hxy), by simp⟩
              · rintro ⟨e', he', hEq⟩
                induction e' using Sym2.ind with
                | _ a b =>
                  rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                  · exact (hei a b).mp he'
                  · exact ((hei a b).mp he').symm
          rw [hbij, Finset.card_image_of_injective _ (Sym2.map.injective ei.injective)]
        have hcU₁ : Fintype.card ↥(U₁ : Set V) = U₁.card := Fintype.card_coe U₁
        have hcV₁ : Fintype.card ↥(V₁ : Set ↥(U : Set V)) = V₁.card := Fintype.card_coe V₁
        have hcU₂ : Fintype.card ↥(U₂ : Set V) = U₂.card := Fintype.card_coe U₂
        have hcV₂ : Fintype.card ↥(V₂ : Set ↥(U : Set V)) = V₂.card := Fintype.card_coe V₂
        have hU₁ex : ((H.induce (U₁ : Set V)).edgeSet.ncard : ℤ) - (Fintype.card ↥(U₁ : Set V) : ℤ) ≤ 2 := by
          rw [hedge_iso V₁ e₁ he₁, hcU₁, hU₁card, ← hcV₁]; exact hex₁.trans hUex
        have hU₂ex : ((H.induce (U₂ : Set V)).edgeSet.ncard : ℤ) - (Fintype.card ↥(U₂ : Set V) : ℤ) ≤ 2 := by
          rw [hedge_iso V₂ e₂ he₂, hcU₂, hU₂card, ← hcV₂]; exact hex₂.trans hUex
        have hR₁ : RamseyPoly 2 (B.induce (V₁ : Set ↥(U : Set V))) :=
          ramseyPoly_of_embedding e₁ e₁.injective (fun a b h => (he₁ a b).mp h)
            (ih U₁.card (by omega) U₁ rfl (by omega) hU₁conn hU₁ex)
        have hR₂ : RamseyPoly 2 (B.induce (V₂ : Set ↥(U : Set V))) :=
          ramseyPoly_of_embedding e₂ e₂.injective (fun a b h => (he₂ a b).mp h)
            (ih U₂.card (by omega) U₂ rfl (by omega) hU₂conn hU₂ex)
        exact ramseyPoly_glue B V₁ V₂ v hun hint hnoedge hR₁ hR₂

lemma hasKTreeOrder_three_of_card_le_five {V : Type} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) (hcard : Fintype.card V ≤ 5)
    (hex : (H.edgeSet.ncard : ℤ) - (Fintype.card V : ℤ) ≤ 4) :
    HasKTreeOrder 3 H := by
  classical
  by_cases h4 : Fintype.card V ≤ 4
  · exact hasKTreeOrder_of_card_le H h4
  · have h5 : Fintype.card V = 5 := by omega
    have hle9 : H.edgeFinset.card ≤ 9 := by
      have := card_edgeSet_eq_edgeFinset H; omega
    -- K_5 has 10 edges, so there is a non-edge (u, w) in H!
    have hex_nonedge : ∃ u w : V, u ≠ w ∧ ¬ H.Adj u w := by
      by_contra hall
      push Not at hall
      have hdeg4 : ∀ v : V, H.degree v = 4 := by
        intro v
        have hnb : H.neighborFinset v = Finset.univ.erase v := by
          ext x
          simp only [SimpleGraph.mem_neighborFinset, Finset.mem_erase, Finset.mem_univ, and_true]
          exact ⟨fun h => (H.ne_of_adj h).symm, fun h => hall v x h.symm⟩
        change (H.neighborFinset v).card = 4
        rw [hnb, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, h5]
      have hsum := H.sum_degrees_eq_twice_card_edges
      have h20 : ∑ v : V, H.degree v = 20 := by
        rw [Finset.sum_congr rfl (fun v _ => hdeg4 v), Finset.sum_const, Finset.card_univ, smul_eq_mul, h5]
      omega
    obtain ⟨u, w, huw, hnotadj⟩ := hex_nonedge
    let e0 : Fin 5 ≃ V := (finCongr h5.symm).trans (Fintype.equivFin V).symm
    let iu := e0.symm u
    let iw := e0.symm w
    have hiuw : iu ≠ iw := fun h => huw (by simpa [iu, iw] using congrArg e0 h)
    -- Swap iu to 3 and iw to 4
    let σ1 : Equiv.Perm (Fin 5) := Equiv.swap 3 iu
    let σ2 : Equiv.Perm (Fin 5) := Equiv.swap 4 (σ1.symm iw)
    let e : Fin 5 ≃ V := (σ2.trans σ1).trans e0
    have he3 : e 3 = u := by
      have h1 : σ1.symm iw ≠ 3 := by
        intro h; have := congrArg σ1 h; simp [σ1] at this; exact hiuw this.symm
      have h2 : σ2 3 = 3 := Equiv.swap_apply_of_ne_of_ne (by decide) h1.symm
      simp [e, h2, σ1, iu]
    have he4 : e 4 = w := by simp [e, σ2, σ1, iw]
    let H' : SimpleGraph V :=
      { Adj := fun a b => a ≠ b ∧ s(a, b) ≠ s(u, w)
        symm := ⟨fun a b h => ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩⟩
        loopless := ⟨fun a h => h.1 rfl⟩ }
    let e' : Fin (Fintype.card V) ≃ V := (finCongr h5).trans e
    refine ⟨H', e', ?_, ?_, ?_⟩
    · intro a b hab
      refine ⟨H.ne_of_adj hab, fun hs => ?_⟩
      rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hnotadj hab
      · exact hnotadj hab.symm
    · intro i j hi hj hij
      refine ⟨e'.injective.ne hij, fun hs => ?_⟩
      have h4i : e' i ≠ w := by
        intro h; have := e'.injective (h.trans (show w = e' ⟨4, by omega⟩ by simpa [e'] using he4.symm))
        have := congrArg Fin.val this; dsimp at this; omega
      have h4j : e' j ≠ w := by
        intro h; have := e'.injective (h.trans (show w = e' ⟨4, by omega⟩ by simpa [e'] using he4.symm))
        have := congrArg Fin.val this; dsimp at this; omega
      rcases Sym2.eq_iff.mp hs with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact h4j h2
      · exact h4i h1
    · intro i hi
      have hi4 : i.1 = 4 := by omega
      have hei : e' i = w := by
        have hi_eq : i = ⟨4, by omega⟩ := Fin.ext hi4
        rw [hi_eq]; simpa [e'] using he4
      let S : Finset (Fin (Fintype.card V)) := {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩}
      refine ⟨S, ?_, ?_, ?_, ?_⟩
      · simp [S, Finset.card_insert_of_notMem, Fin.ext_iff]
      · intro j hj; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with rfl | rfl | rfl <;> dsimp <;> omega
      · intro j hj
        rw [hei]
        have hj4 : j.1 < 4 := by omega
        have hj_ne_w : e' j ≠ w := fun h => by
          have := e'.injective (h.trans (show w = e' ⟨4, by omega⟩ by simpa [e'] using he4.symm))
          have := congrArg Fin.val this; dsimp at this; omega
        have hj3_iff : e' j = u ↔ j.1 = 3 := by
          constructor
          · intro h
            have := e'.injective (h.trans (show u = e' ⟨3, by omega⟩ by simpa [e'] using he3.symm))
            exact congrArg Fin.val this
          · intro h
            have hj_eq : j = ⟨3, by omega⟩ := Fin.ext h
            rw [hj_eq]; simpa [e'] using he3
        simp only [H', hj_ne_w, ne_eq, not_false_eq_true, true_and, S, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hs
          have hne3 : j.1 ≠ 3 := fun h => hs (by rw [hj3_iff.mpr h])
          have : j.1 = 0 ∨ j.1 = 1 ∨ j.1 = 2 := by omega
          rcases this with h | h | h
          · exact Or.inl (Fin.ext h)
          · exact Or.inr (Or.inl (Fin.ext h))
          · exact Or.inr (Or.inr (Fin.ext h))
        · intro hmem hs
          rcases Sym2.eq_iff.mp hs with ⟨h1, _⟩ | ⟨h1, _⟩
          · have h3 := hj3_iff.mp h1
            rcases hmem with rfl | rfl | rfl <;> dsimp at h3 <;> omega
          · exact hj_ne_w h1
      · intro j₁ hj₁ j₂ hj₂ hne
        refine ⟨e'.injective.ne hne, fun hs => ?_⟩
        have hne_w : ∀ j ∈ S, e' j ≠ w := fun j hj h => by
          have := e'.injective (h.trans (show w = e' ⟨4, by omega⟩ by simpa [e'] using he4.symm))
          have hv := congrArg Fin.val this
          simp only [S, Finset.mem_insert, Finset.mem_singleton] at hj
          rcases hj with rfl | rfl | rfl <;> dsimp at hv <;> omega
        rcases Sym2.eq_iff.mp hs with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact hne_w j₂ hj₂ h2
        · exact hne_w j₁ hj₁ h1

/-- **Theorem 1 (`k = 3`)**: Every connected graph `H` with `e(H) - v(H) ≤ 4` satisfies `RamseyPoly 3 H`. -/
lemma ramseyPoly_three_of_e_sub_v_le_four :
    ∀ (M : ℕ) (V : Type) [Fintype V] (H : SimpleGraph V),
      Fintype.card V = M → H.Connected →
      ((H.edgeSet.ncard : ℤ) - (Fintype.card V : ℤ) ≤ 4) →
      RamseyPoly 3 H := by
  intro M
  induction M using Nat.strong_induction_on with
  | h M ih =>
    intro V _ H hM hconn hex
    classical
    by_cases hM5 : M ≤ 5
    · exact ramseyPoly_of_kTreeOrder (by omega) (hasKTreeOrder_three_of_card_le_five H (by omega) hex)
    · by_cases h2conn : ∀ v : V, (H.induce ({v}ᶜ : Set V)).Connected
      · -- H is 2-connected on M ≥ 6 vertices!
        have hneV : (Finset.univ : Finset V).Nonempty :=
          Finset.card_pos.mp (by rw [Finset.card_univ, hM]; omega)
        obtain ⟨v, _, hvmax⟩ := Finset.exists_max_image (Finset.univ : Finset V) (fun x => H.degree x) hneV
        by_cases hΔ2 : H.degree v ≤ 2
        · -- Δ(H) ≤ 2 ⇒ 2e(H) ≤ 2v(H) ⇒ e(H) - v(H) ≤ 0 ≤ 1 ⇒ RamseyPoly 2 H ⇒ RamseyPoly 3 H
          have hsum := H.sum_degrees_eq_twice_card_edges
          have hle2M : ∑ x : V, H.degree x ≤ 2 * M := by
            calc ∑ x : V, H.degree x ≤ ∑ _x : V, 2 := Finset.sum_le_sum fun x _ => (hvmax x (Finset.mem_univ _)).trans hΔ2
              _ = 2 * M := by simp [hM, mul_comm]
          have hex1 : (H.edgeSet.ncard : ℤ) - (Fintype.card V : ℤ) ≤ 1 := by
            rw [card_edgeSet_eq_edgeFinset, hM]; omega
          exact ramseyPoly_mono_exp (by omega) (ramseyPoly_of_e_sub_v_le_one H hconn hex1)
        · -- Δ(H) ≥ 3: delete v, show H' = H - v satisfies RamseyPoly 2 H', then ramseyPoly_add_vertex!
          apply ramseyPoly_add_vertex H v
          let H' := H.induce ({v}ᶜ : Set V)
          have hconn' : H'.Connected := h2conn v
          have hcard' : Fintype.card ↥({v}ᶜ : Set V) = M - 1 := by rw [card_compl_singleton v, hM]
          have hedge' : H'.edgeFinset.card = H.edgeFinset.card - H.degree v := by
            have := H.card_edgeFinset_induce_compl_singleton v
            rw [H.card_edgeFinset_deleteIncidenceSet] at this
            exact this
          have hle_deg : H.degree v ≤ H.edgeFinset.card := H.degree_le_card_edgeFinset v
          have hcard_H : H.edgeSet.ncard = H.edgeFinset.card := card_edgeSet_eq_edgeFinset H
          have hcard_H' : H'.edgeSet.ncard = H'.edgeFinset.card := card_edgeSet_eq_edgeFinset H'
          by_cases hΔ4 : 4 ≤ H.degree v
          · have hex' : (H'.edgeSet.ncard : ℤ) - (Fintype.card ↥({v}ᶜ : Set V) : ℤ) ≤ 1 := by
              rw [hcard_H', hedge', hcard']
              rw [hcard_H, hM] at hex
              omega
            exact ramseyPoly_of_e_sub_v_le_one H' hconn' hex'
          · -- Δ(H) = 3! Then U = Finset.univ.erase v has e(H[U]) - |U| ≤ 2!
            have hΔ3 : H.degree v = 3 := by omega
            have hmax3 : ∀ x : V, H.degree x ≤ 3 := fun x => (hvmax x (Finset.mem_univ _)).trans hΔ3.le
            let U : Finset V := Finset.univ.erase v
            have hUcard : U.card = M - 1 := by
              rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, hM]
            have hUset : (U : Set V) = ({v}ᶜ : Set V) := by ext x; simp [U]
            have hUconn : (H.induce (U : Set V)).Connected := by rwa [hUset]
            have hUex : ((H.induce (U : Set V)).edgeSet.ncard : ℤ) - (Fintype.card ↥(U : Set V) : ℤ) ≤ 2 := by
              have heq_e : (H.induce (U : Set V)).edgeSet.ncard = H'.edgeSet.ncard := by rw [hUset]
              have heq_c : Fintype.card ↥(U : Set V) = M - 1 := (Fintype.card_coe U).trans hUcard
              rw [heq_e, heq_c, hcard_H', hedge']
              rw [hcard_H, hM] at hex
              omega
            have hRU := ramseyPoly_two_of_proper_induced_in_2conn H hconn h2conn hmax3
              (M - 1) U hUcard (by omega) hUconn hUex
            have hxU : ∀ x : ↥({v}ᶜ : Set V), x.1 ∈ U := fun x => Finset.mem_erase.mpr ⟨x.2, Finset.mem_univ _⟩
            exact ramseyPoly_of_embedding (fun x : ↥({v}ᶜ : Set V) => (⟨x.1, hxU x⟩ : ↥(U : Set V)))
              (fun a b h => Subtype.ext (congrArg (fun z : ↥(U : Set V) => z.1) h)) (fun _ _ h => h) hRU
      · -- H has a cut vertex! Split and recurse via ramseyPoly_glue
        push Not at h2conn
        obtain ⟨v, V₁, V₂, hun, hint, hV₁lt, hV₂lt, hnoedge, hconn₁, hconn₂, hex₁, hex₂⟩ :=
          exists_cut_split H hconn (by omega) h2conn
        have hR₁ : RamseyPoly 3 (H.induce (V₁ : Set V)) :=
          ih V₁.card (by omega) ↥(V₁ : Set V) (H.induce (V₁ : Set V)) (Fintype.card_coe V₁) hconn₁ (hex₁.trans hex)
        have hR₂ : RamseyPoly 3 (H.induce (V₂ : Set V)) :=
          ih V₂.card (by omega) ↥(V₂ : Set V) (H.induce (V₂ : Set V)) (Fintype.card_coe V₂) hconn₂ (hex₂.trans hex)
        exact ramseyPoly_glue H V₁ V₂ v hun hint hnoedge hR₁ hR₂

end OMA.Proof_arxiv_2202_10388_R1_H1

theorem OMA.solution : OMA.R_arxiv_2202_10388_R1.H1 := by
  intro k hk1 hk3 V _ H hconn hex hdeg
  classical
  have hk_cases : k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases hk_cases with rfl | rfl | rfl
  · -- k = 1: vacuous because δ(H) ≥ 2 ⇒ e(H) - v(H) ≥ 0 > C(2, 2) - 2 = -1
    exfalso
    have hsum := H.sum_degrees_eq_twice_card_edges
    have hge : 2 * Fintype.card V ≤ ∑ v : V, H.degree v := by
      calc 2 * Fintype.card V = ∑ _v : V, 2 := by simp [mul_comm]
        _ ≤ ∑ v : V, H.degree v := Finset.sum_le_sum fun v _ => by
            rw [← OMA.Proof_arxiv_2202_10388_R1_H1.neighborSet_ncard_eq_degree H v]
            exact hdeg v
    have hcard_e := OMA.Proof_arxiv_2202_10388_R1_H1.card_edgeSet_eq_edgeFinset H
    norm_num [Nat.choose] at hex
    omega
  · -- k = 2: e(H) - v(H) ≤ C(3, 2) - 2 = 1
    have hex1 : (H.edgeSet.ncard : ℤ) - (Fintype.card V : ℤ) ≤ 1 := by
      norm_num [Nat.choose] at hex; omega
    exact OMA.Proof_arxiv_2202_10388_R1_H1.ramseyPoly_of_e_sub_v_le_one H hconn hex1
  · -- k = 3: e(H) - v(H) ≤ C(4, 2) - 2 = 4
    have hex4 : (H.edgeSet.ncard : ℤ) - (Fintype.card V : ℤ) ≤ 4 := by
      norm_num [Nat.choose] at hex; omega
    exact OMA.Proof_arxiv_2202_10388_R1_H1.ramseyPoly_three_of_e_sub_v_le_four (Fintype.card V) V H rfl hconn hex4
