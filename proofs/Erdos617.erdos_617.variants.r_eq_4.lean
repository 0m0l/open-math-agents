import FormalConjectures.ErdosProblems.«617»

/-
# Proof of Erdős Problem 617 (r = 4)

Direct elementary proof of the Erdős-Gyárfás (1999) theorem for `r = 4`:
every 4-coloring of `K_17` contains a 5-subset missing at least one color.
-/

namespace OMA_Erdos617_R4

open Finset SimpleGraph
open scoped Classical

noncomputable section Helpers

variable {V : Type*}

private abbrev deg (G : SimpleGraph V) (S : Finset V) (u : V) : ℕ :=
  (S.filter (G.Adj u)).card

private abbrev cut (G : SimpleGraph V) (A B : Finset V) : ℕ :=
  ∑ a ∈ A, deg G B a

private abbrev e2 (G : SimpleGraph V) (S : Finset V) : ℕ :=
  cut G S S

private def IsClique (G : SimpleGraph V) (Q : Finset V) : Prop :=
  ∀ u ∈ Q, ∀ v ∈ Q, u ≠ v → G.Adj u v

private def IsIndep (G : SimpleGraph V) (I : Finset V) : Prop :=
  ∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v

private def NoIndep3 (G : SimpleGraph V) (X : Finset V) : Prop :=
  ∀ a ∈ X, ∀ b ∈ X, ∀ c ∈ X, a ≠ b → a ≠ c → b ≠ c → G.Adj a b ∨ G.Adj a c ∨ G.Adj b c

private lemma cut_symm (G : SimpleGraph V) (A B : Finset V) : cut G A B = cut G B A := by
  simp only [cut, deg, card_filter]; rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by simp [G.adj_comm]

private lemma deg_union (G : SimpleGraph V) {A B : Finset V} (h : Disjoint A B) (u : V) :
    deg G (A ∪ B) u = deg G A u + deg G B u := by
  simp only [deg, filter_union, card_union_of_disjoint (h.mono (filter_subset _ _) (filter_subset _ _))]

private lemma deg_insert (G : SimpleGraph V) {S : Finset V} {x u : V} (hx : x ∉ S) :
    deg G (insert x S) u = (if G.Adj u x then 1 else 0) + deg G S u := by
  simp only [deg, filter_insert]
  split_ifs with h
  · rw [card_insert_of_notMem (fun hm => hx (mem_filter.mp hm).1)]; omega
  · omega

private lemma e2_insert (G : SimpleGraph V) {S : Finset V} {x : V} (hx : x ∉ S) :
    e2 G (insert x S) = e2 G S + 2 * deg G S x := by
  have h1 : deg G (insert x S) x = deg G S x := by rw [deg_insert G hx]; simp
  have h2 : ∑ u ∈ S, deg G (insert x S) u = deg G S x + e2 G S := by
    rw [sum_congr rfl fun u _ => by rw [deg_insert G hx, if_congr (G.adj_comm u x) rfl rfl], sum_add_distrib]
    simp only [← card_filter]
  simp only [e2, cut, sum_insert hx, h1, h2]; omega

private lemma even_e2 (G : SimpleGraph V) (S : Finset V) : Even (e2 G S) := by
  induction S using Finset.induction_on with
  | empty => simp [e2, cut]
  | insert x s hx ih => rw [e2_insert G hx]; exact ih.add (even_two_mul _)

private lemma e2_clique (G : SimpleGraph V) {Q : Finset V} (hQ : IsClique G Q) :
    e2 G Q = Q.card * (Q.card - 1) := by
  have hdeg : ∀ u ∈ Q, deg G Q u = Q.card - 1 := fun u hu => by
    have heq : Q.filter (G.Adj u) = Q.erase u := by
      ext v; simp only [mem_filter, mem_erase]
      exact ⟨fun ⟨hv, h⟩ => ⟨h.ne', hv⟩, fun ⟨hne, hv⟩ => ⟨hv, hQ u hu v hv hne.symm⟩⟩
    rw [deg, heq, card_erase_of_mem hu]
  simp only [e2, cut, sum_congr rfl hdeg, sum_const, smul_eq_mul]

private lemma e2_le_card_mul (G : SimpleGraph V) (S : Finset V) : e2 G S ≤ S.card * (S.card - 1) :=
  (sum_le_sum fun u hu => (card_le_card fun v hv =>
    mem_erase.mpr ⟨(mem_filter.mp hv).2.ne', (mem_filter.mp hv).1⟩).trans
    (by rw [card_erase_of_mem hu])).trans (by simp)

private lemma exists_nonadj_of_e2_lt (G : SimpleGraph V) {S : Finset V}
    (hlt : e2 G S < S.card * (S.card - 1)) : ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ ¬ G.Adj u v := by
  by_contra h; push Not at h; rw [e2_clique G h] at hlt; exact lt_irrefl _ hlt

private lemma indep5 {G : SimpleGraph V}
    (hlb : ∀ S : Finset V, S.card = 5 → ¬ IsIndep G S) {a b c d e : V}
    (hne : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e ∧ b ≠ c ∧ b ≠ d ∧ b ≠ e ∧ c ≠ d ∧ c ≠ e ∧ d ≠ e)
    (hna : ¬G.Adj a b ∧ ¬G.Adj a c ∧ ¬G.Adj a d ∧ ¬G.Adj a e ∧
           ¬G.Adj b c ∧ ¬G.Adj b d ∧ ¬G.Adj b e ∧ ¬G.Adj c d ∧ ¬G.Adj c e ∧ ¬G.Adj d e) : False := by
  refine hlb {a, b, c, d, e} ?_ fun u hu v hv => ?_
  · rw [card_insert_of_notMem (by simp [hne.1, hne.2.1, hne.2.2.1, hne.2.2.2.1]),
      card_insert_of_notMem (by simp [hne.2.2.2.2.1, hne.2.2.2.2.2.1, hne.2.2.2.2.2.2.1]),
      card_insert_of_notMem (by simp [hne.2.2.2.2.2.2.2.1, hne.2.2.2.2.2.2.2.2.1]),
      card_insert_of_notMem (by simp [hne.2.2.2.2.2.2.2.2.2]), card_singleton]
  · simp only [mem_insert, mem_singleton] at hu hv
    rcases hu with h1 | h1 | h1 | h1 | h1 <;> rcases hv with h2 | h2 | h2 | h2 | h2 <;> rw [h1, h2]
    all_goals first
      | exact G.loopless.irrefl _
      | exact hna.1 | exact fun h => hna.1 h.symm
      | exact hna.2.1 | exact fun h => hna.2.1 h.symm
      | exact hna.2.2.1 | exact fun h => hna.2.2.1 h.symm
      | exact hna.2.2.2.1 | exact fun h => hna.2.2.2.1 h.symm
      | exact hna.2.2.2.2.1 | exact fun h => hna.2.2.2.2.1 h.symm
      | exact hna.2.2.2.2.2.1 | exact fun h => hna.2.2.2.2.2.1 h.symm
      | exact hna.2.2.2.2.2.2.1 | exact fun h => hna.2.2.2.2.2.2.1 h.symm
      | exact hna.2.2.2.2.2.2.2.1 | exact fun h => hna.2.2.2.2.2.2.2.1 h.symm
      | exact hna.2.2.2.2.2.2.2.2.1 | exact fun h => hna.2.2.2.2.2.2.2.2.1 h.symm
      | exact hna.2.2.2.2.2.2.2.2.2 | exact fun h => hna.2.2.2.2.2.2.2.2.2 h.symm

private lemma noIndep3_of_pair {G : SimpleGraph V}
    (hlb : ∀ S : Finset V, S.card = 5 → ¬ IsIndep G S)
    {x y : V} (hxy : x ≠ y) (hnxy : ¬ G.Adj x y) {W : Finset V}
    (hW : ∀ z ∈ W, z ≠ x ∧ z ≠ y ∧ ¬ G.Adj x z ∧ ¬ G.Adj y z) : NoIndep3 G W :=
  fun a ha b hb c hc hab hac hbc => by
    by_contra h; push Not at h
    have ha' := hW a ha; have hb' := hW b hb; have hc' := hW c hc
    exact indep5 hlb
      ⟨hxy, ha'.1.symm, hb'.1.symm, hc'.1.symm, ha'.2.1.symm, hb'.2.1.symm, hc'.2.1.symm, hab, hac, hbc⟩
      ⟨hnxy, ha'.2.2.1, hb'.2.2.1, hc'.2.2.1, ha'.2.2.2, hb'.2.2.2, hc'.2.2.2, h.1, h.2.1, h.2.2⟩

private lemma clique_nbhd_le_one (G : SimpleGraph V) (hub : ∀ S : Finset V, S.card = 5 → e2 G S ≤ 14)
    {Q : Finset V} (hQ4 : Q.card = 4) (hQ : IsClique G Q) {v : V} (hv : v ∉ Q) : deg G Q v ≤ 1 := by
  have h14 := hub (insert v Q) (by rw [card_insert_of_notMem hv, hQ4])
  rw [e2_insert G hv, e2_clique G hQ, hQ4] at h14; omega

private lemma nbhd_e2_le_six (G : SimpleGraph V) (hub : ∀ S : Finset V, S.card = 5 → e2 G S ≤ 14)
    {y : V} {M : Finset V} (hM4 : M.card = 4) (hMy : ∀ m ∈ M, G.Adj y m) : e2 G M ≤ 6 := by
  have hyM : y ∉ M := fun h => G.loopless.irrefl y (hMy y h)
  have h14 := hub (insert y M) (by rw [card_insert_of_notMem hyM, hM4])
  have hd : deg G M y = 4 := by rw [deg, filter_true_of_mem hMy, hM4]
  rw [e2_insert G hyM, hd] at h14; omega

private lemma nonadj_clique (G : SimpleGraph V) {X : Finset V} (hX : NoIndep3 G X) {v : V} (hv : v ∈ X) :
    IsClique G ((X.erase v).filter (fun w => ¬ G.Adj v w)) := fun a ha b hb hab => by
  obtain ⟨ha', hna⟩ := mem_filter.mp ha; obtain ⟨hav, haX⟩ := mem_erase.mp ha'
  obtain ⟨hb', hnb⟩ := mem_filter.mp hb; obtain ⟨hbv, hbX⟩ := mem_erase.mp hb'
  rcases hX v hv a haX b hbX hav.symm hbv.symm hab with h | h | h
  · exact absurd h hna
  · exact absurd h hnb
  · exact h

private lemma exists_avoid2 (G : SimpleGraph V) (hub : ∀ S : Finset V, S.card = 5 → e2 G S ≤ 14)
    {Q : Finset V} (hQ4 : Q.card = 4) (hQ : IsClique G Q) {u v : V} (hu : u ∉ Q) (hv : v ∉ Q) :
    ∃ q ∈ Q, ¬ G.Adj u q ∧ ¬ G.Adj v q := by
  have h1 := clique_nbhd_le_one G hub hQ4 hQ hu
  have h2 := clique_nbhd_le_one G hub hQ4 hQ hv
  dsimp only [deg] at h1 h2
  have hcov : (Q.filter (G.Adj u) ∪ Q.filter (G.Adj v)).card ≤ 2 := (card_union_le _ _).trans (by omega)
  obtain ⟨q, hq⟩ := card_pos.mp (by
    rw [card_sdiff_of_subset (union_subset (filter_subset _ _) (filter_subset _ _)), hQ4]; omega :
    0 < (Q \ (Q.filter (G.Adj u) ∪ Q.filter (G.Adj v))).card)
  obtain ⟨hqQ, hqn⟩ := mem_sdiff.mp hq
  simp only [mem_union, mem_filter, not_or, not_and] at hqn
  exact ⟨q, hqQ, hqn.1 hqQ, hqn.2 hqQ⟩

private lemma compl_of_K4_clique (G : SimpleGraph V) (hub : ∀ S : Finset V, S.card = 5 → e2 G S ≤ 14)
    {W Q R : Finset V} (hW : NoIndep3 G W) (hQW : Q ⊆ W) (hQ4 : Q.card = 4) (hQ : IsClique G Q)
    (hR : R ⊆ W \ Q) : IsClique G R := fun w1 hw1 w2 hw2 h12 => by
  have hw1' := mem_sdiff.mp (hR hw1); have hw2' := mem_sdiff.mp (hR hw2)
  obtain ⟨q, hqQ, hq1, hq2⟩ := exists_avoid2 G hub hQ4 hQ hw1'.2 hw2'.2
  rcases hW q (hQW hqQ) w1 hw1'.1 w2 hw2'.1
    (fun h => hw1'.2 (h ▸ hqQ)) (fun h => hw2'.2 (h ▸ hqQ)) h12 with h | h | h
  · exact absurd h.symm hq1
  · exact absurd h.symm hq2
  · exact h

private lemma deg_ge4_of_no_K4 (G : SimpleGraph V) {W : Finset V}
    (hW8 : W.card = 8) (hW : NoIndep3 G W) (hno : ¬ ∃ Q ⊆ W, Q.card = 4 ∧ IsClique G Q)
    {w : V} (hw : w ∈ W) : 4 ≤ deg G W w := by
  have hna : ((W.erase w).filter (fun z => ¬ G.Adj w z)).card ≤ 3 := by
    by_contra h4; push Not at h4
    obtain ⟨Q, hQsub, hQ4⟩ := exists_subset_card_eq h4
    have hcl := nonadj_clique G hW hw
    exact hno ⟨Q, hQsub.trans ((filter_subset _ _).trans (erase_subset _ _)), hQ4,
      fun a ha b hb hab => hcl a (hQsub ha) b (hQsub hb) hab⟩
  have hsum : ((W.erase w).filter (G.Adj w)).card +
      ((W.erase w).filter (fun z => ¬ G.Adj w z)).card = 7 := by
    rw [card_filter_add_card_filter_not, card_erase_of_mem hw, hW8]
  have hdeg_eq : deg G W w = ((W.erase w).filter (G.Adj w)).card := by
    simp only [deg]; congr 1; ext z; simp only [mem_filter, mem_erase]
    exact ⟨fun ⟨hz, h⟩ => ⟨⟨h.ne', hz⟩, h⟩, fun ⟨⟨_, hz⟩, h⟩ => ⟨hz, h⟩⟩
  omega

private lemma split_star (G : SimpleGraph V) {S : Finset V} {x : V} (hx : x ∈ S) :
    let N := S.filter (G.Adj x)
    let U := (S.erase x) \ N
    Disjoint N U ∧ U.card = S.card - 1 - N.card ∧
    (∀ u ∈ N, deg G S u = 1 + deg G N u + deg G U u) ∧
    (∀ y ∈ U, deg G S y = deg G N y + deg G U y) ∧
    e2 G S = N.card + (∑ u ∈ N, deg G S u) + (∑ y ∈ U, deg G S y) := by
  intro N U
  have hxN : x ∉ N := fun h => G.loopless.irrefl x (mem_filter.mp h).2
  have hxU : x ∉ U := fun h => (mem_erase.mp (mem_sdiff.mp h).1).1 rfl
  have hNsub : N ⊆ S.erase x := fun u hu => mem_erase.mpr ⟨(mem_filter.mp hu).2.ne', (mem_filter.mp hu).1⟩
  have hdisj : Disjoint N U := disjoint_sdiff_self_right
  have hxNU : x ∉ N ∪ U := fun h => by rcases mem_union.mp h with h | h; exact hxN h; exact hxU h
  have hpart : insert x (N ∪ U) = S := by
    ext v; simp only [mem_insert, mem_union, U, mem_sdiff, mem_erase]
    constructor
    · rintro (rfl | h | ⟨⟨_, hv⟩, _⟩); exact hx; exact (mem_filter.mp h).1; exact hv
    · intro hv
      by_cases h1 : v = x; exact Or.inl h1
      by_cases h2 : v ∈ N; exact Or.inr (Or.inl h2)
      exact Or.inr (Or.inr ⟨⟨h1, hv⟩, h2⟩)
  refine ⟨hdisj, by rw [card_sdiff_of_subset hNsub, card_erase_of_mem hx], ?_, ?_, ?_⟩
  · intro u hu; rw [← hpart, deg_insert G hxNU, deg_union G hdisj]; simp [(mem_filter.mp hu).2.symm]; omega
  · intro y hy; rw [← hpart, deg_insert G hxNU, deg_union G hdisj]
    have hn : ¬ G.Adj y x := fun h => (mem_sdiff.mp hy).2 (mem_filter.mpr ⟨(mem_erase.mp (mem_sdiff.mp hy).1).2, h.symm⟩)
    simp [hn]
  · have h0 : e2 G S = ∑ v ∈ insert x (N ∪ U), deg G S v := by rw [hpart]
    rw [h0, sum_insert hxNU, sum_union hdisj]; dsimp only [deg, N]; omega

private lemma ramseySix (G : SimpleGraph V) {Y : Finset V} (hY6 : 6 ≤ Y.card) (hY : NoIndep3 G Y) :
    ∃ T ⊆ Y, T.card = 3 ∧ IsClique G T := by
  obtain ⟨v, hv⟩ := card_pos.mp (by omega : 0 < Y.card)
  let N := (Y.erase v).filter (G.Adj v); let M := (Y.erase v).filter (fun w => ¬ G.Adj v w)
  have hsum : N.card + M.card = Y.card - 1 := by rw [card_filter_add_card_filter_not, card_erase_of_mem hv]
  by_cases hM : 3 ≤ M.card
  · obtain ⟨T, hTM, hT3⟩ := exists_subset_card_eq hM
    have hcl := nonadj_clique G hY hv
    exact ⟨T, hTM.trans ((filter_subset _ _).trans (erase_subset _ _)), hT3,
      fun a ha b hb hab => hcl a (hTM ha) b (hTM hb) hab⟩
  · obtain ⟨S, hSN, hS3⟩ := exists_subset_card_eq (by omega : 3 ≤ N.card)
    obtain ⟨a, ha⟩ := card_pos.mp (by omega : 0 < S.card)
    obtain ⟨b, hb⟩ := card_pos.mp (by rw [card_erase_of_mem ha]; omega : 0 < (S.erase a).card)
    obtain ⟨c, hc⟩ := card_pos.mp
      (by rw [card_erase_of_mem hb, card_erase_of_mem ha]; omega : 0 < ((S.erase a).erase b).card)
    have hb' := mem_erase.mp hb; have hc1 := mem_erase.mp hc; have hc2 := mem_erase.mp hc1.2
    have memY : ∀ x ∈ S, x ∈ Y ∧ G.Adj v x := fun x hx =>
      ⟨(mem_erase.mp (mem_filter.mp (hSN hx)).1).2, (mem_filter.mp (hSN hx)).2⟩
    have mkT : ∀ {p q : V}, p ∈ S → q ∈ S → G.Adj p q → ∃ T ⊆ Y, T.card = 3 ∧ IsClique G T :=
      fun {p q} hp hq hpq => by
        have hvp := (memY p hp).2; have hvq := (memY q hq).2
        refine ⟨{v, p, q}, fun z hz => ?_,
          by rw [card_insert_of_notMem (by simp [hvp.ne, hvq.ne]),
            card_insert_of_notMem (by simp [hpq.ne]), card_singleton],
          fun x hx y hy hxy => ?_⟩
        · simp only [mem_insert, mem_singleton] at hz
          rcases hz with h | h | h <;> rw [h]
          exact hv; exact (memY p hp).1; exact (memY q hq).1
        · simp only [mem_insert, mem_singleton] at hx hy
          rcases hx with h1 | h1 | h1 <;> rcases hy with h2 | h2 | h2 <;> rw [h1, h2] at hxy ⊢
          all_goals first | exact absurd rfl hxy | exact hvp | exact hvp.symm
                          | exact hvq | exact hvq.symm | exact hpq | exact hpq.symm
    rcases hY a (memY a ha).1 b (memY b hb'.2).1 c (memY c hc2.2).1
      hb'.1.symm hc2.1.symm hc1.1.symm with h | h | h
    · exact mkT ha hb'.2 h
    · exact mkT ha hc2.2 h
    · exact mkT hb'.2 hc2.2 h

private lemma ramseyNine (G : SimpleGraph V) {X : Finset V} (hX9 : 9 ≤ X.card) (hX : NoIndep3 G X) :
    ∃ Q ⊆ X, Q.card = 4 ∧ IsClique G Q := by
  obtain ⟨X9, hsub, hcard9⟩ := exists_subset_card_eq hX9
  have hX9' : NoIndep3 G X9 := fun a ha b hb c hc => hX a (hsub ha) b (hsub hb) c (hsub hc)
  by_cases hex : ∃ v ∈ X9, 4 ≤ ((X9.erase v).filter (fun w => ¬ G.Adj v w)).card
  · obtain ⟨v, hv, h4⟩ := hex
    obtain ⟨Q, hQsub, hQ4⟩ := exists_subset_card_eq h4
    have hcl := nonadj_clique G hX9' hv
    exact ⟨Q, hQsub.trans ((filter_subset _ _).trans ((erase_subset _ _).trans hsub)), hQ4,
      fun a ha b hb hab => hcl a (hQsub ha) b (hQsub hb) hab⟩
  · push Not at hex
    have hdeg_c : ∀ v ∈ X9, deg Gᶜ X9 v = ((X9.erase v).filter (fun w => ¬ G.Adj v w)).card := fun v _ => by
      simp only [deg]; congr 1; ext w; simp only [mem_filter, mem_erase, compl_adj]
      exact ⟨fun ⟨hw, hne, hna⟩ => ⟨⟨hne.symm, hw⟩, hna⟩, fun ⟨⟨hne, hw⟩, hna⟩ => ⟨hw, hne.symm, hna⟩⟩
    have hle27 : e2 Gᶜ X9 ≤ 27 :=
      (sum_le_sum (g := fun _ => 3) fun v hv => by rw [hdeg_c v hv]; have := hex v hv; omega).trans_eq
        (by rw [sum_const, smul_eq_mul, hcard9])
    obtain ⟨k, hk⟩ := even_e2 Gᶜ X9
    obtain ⟨v, hv, hv2⟩ : ∃ v ∈ X9, deg Gᶜ X9 v ≤ 2 := by
      by_contra hall; push Not at hall
      have : 27 ≤ e2 Gᶜ X9 := (by rw [sum_const, smul_eq_mul, hcard9] : 27 = ∑ _v ∈ X9, 3).trans_le
        (sum_le_sum fun v hv => by have := hall v hv; omega)
      omega
    let Y := (X9.erase v).filter (G.Adj v)
    have hY6 : 6 ≤ Y.card := by
      have hsum : Y.card + ((X9.erase v).filter (fun w => ¬ G.Adj v w)).card = 8 := by
        rw [card_filter_add_card_filter_not, card_erase_of_mem hv, hcard9]
      rw [hdeg_c v hv] at hv2; omega
    obtain ⟨T, hTY, hT3, hTcl⟩ := ramseySix G hY6 (fun a ha b hb c hc =>
      hX9' a (mem_erase.mp (mem_filter.mp ha).1).2 b (mem_erase.mp (mem_filter.mp hb).1).2
        c (mem_erase.mp (mem_filter.mp hc).1).2)
    have hvT : v ∉ T := fun h => (mem_erase.mp (mem_filter.mp (hTY h)).1).1 rfl
    refine ⟨insert v T, insert_subset (hsub hv) (hTY.trans ((filter_subset _ _).trans ((erase_subset _ _).trans hsub))),
      by rw [card_insert_of_notMem hvT, hT3], fun a ha b hb hab => ?_⟩
    simp only [mem_insert] at ha hb
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · exact absurd rfl hab
    · exact (mem_filter.mp (hTY hb)).2
    · exact (mem_filter.mp (hTY ha)).2.symm
    · exact hTcl a ha b hb hab

private lemma pair_partition [Fintype V] (G : SimpleGraph V) (hV : Fintype.card V = 17)
    {x y : V} (hxy : x ≠ y) (hnadj : ¬ G.Adj x y) :
    ((univ.filter (G.Adj x)) ∪ (univ.filter (G.Adj y))).card +
      (univ.filter (fun z => z ≠ x ∧ z ≠ y ∧ ¬ G.Adj x z ∧ ¬ G.Adj y z)).card = 15 := by
  let Nx := univ.filter (G.Adj x); let Ny := univ.filter (G.Adj y)
  let W := univ.filter (fun z => z ≠ x ∧ z ≠ y ∧ ¬ G.Adj x z ∧ ¬ G.Adj y z)
  have hdisj : Disjoint (Nx ∪ Ny) W := disjoint_left.mpr fun z hz1 hz2 => by
    have h2 := (mem_filter.mp hz2).2
    rcases mem_union.mp hz1 with h | h
    · exact h2.2.2.1 (mem_filter.mp h).2
    · exact h2.2.2.2 (mem_filter.mp h).2
  have hunion : (Nx ∪ Ny) ∪ W = (univ.erase x).erase y := by
    ext z; simp only [Nx, Ny, W, mem_union, mem_filter, mem_univ, true_and, and_true, mem_erase]
    constructor
    · rintro ((h | h) | ⟨hzx, hzy, _, _⟩)
      · exact ⟨fun heq => hnadj (heq ▸ h), h.ne'⟩
      · exact ⟨h.ne', fun heq => hnadj (heq ▸ h.symm)⟩
      · exact ⟨hzy, hzx⟩
    · rintro ⟨hzy, hzx⟩
      by_cases h1 : G.Adj x z; exact Or.inl (Or.inl h1)
      by_cases h2 : G.Adj y z; exact Or.inl (Or.inr h2)
      exact Or.inr ⟨hzx, hzy, h1, h2⟩
  rw [← card_union_of_disjoint hdisj, hunion,
    card_erase_of_mem (mem_erase.mpr ⟨hxy.symm, mem_univ _⟩),
    card_erase_of_mem (mem_univ _), card_univ, hV]

private lemma common_nonadj_le_eight [Fintype V] (G : SimpleGraph V)
    (hlb : ∀ S : Finset V, S.card = 5 → ¬ IsIndep G S)
    (hub : ∀ S : Finset V, S.card = 5 → e2 G S ≤ 14)
    {x y : V} (hxy : x ≠ y) (hnadj : ¬ G.Adj x y) :
    (univ.filter (fun z => z ≠ x ∧ z ≠ y ∧ ¬ G.Adj x z ∧ ¬ G.Adj y z)).card ≤ 8 := by
  set W := univ.filter (fun z => z ≠ x ∧ z ≠ y ∧ ¬ G.Adj x z ∧ ¬ G.Adj y z)
  have hW : NoIndep3 G W := noIndep3_of_pair hlb hxy hnadj fun z hz => (mem_filter.mp hz).2
  by_contra h9; push Not at h9
  obtain ⟨Q, hQW, hQ4, hQcl⟩ := ramseyNine G (by omega : 9 ≤ W.card) hW
  obtain ⟨R, hRWQ, hR5⟩ := exists_subset_card_eq (by rw [card_sdiff_of_subset hQW]; omega : 5 ≤ (W \ Q).card)
  have h14 := hub R hR5
  rw [e2_clique G (compl_of_K4_clique G hub hW hQW hQ4 hQcl hRWQ), hR5] at h14
  omega

private lemma deg_add_deg_ge [Fintype V] (G : SimpleGraph V) (hV : Fintype.card V = 17)
    (hlb : ∀ S : Finset V, S.card = 5 → ¬ IsIndep G S)
    (hub : ∀ S : Finset V, S.card = 5 → e2 G S ≤ 14)
    {x y : V} (hxy : x ≠ y) (hnadj : ¬ G.Adj x y) :
    7 + ((univ.filter (G.Adj x)) ∩ (univ.filter (G.Adj y))).card ≤ deg G univ x + deg G univ y := by
  have hW8 := common_nonadj_le_eight G hlb hub hxy hnadj
  have h15 := pair_partition G hV hxy hnadj
  have hinc := card_union_add_card_inter (univ.filter (G.Adj x)) (univ.filter (G.Adj y))
  dsimp only [deg]; omega

private lemma case_deg_three [Fintype V] (G : SimpleGraph V) (hV : Fintype.card V = 17)
    (he : e2 G univ ≤ 68) (hlb : ∀ S : Finset V, S.card = 5 → ¬ IsIndep G S)
    (hub : ∀ S : Finset V, S.card = 5 → e2 G S ≤ 14)
    {x : V} (hx3 : deg G univ x = 3) (hmin : ∀ v : V, 3 ≤ deg G univ v) : False := by
  obtain ⟨_, hUcard, hdegN, hdegU, htot⟩ := split_star G (mem_univ x)
  set N := univ.filter (G.Adj x); set U := (univ.erase x) \ N
  have hN3 : N.card = 3 := hx3
  have hU13 : U.card = 13 := by rw [hUcard, card_univ, hV, hN3]
  have hU_nadj : ∀ y ∈ U, y ≠ x ∧ ¬ G.Adj x y := fun y hy =>
    ⟨(mem_erase.mp (mem_sdiff.mp hy).1).1, fun h => (mem_sdiff.mp hy).2 (mem_filter.mpr ⟨mem_univ _, h⟩)⟩
  have hdegU_ge4 : ∀ y ∈ U, 4 ≤ deg G U y := fun y hy => by
    have h7 := deg_add_deg_ge G hV hlb hub (hU_nadj y hy).1.symm (hU_nadj y hy).2
    have hinter : (N ∩ univ.filter (G.Adj y)).card = deg G N y := by
      congr 1; ext z; simp only [N, mem_inter, mem_filter, mem_univ, true_and]
    have hsp := hdegU y hy; rw [hx3, hinter] at h7; omega
  have hsumN : ∑ u ∈ N, deg G univ u = 3 + e2 G N + cut G N U := by
    rw [sum_congr rfl hdegN, sum_add_distrib, sum_add_distrib]; simp [hN3]
  have hsumU : ∑ y ∈ U, deg G univ y = cut G U N + e2 G U := by rw [sum_congr rfl hdegU, sum_add_distrib]
  have hN_ge : 9 ≤ ∑ u ∈ N, deg G univ u :=
    (by rw [sum_const, smul_eq_mul, hN3] : 9 = ∑ _u ∈ N, 3).trans_le (sum_le_sum fun u _ => hmin u)
  have heN_le : e2 G N ≤ 6 := (e2_le_card_mul G N).trans (by rw [hN3])
  have heU_le : e2 G U ≤ 56 := by rw [cut_symm G U N] at hsumU; omega
  obtain ⟨y, hyU, hy4⟩ : ∃ y ∈ U, deg G U y = 4 := by
    by_contra hall; push Not at hall
    have : 65 ≤ e2 G U := (by rw [sum_const, smul_eq_mul, hU13] : 65 = ∑ _y ∈ U, 5).trans_le
      (sum_le_sum fun y hy => by have := hdegU_ge4 y hy; have := hall y hy; omega)
    omega
  obtain ⟨hdisjMW, hWcard, hdegM, hdegW_U, _⟩ := split_star G hyU
  set M := U.filter (G.Adj y); set W := (U.erase y) \ M
  have hM4 : M.card = 4 := hy4
  have hW8 : W.card = 8 := by rw [hWcard, hU13, hM4]
  have hW_nadj : ∀ w ∈ W, w ∈ U ∧ w ≠ y ∧ ¬ G.Adj y w := fun w hw =>
    ⟨(mem_erase.mp (mem_sdiff.mp hw).1).2, (mem_erase.mp (mem_sdiff.mp hw).1).1,
      fun h => (mem_sdiff.mp hw).2 (mem_filter.mpr ⟨(mem_erase.mp (mem_sdiff.mp hw).1).2, h⟩)⟩
  have hW_no3 : NoIndep3 G W := noIndep3_of_pair hlb (hU_nadj y hyU).1.symm (hU_nadj y hyU).2
    fun w hw => ⟨(hU_nadj w (hW_nadj w hw).1).1, (hW_nadj w hw).2.1,
      (hU_nadj w (hW_nadj w hw).1).2, (hW_nadj w hw).2.2⟩
  by_cases hK4 : ∃ Q1 ⊆ W, Q1.card = 4 ∧ IsClique G Q1
  · obtain ⟨Q1, hQ1W, hQ1_4, hQ1cl⟩ := hK4
    let Q2 := W \ Q1
    have hQ2_4 : Q2.card = 4 := by rw [card_sdiff_of_subset hQ1W, hW8, hQ1_4]
    have hQ2cl := compl_of_K4_clique G hub hW_no3 hQ1W hQ1_4 hQ1cl Subset.rfl
    have heM6 : e2 G M ≤ 6 := nbhd_e2_le_six G hub hM4 (fun m hm => (mem_filter.mp hm).2)
    obtain ⟨m1, hm1, m2, hm2, hm12, hnm12⟩ :=
      exists_nonadj_of_e2_lt G (by rw [hM4]; omega : e2 G M < M.card * (M.card - 1))
    have hm1_nQ1 : m1 ∉ Q1 := fun h => disjoint_left.mp hdisjMW hm1 (hQ1W h)
    have hm2_nQ1 : m2 ∉ Q1 := fun h => disjoint_left.mp hdisjMW hm2 (hQ1W h)
    have hm1_nQ2 : m1 ∉ Q2 := fun h => disjoint_left.mp hdisjMW hm1 (mem_sdiff.mp h).1
    have hm2_nQ2 : m2 ∉ Q2 := fun h => disjoint_left.mp hdisjMW hm2 (mem_sdiff.mp h).1
    obtain ⟨a1, ha1Q1, hna11, hna12⟩ := exists_avoid2 G hub hQ1_4 hQ1cl hm1_nQ1 hm2_nQ1
    have ha1_nQ2 : a1 ∉ Q2 := fun h => (mem_sdiff.mp h).2 ha1Q1
    have h1Q2 := clique_nbhd_le_one G hub hQ2_4 hQ2cl hm1_nQ2
    have h2Q2 := clique_nbhd_le_one G hub hQ2_4 hQ2cl hm2_nQ2
    have ha1Q2 := clique_nbhd_le_one G hub hQ2_4 hQ2cl ha1_nQ2
    dsimp only [deg] at h1Q2 h2Q2 ha1Q2
    obtain ⟨b1, hb1⟩ := card_pos.mp (by
      have hcov : (Q2.filter (G.Adj m1) ∪ Q2.filter (G.Adj m2) ∪ Q2.filter (G.Adj a1)).card ≤ 3 :=
        (card_union_le _ _).trans ((Nat.add_le_add_right (card_union_le _ _) _).trans (by omega))
      rw [card_sdiff_of_subset (union_subset (union_subset (filter_subset _ _) (filter_subset _ _)) (filter_subset _ _)),
        hQ2_4]; omega :
      0 < (Q2 \ (Q2.filter (G.Adj m1) ∪ Q2.filter (G.Adj m2) ∪ Q2.filter (G.Adj a1))).card)
    obtain ⟨hb1Q2, hb1not⟩ := mem_sdiff.mp hb1
    simp only [mem_union, mem_filter, not_or, not_and] at hb1not
    have hm1x := hU_nadj m1 (mem_filter.mp hm1).1; have hm2x := hU_nadj m2 (mem_filter.mp hm2).1
    have ha1x := hU_nadj a1 (hW_nadj a1 (hQ1W ha1Q1)).1
    have hb1x := hU_nadj b1 (hW_nadj b1 (mem_sdiff.mp hb1Q2).1).1
    exact indep5 hlb
      ⟨hm1x.1.symm, hm2x.1.symm, ha1x.1.symm, hb1x.1.symm, hm12,
        fun h => hm1_nQ1 (h ▸ ha1Q1), fun h => hm1_nQ2 (h ▸ hb1Q2),
        fun h => hm2_nQ1 (h ▸ ha1Q1), fun h => hm2_nQ2 (h ▸ hb1Q2), fun h => ha1_nQ2 (h ▸ hb1Q2)⟩
      ⟨hm1x.2, hm2x.2, ha1x.2, hb1x.2, hnm12, hna11, hb1not.1.1 hb1Q2,
        hna12, hb1not.1.2 hb1Q2, hb1not.2 hb1Q2⟩
  · have hcutMW : cut G W M ≤ 4 := by
      have hsub : W ⊆ U := fun w hw => (hW_nadj w hw).1
      have hcomp : 20 ≤ ∑ z ∈ U \ W, deg G U z := by
        have hc : (U \ W).card = 5 := by rw [card_sdiff_of_subset hsub, hU13, hW8]
        exact (by rw [sum_const, smul_eq_mul, hc] : 20 = ∑ _z ∈ U \ W, 4).trans_le
          (sum_le_sum fun z hz => hdegU_ge4 z (mem_sdiff.mp hz).1)
      have hadd : ∑ w ∈ W, deg G U w + ∑ z ∈ U \ W, deg G U z = e2 G U := by
        rw [← sum_union disjoint_sdiff_self_right, union_sdiff_of_subset hsub]
      have hsumW : 32 ≤ ∑ w ∈ W, deg G W w :=
        (by rw [sum_const, smul_eq_mul, hW8] : 32 = ∑ _w ∈ W, 4).trans_le
          (sum_le_sum fun w hw => deg_ge4_of_no_K4 G hW8 hW_no3 hK4 hw)
      have hsp : ∑ w ∈ W, deg G U w = cut G W M + ∑ w ∈ W, deg G W w := by
        rw [sum_congr rfl hdegW_U, sum_add_distrib]
      omega
    have hsumM : ∑ m ∈ M, deg G U m = 4 + e2 G M + cut G M W := by
      rw [sum_congr rfl hdegM, sum_add_distrib, sum_add_distrib]; simp [hM4]
    have hsumM_ge : 16 ≤ ∑ m ∈ M, deg G U m :=
      (by rw [sum_const, smul_eq_mul, hM4] : 16 = ∑ _m ∈ M, 4).trans_le
        (sum_le_sum fun m hm => hdegU_ge4 m (mem_filter.mp hm).1)
    have heM6 : e2 G M ≤ 6 := nbhd_e2_le_six G hub hM4 (fun m hm => (mem_filter.mp hm).2)
    rw [cut_symm G W M] at hcutMW; omega

private lemma case_reg_four [Fintype V] (G : SimpleGraph V) (hV : Fintype.card V = 17)
    (hlb : ∀ S : Finset V, S.card = 5 → ¬ IsIndep G S)
    (hub : ∀ S : Finset V, S.card = 5 → e2 G S ≤ 14)
    (hreg : ∀ v : V, deg G univ v = 4) : False := by
  have hhasK4 : ∃ Q : Finset V, Q.card = 4 ∧ IsClique G Q := by
    obtain ⟨x⟩ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨_, hUcard, hdegN, _, _⟩ := split_star G (mem_univ x)
    set N := univ.filter (G.Adj x); set U := (univ.erase x) \ N
    have hN4 : N.card = 4 := hreg x
    have hcut_pos : 0 < cut G N U := by
      have hsumN : ∑ u ∈ N, deg G univ u = 4 + e2 G N + cut G N U := by
        rw [sum_congr rfl hdegN, sum_add_distrib, sum_add_distrib]; simp [hN4]
      have h16 : ∑ u ∈ N, deg G univ u = 16 := by simp [hreg, hN4]
      have heN6 : e2 G N ≤ 6 := nbhd_e2_le_six G hub hN4 (fun u hu => (mem_filter.mp hu).2)
      omega
    obtain ⟨u, huN, hu_pos⟩ : ∃ u ∈ N, 0 < deg G U u := by
      by_contra hall; push Not at hall
      have : cut G N U = 0 := sum_eq_zero fun u hu => Nat.eq_zero_of_le_zero (hall u hu)
      omega
    obtain ⟨y, hy⟩ := card_pos.mp hu_pos; obtain ⟨hyU, huy⟩ := mem_filter.mp hy
    have hxy : x ≠ y := (mem_erase.mp (mem_sdiff.mp hyU).1).1.symm
    have hnxy : ¬ G.Adj x y := fun h => (mem_sdiff.mp hyU).2 (mem_filter.mpr ⟨mem_univ _, h⟩)
    set W := univ.filter (fun z => z ≠ x ∧ z ≠ y ∧ ¬ G.Adj x z ∧ ¬ G.Adj y z)
    have hW8 : W.card = 8 := by
      have hle8 : W.card ≤ 8 := common_nonadj_le_eight G hlb hub hxy hnxy
      have h15 : ((univ.filter (G.Adj x)) ∪ (univ.filter (G.Adj y))).card + W.card = 15 :=
        pair_partition G hV hxy hnxy
      have hinter1 : 1 ≤ ((univ.filter (G.Adj x)) ∩ (univ.filter (G.Adj y))).card :=
        card_pos.mpr ⟨u, mem_inter.mpr ⟨huN, mem_filter.mpr ⟨mem_univ _, huy.symm⟩⟩⟩
      have hinc := card_union_add_card_inter (univ.filter (G.Adj x)) (univ.filter (G.Adj y))
      have hx4 := hreg x; have hy4 := hreg y; dsimp only [deg] at hx4 hy4; omega
    have hW_no3 : NoIndep3 G W := noIndep3_of_pair hlb hxy hnxy fun z hz => (mem_filter.mp hz).2
    by_cases hWK4 : ∃ Q ⊆ W, Q.card = 4 ∧ IsClique G Q
    · obtain ⟨Q, _, hQ4, hQcl⟩ := hWK4; exact ⟨Q, hQ4, hQcl⟩
    · have hdegW4 : ∀ w ∈ W, deg G W w = 4 := fun w hw => by
        have hge := deg_ge4_of_no_K4 G hW8 hW_no3 hWK4 hw
        have hle : deg G W w ≤ 4 := (card_le_card (filter_subset_filter _ (subset_univ _))).trans_eq (hreg w)
        omega
      have hno_out : ∀ w ∈ W, ∀ z ∉ W, ¬ G.Adj w z := fun w hw z hz hadj => by
        have heq := eq_of_subset_of_card_le (filter_subset_filter (G.Adj w) (subset_univ W))
          (by rw [show (W.filter (G.Adj w)).card = 4 from hdegW4 w hw,
            show (univ.filter (G.Adj w)).card = 4 from hreg w])
        exact hz (mem_filter.mp (heq ▸ mem_filter.mpr ⟨mem_univ _, hadj⟩)).1
      obtain ⟨w1, hw1, w2, hw2, hw12, hnw12⟩ := exists_nonadj_of_e2_lt G (by
        have : e2 G W = 32 := by simp only [e2, cut, sum_congr rfl hdegW4, sum_const, smul_eq_mul, hW8]
        rw [hW8, this]; omega : e2 G W < W.card * (W.card - 1))
      let Z := U \ W
      have hWU : W ⊆ U := fun w hw => by
        have h := (mem_filter.mp hw).2
        exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨h.1, mem_univ _⟩, fun hm => h.2.2.1 (mem_filter.mp hm).2⟩
      refine ⟨Z, by rw [card_sdiff_of_subset hWU, hUcard, card_univ, hV, hN4, hW8],
        fun z1 hz1 z2 hz2 hz12 => ?_⟩
      by_contra hnz12
      have hz1U := (mem_sdiff.mp hz1).1; have hz2U := (mem_sdiff.mp hz2).1
      have hz1nW := (mem_sdiff.mp hz1).2; have hz2nW := (mem_sdiff.mp hz2).2
      have hxw1 := (mem_filter.mp hw1).2; have hxw2 := (mem_filter.mp hw2).2
      exact indep5 hlb
        ⟨(mem_erase.mp (mem_sdiff.mp hz1U).1).1.symm, (mem_erase.mp (mem_sdiff.mp hz2U).1).1.symm,
          hxw1.1.symm, hxw2.1.symm, hz12,
          fun h => hz1nW (h ▸ hw1), fun h => hz1nW (h ▸ hw2),
          fun h => hz2nW (h ▸ hw1), fun h => hz2nW (h ▸ hw2), hw12⟩
        ⟨fun h => (mem_sdiff.mp hz1U).2 (mem_filter.mpr ⟨mem_univ _, h⟩),
          fun h => (mem_sdiff.mp hz2U).2 (mem_filter.mpr ⟨mem_univ _, h⟩),
          hxw1.2.2.1, hxw2.2.2.1, hnz12,
          fun h => hno_out w1 hw1 z1 hz1nW h.symm, fun h => hno_out w2 hw2 z1 hz1nW h.symm,
          fun h => hno_out w1 hw1 z2 hz2nW h.symm, fun h => hno_out w2 hw2 z2 hz2nW h.symm, hnw12⟩
  obtain ⟨Q, hQ4, hQcl⟩ := hhasK4
  have hex_b : ∀ q ∈ Q, ∃! b : V, b ∉ Q ∧ G.Adj q b := fun q hq => by
    have hdegQ : deg G Q q = 3 := by
      have heq : Q.filter (G.Adj q) = Q.erase q := by
        ext v; simp only [mem_filter, mem_erase]
        exact ⟨fun ⟨hv, h⟩ => ⟨h.ne', hv⟩, fun ⟨hne, hv⟩ => ⟨hv, hQcl q hq v hv hne.symm⟩⟩
      rw [deg, heq, card_erase_of_mem hq, hQ4]
    have hcard1 : ((univ \ Q).filter (G.Adj q)).card = 1 := by
      have hu := deg_union G disjoint_sdiff_self_right (A := Q) (B := univ \ Q) q
      rw [union_sdiff_of_subset (subset_univ Q), hreg q, hdegQ] at hu; dsimp only [deg] at hu; omega
    obtain ⟨b, hb⟩ := card_eq_one.mp hcard1
    refine ⟨b, ?_, fun b' hb' => ?_⟩
    · have hbm : b ∈ (univ \ Q).filter (G.Adj q) := hb ▸ mem_singleton_self b
      exact ⟨(mem_sdiff.mp (mem_filter.mp hbm).1).2, (mem_filter.mp hbm).2⟩
    · have hbm : b' ∈ (univ \ Q).filter (G.Adj q) := mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hb'.1⟩, hb'.2⟩
      rw [hb, mem_singleton] at hbm; exact hbm
  let B := (univ \ Q).filter (fun b => ∃ q ∈ Q, G.Adj q b)
  let R := (univ \ Q) \ B
  have hB_unique : ∀ b ∈ B, ∃! q ∈ Q, G.Adj q b := fun b hb => by
    obtain ⟨hbQ, q, hqQ, hqb⟩ := mem_filter.mp hb
    refine ⟨q, ⟨hqQ, hqb⟩, fun q' ⟨hq'Q, hq'b⟩ => ?_⟩
    by_contra hne
    have hle1 := clique_nbhd_le_one G hub hQ4 hQcl (mem_sdiff.mp hbQ).2
    have hge2 : 2 ≤ deg G Q b := by
      have hsub : ({q, q'} : Finset V) ⊆ Q.filter (G.Adj b) := fun z hz => by
        simp only [mem_insert, mem_singleton] at hz
        rcases hz with h | h <;> rw [h]
        exact mem_filter.mpr ⟨hqQ, hqb.symm⟩; exact mem_filter.mpr ⟨hq'Q, hq'b.symm⟩
      exact (by rw [card_insert_of_notMem (by simp [Ne.symm hne]), card_singleton] :
        2 ≤ ({q, q'} : Finset V).card).trans (card_le_card hsub)
    omega
  have hdegQ_B : ∀ b ∈ B, deg G Q b = 1 := fun b hb => by
    obtain ⟨q, ⟨hqQ, hqb⟩, huniq⟩ := hB_unique b hb
    have heq : Q.filter (G.Adj b) = {q} := by
      ext z; simp only [mem_filter, mem_singleton]
      exact ⟨fun ⟨hzQ, hbz⟩ => huniq z ⟨hzQ, hbz.symm⟩, fun h => h ▸ ⟨hqQ, hqb.symm⟩⟩
    rw [deg, heq, card_singleton]
  have hB4 : B.card = 4 := by
    have hcutQB : cut G Q B = 4 := by
      have h1 : ∀ q ∈ Q, deg G B q = 1 := fun q hq => by
        obtain ⟨b, ⟨hbQ, hqb⟩, huniq⟩ := hex_b q hq
        have heq : B.filter (G.Adj q) = {b} := by
          ext z; simp only [mem_filter, mem_singleton]
          exact ⟨fun ⟨hzB, hqz⟩ => huniq z ⟨(mem_sdiff.mp (mem_filter.mp hzB).1).2, hqz⟩,
            fun h => h ▸ ⟨mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hbQ⟩, q, hq, hqb⟩, hqb⟩⟩
        rw [deg, heq, card_singleton]
      simp only [cut, sum_congr rfl h1, sum_const, smul_eq_mul, hQ4, mul_one]
    have hcutBQ : cut G B Q = B.card := by simp only [cut, sum_congr rfl hdegQ_B, sum_const, smul_eq_mul, mul_one]
    rw [cut_symm] at hcutQB; omega
  have hBsub : B ⊆ univ \ Q := filter_subset _ _
  have hR9 : R.card = 9 := by rw [card_sdiff_of_subset hBsub, card_sdiff_of_subset (subset_univ Q), card_univ, hV, hQ4, hB4]
  have hB_indep : IsIndep G B := fun b1 hb1 b2 hb2 hadj => by
    obtain ⟨q1, ⟨hq1Q, hq1b1⟩, hq1u⟩ := hB_unique b1 hb1
    obtain ⟨q2, ⟨hq2Q, hq2b2⟩, _⟩ := hB_unique b2 hb2
    have hq12 : q1 ≠ q2 := fun heq => by
      subst heq; obtain ⟨_, _, hbu⟩ := hex_b q1 hq1Q
      exact hadj.ne ((hbu b1 ⟨(mem_sdiff.mp (mem_filter.mp hb1).1).2, hq1b1⟩).trans
        (hbu b2 ⟨(mem_sdiff.mp (mem_filter.mp hb2).1).2, hq2b2⟩).symm)
    have h7 := deg_add_deg_ge G hV hlb hub
      (fun h : q2 = b1 => (mem_sdiff.mp (mem_filter.mp hb1).1).2 (h ▸ hq2Q))
      (fun h => hq12 (hq1u q2 ⟨hq2Q, h⟩).symm)
    rw [hreg q2, hreg b1] at h7
    have hge2 : 2 ≤ (univ.filter (G.Adj q2) ∩ univ.filter (G.Adj b1)).card := by
      have hq1_ne_b2 : q1 ≠ b2 := fun h => (mem_sdiff.mp (mem_filter.mp hb2).1).2 (h ▸ hq1Q)
      have hsub : ({q1, b2} : Finset V) ⊆ univ.filter (G.Adj q2) ∩ univ.filter (G.Adj b1) := fun z hz => by
        simp only [mem_insert, mem_singleton] at hz
        rcases hz with h | h <;> rw [h]
        · exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hQcl q2 hq2Q q1 hq1Q hq12.symm⟩,
            mem_filter.mpr ⟨mem_univ _, hq1b1.symm⟩⟩
        · exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hq2b2⟩, mem_filter.mpr ⟨mem_univ _, hadj⟩⟩
      exact (by rw [card_insert_of_notMem (by simp [hq1_ne_b2]), card_singleton] :
        2 ≤ ({q1, b2} : Finset V).card).trans (card_le_card hsub)
    omega
  have hcutBR : cut G B R = 12 := by
    have h1 : ∀ b ∈ B, deg G R b = 3 := fun b hb => by
      have hdeg1 := deg_union G disjoint_sdiff_self_right (A := Q) (B := univ \ Q) b
      have hdeg2 := deg_union G disjoint_sdiff_self_right (A := B) (B := R) b
      rw [union_sdiff_of_subset (subset_univ Q), hreg b, hdegQ_B b hb] at hdeg1
      rw [union_sdiff_of_subset hBsub] at hdeg2
      have hdegB : deg G B b = 0 := by
        rw [deg, card_eq_zero, filter_eq_empty_iff]; exact fun z hz => hB_indep b hb z hz
      omega
    simp only [cut, sum_congr rfl h1, sum_const, smul_eq_mul, hB4]
  obtain ⟨r, hrR, hr_le1⟩ : ∃ r ∈ R, deg G B r ≤ 1 := by
    by_contra hall; push Not at hall
    have hge18 : 18 ≤ cut G R B :=
      (by rw [sum_const, smul_eq_mul, hR9] : 18 = ∑ _r ∈ R, 2).trans_le
        (sum_le_sum fun r hr => by have := hall r hr; omega)
    rw [cut_symm] at hcutBR; omega
  obtain ⟨b0, hb0B, hb0_all⟩ : ∃ b0 ∈ B, ∀ b ∈ B, G.Adj r b → b = b0 := by
    by_cases h0 : deg G B r = 0
    · obtain ⟨b0, hb0⟩ := card_pos.mp (by omega : 0 < B.card)
      exact ⟨b0, hb0, fun b hb hrb => False.elim (by
        have hm : b ∈ B.filter (G.Adj r) := mem_filter.mpr ⟨hb, hrb⟩
        rw [deg, card_eq_zero] at h0; rw [h0] at hm; exact notMem_empty _ hm)⟩
    · obtain ⟨b0, hb0⟩ := card_eq_one.mp (by dsimp only [deg] at hr_le1 h0; omega : (B.filter (G.Adj r)).card = 1)
      have hb0m : b0 ∈ B.filter (G.Adj r) := hb0 ▸ mem_singleton_self b0
      exact ⟨b0, (mem_filter.mp hb0m).1, fun b hb hrb => by
        have hm : b ∈ B.filter (G.Adj r) := mem_filter.mpr ⟨hb, hrb⟩
        rw [hb0, mem_singleton] at hm; exact hm⟩
  obtain ⟨q0, ⟨hq0Q, hq0b0⟩, _⟩ := hB_unique b0 hb0B
  let S := insert q0 (insert r (B.erase b0))
  have hrQ : r ∉ Q := (mem_sdiff.mp (mem_sdiff.mp hrR).1).2
  have hrB : r ∉ B := (mem_sdiff.mp hrR).2
  have hq0B : q0 ∉ B := fun h => (mem_sdiff.mp (mem_filter.mp h).1).2 hq0Q
  have hq0r : q0 ≠ r := fun h => hrQ (h ▸ hq0Q)
  have hq0B' : q0 ∉ B.erase b0 := fun h => hq0B (mem_erase.mp h).2
  have hS5 : S.card = 5 := by
    rw [card_insert_of_notMem (by simp [hq0r, hq0B']),
      card_insert_of_notMem (fun h => hrB (mem_erase.mp h).2), card_erase_of_mem hb0B, hB4]
  have hnq0r : ¬ G.Adj q0 r := fun h => hrB (mem_filter.mpr ⟨(mem_sdiff.mp hrR).1, q0, hq0Q, h⟩)
  have hnq0B : ∀ b ∈ B.erase b0, ¬ G.Adj q0 b := fun b hb h => by
    obtain ⟨_, _, hbu⟩ := hex_b q0 hq0Q
    exact (mem_erase.mp hb).1 ((hbu b ⟨(mem_sdiff.mp (mem_filter.mp (mem_erase.mp hb).2).1).2, h⟩).trans
      (hbu b0 ⟨(mem_sdiff.mp (mem_filter.mp hb0B).1).2, hq0b0⟩).symm)
  have hnrB : ∀ b ∈ B.erase b0, ¬ G.Adj r b := fun b hb h =>
    (mem_erase.mp hb).1 (hb0_all b (mem_erase.mp hb).2 h)
  refine hlb S hS5 fun u hu v hv => ?_
  simp only [S, mem_insert] at hu hv
  rcases hu with rfl | rfl | hu <;> rcases hv with rfl | rfl | hv
  · exact G.loopless.irrefl _
  · exact hnq0r
  · exact hnq0B v hv
  · exact fun h => hnq0r h.symm
  · exact G.loopless.irrefl _
  · exact hnrB v hv
  · exact fun h => hnq0B u hu h.symm
  · exact fun h => hnrB u hu h.symm
  · exact hB_indep u (mem_erase.mp hu).2 v (mem_erase.mp hv).2

private def colorGraph {V : Type*} (c : Sym2 V → Fin 4) (k : Fin 4) : SimpleGraph V where
  Adj u v := u ≠ v ∧ c s(u, v) = k
  symm := ⟨fun _ _ h => ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private lemma main_r4 : type_of% @Erdos617.erdos_617.variants.r_eq_4 := by
  intro _ _ V _ instDE hV c
  clear instDE
  have hV17 : Fintype.card V = 17 := by simpa using hV
  by_contra hno; push Not at hno
  let G := colorGraph c
  have hlb : ∀ (k : Fin 4) (S : Finset V), S.card = 5 → ¬ IsIndep (G k) S := fun k S hS hind => by
    obtain ⟨u, hu, v, hv, hne, hc⟩ := hno S k hS; exact hind u hu v hv ⟨hne, hc⟩
  have he2_sum : ∀ S : Finset V, ∑ k : Fin 4, e2 (G k) S = S.card * (S.card - 1) := fun S => by
    have hdeg_sum : ∀ u ∈ S, ∑ k : Fin 4, deg (G k) S u = S.card - 1 := fun u hu => by
      have hdisj : Set.PairwiseDisjoint (univ : Finset (Fin 4)) (fun k => S.filter ((G k).Adj u)) :=
        fun k1 _ k2 _ hne => disjoint_left.mpr fun v h1 h2 =>
          hne ((mem_filter.mp h1).2.2.symm.trans (mem_filter.mp h2).2.2)
      have hunion : (univ : Finset (Fin 4)).biUnion (fun k => S.filter ((G k).Adj u)) = S.erase u := by
        ext v; simp only [mem_biUnion, mem_univ, true_and, mem_filter, mem_erase]
        exact ⟨fun ⟨_, hvS, hne, _⟩ => ⟨hne.symm, hvS⟩, fun ⟨hne, hvS⟩ => ⟨c s(u, v), hvS, hne.symm, rfl⟩⟩
      have hc := card_biUnion hdisj; rw [hunion, card_erase_of_mem hu] at hc; exact hc.symm
    calc ∑ k : Fin 4, e2 (G k) S = ∑ u ∈ S, ∑ k : Fin 4, deg (G k) S u := sum_comm
      _ = ∑ _u ∈ S, (S.card - 1) := sum_congr rfl hdeg_sum
      _ = S.card * (S.card - 1) := by simp
  have hub : ∀ (k : Fin 4) (S : Finset V), S.card = 5 → e2 (G k) S ≤ 14 := fun k S hS => by
    have hge2 : ∀ j : Fin 4, 2 ≤ e2 (G j) S := fun j => by
      obtain ⟨u, hu, v, hv, hne, hc⟩ := hno S j hS
      have h1 : 1 ≤ deg (G j) S u := by
        dsimp only [deg]; exact card_pos.mpr ⟨v, mem_filter.mpr ⟨hv, hne, hc⟩⟩
      have h2 : 1 ≤ deg (G j) S v := by
        dsimp only [deg]; exact card_pos.mpr ⟨u, mem_filter.mpr ⟨hu, hne.symm, by rw [Sym2.eq_swap]; exact hc⟩⟩
      have hsub : ({u, v} : Finset V) ⊆ S := by intro z hz; simp at hz; rcases hz with rfl | rfl <;> assumption
      have hsum := sum_le_sum_of_subset (f := deg (G j) S) hsub; rw [sum_pair hne] at hsum
      dsimp only [e2, cut]; omega
    have h20 : ∑ j : Fin 4, e2 (G j) S = 20 := by rw [he2_sum S, hS]
    have h3 : 6 ≤ ∑ j ∈ univ.erase k, e2 (G j) S :=
      (by simp : 6 = ∑ _j ∈ univ.erase k, 2).trans_le (sum_le_sum fun j _ => hge2 j)
    rw [← add_sum_erase _ _ (mem_univ k)] at h20; omega
  have h272 : ∑ k : Fin 4, e2 (G k) univ = 272 := by rw [he2_sum univ, card_univ, hV17]
  obtain ⟨k, hk68⟩ : ∃ k : Fin 4, e2 (G k) univ ≤ 68 := by
    by_contra hall; push Not at hall
    have : 276 ≤ ∑ k : Fin 4, e2 (G k) univ :=
      (by simp : 276 = ∑ _k : Fin 4, 69).trans_le (sum_le_sum fun k _ => hall k)
    omega
  obtain ⟨x, _, hx_min⟩ := exists_min_image univ (deg (G k) univ) (card_pos.mp (by rw [card_univ, hV17]; omega))
  set d := deg (G k) univ x
  have hd_le4 : d ≤ 4 := by
    have : 17 * d ≤ e2 (G k) univ :=
      (by simp [hV17] : 17 * d = ∑ _v : V, d).trans_le (sum_le_sum fun v hv => hx_min v hv)
    omega
  have hd_ge3 : 3 ≤ d := by
    obtain ⟨_, hUcard, _, _, htot⟩ := split_star (G k) (mem_univ x)
    set N := univ.filter ((G k).Adj x); set U := (univ.erase x) \ N
    have hN : N.card = d := rfl
    have hU : U.card = 16 - d := by rw [hUcard, card_univ, hV17, hN]
    have h1 : d * d ≤ ∑ u ∈ N, deg (G k) univ u :=
      (by simp [hN] : d * d = ∑ _u ∈ N, d).trans_le (sum_le_sum fun u _ => hx_min u (mem_univ _))
    have h2 : (16 - d) * (7 - d) ≤ ∑ y ∈ U, deg (G k) univ y :=
      (by simp [hU] : (16 - d) * (7 - d) = ∑ _y ∈ U, (7 - d)).trans_le (sum_le_sum fun y hy => by
        have h7 := deg_add_deg_ge (G k) hV17 (hlb k) (hub k)
          (mem_erase.mp (mem_sdiff.mp hy).1).1.symm
          (fun h => (mem_sdiff.mp hy).2 (mem_filter.mpr ⟨mem_univ _, h⟩))
        omega)
    by_contra hlt3; interval_cases d <;> omega
  by_cases hd3 : d = 3
  · exact case_deg_three (G k) hV17 hk68 (hlb k) (hub k) hd3 (fun v => by have := hx_min v (mem_univ _); omega)
  · have hreg : ∀ v : V, deg (G k) univ v = 4 := fun v => by
      have hge4 : ∀ u : V, 4 ≤ deg (G k) univ u := fun u => by have := hx_min u (mem_univ _); omega
      by_contra hne
      have h1 : e2 (G k) univ = deg (G k) univ v + ∑ u ∈ univ.erase v, deg (G k) univ u :=
        (add_sum_erase _ _ (mem_univ v)).symm
      have h2 : 64 ≤ ∑ u ∈ univ.erase v, deg (G k) univ u :=
        (by rw [sum_const, smul_eq_mul, card_erase_of_mem (mem_univ v), card_univ, hV17] :
          64 = ∑ _u ∈ univ.erase v, 4).trans_le (sum_le_sum fun u _ => hge4 u)
      have := hge4 v; omega
    exact case_reg_four (G k) hV17 (hlb k) (hub k) hreg

end Helpers

end OMA_Erdos617_R4

theorem OMA.solution : type_of% @Erdos617.erdos_617.variants.r_eq_4 :=
  OMA_Erdos617_R4.main_r4
