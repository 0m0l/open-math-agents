import OMAReductions.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R2_H2_R1

/-!
Unconditional 27*tau_3(G) <= 7n + 6*t(G) theorem for all K_4-free graphs G,
its Katona-Nemetz-Simonovits averaging lift, Full-Link Peeling, and lone-edge
vertex-cover deletion bounds at H(n) = 14 (tau(G_lone) >= n - 66),
H(n) = 15 (tau(G_lone) >= n - 76), and H(n) = 16 (tau(G_lone) >= n - 87) for
Erdos151.erdos_151.variants.cliqueFree_four.R2.H2.R2.H2.R1.H2.R2.H2.R1.H2.

For any vertex cover C of the lone-edge subgraph G_lone, deleting C leaves a
no-lone-edge K_4-free graph G' on m = n - |C| vertices with no triangle-free
subset of size H(n). Applying our unconditional 27*tau_3 <= 7m + 6*t(G') theorem,
KNS averaging lift, and Full-Link Peeling to G' yields:
- H(n) = 14: n - 66 <= |C| (equivalently m <= 66), plus the KNS 27/7/6 triangle
  lower bound on G';
- H(n) = 15: n - 76 <= |C| (equivalently m <= 76, including newly closed m = 77),
  plus the KNS 27/7/6 triangle lower bound on G';
- H(n) >= 16: H(n) = 16 -> n - 87 <= |C| (equivalently m <= 87), plus the KNS
  27/7/6 triangle lower bound and all-order Full-Link Peeling + de Caen bound on G'.
-/

open Finset SimpleGraph
open scoped BigOperators Classical

namespace OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R2_H2_R1_H2_R1

private lemma matched_card_even {m : ℕ} (f : Fin m → Fin m) (hinv : ∀ v, f (f v) = v) :
    Even (univ.filter (fun v => f v ≠ v)).card := by
  let S := univ.filter (fun v => f v ≠ v)
  have hcard : S.card = 2 * (S.filter (fun v => v < f v)).card := by
    have hpart : S = S.filter (fun v => v < f v) ∪ S.filter (fun v => f v < v) := by
      ext v
      simp only [mem_union, mem_filter]
      constructor
      · intro hv
        have hne : f v ≠ v := (mem_filter.mp hv).2
        rcases lt_or_gt_of_ne hne with h | h
        · exact Or.inr ⟨hv, h⟩
        · exact Or.inl ⟨hv, h⟩
      · rintro (⟨hv, _⟩ | ⟨hv, _⟩) <;> exact hv
    have hdisj : Disjoint (S.filter (fun v => v < f v)) (S.filter (fun v => f v < v)) := by
      rw [Finset.disjoint_left]
      intro v h1 h2
      have := (mem_filter.mp h1).2
      have := (mem_filter.mp h2).2
      omega
    have hbij : (S.filter (fun v => v < f v)).card = (S.filter (fun v => f v < v)).card := by
      refine Finset.card_bij (fun v _ => f v) ?_ ?_ ?_
      · intro v hv
        have hlt := (mem_filter.mp hv).2
        refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
        · rw [hinv]; exact ne_of_lt hlt
        · rw [hinv]; exact hlt
      · intro u _ v _ huv
        have := congrArg f huv
        simpa [hinv] using this
      · intro v hv
        have hlt := (mem_filter.mp hv).2
        refine ⟨f v, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩, hinv v⟩
        · rw [hinv]; exact ne_of_gt hlt
        · rw [hinv]; exact hlt
    conv_lhs => rw [hpart]
    rw [card_union_of_disjoint hdisj, ← hbij, two_mul]
  exact ⟨(S.filter (fun v => v < f v)).card, by rw [← two_mul]; exact hcard⟩

private lemma max_matching_exists {m : ℕ} (G : SimpleGraph (Fin m)) :
    ∃ f : Fin m → Fin m,
      (∀ v, f (f v) = v) ∧
      (∀ v, f v ≠ v → G.Adj v (f v)) ∧
      ∀ g : Fin m → Fin m, (∀ v, g (g v) = v) → (∀ v, g v ≠ v → G.Adj v (g v)) →
        (univ.filter (fun v => g v ≠ v)).card ≤ (univ.filter (fun v => f v ≠ v)).card := by
  let S : Finset (Fin m → Fin m) :=
    univ.filter (fun f => (∀ v, f (f v) = v) ∧ (∀ v, f v ≠ v → G.Adj v (f v)))
  have hne : S.Nonempty := ⟨id, mem_filter.mpr ⟨mem_univ _, fun _ => rfl, fun _ h => (h rfl).elim⟩⟩
  obtain ⟨f, hfS, hfmax⟩ := Finset.exists_max_image S (fun f => (univ.filter (fun v => f v ≠ v)).card) hne
  have hf := (mem_filter.mp hfS).2
  refine ⟨f, hf.1, hf.2, fun g hg1 hg2 => hfmax g (mem_filter.mpr ⟨mem_univ _, hg1, hg2⟩)⟩

private lemma exists_edge_maximal_same_nu {m : ℕ} (G : SimpleGraph (Fin m)) (ν2 : ℕ)
    (hν2_ex : ∃ f : Fin m → Fin m, (∀ v, f (f v) = v) ∧ (∀ v, f v ≠ v → G.Adj v (f v)) ∧
      (univ.filter (fun v => f v ≠ v)).card = ν2)
    (hν2_max : ∀ g : Fin m → Fin m, (∀ v, g (g v) = v) → (∀ v, g v ≠ v → G.Adj v (g v)) →
      (univ.filter (fun v => g v ≠ v)).card ≤ ν2) :
    ∃ G' : SimpleGraph (Fin m),
      G ≤ G' ∧
      (∀ g : Fin m → Fin m, (∀ v, g (g v) = v) → (∀ v, g v ≠ v → G'.Adj v (g v)) →
        (univ.filter (fun v => g v ≠ v)).card ≤ ν2) ∧
      (∀ x y : Fin m, x ≠ y → ¬ G'.Adj x y →
        ∃ f : Fin m → Fin m, (∀ v, f (f v) = v) ∧ (∀ v, f v ≠ v → G'.Adj v (f v)) ∧
          (univ.filter (fun v => f v ≠ v)).card = ν2 ∧ f x = x ∧ f y = y) := by
  let Gs : Finset (SimpleGraph (Fin m)) :=
    univ.filter (fun H => G ≤ H ∧
      ∀ g : Fin m → Fin m, (∀ v, g (g v) = v) → (∀ v, g v ≠ v → H.Adj v (g v)) →
        (univ.filter (fun v => g v ≠ v)).card ≤ ν2)
  have hne : Gs.Nonempty := ⟨G, mem_filter.mpr ⟨mem_univ _, le_rfl, hν2_max⟩⟩
  let ecard : SimpleGraph (Fin m) → ℕ :=
    fun H => (@Finset.filter (Fin m × Fin m) (fun p => H.Adj p.1 p.2) (fun _ => Classical.dec _) univ).card
  obtain ⟨G', hG'mem, hG'max⟩ := Finset.exists_max_image Gs ecard hne
  have hG' := (mem_filter.mp hG'mem).2
  refine ⟨G', hG'.1, hG'.2, ?_⟩
  intro x y hxy hnotadj
  let H : SimpleGraph (Fin m) := G' ⊔ SimpleGraph.fromEdgeSet {s(x, y)}
  have hG'H : G' ≤ H := le_sup_left
  have hxyH : H.Adj x y := Or.inr ⟨Set.mem_singleton _, hxy⟩
  have hcard_lt : ecard G' < ecard H := by
    dsimp only [ecard]
    refine Finset.card_lt_card ?_
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨fun p hp => ?_, fun heq => ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact hG'H hp
    · have hmem : (x, y) ∈ @Finset.filter (Fin m × Fin m) (fun p => G'.Adj p.1 p.2) (fun _ => Classical.dec _) univ := by
        rw [heq]; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hxyH
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      exact hnotadj hmem
  have hnotmem : H ∉ Gs := fun hmem => not_lt.mpr (hG'max H hmem) hcard_lt
  have hGH : G ≤ H := le_trans hG'.1 hG'H
  have hgt : ∃ g : Fin m → Fin m, (∀ v, g (g v) = v) ∧ (∀ v, g v ≠ v → H.Adj v (g v)) ∧
      ν2 < (univ.filter (fun v => g v ≠ v)).card := by
    by_contra hall
    push Not at hall
    exact hnotmem (mem_filter.mpr ⟨mem_univ _, hGH, hall⟩)
  obtain ⟨g, hg1, hg2, hglen⟩ := hgt
  have hgxy : g x = y := by
    by_contra hne
    have hgG' : ∀ v, g v ≠ v → G'.Adj v (g v) := by
      intro v hv
      rcases hg2 v hv with h | ⟨heq, _⟩
      · exact h
      · change s(v, g v) ∈ ({s(x, y)} : Set (Sym2 (Fin m))) at heq
        rw [Set.mem_singleton_iff, Sym2.eq_iff] at heq
        rcases heq with ⟨hvx, hgvy⟩ | ⟨hvy, hgvx⟩
        · exact (hne (hvx ▸ hgvy)).elim
        · have : g x = y := by rw [← hgvx, hg1, hvy]
          exact (hne this).elim
    exact absurd (hG'.2 g hg1 hgG') (not_le.mpr hglen)
  have hgyx : g y = x := by rw [← hgxy, hg1]
  let f : Fin m → Fin m := fun v => if v = x ∨ v = y then v else g v
  have hf1 : ∀ v, f (f v) = v := by
    intro v
    dsimp only [f]
    by_cases hv : v = x ∨ v = y
    · simp [hv]
    · simp only [hv, ↓reduceIte]
      have hgv : ¬ (g v = x ∨ g v = y) := by
        rintro (h | h)
        · apply hv; right; have := congrArg g h; rw [hg1, hgxy] at this; exact this
        · apply hv; left; have := congrArg g h; rw [hg1, hgyx] at this; exact this
      simp [hgv, hg1]
  have hf2 : ∀ v, f v ≠ v → G'.Adj v (f v) := by
    intro v hv
    dsimp only [f] at hv ⊢
    by_cases hxyv : v = x ∨ v = y
    · simp [hxyv] at hv
    · simp only [hxyv, ↓reduceIte] at hv ⊢
      rcases hg2 v hv with h | ⟨heq, _⟩
      · exact h
      · change s(v, g v) ∈ ({s(x, y)} : Set (Sym2 (Fin m))) at heq
        rw [Set.mem_singleton_iff, Sym2.eq_iff] at heq
        rcases heq with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact (hxyv (Or.inl rfl)).elim
        · exact (hxyv (Or.inr rfl)).elim
  have hfilt : univ.filter (fun v => g v ≠ v) =
      insert x (insert y (univ.filter (fun v => f v ≠ v))) := by
    ext v
    simp only [mem_filter, mem_univ, true_and, mem_insert, f]
    constructor
    · intro hv
      by_cases hx : v = x
      · exact Or.inl hx
      · by_cases hy : v = y
        · exact Or.inr (Or.inl hy)
        · exact Or.inr (Or.inr (by simp [hx, hy, hv]))
    · rintro (rfl | rfl | hv)
      · rw [hgxy]; exact hxy.symm
      · rw [hgyx]; exact hxy
      · by_cases hxyv : v = x ∨ v = y
        · simp [hxyv] at hv
        · simpa [hxyv] using hv
  have hxnot : x ∉ insert y (univ.filter (fun v => f v ≠ v)) := by
    simp [hxy, f]
  have hynot : y ∉ univ.filter (fun v => f v ≠ v) := by
    simp [f]
  have hfcard_add : (univ.filter (fun v => g v ≠ v)).card =
      (univ.filter (fun v => f v ≠ v)).card + 2 := by
    rw [hfilt, card_insert_of_notMem hxnot, card_insert_of_notMem hynot]
  have hf_le : (univ.filter (fun v => f v ≠ v)).card ≤ ν2 := hG'.2 f hf1 hf2
  have hν2_even : Even ν2 := by
    obtain ⟨f0, hf01, _, hf0c⟩ := hν2_ex
    rw [← hf0c]; exact matched_card_even f0 hf01
  have hg_even : Even (univ.filter (fun v => g v ≠ v)).card := matched_card_even g hg1
  have hfcard : (univ.filter (fun v => f v ≠ v)).card = ν2 := by
    rcases hν2_even with ⟨a, ha⟩
    rcases hg_even with ⟨b, hb⟩
    omega
  exact ⟨f, hf1, hf2, hfcard, by simp [f], by simp [f]⟩

private lemma edge_maximal_nonuniv_trans {m : ℕ} (G' : SimpleGraph (Fin m)) (ν2 : ℕ)
    (hmax : ∀ g : Fin m → Fin m, (∀ v, g (g v) = v) → (∀ v, g v ≠ v → G'.Adj v (g v)) →
      (univ.filter (fun v => g v ≠ v)).card ≤ ν2)
    (hadd : ∀ x y : Fin m, x ≠ y → ¬ G'.Adj x y →
      ∃ f : Fin m → Fin m, (∀ v, f (f v) = v) ∧ (∀ v, f v ≠ v → G'.Adj v (f v)) ∧
        (univ.filter (fun v => f v ≠ v)).card = ν2 ∧ f x = x ∧ f y = y)
    {a b c : Fin m}
    (hb : ∃ d : Fin m, d ≠ b ∧ ¬ G'.Adj b d)
    (hab : G'.Adj a b) (hbc : G'.Adj b c) (hac_ne : a ≠ c) :
    G'.Adj a c := by
  by_contra hnotac
  obtain ⟨d, hdb, hnotbd⟩ := hb
  obtain ⟨f₁, hf₁1, hf₁2, hf₁c, hf₁a, hf₁c'⟩ := hadd a c hac_ne hnotac
  obtain ⟨f₂, hf₂1, hf₂2, hf₂c, hf₂b, _⟩ := hadd b d hdb.symm hnotbd
  -- Helper: adding edge uv to an involution missing u and v increases matched count by 2
  have haug : ∀ (f : Fin m → Fin m) (u v : Fin m),
      (∀ w, f (f w) = w) → (∀ w, f w ≠ w → G'.Adj w (f w)) →
      (univ.filter (fun w => f w ≠ w)).card = ν2 →
      f u = u → f v = v → G'.Adj u v → False := by
    intro f u v hf1 hf2 hfc hfu hfv huv
    let g : Fin m → Fin m := fun w => if w = u then v else if w = v then u else f w
    have hg1 : ∀ w, g (g w) = w := by
      intro w
      dsimp only [g]
      by_cases hwu : w = u
      · subst hwu; simp [huv.ne.symm]
      · by_cases hwv : w = v
        · subst hwv; simp [huv.ne]
        · simp only [hwu, hwv, ↓reduceIte]
          have hfuw : f w ≠ u := fun h => hwu (by rw [← hfu, ← h, hf1])
          have hfvw : f w ≠ v := fun h => hwv (by rw [← hfv, ← h, hf1])
          simp [hfuw, hfvw, hf1]
    have hg2 : ∀ w, g w ≠ w → G'.Adj w (g w) := by
      intro w hw
      dsimp only [g] at hw ⊢
      by_cases hwu : w = u
      · subst hwu; simp [huv]
      · by_cases hwv : w = v
        · subst hwv; simp [hwu, huv.symm]
        · simp only [hwu, hwv, ↓reduceIte] at hw ⊢
          exact hf2 w hw
    have hfilt : univ.filter (fun w => g w ≠ w) =
        insert u (insert v (univ.filter (fun w => f w ≠ w))) := by
      ext w
      simp only [mem_filter, mem_univ, true_and, mem_insert, g]
      constructor
      · intro hw
        by_cases hwu : w = u
        · exact Or.inl hwu
        · by_cases hwv : w = v
          · exact Or.inr (Or.inl hwv)
          · exact Or.inr (Or.inr (by simpa [hwu, hwv] using hw))
      · rintro (rfl | rfl | hw)
        · simp [huv.ne.symm]
        · simp [huv.ne.symm, huv.ne]
        · by_cases hwu : w = u
          · subst hwu; exact (hw hfu).elim
          · by_cases hwv : w = v
            · subst hwv; exact (hw hfv).elim
            · simpa [hwu, hwv] using hw
    have hunot : u ∉ insert v (univ.filter (fun w => f w ≠ w)) := by simp [huv.ne, hfu]
    have hvnot : v ∉ univ.filter (fun w => f w ≠ w) := by simp [hfv]
    have hgc : (univ.filter (fun w => g w ≠ w)).card = ν2 + 2 := by
      rw [hfilt, card_insert_of_notMem hunot, card_insert_of_notMem hvnot, hfc]
    have := hmax g hg1 hg2
    omega
  -- Alternating sequence starting at b: seq 0 = b, odd steps use f₁, even steps use f₂
  let step : ℕ → Fin m → Fin m := fun k x => if k % 2 = 0 then f₁ x else f₂ x
  let seq : ℕ → Fin m := fun k => Nat.rec b (fun i prev => step i prev) k
  have hseq0 : seq 0 = b := rfl
  have hseq_succ : ∀ k, seq (k + 1) = step k (seq k) := fun _ => rfl
  have hstep_inv : ∀ k x, step k (step k x) = x := by
    intro k x; dsimp only [step]; split_ifs <;> [exact hf₁1 x; exact hf₂1 x]
  have hseq_prev : ∀ k, 0 < k → seq k = step (k - 1) (seq (k - 1)) := by
    intro k hk
    have h1 : k = (k - 1) + 1 := by omega
    conv_lhs => rw [h1]
  have hseq_even_step : ∀ k, k % 2 = 0 → f₁ (seq k) = seq (k + 1) := by
    intro k hk; rw [hseq_succ]; dsimp only [step]; simp [hk]
  have hseq_odd_step : ∀ k, k % 2 = 1 → f₂ (seq k) = seq (k + 1) := by
    intro k hk; rw [hseq_succ]; dsimp only [step]; simp [hk]
  have hseq_odd_back : ∀ k, k % 2 = 1 → f₁ (seq k) = seq (k - 1) := by
    intro k hk
    have h1 := hseq_even_step (k - 1) (by omega)
    rw [show k - 1 + 1 = k by omega] at h1
    rw [← h1, hf₁1]
  have hseq_even_back : ∀ k, 0 < k → k % 2 = 0 → f₂ (seq k) = seq (k - 1) := by
    intro k hk0 hk
    have h1 := hseq_odd_step (k - 1) (by omega)
    rw [show k - 1 + 1 = k by omega] at h1
    rw [← h1, hf₂1]
  -- If no k <= m satisfies seq (k + 1) = seq k, then seq is injective on 0..m, impossible!
  have hstop_ex : ∃ r, r ≤ m ∧ seq (r + 1) = seq r := by
    classical
    by_contra hno
    push Not at hno
    have hinj : ∀ j ≤ m, ∀ i < j, seq i ≠ seq j := by
      intro j
      induction j using Nat.strong_induction_on with
      | h j ih =>
        intro hjm i hij heq
        by_cases hi0 : i = 0
        · subst hi0
          have hj1 : j ≠ 1 := fun h => by subst h; exact hno 0 (Nat.zero_le m) heq.symm
          rcases Nat.even_or_odd j with ⟨t, ht⟩ | ⟨t, ht⟩
          · have hprev : seq (j - 1) = seq 0 := by
              rw [← hseq_even_back j (by omega) (by omega), ← heq, hseq0, hf₂b]
            exact ih (j - 1) (by omega) (by omega) 0 (by omega) hprev.symm
          · have hprev : seq (j - 1) = seq 1 := by
              have h1 := hseq_odd_back j (by omega)
              have h0 := hseq_even_step 0 (by omega)
              rw [hseq0] at h0
              rw [← h1, ← heq, hseq0, h0]
              rfl
            exact ih (j - 1) (by omega) (by omega) 1 (by omega) hprev.symm
        · by_cases hpar : i % 2 = j % 2
          · have hmod : (i - 1) % 2 = (j - 1) % 2 := by omega
            have hprev : seq (i - 1) = seq (j - 1) := by
              have h1 : step (i - 1) (seq (i - 1)) = step (i - 1) (seq (j - 1)) := by
                have hstepeq : step (j - 1) = step (i - 1) := by funext x; dsimp only [step]; rw [hmod]
                rw [← hseq_prev i (by omega), heq, hseq_prev j (by omega), hstepeq]
              have := congrArg (step (i - 1)) h1
              simpa [hstep_inv] using this
            exact ih (j - 1) (by omega) (by omega) (i - 1) (by omega) hprev
          · have hmod : i % 2 = (j - 1) % 2 := by omega
            have hnext : seq (i + 1) = seq (j - 1) := by
              have hstepeq : step i = step (j - 1) := by funext x; dsimp only [step]; rw [hmod]
              rw [hseq_succ, heq, hseq_prev j (by omega), hstepeq, hstep_inv]
            by_cases hlt : i + 1 < j - 1
            · exact ih (j - 1) (by omega) (by omega) (i + 1) hlt hnext
            · have : i + 1 = j := by omega
              rw [← this] at heq
              exact hno i (by omega) heq.symm
    have hinj_fin : Function.Injective (fun k : Fin (m + 1) => seq k.val) := by
      intro x y hxy
      by_contra hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
      · exact hinj y.val (by omega) x.val hlt hxy
      · exact hinj x.val (by omega) y.val hlt hxy.symm
    have := Fintype.card_le_of_injective _ hinj_fin
    simp at this
  have hstop_ex' : ∃ r, r ≤ m ∧ seq (r + 1) = seq r := hstop_ex
  let r := @Nat.find (fun r => r ≤ m ∧ seq (r + 1) = seq r) (fun _ => Classical.dec _) hstop_ex'
  have hr_spec : r ≤ m ∧ seq (r + 1) = seq r := @Nat.find_spec _ (fun _ => Classical.dec _) hstop_ex'
  have hr_min : ∀ k < r, seq (k + 1) ≠ seq k := fun k hk => by
    have hnot := @Nat.find_min _ (fun _ => Classical.dec _) hstop_ex' k hk
    push Not at hnot
    exact hnot (by omega)
  have hseq_inj : ∀ j ≤ r, ∀ i < j, seq i ≠ seq j := by
    intro j
    induction j using Nat.strong_induction_on with
    | h j ih =>
      intro hjr i hij heq
      by_cases hi0 : i = 0
      · subst hi0
        have hj1 : j ≠ 1 := fun h => by subst h; exact hr_min 0 (by omega) heq.symm
        rcases Nat.even_or_odd j with ⟨t, ht⟩ | ⟨t, ht⟩
        · have hprev : seq (j - 1) = seq 0 := by
            rw [← hseq_even_back j (by omega) (by omega), ← heq, hseq0, hf₂b]
          exact ih (j - 1) (by omega) (by omega) 0 (by omega) hprev.symm
        · have hprev : seq (j - 1) = seq 1 := by
            have h1 := hseq_odd_back j (by omega)
            have h0 := hseq_even_step 0 (by omega)
            rw [hseq0] at h0
            rw [← h1, ← heq, hseq0, h0]
            rfl
          exact ih (j - 1) (by omega) (by omega) 1 (by omega) hprev.symm
      · by_cases hpar : i % 2 = j % 2
        · have hmod : (i - 1) % 2 = (j - 1) % 2 := by omega
          have hprev : seq (i - 1) = seq (j - 1) := by
            have h1 : step (i - 1) (seq (i - 1)) = step (i - 1) (seq (j - 1)) := by
              have hstepeq : step (j - 1) = step (i - 1) := by funext x; dsimp only [step]; rw [hmod]
              rw [← hseq_prev i (by omega), heq, hseq_prev j (by omega), hstepeq]
            have := congrArg (step (i - 1)) h1
            simpa [hstep_inv] using this
          exact ih (j - 1) (by omega) (by omega) (i - 1) (by omega) hprev
        · have hmod : i % 2 = (j - 1) % 2 := by omega
          have hnext : seq (i + 1) = seq (j - 1) := by
            have hstepeq : step i = step (j - 1) := by funext x; dsimp only [step]; rw [hmod]
            rw [hseq_succ, heq, hseq_prev j (by omega), hstepeq, hstep_inv]
          by_cases hlt : i + 1 < j - 1
          · exact ih (j - 1) (by omega) (by omega) (i + 1) hlt hnext
          · have : i + 1 = j := by omega
            rw [← this] at heq
            exact hr_min i (by omega) heq.symm
  let P : Finset (Fin m) := (Finset.range (r + 1)).image seq
  rcases Nat.even_or_odd r with ⟨t, ht⟩ | ⟨t, ht⟩
  · have hf₁_r : f₁ (seq r) = seq r := by rw [hseq_even_step r (by omega)]; exact hr_spec.2
    have hf₁_P : ∀ x ∈ P, f₁ x ∈ P := by
      intro x hx
      obtain ⟨k, hk, rfl⟩ := mem_image.mp hx
      have hkr : k ≤ r := by rw [mem_range] at hk; omega
      by_cases hkeq : k = r
      · subst hkeq; rw [hf₁_r]; exact mem_image.mpr ⟨r, mem_range.mpr (by omega), rfl⟩
      · rcases Nat.even_or_odd k with ⟨s, hs⟩ | ⟨s, hs⟩
        · rw [hseq_even_step k (by omega)]; exact mem_image.mpr ⟨k + 1, mem_range.mpr (by omega), rfl⟩
        · rw [hseq_odd_back k (by omega)]; exact mem_image.mpr ⟨k - 1, mem_range.mpr (by omega), rfl⟩
    have hf₂_P : ∀ x ∈ P, f₂ x ∈ P := by
      intro x hx
      obtain ⟨k, hk, rfl⟩ := mem_image.mp hx
      have hkr : k ≤ r := by rw [mem_range] at hk; omega
      by_cases hk0 : k = 0
      · subst hk0; rw [hseq0, hf₂b]; exact mem_image.mpr ⟨0, mem_range.mpr (by omega), hseq0⟩
      · rcases Nat.even_or_odd k with ⟨s, hs⟩ | ⟨s, hs⟩
        · rw [hseq_even_back k (by omega) (by omega)]; exact mem_image.mpr ⟨k - 1, mem_range.mpr (by omega), rfl⟩
        · rw [hseq_odd_step k (by omega)]; exact mem_image.mpr ⟨k + 1, mem_range.mpr (by omega), rfl⟩
    let f₃ : Fin m → Fin m := fun x => if x ∈ P then f₂ x else f₁ x
    have hf₃1 : ∀ x, f₃ (f₃ x) = x := by
      intro x; dsimp only [f₃]
      by_cases hx : x ∈ P
      · simp [hx, hf₂_P x hx, hf₂1]
      · have hfx : f₁ x ∉ P := fun hmem => hx (by rw [← hf₁1 x]; exact hf₁_P _ hmem)
        simp [hx, hfx, hf₁1]
    have hf₃2 : ∀ x, f₃ x ≠ x → G'.Adj x (f₃ x) := by
      intro x hx; dsimp only [f₃] at hx ⊢
      by_cases hxP : x ∈ P
      · simp only [hxP, ↓reduceIte] at hx ⊢; exact hf₂2 x hx
      · simp only [hxP, ↓reduceIte] at hx ⊢; exact hf₁2 x hx
    have hf₁_in_P : ∀ k < r, f₁ (seq k) ≠ seq k := by
      intro k hk
      rcases Nat.even_or_odd k with ⟨s, hs⟩ | ⟨s, hs⟩
      · rw [hseq_even_step k (by omega)]; exact hr_min k hk
      · rw [hseq_odd_back k (by omega)]
        have h1 := hr_min (k - 1) (by omega)
        rw [show k - 1 + 1 = k by omega] at h1; exact h1.symm
    have hf₂_in_P : ∀ k ≤ r, 0 < k → f₂ (seq k) ≠ seq k := by
      intro k hkr hk0
      rcases Nat.even_or_odd k with ⟨s, hs⟩ | ⟨s, hs⟩
      · rw [hseq_even_back k hk0 (by omega)]
        have h1 := hr_min (k - 1) (by omega)
        rw [show k - 1 + 1 = k by omega] at h1; exact h1.symm
      · rw [hseq_odd_step k (by omega)]; exact hr_min k (by omega)
    have hf₃c : (univ.filter (fun x => f₃ x ≠ x)).card = ν2 := by
      have hP1 : P.filter (fun x => f₁ x ≠ x) = P.erase (seq r) := by
        ext x; simp only [mem_filter, mem_erase]
        constructor
        · rintro ⟨hxP, hne⟩; exact ⟨fun h => hne (by rw [h, hf₁_r]), hxP⟩
        · rintro ⟨hne, hxP⟩
          obtain ⟨k, hk, rfl⟩ := mem_image.mp hxP
          have hkr : k < r := by rw [mem_range] at hk; by_contra hge; apply hne; congr 1; omega
          exact ⟨hxP, hf₁_in_P k hkr⟩
      have hP2 : P.filter (fun x => f₂ x ≠ x) = P.erase b := by
        ext x; simp only [mem_filter, mem_erase]
        constructor
        · rintro ⟨hxP, hne⟩; exact ⟨fun h => hne (by rw [h, hf₂b]), hxP⟩
        · rintro ⟨hne, hxP⟩
          obtain ⟨k, hk, rfl⟩ := mem_image.mp hxP
          have hk0 : 0 < k := by
            by_contra h0; apply hne
            have hk0' : k = 0 := by omega
            subst hk0'; exact hseq0
          exact ⟨hxP, hf₂_in_P k (by rw [mem_range] at hk; omega) hk0⟩
      have hbP : b ∈ P := mem_image.mpr ⟨0, mem_range.mpr (by omega), hseq0⟩
      have hrP : seq r ∈ P := mem_image.mpr ⟨r, mem_range.mpr (by omega), rfl⟩
      have hsplit : ∀ (f : Fin m → Fin m),
          (univ.filter (fun x => f x ≠ x)).card =
            (P.filter (fun x => f x ≠ x)).card + ((univ \ P).filter (fun x => f x ≠ x)).card := by
        intro f
        rw [← card_union_of_disjoint (Disjoint.mono (filter_subset _ _) (filter_subset _ _) disjoint_sdiff)]
        congr 1; ext x; simp only [mem_union, mem_filter, mem_univ, true_and, mem_sdiff]; tauto
      have hout : (univ \ P).filter (fun x => f₃ x ≠ x) = (univ \ P).filter (fun x => f₁ x ≠ x) := by
        ext x; simp only [mem_filter, mem_sdiff, mem_univ, true_and, f₃]
        constructor <;> (rintro ⟨hx, h⟩; exact ⟨hx, by simpa [hx] using h⟩)
      have hin : P.filter (fun x => f₃ x ≠ x) = P.filter (fun x => f₂ x ≠ x) := by
        ext x; simp only [mem_filter, f₃]
        constructor <;> (rintro ⟨hx, h⟩; exact ⟨hx, by simpa [hx] using h⟩)
      rw [hsplit f₃, hin, hout, hP2, card_erase_of_mem hbP]
      have h1 := hsplit f₁
      rw [hP1, card_erase_of_mem hrP, hf₁c] at h1
      omega
    have hf₃b : f₃ b = b := by
      have hbP : b ∈ P := mem_image.mpr ⟨0, mem_range.mpr (by omega), hseq0⟩
      simp [f₃, hbP, hf₂b]
    have ha_not_lt : ∀ k < r, seq k ≠ a := fun k hk heq => (heq ▸ hf₁_in_P k hk) hf₁a
    have hc_not_lt : ∀ k < r, seq k ≠ c := fun k hk heq => (heq ▸ hf₁_in_P k hk) hf₁c'
    rcases eq_or_ne (seq r) a with ha_eq | ha_eq
    · have hcnotP : c ∉ P := by
        intro hcP
        obtain ⟨k, hk, hkc⟩ := mem_image.mp hcP
        have hkr : k ≤ r := by rw [mem_range] at hk; omega
        by_cases hlt : k < r
        · exact hc_not_lt k hlt hkc
        · have hkeq : k = r := by omega
          subst hkeq; exact hac_ne (ha_eq.symm.trans hkc)
      have hf₃c'' : f₃ c = c := by simp [f₃, hcnotP, hf₁c']
      exact haug f₃ b c hf₃1 hf₃2 hf₃c hf₃b hf₃c'' hbc
    · have hanotP : a ∉ P := by
        intro haP
        obtain ⟨k, hk, hka⟩ := mem_image.mp haP
        have hkr : k ≤ r := by rw [mem_range] at hk; omega
        by_cases hlt : k < r
        · exact ha_not_lt k hlt hka
        · have hkeq : k = r := by omega
          subst hkeq; exact ha_eq hka
      have hf₃a : f₃ a = a := by simp [f₃, hanotP, hf₁a]
      exact haug f₃ a b hf₃1 hf₃2 hf₃c hf₃a hf₃b hab
  · have hf₂_r : f₂ (seq r) = seq r := by rw [hseq_odd_step r (by omega)]; exact hr_spec.2
    have hf₁_P : ∀ x ∈ P, f₁ x ∈ P := by
      intro x hx
      obtain ⟨k, hk, rfl⟩ := mem_image.mp hx
      have hkr : k ≤ r := by rw [mem_range] at hk; omega
      rcases Nat.even_or_odd k with ⟨s, hs⟩ | ⟨s, hs⟩
      · rw [hseq_even_step k (by omega)]; exact mem_image.mpr ⟨k + 1, mem_range.mpr (by omega), rfl⟩
      · rw [hseq_odd_back k (by omega)]; exact mem_image.mpr ⟨k - 1, mem_range.mpr (by omega), rfl⟩
    have hf₂_P : ∀ x ∈ P, f₂ x ∈ P := by
      intro x hx
      obtain ⟨k, hk, rfl⟩ := mem_image.mp hx
      have hkr : k ≤ r := by rw [mem_range] at hk; omega
      by_cases hk0 : k = 0
      · subst hk0; rw [hseq0, hf₂b]; exact mem_image.mpr ⟨0, mem_range.mpr (by omega), hseq0⟩
      · by_cases hkr' : k = r
        · subst hkr'; rw [hf₂_r]; exact mem_image.mpr ⟨r, mem_range.mpr (by omega), rfl⟩
        · rcases Nat.even_or_odd k with ⟨s, hs⟩ | ⟨s, hs⟩
          · rw [hseq_even_back k (by omega) (by omega)]; exact mem_image.mpr ⟨k - 1, mem_range.mpr (by omega), rfl⟩
          · rw [hseq_odd_step k (by omega)]; exact mem_image.mpr ⟨k + 1, mem_range.mpr (by omega), rfl⟩
    let f₃ : Fin m → Fin m := fun x => if x ∈ P then f₁ x else f₂ x
    have hf₃1 : ∀ x, f₃ (f₃ x) = x := by
      intro x; dsimp only [f₃]
      by_cases hx : x ∈ P
      · simp [hx, hf₁_P x hx, hf₁1]
      · have hfx : f₂ x ∉ P := fun hmem => hx (by rw [← hf₂1 x]; exact hf₂_P _ hmem)
        simp [hx, hfx, hf₂1]
    have hf₃2 : ∀ x, f₃ x ≠ x → G'.Adj x (f₃ x) := by
      intro x hx; dsimp only [f₃] at hx ⊢
      by_cases hxP : x ∈ P
      · simp only [hxP, ↓reduceIte] at hx ⊢; exact hf₁2 x hx
      · simp only [hxP, ↓reduceIte] at hx ⊢; exact hf₂2 x hx
    have hP1 : P.filter (fun x => f₁ x ≠ x) = P := by
      rw [filter_eq_self]
      intro x hx
      obtain ⟨k, hk, rfl⟩ := mem_image.mp hx
      have hkr : k ≤ r := by rw [mem_range] at hk; omega
      rcases Nat.even_or_odd k with ⟨s, hs⟩ | ⟨s, hs⟩
      · rw [hseq_even_step k (by omega)]; exact hr_min k (by omega)
      · rw [hseq_odd_back k (by omega)]
        have h1 := hr_min (k - 1) (by omega)
        rw [show k - 1 + 1 = k by omega] at h1; exact h1.symm
    have hP2_sub : P.filter (fun x => f₂ x ≠ x) ⊆ (P.erase b).erase (seq r) := by
      intro x hx
      have hxP := (mem_filter.mp hx).1
      have hne := (mem_filter.mp hx).2
      refine mem_erase.mpr ⟨fun h => hne (by rw [h, hf₂_r]),
        mem_erase.mpr ⟨fun h => hne (by rw [h, hf₂b]), hxP⟩⟩
    have hbP : b ∈ P := mem_image.mpr ⟨0, mem_range.mpr (by omega), hseq0⟩
    have hrP : seq r ∈ P := mem_image.mpr ⟨r, mem_range.mpr (by omega), rfl⟩
    have hbr_ne : seq r ≠ b := (hseq_inj r le_rfl 0 (by omega)).symm
    have hP2_card : (P.filter (fun x => f₂ x ≠ x)).card + 2 ≤ P.card := by
      have h1 := Finset.card_le_card hP2_sub
      rw [card_erase_of_mem (mem_erase.mpr ⟨hbr_ne, hrP⟩), card_erase_of_mem hbP] at h1
      have h2 : 2 ≤ P.card := by
        have hpair : ({b, seq r} : Finset (Fin m)) ⊆ P := by
          intro x hx; simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        have := Finset.card_le_card hpair
        rw [card_pair hbr_ne.symm] at this
        exact this
      omega
    have hsplit : ∀ (f : Fin m → Fin m),
        (univ.filter (fun x => f x ≠ x)).card =
          (P.filter (fun x => f x ≠ x)).card + ((univ \ P).filter (fun x => f x ≠ x)).card := by
      intro f
      rw [← card_union_of_disjoint (Disjoint.mono (filter_subset _ _) (filter_subset _ _) disjoint_sdiff)]
      congr 1; ext x; simp only [mem_union, mem_filter, mem_univ, true_and, mem_sdiff]; tauto
    have hout : (univ \ P).filter (fun x => f₃ x ≠ x) = (univ \ P).filter (fun x => f₂ x ≠ x) := by
      ext x; simp only [mem_filter, mem_sdiff, mem_univ, true_and, f₃]
      constructor <;> (rintro ⟨hx, h⟩; exact ⟨hx, by simpa [hx] using h⟩)
    have hin : P.filter (fun x => f₃ x ≠ x) = P.filter (fun x => f₁ x ≠ x) := by
      ext x; simp only [mem_filter, f₃]
      constructor <;> (rintro ⟨hx, h⟩; exact ⟨hx, by simpa [hx] using h⟩)
    have hf₃_gt : ν2 + 2 ≤ (univ.filter (fun x => f₃ x ≠ x)).card := by
      have h3 := hsplit f₃; rw [hin, hout, hP1] at h3
      have h2 := hsplit f₂; rw [hf₂c] at h2
      omega
    have := hmax f₃ hf₃1 hf₃2
    omega

private lemma clique_matching {m : ℕ} (G : SimpleGraph (Fin m)) (S : Finset (Fin m))
    (hclique : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → G.Adj x y) :
    ∃ f : Fin m → Fin m,
      (∀ v, f (f v) = v) ∧
      (∀ v, f v ≠ v → G.Adj v (f v)) ∧
      (∀ v, v ∉ S → f v = v) ∧
      (S.filter (fun v => f v = v)).card ≤ 1 ∧
      (Even S.card → (S.filter (fun v => f v = v)).card = 0) := by
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | h k ih =>
    by_cases hk : k ≤ 1
    · refine ⟨id, fun _ => rfl, fun _ h => (h rfl).elim, fun _ _ => rfl, ?_, ?_⟩
      · calc (S.filter (fun v => id v = v)).card ≤ S.card := card_filter_le _ _
          _ = k := hn
          _ ≤ 1 := hk
      · rintro ⟨t, ht⟩
        have hk0 : k = 0 := by omega
        rw [hk0] at hn
        simp [Finset.card_eq_zero.mp hn]
    · have h2 : 1 < S.card := by omega
      obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp h2
      let S' := (S.erase x).erase y
      have hS'sub : S' ⊆ S := Subset.trans (erase_subset _ _) (erase_subset _ _)
      have hy_in : y ∈ S.erase x := mem_erase.mpr ⟨hxy.symm, hy⟩
      have hS'card : S'.card = k - 2 := by
        rw [card_erase_of_mem hy_in, card_erase_of_mem hx, hn]; omega
      obtain ⟨f', hf'1, hf'2, hf'out, hf'le, hf'even⟩ :=
        ih (k - 2) (by omega) S' (fun a ha b hb => hclique a (hS'sub ha) b (hS'sub hb)) hS'card
      let f : Fin m → Fin m := fun v => if v = x then y else if v = y then x else f' v
      have hxnotS' : x ∉ S' := fun h => (mem_erase.mp (mem_erase.mp h).2).1 rfl
      have hynotS' : y ∉ S' := fun h => (mem_erase.mp h).1 rfl
      have hf1 : ∀ v, f (f v) = v := by
        intro v; dsimp only [f]
        by_cases hvx : v = x
        · subst hvx; simp [hxy.symm]
        · by_cases hvy : v = y
          · subst hvy; simp [hxy]
          · simp only [hvx, hvy, ↓reduceIte]
            have hfx : f' v ≠ x := fun h => hvx (by rw [← hf'out x hxnotS', ← h, hf'1])
            have hfy : f' v ≠ y := fun h => hvy (by rw [← hf'out y hynotS', ← h, hf'1])
            simp [hfx, hfy, hf'1]
      have hf2 : ∀ v, f v ≠ v → G.Adj v (f v) := by
        intro v hv; dsimp only [f] at hv ⊢
        by_cases hvx : v = x
        · subst hvx; simp [hclique v hx y hy hxy]
        · by_cases hvy : v = y
          · subst hvy; simp [hvx, hclique v hy x hx hxy.symm]
          · simp only [hvx, hvy, ↓reduceIte] at hv ⊢; exact hf'2 v hv
      have hfout : ∀ v, v ∉ S → f v = v := by
        intro v hv
        have hvx : v ≠ x := fun h => hv (h ▸ hx)
        have hvy : v ≠ y := fun h => hv (h ▸ hy)
        have hvS' : v ∉ S' := fun h => hv (hS'sub h)
        simp [f, hvx, hvy, hf'out v hvS']
      have hfilt : S.filter (fun v => f v = v) = S'.filter (fun v => f' v = v) := by
        ext v; simp only [mem_filter, f]
        constructor
        · rintro ⟨hvS, hfv⟩
          by_cases hvx : v = x
          · subst hvx; simp at hfv; exact (hxy hfv.symm).elim
          · by_cases hvy : v = y
            · subst hvy; simp [hvx] at hfv; exact (hxy hfv).elim
            · simp only [hvx, hvy, ↓reduceIte] at hfv
              exact ⟨mem_erase.mpr ⟨hvy, mem_erase.mpr ⟨hvx, hvS⟩⟩, hfv⟩
        · rintro ⟨hvS', hfv⟩
          have hvx : v ≠ x := fun h => hxnotS' (h ▸ hvS')
          have hvy : v ≠ y := fun h => hynotS' (h ▸ hvS')
          exact ⟨hS'sub hvS', by simpa [hvx, hvy] using hfv⟩
      refine ⟨f, hf1, hf2, hfout, by rw [hfilt]; exact hf'le, fun hev => ?_⟩
      rw [hfilt]
      apply hf'even
      rcases hev with ⟨t, ht⟩
      exact ⟨t - 1, by omega⟩

private lemma bipartite_matching {m : ℕ} (G : SimpleGraph (Fin m)) (A B : Finset (Fin m))
    (hdisj : Disjoint A B) (hadj : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b) :
    ∃ f : Fin m → Fin m,
      (∀ v, f (f v) = v) ∧
      (∀ v, f v ≠ v → G.Adj v (f v)) ∧
      (∀ v, v ∉ A ∪ B → f v = v) ∧
      (∀ v ∈ A, f v ≠ v → f v ∈ B) ∧
      (∀ v ∈ B, f v ≠ v → f v ∈ A) ∧
      ((A ∪ B).filter (fun v => f v ≠ v)).card = 2 * min A.card B.card := by
  induction hn : A.card generalizing A B with
  | zero =>
    have hA : A = ∅ := Finset.card_eq_zero.mp hn
    subst hA
    refine ⟨id, fun _ => rfl, fun _ h => (h rfl).elim, fun _ _ => rfl,
      fun _ h => by simp at h, fun _ _ h => (h rfl).elim, by simp⟩
  | succ k ih =>
    by_cases hB0 : B = ∅
    · subst hB0
      refine ⟨id, fun _ => rfl, fun _ h => (h rfl).elim, fun _ _ => rfl,
        fun _ _ h => (h rfl).elim, fun _ h => by simp at h, by simp⟩
    · obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
      obtain ⟨b, hb⟩ := Finset.nonempty_iff_ne_empty.mpr hB0
      have hab : a ≠ b := fun h => Finset.disjoint_left.mp hdisj ha (h ▸ hb)
      let A' := A.erase a
      let B' := B.erase b
      have hdisj' : Disjoint A' B' := Disjoint.mono (erase_subset _ _) (erase_subset _ _) hdisj
      have hA'c : A'.card = k := by rw [card_erase_of_mem ha, hn]; omega
      obtain ⟨f', hf'1, hf'2, hf'out, hf'AB, hf'BA, hf'c⟩ :=
        ih A' B' hdisj' (fun x hx y hy => hadj x (mem_of_mem_erase hx) y (mem_of_mem_erase hy)) hA'c
      let f : Fin m → Fin m := fun v => if v = a then b else if v = b then a else f' v
      have hanot : a ∉ A' ∪ B' := by
        simp only [mem_union, A', B', mem_erase, not_or]
        exact ⟨fun h => h.1 rfl, fun h => Finset.disjoint_left.mp hdisj ha h.2⟩
      have hbnot : b ∉ A' ∪ B' := by
        simp only [mem_union, A', B', mem_erase, not_or]
        exact ⟨fun h => Finset.disjoint_right.mp hdisj hb h.2, fun h => h.1 rfl⟩
      have hf1 : ∀ v, f (f v) = v := by
        intro v; dsimp only [f]
        by_cases hva : v = a
        · subst hva; simp [hab.symm]
        · by_cases hvb : v = b
          · subst hvb; simp [hab]
          · simp only [hva, hvb, ↓reduceIte]
            have hfa : f' v ≠ a := fun h => hva (by rw [← hf'out a hanot, ← h, hf'1])
            have hfb : f' v ≠ b := fun h => hvb (by rw [← hf'out b hbnot, ← h, hf'1])
            simp [hfa, hfb, hf'1]
      have hf2 : ∀ v, f v ≠ v → G.Adj v (f v) := by
        intro v hv; dsimp only [f] at hv ⊢
        by_cases hva : v = a
        · subst hva; simp [hadj v ha b hb]
        · by_cases hvb : v = b
          · subst hvb; simp [hva, (hadj a ha v hb).symm]
          · simp only [hva, hvb, ↓reduceIte] at hv ⊢; exact hf'2 v hv
      have hfout : ∀ v, v ∉ A ∪ B → f v = v := by
        intro v hv
        have hva : v ≠ a := fun h => hv (mem_union_left _ (h ▸ ha))
        have hvb : v ≠ b := fun h => hv (mem_union_right _ (h ▸ hb))
        have hv' : v ∉ A' ∪ B' := fun h => hv (by
          rcases mem_union.mp h with h1 | h2
          · exact mem_union_left _ (mem_of_mem_erase h1)
          · exact mem_union_right _ (mem_of_mem_erase h2))
        simp [f, hva, hvb, hf'out v hv']
      have hfAB : ∀ v ∈ A, f v ≠ v → f v ∈ B := by
        intro v hv hne; dsimp only [f] at hne ⊢
        by_cases hva : v = a
        · subst hva; simp [hb]
        · have hvb : v ≠ b := fun h => Finset.disjoint_left.mp hdisj hv (h ▸ hb)
          simp only [hva, hvb, ↓reduceIte] at hne ⊢
          exact mem_of_mem_erase (hf'AB v (mem_erase.mpr ⟨hva, hv⟩) hne)
      have hfBA : ∀ v ∈ B, f v ≠ v → f v ∈ A := by
        intro v hv hne; dsimp only [f] at hne ⊢
        have hva : v ≠ a := fun h => Finset.disjoint_right.mp hdisj hv (h ▸ ha)
        by_cases hvb : v = b
        · subst hvb; simp [hva, ha]
        · simp only [hva, hvb, ↓reduceIte] at hne ⊢
          exact mem_of_mem_erase (hf'BA v (mem_erase.mpr ⟨hvb, hv⟩) hne)
      have hfilt : (A ∪ B).filter (fun v => f v ≠ v) =
          insert a (insert b ((A' ∪ B').filter (fun v => f' v ≠ v))) := by
        ext v; simp only [mem_filter, mem_insert, mem_union, f]
        constructor
        · rintro ⟨hvAB, hne⟩
          by_cases hva : v = a
          · exact Or.inl hva
          · by_cases hvb : v = b
            · exact Or.inr (Or.inl hvb)
            · simp only [hva, hvb, ↓reduceIte] at hne
              refine Or.inr (Or.inr ⟨?_, hne⟩)
              rcases hvAB with hvA | hvB
              · exact Or.inl (mem_erase.mpr ⟨hva, hvA⟩)
              · exact Or.inr (mem_erase.mpr ⟨hvb, hvB⟩)
        · rintro (rfl | rfl | ⟨hv', hne⟩)
          · exact ⟨Or.inl ha, by simp [hab.symm]⟩
          · exact ⟨Or.inr hb, by simp [hab.symm, hab]⟩
          · have hva : v ≠ a := fun h => hanot (mem_union.mpr (h ▸ hv'))
            have hvb : v ≠ b := fun h => hbnot (mem_union.mpr (h ▸ hv'))
            refine ⟨?_, by simpa [hva, hvb] using hne⟩
            rcases hv' with h1 | h2
            · exact Or.inl (mem_of_mem_erase h1)
            · exact Or.inr (mem_of_mem_erase h2)
      have ha_not : a ∉ insert b ((A' ∪ B').filter (fun v => f' v ≠ v)) := by
        simp only [mem_insert, mem_filter, not_or]
        exact ⟨hab, fun h => hanot h.1⟩
      have hb_not : b ∉ (A' ∪ B').filter (fun v => f' v ≠ v) := fun h => hbnot (mem_filter.mp h).1
      have hcard : ((A ∪ B).filter (fun v => f v ≠ v)).card = 2 * min (k + 1) B.card := by
        rw [hfilt, card_insert_of_notMem ha_not, card_insert_of_notMem hb_not, hf'c]
        have hBc : B'.card = B.card - 1 := card_erase_of_mem hb
        have hBpos : 1 ≤ B.card := Finset.card_pos.mpr ⟨b, hb⟩
        omega
      exact ⟨f, hf1, hf2, hfout, hfAB, hfBA, hcard⟩

private lemma tutte_berge {m : ℕ} (G : SimpleGraph (Fin m)) :
    ∃ (f : Fin m → Fin m) (X : Finset (Fin m)),
      (∀ v, f (f v) = v) ∧
      (∀ v, f v ≠ v → G.Adj v (f v)) ∧
      (∀ g : Fin m → Fin m, (∀ v, g (g v) = v) → (∀ v, g v ≠ v → G.Adj v (g v)) →
        (univ.filter (fun v => g v ≠ v)).card ≤ (univ.filter (fun v => f v ≠ v)).card) ∧
      m + X.card ≤ (univ.filter (fun v => f v ≠ v)).card +
        (univ.filter (fun C : (G.induce (↑(univ \ X) : Set (Fin m))).ConnectedComponent =>
          Odd (univ.filter (fun v : ↥(univ \ X) =>
            (G.induce (↑(univ \ X) : Set (Fin m))).connectedComponentMk v = C)).card)).card := by
  obtain ⟨f0, hf01, hf02, hf0max⟩ := max_matching_exists G
  let ν2 := (univ.filter (fun v => f0 v ≠ v)).card
  obtain ⟨G', hGG', hG'max, hG'add⟩ :=
    exists_edge_maximal_same_nu G ν2 ⟨f0, hf01, hf02, rfl⟩ hf0max
  -- Universal vertices of G'
  let U : Finset (Fin m) := univ.filter (fun v => ∀ w, w ≠ v → G'.Adj v w)
  -- On V \ U, G' is a disjoint union of cliques!
  have htrans : ∀ a b c : Fin m, a ∉ U → b ∉ U → c ∉ U →
      G'.Adj a b → G'.Adj b c → a ≠ c → G'.Adj a c := by
    intro a b c _ hb _ hab hbc hac
    have hbd : ∃ d : Fin m, d ≠ b ∧ ¬ G'.Adj b d := by
      simp only [U, mem_filter, mem_univ, true_and, not_forall] at hb
      obtain ⟨d, hdne, hnot⟩ := hb
      exact ⟨d, hdne, hnot⟩
    exact edge_maximal_nonuniv_trans G' ν2 hG'max hG'add hbd hab hbc hac
  -- Helper: odd components of G' - X are at most odd components of G - X
  have hodd_mono : ∀ X : Finset (Fin m),
      (univ.filter (fun C : (G'.induce (↑(univ \ X) : Set (Fin m))).ConnectedComponent =>
        Odd (univ.filter (fun v : ↥(univ \ X) =>
          (G'.induce (↑(univ \ X) : Set (Fin m))).connectedComponentMk v = C)).card)).card ≤
      (univ.filter (fun C : (G.induce (↑(univ \ X) : Set (Fin m))).ConnectedComponent =>
        Odd (univ.filter (fun v : ↥(univ \ X) =>
          (G.induce (↑(univ \ X) : Set (Fin m))).connectedComponentMk v = C)).card)).card := by
    intro X
    let H1 := G.induce (↑(univ \ X) : Set (Fin m))
    let H2 := G'.induce (↑(univ \ X) : Set (Fin m))
    have hH12 : H1 ≤ H2 := fun u v huv => hGG' huv
    let φ : H1.ConnectedComponent → H2.ConnectedComponent :=
      SimpleGraph.ConnectedComponent.map ⟨id, fun huv => hH12 huv⟩
    refine Finset.card_le_card_of_surjOn φ ?_
    intro C' hC'
    have hoddC' : Odd (univ.filter (fun v : ↥(univ \ X) => H2.connectedComponentMk v = C')).card :=
      (mem_filter.mp hC').2
    -- Partition the fiber over C' by H1.connectedComponentMk
    have hsum : (univ.filter (fun v : ↥(univ \ X) => H2.connectedComponentMk v = C')).card =
        ∑ C ∈ univ.filter (fun C : H1.ConnectedComponent => φ C = C'),
          (univ.filter (fun v : ↥(univ \ X) => H1.connectedComponentMk v = C)).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext v
        simp only [mem_filter, mem_univ, true_and, mem_biUnion]
        constructor
        · intro hv
          refine ⟨H1.connectedComponentMk v, ?_, rfl⟩
          simpa [φ] using hv
        · rintro ⟨C, hC, rfl⟩
          simpa [φ] using hC
      · intro C1 _ C2 _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro v h1 h2
        exact hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
    -- If all summands were even, the sum would be even, contradicting hoddC'!
    have hex_odd : ∃ C ∈ univ.filter (fun C : H1.ConnectedComponent => φ C = C'),
        Odd (univ.filter (fun v : ↥(univ \ X) => H1.connectedComponentMk v = C)).card := by
      by_contra hall
      push Not at hall
      have heven_sum : Even (∑ C ∈ univ.filter (fun C : H1.ConnectedComponent => φ C = C'),
          (univ.filter (fun v : ↥(univ \ X) => H1.connectedComponentMk v = C)).card) := by
        have haux : ∀ (s : Finset H1.ConnectedComponent) (w : H1.ConnectedComponent → ℕ),
            (∀ x ∈ s, Even (w x)) → Even (∑ x ∈ s, w x) := by
          intro s w
          induction s using Finset.induction_on with
          | empty => intro _; exact ⟨0, by simp⟩
          | @insert x s hx ih =>
            intro hs
            rw [Finset.sum_insert hx]
            exact (hs x (mem_insert_self _ _)).add (ih fun y hy => hs y (mem_insert_of_mem hy))
        exact haux _ _ fun C hC => Nat.not_odd_iff_even.mp (hall C hC)
      rw [← hsum] at heven_sum
      exact (Nat.not_odd_iff_even.mpr heven_sum) hoddC'
    obtain ⟨C, hCmem, hCodd⟩ := hex_odd
    exact ⟨C, mem_filter.mpr ⟨mem_univ _, hCodd⟩, (mem_filter.mp hCmem).2⟩
  -- Build a matching in G' on each component of G' - U, then pair leftover vertices with U
  let H' := G'.induce (↑(univ \ U) : Set (Fin m))
  let compV : H'.ConnectedComponent → Finset (Fin m) := fun C =>
    (univ.filter (fun v : ↥(univ \ U) => H'.connectedComponentMk v = C)).image Subtype.val
  have hcomp_sub : ∀ C, compV C ⊆ univ \ U := by
    intro C x hx
    obtain ⟨v, _, rfl⟩ := mem_image.mp hx
    exact v.property
  have hcomp_clique : ∀ C, ∀ x ∈ compV C, ∀ y ∈ compV C, x ≠ y → G'.Adj x y := by
    intro C x hx y hy hxy
    obtain ⟨vx, hvx, rfl⟩ := mem_image.mp hx
    obtain ⟨vy, hvy, rfl⟩ := mem_image.mp hy
    have hreach : H'.Reachable vx vy :=
      SimpleGraph.ConnectedComponent.exact ((mem_filter.mp hvx).2.trans (mem_filter.mp hvy).2.symm)
    obtain ⟨p⟩ := hreach
    -- Induction on walk p: since adjacency on V \ U is transitive, any walk between distinct vertices gives an edge!
    have hwalk : ∀ {u v : ↥(univ \ U)} (w : H'.Walk u v), u ≠ v → G'.Adj u.val v.val := by
      intro u v w
      induction w with
      | nil => intro h; exact (h rfl).elim
      | @cons a b c hab w' ih =>
        intro hac
        by_cases hbc : b = c
        · subst hbc; exact hab
        · exact htrans a.val b.val c.val
            (mem_sdiff.mp a.property).2 (mem_sdiff.mp b.property).2 (mem_sdiff.mp c.property).2
            hab (ih hbc) (Subtype.coe_ne_coe.mpr hac)
    exact hwalk p (fun h => hxy (congrArg Subtype.val h))
  -- For each component C, pick a near-perfect matching f_C on compV C
  have hcomp_match : ∀ C : H'.ConnectedComponent,
      ∃ f : Fin m → Fin m,
        (∀ v, f (f v) = v) ∧
        (∀ v, f v ≠ v → G'.Adj v (f v)) ∧
        (∀ v, v ∉ compV C → f v = v) ∧
        ((compV C).filter (fun v => f v = v)).card ≤ 1 ∧
        (Even (compV C).card → ((compV C).filter (fun v => f v = v)).card = 0) :=
    fun C => clique_matching G' (compV C) (hcomp_clique C)
  choose fc hfc1 hfc2 hfcout hfcle hfceven using hcomp_match
  -- Combine all fc into a single matching f_rest on univ \ U
  have hcomp_disj : ∀ C1 C2 : H'.ConnectedComponent, C1 ≠ C2 → Disjoint (compV C1) (compV C2) := by
    intro C1 C2 hne
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    obtain ⟨v1, hv1, rfl⟩ := mem_image.mp hx1
    obtain ⟨v2, hv2, heq⟩ := mem_image.mp hx2
    have : v1 = v2 := Subtype.ext heq.symm
    subst this
    exact hne ((mem_filter.mp hv1).2.symm.trans (mem_filter.mp hv2).2)
  let frest : Fin m → Fin m := fun v =>
    if hv : v ∈ univ \ U then fc (H'.connectedComponentMk ⟨v, hv⟩) v else v
  have hfrest_in : ∀ (v : Fin m) (hv : v ∈ univ \ U),
      v ∈ compV (H'.connectedComponentMk ⟨v, hv⟩) := fun v hv =>
    mem_image.mpr ⟨⟨v, hv⟩, mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩
  have hfrest_pres : ∀ (C : H'.ConnectedComponent) (v : Fin m), v ∈ compV C → fc C v ∈ compV C := by
    intro C v hv
    by_contra hnot
    have h1 := hfcout C (fc C v) hnot
    rw [hfc1 C v] at h1
    exact hnot (h1 ▸ hv)
  have hfrest1 : ∀ v, frest (frest v) = v := by
    intro v; dsimp only [frest]
    by_cases hv : v ∈ univ \ U
    · simp only [hv, ↓reduceDIte]
      let C := H'.connectedComponentMk ⟨v, hv⟩
      have hfv_in : fc C v ∈ compV C := hfrest_pres C v (hfrest_in v hv)
      have hfv_sdiff : fc C v ∈ univ \ U := hcomp_sub C hfv_in
      have hCeq : H'.connectedComponentMk ⟨fc C v, hfv_sdiff⟩ = C := by
        obtain ⟨u, hu, heq⟩ := mem_image.mp hfv_in
        have : (⟨fc C v, hfv_sdiff⟩ : ↥(univ \ U)) = u := Subtype.ext heq.symm
        rw [this]
        exact (mem_filter.mp hu).2
      rw [dif_pos hfv_sdiff, hCeq, hfc1]
    · simp [hv]
  have hfrest2 : ∀ v, frest v ≠ v → G'.Adj v (frest v) := by
    intro v hv; dsimp only [frest] at hv ⊢
    by_cases hv' : v ∈ univ \ U
    · simp only [hv', ↓reduceDIte] at hv ⊢; exact hfc2 _ v hv
    · simp [hv'] at hv
  -- Unmatched vertices in univ \ U
  let R : Finset (Fin m) := (univ \ U).filter (fun v => frest v = v)
  let oddC := univ.filter (fun C : H'.ConnectedComponent =>
    Odd (univ.filter (fun v : ↥(univ \ U) => H'.connectedComponentMk v = C)).card)
  have hR_le : R.card ≤ oddC.card := by
    have hR_part : R = (univ : Finset H'.ConnectedComponent).biUnion
        (fun C => (compV C).filter (fun v => fc C v = v)) := by
      ext v
      simp only [R, mem_filter, mem_biUnion, mem_univ, true_and]
      constructor
      · rintro ⟨hv, hfv⟩
        refine ⟨H'.connectedComponentMk ⟨v, hv⟩, hfrest_in v hv, ?_⟩
        dsimp only [frest] at hfv; rw [dif_pos hv] at hfv; exact hfv
      · rintro ⟨C, hvC, hfv⟩
        have hv : v ∈ univ \ U := hcomp_sub C hvC
        have hCeq : H'.connectedComponentMk ⟨v, hv⟩ = C := by
          obtain ⟨u, hu, heq⟩ := mem_image.mp hvC
          have : (⟨v, hv⟩ : ↥(univ \ U)) = u := Subtype.ext heq.symm
          rw [this]; exact (mem_filter.mp hu).2
        exact ⟨hv, by dsimp only [frest]; rw [dif_pos hv, hCeq, hfv]⟩
    rw [hR_part, card_biUnion (fun C1 _ C2 _ hne =>
      Disjoint.mono (filter_subset _ _) (filter_subset _ _) (hcomp_disj C1 C2 hne))]
    calc ∑ C : H'.ConnectedComponent, ((compV C).filter (fun v => fc C v = v)).card
        = ∑ C ∈ oddC, ((compV C).filter (fun v => fc C v = v)).card := by
          symm; refine Finset.sum_subset (subset_univ _) ?_
          intro C _ hnot
          have hev : Even (univ.filter (fun v : ↥(univ \ U) => H'.connectedComponentMk v = C)).card :=
            Nat.not_odd_iff_even.mp (fun h => hnot (mem_filter.mpr ⟨mem_univ _, h⟩))
          have hcardeq : (compV C).card =
              (univ.filter (fun v : ↥(univ \ U) => H'.connectedComponentMk v = C)).card :=
            Finset.card_image_of_injective _ Subtype.val_injective
          exact hfceven C (hcardeq.symm ▸ hev)
      _ ≤ ∑ _C ∈ oddC, 1 := Finset.sum_le_sum fun C _ => hfcle C
      _ = oddC.card := by simp
  -- Pair U with R via bipartite_matching, and pair remaining vertices of U via clique_matching!
  have hUR_disj : Disjoint U R := Disjoint.mono_right (Subset.trans (filter_subset _ _) Subset.rfl)
    disjoint_sdiff_self_right
  have hUR_adj : ∀ u ∈ U, ∀ r ∈ R, G'.Adj u r := fun u hu r hr =>
    (mem_filter.mp hu).2 r (fun h => Finset.disjoint_left.mp hUR_disj hu (h ▸ hr))
  obtain ⟨fbip, hfb1, hfb2, hfbout, hfbUR, hfbRU, hfbc⟩ :=
    bipartite_matching G' U R hUR_disj hUR_adj
  let Urem := U.filter (fun u => fbip u = u)
  have hUrem_clique : ∀ x ∈ Urem, ∀ y ∈ Urem, x ≠ y → G'.Adj x y := fun x hx y hy hxy =>
    (mem_filter.mp (mem_filter.mp hx).1).2 y hxy.symm
  obtain ⟨fu, hfu1, hfu2, hfuout, hfule, hfueven⟩ := clique_matching G' Urem hUrem_clique
  -- Combine frest (on (univ \ U) \ R), fbip (on U ∪ R minus Urem), and fu (on Urem)
  let ftot : Fin m → Fin m := fun v =>
    if v ∈ Urem then fu v
    else if v ∈ U ∪ R then fbip v
    else frest v
  have hfu_in : ∀ v ∈ Urem, fu v ∈ Urem := by
    intro v hv; by_contra hnot
    have h1 := hfuout (fu v) hnot
    rw [hfu1 v] at h1; exact hnot (h1 ▸ hv)
  have hfb_in : ∀ v ∈ U ∪ R, v ∉ Urem → fbip v ∈ U ∪ R ∧ fbip v ∉ Urem := by
    intro v hv hvnot
    have hfbv_in : fbip v ∈ U ∪ R := by
      by_contra hnot
      have h1 := hfbout (fbip v) hnot
      rw [hfb1 v] at h1; exact hnot (h1 ▸ hv)
    refine ⟨hfbv_in, fun hmem => ?_⟩
    have hfix := (mem_filter.mp hmem).2
    rw [hfb1 v] at hfix
    have hvU : v ∈ U := by
      have : fbip v ∈ U := (mem_filter.mp hmem).1
      rw [← hfix] at this; exact this
    exact hvnot (mem_filter.mpr ⟨hvU, hfix.symm⟩)
  have hfrest_in2 : ∀ v, v ∉ U ∪ R → frest v ∉ U ∪ R := by
    intro v hv hmem
    have hv_sdiff : v ∈ univ \ U := mem_sdiff.mpr ⟨mem_univ _, fun h => hv (mem_union_left _ h)⟩
    have hfv_ne : frest v ≠ v := fun h => hv (mem_union_right _ (mem_filter.mpr ⟨hv_sdiff, h⟩))
    have hfv_sdiff : frest v ∈ univ \ U := by
      let C := H'.connectedComponentMk ⟨v, hv_sdiff⟩
      have : frest v = fc C v := dif_pos hv_sdiff
      rw [this]; exact hcomp_sub C (hfrest_pres C v (hfrest_in v hv_sdiff))
    rcases mem_union.mp hmem with hU | hR
    · exact (mem_sdiff.mp hfv_sdiff).2 hU
    · have hfix := (mem_filter.mp hR).2
      rw [hfrest1 v] at hfix
      exact hfv_ne hfix.symm
  have hftot1 : ∀ v, ftot (ftot v) = v := by
    intro v; dsimp only [ftot]
    by_cases h1 : v ∈ Urem
    · simp [h1, hfu_in v h1, hfu1]
    · by_cases h2 : v ∈ U ∪ R
      · have hfb := hfb_in v h2 h1
        simp [h1, h2, hfb.1, hfb.2, hfb1]
      · have hfr := hfrest_in2 v h2
        have hfr1 : frest v ∉ Urem := fun h => hfr (mem_union_left _ (mem_filter.mp h).1)
        simp [h1, h2, hfr, hfr1, hfrest1]
  have hftot2 : ∀ v, ftot v ≠ v → G'.Adj v (ftot v) := by
    intro v hv; dsimp only [ftot] at hv ⊢
    by_cases h1 : v ∈ Urem
    · simp only [h1, ↓reduceIte] at hv ⊢; exact hfu2 v hv
    · by_cases h2 : v ∈ U ∪ R
      · simp only [h1, h2, ↓reduceIte] at hv ⊢; exact hfb2 v hv
      · simp only [h1, h2, ↓reduceIte] at hv ⊢; exact hfrest2 v hv
  -- Count unmatched vertices of ftot: every v ∉ U ∪ R is matched!
  have hunm_sub : univ.filter (fun v => ftot v = v) ⊆
      Urem.filter (fun v => fu v = v) ∪ R.filter (fun v => fbip v = v) := by
    intro v hv
    have hfix := (mem_filter.mp hv).2
    dsimp only [ftot] at hfix
    by_cases h1 : v ∈ Urem
    · simp only [h1, ↓reduceIte] at hfix
      exact mem_union_left _ (mem_filter.mpr ⟨h1, hfix⟩)
    · by_cases h2 : v ∈ U ∪ R
      · simp only [h1, h2, ↓reduceIte] at hfix
        rcases mem_union.mp h2 with hU | hR
        · exact (h1 (mem_filter.mpr ⟨hU, hfix⟩)).elim
        · exact mem_union_right _ (mem_filter.mpr ⟨hR, hfix⟩)
      · simp only [h1, h2, ↓reduceIte] at hfix
        have hv_sdiff : v ∈ univ \ U := mem_sdiff.mpr ⟨mem_univ _, fun h => h2 (mem_union_left _ h)⟩
        exact (h2 (mem_union_right _ (mem_filter.mpr ⟨hv_sdiff, hfix⟩))).elim
  have hU_matched : (U.filter (fun v => fbip v ≠ v)).card = min U.card R.card := by
    have hpart : (U ∪ R).filter (fun v => fbip v ≠ v) =
        U.filter (fun v => fbip v ≠ v) ∪ R.filter (fun v => fbip v ≠ v) := by
      ext v; simp only [mem_filter, mem_union]; tauto
    have hbij : (U.filter (fun v => fbip v ≠ v)).card = (R.filter (fun v => fbip v ≠ v)).card := by
      refine Finset.card_bij (fun v _ => fbip v) ?_ ?_ ?_
      · intro v hv
        refine mem_filter.mpr ⟨hfbUR v (mem_filter.mp hv).1 (mem_filter.mp hv).2, ?_⟩
        rw [hfb1]; exact (mem_filter.mp hv).2.symm
      · intro u _ v _ huv; have := congrArg fbip huv; simpa [hfb1] using this
      · intro v hv
        refine ⟨fbip v, mem_filter.mpr ⟨hfbRU v (mem_filter.mp hv).1 (mem_filter.mp hv).2, ?_⟩, hfb1 v⟩
        rw [hfb1]; exact (mem_filter.mp hv).2.symm
    have hdisjUR' : Disjoint (U.filter (fun v => fbip v ≠ v)) (R.filter (fun v => fbip v ≠ v)) :=
      Disjoint.mono (filter_subset _ _) (filter_subset _ _) hUR_disj
    rw [hpart, card_union_of_disjoint hdisjUR', ← hbij] at hfbc
    omega
  have hR_matched : (R.filter (fun v => fbip v ≠ v)).card = min U.card R.card := by
    have hpart : (U ∪ R).filter (fun v => fbip v ≠ v) =
        U.filter (fun v => fbip v ≠ v) ∪ R.filter (fun v => fbip v ≠ v) := by
      ext v; simp only [mem_filter, mem_union]; tauto
    have hdisjUR' : Disjoint (U.filter (fun v => fbip v ≠ v)) (R.filter (fun v => fbip v ≠ v)) :=
      Disjoint.mono (filter_subset _ _) (filter_subset _ _) hUR_disj
    rw [hpart, card_union_of_disjoint hdisjUR', hU_matched] at hfbc
    omega
  have hUrem_card : Urem.card = U.card - min U.card R.card := by
    have h := Finset.card_filter_add_card_filter_not (s := U) (p := fun v => fbip v = v)
    simp only [Urem] at h ⊢
    simp only [ne_eq] at hU_matched
    omega
  have hRunm_card : (R.filter (fun v => fbip v = v)).card = R.card - min U.card R.card := by
    have h := Finset.card_filter_add_card_filter_not (s := R) (p := fun v => fbip v = v)
    simp only [ne_eq] at hR_matched
    omega
  have htot_card : (univ.filter (fun v => ftot v ≠ v)).card +
      (univ.filter (fun v => ftot v = v)).card = m := by
    have h := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin m)))
      (p := fun v => ftot v ≠ v)
    simpa [not_not, Fintype.card_fin] using h
  have hftot_le : (univ.filter (fun v => ftot v ≠ v)).card ≤ ν2 := hG'max ftot hftot1 hftot2
  by_cases hUR_le : U.card ≤ R.card
  · -- Case 1: |U| <= |R|: Urem is empty, so unmatched <= |R| - |U| <= oddC - |U|!
    have hUrem0 : Urem.card = 0 := by omega
    have hUrem_unm0 : (Urem.filter (fun v => fu v = v)).card = 0 := by
      have := card_filter_le Urem (fun v => fu v = v); omega
    have hunm_le : (univ.filter (fun v => ftot v = v)).card ≤ R.card - U.card := by
      calc (univ.filter (fun v => ftot v = v)).card
          ≤ (Urem.filter (fun v => fu v = v) ∪ R.filter (fun v => fbip v = v)).card :=
            Finset.card_le_card hunm_sub
        _ ≤ (Urem.filter (fun v => fu v = v)).card + (R.filter (fun v => fbip v = v)).card :=
            card_union_le _ _
        _ = R.card - U.card := by rw [hUrem_unm0, hRunm_card]; omega
    refine ⟨f0, U, hf01, hf02, hf0max, ?_⟩
    have hmono := hodd_mono U
    change oddC.card ≤ _ at hmono
    change m + U.card ≤ ν2 + _
    omega
  · -- Case 2: |R| < |U|: R is completely matched, so unmatched <= 1; take X = ∅!
    have hRunm0 : (R.filter (fun v => fbip v = v)).card = 0 := by omega
    have hunm_le1 : (univ.filter (fun v => ftot v = v)).card ≤ 1 := by
      calc (univ.filter (fun v => ftot v = v)).card
          ≤ (Urem.filter (fun v => fu v = v) ∪ R.filter (fun v => fbip v = v)).card :=
            Finset.card_le_card hunm_sub
        _ ≤ (Urem.filter (fun v => fu v = v)).card + (R.filter (fun v => fbip v = v)).card :=
            card_union_le _ _
        _ ≤ 1 := by omega
    refine ⟨f0, ∅, hf01, hf02, hf0max, ?_⟩
    change m + (∅ : Finset (Fin m)).card ≤ ν2 + _
    simp only [card_empty, add_zero]
    rcases Nat.even_or_odd m with ⟨t, ht⟩ | ⟨t, ht⟩
    · have hν2_even : Even ν2 := matched_card_even f0 hf01
      rcases hν2_even with ⟨s, hs⟩
      omega
    · -- m is odd, so G has at least 1 odd connected component!
      have hodd_pos : 1 ≤ (univ.filter (fun C : (G.induce (↑(univ \ (∅ : Finset (Fin m))) : Set (Fin m))).ConnectedComponent =>
          Odd (univ.filter (fun v : ↥(univ \ (∅ : Finset (Fin m))) =>
            (G.induce (↑(univ \ (∅ : Finset (Fin m))) : Set (Fin m))).connectedComponentMk v = C)).card)).card := by
        let H0 := G.induce (↑(univ \ (∅ : Finset (Fin m))) : Set (Fin m))
        have hsum_m : ∑ C : H0.ConnectedComponent,
            (univ.filter (fun v : ↥(univ \ (∅ : Finset (Fin m))) => H0.connectedComponentMk v = C)).card = m := by
          rw [← Finset.card_biUnion]
          · have : (univ : Finset H0.ConnectedComponent).biUnion
                (fun C => univ.filter (fun v : ↥(univ \ (∅ : Finset (Fin m))) => H0.connectedComponentMk v = C)) = univ := by
              ext v; simp
            rw [this, Finset.card_univ, Fintype.card_coe]
            simp
          · intro C1 _ C2 _ hne
            change Disjoint _ _
            rw [Finset.disjoint_left]; intro v h1 h2
            exact hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
        have hex : ∃ C : H0.ConnectedComponent,
            Odd (univ.filter (fun v : ↥(univ \ (∅ : Finset (Fin m))) => H0.connectedComponentMk v = C)).card := by
          by_contra hall; push Not at hall
          have hev : Even (∑ C : H0.ConnectedComponent,
              (univ.filter (fun v : ↥(univ \ (∅ : Finset (Fin m))) => H0.connectedComponentMk v = C)).card) := by
            have haux : ∀ (s : Finset H0.ConnectedComponent) (w : H0.ConnectedComponent → ℕ),
                (∀ x ∈ s, Even (w x)) → Even (∑ x ∈ s, w x) := by
              intro s w
              induction s using Finset.induction_on with
              | empty => intro _; exact ⟨0, by simp⟩
              | @insert x s hx ih =>
                intro hs; rw [Finset.sum_insert hx]
                exact (hs x (mem_insert_self _ _)).add (ih fun y hy => hs y (mem_insert_of_mem hy))
            exact haux _ _ fun C _ => Nat.not_odd_iff_even.mp (hall C)
          rw [hsum_m] at hev
          rcases hev with ⟨s, hs⟩; omega
        obtain ⟨C, hC⟩ := hex
        exact Finset.card_pos.mpr ⟨C, mem_filter.mpr ⟨mem_univ _, hC⟩⟩
      omega

/- ## Part 2: Subcubic C_3^+-free multigraph matching bound 7 * nu >= 2 * e* -/

private lemma sym_sum_even {m : ℕ} (w : Fin m → Fin m → ℕ)
    (hzero : ∀ i, w i i = 0) (hsym : ∀ i j, w i j = w j i) (S : Finset (Fin m)) :
    Even (∑ i ∈ S, ∑ j ∈ S, w i j) := by
  have h1 : ∑ i ∈ S, ∑ j ∈ S, w i j =
      (∑ i ∈ S, ∑ j ∈ S.filter (fun j => i < j), w i j) +
      (∑ i ∈ S, ∑ j ∈ S.filter (fun j => j < i), w i j) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i hi
    have hsplit : ∑ j ∈ S, w i j =
        (∑ j ∈ S.filter (fun j => i < j), w i j) +
        (∑ j ∈ S.filter (fun j => j < i), w i j) + w i i := by
      have hpart : S = S.filter (fun j => i < j) ∪ S.filter (fun j => j < i) ∪ {i} := by
        ext j; simp only [mem_union, mem_filter, mem_singleton]
        constructor
        · intro hj
          rcases lt_trichotomy i j with h | rfl | h
          · exact Or.inl (Or.inl ⟨hj, h⟩)
          · exact Or.inr rfl
          · exact Or.inl (Or.inr ⟨hj, h⟩)
        · rintro ((⟨hj, _⟩ | ⟨hj, _⟩) | rfl) <;> assumption
      have hd1 : Disjoint (S.filter (fun j => i < j)) (S.filter (fun j => j < i)) := by
        rw [Finset.disjoint_left]; intro j h1 h2
        have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
      have hd2 : Disjoint (S.filter (fun j => i < j) ∪ S.filter (fun j => j < i)) ({i} : Finset (Fin m)) := by
        rw [Finset.disjoint_left]; intro j h1 h2
        rw [mem_singleton] at h2; subst h2
        rcases mem_union.mp h1 with h | h <;> exact lt_irrefl _ (mem_filter.mp h).2
      conv_lhs => rw [hpart]
      rw [Finset.sum_union hd2, Finset.sum_union hd1, Finset.sum_singleton]
    rw [hsplit, hzero i, add_zero]
  have h2 : ∑ i ∈ S, ∑ j ∈ S.filter (fun j => j < i), w i j =
      ∑ i ∈ S, ∑ j ∈ S.filter (fun j => i < j), w i j := by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    rw [hsym j i]
  rw [h1, h2]
  exact ⟨∑ i ∈ S, ∑ j ∈ S.filter (fun j => i < j), w i j, by omega⟩

private lemma dual_matching_7_2_aux {m : ℕ} (G : SimpleGraph (Fin m)) (mult : Fin m → Fin m → ℕ)
    (hG : ∀ i j, G.Adj i j ↔ 0 < mult i j)
    (hzero : ∀ i, mult i i = 0)
    (hsym : ∀ i j, mult i j = mult j i)
    (hdeg : ∀ i, ∑ j : Fin m, mult i j ≤ 3)
    (hnoC3 : ∀ i j k : Fin m, i ≠ j → j ≠ k → i ≠ k → mult i j + mult j k + mult i k ≤ 3) :
    ∃ f : Fin m → Fin m,
      (∀ v, f (f v) = v) ∧
      (∀ v, f v ≠ v → 0 < mult v (f v)) ∧
      (∀ g : Fin m → Fin m, (∀ v, g (g v) = v) → (∀ v, g v ≠ v → 0 < mult v (g v)) →
        (univ.filter (fun v => g v ≠ v)).card ≤ (univ.filter (fun v => f v ≠ v)).card) ∧
      2 * (∑ i : Fin m, ∑ j : Fin m, mult i j) ≤ 7 * (univ.filter (fun v => f v ≠ v)).card := by
  obtain ⟨f, X, hf1, hf2, hfmax, htb⟩ := tutte_berge G
  refine ⟨f, hf1, fun v hv => (hG v (f v)).mp (hf2 v hv),
    fun g hg1 hg2 => hfmax g hg1 (fun v hv => (hG v (g v)).mpr (hg2 v hv)), ?_⟩
  let H := G.induce (↑(univ \ X) : Set (Fin m))
  let compV : H.ConnectedComponent → Finset (Fin m) := fun C =>
    (univ.filter (fun v : ↥(univ \ X) => H.connectedComponentMk v = C)).image Subtype.val
  have hcomp_card : ∀ C, (compV C).card =
      (univ.filter (fun v : ↥(univ \ X) => H.connectedComponentMk v = C)).card := fun C =>
    Finset.card_image_of_injective _ Subtype.val_injective
  have hcomp_disj : ∀ C1 C2 : H.ConnectedComponent, C1 ≠ C2 → Disjoint (compV C1) (compV C2) := by
    intro C1 C2 hne
    rw [Finset.disjoint_left]; intro x hx1 hx2
    obtain ⟨v1, hv1, rfl⟩ := mem_image.mp hx1
    obtain ⟨v2, hv2, heq⟩ := mem_image.mp hx2
    have : v1 = v2 := Subtype.ext heq.symm; subst this
    exact hne ((mem_filter.mp hv1).2.symm.trans (mem_filter.mp hv2).2)
  have hcomp_part : univ \ X = (univ : Finset H.ConnectedComponent).biUnion compV := by
    ext x; simp only [mem_biUnion, mem_univ, true_and, compV, mem_image, mem_filter]
    constructor
    · intro hx; exact ⟨H.connectedComponentMk ⟨x, hx⟩, ⟨x, hx⟩, rfl, rfl⟩
    · rintro ⟨_, ⟨y, hy⟩, _, rfl⟩; exact hy
  have hcomp_no_cross : ∀ C1 C2 : H.ConnectedComponent, C1 ≠ C2 →
      ∀ i ∈ compV C1, ∀ j ∈ compV C2, mult i j = 0 := by
    intro C1 C2 hne i hi j hj
    by_contra hpos
    have hadj : G.Adj i j := (hG i j).mpr (Nat.pos_of_ne_zero hpos)
    obtain ⟨vi, hvi, rfl⟩ := mem_image.mp hi
    obtain ⟨vj, hvj, rfl⟩ := mem_image.mp hj
    have hreach : H.Reachable vi vj := SimpleGraph.Adj.reachable hadj
    exact hne ((mem_filter.mp hvi).2.symm.trans
      ((SimpleGraph.ConnectedComponent.eq.mpr hreach).trans (mem_filter.mp hvj).2))
  -- Define twoEX, twoE(C), c(C)
  let twoEX := ∑ i ∈ X, ∑ j ∈ X, mult i j
  let twoEC : H.ConnectedComponent → ℕ := fun C => ∑ i ∈ compV C, ∑ j ∈ compV C, mult i j
  let cC : H.ConnectedComponent → ℕ := fun C => ∑ i ∈ compV C, ∑ j ∈ X, mult i j
  -- Partition total sum
  have hsum_split : ∀ (g : Fin m → ℕ), ∑ i : Fin m, g i = (∑ i ∈ X, g i) + (∑ i ∈ univ \ X, g i) := by
    intro g
    rw [← Finset.sum_union disjoint_sdiff_self_right]
    congr 1; ext x; simp only [mem_union, mem_sdiff, mem_univ, true_and]; tauto
  have hsum_biUnion : ∀ (g : Fin m → ℕ),
      ∑ i ∈ univ \ X, g i = ∑ C : H.ConnectedComponent, ∑ i ∈ compV C, g i := by
    intro g
    conv_lhs => rw [hcomp_part]
    rw [Finset.sum_biUnion (fun C1 _ C2 _ hne => hcomp_disj C1 C2 hne)]
  have hX_deg : twoEX + ∑ C : H.ConnectedComponent, cC C ≤ 3 * X.card := by
    have hc_sym : ∑ C : H.ConnectedComponent, cC C = ∑ i ∈ X, ∑ j ∈ univ \ X, mult i j := by
      simp_rw [cC]
      rw [← hsum_biUnion (fun i => ∑ j ∈ X, mult i j), Finset.sum_comm]
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro j _
      exact hsym j i
    rw [hc_sym]; dsimp only [twoEX]; rw [← Finset.sum_add_distrib]
    calc ∑ i ∈ X, ((∑ j ∈ X, mult i j) + ∑ j ∈ univ \ X, mult i j)
        = ∑ i ∈ X, ∑ j : Fin m, mult i j := by
          apply Finset.sum_congr rfl; intro i _; exact (hsum_split (mult i)).symm
      _ ≤ ∑ _i ∈ X, 3 := Finset.sum_le_sum fun i _ => hdeg i
      _ = 3 * X.card := by simp [mul_comm]
  have hC_deg : ∀ C : H.ConnectedComponent, twoEC C + cC C ≤ 3 * (compV C).card := by
    intro C
    dsimp only [twoEC, cC]
    rw [← Finset.sum_add_distrib]
    calc ∑ i ∈ compV C, ((∑ j ∈ compV C, mult i j) + ∑ j ∈ X, mult i j)
        ≤ ∑ i ∈ compV C, ∑ j : Fin m, mult i j := by
          apply Finset.sum_le_sum; intro i _
          have hdisj : Disjoint (compV C) X := by
            rw [Finset.disjoint_left]; intro x hx1 hx2
            have : x ∈ univ \ X := by rw [hcomp_part]; exact mem_biUnion.mpr ⟨C, mem_univ _, hx1⟩
            exact (mem_sdiff.mp this).2 hx2
          rw [← Finset.sum_union hdisj]
          exact Finset.sum_le_sum_of_subset (subset_univ _)
      _ ≤ ∑ _i ∈ compV C, 3 := Finset.sum_le_sum fun i _ => hdeg i
      _ = 3 * (compV C).card := by simp [mul_comm]
  have htwoE_eq : ∑ i : Fin m, ∑ j : Fin m, mult i j =
      twoEX + ∑ C : H.ConnectedComponent, (twoEC C + 2 * cC C) := by
    rw [hsum_split (fun i => ∑ j : Fin m, mult i j)]
    have h1 : ∑ i ∈ X, ∑ j : Fin m, mult i j = twoEX + ∑ C : H.ConnectedComponent, cC C := by
      have : ∀ i ∈ X, ∑ j : Fin m, mult i j = (∑ j ∈ X, mult i j) + ∑ j ∈ univ \ X, mult i j :=
        fun i _ => hsum_split (mult i)
      rw [Finset.sum_congr rfl this, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_comm, hsum_biUnion]
      apply Finset.sum_congr rfl; intro C _
      apply Finset.sum_congr rfl; intro j _
      apply Finset.sum_congr rfl; intro i _
      exact hsym i j
    have h2 : ∑ i ∈ univ \ X, ∑ j : Fin m, mult i j =
        ∑ C : H.ConnectedComponent, (twoEC C + cC C) := by
      rw [hsum_biUnion]
      apply Finset.sum_congr rfl; intro C _
      have hinner : ∀ i ∈ compV C, ∑ j : Fin m, mult i j =
          (∑ j ∈ compV C, mult i j) + ∑ j ∈ X, mult i j := by
        intro i hi
        rw [hsum_split (mult i), add_comm]
        congr 1
        rw [hsum_biUnion]
        rw [Finset.sum_eq_single C]
        · intro C2 _ hne
          exact Finset.sum_eq_zero fun j hj => hcomp_no_cross C C2 hne.symm i hi j hj
        · intro h; exact (h (mem_univ C)).elim
      rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib]
    rw [h1, h2]
    have h3 : ∑ C : H.ConnectedComponent, (twoEC C + 2 * cC C) =
        (∑ C : H.ConnectedComponent, cC C) + ∑ C : H.ConnectedComponent, (twoEC C + cC C) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro C _; omega
    omega
  -- Per-component bound: 6 * twoEC C <= 21 * (|C| - odd_ind(C)) + 2 * cC C
  let isOdd : H.ConnectedComponent → ℕ := fun C => if Odd (compV C).card then 1 else 0
  have hcomp_bound : ∀ C : H.ConnectedComponent,
      6 * twoEC C ≤ 21 * ((compV C).card - isOdd C) + 2 * cC C := by
    intro C
    have hd := hC_deg C
    have hev : Even (twoEC C) := sym_sum_even mult hzero hsym (compV C)
    by_cases hodd : Odd (compV C).card
    · simp only [isOdd, hodd, ↓reduceIte]
      have hcard_pos : 1 ≤ (compV C).card := by rcases hodd with ⟨t, ht⟩; omega
      by_cases hc1 : (compV C).card = 1
      · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hc1
        have h0 : twoEC C = 0 := by simp [twoEC, ha, hzero]
        omega
      by_cases hc3 : (compV C).card = 3
      · obtain ⟨a, b, c, hab, hac, hbc, habc⟩ := Finset.card_eq_three.mp hc3
        have hle6 : twoEC C ≤ 6 := by
          have hsum3 : twoEC C = 2 * (mult a b + mult b c + mult a c) := by
            dsimp only [twoEC]; rw [habc]
            have ha_not : a ∉ ({b, c} : Finset (Fin m)) := by simp [hab, hac]
            have hb_not : b ∉ ({c} : Finset (Fin m)) := by simp [hbc]
            rw [Finset.sum_insert ha_not, Finset.sum_insert hb_not, Finset.sum_singleton]
            simp only [Finset.sum_insert ha_not, Finset.sum_insert hb_not, Finset.sum_singleton,
              hzero, hsym b a, hsym c a, hsym c b]
            omega
          have := hnoC3 a b c hab hbc hac
          omega
        omega
      by_cases hc5 : (compV C).card = 5
      · by_cases hcc0 : cC C = 0
        · rcases hev with ⟨t, ht⟩; omega
        · omega
      · -- Odd and >= 7
        rcases hodd with ⟨t, ht⟩
        have h7 : 7 ≤ (compV C).card := by omega
        omega
    · simp only [isOdd, hodd, ↓reduceIte, Nat.sub_zero]
      omega
  -- Sum the per-component bounds and combine with Tutte-Berge!
  have hm_eq : m = X.card + ∑ C : H.ConnectedComponent, (compV C).card := by
    have h1 : X.card + (univ \ X).card = m := by
      rw [card_sdiff_of_subset (subset_univ X), Finset.card_univ, Fintype.card_fin]
      have := X.card_le_univ; rw [Fintype.card_fin] at this; omega
    have h2 : (univ \ X).card = ∑ C : H.ConnectedComponent, (compV C).card := by
      conv_lhs => rw [hcomp_part]
      rw [card_biUnion (fun C1 _ C2 _ hne => hcomp_disj C1 C2 hne)]
    omega
  have hodd_eq : (univ.filter (fun C : H.ConnectedComponent =>
      Odd (univ.filter (fun v : ↥(univ \ X) => H.connectedComponentMk v = C)).card)).card =
      ∑ C : H.ConnectedComponent, isOdd C := by
    rw [Finset.card_filter]
    apply Finset.sum_congr rfl; intro C _
    dsimp only [isOdd]
    rw [hcomp_card C]
  have hsum_sub : ∑ C : H.ConnectedComponent, ((compV C).card - isOdd C) =
      (∑ C : H.ConnectedComponent, (compV C).card) - ∑ C : H.ConnectedComponent, isOdd C := by
    have hle : ∀ C : H.ConnectedComponent, isOdd C ≤ (compV C).card := by
      intro C; dsimp only [isOdd]; split_ifs with h
      · rcases h with ⟨t, ht⟩; omega
      · omega
    have hadd : (∑ C : H.ConnectedComponent, ((compV C).card - isOdd C)) +
        (∑ C : H.ConnectedComponent, isOdd C) = ∑ C : H.ConnectedComponent, (compV C).card := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro C _; have := hle C; omega
    omega
  have hsum_bound : 6 * (∑ C : H.ConnectedComponent, twoEC C) ≤
      21 * (∑ C : H.ConnectedComponent, ((compV C).card - isOdd C)) +
      2 * (∑ C : H.ConnectedComponent, cC C) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun C _ => hcomp_bound C
  have htwoE_expand : ∑ i : Fin m, ∑ j : Fin m, mult i j =
      twoEX + (∑ C : H.ConnectedComponent, twoEC C) + 2 * (∑ C : H.ConnectedComponent, cC C) := by
    rw [htwoE_eq, Finset.sum_add_distrib, ← Finset.mul_sum]; omega
  have htb' : m + X.card ≤ (univ.filter (fun v => f v ≠ v)).card + ∑ C : H.ConnectedComponent, isOdd C := by
    rw [← hodd_eq]
    exact htb
  have hodd_le_sum : ∑ C : H.ConnectedComponent, isOdd C ≤ ∑ C : H.ConnectedComponent, (compV C).card := by
    apply Finset.sum_le_sum; intro C _; dsimp only [isOdd]; split_ifs with h
    · rcases h with ⟨t, ht⟩; omega
    · omega
  rw [hsum_sub] at hsum_bound
  have hfinal : ∀ (a b c d e f0 g h : ℕ),
      a + c ≤ 3 * d →
      g = d + e →
      h ≤ e →
      6 * b ≤ 21 * (e - h) + 2 * c →
      g + d ≤ f0 + h →
      2 * (a + b + 2 * c) ≤ 7 * f0 := by
    intros; omega
  rw [htwoE_expand]
  exact hfinal twoEX (∑ C : H.ConnectedComponent, twoEC C) (∑ C : H.ConnectedComponent, cC C)
    X.card (∑ C : H.ConnectedComponent, (compV C).card) (univ.filter (fun v => f v ≠ v)).card m
    (∑ C : H.ConnectedComponent, isOdd C) hX_deg hm_eq hodd_le_sum hsum_bound htb'

private lemma dual_matching_7_2 {m : ℕ} (mult : Fin m → Fin m → ℕ)
    (hzero : ∀ i, mult i i = 0)
    (hsym : ∀ i j, mult i j = mult j i)
    (hdeg : ∀ i, ∑ j : Fin m, mult i j ≤ 3)
    (hnoC3 : ∀ i j k : Fin m, i ≠ j → j ≠ k → i ≠ k → mult i j + mult j k + mult i k ≤ 3) :
    ∃ f : Fin m → Fin m,
      (∀ v, f (f v) = v) ∧
      (∀ v, f v ≠ v → 0 < mult v (f v)) ∧
      (∀ g : Fin m → Fin m, (∀ v, g (g v) = v) → (∀ v, g v ≠ v → 0 < mult v (g v)) →
        (univ.filter (fun v => g v ≠ v)).card ≤ (univ.filter (fun v => f v ≠ v)).card) ∧
      2 * (∑ i : Fin m, ∑ j : Fin m, mult i j) ≤ 7 * (univ.filter (fun v => f v ≠ v)).card :=
  dual_matching_7_2_aux
    { Adj := fun i j => 0 < mult i j
      symm := ⟨fun i j h => by simpa [hsym i j] using h⟩
      loopless := ⟨fun i h => by rw [hzero i] at h; omega⟩ }
    mult (fun _ _ => Iff.rfl) hzero hsym hdeg hnoC3

/- ## Part 3: Product-space hitting bound for degree-3 vertices -/

private lemma card_filter_eq_on {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Finset ι) (g : ι → Fin 3) :
    3 ^ A.card * (univ.filter (fun ω : ι → Fin 3 => ∀ i ∈ A, ω i = g i)).card =
      3 ^ Fintype.card ι := by
  have hbij : (univ.filter (fun ω : ι → Fin 3 => ∀ i ∈ A, ω i = g i)).card =
      Fintype.card (↥(univ \ A) → Fin 3) := by
    rw [← Finset.card_univ]
    refine Finset.card_bij (fun ω _ x => ω x.val) ?_ ?_ ?_
    · intro _ _; exact mem_univ _
    · intro ω₁ h₁ ω₂ h₂ heq
      funext i
      by_cases hi : i ∈ A
      · rw [(mem_filter.mp h₁).2 i hi, (mem_filter.mp h₂).2 i hi]
      · exact congrFun heq ⟨i, mem_sdiff.mpr ⟨mem_univ _, hi⟩⟩
    · intro f _
      refine ⟨fun i => if hi : i ∈ A then g i else f ⟨i, mem_sdiff.mpr ⟨mem_univ _, hi⟩⟩,
        mem_filter.mpr ⟨mem_univ _, fun i hi => by simp [hi]⟩, ?_⟩
      funext ⟨i, hi⟩
      have hnot : i ∉ A := (mem_sdiff.mp hi).2
      simp [hnot]
  rw [hbij, Fintype.card_pi]
  simp only [Fintype.card_fin, Finset.prod_const, Finset.card_univ, Fintype.card_coe]
  rw [card_sdiff_of_subset (subset_univ A), Finset.card_univ, ← pow_add]
  congr 1
  have := A.card_le_univ
  omega

private lemma card_filter_eq_ne {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Finset ι) (b : ι) (hb : b ∉ A) (g : ι → Fin 3) :
    3 ^ (A.card + 1) * (univ.filter (fun ω : ι → Fin 3 => (∀ i ∈ A, ω i = g i) ∧ ω b ≠ g b)).card =
      2 * 3 ^ Fintype.card ι := by
  have hpart : (univ.filter (fun ω : ι → Fin 3 => ∀ i ∈ A, ω i = g i)).card =
      (univ.filter (fun ω : ι → Fin 3 => ∀ i ∈ insert b A, ω i = g i)).card +
      (univ.filter (fun ω : ι → Fin 3 => (∀ i ∈ A, ω i = g i) ∧ ω b ≠ g b)).card := by
    rw [← card_union_of_disjoint]
    · congr 1; ext ω; simp only [mem_filter, mem_univ, true_and, mem_union, mem_insert]
      constructor
      · intro h
        by_cases hwb : ω b = g b
        · exact Or.inl (fun i hi => by rcases hi with rfl | hiA; exact hwb; exact h i hiA)
        · exact Or.inr ⟨h, hwb⟩
      · rintro (h | ⟨h, _⟩)
        · exact fun i hi => h i (Or.inr hi)
        · exact h
    · rw [Finset.disjoint_left]; intro ω h1 h2
      exact (mem_filter.mp h2).2.2 ((mem_filter.mp h1).2 b (mem_insert_self _ _))
  have h1 := card_filter_eq_on A g
  have h2 := card_filter_eq_on (insert b A) g
  rw [card_insert_of_notMem hb] at h2
  have h3 : 3 ^ (A.card + 1) = 3 * 3 ^ A.card := by rw [pow_succ, mul_comm]
  rw [h3] at h2 ⊢
  have h4 := congrArg (fun t => 3 * 3 ^ A.card * t) hpart
  simp only [mul_add] at h4
  have h5 : 3 * 3 ^ A.card * (univ.filter (fun ω : ι → Fin 3 => ∀ i ∈ A, ω i = g i)).card =
      3 * 3 ^ Fintype.card ι := by
    rw [mul_assoc, h1]
  omega

set_option maxHeartbeats 1600000 in
private lemma local_hit_bound {n : ℕ} {G : SimpleGraph (Fin n)} (h4 : G.CliqueFree 4)
    (U : Finset (Finset (Fin n)))
    (hU_tri : ∀ T ∈ U, T ∈ G.cliqueFinset 3)
    (hU_disj : ∀ T₁ ∈ U, ∀ T₂ ∈ U, T₁ ≠ T₂ → Disjoint T₁ T₂)
    (pick : ↥U → Fin 3 → Fin n)
    (hpick_mem : ∀ T i, pick T i ∈ T.val)
    (hpick_inj : ∀ T, Function.Injective (pick T))
    (VM U0 : Finset (Fin n))
    (v a₁ b₁ a₂ b₂ a₃ b₃ : Fin n)
    (h1 : G.Adj v a₁ ∧ G.Adj v b₁ ∧ G.Adj a₁ b₁)
    (h2 : G.Adj v a₂ ∧ G.Adj v b₂ ∧ G.Adj a₂ b₂)
    (h3 : G.Adj v a₃ ∧ G.Adj v b₃ ∧ G.Adj a₃ b₃)
    (hcov : ∀ x ∈ ({a₁, b₁, a₂, b₂, a₃, b₃} : Finset (Fin n)),
      x ∈ VM ∨ x ∈ U0 ∨ ∃ T : ↥U, ∃ i : Fin 3, pick T i = x) :
    let X : (↥U → Fin 3) → Finset (Fin n) := fun ω =>
      VM ∪ (univ.image (fun T : ↥U => pick T (ω T)))
    let hit : (↥U → Fin 3) → Prop := fun ω =>
      (a₁ ∈ X ω ∨ b₁ ∈ X ω) ∧ (a₂ ∈ X ω ∨ b₂ ∈ X ω) ∧ (a₃ ∈ X ω ∨ b₃ ∈ X ω)
    let inc0 := (if a₁ ∈ U0 then 1 else 0) + (if b₁ ∈ U0 then 1 else 0) +
                (if a₂ ∈ U0 then 1 else 0) + (if b₂ ∈ U0 then 1 else 0) +
                (if a₃ ∈ U0 then 1 else 0) + (if b₃ ∈ U0 then 1 else 0)
    (inc0 = 0 → 2 * 3 ^ U.card ≤ 27 * (univ.filter (fun ω : ↥U → Fin 3 => hit ω)).card) ∧
    (inc0 = 1 → 3 ^ U.card ≤ 27 * (univ.filter (fun ω : ↥U → Fin 3 => hit ω)).card) := by
  intro X hit inc0
  -- Key K4-free properties:
  -- (a) If x, y ∈ {a₁..b₃} are distinct and in the same T ∈ U, then G.Adj x y.
  have hT_adj : ∀ (T : ↥U) (x y : Fin n), x ∈ T.val → y ∈ T.val → x ≠ y → G.Adj x y := by
    intro T x y hx hy hne
    have hcl := SimpleGraph.mem_cliqueFinset_iff.mp (hU_tri T.val T.property)
    exact hcl.1 hx hy hne
  -- (b) Every T ∈ U contains at most 2 vertices adjacent to v (else {v} ∪ T is a K_4!)
  have hT_le2 : ∀ (T : ↥U) (x y z : Fin n),
      G.Adj v x → G.Adj v y → G.Adj v z →
      x ∈ T.val → y ∈ T.val → z ∈ T.val → x = y ∨ x = z ∨ y = z := by
    intro T x y z hvx hvy hvz hx hy hz
    by_contra hne
    push Not at hne
    have hcl : G.IsNClique 4 ({v, x, y, z} : Finset (Fin n)) := by
      refine ⟨?_, ?_⟩
      · intro p hp q hq hpq
        simp only [mem_coe, mem_insert, mem_singleton] at hp hq
        rcases hp with rfl | rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl | rfl
        · exact (hpq rfl).elim
        · exact hvx
        · exact hvy
        · exact hvz
        · exact hvx.symm
        · exact (hpq rfl).elim
        · exact hT_adj T _ _ hx hy hne.1
        · exact hT_adj T _ _ hx hz hne.2.1
        · exact hvy.symm
        · exact hT_adj T _ _ hy hx hne.1.symm
        · exact (hpq rfl).elim
        · exact hT_adj T _ _ hy hz hne.2.2
        · exact hvz.symm
        · exact hT_adj T _ _ hz hx hne.2.1.symm
        · exact hT_adj T _ _ hz hy hne.2.2.symm
        · exact (hpq rfl).elim
      · rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
        · simp [hne.2.2]
        · simp [hne.1, hne.2.1]
        · simp [hvx.ne, hvy.ne, hvz.ne]
    exact h4 _ hcl
  -- (c) No K_4 on {v, w, x, y}
  have hnoK4 : ∀ (w x y : Fin n),
      G.Adj v w → G.Adj v x → G.Adj v y → G.Adj w x → G.Adj w y → G.Adj x y → False := by
    intro w x y hvw hvx hvy hwx hwy hxy
    have hcl : G.IsNClique 4 ({v, w, x, y} : Finset (Fin n)) := by
      refine ⟨?_, ?_⟩
      · intro p hp q hq hpq
        simp only [mem_coe, mem_insert, mem_singleton] at hp hq
        rcases hp with rfl | rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl | rfl
        · exact (hpq rfl).elim
        · exact hvw
        · exact hvx
        · exact hvy
        · exact hvw.symm
        · exact (hpq rfl).elim
        · exact hwx
        · exact hwy
        · exact hvx.symm
        · exact hwx.symm
        · exact (hpq rfl).elim
        · exact hxy
        · exact hvy.symm
        · exact hwy.symm
        · exact hxy.symm
        · exact (hpq rfl).elim
      · rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
        · simp [hxy.ne]
        · simp [hwx.ne, hwy.ne]
        · simp [hvw.ne, hvx.ne, hvy.ne]
    exact h4 _ hcl
  -- Define conflict relation: two vertices conflict if they are distinct and share a T ∈ U
  let conf : Fin n → Fin n → Prop := fun x y => x ≠ y ∧ ∃ T : ↥U, x ∈ T.val ∧ y ∈ T.val
  have hconf_sym : ∀ x y, conf x y → conf y x := fun x y ⟨hne, T, hx, hy⟩ => ⟨hne.symm, T, hy, hx⟩
  -- Every vertex in N(v) conflicts with at most ONE other vertex in N(v)!
  have hconf_uniq : ∀ x y z, G.Adj v x → G.Adj v y → G.Adj v z →
      conf x y → conf x z → y = z := by
    intro x y z hvx hvy hvz ⟨hxy, T1, hx1, hy1⟩ ⟨hxz, T2, hx2, hz2⟩
    have hTeq : T1 = T2 := by
      by_contra hne
      have hdisj := hU_disj T1.val T1.property T2.val T2.property (Subtype.coe_ne_coe.mpr hne)
      exact Finset.disjoint_left.mp hdisj hx1 hx2
    subst hTeq
    rcases hT_le2 T1 x y z hvx hvy hvz hx1 hy1 hz2 with h | h | h
    · exact (hxy h).elim
    · exact (hxz h).elim
    · exact h
  -- Helper: given a valid set C ⊆ {a₁..b₃} of size <= 3 with no conf and no U0, bound |hit|!
  have hcard_U : Fintype.card ↥U = U.card := Fintype.card_coe U
  -- For any x ∈ VM ∪ ⋃ U, either x ∈ VM or ∃! (T, i), pick T i = x
  have hpick_uniq : ∀ (T₁ T₂ : ↥U) (i₁ i₂ : Fin 3), pick T₁ i₁ = pick T₂ i₂ → T₁ = T₂ ∧ i₁ = i₂ := by
    intro T₁ T₂ i₁ i₂ heq
    have hTeq : T₁ = T₂ := by
      by_contra hne
      have hdisj := hU_disj T₁.val T₁.property T₂.val T₂.property (Subtype.coe_ne_coe.mpr hne)
      exact Finset.disjoint_left.mp hdisj (hpick_mem T₁ i₁) (heq ▸ hpick_mem T₂ i₂)
    subst hTeq
    exact ⟨rfl, hpick_inj T₁ heq⟩
  -- For any finite set C of vertices in {a₁..b₃} \ U0 with no internal conf:
  -- construct A_C ⊆ U and g_C : U → Fin 3 such that (∀ T ∈ A_C, ω T = g_C T) → ∀ x ∈ C, x ∈ X ω
  have hvalid_event : ∀ (C : Finset (Fin n)),
      (∀ x ∈ C, x ∈ ({a₁, b₁, a₂, b₂, a₃, b₃} : Finset (Fin n)) ∧ x ∉ U0) →
      (∀ x ∈ C, ∀ y ∈ C, ¬ conf x y) →
      ∃ (A : Finset ↥U) (g : ↥U → Fin 3),
        A.card ≤ C.card ∧
        (∀ x ∈ C, x ∈ VM → A.card + 1 ≤ C.card) ∧
        (∀ T ∈ A, ∃ x ∈ C, pick T (g T) = x) ∧
        (∀ ω : ↥U → Fin 3, (∀ T ∈ A, ω T = g T) → ∀ x ∈ C, x ∈ X ω) := by
    intro C hC hnoC
    let CU := C.filter (fun x => x ∉ VM)
    have hCU_ex : ∀ x ∈ CU, ∃ p : ↥U × Fin 3, pick p.1 p.2 = x := by
      intro x hx
      have hxC := (mem_filter.mp hx).1
      have hxnotVM := (mem_filter.mp hx).2
      rcases hcov x (hC x hxC).1 with hVM | hU0 | ⟨T, i, hi⟩
      · exact (hxnotVM hVM).elim
      · exact ((hC x hxC).2 hU0).elim
      · exact ⟨(T, i), hi⟩
    let A : Finset ↥U := univ.filter (fun T : ↥U => ∃ x ∈ CU, x ∈ T.val)
    have hA_uniq : ∀ T ∈ A, ∃ x ∈ CU, ∃ i : Fin 3, pick T i = x := by
      intro T hT
      obtain ⟨x, hxCU, hxT⟩ := (mem_filter.mp hT).2
      obtain ⟨⟨T', i⟩, hi⟩ := hCU_ex x hxCU
      have hTeq : T' = T := by
        by_contra hne
        have hdisj := hU_disj T'.val T'.property T.val T.property (Subtype.coe_ne_coe.mpr hne)
        exact Finset.disjoint_left.mp hdisj (hi ▸ hpick_mem T' i) hxT
      subst hTeq
      exact ⟨x, hxCU, i, hi⟩
    let g : ↥U → Fin 3 := fun T =>
      if hT : T ∈ A then Classical.choose (Classical.choose_spec (hA_uniq T hT)).2 else 0
    have hg_spec : ∀ T (hT : T ∈ A), ∃ x ∈ CU, pick T (g T) = x := by
      intro T hT
      dsimp only [g]; rw [dif_pos hT]
      exact ⟨Classical.choose (hA_uniq T hT), (Classical.choose_spec (hA_uniq T hT)).1,
        Classical.choose_spec (Classical.choose_spec (hA_uniq T hT)).2⟩
    have hA_le_CU : A.card ≤ CU.card := by
      refine Finset.card_le_card_of_injOn (fun T => if hT : T ∈ A then pick T (g T) else v) ?_ ?_
      · intro T hT
        rw [Finset.mem_coe] at hT ⊢
        dsimp only; rw [dif_pos hT]
        obtain ⟨x, hxCU, hpx⟩ := hg_spec T hT
        exact hpx ▸ hxCU
      · intro T₁ hT₁ T₂ hT₂ heq
        rw [Finset.mem_coe] at hT₁ hT₂
        dsimp only at heq; rw [dif_pos hT₁, dif_pos hT₂] at heq
        exact (hpick_uniq T₁ T₂ (g T₁) (g T₂) heq).1
    refine ⟨A, g, le_trans hA_le_CU (card_filter_le _ _), ?_, ?_, ?_⟩
    · intro x hxC hxVM
      have hsub : CU ⊆ C.erase x := fun y hy =>
        mem_erase.mpr ⟨fun h => (mem_filter.mp hy).2 (h ▸ hxVM), (mem_filter.mp hy).1⟩
      have h1 := Finset.card_le_card hsub
      rw [card_erase_of_mem hxC] at h1
      have hpos : 1 ≤ C.card := Finset.card_pos.mpr ⟨x, hxC⟩
      omega
    · intro T hT
      obtain ⟨x, hxCU, hpx⟩ := hg_spec T hT
      exact ⟨x, (mem_filter.mp hxCU).1, hpx⟩
    · intro ω hω x hxC
      by_cases hxVM : x ∈ VM
      · exact mem_union_left _ hxVM
      · have hxCU : x ∈ CU := mem_filter.mpr ⟨hxC, hxVM⟩
        obtain ⟨⟨T, i⟩, hi⟩ := hCU_ex x hxCU
        have hTA : T ∈ A := mem_filter.mpr ⟨mem_univ _, x, hxCU, hi ▸ hpick_mem T i⟩
        obtain ⟨y, hyCU, hpy⟩ := hg_spec T hTA
        have hxy : x = y := by
          by_contra hne
          exact hnoC x hxC y (mem_filter.mp hyCU).1
            ⟨hne, T, hi ▸ hpick_mem T i, hpy ▸ hpick_mem T (g T)⟩
        have hieq : i = g T := (hpick_uniq T T i (g T) (hi.trans (hxy.trans hpy.symm))).2
        refine mem_union_right _ (mem_image.mpr ⟨T, mem_univ _, ?_⟩)
        rw [hω T hTA, ← hieq, hi]
  -- Useful corollaries of hvalid_event:
  -- (1) Any valid hitting set C of size <= 3 gives 3^|U| <= 27 * |hit|
  have h1_of_valid : ∀ (C : Finset (Fin n)),
      C.card ≤ 3 →
      (∀ x ∈ C, x ∈ ({a₁, b₁, a₂, b₂, a₃, b₃} : Finset (Fin n)) ∧ x ∉ U0) →
      (∀ x ∈ C, ∀ y ∈ C, ¬ conf x y) →
      (a₁ ∈ C ∨ b₁ ∈ C) → (a₂ ∈ C ∨ b₂ ∈ C) → (a₃ ∈ C ∨ b₃ ∈ C) →
      3 ^ U.card ≤ 27 * (univ.filter (fun ω : ↥U → Fin 3 => hit ω)).card := by
    intro C hC3 hC hnoC hhit1 hhit2 hhit3
    obtain ⟨A, g, hAle, _, _, hAω⟩ := hvalid_event C hC hnoC
    have hsub : univ.filter (fun ω : ↥U → Fin 3 => ∀ T ∈ A, ω T = g T) ⊆
        univ.filter (fun ω : ↥U → Fin 3 => hit ω) := by
      intro ω hω
      refine mem_filter.mpr ⟨mem_univ _, ?_, ?_, ?_⟩
      · rcases hhit1 with h | h <;> [exact Or.inl (hAω ω (mem_filter.mp hω).2 _ h);
          exact Or.inr (hAω ω (mem_filter.mp hω).2 _ h)]
      · rcases hhit2 with h | h <;> [exact Or.inl (hAω ω (mem_filter.mp hω).2 _ h);
          exact Or.inr (hAω ω (mem_filter.mp hω).2 _ h)]
      · rcases hhit3 with h | h <;> [exact Or.inl (hAω ω (mem_filter.mp hω).2 _ h);
          exact Or.inr (hAω ω (mem_filter.mp hω).2 _ h)]
    have h1 := card_filter_eq_on A g
    rw [hcard_U] at h1
    have hle := Finset.card_le_card hsub
    have hpow : 3 ^ A.card ≤ 27 := by
      calc 3 ^ A.card ≤ 3 ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
        _ = 27 := by norm_num
    nlinarith
  -- (2) Any valid hitting set C with |C| <= 2 (or |C| <= 3 and C meets VM) gives 2 * 3^|U| <= 27 * |hit|
  have h2_of_small : ∀ (C : Finset (Fin n)),
      (C.card ≤ 2 ∨ (C.card ≤ 3 ∧ ∃ x ∈ C, x ∈ VM)) →
      (∀ x ∈ C, x ∈ ({a₁, b₁, a₂, b₂, a₃, b₃} : Finset (Fin n)) ∧ x ∉ U0) →
      (∀ x ∈ C, ∀ y ∈ C, ¬ conf x y) →
      (a₁ ∈ C ∨ b₁ ∈ C) → (a₂ ∈ C ∨ b₂ ∈ C) → (a₃ ∈ C ∨ b₃ ∈ C) →
      2 * 3 ^ U.card ≤ 27 * (univ.filter (fun ω : ↥U → Fin 3 => hit ω)).card := by
    intro C hCsmall hC hnoC hhit1 hhit2 hhit3
    obtain ⟨A, g, hAle, hAVM, _, hAω⟩ := hvalid_event C hC hnoC
    have hA2 : A.card ≤ 2 := by
      rcases hCsmall with h | ⟨h3, x, hxC, hxVM⟩
      · omega
      · have := hAVM x hxC hxVM; omega
    have hsub : univ.filter (fun ω : ↥U → Fin 3 => ∀ T ∈ A, ω T = g T) ⊆
        univ.filter (fun ω : ↥U → Fin 3 => hit ω) := by
      intro ω hω
      refine mem_filter.mpr ⟨mem_univ _, ?_, ?_, ?_⟩
      · rcases hhit1 with h | h <;> [exact Or.inl (hAω ω (mem_filter.mp hω).2 _ h);
          exact Or.inr (hAω ω (mem_filter.mp hω).2 _ h)]
      · rcases hhit2 with h | h <;> [exact Or.inl (hAω ω (mem_filter.mp hω).2 _ h);
          exact Or.inr (hAω ω (mem_filter.mp hω).2 _ h)]
      · rcases hhit3 with h | h <;> [exact Or.inl (hAω ω (mem_filter.mp hω).2 _ h);
          exact Or.inr (hAω ω (mem_filter.mp hω).2 _ h)]
    have h1 := card_filter_eq_on A g
    rw [hcard_U] at h1
    have hle := Finset.card_le_card hsub
    have hpow : 3 ^ A.card ≤ 9 := by
      calc 3 ^ A.card ≤ 3 ^ 2 := Nat.pow_le_pow_right (by omega) hA2
        _ = 9 := by norm_num
    nlinarith
  -- (3) Two valid hitting sets C₁, C₂ of size <= 3 with a conflicting pair x ∈ C₁, y ∈ C₂ give 2 * 3^|U| <= 27 * |hit|
  have h2_of_two : ∀ (C₁ C₂ : Finset (Fin n)),
      C₁.card ≤ 3 → C₂.card ≤ 3 →
      (∀ x ∈ C₁, x ∈ ({a₁, b₁, a₂, b₂, a₃, b₃} : Finset (Fin n)) ∧ x ∉ U0) →
      (∀ x ∈ C₂, x ∈ ({a₁, b₁, a₂, b₂, a₃, b₃} : Finset (Fin n)) ∧ x ∉ U0) →
      (∀ x ∈ C₁, ∀ y ∈ C₁, ¬ conf x y) →
      (∀ x ∈ C₂, ∀ y ∈ C₂, ¬ conf x y) →
      (a₁ ∈ C₁ ∨ b₁ ∈ C₁) → (a₂ ∈ C₁ ∨ b₂ ∈ C₁) → (a₃ ∈ C₁ ∨ b₃ ∈ C₁) →
      (a₁ ∈ C₂ ∨ b₁ ∈ C₂) → (a₂ ∈ C₂ ∨ b₂ ∈ C₂) → (a₃ ∈ C₂ ∨ b₃ ∈ C₂) →
      (∃ x ∈ C₁, ∃ y ∈ C₂, x ∉ VM ∧ y ∉ VM ∧ conf x y) →
      2 * 3 ^ U.card ≤ 27 * (univ.filter (fun ω : ↥U → Fin 3 => hit ω)).card := by
    intro C₁ C₂ hC₁3 hC₂3 hC₁ hC₂ hnoC₁ hnoC₂ h11 h12 h13 h21 h22 h23 ⟨x, hxC₁, y, hyC₂, hxVM, hyVM, hxy_conf⟩
    obtain ⟨A₁, g₁, hA₁le, _, hA₁p, hA₁ω⟩ := hvalid_event C₁ hC₁ hnoC₁
    obtain ⟨A₂, g₂, hA₂le, _, hA₂p, hA₂ω⟩ := hvalid_event C₂ hC₂ hnoC₂
    let E₁ := univ.filter (fun ω : ↥U → Fin 3 => ∀ T ∈ A₁, ω T = g₁ T)
    let E₂ := univ.filter (fun ω : ↥U → Fin 3 => ∀ T ∈ A₂, ω T = g₂ T)
    have hdisjE : Disjoint E₁ E₂ := by
      rw [Finset.disjoint_left]
      intro ω hω1 hω2
      obtain ⟨hxy_ne, T, hxT, hyT⟩ := hxy_conf
      have hxX := hA₁ω ω (mem_filter.mp hω1).2 x hxC₁
      have hyX := hA₂ω ω (mem_filter.mp hω2).2 y hyC₂
      rcases mem_union.mp hxX with h | hximg
      · exact hxVM h
      rcases mem_union.mp hyX with h | hyimg
      · exact hyVM h
      obtain ⟨T₁, _, hT₁eq⟩ := mem_image.mp hximg
      obtain ⟨T₂, _, hT₂eq⟩ := mem_image.mp hyimg
      have hT₁ : T₁ = T := by
        by_contra hne
        exact Finset.disjoint_left.mp (hU_disj T₁.val T₁.property T.val T.property (Subtype.coe_ne_coe.mpr hne))
          (hT₁eq ▸ hpick_mem T₁ (ω T₁)) hxT
      have hT₂ : T₂ = T := by
        by_contra hne
        exact Finset.disjoint_left.mp (hU_disj T₂.val T₂.property T.val T.property (Subtype.coe_ne_coe.mpr hne))
          (hT₂eq ▸ hpick_mem T₂ (ω T₂)) hyT
      subst hT₁; subst hT₂
      exact hxy_ne (hT₁eq.symm.trans hT₂eq)
    have hsub : E₁ ∪ E₂ ⊆ univ.filter (fun ω : ↥U → Fin 3 => hit ω) := by
      intro ω hω
      rcases mem_union.mp hω with hω1 | hω2
      · refine mem_filter.mpr ⟨mem_univ _, ?_, ?_, ?_⟩
        · rcases h11 with h | h <;> [exact Or.inl (hA₁ω ω (mem_filter.mp hω1).2 _ h);
            exact Or.inr (hA₁ω ω (mem_filter.mp hω1).2 _ h)]
        · rcases h12 with h | h <;> [exact Or.inl (hA₁ω ω (mem_filter.mp hω1).2 _ h);
            exact Or.inr (hA₁ω ω (mem_filter.mp hω1).2 _ h)]
        · rcases h13 with h | h <;> [exact Or.inl (hA₁ω ω (mem_filter.mp hω1).2 _ h);
            exact Or.inr (hA₁ω ω (mem_filter.mp hω1).2 _ h)]
      · refine mem_filter.mpr ⟨mem_univ _, ?_, ?_, ?_⟩
        · rcases h21 with h | h <;> [exact Or.inl (hA₂ω ω (mem_filter.mp hω2).2 _ h);
            exact Or.inr (hA₂ω ω (mem_filter.mp hω2).2 _ h)]
        · rcases h22 with h | h <;> [exact Or.inl (hA₂ω ω (mem_filter.mp hω2).2 _ h);
            exact Or.inr (hA₂ω ω (mem_filter.mp hω2).2 _ h)]
        · rcases h23 with h | h <;> [exact Or.inl (hA₂ω ω (mem_filter.mp hω2).2 _ h);
            exact Or.inr (hA₂ω ω (mem_filter.mp hω2).2 _ h)]
    have h1 := card_filter_eq_on A₁ g₁
    have h2 := card_filter_eq_on A₂ g₂
    rw [hcard_U] at h1 h2
    have hle := Finset.card_le_card hsub
    rw [card_union_of_disjoint hdisjE] at hle
    have hp1 : 3 ^ A₁.card ≤ 27 := le_trans (Nat.pow_le_pow_right (by omega) (show A₁.card ≤ 3 by omega)) (by norm_num)
    have hp2 : 3 ^ A₂.card ≤ 27 := le_trans (Nat.pow_le_pow_right (by omega) (show A₂.card ≤ 3 by omega)) (by norm_num)
    nlinarith
  -- Helper to pick a non-conflicting pair from two edges {x1,y1} and {x2,y2}
  have hpick_pair : ∀ (x₁ y₁ x₂ y₂ : Fin n),
      G.Adj v x₁ → G.Adj v y₁ → G.Adj v x₂ → G.Adj v y₂ → x₂ ≠ y₂ →
      ∃ z₁ ∈ ({x₁, y₁} : Finset (Fin n)), ∃ z₂ ∈ ({x₂, y₂} : Finset (Fin n)), ¬ conf z₁ z₂ := by
    intro x₁ y₁ x₂ y₂ hvx₁ _ hvx₂ hvy₂ hne2
    by_cases hc : conf x₁ x₂
    · refine ⟨x₁, by simp, y₂, by simp, fun hc2 => hne2 (hconf_uniq x₁ x₂ y₂ hvx₁ hvx₂ hvy₂ hc hc2)⟩
    · exact ⟨x₁, by simp, x₂, by simp, hc⟩
  -- Helper for Part (2) (inc0 = 1): given one fixed vertex w (outside U0) and two remaining pairs (p,q) and (r,s) (all outside U0)
  have hinc1_aux : ∀ (w p q r s : Fin n),
      G.Adj v w → G.Adj v p → G.Adj v q → G.Adj p q →
      G.Adj v r → G.Adj v s → G.Adj r s →
      ∃ C : Finset (Fin n), C ⊆ ({w, p, q, r, s} : Finset (Fin n)) ∧ C.card ≤ 3 ∧
        w ∈ C ∧ (p ∈ C ∨ q ∈ C) ∧ (r ∈ C ∨ s ∈ C) ∧ ∀ x ∈ C, ∀ y ∈ C, ¬ conf x y := by
    intro w p q r s hvw hvp hvq hpq hvr hvs hrs
    -- First check if {p,q} and {r,s} share a vertex!
    have hshare : ∀ (u x y : Fin n), G.Adj v u → G.Adj v x → G.Adj v y → G.Adj u x → G.Adj u y →
        ∃ C : Finset (Fin n), C ⊆ ({w, u, x, y} : Finset (Fin n)) ∧ C.card ≤ 3 ∧
          w ∈ C ∧ (u ∈ C ∨ x ∈ C) ∧ (u ∈ C ∨ y ∈ C) ∧ ∀ a ∈ C, ∀ b ∈ C, ¬ conf a b := by
      intro u x y hvu hvx hvy hux huy
      by_cases hwu : conf w u
      · -- w conflicts with u, so w cannot conflict with x or y! And x, y cannot conflict (else K4 on {v,u,x,y})!
        have hwx : ¬ conf w x := fun h => hux.ne (hconf_uniq w u x hvw hvu hvx hwu h)
        have hwy : ¬ conf w y := fun h => huy.ne (hconf_uniq w u y hvw hvu hvy hwu h)
        have hxy : ¬ conf x y := fun ⟨hne, T, hxT, hyT⟩ =>
          hnoK4 u x y hvu hvx hvy hux huy (hT_adj T x y hxT hyT hne)
        refine ⟨{w, x, y}, by intro a ha; simp only [mem_insert, mem_singleton] at ha ⊢; rcases ha with rfl | rfl | rfl | rfl | rfl <;> simp,
          le_trans (card_insert_le _ _) (Nat.succ_le_succ (card_le_two)),
          by simp, Or.inr (by simp), Or.inr (by simp), ?_⟩
        intro a ha b hb
        simp only [mem_insert, mem_singleton] at ha hb
        rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
        all_goals first | exact fun h => h.1 rfl | exact hwx | exact hwy | exact hxy | exact fun h => hwx (hconf_sym _ _ h) | exact fun h => hwy (hconf_sym _ _ h) | exact fun h => hxy (hconf_sym _ _ h)
      · refine ⟨{w, u}, by intro a ha; simp only [mem_insert, mem_singleton] at ha ⊢; rcases ha with rfl | rfl | rfl | rfl | rfl <;> simp,
          le_trans card_le_two (by omega), by simp, Or.inl (by simp), Or.inl (by simp), ?_⟩
        intro a ha b hb
        simp only [mem_insert, mem_singleton] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        all_goals first | exact fun h => h.1 rfl | exact hwu | exact fun h => hwu (hconf_sym _ _ h)
    by_cases hpr : p = r
    · subst hpr; obtain ⟨C, hCsub, hC3, hwC, h1C, h2C, hnoC⟩ := hshare p q s hvp hvq hvs hpq hrs
      exact ⟨C, Subset.trans hCsub (by intro a ha; simp only [mem_insert, mem_singleton] at ha ⊢; rcases ha with rfl | rfl | rfl | rfl | rfl <;> simp), hC3, hwC, h1C, h2C, hnoC⟩
    by_cases hps : p = s
    · subst hps; obtain ⟨C, hCsub, hC3, hwC, h1C, h2C, hnoC⟩ := hshare p q r hvp hvq hvr hpq hrs.symm
      exact ⟨C, Subset.trans hCsub (by intro a ha; simp only [mem_insert, mem_singleton] at ha ⊢; rcases ha with rfl | rfl | rfl | rfl | rfl <;> simp), hC3, hwC, h1C, h2C.symm, hnoC⟩
    by_cases hqr : q = r
    · subst hqr; obtain ⟨C, hCsub, hC3, hwC, h1C, h2C, hnoC⟩ := hshare q p s hvq hvp hvs hpq.symm hrs
      exact ⟨C, Subset.trans hCsub (by intro a ha; simp only [mem_insert, mem_singleton] at ha ⊢; rcases ha with rfl | rfl | rfl | rfl | rfl <;> simp), hC3, hwC, h1C.symm, h2C, hnoC⟩
    by_cases hqs : q = s
    · subst hqs; obtain ⟨C, hCsub, hC3, hwC, h1C, h2C, hnoC⟩ := hshare q p r hvq hvp hvr hpq.symm hrs.symm
      exact ⟨C, Subset.trans hCsub (by intro a ha; simp only [mem_insert, mem_singleton] at ha ⊢; rcases ha with rfl | rfl | rfl | rfl | rfl <;> simp), hC3, hwC, h1C.symm, h2C.symm, hnoC⟩
    -- Now {p, q} and {r, s} are disjoint! w conflicts with at most 1 of {p, q, r, s}.
    have hdisj_case : ∀ (x₁ y₁ x₂ y₂ : Fin n),
        G.Adj v x₁ → G.Adj v y₁ → G.Adj v x₂ → G.Adj v y₂ → x₁ ≠ y₁ → x₂ ≠ y₂ →
        ¬ conf w x₁ → ¬ conf w y₁ → ¬ conf w x₂ →
        ∃ C : Finset (Fin n), C ⊆ ({w, x₁, y₁, x₂, y₂} : Finset (Fin n)) ∧ C.card ≤ 3 ∧
          w ∈ C ∧ (x₁ ∈ C ∨ y₁ ∈ C) ∧ (x₂ ∈ C ∨ y₂ ∈ C) ∧ ∀ a ∈ C, ∀ b ∈ C, ¬ conf a b := by
      intro x₁ y₁ x₂ y₂ hvx₁ hvy₁ hvx₂ _ hne1 _ hwx₁ hwy₁ hwx₂
      by_cases hc : conf x₂ x₁
      · have hcy₁ : ¬ conf x₂ y₁ := fun h => hne1 (hconf_uniq x₂ x₁ y₁ hvx₂ hvx₁ hvy₁ hc h)
        refine ⟨{w, y₁, x₂}, by intro a ha; simp only [mem_insert, mem_singleton] at ha ⊢; rcases ha with rfl | rfl | rfl | rfl | rfl <;> simp,
          le_trans (card_insert_le _ _) (Nat.succ_le_succ card_le_two),
          by simp, Or.inr (by simp), Or.inl (by simp), ?_⟩
        intro a ha b hb; simp only [mem_insert, mem_singleton] at ha hb
        rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
        all_goals first | exact fun h => h.1 rfl | exact hwy₁ | exact hwx₂ | exact hcy₁ | exact fun h => hwy₁ (hconf_sym _ _ h) | exact fun h => hwx₂ (hconf_sym _ _ h) | exact fun h => hcy₁ (hconf_sym _ _ h)
      · refine ⟨{w, x₁, x₂}, by intro a ha; simp only [mem_insert, mem_singleton] at ha ⊢; rcases ha with rfl | rfl | rfl | rfl | rfl <;> simp,
          le_trans (card_insert_le _ _) (Nat.succ_le_succ card_le_two),
          by simp, Or.inl (by simp), Or.inl (by simp), ?_⟩
        intro a ha b hb; simp only [mem_insert, mem_singleton] at ha hb
        rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
        all_goals first | exact fun h => h.1 rfl | exact hwx₁ | exact hwx₂ | exact hc | exact fun h => hwx₁ (hconf_sym _ _ h) | exact fun h => hwx₂ (hconf_sym _ _ h) | exact fun h => hc (hconf_sym _ _ h)
    by_cases hwp : conf w p
    · have hwq : ¬ conf w q := fun h => hpq.ne (hconf_uniq w p q hvw hvp hvq hwp h)
      have hwr : ¬ conf w r := fun h => hpr (hconf_uniq w p r hvw hvp hvr hwp h)
      have hws : ¬ conf w s := fun h => hps (hconf_uniq w p s hvw hvp hvs hwp h)
      obtain ⟨C, hCsub, hC3, hwC, h1C, h2C, hnoC⟩ := hdisj_case r s q p hvr hvs hvq hvp hrs.ne hpq.ne.symm hwr hws hwq
      exact ⟨C, Subset.trans hCsub (by intro a ha; simp only [mem_insert, mem_singleton] at ha ⊢; rcases ha with rfl | rfl | rfl | rfl | rfl <;> simp), hC3, hwC, h2C.symm, h1C, hnoC⟩
    by_cases hwq : conf w q
    · have hwr : ¬ conf w r := fun h => hqr (hconf_uniq w q r hvw hvq hvr hwq h)
      have hws : ¬ conf w s := fun h => hqs (hconf_uniq w q s hvw hvq hvs hwq h)
      obtain ⟨C, hCsub, hC3, hwC, h1C, h2C, hnoC⟩ := hdisj_case r s p q hvr hvs hvp hvq hrs.ne hpq.ne hwr hws hwp
      exact ⟨C, Subset.trans hCsub (by intro a ha; simp only [mem_insert, mem_singleton] at ha ⊢; rcases ha with rfl | rfl | rfl | rfl | rfl <;> simp), hC3, hwC, h2C, h1C, hnoC⟩
    by_cases hwr : conf w r
    · have hws : ¬ conf w s := fun h => hrs.ne (hconf_uniq w r s hvw hvr hvs hwr h)
      obtain ⟨C, hCsub, hC3, hwC, h1C, h2C, hnoC⟩ := hdisj_case p q s r hvp hvq hvs hvr hpq.ne hrs.ne.symm hwp hwq hws
      exact ⟨C, Subset.trans hCsub (by intro a ha; simp only [mem_insert, mem_singleton] at ha ⊢; rcases ha with rfl | rfl | rfl | rfl | rfl <;> simp), hC3, hwC, h1C, h2C.symm, hnoC⟩
    · exact hdisj_case p q r s hvp hvq hvr hvs hpq.ne hrs.ne hwp hwq hwr
  constructor
  · -- Part 1: inc0 = 0
    intro hinc0
    have hnotU0 : ∀ x ∈ ({a₁, b₁, a₂, b₂, a₃, b₃} : Finset (Fin n)), x ∉ U0 := by
      intro x hx
      dsimp only [inc0] at hinc0
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> (split_ifs at hinc0 <;> omega)
    -- Case A: any two of the 3 pairs share a vertex -> valid hitting set of size <= 2!
    have hshare_inc0 : ∀ (u x y p q : Fin n),
        ({u, x, y, p, q} : Finset (Fin n)) ⊆ {a₁, b₁, a₂, b₂, a₃, b₃} →
        G.Adj v u → G.Adj v p → G.Adj v q → p ≠ q →
        (∀ C : Finset (Fin n), u ∈ C → (p ∈ C ∨ q ∈ C) →
          (a₁ ∈ C ∨ b₁ ∈ C) ∧ (a₂ ∈ C ∨ b₂ ∈ C) ∧ (a₃ ∈ C ∨ b₃ ∈ C)) →
        2 * 3 ^ U.card ≤ 27 * (univ.filter (fun ω : ↥U → Fin 3 => hit ω)).card := by
      intro u x y p q hsub hvu hvp hvq hpq hhits
      by_cases hup : conf u p
      · have huq : ¬ conf u q := fun h => hpq (hconf_uniq u p q hvu hvp hvq hup h)
        have hh := hhits {u, q} (by simp) (Or.inr (by simp))
        refine h2_of_small {u, q} (Or.inl card_le_two) ?_ ?_ hh.1 hh.2.1 hh.2.2
        · intro z hz; have hz' : z ∈ ({a₁, b₁, a₂, b₂, a₃, b₃} : Finset (Fin n)) :=
            hsub (by simp only [mem_insert, mem_singleton] at hz ⊢; tauto)
          exact ⟨hz', hnotU0 z hz'⟩
        · intro z₁ hz₁ z₂ hz₂; simp only [mem_insert, mem_singleton] at hz₁ hz₂
          rcases hz₁ with rfl | rfl <;> rcases hz₂ with rfl | rfl
          all_goals first | exact fun h => h.1 rfl | exact huq | exact fun h => huq (hconf_sym _ _ h)
      · have hh := hhits {u, p} (by simp) (Or.inl (by simp))
        refine h2_of_small {u, p} (Or.inl card_le_two) ?_ ?_ hh.1 hh.2.1 hh.2.2
        · intro z hz; have hz' : z ∈ ({a₁, b₁, a₂, b₂, a₃, b₃} : Finset (Fin n)) :=
            hsub (by simp only [mem_insert, mem_singleton] at hz ⊢; tauto)
          exact ⟨hz', hnotU0 z hz'⟩
        · intro z₁ hz₁ z₂ hz₂; simp only [mem_insert, mem_singleton] at hz₁ hz₂
          rcases hz₁ with rfl | rfl <;> rcases hz₂ with rfl | rfl
          all_goals first | exact fun h => h.1 rfl | exact hup | exact fun h => hup (hconf_sym _ _ h)
    by_cases h12 : a₁ = a₂ ∨ a₁ = b₂ ∨ b₁ = a₂ ∨ b₁ = b₂
    · rcases h12 with rfl | rfl | rfl | rfl
      · exact hshare_inc0 a₁ b₁ b₂ a₃ b₃ (by intro z hz; simp only [mem_insert, mem_singleton] at hz ⊢; rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> simp) h1.1 h3.1 h3.2.1 h3.2.2.ne
          (fun C hu h3C => ⟨Or.inl hu, Or.inl hu, h3C⟩)
      · exact hshare_inc0 a₁ b₁ a₂ a₃ b₃ (by intro z hz; simp only [mem_insert, mem_singleton] at hz ⊢; rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> simp) h1.1 h3.1 h3.2.1 h3.2.2.ne
          (fun C hu h3C => ⟨Or.inl hu, Or.inr hu, h3C⟩)
      · exact hshare_inc0 b₁ a₁ b₂ a₃ b₃ (by intro z hz; simp only [mem_insert, mem_singleton] at hz ⊢; rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> simp) h1.2.1 h3.1 h3.2.1 h3.2.2.ne
          (fun C hu h3C => ⟨Or.inr hu, Or.inl hu, h3C⟩)
      · exact hshare_inc0 b₁ a₁ a₂ a₃ b₃ (by intro z hz; simp only [mem_insert, mem_singleton] at hz ⊢; rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> simp) h1.2.1 h3.1 h3.2.1 h3.2.2.ne
          (fun C hu h3C => ⟨Or.inr hu, Or.inr hu, h3C⟩)
    by_cases h13 : a₁ = a₃ ∨ a₁ = b₃ ∨ b₁ = a₃ ∨ b₁ = b₃
    · rcases h13 with rfl | rfl | rfl | rfl
      · exact hshare_inc0 a₁ b₁ b₃ a₂ b₂ (by intro z hz; simp only [mem_insert, mem_singleton] at hz ⊢; rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> simp) h1.1 h2.1 h2.2.1 h2.2.2.ne
          (fun C hu h2C => ⟨Or.inl hu, h2C, Or.inl hu⟩)
      · exact hshare_inc0 a₁ b₁ a₃ a₂ b₂ (by intro z hz; simp only [mem_insert, mem_singleton] at hz ⊢; rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> simp) h1.1 h2.1 h2.2.1 h2.2.2.ne
          (fun C hu h2C => ⟨Or.inl hu, h2C, Or.inr hu⟩)
      · exact hshare_inc0 b₁ a₁ b₃ a₂ b₂ (by intro z hz; simp only [mem_insert, mem_singleton] at hz ⊢; rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> simp) h1.2.1 h2.1 h2.2.1 h2.2.2.ne
          (fun C hu h2C => ⟨Or.inr hu, h2C, Or.inl hu⟩)
      · exact hshare_inc0 b₁ a₁ a₃ a₂ b₂ (by intro z hz; simp only [mem_insert, mem_singleton] at hz ⊢; rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> simp) h1.2.1 h2.1 h2.2.1 h2.2.2.ne
          (fun C hu h2C => ⟨Or.inr hu, h2C, Or.inr hu⟩)
    by_cases h23 : a₂ = a₃ ∨ a₂ = b₃ ∨ b₂ = a₃ ∨ b₂ = b₃
    · rcases h23 with rfl | rfl | rfl | rfl
      · exact hshare_inc0 a₂ b₂ b₃ a₁ b₁ (by intro z hz; simp only [mem_insert, mem_singleton] at hz ⊢; rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> simp) h2.1 h1.1 h1.2.1 h1.2.2.ne
          (fun C hu h1C => ⟨h1C, Or.inl hu, Or.inl hu⟩)
      · exact hshare_inc0 a₂ b₂ a₃ a₁ b₁ (by intro z hz; simp only [mem_insert, mem_singleton] at hz ⊢; rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> simp) h2.1 h1.1 h1.2.1 h1.2.2.ne
          (fun C hu h1C => ⟨h1C, Or.inl hu, Or.inr hu⟩)
      · exact hshare_inc0 b₂ a₂ b₃ a₁ b₁ (by intro z hz; simp only [mem_insert, mem_singleton] at hz ⊢; rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> simp) h2.2.1 h1.1 h1.2.1 h1.2.2.ne
          (fun C hu h1C => ⟨h1C, Or.inr hu, Or.inl hu⟩)
      · exact hshare_inc0 b₂ a₂ a₃ a₁ b₁ (by intro z hz; simp only [mem_insert, mem_singleton] at hz ⊢; rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> simp) h2.2.1 h1.1 h1.2.1 h1.2.2.ne
          (fun C hu h1C => ⟨h1C, Or.inr hu, Or.inr hu⟩)
    -- Case B: all 6 vertices are distinct! Check if any of them is in VM!
    by_cases hVM : ∃ x ∈ ({a₁, b₁, a₂, b₂, a₃, b₃} : Finset (Fin n)), x ∈ VM
    · obtain ⟨x, hx6, hxVM⟩ := hVM
      have hVM_aux : ∀ (w p q r s : Fin n), w ∈ VM →
          ({w, p, q, r, s} : Finset (Fin n)) ⊆ {a₁, b₁, a₂, b₂, a₃, b₃} →
          G.Adj v w → G.Adj v p → G.Adj v q → G.Adj p q →
          G.Adj v r → G.Adj v s → G.Adj r s →
          (∀ C : Finset (Fin n), w ∈ C → (p ∈ C ∨ q ∈ C) → (r ∈ C ∨ s ∈ C) →
            (a₁ ∈ C ∨ b₁ ∈ C) ∧ (a₂ ∈ C ∨ b₂ ∈ C) ∧ (a₃ ∈ C ∨ b₃ ∈ C)) →
          2 * 3 ^ U.card ≤ 27 * (univ.filter (fun ω : ↥U → Fin 3 => hit ω)).card := by
        intro w p q r s hwVM hsub hvw hvp hvq hpq hvr hvs hrs hhits
        obtain ⟨C, hCsub, hC3, hwC, h1C, h2C, hnoC⟩ := hinc1_aux w p q r s hvw hvp hvq hpq hvr hvs hrs
        have hh := hhits C hwC h1C h2C
        refine h2_of_small C (Or.inr ⟨hC3, w, hwC, hwVM⟩) ?_ hnoC hh.1 hh.2.1 hh.2.2
        intro z hz; have hz' := hsub (hCsub hz); exact ⟨hz', hnotU0 z hz'⟩
      simp only [mem_insert, mem_singleton] at hx6
      rcases hx6 with hx | hx | hx | hx | hx | hx
      · rw [hx] at hxVM; exact hVM_aux a₁ a₂ b₂ a₃ b₃ hxVM (by intro z hz; simp only [mem_insert, mem_singleton] at hz ⊢; rcases hz with rfl | rfl | rfl | rfl | rfl <;> simp) h1.1 h2.1 h2.2.1 h2.2.2 h3.1 h3.2.1 h3.2.2
          (fun C hw h2C h3C => ⟨Or.inl hw, h2C, h3C⟩)
      · rw [hx] at hxVM; exact hVM_aux b₁ a₂ b₂ a₃ b₃ hxVM (by intro z hz; simp only [mem_insert, mem_singleton] at hz ⊢; rcases hz with rfl | rfl | rfl | rfl | rfl <;> simp) h1.2.1 h2.1 h2.2.1 h2.2.2 h3.1 h3.2.1 h3.2.2
          (fun C hw h2C h3C => ⟨Or.inr hw, h2C, h3C⟩)
      · rw [hx] at hxVM; exact hVM_aux a₂ a₁ b₁ a₃ b₃ hxVM (by intro z hz; simp only [mem_insert, mem_singleton] at hz ⊢; rcases hz with rfl | rfl | rfl | rfl | rfl <;> simp) h2.1 h1.1 h1.2.1 h1.2.2 h3.1 h3.2.1 h3.2.2
          (fun C hw h1C h3C => ⟨h1C, Or.inl hw, h3C⟩)
      · rw [hx] at hxVM; exact hVM_aux b₂ a₁ b₁ a₃ b₃ hxVM (by intro z hz; simp only [mem_insert, mem_singleton] at hz ⊢; rcases hz with rfl | rfl | rfl | rfl | rfl <;> simp) h2.2.1 h1.1 h1.2.1 h1.2.2 h3.1 h3.2.1 h3.2.2
          (fun C hw h1C h3C => ⟨h1C, Or.inr hw, h3C⟩)
      · rw [hx] at hxVM; exact hVM_aux a₃ a₁ b₁ a₂ b₂ hxVM (by intro z hz; simp only [mem_insert, mem_singleton] at hz ⊢; rcases hz with rfl | rfl | rfl | rfl | rfl <;> simp) h3.1 h1.1 h1.2.1 h1.2.2 h2.1 h2.2.1 h2.2.2
          (fun C hw h1C h2C => ⟨h1C, h2C, Or.inl hw⟩)
      · rw [hx] at hxVM; exact hVM_aux b₃ a₁ b₁ a₂ b₂ hxVM (by intro z hz; simp only [mem_insert, mem_singleton] at hz ⊢; rcases hz with rfl | rfl | rfl | rfl | rfl <;> simp) h3.2.1 h1.1 h1.2.1 h1.2.2 h2.1 h2.2.1 h2.2.2
          (fun C hw h1C h2C => ⟨h1C, h2C, Or.inr hw⟩)
    -- Case C: all 6 vertices are distinct and ALL are in ⋃ U (none in VM or U0)!
    push Not at hVM
    have hpair_same : ∀ (x₁ y₁ x₂ y₂ x₃ y₃ : Fin n),
        ({x₁, y₁, x₂, y₂, x₃, y₃} : Finset (Fin n)) ⊆ {a₁, b₁, a₂, b₂, a₃, b₃} →
        G.Adj v x₁ → G.Adj v y₁ → G.Adj v x₂ → G.Adj v y₂ → G.Adj v x₃ → G.Adj v y₃ →
        x₂ ≠ y₂ → x₃ ≠ y₃ →
        x₁ ≠ x₂ → x₁ ≠ y₂ → x₁ ≠ x₃ → x₁ ≠ y₃ →
        y₁ ≠ x₂ → y₁ ≠ y₂ → y₁ ≠ x₃ → y₁ ≠ y₃ →
        conf x₁ y₁ →
        (∀ C : Finset (Fin n), (x₁ ∈ C ∨ y₁ ∈ C) → (x₂ ∈ C ∨ y₂ ∈ C) → (x₃ ∈ C ∨ y₃ ∈ C) →
          (a₁ ∈ C ∨ b₁ ∈ C) ∧ (a₂ ∈ C ∨ b₂ ∈ C) ∧ (a₃ ∈ C ∨ b₃ ∈ C)) →
        2 * 3 ^ U.card ≤ 27 * (univ.filter (fun ω : ↥U → Fin 3 => hit ω)).card := by
      intro x₁ y₁ x₂ y₂ x₃ y₃ hsub hvx₁ hvy₁ hvx₂ hvy₂ hvx₃ hvy₃ hne2 hne3
        h1x2 h1y2 h1x3 h1y3 h2x2 h2y2 h2x3 h2y3 hconf1 hhits
      obtain ⟨z₂, hz₂, z₃, hz₃, hno23⟩ := hpick_pair x₂ y₂ x₃ y₃ hvx₂ hvy₂ hvx₃ hvy₃ hne3
      have hz₂_adj : G.Adj v z₂ := by simp at hz₂; rcases hz₂ with rfl | rfl <;> assumption
      have hz₃_adj : G.Adj v z₃ := by simp at hz₃; rcases hz₃ with rfl | rfl <;> assumption
      have hno_x₁ : ∀ z, G.Adj v z → z ≠ y₁ → ¬ conf x₁ z := fun z hvz hzy hc =>
        hzy (hconf_uniq x₁ y₁ z hvx₁ hvy₁ hvz hconf1 hc).symm
      have hno_y₁ : ∀ z, G.Adj v z → z ≠ x₁ → ¬ conf y₁ z := fun z hvz hzx hc =>
        hzx (hconf_uniq y₁ x₁ z hvy₁ hvx₁ hvz (hconf_sym _ _ hconf1) hc).symm
      have hz₂_ney₁ : z₂ ≠ y₁ := by simp at hz₂; rcases hz₂ with rfl | rfl <;> exact Ne.symm ‹_›
      have hz₃_ney₁ : z₃ ≠ y₁ := by simp at hz₃; rcases hz₃ with rfl | rfl <;> exact Ne.symm ‹_›
      have hz₂_nex₁ : z₂ ≠ x₁ := by simp at hz₂; rcases hz₂ with rfl | rfl <;> exact Ne.symm ‹_›
      have hz₃_nex₁ : z₃ ≠ x₁ := by simp at hz₃; rcases hz₃ with rfl | rfl <;> exact Ne.symm ‹_›
      have hh1 := hhits {x₁, z₂, z₃} (Or.inl (by simp))
        (by simp at hz₂; rcases hz₂ with rfl | rfl <;> simp)
        (by simp at hz₃; rcases hz₃ with rfl | rfl <;> simp)
      have hh2 := hhits {y₁, z₂, z₃} (Or.inr (by simp))
        (by simp at hz₂; rcases hz₂ with rfl | rfl <;> simp)
        (by simp at hz₃; rcases hz₃ with rfl | rfl <;> simp)
      refine h2_of_two {x₁, z₂, z₃} {y₁, z₂, z₃}
        (le_trans (card_insert_le _ _) (Nat.succ_le_succ card_le_two))
        (le_trans (card_insert_le _ _) (Nat.succ_le_succ card_le_two))
        ?_ ?_ ?_ ?_ hh1.1 hh1.2.1 hh1.2.2 hh2.1 hh2.2.1 hh2.2.2
        ⟨x₁, by simp, y₁, by simp, hVM x₁ (hsub (by simp)), hVM y₁ (hsub (by simp)), hconf1⟩
      · intro z hz; have hz' : z ∈ ({a₁, b₁, a₂, b₂, a₃, b₃} : Finset (Fin n)) :=
          hsub (by simp only [mem_insert, mem_singleton] at hz hz₂ hz₃ ⊢; rcases hz with rfl | rfl | rfl <;> (try rcases hz₂ with rfl | rfl) <;> (try rcases hz₃ with rfl | rfl) <;> simp)
        exact ⟨hz', hnotU0 z hz'⟩
      · intro z hz; have hz' : z ∈ ({a₁, b₁, a₂, b₂, a₃, b₃} : Finset (Fin n)) :=
          hsub (by simp only [mem_insert, mem_singleton] at hz hz₂ hz₃ ⊢; rcases hz with rfl | rfl | rfl <;> (try rcases hz₂ with rfl | rfl) <;> (try rcases hz₃ with rfl | rfl) <;> simp)
        exact ⟨hz', hnotU0 z hz'⟩
      · intro u hu w hw; simp only [mem_insert, mem_singleton] at hu hw
        rcases hu with hu | hu | hu <;> rcases hw with hw | hw | hw <;> rw [hu, hw]
        · exact fun h => h.1 rfl
        · exact hno_x₁ z₂ hz₂_adj hz₂_ney₁
        · exact hno_x₁ z₃ hz₃_adj hz₃_ney₁
        · exact fun h => hno_x₁ z₂ hz₂_adj hz₂_ney₁ (hconf_sym _ _ h)
        · exact fun h => h.1 rfl
        · exact hno23
        · exact fun h => hno_x₁ z₃ hz₃_adj hz₃_ney₁ (hconf_sym _ _ h)
        · exact fun h => hno23 (hconf_sym _ _ h)
        · exact fun h => h.1 rfl
      · intro u hu w hw; simp only [mem_insert, mem_singleton] at hu hw
        rcases hu with hu | hu | hu <;> rcases hw with hw | hw | hw <;> rw [hu, hw]
        · exact fun h => h.1 rfl
        · exact hno_y₁ z₂ hz₂_adj hz₂_nex₁
        · exact hno_y₁ z₃ hz₃_adj hz₃_nex₁
        · exact fun h => hno_y₁ z₂ hz₂_adj hz₂_nex₁ (hconf_sym _ _ h)
        · exact fun h => h.1 rfl
        · exact hno23
        · exact fun h => hno_y₁ z₃ hz₃_adj hz₃_nex₁ (hconf_sym _ _ h)
        · exact fun h => hno23 (hconf_sym _ _ h)
        · exact fun h => h.1 rfl
    -- Subcase C1: some pair has an internal conflict
    by_cases hc1 : conf a₁ b₁
    · exact hpair_same a₁ b₁ a₂ b₂ a₃ b₃ (Subset.refl _) h1.1 h1.2.1 h2.1 h2.2.1 h3.1 h3.2.1
        h2.2.2.ne h3.2.2.ne (fun h => h12 (Or.inl h)) (fun h => h12 (Or.inr (Or.inl h)))
        (fun h => h13 (Or.inl h)) (fun h => h13 (Or.inr (Or.inl h)))
        (fun h => h12 (Or.inr (Or.inr (Or.inl h)))) (fun h => h12 (Or.inr (Or.inr (Or.inr h))))
        (fun h => h13 (Or.inr (Or.inr (Or.inl h)))) (fun h => h13 (Or.inr (Or.inr (Or.inr h))))
        hc1 (fun _ x y z => ⟨x, y, z⟩)
    by_cases hc2 : conf a₂ b₂
    · exact hpair_same a₂ b₂ a₁ b₁ a₃ b₃ (by intro z hz; simp only [mem_insert, mem_singleton] at hz ⊢; rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> simp) h2.1 h2.2.1 h1.1 h1.2.1 h3.1 h3.2.1
        h1.2.2.ne h3.2.2.ne (fun h => h12 (Or.inl h.symm)) (fun h => h12 (Or.inr (Or.inr (Or.inl h.symm))))
        (fun h => h23 (Or.inl h)) (fun h => h23 (Or.inr (Or.inl h)))
        (fun h => h12 (Or.inr (Or.inl h.symm))) (fun h => h12 (Or.inr (Or.inr (Or.inr h.symm))))
        (fun h => h23 (Or.inr (Or.inr (Or.inl h)))) (fun h => h23 (Or.inr (Or.inr (Or.inr h))))
        hc2 (fun _ y x z => ⟨x, y, z⟩)
    by_cases hc3 : conf a₃ b₃
    · exact hpair_same a₃ b₃ a₁ b₁ a₂ b₂ (by intro z hz; simp only [mem_insert, mem_singleton] at hz ⊢; rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> simp) h3.1 h3.2.1 h1.1 h1.2.1 h2.1 h2.2.1
        h1.2.2.ne h2.2.2.ne (fun h => h13 (Or.inl h.symm)) (fun h => h13 (Or.inr (Or.inr (Or.inl h.symm))))
        (fun h => h23 (Or.inl h.symm)) (fun h => h23 (Or.inr (Or.inr (Or.inl h.symm))))
        (fun h => h13 (Or.inr (Or.inl h.symm))) (fun h => h13 (Or.inr (Or.inr (Or.inr h.symm))))
        (fun h => h23 (Or.inr (Or.inl h.symm))) (fun h => h23 (Or.inr (Or.inr (Or.inr h.symm))))
        hc3 (fun _ z x y => ⟨x, y, z⟩)
    -- Subcase C2: some cross-pair conflict exists!
    have hcross_aux : ∀ (x₁ y₁ x₂ y₂ x₃ y₃ : Fin n),
        ({x₁, y₁, x₂, y₂, x₃, y₃} : Finset (Fin n)) ⊆ {a₁, b₁, a₂, b₂, a₃, b₃} →
        G.Adj v x₁ → G.Adj v y₁ → G.Adj v x₂ → G.Adj v y₂ → G.Adj v x₃ → G.Adj v y₃ →
        x₁ ≠ y₁ → x₂ ≠ y₂ → x₃ ≠ y₃ →
        x₁ ≠ x₂ → x₁ ≠ y₂ → x₁ ≠ x₃ → x₁ ≠ y₃ →
        y₁ ≠ x₂ → y₁ ≠ y₂ → y₁ ≠ x₃ → y₁ ≠ y₃ →
        x₂ ≠ x₃ → x₂ ≠ y₃ → y₂ ≠ x₃ → y₂ ≠ y₃ →
        conf x₁ x₂ →
        (∀ C : Finset (Fin n), (x₁ ∈ C ∨ y₁ ∈ C) → (x₂ ∈ C ∨ y₂ ∈ C) → (x₃ ∈ C ∨ y₃ ∈ C) →
          (a₁ ∈ C ∨ b₁ ∈ C) ∧ (a₂ ∈ C ∨ b₂ ∈ C) ∧ (a₃ ∈ C ∨ b₃ ∈ C)) →
        2 * 3 ^ U.card ≤ 27 * (univ.filter (fun ω : ↥U → Fin 3 => hit ω)).card := by
      intro x₁ y₁ x₂ y₂ x₃ y₃ hsub hvx₁ hvy₁ hvx₂ hvy₂ hvx₃ hvy₃ hne1 hne2 hne3
        h1x2 h1y2 h1x3 h1y3 h2x2 h2y2 h2x3 h2y3 hx2x3 hx2y3 hy2x3 hy2y3 hc12 hhits
      have hno_x₁ : ∀ z, G.Adj v z → z ≠ x₂ → ¬ conf x₁ z := fun z hvz hzx hc =>
        hzx (hconf_uniq x₁ x₂ z hvx₁ hvx₂ hvz hc12 hc).symm
      have hno_x₂ : ∀ z, G.Adj v z → z ≠ x₁ → ¬ conf x₂ z := fun z hvz hzx hc =>
        hzx (hconf_uniq x₂ x₁ z hvx₂ hvx₁ hvz (hconf_sym _ _ hc12) hc).symm
      -- Pick z₃ ∈ {x₃, y₃} not conflicting with y₂, and w₃ ∈ {x₃, y₃} not conflicting with y₁!
      have hex_z₃ : ∃ z₃ ∈ ({x₃, y₃} : Finset (Fin n)), ¬ conf y₂ z₃ := by
        by_cases h : conf y₂ x₃
        · exact ⟨y₃, by simp, fun h2 => hne3 (hconf_uniq y₂ x₃ y₃ hvy₂ hvx₃ hvy₃ h h2)⟩
        · exact ⟨x₃, by simp, h⟩
      have hex_w₃ : ∃ w₃ ∈ ({x₃, y₃} : Finset (Fin n)), ¬ conf y₁ w₃ := by
        by_cases h : conf y₁ x₃
        · exact ⟨y₃, by simp, fun h2 => hne3 (hconf_uniq y₁ x₃ y₃ hvy₁ hvx₃ hvy₃ h h2)⟩
        · exact ⟨x₃, by simp, h⟩
      obtain ⟨z₃, hz₃, hnoy₂z₃⟩ := hex_z₃
      obtain ⟨w₃, hw₃, hnoy₁w₃⟩ := hex_w₃
      have hz₃_adj : G.Adj v z₃ := by simp at hz₃; rcases hz₃ with rfl | rfl <;> assumption
      have hw₃_adj : G.Adj v w₃ := by simp at hw₃; rcases hw₃ with rfl | rfl <;> assumption
      have hz₃_nex₂ : z₃ ≠ x₂ := by simp at hz₃; rcases hz₃ with rfl | rfl <;> exact Ne.symm ‹_›
      have hw₃_nex₁ : w₃ ≠ x₁ := by simp at hw₃; rcases hw₃ with rfl | rfl <;> exact Ne.symm ‹_›
      have hh1 := hhits {x₁, y₂, z₃} (Or.inl (by simp)) (Or.inr (by simp))
        (by simp at hz₃; rcases hz₃ with rfl | rfl <;> simp)
      have hh2 := hhits {y₁, x₂, w₃} (Or.inr (by simp)) (Or.inl (by simp))
        (by simp at hw₃; rcases hw₃ with rfl | rfl <;> simp)
      refine h2_of_two {x₁, y₂, z₃} {y₁, x₂, w₃}
        (le_trans (card_insert_le _ _) (Nat.succ_le_succ card_le_two))
        (le_trans (card_insert_le _ _) (Nat.succ_le_succ card_le_two))
        ?_ ?_ ?_ ?_ hh1.1 hh1.2.1 hh1.2.2 hh2.1 hh2.2.1 hh2.2.2
        ⟨x₁, by simp, x₂, by simp, hVM x₁ (hsub (by simp)), hVM x₂ (hsub (by simp)), hc12⟩
      · intro z hz; have hz' : z ∈ ({a₁, b₁, a₂, b₂, a₃, b₃} : Finset (Fin n)) :=
          hsub (by simp only [mem_insert, mem_singleton] at hz hz₃ ⊢; rcases hz with rfl | rfl | rfl <;> (try rcases hz₃ with rfl | rfl) <;> simp)
        exact ⟨hz', hnotU0 z hz'⟩
      · intro z hz; have hz' : z ∈ ({a₁, b₁, a₂, b₂, a₃, b₃} : Finset (Fin n)) :=
          hsub (by simp only [mem_insert, mem_singleton] at hz hw₃ ⊢; rcases hz with rfl | rfl | rfl <;> (try rcases hw₃ with rfl | rfl) <;> simp)
        exact ⟨hz', hnotU0 z hz'⟩
      · intro u hu w hw; simp only [mem_insert, mem_singleton] at hu hw
        rcases hu with hu | hu | hu <;> rcases hw with hw | hw | hw <;> rw [hu, hw]
        · exact fun h => h.1 rfl
        · exact hno_x₁ y₂ hvy₂ hne2.symm
        · exact hno_x₁ z₃ hz₃_adj hz₃_nex₂
        · exact fun h => hno_x₁ y₂ hvy₂ hne2.symm (hconf_sym _ _ h)
        · exact fun h => h.1 rfl
        · exact hnoy₂z₃
        · exact fun h => hno_x₁ z₃ hz₃_adj hz₃_nex₂ (hconf_sym _ _ h)
        · exact fun h => hnoy₂z₃ (hconf_sym _ _ h)
        · exact fun h => h.1 rfl
      · intro u hu w hw; simp only [mem_insert, mem_singleton] at hu hw
        rcases hu with hu | hu | hu <;> rcases hw with hw | hw | hw <;> rw [hu, hw]
        · exact fun h => h.1 rfl
        · exact fun h => hno_x₂ y₁ hvy₁ hne1.symm (hconf_sym _ _ h)
        · exact hnoy₁w₃
        · exact hno_x₂ y₁ hvy₁ hne1.symm
        · exact fun h => h.1 rfl
        · exact hno_x₂ w₃ hw₃_adj hw₃_nex₁
        · exact fun h => hnoy₁w₃ (hconf_sym _ _ h)
        · exact fun h => hno_x₂ w₃ hw₃_adj hw₃_nex₁ (hconf_sym _ _ h)
        · exact fun h => h.1 rfl
    by_cases hca1a2 : conf a₁ a₂
    · exact hcross_aux a₁ b₁ a₂ b₂ a₃ b₃ (Subset.refl _) h1.1 h1.2.1 h2.1 h2.2.1 h3.1 h3.2.1
        h1.2.2.ne h2.2.2.ne h3.2.2.ne
        (fun h => h12 (Or.inl h)) (fun h => h12 (Or.inr (Or.inl h)))
        (fun h => h13 (Or.inl h)) (fun h => h13 (Or.inr (Or.inl h)))
        (fun h => h12 (Or.inr (Or.inr (Or.inl h)))) (fun h => h12 (Or.inr (Or.inr (Or.inr h))))
        (fun h => h13 (Or.inr (Or.inr (Or.inl h)))) (fun h => h13 (Or.inr (Or.inr (Or.inr h))))
        (fun h => h23 (Or.inl h)) (fun h => h23 (Or.inr (Or.inl h)))
        (fun h => h23 (Or.inr (Or.inr (Or.inl h)))) (fun h => h23 (Or.inr (Or.inr (Or.inr h))))
        hca1a2 (fun _ x y z => ⟨x, y, z⟩)
    by_cases hca1b2 : conf a₁ b₂
    · exact hcross_aux a₁ b₁ b₂ a₂ a₃ b₃ (by intro z hz; simp only [mem_insert, mem_singleton] at hz ⊢; rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> simp) h1.1 h1.2.1 h2.2.1 h2.1 h3.1 h3.2.1
        h1.2.2.ne h2.2.2.ne.symm h3.2.2.ne
        (fun h => h12 (Or.inr (Or.inl h))) (fun h => h12 (Or.inl h))
        (fun h => h13 (Or.inl h)) (fun h => h13 (Or.inr (Or.inl h)))
        (fun h => h12 (Or.inr (Or.inr (Or.inr h)))) (fun h => h12 (Or.inr (Or.inr (Or.inl h))))
        (fun h => h13 (Or.inr (Or.inr (Or.inl h)))) (fun h => h13 (Or.inr (Or.inr (Or.inr h))))
        (fun h => h23 (Or.inr (Or.inr (Or.inl h)))) (fun h => h23 (Or.inr (Or.inr (Or.inr h))))
        (fun h => h23 (Or.inl h)) (fun h => h23 (Or.inr (Or.inl h)))
        hca1b2 (fun _ x y z => ⟨x, y.symm, z⟩)
    by_cases hcb1a2 : conf b₁ a₂
    · exact hcross_aux b₁ a₁ a₂ b₂ a₃ b₃ (by intro z hz; simp only [mem_insert, mem_singleton] at hz ⊢; rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> simp) h1.2.1 h1.1 h2.1 h2.2.1 h3.1 h3.2.1
        h1.2.2.ne.symm h2.2.2.ne h3.2.2.ne
        (fun h => h12 (Or.inr (Or.inr (Or.inl h)))) (fun h => h12 (Or.inr (Or.inr (Or.inr h))))
        (fun h => h13 (Or.inr (Or.inr (Or.inl h)))) (fun h => h13 (Or.inr (Or.inr (Or.inr h))))
        (fun h => h12 (Or.inl h)) (fun h => h12 (Or.inr (Or.inl h)))
        (fun h => h13 (Or.inl h)) (fun h => h13 (Or.inr (Or.inl h)))
        (fun h => h23 (Or.inl h)) (fun h => h23 (Or.inr (Or.inl h)))
        (fun h => h23 (Or.inr (Or.inr (Or.inl h)))) (fun h => h23 (Or.inr (Or.inr (Or.inr h))))
        hcb1a2 (fun _ x y z => ⟨x.symm, y, z⟩)
    by_cases hcb1b2 : conf b₁ b₂
    · exact hcross_aux b₁ a₁ b₂ a₂ a₃ b₃ (by intro z hz; simp only [mem_insert, mem_singleton] at hz ⊢; rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> simp) h1.2.1 h1.1 h2.2.1 h2.1 h3.1 h3.2.1
        h1.2.2.ne.symm h2.2.2.ne.symm h3.2.2.ne
        (fun h => h12 (Or.inr (Or.inr (Or.inr h)))) (fun h => h12 (Or.inr (Or.inr (Or.inl h))))
        (fun h => h13 (Or.inr (Or.inr (Or.inl h)))) (fun h => h13 (Or.inr (Or.inr (Or.inr h))))
        (fun h => h12 (Or.inr (Or.inl h))) (fun h => h12 (Or.inl h))
        (fun h => h13 (Or.inl h)) (fun h => h13 (Or.inr (Or.inl h)))
        (fun h => h23 (Or.inr (Or.inr (Or.inl h)))) (fun h => h23 (Or.inr (Or.inr (Or.inr h))))
        (fun h => h23 (Or.inl h)) (fun h => h23 (Or.inr (Or.inl h)))
        hcb1b2 (fun _ x y z => ⟨x.symm, y.symm, z⟩)
    -- Also check conflicts with a₃, b₃: actually we only need that T(a₁), T(b₁), T(a₂), T(b₂), T(a₃) are distinct!
    by_cases hca1a3 : conf a₁ a₃
    · exact hcross_aux a₁ b₁ a₃ b₃ a₂ b₂ (by intro z hz; simp only [mem_insert, mem_singleton] at hz ⊢; rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> simp) h1.1 h1.2.1 h3.1 h3.2.1 h2.1 h2.2.1
        h1.2.2.ne h3.2.2.ne h2.2.2.ne
        (fun h => h13 (Or.inl h)) (fun h => h13 (Or.inr (Or.inl h)))
        (fun h => h12 (Or.inl h)) (fun h => h12 (Or.inr (Or.inl h)))
        (fun h => h13 (Or.inr (Or.inr (Or.inl h)))) (fun h => h13 (Or.inr (Or.inr (Or.inr h))))
        (fun h => h12 (Or.inr (Or.inr (Or.inl h)))) (fun h => h12 (Or.inr (Or.inr (Or.inr h))))
        (fun h => h23 (Or.inl h.symm)) (fun h => h23 (Or.inr (Or.inr (Or.inl h.symm))))
        (fun h => h23 (Or.inr (Or.inl h.symm))) (fun h => h23 (Or.inr (Or.inr (Or.inr h.symm))))
        hca1a3 (fun _ x z y => ⟨x, y, z⟩)
    by_cases hcb1a3 : conf b₁ a₃
    · exact hcross_aux b₁ a₁ a₃ b₃ a₂ b₂ (by intro z hz; simp only [mem_insert, mem_singleton] at hz ⊢; rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> simp) h1.2.1 h1.1 h3.1 h3.2.1 h2.1 h2.2.1
        h1.2.2.ne.symm h3.2.2.ne h2.2.2.ne
        (fun h => h13 (Or.inr (Or.inr (Or.inl h)))) (fun h => h13 (Or.inr (Or.inr (Or.inr h))))
        (fun h => h12 (Or.inr (Or.inr (Or.inl h)))) (fun h => h12 (Or.inr (Or.inr (Or.inr h))))
        (fun h => h13 (Or.inl h)) (fun h => h13 (Or.inr (Or.inl h)))
        (fun h => h12 (Or.inl h)) (fun h => h12 (Or.inr (Or.inl h)))
        (fun h => h23 (Or.inl h.symm)) (fun h => h23 (Or.inr (Or.inr (Or.inl h.symm))))
        (fun h => h23 (Or.inr (Or.inl h.symm))) (fun h => h23 (Or.inr (Or.inr (Or.inr h.symm))))
        hcb1a3 (fun _ x z y => ⟨x.symm, y, z⟩)
    by_cases hca2a3 : conf a₂ a₃
    · exact hcross_aux a₂ b₂ a₃ b₃ a₁ b₁ (by intro z hz; simp only [mem_insert, mem_singleton] at hz ⊢; rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> simp) h2.1 h2.2.1 h3.1 h3.2.1 h1.1 h1.2.1
        h2.2.2.ne h3.2.2.ne h1.2.2.ne
        (fun h => h23 (Or.inl h)) (fun h => h23 (Or.inr (Or.inl h)))
        (fun h => h12 (Or.inl h.symm)) (fun h => h12 (Or.inr (Or.inr (Or.inl h.symm))))
        (fun h => h23 (Or.inr (Or.inr (Or.inl h)))) (fun h => h23 (Or.inr (Or.inr (Or.inr h))))
        (fun h => h12 (Or.inr (Or.inl h.symm))) (fun h => h12 (Or.inr (Or.inr (Or.inr h.symm))))
        (fun h => h13 (Or.inl h.symm)) (fun h => h13 (Or.inr (Or.inr (Or.inl h.symm))))
        (fun h => h13 (Or.inr (Or.inl h.symm))) (fun h => h13 (Or.inr (Or.inr (Or.inr h.symm))))
        hca2a3 (fun _ y z x => ⟨x, y, z⟩)
    by_cases hcb2a3 : conf b₂ a₃
    · exact hcross_aux b₂ a₂ a₃ b₃ a₁ b₁ (by intro z hz; simp only [mem_insert, mem_singleton] at hz ⊢; rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> simp) h2.2.1 h2.1 h3.1 h3.2.1 h1.1 h1.2.1
        h2.2.2.ne.symm h3.2.2.ne h1.2.2.ne
        (fun h => h23 (Or.inr (Or.inr (Or.inl h)))) (fun h => h23 (Or.inr (Or.inr (Or.inr h))))
        (fun h => h12 (Or.inr (Or.inl h.symm))) (fun h => h12 (Or.inr (Or.inr (Or.inr h.symm))))
        (fun h => h23 (Or.inl h)) (fun h => h23 (Or.inr (Or.inl h)))
        (fun h => h12 (Or.inl h.symm)) (fun h => h12 (Or.inr (Or.inr (Or.inl h.symm))))
        (fun h => h13 (Or.inl h.symm)) (fun h => h13 (Or.inr (Or.inr (Or.inl h.symm))))
        (fun h => h13 (Or.inr (Or.inl h.symm))) (fun h => h13 (Or.inr (Or.inr (Or.inr h.symm))))
        hcb2a3 (fun _ y z x => ⟨x, y.symm, z⟩)
    -- Subcase C3: a₁, b₁, a₂, b₂, a₃ lie in 5 DISTINCT triangles of U!
    -- Count 3 disjoint events:
    --   E1: (a₁, a₂, a₃) -> 1/27 = 3/81
    --   E2: (¬a₁, b₁, a₂, a₃) -> 2/81
    --   E3: (a₁, ¬a₂, b₂, a₃) -> 2/81
    -- Total = 7/81 > 6/81 = 2/27!
    have hget : ∀ x ∈ ({a₁, b₁, a₂, b₂, a₃, b₃} : Finset (Fin n)), ∃ T : ↥U, ∃ i : Fin 3, pick T i = x := by
      intro x hx
      rcases hcov x hx with h | h | h
      · exact (hVM x hx h).elim
      · exact (hnotU0 x hx h).elim
      · exact h
    obtain ⟨Ta1, ia1, hpa1⟩ := hget a₁ (by simp)
    obtain ⟨Tb1, ib1, hpb1⟩ := hget b₁ (by simp)
    obtain ⟨Ta2, ia2, hpa2⟩ := hget a₂ (by simp)
    obtain ⟨Tb2, ib2, hpb2⟩ := hget b₂ (by simp)
    obtain ⟨Ta3, ia3, hpa3⟩ := hget a₃ (by simp)
    have hTne : ∀ (x y : Fin n) (Tx Ty : ↥U) (ix iy : Fin 3),
        pick Tx ix = x → pick Ty iy = y → x ≠ y → ¬ conf x y → Tx ≠ Ty := by
      intro x y Tx Ty ix iy hx hy hne hnc heq
      subst heq
      exact hnc ⟨hne, Tx, hx ▸ hpick_mem Tx ix, hy ▸ hpick_mem Tx iy⟩
    have h1_b1 : Ta1 ≠ Tb1 := hTne a₁ b₁ Ta1 Tb1 ia1 ib1 hpa1 hpb1 h1.2.2.ne hc1
    have h1_a2 : Ta1 ≠ Ta2 := hTne a₁ a₂ Ta1 Ta2 ia1 ia2 hpa1 hpa2 (fun h => h12 (Or.inl h)) hca1a2
    have h1_b2 : Ta1 ≠ Tb2 := hTne a₁ b₂ Ta1 Tb2 ia1 ib2 hpa1 hpb2 (fun h => h12 (Or.inr (Or.inl h))) hca1b2
    have h1_a3 : Ta1 ≠ Ta3 := hTne a₁ a₃ Ta1 Ta3 ia1 ia3 hpa1 hpa3 (fun h => h13 (Or.inl h)) hca1a3
    have hb1_a2 : Tb1 ≠ Ta2 := hTne b₁ a₂ Tb1 Ta2 ib1 ia2 hpb1 hpa2 (fun h => h12 (Or.inr (Or.inr (Or.inl h)))) hcb1a2
    have hb1_b2 : Tb1 ≠ Tb2 := hTne b₁ b₂ Tb1 Tb2 ib1 ib2 hpb1 hpb2 (fun h => h12 (Or.inr (Or.inr (Or.inr h)))) hcb1b2
    have hb1_a3 : Tb1 ≠ Ta3 := hTne b₁ a₃ Tb1 Ta3 ib1 ia3 hpb1 hpa3 (fun h => h13 (Or.inr (Or.inr (Or.inl h)))) hcb1a3
    have ha2_b2 : Ta2 ≠ Tb2 := hTne a₂ b₂ Ta2 Tb2 ia2 ib2 hpa2 hpb2 h2.2.2.ne hc2
    have ha2_a3 : Ta2 ≠ Ta3 := hTne a₂ a₃ Ta2 Ta3 ia2 ia3 hpa2 hpa3 (fun h => h23 (Or.inl h)) hca2a3
    have hb2_a3 : Tb2 ≠ Ta3 := hTne b₂ a₃ Tb2 Ta3 ib2 ia3 hpb2 hpa3 (fun h => h23 (Or.inr (Or.inr (Or.inl h)))) hcb2a3
    let g5 : ↥U → Fin 3 := fun T =>
      if T = Ta1 then ia1 else if T = Tb1 then ib1 else if T = Ta2 then ia2
      else if T = Tb2 then ib2 else ia3
    let A1 : Finset ↥U := {Ta1, Ta2, Ta3}
    let A2 : Finset ↥U := {Tb1, Ta2, Ta3}
    let A3 : Finset ↥U := {Ta1, Tb2, Ta3}
    let E1 := univ.filter (fun ω : ↥U → Fin 3 => ∀ T ∈ A1, ω T = g5 T)
    let E2 := univ.filter (fun ω : ↥U → Fin 3 => (∀ T ∈ A2, ω T = g5 T) ∧ ω Ta1 ≠ g5 Ta1)
    let E3 := univ.filter (fun ω : ↥U → Fin 3 => (∀ T ∈ A3, ω T = g5 T) ∧ ω Ta2 ≠ g5 Ta2)
    have hdisj12 : Disjoint E1 E2 := by
      rw [Finset.disjoint_left]; intro ω h1' h2'
      exact (mem_filter.mp h2').2.2 ((mem_filter.mp h1').2 Ta1 (by simp [A1]))
    have hdisj13 : Disjoint E1 E3 := by
      rw [Finset.disjoint_left]; intro ω h1' h3'
      exact (mem_filter.mp h3').2.2 ((mem_filter.mp h1').2 Ta2 (by simp [A1]))
    have hdisj23 : Disjoint E2 E3 := by
      rw [Finset.disjoint_left]; intro ω h2' h3'
      exact (mem_filter.mp h2').2.2 ((mem_filter.mp h3').2.1 Ta1 (by simp [A3]))
    have hmemX : ∀ (ω : ↥U → Fin 3) (T : ↥U) (i : Fin 3) (x : Fin n),
        pick T i = x → ω T = i → x ∈ X ω := fun ω T i x hp hω =>
      mem_union_right _ (mem_image.mpr ⟨T, mem_univ _, by rw [hω, hp]⟩)
    have hsub : E1 ∪ E2 ∪ E3 ⊆ univ.filter (fun ω : ↥U → Fin 3 => hit ω) := by
      intro ω hω
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      rcases mem_union.mp hω with h12' | h3'
      · rcases mem_union.mp h12' with h1' | h2'
        · have h := (mem_filter.mp h1').2
          have hwa1 : ω Ta1 = ia1 := by simpa [g5] using h Ta1 (by simp [A1])
          have hwa2 : ω Ta2 = ia2 := by simpa [g5, h1_a2.symm, hb1_a2.symm] using h Ta2 (by simp [A1])
          have hwa3 : ω Ta3 = ia3 := by simpa [g5, h1_a3.symm, hb1_a3.symm, ha2_a3.symm, hb2_a3.symm] using h Ta3 (by simp [A1])
          exact ⟨Or.inl (hmemX ω Ta1 ia1 a₁ hpa1 hwa1), Or.inl (hmemX ω Ta2 ia2 a₂ hpa2 hwa2),
            Or.inl (hmemX ω Ta3 ia3 a₃ hpa3 hwa3)⟩
        · have h := (mem_filter.mp h2').2.1
          have hwb1 : ω Tb1 = ib1 := by simpa [g5, h1_b1.symm] using h Tb1 (by simp [A2])
          have hwa2 : ω Ta2 = ia2 := by simpa [g5, h1_a2.symm, hb1_a2.symm] using h Ta2 (by simp [A2])
          have hwa3 : ω Ta3 = ia3 := by simpa [g5, h1_a3.symm, hb1_a3.symm, ha2_a3.symm, hb2_a3.symm] using h Ta3 (by simp [A2])
          exact ⟨Or.inr (hmemX ω Tb1 ib1 b₁ hpb1 hwb1), Or.inl (hmemX ω Ta2 ia2 a₂ hpa2 hwa2),
            Or.inl (hmemX ω Ta3 ia3 a₃ hpa3 hwa3)⟩
      · have h := (mem_filter.mp h3').2.1
        have hwa1 : ω Ta1 = ia1 := by simpa [g5] using h Ta1 (by simp [A3])
        have hwb2 : ω Tb2 = ib2 := by simpa [g5, h1_b2.symm, hb1_b2.symm, ha2_b2.symm] using h Tb2 (by simp [A3])
        have hwa3 : ω Ta3 = ia3 := by simpa [g5, h1_a3.symm, hb1_a3.symm, ha2_a3.symm, hb2_a3.symm] using h Ta3 (by simp [A3])
        exact ⟨Or.inl (hmemX ω Ta1 ia1 a₁ hpa1 hwa1), Or.inr (hmemX ω Tb2 ib2 b₂ hpb2 hwb2),
          Or.inl (hmemX ω Ta3 ia3 a₃ hpa3 hwa3)⟩
    have hcA1 : A1.card = 3 := by
      rw [card_insert_of_notMem (by simp [h1_a2, h1_a3]), card_insert_of_notMem (by simp [ha2_a3]), card_singleton]
    have hcA2 : A2.card = 3 := by
      rw [card_insert_of_notMem (by simp [hb1_a2, hb1_a3]), card_insert_of_notMem (by simp [ha2_a3]), card_singleton]
    have hcA3 : A3.card = 3 := by
      rw [card_insert_of_notMem (by simp [h1_b2, h1_a3]), card_insert_of_notMem (by simp [hb2_a3]), card_singleton]
    have hE1 : 27 * E1.card = 3 ^ U.card := by
      have h := card_filter_eq_on A1 g5
      rw [hcA1, hcard_U] at h; simpa [E1] using h
    have hE2 : 81 * E2.card = 2 * 3 ^ U.card := by
      have h := card_filter_eq_ne A2 Ta1 (by simp [A2, h1_b1, h1_a2, h1_a3]) g5
      rw [hcA2, hcard_U] at h; simpa [E2] using h
    have hE3 : 81 * E3.card = 2 * 3 ^ U.card := by
      have h := card_filter_eq_ne A3 Ta2 (by simp [A3, h1_a2.symm, ha2_b2, ha2_a3]) g5
      rw [hcA3, hcard_U] at h; simpa [E3] using h
    have hle := Finset.card_le_card hsub
    rw [card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisj13, hdisj23⟩),
        card_union_of_disjoint hdisj12] at hle
    omega
  · -- Part 2: inc0 = 1
    intro hinc1
    -- Identify which of the 6 slots is in U0, fix its partner w, and apply hinc1_aux!
    have hrun : ∀ (w p q r s : Fin n),
        ({w, p, q, r, s} : Finset (Fin n)) ⊆ {a₁, b₁, a₂, b₂, a₃, b₃} →
        w ∉ U0 → p ∉ U0 → q ∉ U0 → r ∉ U0 → s ∉ U0 →
        G.Adj v w → G.Adj v p → G.Adj v q → G.Adj p q →
        G.Adj v r → G.Adj v s → G.Adj r s →
        (∀ C : Finset (Fin n), w ∈ C → (p ∈ C ∨ q ∈ C) → (r ∈ C ∨ s ∈ C) →
          (a₁ ∈ C ∨ b₁ ∈ C) ∧ (a₂ ∈ C ∨ b₂ ∈ C) ∧ (a₃ ∈ C ∨ b₃ ∈ C)) →
        3 ^ U.card ≤ 27 * (univ.filter (fun ω : ↥U → Fin 3 => hit ω)).card := by
      intro w p q r s hsub hw0 hp0 hq0 hr0 hs0 hvw hvp hvq hpq hvr hvs hrs hhits
      obtain ⟨C, hCsub, hC3, hwC, h1C, h2C, hnoC⟩ := hinc1_aux w p q r s hvw hvp hvq hpq hvr hvs hrs
      have hh := hhits C hwC h1C h2C
      refine h1_of_valid C hC3 ?_ hnoC hh.1 hh.2.1 hh.2.2
      intro z hz
      have hz5 := hCsub hz
      refine ⟨hsub hz5, ?_⟩
      simp only [mem_insert, mem_singleton] at hz5
      rcases hz5 with rfl | rfl | rfl | rfl | rfl <;> assumption
    dsimp only [inc0] at hinc1
    by_cases ha1 : a₁ ∈ U0
    · simp only [ha1, ↓reduceIte] at hinc1
      have hb1 : b₁ ∉ U0 := by by_contra h; simp only [h, ↓reduceIte] at hinc1; split_ifs at hinc1 <;> omega
      have ha2 : a₂ ∉ U0 := by by_contra h; simp only [h, ↓reduceIte] at hinc1; split_ifs at hinc1 <;> omega
      have hb2 : b₂ ∉ U0 := by by_contra h; simp only [h, ↓reduceIte] at hinc1; split_ifs at hinc1 <;> omega
      have ha3 : a₃ ∉ U0 := by by_contra h; simp only [h, ↓reduceIte] at hinc1; split_ifs at hinc1 <;> omega
      have hb3 : b₃ ∉ U0 := by by_contra h; simp only [h, ↓reduceIte] at hinc1; split_ifs at hinc1 <;> omega
      exact hrun b₁ a₂ b₂ a₃ b₃ (by intro z hz; simp only [mem_insert, mem_singleton] at hz ⊢; rcases hz with rfl | rfl | rfl | rfl | rfl <;> simp) hb1 ha2 hb2 ha3 hb3
        h1.2.1 h2.1 h2.2.1 h2.2.2 h3.1 h3.2.1 h3.2.2 (fun C hw h2C h3C => ⟨Or.inr hw, h2C, h3C⟩)
    by_cases hb1 : b₁ ∈ U0
    · simp only [ha1, hb1, ↓reduceIte] at hinc1
      have ha2 : a₂ ∉ U0 := by by_contra h; simp only [h, ↓reduceIte] at hinc1; split_ifs at hinc1 <;> omega
      have hb2 : b₂ ∉ U0 := by by_contra h; simp only [h, ↓reduceIte] at hinc1; split_ifs at hinc1 <;> omega
      have ha3 : a₃ ∉ U0 := by by_contra h; simp only [h, ↓reduceIte] at hinc1; split_ifs at hinc1 <;> omega
      have hb3 : b₃ ∉ U0 := by by_contra h; simp only [h, ↓reduceIte] at hinc1; split_ifs at hinc1 <;> omega
      exact hrun a₁ a₂ b₂ a₃ b₃ (by intro z hz; simp only [mem_insert, mem_singleton] at hz ⊢; rcases hz with rfl | rfl | rfl | rfl | rfl <;> simp) ha1 ha2 hb2 ha3 hb3
        h1.1 h2.1 h2.2.1 h2.2.2 h3.1 h3.2.1 h3.2.2 (fun C hw h2C h3C => ⟨Or.inl hw, h2C, h3C⟩)
    by_cases ha2 : a₂ ∈ U0
    · simp only [ha1, hb1, ha2, ↓reduceIte] at hinc1
      have hb2 : b₂ ∉ U0 := by by_contra h; simp only [h, ↓reduceIte] at hinc1; split_ifs at hinc1 <;> omega
      have ha3 : a₃ ∉ U0 := by by_contra h; simp only [h, ↓reduceIte] at hinc1; split_ifs at hinc1 <;> omega
      have hb3 : b₃ ∉ U0 := by by_contra h; simp only [h, ↓reduceIte] at hinc1; split_ifs at hinc1 <;> omega
      exact hrun b₂ a₁ b₁ a₃ b₃ (by intro z hz; simp only [mem_insert, mem_singleton] at hz ⊢; rcases hz with rfl | rfl | rfl | rfl | rfl <;> simp) hb2 ha1 hb1 ha3 hb3
        h2.2.1 h1.1 h1.2.1 h1.2.2 h3.1 h3.2.1 h3.2.2 (fun C hw h1C h3C => ⟨h1C, Or.inr hw, h3C⟩)
    by_cases hb2 : b₂ ∈ U0
    · simp only [ha1, hb1, ha2, hb2, ↓reduceIte] at hinc1
      have ha3 : a₃ ∉ U0 := by by_contra h; simp only [h, ↓reduceIte] at hinc1; split_ifs at hinc1 <;> omega
      have hb3 : b₃ ∉ U0 := by by_contra h; simp only [h, ↓reduceIte] at hinc1; split_ifs at hinc1 <;> omega
      exact hrun a₂ a₁ b₁ a₃ b₃ (by intro z hz; simp only [mem_insert, mem_singleton] at hz ⊢; rcases hz with rfl | rfl | rfl | rfl | rfl <;> simp) ha2 ha1 hb1 ha3 hb3
        h2.1 h1.1 h1.2.1 h1.2.2 h3.1 h3.2.1 h3.2.2 (fun C hw h1C h3C => ⟨h1C, Or.inl hw, h3C⟩)
    by_cases ha3 : a₃ ∈ U0
    · simp only [ha1, hb1, ha2, hb2, ha3, ↓reduceIte] at hinc1
      have hb3 : b₃ ∉ U0 := by by_contra h; simp only [h, ↓reduceIte] at hinc1; omega
      exact hrun b₃ a₁ b₁ a₂ b₂ (by intro z hz; simp only [mem_insert, mem_singleton] at hz ⊢; rcases hz with rfl | rfl | rfl | rfl | rfl <;> simp) hb3 ha1 hb1 ha2 hb2
        h3.2.1 h1.1 h1.2.1 h1.2.2 h2.1 h2.2.1 h2.2.2 (fun C hw h1C h2C => ⟨h1C, h2C, Or.inr hw⟩)
    · have hb3 : b₃ ∈ U0 := by by_contra h; simp [ha1, hb1, ha2, hb2, ha3, h] at hinc1
      exact hrun a₃ a₁ b₁ a₂ b₂ (by intro z hz; simp only [mem_insert, mem_singleton] at hz ⊢; rcases hz with rfl | rfl | rfl | rfl | rfl <;> simp) ha3 ha1 hb1 ha2 hb2
        h3.1 h1.1 h1.2.1 h1.2.2 h2.1 h2.2.1 h2.2.2 (fun C hw h1C h2C => ⟨h1C, h2C, Or.inl hw⟩)

/- ## Part 4: Main Theorem 27 * tau_3(G) <= 7 * n + 6 * t(G) -/

set_option maxHeartbeats 1600000 in
private lemma transversal_27_7_6_hypergraph {n : ℕ} {G : SimpleGraph (Fin n)} (h4 : G.CliqueFree 4) :
    ∀ (V : Finset (Fin n)) (E : Finset (Finset (Fin n))),
      (∀ e ∈ E, e ∈ G.cliqueFinset 3 ∧ e ⊆ V) →
      ∃ X ⊆ V, (∀ e ∈ E, (e ∩ X).Nonempty) ∧ 27 * X.card ≤ 7 * V.card + 6 * E.card := by
  intro V E
  induction hsz : V.card + E.card using Nat.strong_induction_on generalizing V E with
  | h sz ih =>
    intro hE
    -- Step 1a: If any vertex v ∈ V has degree 0 in E, delete v and apply IH.
    by_cases hdeg0 : ∃ v ∈ V, (E.filter (fun e => v ∈ e)).card = 0
    · obtain ⟨v, hvV, hv0⟩ := hdeg0
      have hE' : ∀ e ∈ E, e ∈ G.cliqueFinset 3 ∧ e ⊆ V.erase v := by
        intro e he
        refine ⟨(hE e he).1, fun x hx => mem_erase.mpr ⟨?_, (hE e he).2 hx⟩⟩
        intro hxv; subst hxv
        have : 0 < (E.filter (fun e => x ∈ e)).card := Finset.card_pos.mpr ⟨e, mem_filter.mpr ⟨he, hx⟩⟩
        omega
      have hVpos : 1 ≤ V.card := Finset.card_pos.mpr ⟨v, hvV⟩
      have hsz' : (V.erase v).card + E.card < sz := by rw [card_erase_of_mem hvV]; omega
      obtain ⟨X, hXV, hXhit, hXcard⟩ := ih ((V.erase v).card + E.card) hsz' (V.erase v) E rfl hE'
      rw [card_erase_of_mem hvV] at hXcard
      exact ⟨X, Subset.trans hXV (erase_subset _ _), hXhit, by omega⟩
    -- Step 1b: If any vertex v ∈ V has degree >= 4 in E, put v in X and apply IH.
    by_cases hdeg4 : ∃ v ∈ V, 4 ≤ (E.filter (fun e => v ∈ e)).card
    · obtain ⟨v, hvV, hv4⟩ := hdeg4
      let E' := E.filter (fun e => v ∉ e)
      have hE' : ∀ e ∈ E', e ∈ G.cliqueFinset 3 ∧ e ⊆ V.erase v := by
        intro e he
        have heE := (mem_filter.mp he).1
        have hvnot := (mem_filter.mp he).2
        exact ⟨(hE e heE).1, fun x hx => mem_erase.mpr ⟨fun h => hvnot (h ▸ hx), (hE e heE).2 hx⟩⟩
      have hEsplit := Finset.card_filter_add_card_filter_not (s := E) (p := fun e => v ∈ e)
      change (E.filter (fun e => v ∈ e)).card + E'.card = E.card at hEsplit
      have hVpos : 1 ≤ V.card := Finset.card_pos.mpr ⟨v, hvV⟩
      have hsz' : (V.erase v).card + E'.card < sz := by rw [card_erase_of_mem hvV]; omega
      obtain ⟨X', hX'V, hX'hit, hX'card⟩ := ih ((V.erase v).card + E'.card) hsz' (V.erase v) E' rfl hE'
      rw [card_erase_of_mem hvV] at hX'card
      refine ⟨insert v X', insert_subset hvV (Subset.trans hX'V (erase_subset _ _)), ?_, ?_⟩
      · intro e he
        by_cases hve : v ∈ e
        · exact ⟨v, mem_inter.mpr ⟨hve, mem_insert_self _ _⟩⟩
        · obtain ⟨x, hx⟩ := hX'hit e (mem_filter.mpr ⟨he, hve⟩)
          exact ⟨x, mem_inter.mpr ⟨(mem_inter.mp hx).1, mem_insert_of_mem (mem_inter.mp hx).2⟩⟩
      · have hcard : (insert v X').card ≤ X'.card + 1 := card_insert_le _ _
        omega
    -- Now every vertex v ∈ V has 1 <= deg_E(v) <= 3!
    push Not at hdeg0 hdeg4
    have hdeg13 : ∀ v ∈ V, 1 ≤ (E.filter (fun e => v ∈ e)).card ∧ (E.filter (fun e => v ∈ e)).card ≤ 3 := by
      intro v hv; have h0 := hdeg0 v hv; have h4' := hdeg4 v hv; omega
    -- Step 2: Maximal independent set S ⊆ V3 (no two vertices of S share a hyperedge of E)
    let V3 := V.filter (fun v => (E.filter (fun e => v ∈ e)).card = 3)
    let isInd : Finset (Fin n) → Prop := fun S =>
      ∀ u ∈ S, ∀ v ∈ S, u ≠ v → ∀ e ∈ E, ¬ (u ∈ e ∧ v ∈ e)
    let indSets := @Finset.filter _ isInd (fun _ => Classical.dec _) V3.powerset
    have hmem_ind : ∀ T : Finset (Fin n), T ∈ indSets ↔ T ⊆ V3 ∧ isInd T := fun T => by
      dsimp only [indSets]; simp only [Finset.mem_filter, Finset.mem_powerset]
    have hind_ne : indSets.Nonempty := ⟨∅, (hmem_ind ∅).mpr ⟨empty_subset _, by simp [isInd]⟩⟩
    obtain ⟨S, hSmem, hSmax⟩ := Finset.exists_max_image indSets Finset.card hind_ne
    have hS_sub_V3 : S ⊆ V3 := ((hmem_ind S).mp hSmem).1
    have hS_sub_V : S ⊆ V := Subset.trans hS_sub_V3 (filter_subset _ _)
    have hS_ind : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → ∀ e ∈ E, ¬ (u ∈ e ∧ v ∈ e) := ((hmem_ind S).mp hSmem).2
    let E' := E.filter (fun e => Disjoint e S)
    let V' := (V \ S).filter (fun u => ∃ e ∈ E', u ∈ e)
    let Z := (V \ S) \ V'
    -- Exact cardinality identities for Step 2:
    have hE_part : E'.card + 3 * S.card = E.card := by
      have hcomp : E \ E' = S.biUnion (fun v => E.filter (fun e => v ∈ e)) := by
        ext e; simp only [E', mem_sdiff, mem_filter, mem_biUnion]
        constructor
        · rintro ⟨heE, hnot⟩
          have hnotd : ¬ Disjoint e S := fun hd => hnot ⟨heE, hd⟩
          rw [Finset.not_disjoint_iff] at hnotd
          obtain ⟨v, hve, hvS⟩ := hnotd
          exact ⟨v, hvS, heE, hve⟩
        · rintro ⟨v, hvS, heE, hve⟩
          refine ⟨heE, fun h => Finset.disjoint_left.mp h.2 hve hvS⟩
      have hdisjS : ∀ u ∈ S, ∀ v ∈ S, u ≠ v →
          Disjoint (E.filter (fun e => u ∈ e)) (E.filter (fun e => v ∈ e)) := by
        intro u hu v hv huv
        rw [Finset.disjoint_left]; intro e he1 he2
        exact hS_ind u hu v hv huv e (mem_filter.mp he1).1 ⟨(mem_filter.mp he1).2, (mem_filter.mp he2).2⟩
      have hEsdiff : (E \ E').card = 3 * S.card := by
        rw [hcomp, card_biUnion (fun u hu v hv huv => hdisjS u hu v hv huv)]
        calc ∑ v ∈ S, (E.filter (fun e => v ∈ e)).card
            = ∑ _v ∈ S, 3 := Finset.sum_congr rfl fun v hv => (mem_filter.mp (hS_sub_V3 hv)).2
          _ = 3 * S.card := by simp [mul_comm]
      have hsub : E' ⊆ E := filter_subset _ _
      have := card_sdiff_add_card_eq_card hsub
      omega
    have hV_part : V'.card + S.card + Z.card = V.card := by
      have h1 := card_sdiff_add_card_eq_card hS_sub_V
      have h2 := card_sdiff_add_card_eq_card (filter_subset (fun u => ∃ e ∈ E', u ∈ e) (V \ S))
      change Z.card + V'.card = (V \ S).card at h2
      omega
    -- Every u ∈ V' has 1 <= deg_{E'}(u) <= 2!
    have hdeg_H' : ∀ u ∈ V', 1 ≤ (E'.filter (fun e => u ∈ e)).card ∧ (E'.filter (fun e => u ∈ e)).card ≤ 2 := by
      intro u hu
      have huVS := (mem_filter.mp hu).1
      obtain ⟨e0, he0E', hue0⟩ := (mem_filter.mp hu).2
      have hpos : 1 ≤ (E'.filter (fun e => u ∈ e)).card :=
        Finset.card_pos.mpr ⟨e0, mem_filter.mpr ⟨he0E', hue0⟩⟩
      have hle3 : (E'.filter (fun e => u ∈ e)).card ≤ 3 :=
        le_trans (Finset.card_le_card (filter_subset_filter _ (filter_subset _ _)))
          (hdeg13 u (mem_sdiff.mp huVS).1).2
      refine ⟨hpos, ?_⟩
      by_contra hgt2
      have heq3 : (E'.filter (fun e => u ∈ e)).card = 3 := by omega
      have heqE : (E.filter (fun e => u ∈ e)).card = 3 := by
        have h1 : (E'.filter (fun e => u ∈ e)).card ≤ (E.filter (fun e => u ∈ e)).card :=
          Finset.card_le_card (filter_subset_filter (fun e => u ∈ e) (filter_subset (fun e => Disjoint e S) E))
        have h2 := (hdeg13 u (mem_sdiff.mp huVS).1).2
        omega
      have hfilt_eq : E'.filter (fun e => u ∈ e) = E.filter (fun e => u ∈ e) :=
        Finset.eq_of_subset_of_card_le (filter_subset_filter _ (filter_subset _ _)) (by omega)
      -- Then insert u S ∈ indSets, contradicting maximality of S!
      have huV3 : u ∈ V3 := mem_filter.mpr ⟨(mem_sdiff.mp huVS).1, heqE⟩
      have hunotS : u ∉ S := (mem_sdiff.mp huVS).2
      have hins_mem : insert u S ∈ indSets := by
        refine (hmem_ind (insert u S)).mpr ⟨insert_subset huV3 hS_sub_V3, ?_⟩
        intro a ha b hb hab e heE ⟨hae, hbe⟩
        rcases mem_insert.mp ha with rfl | haS <;> rcases mem_insert.mp hb with rfl | hbS
        · exact hab rfl
        · have heE' : e ∈ E' := (mem_filter.mp (hfilt_eq ▸ mem_filter.mpr ⟨heE, hae⟩)).1
          exact Finset.disjoint_left.mp (mem_filter.mp heE').2 hbe hbS
        · have heE' : e ∈ E' := (mem_filter.mp (hfilt_eq ▸ mem_filter.mpr ⟨heE, hbe⟩)).1
          exact Finset.disjoint_left.mp (mem_filter.mp heE').2 hae haS
        · exact hS_ind a haS b hbS hab e heE ⟨hae, hbe⟩
      have hle := hSmax (insert u S) hins_mem
      rw [card_insert_of_notMem hunotS] at hle
      omega
    -- Every e ∈ E' is a subset of V'
    have hE'_sub_V' : ∀ e ∈ E', e ⊆ V' := by
      intro e he x hx
      refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨(hE e (mem_filter.mp he).1).2 hx,
        fun hxS => Finset.disjoint_left.mp (mem_filter.mp he).2 hx hxS⟩, e, he, hx⟩
    -- Step 3: Dual subcubic multigraph G* = (H')* on Fin m'
    let m' := E'.card
    let eE : Fin m' ≃ ↥E' := (finCongr (Fintype.card_coe E').symm).trans (Fintype.equivFin ↥E').symm
    let tri : Fin m' → Finset (Fin n) := fun i => (eE i).val
    have htri_mem : ∀ i, tri i ∈ E' := fun i => (eE i).property
    have htri_inj : Function.Injective tri := fun i j h => eE.injective (Subtype.ext h)
    have htri_card : ∀ i, (tri i).card = 3 := fun i =>
      (SimpleGraph.mem_cliqueFinset_iff.mp (hE _ (mem_filter.mp (htri_mem i)).1).1).2
    have htri_adj : ∀ i x y, x ∈ tri i → y ∈ tri i → x ≠ y → G.Adj x y := fun i x y hx hy hne =>
      (SimpleGraph.mem_cliqueFinset_iff.mp (hE _ (mem_filter.mp (htri_mem i)).1).1).1 hx hy hne
    let V2 := V'.filter (fun u => (E'.filter (fun e => u ∈ e)).card = 2)
    let mult : Fin m' → Fin m' → ℕ := fun i j =>
      if i = j then 0 else ((tri i ∩ tri j) ∩ V2).card
    have hmult_zero : ∀ i, mult i i = 0 := fun i => by simp [mult]
    have hmult_sym : ∀ i j, mult i j = mult j i := by
      intro i j; dsimp only [mult]
      by_cases h : i = j
      · subst h; simp
      · have h' : j ≠ i := Ne.symm h
        simp only [h, h', ↓reduceIte, Finset.inter_comm (tri i) (tri j)]
    -- Each u ∈ V2 lies in EXACTLY 2 distinct indices i, j : Fin m'
    have hV2_two : ∀ u ∈ V2, (univ.filter (fun i : Fin m' => u ∈ tri i)).card = 2 := by
      intro u hu
      have h2 := (mem_filter.mp hu).2
      have hbij : (univ.filter (fun i : Fin m' => u ∈ tri i)).card = (E'.filter (fun e => u ∈ e)).card := by
        refine Finset.card_bij (fun i _ => tri i) ?_ ?_ ?_
        · intro i hi; exact mem_filter.mpr ⟨htri_mem i, (mem_filter.mp hi).2⟩
        · intro i _ j _ h; exact htri_inj h
        · intro e he
          exact ⟨eE.symm ⟨e, (mem_filter.mp he).1⟩,
            mem_filter.mpr ⟨mem_univ _, by simpa [tri] using (mem_filter.mp he).2⟩, by simp [tri]⟩
      omega
    -- Double-count sum_j mult i j = |(tri i) ∩ V2| <= 3
    have hmult_row : ∀ i : Fin m', ∑ j : Fin m', mult i j = (tri i ∩ V2).card := by
      intro i
      have h1 : ∑ j : Fin m', mult i j =
          ∑ j ∈ univ.erase i, ((tri i ∩ V2).filter (fun u => u ∈ tri j)).card := by
        rw [← Finset.sum_erase_add _ _ (mem_univ i), hmult_zero i, add_zero]
        apply Finset.sum_congr rfl; intro j hj
        have hne : i ≠ j := (mem_erase.mp hj).1.symm
        simp only [mult, hne, ↓reduceIte]
        congr 1; ext u; simp only [mem_inter, mem_filter]; tauto
      rw [h1]
      simp_rw [Finset.card_filter]
      rw [Finset.sum_comm]
      calc ∑ u ∈ tri i ∩ V2, ∑ j ∈ univ.erase i, (if u ∈ tri j then 1 else 0)
          = ∑ _u ∈ tri i ∩ V2, 1 := by
            apply Finset.sum_congr rfl; intro u hu
            have hui : u ∈ tri i := (mem_inter.mp hu).1
            have huV2 : u ∈ V2 := (mem_inter.mp hu).2
            rw [← Finset.card_filter]
            have hfilt : (univ.erase i).filter (fun j => u ∈ tri j) =
                (univ.filter (fun j => u ∈ tri j)).erase i := by
              ext j; simp only [mem_filter, mem_erase, mem_univ, true_and]; tauto
            have h2 := hV2_two u huV2
            rw [hfilt, card_erase_of_mem (s := univ.filter (fun j => u ∈ tri j)) (mem_filter.mpr ⟨mem_univ _, hui⟩)]
            omega
        _ = (tri i ∩ V2).card := by simp
    have hmult_deg : ∀ i : Fin m', ∑ j : Fin m', mult i j ≤ 3 := fun i => by
      rw [hmult_row i]
      exact le_trans (Finset.card_le_card inter_subset_left) (by rw [htri_card i])
    -- Total sum of mult = 2 * V2.card
    have hmult_tot : ∑ i : Fin m', ∑ j : Fin m', mult i j = 2 * V2.card := by
      simp_rw [hmult_row]
      have : ∀ i : Fin m', (tri i ∩ V2).card = ∑ u ∈ V2, if u ∈ tri i then 1 else 0 := by
        intro i; rw [← Finset.card_filter]; congr 1; ext u; simp [and_comm]
      simp_rw [this]
      rw [Finset.sum_comm]
      calc ∑ u ∈ V2, ∑ i : Fin m', (if u ∈ tri i then 1 else 0)
          = ∑ _u ∈ V2, 2 := by
            apply Finset.sum_congr rfl; intro u hu
            rw [← Finset.card_filter]; exact hV2_two u hu
        _ = 2 * V2.card := by simp [mul_comm]
    -- No C_3^+: mult i j + mult j k + mult i k <= 3 for distinct i, j, k!
    have hmult_noC3 : ∀ i j k : Fin m', i ≠ j → j ≠ k → i ≠ k →
        mult i j + mult j k + mult i k ≤ 3 := by
      intro i j k hij hjk hik
      have hle2 : ∀ p q : Fin m', p ≠ q → mult p q ≤ 2 := by
        intro p q hpq
        simp only [mult, hpq, ↓reduceIte]
        by_contra hgt2
        have h3 : 3 ≤ (tri p ∩ tri q).card := by
          have := Finset.card_le_card (inter_subset_left : tri p ∩ tri q ∩ V2 ⊆ tri p ∩ tri q); omega
        have heq1 : tri p ∩ tri q = tri p :=
          Finset.eq_of_subset_of_card_le inter_subset_left (by rw [htri_card p]; exact h3)
        have heq2 : tri p ∩ tri q = tri q :=
          Finset.eq_of_subset_of_card_le inter_subset_right (by rw [htri_card q]; exact h3)
        exact hpq (htri_inj (heq1.symm.trans heq2))
      -- Helper: if mult p q = 2, mult p r >= 1, mult q r >= 1 for distinct p, q, r -> K_4!
      have hno211 : ∀ p q r : Fin m', p ≠ q → q ≠ r → p ≠ r →
          mult p q = 2 → 1 ≤ mult p r → 1 ≤ mult q r → False := by
        intro p q r hpq hqr hpr hpq2 hpr1 hqr1
        simp only [mult, hpq, hqr, hpr, ↓reduceIte] at hpq2 hpr1 hqr1
        obtain ⟨a, b, hab, hab_eq⟩ := Finset.card_eq_two.mp hpq2
        have ha : a ∈ tri p ∩ tri q ∩ V2 := hab_eq ▸ by simp
        have hb : b ∈ tri p ∩ tri q ∩ V2 := hab_eq ▸ by simp
        -- Neither a nor b can be in tri r (since a, b ∈ V2 only belong to tri p and tri q!)
        have hnot_r : ∀ u, u ∈ tri p → u ∈ tri q → u ∈ V2 → u ∉ tri r := by
          intro u hup huq huV2 hur
          have hsub3 : ({p, q, r} : Finset (Fin m')) ⊆ univ.filter (fun t => u ∈ tri t) := by
            intro t ht; simp only [mem_insert, mem_singleton] at ht
            rcases ht with rfl | rfl | rfl <;> exact mem_filter.mpr ⟨mem_univ _, ‹_›⟩
          have hc3 : ({p, q, r} : Finset (Fin m')).card = 3 := by
            rw [card_insert_of_notMem (by simp [hpq, hpr]), card_insert_of_notMem (by simp [hqr]), card_singleton]
          have := Finset.card_le_card hsub3
          rw [hc3, hV2_two u huV2] at this
          omega
        have hanot : a ∉ tri r := hnot_r a (mem_inter.mp (mem_inter.mp ha).1).1 (mem_inter.mp (mem_inter.mp ha).1).2 (mem_inter.mp ha).2
        have hbnot : b ∉ tri r := hnot_r b (mem_inter.mp (mem_inter.mp hb).1).1 (mem_inter.mp (mem_inter.mp hb).1).2 (mem_inter.mp hb).2
        obtain ⟨c, hc⟩ := Finset.card_pos.mp (by omega : 0 < (tri p ∩ tri r ∩ V2).card)
        obtain ⟨d, hd⟩ := Finset.card_pos.mp (by omega : 0 < (tri q ∩ tri r ∩ V2).card)
        have hcp : c ∈ tri p := (mem_inter.mp (mem_inter.mp hc).1).1
        have hcr : c ∈ tri r := (mem_inter.mp (mem_inter.mp hc).1).2
        have hdq : d ∈ tri q := (mem_inter.mp (mem_inter.mp hd).1).1
        have hdr : d ∈ tri r := (mem_inter.mp (mem_inter.mp hd).1).2
        have hca : c ≠ a := fun h => hanot (h ▸ hcr)
        have hcb : c ≠ b := fun h => hbnot (h ▸ hcr)
        have hda : d ≠ a := fun h => hanot (h ▸ hdr)
        have hdb : d ≠ b := fun h => hbnot (h ▸ hdr)
        have hcd : c ≠ d := by
          intro h; subst h
          have hcV2 : c ∈ V2 := (mem_inter.mp hc).2
          exact hnot_r c hcp hdq hcV2 hcr
        have hcl4 : G.IsNClique 4 ({a, b, c, d} : Finset (Fin n)) := by
          refine ⟨?_, ?_⟩
          · intro x hx y hy hxy
            simp only [mem_coe, mem_insert, mem_singleton] at hx hy
            rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl
            · exact (hxy rfl).elim
            · exact htri_adj p _ _ (mem_inter.mp (mem_inter.mp ha).1).1 (mem_inter.mp (mem_inter.mp hb).1).1 hab
            · exact htri_adj p _ _ (mem_inter.mp (mem_inter.mp ha).1).1 hcp hca.symm
            · exact htri_adj q _ _ (mem_inter.mp (mem_inter.mp ha).1).2 hdq hda.symm
            · exact htri_adj p _ _ (mem_inter.mp (mem_inter.mp hb).1).1 (mem_inter.mp (mem_inter.mp ha).1).1 hab.symm
            · exact (hxy rfl).elim
            · exact htri_adj p _ _ (mem_inter.mp (mem_inter.mp hb).1).1 hcp hcb.symm
            · exact htri_adj q _ _ (mem_inter.mp (mem_inter.mp hb).1).2 hdq hdb.symm
            · exact htri_adj p _ _ hcp (mem_inter.mp (mem_inter.mp ha).1).1 hca
            · exact htri_adj p _ _ hcp (mem_inter.mp (mem_inter.mp hb).1).1 hcb
            · exact (hxy rfl).elim
            · exact htri_adj r _ _ hcr hdr hcd
            · exact htri_adj q _ _ hdq (mem_inter.mp (mem_inter.mp ha).1).2 hda
            · exact htri_adj q _ _ hdq (mem_inter.mp (mem_inter.mp hb).1).2 hdb
            · exact htri_adj r _ _ hdr hcr hcd.symm
            · exact (hxy rfl).elim
          · rw [card_insert_of_notMem (by simp [hab, hca.symm, hda.symm]),
                card_insert_of_notMem (by simp [hcb.symm, hdb.symm]),
                card_insert_of_notMem (by simp [hcd]), card_singleton]
        exact h4 _ hcl4
      have hdeg_pair : ∀ a b c : Fin m', b ≠ c → mult a b + mult a c ≤ 3 := by
        intro a b c hbc
        have hpair : ({b, c} : Finset (Fin m')) ⊆ univ := subset_univ _
        have h1 := Finset.sum_le_sum_of_subset (f := mult a) hpair
        rw [Finset.sum_pair hbc] at h1
        have h2 := hmult_deg a; omega
      have h1 := hle2 i j hij; have h2 := hle2 j k hjk; have h3 := hle2 i k hik
      have hdi := hdeg_pair i j k hjk
      have hdj : mult i j + mult j k ≤ 3 := by rw [hmult_sym i j]; exact hdeg_pair j i k hik
      have hdk : mult j k + mult i k ≤ 3 := by rw [hmult_sym j k, hmult_sym i k]; exact hdeg_pair k j i hij.symm
      by_contra hgt3
      by_cases hij2 : mult i j = 2
      · by_cases hik1 : 1 ≤ mult i k
        · by_cases hjk1 : 1 ≤ mult j k
          · exact hno211 i j k hij hjk hik hij2 hik1 hjk1
          · omega
        · omega
      by_cases hjk2 : mult j k = 2
      · by_cases hij1 : 1 ≤ mult i j
        · by_cases hik1 : 1 ≤ mult i k
          · exact hno211 j k i hjk hik.symm hij.symm hjk2 (by rw [hmult_sym]; exact hij1) (by rw [hmult_sym]; exact hik1)
          · omega
        · omega
      by_cases hik2 : mult i k = 2
      · by_cases hij1 : 1 ≤ mult i j
        · by_cases hjk1 : 1 ≤ mult j k
          · exact hno211 i k j hik hjk.symm hij hik2 hij1 (by rw [hmult_sym]; exact hjk1)
          · omega
        · omega
      · omega
    -- Apply dual_matching_7_2!
    obtain ⟨f, hf1, hf2, hfmax, hf72⟩ := dual_matching_7_2 mult hmult_zero hmult_sym hmult_deg hmult_noC3
    rw [hmult_tot] at hf72
    obtain ⟨ν, hν_eq⟩ := matched_card_even f hf1
    have h7nu : 2 * V2.card ≤ 7 * ν := by omega
    -- Step 4: Construct VM, U, U0 and prove Berge bound e_cross <= 2 * ν and charging bound!
    let Mpairs := univ.filter (fun i : Fin m' => i < f i)
    have hMpairs_card : Mpairs.card = ν := by
      have hpart : univ.filter (fun i : Fin m' => f i ≠ i) =
          Mpairs ∪ univ.filter (fun i : Fin m' => f i < i) := by
        ext i; simp only [Mpairs, mem_union, mem_filter, mem_univ, true_and]
        constructor
        · intro h; rcases lt_or_gt_of_ne h with h1 | h1; exact Or.inr h1; exact Or.inl h1
        · rintro (h | h); exact ne_of_gt h; exact ne_of_lt h
      have hdisj : Disjoint Mpairs (univ.filter (fun i : Fin m' => f i < i)) := by
        rw [Finset.disjoint_left]; intro i h1 h2
        have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
      have hbij : Mpairs.card = (univ.filter (fun i : Fin m' => f i < i)).card := by
        refine Finset.card_bij (fun i _ => f i) ?_ ?_ ?_
        · intro i hi; exact mem_filter.mpr ⟨mem_univ _, by rw [hf1]; exact (mem_filter.mp hi).2⟩
        · intro i _ j _ h; have := congrArg f h; simpa [hf1] using this
        · intro i hi; exact ⟨f i, mem_filter.mpr ⟨mem_univ _, by rw [hf1]; exact (mem_filter.mp hi).2⟩, hf1 i⟩
      have h2nu := hν_eq
      rw [hpart, card_union_of_disjoint hdisj, ← hbij] at h2nu
      omega
    have hpair_ex : ∀ i ∈ Mpairs, ∃ u, u ∈ tri i ∩ tri (f i) ∩ V2 := by
      intro i hi
      have hlt := (mem_filter.mp hi).2
      have hpos := hf2 i (ne_of_gt hlt)
      have hne : i ≠ f i := ne_of_lt hlt
      simp only [mult, hne, ↓reduceIte] at hpos
      exact Finset.card_pos.mp hpos
    let vmatch : ↥Mpairs → Fin n := fun i => Classical.choose (hpair_ex i.val i.property)
    have hvmatch_spec : ∀ i : ↥Mpairs, vmatch i ∈ tri i.val ∩ tri (f i.val) ∩ V2 := fun i =>
      Classical.choose_spec (hpair_ex i.val i.property)
    let VM := (univ : Finset ↥Mpairs).image vmatch
    have hVM_sub_V2 : VM ⊆ V2 := by
      intro u hu; obtain ⟨i, _, rfl⟩ := mem_image.mp hu; exact (mem_inter.mp (hvmatch_spec i)).2
    have hVM_card : VM.card = ν := by
      rw [← hMpairs_card, ← Fintype.card_coe Mpairs, ← Finset.card_univ]
      refine Finset.card_image_of_injective _ ?_
      intro i j heq
      by_contra hne
      have hne' : i.val ≠ j.val := fun h => hne (Subtype.ext h)
      have huV2 := (mem_inter.mp (hvmatch_spec i)).2
      have hiu : vmatch i ∈ tri i.val := (mem_inter.mp (mem_inter.mp (hvmatch_spec i)).1).1
      have hfiu : vmatch i ∈ tri (f i.val) := (mem_inter.mp (mem_inter.mp (hvmatch_spec i)).1).2
      have hju : vmatch i ∈ tri j.val := heq ▸ (mem_inter.mp (mem_inter.mp (hvmatch_spec j)).1).1
      have hlti := (mem_filter.mp i.property).2
      have hltj := (mem_filter.mp j.property).2
      have hfij : f i.val ≠ j.val := by
        intro h; rw [← h, hf1] at hltj; omega
      have hsub3 : ({i.val, f i.val, j.val} : Finset (Fin m')) ⊆ univ.filter (fun t => vmatch i ∈ tri t) := by
        intro t ht; simp only [mem_insert, mem_singleton] at ht
        rcases ht with rfl | rfl | rfl <;> exact mem_filter.mpr ⟨mem_univ _, ‹_›⟩
      have hc3 : ({i.val, f i.val, j.val} : Finset (Fin m')).card = 3 := by
        rw [card_insert_of_notMem (by simp [ne_of_lt hlti, hne']), card_insert_of_notMem (by simp [hfij]), card_singleton]
      have := Finset.card_le_card hsub3; rw [hc3, hV2_two _ huV2] at this; omega
    let Uidx := univ.filter (fun i : Fin m' => f i = i)
    have hUidx_card : Uidx.card + 2 * ν = m' := by
      have h := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin m'))) (p := fun i => f i ≠ i)
      simp only [not_not, Finset.card_univ, Fintype.card_fin] at h
      have h2 : (univ.filter (fun i : Fin m' => f i = i)).card = Uidx.card := rfl
      rw [hν_eq, h2] at h
      omega
    -- By maximality of f, no two distinct i, j ∈ Uidx have mult i j > 0!
    have hUidx_ind : ∀ i ∈ Uidx, ∀ j ∈ Uidx, i ≠ j → mult i j = 0 := by
      intro i hi j hj hij
      by_contra hpos
      have hgt : 0 < mult i j := Nat.pos_of_ne_zero hpos
      have hfi := (mem_filter.mp hi).2
      have hfj := (mem_filter.mp hj).2
      let g : Fin m' → Fin m' := fun x => if x = i then j else if x = j then i else f x
      have hg1 : ∀ x, g (g x) = x := by
        intro x; dsimp only [g]
        by_cases hxi : x = i; · subst hxi; simp [hij.symm]
        by_cases hxj : x = j; · subst hxj; simp [hij]
        simp only [hxi, hxj, ↓reduceIte]
        have hfx1 : f x ≠ i := fun h => hxi (by rw [← hfi, ← h, hf1])
        have hfx2 : f x ≠ j := fun h => hxj (by rw [← hfj, ← h, hf1])
        simp [hfx1, hfx2, hf1]
      have hg2 : ∀ x, g x ≠ x → 0 < mult x (g x) := by
        intro x hx; dsimp only [g] at hx ⊢
        by_cases hxi : x = i; · subst hxi; simp [hgt]
        by_cases hxj : x = j; · subst hxj; simp [hxi, hmult_sym, hgt]
        simp only [hxi, hxj, ↓reduceIte] at hx ⊢; exact hf2 x hx
      have hfilt : univ.filter (fun x => g x ≠ x) =
          insert i (insert j (univ.filter (fun x => f x ≠ x))) := by
        ext x; simp only [mem_filter, mem_univ, true_and, mem_insert, g]
        constructor
        · intro hx
          by_cases hxi : x = i; · exact Or.inl hxi
          by_cases hxj : x = j; · exact Or.inr (Or.inl hxj)
          exact Or.inr (Or.inr (by simpa [hxi, hxj] using hx))
        · rintro (rfl | rfl | hx)
          · simp [hij.symm]
          · simp [hij.symm, hij]
          · by_cases hxi : x = i; · subst hxi; exact (hx hfi).elim
            by_cases hxj : x = j; · subst hxj; exact (hx hfj).elim
            simpa [hxi, hxj] using hx
      have hinot : i ∉ insert j (univ.filter (fun x => f x ≠ x)) := by simp [hij, hfi]
      have hjnot : j ∉ univ.filter (fun x => f x ≠ x) := by simp [hfj]
      have hle := hfmax g hg1 hg2
      rw [hfilt, card_insert_of_notMem hinot, card_insert_of_notMem hjnot] at hle
      omega
    -- Therefore the unmatched triangles U = Uidx.image tri are pairwise disjoint and disjoint from VM!
    let U := Uidx.image tri
    have hU_card : U.card = Uidx.card := Finset.card_image_of_injective _ htri_inj
    have hU_tri : ∀ T ∈ U, T ∈ G.cliqueFinset 3 := by
      intro T hT; obtain ⟨i, _, rfl⟩ := mem_image.mp hT
      exact (hE _ (mem_filter.mp (htri_mem i)).1).1
    have hU_disj : ∀ T₁ ∈ U, ∀ T₂ ∈ U, T₁ ≠ T₂ → Disjoint T₁ T₂ := by
      intro T₁ hT₁ T₂ hT₂ hne
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hT₁
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hT₂
      have hij : i ≠ j := fun h => hne (congrArg tri h)
      rw [Finset.disjoint_left]; intro u hui huj
      have huV' : u ∈ V' := hE'_sub_V' _ (htri_mem i) hui
      have huV2 : u ∈ V2 := by
        have hle := (hdeg_H' u huV').2
        have hpair : ({tri i, tri j} : Finset (Finset (Fin n))) ⊆ E'.filter (fun e => u ∈ e) := by
          intro e he; simp only [mem_insert, mem_singleton] at he
          rcases he with rfl | rfl <;> exact mem_filter.mpr ⟨htri_mem _, ‹_›⟩
        have hc2 := Finset.card_le_card hpair; rw [card_pair hne] at hc2
        exact mem_filter.mpr ⟨huV', by omega⟩
      have hpos : 0 < mult i j := by
        simp only [mult, hij, ↓reduceIte]
        exact Finset.card_pos.mpr ⟨u, mem_inter.mpr ⟨mem_inter.mpr ⟨hui, huj⟩, huV2⟩⟩
      have := hUidx_ind i hi j hj hij
      omega
    let Uverts := U.biUnion id
    have hUverts_card : Uverts.card = 3 * U.card := by
      dsimp only [Uverts]
      rw [card_biUnion (t := id) (fun T₁ hT₁ T₂ hT₂ hne => hU_disj T₁ hT₁ T₂ hT₂ hne)]
      calc ∑ T ∈ U, T.card = ∑ _T ∈ U, 3 := Finset.sum_congr rfl fun T hT =>
            (SimpleGraph.mem_cliqueFinset_iff.mp (hU_tri T hT)).2
        _ = 3 * U.card := by simp [mul_comm]
    have hVM_disj_U : Disjoint VM Uverts := by
      rw [Finset.disjoint_left]; intro u huVM huU
      obtain ⟨i, _, rfl⟩ := mem_image.mp huVM
      obtain ⟨T, hTU, huT⟩ := mem_biUnion.mp huU
      obtain ⟨k, hk, rfl⟩ := mem_image.mp hTU
      have hlti := (mem_filter.mp i.property).2
      have hfk := (mem_filter.mp hk).2
      have hik : i.val ≠ k := fun h => by rw [← h] at hfk; rw [hfk] at hlti; exact lt_irrefl _ hlti
      have hfik : f i.val ≠ k := fun h => by
        rw [← h, hf1] at hfk
        exact ne_of_lt hlti hfk
      have hsub3 : ({i.val, f i.val, k} : Finset (Fin m')) ⊆ univ.filter (fun t => vmatch i ∈ tri t) := by
        intro t ht; simp only [mem_insert, mem_singleton] at ht
        rcases ht with rfl | rfl | rfl
        · exact mem_filter.mpr ⟨mem_univ _, (mem_inter.mp (mem_inter.mp (hvmatch_spec i)).1).1⟩
        · exact mem_filter.mpr ⟨mem_univ _, (mem_inter.mp (mem_inter.mp (hvmatch_spec i)).1).2⟩
        · exact mem_filter.mpr ⟨mem_univ _, huT⟩
      have hc3 : ({i.val, f i.val, k} : Finset (Fin m')).card = 3 := by
        rw [card_insert_of_notMem (by simp [ne_of_lt hlti, hik]), card_insert_of_notMem (by simp [hfik]), card_singleton]
      have := Finset.card_le_card hsub3
      rw [hc3, hV2_two _ (mem_inter.mp (hvmatch_spec i)).2] at this; omega
    -- Berge bound: for each matched pair (i, f i), ∑ k ∈ Uidx, (mult i k + mult (f i) k) <= 2!
    have hberge_pair : ∀ i ∈ Mpairs, ∑ k ∈ Uidx, (mult i k + mult (f i) k) ≤ 2 := by
      intro i hi
      let j := f i
      have hlt := (mem_filter.mp hi).2
      have hij : i ≠ j := ne_of_lt hlt
      have hfj : f j = i := hf1 i
      have hmult_ij : 1 ≤ mult i j := hf2 i hij.symm
      -- No two distinct k₁, k₂ ∈ Uidx with mult i k₁ > 0 and mult j k₂ > 0!
      have hno_aug : ∀ k₁ ∈ Uidx, ∀ k₂ ∈ Uidx, k₁ ≠ k₂ → 0 < mult i k₁ → 0 < mult j k₂ → False := by
        intro k₁ hk₁ k₂ hk₂ hk12 hm1 hm2
        have hfk1 := (mem_filter.mp hk₁).2
        have hfk2 := (mem_filter.mp hk₂).2
        have hik1 : i ≠ k₁ := fun h => by rw [← h] at hfk1; rw [hfk1] at hlt; exact lt_irrefl _ hlt
        have hik2 : i ≠ k₂ := fun h => by rw [← h] at hfk2; rw [hfk2] at hlt; exact lt_irrefl _ hlt
        have hjk1 : j ≠ k₁ := fun h => by rw [← h, hfj] at hfk1; exact hij hfk1
        have hjk2 : j ≠ k₂ := fun h => by rw [← h, hfj] at hfk2; exact hij hfk2
        let g : Fin m' → Fin m' := fun x =>
          if x = i then k₁ else if x = k₁ then i
          else if x = j then k₂ else if x = k₂ then j else f x
        have hg1 : ∀ x, g (g x) = x := by
          intro x; dsimp only [g]
          by_cases h1 : x = i; · rw [h1]; simp [hik1.symm]
          by_cases h2 : x = k₁; · rw [h2]; simp [hik1]
          by_cases h3 : x = j; · rw [h3]; simp [hij.symm, hjk1, hjk2.symm, hik2.symm, hk12.symm]
          by_cases h4' : x = k₂; · rw [h4']; simp [hik2.symm, hk12.symm, hjk2.symm, hij.symm, hjk1]
          simp only [h1, h2, h3, h4', ↓reduceIte]
          have hfxi : f x ≠ i := fun h => h3 (by have := congrArg f h; rw [hf1] at this; exact this)
          have hfxj : f x ≠ j := fun h => h1 (by have := congrArg f h; rw [hf1, hfj] at this; exact this)
          have hfxk1 : f x ≠ k₁ := fun h => h2 (by have := congrArg f h; rw [hf1, hfk1] at this; exact this)
          have hfxk2 : f x ≠ k₂ := fun h => h4' (by have := congrArg f h; rw [hf1, hfk2] at this; exact this)
          simp [hfxi, hfxj, hfxk1, hfxk2, hf1]
        have hg2 : ∀ x, g x ≠ x → 0 < mult x (g x) := by
          intro x hx; dsimp only [g] at hx ⊢
          by_cases h1 : x = i; · rw [h1]; simp [hm1]
          by_cases h2 : x = k₁; · rw [h2]; simp [hik1.symm, hmult_sym, hm1]
          by_cases h3 : x = j; · rw [h3]; simp [hij.symm, hjk1, hm2]
          by_cases h4' : x = k₂; · subst h4'; simp only [hik2.symm, hk12.symm, hjk2.symm, ↓reduceIte]; rw [hmult_sym]; exact hm2
          simp only [h1, h2, h3, h4', ↓reduceIte] at hx ⊢; exact hf2 x hx
        have hfilt : univ.filter (fun x => g x ≠ x) =
            insert k₁ (insert k₂ (univ.filter (fun x => f x ≠ x))) := by
          ext x; simp only [mem_filter, mem_univ, true_and, mem_insert, g]
          constructor
          · intro hx
            by_cases h2 : x = k₁; · exact Or.inl h2
            by_cases h4' : x = k₂; · exact Or.inr (Or.inl h4')
            refine Or.inr (Or.inr ?_)
            by_cases h1 : x = i; · rw [h1]; exact hij.symm
            by_cases h3 : x = j; · rw [h3, hfj]; exact hij
            simpa [h1, h2, h3, h4'] using hx
          · rintro (rfl | rfl | hx)
            · simp [hik1.symm, hik1]
            · simp [hik2.symm, hk12.symm, hjk2.symm, hjk2]
            · by_cases h1 : x = i; · rw [h1]; simp [hik1.symm]
              by_cases h2 : x = k₁; · rw [h2] at hx; exact (hx hfk1).elim
              by_cases h3 : x = j; · rw [h3]; simp [hij.symm, hjk1, hjk2.symm]
              by_cases h4' : x = k₂; · rw [h4'] at hx; exact (hx hfk2).elim
              simpa [h1, h2, h3, h4'] using hx
        have hle := hfmax g hg1 hg2
        rw [hfilt, card_insert_of_notMem (by simp [hk12, hfk1]), card_insert_of_notMem (by simp [hfk2])] at hle
        omega
      change ∑ k ∈ Uidx, (mult i k + mult j k) ≤ 2
      by_cases hi0 : ∀ k ∈ Uidx, mult i k = 0
      · have hsum_j : ∑ k ∈ Uidx, mult j k + mult j i ≤ ∑ t : Fin m', mult j t := by
          have hinot : i ∉ Uidx := fun h => ne_of_lt hlt ((mem_filter.mp h).2).symm
          rw [add_comm, ← Finset.sum_insert hinot]
          exact Finset.sum_le_sum_of_subset (subset_univ _)
        have h1 : ∑ k ∈ Uidx, (mult i k + mult j k) = ∑ k ∈ Uidx, mult j k :=
          Finset.sum_congr rfl fun k hk => by rw [hi0 k hk, zero_add]
        have := hmult_deg j; rw [hmult_sym j i] at hsum_j; omega
      by_cases hj0 : ∀ k ∈ Uidx, mult j k = 0
      · have hsum_i : ∑ k ∈ Uidx, mult i k + mult i j ≤ ∑ t : Fin m', mult i t := by
          have hjnot : j ∉ Uidx := fun h => hij ((mem_filter.mp h).2.symm.trans hfj).symm
          rw [add_comm, ← Finset.sum_insert hjnot]
          exact Finset.sum_le_sum_of_subset (subset_univ _)
        have h1 : ∑ k ∈ Uidx, (mult i k + mult j k) = ∑ k ∈ Uidx, mult i k :=
          Finset.sum_congr rfl fun k hk => by rw [hj0 k hk, add_zero]
        have := hmult_deg i; omega
      · push Not at hi0 hj0
        obtain ⟨k₁, hk₁, hm1⟩ := hi0
        obtain ⟨k₂, hk₂, hm2⟩ := hj0
        have hk12 : k₁ = k₂ := by
          by_contra hne; exact hno_aug k₁ hk₁ k₂ hk₂ hne (Nat.pos_of_ne_zero hm1) (Nat.pos_of_ne_zero hm2)
        subst hk12
        have huniq : ∀ k ∈ Uidx, k ≠ k₁ → mult i k + mult j k = 0 := by
          intro k hk hne
          have h1 : mult i k = 0 := by
            by_contra h; exact hno_aug k hk k₁ hk₁ hne (Nat.pos_of_ne_zero h) (Nat.pos_of_ne_zero hm2)
          have h2 : mult j k = 0 := by
            by_contra h; exact hno_aug k₁ hk₁ k hk hne.symm (Nat.pos_of_ne_zero hm1) (Nat.pos_of_ne_zero h)
          omega
        rw [Finset.sum_eq_single k₁ (fun k hk hne => huniq k hk hne) (fun h => (h hk₁).elim)]
        have hfk1 := (mem_filter.mp hk₁).2
        have hik1 : i ≠ k₁ := fun h => by rw [← h] at hfk1; rw [hfk1] at hlt; exact lt_irrefl _ hlt
        have hjk1 : j ≠ k₁ := fun h => by rw [← h, hfj] at hfk1; exact hij hfk1
        have := hmult_noC3 i j k₁ hij hjk1 hik1
        omega
    -- Partition V2 into VM, V2_in, V2_cross
    let V2_cross := V2.filter (fun u => u ∈ Uverts)
    let V2_in := (V2 \ VM) \ V2_cross
    have hV2_part : VM.card + V2_in.card + V2_cross.card = V2.card := by
      have h1 : Disjoint VM V2_cross := Disjoint.mono_right (fun u hu => (mem_filter.mp hu).2) hVM_disj_U
      have h2 : V2_cross ⊆ V2 \ VM := fun u hu =>
        mem_sdiff.mpr ⟨(mem_filter.mp hu).1, fun huVM => Finset.disjoint_left.mp h1 huVM hu⟩
      have h3 := card_sdiff_add_card_eq_card h2
      have h4 := card_sdiff_add_card_eq_card hVM_sub_V2
      change V2_in.card + V2_cross.card = (V2 \ VM).card at h3
      omega
    -- e_cross = V2_cross.card <= 2 * ν
    have he_cross_le : V2_cross.card ≤ 2 * ν := by
      have heq : V2_cross.card = ∑ i ∈ Mpairs, ∑ k ∈ Uidx, (mult i k + mult (f i) k) := by
        have h1 : ∑ i ∈ Mpairs, ∑ k ∈ Uidx, (mult i k + mult (f i) k) =
            ∑ t ∈ univ.filter (fun t : Fin m' => f t ≠ t), ∑ k ∈ Uidx, mult t k := by
          have hpart : univ.filter (fun t : Fin m' => f t ≠ t) =
              Mpairs ∪ Mpairs.image f := by
            ext t; simp only [Mpairs, mem_union, mem_filter, mem_univ, true_and, mem_image]
            constructor
            · intro h; rcases lt_or_gt_of_ne h with h1 | h1
              · exact Or.inr ⟨f t, by rw [hf1]; exact h1, hf1 t⟩
              · exact Or.inl h1
            · rintro (h | ⟨s, hs, rfl⟩)
              · exact ne_of_gt h
              · rw [hf1]; exact ne_of_lt hs
          have hdisj : Disjoint Mpairs (Mpairs.image f) := by
            rw [Finset.disjoint_left]; intro t h1 h2
            obtain ⟨s, hs, rfl⟩ := mem_image.mp h2
            have := (mem_filter.mp h1).2; rw [hf1] at this
            have := (mem_filter.mp hs).2; omega
          rw [hpart, Finset.sum_union hdisj, Finset.sum_image (fun a _ b _ h => by have := congrArg f h; simpa [hf1] using this)]
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro i _
          rw [Finset.sum_add_distrib]
        rw [h1, Finset.sum_comm]
        -- For each k ∈ Uidx, ∑_{t matched} mult t k = ∑_t mult t k = |(tri k) ∩ V2|
        have h2 : ∑ k ∈ Uidx, ∑ t ∈ univ.filter (fun t : Fin m' => f t ≠ t), mult t k =
            ∑ k ∈ Uidx, (tri k ∩ V2).card := by
          apply Finset.sum_congr rfl; intro k hk
          rw [← hmult_row k]
          trans ∑ t ∈ univ.filter (fun t : Fin m' => f t ≠ t), mult k t
          · apply Finset.sum_congr rfl; intro t _; exact hmult_sym t k
          · refine Finset.sum_subset (subset_univ _) ?_
            intro t _ htnot
            have hft : f t = t := by by_contra h; exact htnot (mem_filter.mpr ⟨mem_univ _, h⟩)
            by_cases hkt : k = t
            · subst hkt; exact hmult_zero k
            · exact hUidx_ind k hk t (mem_filter.mpr ⟨mem_univ _, hft⟩) hkt
        rw [h2]
        -- And ∑_{k ∈ Uidx} |(tri k) ∩ V2| = |Uverts ∩ V2| = V2_cross.card!
        have h3 : V2_cross = Uidx.biUnion (fun k => tri k ∩ V2) := by
          ext u; simp only [V2_cross, Uverts, U, mem_filter, mem_biUnion, mem_image, mem_inter]
          constructor
          · rintro ⟨huV2, T, ⟨k, hk, rfl⟩, huT⟩; exact ⟨k, hk, huT, huV2⟩
          · rintro ⟨k, hk, huk, huV2⟩; exact ⟨huV2, tri k, ⟨k, hk, rfl⟩, huk⟩
        rw [h3, card_biUnion]
        intro k₁ hk₁ k₂ hk₂ hne
        exact Disjoint.mono inter_subset_left inter_subset_left
          (hU_disj _ (mem_image.mpr ⟨k₁, hk₁, rfl⟩) _ (mem_image.mpr ⟨k₂, hk₂, rfl⟩) (fun h => hne (htri_inj h)))
      rw [heq]
      calc ∑ i ∈ Mpairs, ∑ k ∈ Uidx, (mult i k + mult (f i) k)
          ≤ ∑ _i ∈ Mpairs, 2 := Finset.sum_le_sum fun i hi => hberge_pair i hi
        _ = 2 * ν := by simp [hMpairs_card, mul_comm]
    -- Count V'.card = 3 * m' - V2.card
    have hV'_card_eq : V'.card + V2.card = 3 * m' := by
      have h1 : ∑ u ∈ V', (E'.filter (fun e => u ∈ e)).card = 3 * m' := by
        simp_rw [Finset.card_filter]
        rw [Finset.sum_comm]
        calc ∑ e ∈ E', ∑ u ∈ V', (if u ∈ e then 1 else 0)
            = ∑ _e ∈ E', 3 := by
              apply Finset.sum_congr rfl; intro e he
              rw [← Finset.card_filter]
              have : V'.filter (fun u => u ∈ e) = e := by
                ext u; simp only [mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hE'_sub_V' e he h, h⟩⟩
              rw [this]; exact (SimpleGraph.mem_cliqueFinset_iff.mp (hE e (mem_filter.mp he).1).1).2
          _ = 3 * m' := by simp [m', mul_comm]
      have h2 : ∑ u ∈ V', (E'.filter (fun e => u ∈ e)).card = V'.card + V2.card := by
        have hpart := Finset.sum_filter_add_sum_filter_not (s := V')
          (p := fun u => (E'.filter (fun e => u ∈ e)).card = 2)
          (f := fun u => (E'.filter (fun e => u ∈ e)).card)
        have hA : ∑ u ∈ V2, (E'.filter (fun e => u ∈ e)).card = 2 * V2.card := by
          calc ∑ u ∈ V2, (E'.filter (fun e => u ∈ e)).card
              = ∑ _u ∈ V2, 2 := Finset.sum_congr rfl fun u hu => (mem_filter.mp hu).2
            _ = 2 * V2.card := by simp [mul_comm]
        have hB : ∑ u ∈ V'.filter (fun u => ¬ (E'.filter (fun e => u ∈ e)).card = 2),
            (E'.filter (fun e => u ∈ e)).card = (V'.filter (fun u => ¬ (E'.filter (fun e => u ∈ e)).card = 2)).card := by
          calc _ = ∑ _u ∈ V'.filter (fun u => ¬ (E'.filter (fun e => u ∈ e)).card = 2), 1 := by
                apply Finset.sum_congr rfl; intro u hu
                have hd := hdeg_H' u (mem_filter.mp hu).1
                have hne := (mem_filter.mp hu).2; omega
            _ = _ := by simp
        have hV2_add := Finset.card_filter_add_card_filter_not (s := V')
          (p := fun u => (E'.filter (fun e => u ∈ e)).card = 2)
        change V2.card + (V'.filter (fun u => ¬ (E'.filter (fun e => u ∈ e)).card = 2)).card = V'.card at hV2_add
        change (∑ u ∈ V2, _) + _ = _ at hpart
        omega
      omega
    -- Define U0 = V' \ (VM ∪ Uverts), and prove inc(S, U0) + 7 * V2.card <= 27 * ν!
    let U0 := V' \ (VM ∪ Uverts)
    have hVM_sub_V' : VM ⊆ V' := Subset.trans hVM_sub_V2 (filter_subset _ _)
    have hUverts_sub_V' : Uverts ⊆ V' := by
      intro u hu; obtain ⟨T, hTU, huT⟩ := mem_biUnion.mp hu
      obtain ⟨k, _, rfl⟩ := mem_image.mp hTU
      exact hE'_sub_V' _ (htri_mem k) huT
    have hU0_card : U0.card + ν + 3 * (m' - 2 * ν) = V'.card := by
      have hsub : VM ∪ Uverts ⊆ V' := union_subset hVM_sub_V' hUverts_sub_V'
      have h1 := card_sdiff_add_card_eq_card hsub
      change U0.card + (VM ∪ Uverts).card = V'.card at h1
      rw [card_union_of_disjoint hVM_disj_U, hVM_card, hUverts_card, hU_card] at h1
      have : Uidx.card = m' - 2 * ν := by omega
      omega
    have hV2in_sub_U0 : V2_in ⊆ U0 := by
      intro u hu
      have hu1 := (mem_sdiff.mp hu).1
      have huV2 := (mem_sdiff.mp hu1).1
      have hunotVM := (mem_sdiff.mp hu1).2
      have hunotC := (mem_sdiff.mp hu).2
      refine mem_sdiff.mpr ⟨(mem_filter.mp huV2).1, fun h => ?_⟩
      rcases mem_union.mp h with hVM | hU
      · exact hunotVM hVM
      · exact hunotC (mem_filter.mpr ⟨huV2, hU⟩)
    -- Define incidences between S and any set W ⊆ V \ S:
    -- inc(v, W) = ∑ e ∈ E.filter (v ∈ ·), (e ∩ W).card
    let inc : Fin n → Finset (Fin n) → ℕ := fun v W =>
      ∑ e ∈ E.filter (fun e => v ∈ e), (e ∩ W).card
    -- Double-counting: ∑ v ∈ S, inc v W = ∑ u ∈ W, (E \ E').filter (u ∈ ·) .card
    have hinc_eq : ∀ W : Finset (Fin n), W ⊆ V \ S →
        ∑ v ∈ S, inc v W = ∑ u ∈ W, ((E \ E').filter (fun e => u ∈ e)).card := by
      intro W hW
      have hL : ∑ v ∈ S, inc v W =
          ∑ v ∈ S, ∑ e ∈ E.filter (fun e => v ∈ e), ∑ u ∈ W, if u ∈ e then 1 else 0 := by
        apply Finset.sum_congr rfl; intro v _
        apply Finset.sum_congr rfl; intro e _
        rw [← Finset.card_filter]; congr 1; ext u; simp [and_comm]
      rw [hL]
      have h1 : ∀ v ∈ S, ∑ e ∈ E.filter (fun e => v ∈ e), ∑ u ∈ W, (if u ∈ e then 1 else 0) =
          ∑ u ∈ W, ∑ e ∈ E.filter (fun e => v ∈ e), (if u ∈ e then 1 else 0) :=
        fun _ _ => Finset.sum_comm
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      apply Finset.sum_congr rfl; intro u _
      have hcomp : E \ E' = S.biUnion (fun v => E.filter (fun e => v ∈ e)) := by
        ext e; simp only [E', mem_sdiff, mem_filter, mem_biUnion]
        constructor
        · rintro ⟨heE, hnot⟩
          have hnotd : ¬ Disjoint e S := fun hd => hnot ⟨heE, hd⟩
          rw [Finset.not_disjoint_iff] at hnotd
          obtain ⟨v, hve, hvS⟩ := hnotd
          exact ⟨v, hvS, heE, hve⟩
        · rintro ⟨v, hvS, heE, hve⟩
          refine ⟨heE, fun h => Finset.disjoint_left.mp h.2 hve hvS⟩
      have hdisjS : ∀ a ∈ S, ∀ b ∈ S, a ≠ b →
          Disjoint (E.filter (fun e => a ∈ e)) (E.filter (fun e => b ∈ e)) := by
        intro a ha b hb hab
        rw [Finset.disjoint_left]; intro e he1 he2
        exact hS_ind a ha b hb hab e (mem_filter.mp he1).1 ⟨(mem_filter.mp he1).2, (mem_filter.mp he2).2⟩
      rw [Finset.card_filter, hcomp, Finset.sum_biUnion (fun a ha b hb hab => hdisjS a ha b hb hab)]
    have hinc_U0 : ∑ v ∈ S, inc v U0 ≤ 2 * (U0.card - V2_in.card) + V2_in.card := by
      rw [hinc_eq U0 (Subset.trans (sdiff_subset) (filter_subset _ _))]
      have hsplit : U0 = V2_in ∪ (U0 \ V2_in) := (Finset.union_sdiff_of_subset hV2in_sub_U0).symm
      conv_lhs => rw [hsplit]
      rw [Finset.sum_union disjoint_sdiff_self_right]
      have hA : ∑ u ∈ V2_in, ((E \ E').filter (fun e => u ∈ e)).card ≤ V2_in.card := by
        calc _ ≤ ∑ _u ∈ V2_in, 1 := by
              refine Finset.sum_le_sum fun u hu => ?_
              have huV2 : u ∈ V2 := (mem_sdiff.mp (mem_sdiff.mp hu).1).1
              have huV : u ∈ V := (mem_sdiff.mp (mem_filter.mp (mem_filter.mp huV2).1).1).1
              have hle3 := (hdeg13 u huV).2
              have heq2 := (mem_filter.mp huV2).2
              have hpart : ((E \ E').filter (fun e => u ∈ e)).card + (E'.filter (fun e => u ∈ e)).card =
                  (E.filter (fun e => u ∈ e)).card := by
                rw [← card_union_of_disjoint (Disjoint.mono (filter_subset _ _) (filter_subset _ _) disjoint_sdiff_self_left)]
                congr 1; ext e; simp only [mem_union, mem_filter, mem_sdiff]
                constructor
                · rintro (⟨⟨heE, _⟩, hue⟩ | ⟨heE', hue⟩)
                  · exact ⟨heE, hue⟩
                  · exact ⟨(mem_filter.mp heE').1, hue⟩
                · rintro ⟨heE, hue⟩
                  by_cases h : e ∈ E'
                  · exact Or.inr ⟨h, hue⟩
                  · exact Or.inl ⟨⟨heE, h⟩, hue⟩
              omega
          _ = V2_in.card := by simp
      have hB : ∑ u ∈ U0 \ V2_in, ((E \ E').filter (fun e => u ∈ e)).card ≤ 2 * (U0 \ V2_in).card := by
        calc _ ≤ ∑ _u ∈ U0 \ V2_in, 2 := by
              refine Finset.sum_le_sum fun u hu => ?_
              have huV' : u ∈ V' := (mem_sdiff.mp (mem_sdiff.mp hu).1).1
              have huV : u ∈ V := (mem_sdiff.mp (mem_filter.mp huV').1).1
              have hle3 := (hdeg13 u huV).2
              have hge1 := (hdeg_H' u huV').1
              have hpart : ((E \ E').filter (fun e => u ∈ e)).card + (E'.filter (fun e => u ∈ e)).card =
                  (E.filter (fun e => u ∈ e)).card := by
                rw [← card_union_of_disjoint (Disjoint.mono (filter_subset _ _) (filter_subset _ _) disjoint_sdiff_self_left)]
                congr 1; ext e; simp only [mem_union, mem_filter, mem_sdiff]
                constructor
                · rintro (⟨⟨heE, _⟩, hue⟩ | ⟨heE', hue⟩)
                  · exact ⟨heE, hue⟩
                  · exact ⟨(mem_filter.mp heE').1, hue⟩
                · rintro ⟨heE, hue⟩
                  by_cases h : e ∈ E'
                  · exact Or.inr ⟨h, hue⟩
                  · exact Or.inl ⟨⟨heE, h⟩, hue⟩
              omega
          _ = 2 * (U0 \ V2_in).card := by simp [mul_comm]
      rw [card_sdiff_of_subset hV2in_sub_U0] at hB
      omega
    have hV2in_le_U0 : V2_in.card ≤ U0.card := Finset.card_le_card hV2in_sub_U0
    have hcharge_U0 : (∑ v ∈ S, inc v U0) + 7 * V2.card ≤ 27 * ν := by
      have hm'_ge : 2 * ν ≤ m' := by omega
      omega
    have hinc_Z : ∑ v ∈ S, inc v Z ≤ 3 * Z.card := by
      rw [hinc_eq Z sdiff_subset]
      calc _ ≤ ∑ _u ∈ Z, 3 := by
            refine Finset.sum_le_sum fun u hu => ?_
            have huV : u ∈ V := (mem_sdiff.mp (mem_sdiff.mp hu).1).1
            exact le_trans (Finset.card_le_card (filter_subset_filter _ sdiff_subset)) (hdeg13 u huV).2
        _ = 3 * Z.card := by simp [mul_comm]
    -- Step 5: Finite product-space averaging over Ω = (↥U → Fin 3)!
    have hU_pick_ex : ∀ T : ↥U, ∃ p : Fin 3 → Fin n, (∀ i, p i ∈ T.val) ∧ Function.Injective p := by
      intro T
      have hc3 : T.val.card = 3 := (SimpleGraph.mem_cliqueFinset_iff.mp (hU_tri T.val T.property)).2
      let eqv : Fin 3 ≃ ↥T.val := (Equiv.cast (by simp [hc3])).trans (Fintype.equivFin ↥T.val).symm
      exact ⟨fun i => (eqv i).val, fun i => (eqv i).property, fun i j h => eqv.injective (Subtype.ext h)⟩
    choose pick hpick_mem hpick_inj using hU_pick_ex
    let Xω : (↥U → Fin 3) → Finset (Fin n) := fun ω => VM ∪ (univ.image (fun T : ↥U => pick T (ω T)))
    let Shit : (↥U → Fin 3) → Finset (Fin n) := fun ω =>
      S.filter (fun v => ∀ e ∈ E.filter (fun e => v ∈ e), ((e.erase v) ∩ Xω ω).Nonempty)
    -- Per-vertex bound for each v ∈ S:
    have hper_v : ∀ v ∈ S,
        6 * 3 ^ U.card ≤
          (3 * inc v U0 + 7 * inc v Z) * 3 ^ U.card +
          3 * 27 * (univ.filter (fun ω : ↥U → Fin 3 => v ∈ Shit ω)).card := by
      intro v hvS
      have h3pos : 0 < 3 ^ U.card := by positivity
      by_cases hZpos : 1 ≤ inc v Z
      · nlinarith
      by_cases hU0ge2 : 2 ≤ inc v U0
      · nlinarith
      have hZ0 : inc v Z = 0 := by omega
      -- Extract the 3 hyperedges containing v: e1, e2, e3
      have hv3 : (E.filter (fun e => v ∈ e)).card = 3 := (mem_filter.mp (hS_sub_V3 hvS)).2
      obtain ⟨e₁, e₂, e₃, h12, h13, h23, hE3⟩ := Finset.card_eq_three.mp hv3
      have he_mem : ∀ e, e ∈ ({e₁, e₂, e₃} : Finset (Finset (Fin n))) → e ∈ E ∧ v ∈ e := fun e he =>
        mem_filter.mp (hE3 ▸ he)
      have hpair_of : ∀ e, e ∈ ({e₁, e₂, e₃} : Finset (Finset (Fin n))) →
          ∃ a b : Fin n, e.erase v = {a, b} ∧ G.Adj v a ∧ G.Adj v b ∧ G.Adj a b := by
        intro e he
        obtain ⟨heE, hve⟩ := he_mem e he
        have hcl := SimpleGraph.mem_cliqueFinset_iff.mp (hE e heE).1
        have hc2 : (e.erase v).card = 2 := by rw [card_erase_of_mem hve, hcl.2]
        obtain ⟨a, b, hab, hab_eq⟩ := Finset.card_eq_two.mp hc2
        have ha : a ∈ e.erase v := hab_eq ▸ by simp
        have hb : b ∈ e.erase v := hab_eq ▸ by simp
        exact ⟨a, b, hab_eq,
          hcl.1 hve (mem_of_mem_erase ha) (ne_of_mem_erase ha).symm,
          hcl.1 hve (mem_of_mem_erase hb) (ne_of_mem_erase hb).symm,
          hcl.1 (mem_of_mem_erase ha) (mem_of_mem_erase hb) hab⟩
      obtain ⟨a₁, b₁, heq1, hadj1⟩ := hpair_of e₁ (by simp)
      obtain ⟨a₂, b₂, heq2, hadj2⟩ := hpair_of e₂ (by simp)
      obtain ⟨a₃, b₃, heq3, hadj3⟩ := hpair_of e₃ (by simp)
      -- Every vertex in {a₁,b₁,a₂,b₂,a₃,b₃} is in V' = VM ∪ U0 ∪ Uverts (since inc v Z = 0 and S is independent!)
      have hcov : ∀ x ∈ ({a₁, b₁, a₂, b₂, a₃, b₃} : Finset (Fin n)),
          x ∈ VM ∨ x ∈ U0 ∨ ∃ T : ↥U, ∃ i : Fin 3, pick T i = x := by
        intro x hx
        have hx_in_e : ∃ e ∈ E.filter (fun e => v ∈ e), x ∈ e.erase v := by
          simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
          · exact ⟨e₁, hE3 ▸ by simp, heq1 ▸ by simp⟩
          · exact ⟨e₁, hE3 ▸ by simp, heq1 ▸ by simp⟩
          · exact ⟨e₂, hE3 ▸ by simp, heq2 ▸ by simp⟩
          · exact ⟨e₂, hE3 ▸ by simp, heq2 ▸ by simp⟩
          · exact ⟨e₃, hE3 ▸ by simp, heq3 ▸ by simp⟩
          · exact ⟨e₃, hE3 ▸ by simp, heq3 ▸ by simp⟩
        obtain ⟨e, heF, hxe⟩ := hx_in_e
        have hxV : x ∈ V := (hE e (mem_filter.mp heF).1).2 (mem_of_mem_erase hxe)
        have hxnotS : x ∉ S := fun hxS =>
          hS_ind v hvS x hxS (ne_of_mem_erase hxe).symm e (mem_filter.mp heF).1 ⟨(mem_filter.mp heF).2, mem_of_mem_erase hxe⟩
        have hxnotZ : x ∉ Z := by
          intro hxZ
          have hpos : 0 < (e ∩ Z).card := Finset.card_pos.mpr ⟨x, mem_inter.mpr ⟨mem_of_mem_erase hxe, hxZ⟩⟩
          have hle := Finset.single_le_sum (f := fun e => (e ∩ Z).card) (fun _ _ => Nat.zero_le _) heF
          change (e ∩ Z).card ≤ inc v Z at hle
          omega
        have hxV' : x ∈ V' := by
          by_contra hnot
          exact hxnotZ (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hxV, hxnotS⟩, hnot⟩)
        by_cases hxVM : x ∈ VM
        · exact Or.inl hxVM
        by_cases hxU : x ∈ Uverts
        · obtain ⟨T, hTU, hxT⟩ := mem_biUnion.mp hxU
          -- Since pick ⟨T, hTU⟩ : Fin 3 → T is injective and |T| = 3, it is surjective!
          have hsurj : (univ.image (pick ⟨T, hTU⟩)) = T :=
            Finset.eq_of_subset_of_card_le
              (fun y hy => by obtain ⟨i, _, rfl⟩ := mem_image.mp hy; exact hpick_mem ⟨T, hTU⟩ i)
              (by rw [Finset.card_image_of_injective _ (hpick_inj ⟨T, hTU⟩), Finset.card_univ, Fintype.card_fin]
                  have := (SimpleGraph.mem_cliqueFinset_iff.mp (hU_tri T hTU)).2; omega)
          rw [← hsurj] at hxT
          obtain ⟨i, _, hi⟩ := mem_image.mp hxT
          exact Or.inr (Or.inr ⟨⟨T, hTU⟩, i, hi⟩)
        · exact Or.inr (Or.inl (mem_sdiff.mpr ⟨hxV', fun h => by rcases mem_union.mp h with h1 | h2; exact hxVM h1; exact hxU h2⟩))
      -- Show inc v U0 equals the 6-slot sum!
      have hinc_eq6 : inc v U0 =
          (if a₁ ∈ U0 then 1 else 0) + (if b₁ ∈ U0 then 1 else 0) +
          (if a₂ ∈ U0 then 1 else 0) + (if b₂ ∈ U0 then 1 else 0) +
          (if a₃ ∈ U0 then 1 else 0) + (if b₃ ∈ U0 then 1 else 0) := by
        dsimp only [inc]; rw [hE3]
        have hnot1 : e₁ ∉ ({e₂, e₃} : Finset (Finset (Fin n))) := by simp [h12, h13]
        have hnot2 : e₂ ∉ ({e₃} : Finset (Finset (Fin n))) := by simp [h23]
        rw [Finset.sum_insert hnot1, Finset.sum_insert hnot2, Finset.sum_singleton]
        have hvnotU0 : v ∉ U0 := fun hv0 => (mem_sdiff.mp (mem_filter.mp (mem_sdiff.mp hv0).1).1).2 hvS
        have hpair_card : ∀ (e : Finset (Fin n)) (a b : Fin n), v ∈ e → e.erase v = {a, b} → a ≠ b →
            (e ∩ U0).card = (if a ∈ U0 then 1 else 0) + (if b ∈ U0 then 1 else 0) := by
          intro e a b hve heq hab
          have h1 : e ∩ U0 = (e.erase v) ∩ U0 := by
            ext x; simp only [mem_inter, mem_erase]
            exact ⟨fun ⟨hx, hx0⟩ => ⟨⟨fun h => hvnotU0 (h ▸ hx0), hx⟩, hx0⟩, fun ⟨⟨_, hx⟩, hx0⟩ => ⟨hx, hx0⟩⟩
          rw [h1, heq]
          by_cases ha : a ∈ U0 <;> by_cases hb : b ∈ U0
          · have : ({a, b} : Finset (Fin n)) ∩ U0 = {a, b} := by ext x; simp [ha, hb]
            rw [this, card_pair hab]; simp [ha, hb]
          · have : ({a, b} : Finset (Fin n)) ∩ U0 = {a} := by ext x; simp [ha, hb]
            rw [this, card_singleton]; simp [ha, hb]
          · have : ({a, b} : Finset (Fin n)) ∩ U0 = {b} := by ext x; simp [ha, hb]
            rw [this, card_singleton]; simp [ha, hb]
          · have : ({a, b} : Finset (Fin n)) ∩ U0 = ∅ := by ext x; simp [ha, hb]
            rw [this, card_empty]; simp [ha, hb]
        rw [hpair_card e₁ a₁ b₁ (he_mem e₁ (by simp)).2 heq1 hadj1.2.2.ne,
            hpair_card e₂ a₂ b₂ (he_mem e₂ (by simp)).2 heq2 hadj2.2.2.ne,
            hpair_card e₃ a₃ b₃ (he_mem e₃ (by simp)).2 heq3 hadj3.2.2.ne]
        omega
      -- Show hit ω ↔ v ∈ Shit ω!
      have hhit_iff : ∀ ω : ↥U → Fin 3,
          ((a₁ ∈ Xω ω ∨ b₁ ∈ Xω ω) ∧ (a₂ ∈ Xω ω ∨ b₂ ∈ Xω ω) ∧ (a₃ ∈ Xω ω ∨ b₃ ∈ Xω ω)) →
          v ∈ Shit ω := by
        intro ω ⟨hh1, hh2, hh3⟩
        refine mem_filter.mpr ⟨hvS, fun e he => ?_⟩
        rw [hE3] at he; simp only [mem_insert, mem_singleton] at he
        rcases he with rfl | rfl | rfl
        · rw [heq1]; rcases hh1 with h | h
          · exact ⟨a₁, mem_inter.mpr ⟨by simp, h⟩⟩
          · exact ⟨b₁, mem_inter.mpr ⟨by simp, h⟩⟩
        · rw [heq2]; rcases hh2 with h | h
          · exact ⟨a₂, mem_inter.mpr ⟨by simp, h⟩⟩
          · exact ⟨b₂, mem_inter.mpr ⟨by simp, h⟩⟩
        · rw [heq3]; rcases hh3 with h | h
          · exact ⟨a₃, mem_inter.mpr ⟨by simp, h⟩⟩
          · exact ⟨b₃, mem_inter.mpr ⟨by simp, h⟩⟩
      have hloc := local_hit_bound h4 U hU_tri hU_disj pick hpick_mem hpick_inj VM U0
        v a₁ b₁ a₂ b₂ a₃ b₃ hadj1 hadj2 hadj3 hcov
      have hcard_le : (univ.filter (fun ω : ↥U → Fin 3 =>
          (a₁ ∈ Xω ω ∨ b₁ ∈ Xω ω) ∧ (a₂ ∈ Xω ω ∨ b₂ ∈ Xω ω) ∧ (a₃ ∈ Xω ω ∨ b₃ ∈ Xω ω))).card ≤
          (univ.filter (fun ω : ↥U → Fin 3 => v ∈ Shit ω)).card :=
        Finset.card_le_card fun ω hω => mem_filter.mpr ⟨mem_univ _, hhit_iff ω (mem_filter.mp hω).2⟩
      by_cases hU0_0 : inc v U0 = 0
      · have hb0 := hloc.1 (hinc_eq6.symm.trans hU0_0)
        dsimp only at hb0; change 2 * 3 ^ U.card ≤ 27 * (univ.filter (fun ω : ↥U → Fin 3 =>
          (a₁ ∈ Xω ω ∨ b₁ ∈ Xω ω) ∧ (a₂ ∈ Xω ω ∨ b₂ ∈ Xω ω) ∧ (a₃ ∈ Xω ω ∨ b₃ ∈ Xω ω))).card at hb0
        rw [hU0_0, hZ0]; omega
      · have hU0_1 : inc v U0 = 1 := by omega
        have hb1 := hloc.2 (hinc_eq6.symm.trans hU0_1)
        dsimp only at hb1; change 3 ^ U.card ≤ 27 * (univ.filter (fun ω : ↥U → Fin 3 =>
          (a₁ ∈ Xω ω ∨ b₁ ∈ Xω ω) ∧ (a₂ ∈ Xω ω ∨ b₂ ∈ Xω ω) ∧ (a₃ ∈ Xω ω ∨ b₃ ∈ Xω ω))).card at hb1
        rw [hU0_1, hZ0]; omega
    -- Sum hper_v over v ∈ S and apply pigeonhole over ω : ↥U → Fin 3!
    have hsum_all : 6 * S.card * 3 ^ U.card ≤
        (3 * (∑ v ∈ S, inc v U0) + 7 * (∑ v ∈ S, inc v Z)) * 3 ^ U.card +
        3 * 27 * ∑ ω : ↥U → Fin 3, (Shit ω).card := by
      have h1 := Finset.sum_le_sum fun v hv => hper_v v hv
      have hL : ∑ _v ∈ S, 6 * 3 ^ U.card = 6 * S.card * 3 ^ U.card := by simp; ring
      have hR1 : ∑ v ∈ S, (3 * inc v U0 + 7 * inc v Z) * 3 ^ U.card =
          (3 * (∑ v ∈ S, inc v U0) + 7 * (∑ v ∈ S, inc v Z)) * 3 ^ U.card := by
        rw [← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      have hR2 : ∑ v ∈ S, 3 * 27 * (univ.filter (fun ω : ↥U → Fin 3 => v ∈ Shit ω)).card =
          3 * 27 * ∑ ω : ↥U → Fin 3, (Shit ω).card := by
        rw [← Finset.mul_sum]
        congr 1
        simp_rw [Finset.card_filter]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro ω _
        rw [← Finset.card_filter]
        congr 1; ext v; simp only [mem_filter, Shit]; tauto
      rw [hL, Finset.sum_add_distrib, hR1, hR2] at h1
      exact h1
    -- Combine with hcharge_U0 and hinc_Z:
    have hsum_clean : (2 * S.card + 7 * V2.card) * 3 ^ U.card ≤
        (27 * ν + 7 * Z.card) * 3 ^ U.card + ∑ ω : ↥U → Fin 3, 27 * (Shit ω).card := by
      rw [← Finset.mul_sum]
      have h3pow : 0 < 3 ^ U.card := by positivity
      have hmul : 3 * ((2 * S.card + 7 * V2.card) * 3 ^ U.card) ≤
          3 * ((27 * ν + 7 * Z.card) * 3 ^ U.card + 27 * ∑ ω : ↥U → Fin 3, (Shit ω).card) := by
        have hstep1 : 3 * (∑ v ∈ S, inc v U0) + 21 * V2.card ≤ 81 * ν := by omega
        have hstep2 : 7 * (∑ v ∈ S, inc v Z) ≤ 21 * Z.card := by omega
        nlinarith
      omega
    -- Pigeonhole: there exists ω₀ : ↥U → Fin 3 achieving at least the average!
    have hex_ω : ∃ ω₀ : ↥U → Fin 3,
        2 * S.card + 7 * V2.card ≤ 27 * ν + 7 * Z.card + 27 * (Shit ω₀).card := by
      by_contra hall
      push Not at hall
      have hlt : ∑ ω : ↥U → Fin 3, (27 * ν + 7 * Z.card + 27 * (Shit ω).card) <
          ∑ _ω : ↥U → Fin 3, (2 * S.card + 7 * V2.card) := by
        refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun ω _ => hall ω
      have hcard_Ω : (univ : Finset (↥U → Fin 3)).card = 3 ^ U.card := by
        rw [Finset.card_univ, Fintype.card_pi]
        simp only [Fintype.card_fin, Finset.prod_const, Finset.card_univ, Fintype.card_coe]
      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Finset.sum_const, smul_eq_mul, hcard_Ω] at hlt
      nlinarith
    obtain ⟨ω₀, hω₀⟩ := hex_ω
    -- Construct the final transversal X = Xω ω₀ ∪ (S \ Shit ω₀)!
    refine ⟨Xω ω₀ ∪ (S \ Shit ω₀), ?_, ?_, ?_⟩
    · refine union_subset (union_subset (Subset.trans hVM_sub_V' (Subset.trans (filter_subset _ _) sdiff_subset)) ?_)
        (Subset.trans sdiff_subset hS_sub_V)
      intro x hx; obtain ⟨T, _, rfl⟩ := mem_image.mp hx
      exact (mem_sdiff.mp (mem_filter.mp (hUverts_sub_V' (mem_biUnion.mpr ⟨T.val, T.property, hpick_mem T (ω₀ T)⟩))).1).1
    · intro e heE
      by_cases heE' : e ∈ E'
      · let i := eE.symm ⟨e, heE'⟩
        have htri_i : tri i = e := by simp [tri, i]
        by_cases hfi : f i = i
        · have hiU : i ∈ Uidx := mem_filter.mpr ⟨mem_univ _, hfi⟩
          have hTU : tri i ∈ U := mem_image.mpr ⟨i, hiU, rfl⟩
          refine ⟨pick ⟨tri i, hTU⟩ (ω₀ ⟨tri i, hTU⟩), mem_inter.mpr ⟨?_, ?_⟩⟩
          · rw [← htri_i]; exact hpick_mem ⟨tri i, hTU⟩ _
          · exact mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨⟨tri i, hTU⟩, mem_univ _, rfl⟩))
        · rcases lt_or_gt_of_ne hfi with hlt | hlt
          · have hfiM : f i ∈ Mpairs := mem_filter.mpr ⟨mem_univ _, by rw [hf1]; exact hlt⟩
            have hspec := hvmatch_spec ⟨f i, hfiM⟩
            dsimp only at hspec; rw [hf1] at hspec
            refine ⟨vmatch ⟨f i, hfiM⟩, mem_inter.mpr ⟨?_, ?_⟩⟩
            · rw [← htri_i]; exact (mem_inter.mp (mem_inter.mp hspec).1).2
            · exact mem_union_left _ (mem_union_left _ (mem_image.mpr ⟨⟨f i, hfiM⟩, mem_univ _, rfl⟩))
          · have hiM : i ∈ Mpairs := mem_filter.mpr ⟨mem_univ _, hlt⟩
            have hspec := hvmatch_spec ⟨i, hiM⟩
            refine ⟨vmatch ⟨i, hiM⟩, mem_inter.mpr ⟨?_, ?_⟩⟩
            · rw [← htri_i]; exact (mem_inter.mp (mem_inter.mp hspec).1).1
            · exact mem_union_left _ (mem_union_left _ (mem_image.mpr ⟨⟨i, hiM⟩, mem_univ _, rfl⟩))
      · have hnotd : ¬ Disjoint e S := fun hd => heE' (mem_filter.mpr ⟨heE, hd⟩)
        rw [Finset.not_disjoint_iff] at hnotd
        obtain ⟨v, hve, hvS⟩ := hnotd
        by_cases hvhit : v ∈ Shit ω₀
        · obtain ⟨x, hx⟩ := (mem_filter.mp hvhit).2 e (mem_filter.mpr ⟨heE, hve⟩)
          exact ⟨x, mem_inter.mpr ⟨mem_of_mem_erase (mem_inter.mp hx).1, mem_union_left _ (mem_inter.mp hx).2⟩⟩
        · exact ⟨v, mem_inter.mpr ⟨hve, mem_union_right _ (mem_sdiff.mpr ⟨hvS, hvhit⟩)⟩⟩
    · -- Size bound: |X| <= ν + |U| + (|S| - |Shit ω₀|) = m' - ν + |S| - |Shit ω₀|
      have hX_le : (Xω ω₀ ∪ (S \ Shit ω₀)).card ≤ ν + U.card + (S.card - (Shit ω₀).card) := by
        calc (Xω ω₀ ∪ (S \ Shit ω₀)).card
            ≤ (Xω ω₀).card + (S \ Shit ω₀).card := card_union_le _ _
          _ ≤ (VM.card + (univ.image (fun T : ↥U => pick T (ω₀ T))).card) + (S.card - (Shit ω₀).card) := by
              have h1 : (Xω ω₀).card ≤ VM.card + (univ.image (fun T : ↥U => pick T (ω₀ T))).card :=
                card_union_le VM (univ.image (fun T : ↥U => pick T (ω₀ T)))
              have h2 : (S \ Shit ω₀).card = S.card - (Shit ω₀).card :=
                card_sdiff_of_subset (filter_subset _ S)
              omega
          _ ≤ ν + U.card + (S.card - (Shit ω₀).card) := by
              have h3 : (univ.image (fun T : ↥U => pick T (ω₀ T))).card ≤ U.card := by
                calc _ ≤ (univ : Finset ↥U).card := Finset.card_image_le
                  _ = U.card := by rw [Finset.card_univ, Fintype.card_coe]
              rw [hVM_card]; omega
      have hShit_le : (Shit ω₀).card ≤ S.card := card_filter_le _ _
      omega

private lemma transversal_27_7_6 {n : ℕ} {G : SimpleGraph (Fin n)} (h4 : G.CliqueFree 4) :
    ∃ X : Finset (Fin n),
      (∀ a b c : Fin n, G.Adj a b → G.Adj a c → G.Adj b c → a ∈ X ∨ b ∈ X ∨ c ∈ X) ∧
      27 * X.card ≤ 7 * n + 6 * (G.cliqueFinset 3).card := by
  obtain ⟨X, _, hhit, hcard⟩ := transversal_27_7_6_hypergraph h4 univ (G.cliqueFinset 3)
    (fun e he => ⟨he, subset_univ e⟩)
  rw [Finset.card_univ, Fintype.card_fin] at hcard
  refine ⟨X, ?_, hcard⟩
  intro a b c hab hac hbc
  have hcl : ({a, b, c} : Finset (Fin n)) ∈ G.cliqueFinset 3 := by
    rw [SimpleGraph.mem_cliqueFinset_iff]
    refine ⟨?_, ?_⟩
    · intro x hx y hy hxy
      simp only [mem_coe, mem_insert, mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      · exact (hxy rfl).elim
      · exact hab
      · exact hac
      · exact hab.symm
      · exact (hxy rfl).elim
      · exact hbc
      · exact hac.symm
      · exact hbc.symm
      · exact (hxy rfl).elim
    · rw [card_insert_of_notMem (by simp [hab.ne, hac.ne]), card_insert_of_notMem (by simp [hbc.ne]), card_singleton]
  obtain ⟨x, hx⟩ := hhit _ hcl
  have hx1 := (mem_inter.mp hx).1
  have hx2 := (mem_inter.mp hx).2
  simp only [mem_insert, mem_singleton] at hx1
  rcases hx1 with rfl | rfl | rfl
  · exact Or.inl hx2
  · exact Or.inr (Or.inl hx2)
  · exact Or.inr (Or.inr hx2)

private lemma transversal_of_free {n : ℕ} {G : SimpleGraph (Fin n)}
    (S : Finset (Fin n))
    (hTri : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c))
    (hLone : ∀ a ∈ S, ∀ b ∈ S, G.Adj a b → ∃ z, G.Adj z a ∧ G.Adj z b) :
    cliqueTransversalNumber G ≤ n - S.card := by
  have htrans : G.IsCliqueTransversal Sᶜ := by
    intro K ⟨hMax, hCard⟩
    by_contra hnone
    push Not at hnone
    have hKS : K ⊆ S := fun v hv => by
      have := hnone v hv
      simpa using this
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 (by omega : 1 < K.card)
    have hG_ab : G.Adj a b := hMax.prop ha hb hab
    by_cases hK2 : K.card = 2
    · obtain ⟨z, hza, hzb⟩ := hLone a (hKS ha) b (hKS hb) hG_ab
      have hKeq : K = {a, b} := by
        symm
        apply Finset.eq_of_subset_of_card_le
        · intro x hx
          simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        · rw [hK2, card_pair hab]
      have hzK : z ∉ K := by
        rw [hKeq]
        simp only [mem_insert, mem_singleton, not_or]
        exact ⟨hza.ne, hzb.ne⟩
      have hcl : G.IsClique ((insert z K : Finset (Fin n)) : Set (Fin n)) := by
        rw [hKeq]
        intro x hx y hy hxy
        simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
        · exact absurd rfl hxy
        · exact hza
        · exact hzb
        · exact hza.symm
        · exact absurd rfl hxy
        · exact hG_ab
        · exact hzb.symm
        · exact hG_ab.symm
        · exact absurd rfl hxy
      have hle := hMax.le_of_ge hcl (subset_insert z K)
      exact hzK (hle (mem_insert_self z K))
    · have hK3 : 3 ≤ K.card := by omega
      have hpos : 0 < ((K.erase a).erase b).card := by
        rw [card_erase_of_mem (mem_erase.mpr ⟨hab.symm, hb⟩), card_erase_of_mem ha]
        omega
      obtain ⟨c, hc⟩ := card_pos.mp hpos
      have hcb : c ≠ b := (mem_erase.mp hc).1
      have hca : c ≠ a := (mem_erase.mp (mem_erase.mp hc).2).1
      have hcK : c ∈ K := (mem_erase.mp (mem_erase.mp hc).2).2
      exact hTri a (hKS ha) b (hKS hb) c (hKS hcK)
        ⟨hG_ab, hMax.prop ha hcK hca.symm, hMax.prop hb hcK hcb.symm⟩
  refine Nat.sInf_le ⟨Sᶜ, htrans, ?_⟩
  simp [card_compl, Fintype.card_fin]

private lemma de_caen_step {n r : ℕ} (E : Finset (Finset (Fin n)))
    (hE3 : ∀ T ∈ E, T.card = 3) (hr3 : 3 ≤ r) (hrn : r ≤ n) :
    let ind : ℕ → Finset (Finset (Fin n)) :=
      fun s => (univ.powersetCard s).filter (fun S => ∀ T ∈ E, ¬ T ⊆ S)
    r ^ 2 * (ind r).card ^ 2 ≤
      (ind (r - 1)).card *
        ((r + 1) * (r - 2) * (ind (r + 1)).card + (2 * n - r) * (ind r).card) := by
  intro ind
  have hind_sub : ∀ {s : ℕ} {S T : Finset (Fin n)}, S ∈ ind s → T ⊆ S →
      ∀ U ∈ E, ¬ U ⊆ T := fun hS hTS U hU hUT => (mem_filter.mp hS).2 U hU (hUT.trans hTS)
  let deg : Finset (Fin n) → ℕ :=
    fun B => (univ.filter (fun v => v ∉ B ∧ insert v B ∈ ind r)).card
  let m : Finset (Fin n) → ℕ :=
    fun S => (S.filter (fun x => S.erase x ∈ ind r)).card
  have hsum_deg : ∑ B ∈ ind (r - 1), deg B = r * (ind r).card := by
    have h1 : ∑ B ∈ ind (r - 1), deg B =
        ∑ B ∈ ind (r - 1), ((ind r).filter (fun A => B ⊆ A)).card := by
      apply sum_congr rfl
      intro B hB
      have hBc : B.card = r - 1 := (mem_powersetCard.mp (mem_filter.mp hB).1).2
      apply Finset.card_bij (fun v _ => insert v B)
      · intro v hv
        simp only [mem_filter, mem_univ, true_and] at hv ⊢
        exact ⟨hv.2, subset_insert v B⟩
      · intro v₁ hv₁ v₂ hv₂ heq
        simp only [mem_filter, mem_univ, true_and] at hv₁ hv₂
        have h1 : v₁ ∈ insert v₂ B := heq ▸ mem_insert_self v₁ B
        exact (mem_insert.mp h1).resolve_right hv₁.1
      · intro A hA
        simp only [mem_filter] at hA
        have hAc : A.card = r := (mem_powersetCard.mp (mem_filter.mp hA.1).1).2
        have hsd : (A \ B).card = 1 := by
          rw [card_sdiff_of_subset hA.2, hAc, hBc]; omega
        obtain ⟨v, hv⟩ := card_eq_one.mp hsd
        have hvA : v ∈ A := (mem_sdiff.mp (hv ▸ mem_singleton_self v)).1
        have hvB : v ∉ B := (mem_sdiff.mp (hv ▸ mem_singleton_self v)).2
        have hEq : insert v B = A := by
          apply Finset.eq_of_subset_of_card_le
          · exact insert_subset hvA hA.2
          · rw [card_insert_of_notMem hvB, hBc, hAc]; omega
        exact ⟨v, mem_filter.mpr ⟨mem_univ _, hvB, hEq ▸ hA.1⟩, hEq⟩
    rw [h1]
    trans (∑ A ∈ ind r, ((ind (r - 1)).filter (fun B => B ⊆ A)).card)
    · simp_rw [card_eq_sum_ones, sum_filter]
      exact sum_comm
    · calc ∑ A ∈ ind r, ((ind (r - 1)).filter (fun B => B ⊆ A)).card
          = ∑ A ∈ ind r, r := by
            apply sum_congr rfl
            intro A hA
            have hAc : A.card = r := (mem_powersetCard.mp (mem_filter.mp hA).1).2
            have hEq : (ind (r - 1)).filter (fun B => B ⊆ A) = A.powersetCard (r - 1) := by
              ext B
              simp only [ind, mem_filter, mem_powersetCard, subset_univ, true_and]
              constructor
              · intro ⟨⟨hBc, _⟩, hBA⟩; exact ⟨hBA, hBc⟩
              · intro ⟨hBA, hBc⟩; exact ⟨⟨hBc, hind_sub hA hBA⟩, hBA⟩
            rw [hEq, card_powersetCard, hAc]
            rw [← Nat.choose_symm (by omega : r - 1 ≤ r), Nat.sub_sub_self (by omega : 1 ≤ r),
              Nat.choose_one_right]
        _ = r * (ind r).card := by rw [sum_const, smul_eq_mul, mul_comm]
  have hsum_deg2 : ∑ B ∈ ind (r - 1), deg B * (deg B - 1) =
      ∑ S ∈ univ.powersetCard (r + 1), m S * (m S - 1) := by
    let P1 := (ind (r - 1)).sigma fun B =>
      ((univ.filter (fun v => v ∉ B ∧ insert v B ∈ ind r)).offDiag)
    let P2 := (univ.powersetCard (r + 1)).sigma fun S =>
      ((S.filter (fun x => S.erase x ∈ ind r)).offDiag)
    have hcard1 : P1.card = ∑ B ∈ ind (r - 1), deg B * (deg B - 1) := by
      rw [card_sigma]
      apply sum_congr rfl
      intro B _
      rw [offDiag_card]
      change deg B * deg B - deg B = deg B * (deg B - 1)
      cases deg B with
      | zero => simp
      | succ d => simp [Nat.mul_succ]
    have hcard2 : P2.card = ∑ S ∈ univ.powersetCard (r + 1), m S * (m S - 1) := by
      rw [card_sigma]
      apply sum_congr rfl
      intro S _
      rw [offDiag_card]
      change m S * m S - m S = m S * (m S - 1)
      cases m S with
      | zero => simp
      | succ d => simp [Nat.mul_succ]
    rw [← hcard1, ← hcard2]
    apply Finset.card_bij (fun p _ => ⟨insert p.2.1 (insert p.2.2 p.1), (p.2.1, p.2.2)⟩)
    · intro ⟨B, u, v⟩ hp
      simp only [P1, mem_sigma, mem_offDiag, mem_filter, mem_univ, true_and] at hp
      rcases hp with ⟨hB, ⟨huB, huI⟩, ⟨hvB, hvI⟩, huv⟩
      have hBc : B.card = r - 1 := (mem_powersetCard.mp (mem_filter.mp hB).1).2
      have hSc : (insert u (insert v B)).card = r + 1 := by
        rw [card_insert_of_notMem (by simp [huv, huB]), card_insert_of_notMem hvB, hBc]; omega
      have he1 : (insert u (insert v B)).erase u = insert v B := by
        rw [erase_insert (by simp [huv, huB])]
      have he2 : (insert u (insert v B)).erase v = insert u B := by
        rw [insert_comm, erase_insert (by simp [Ne.symm huv, hvB])]
      simp only [P2, mem_sigma, mem_powersetCard, subset_univ, true_and, mem_offDiag, mem_filter]
      exact ⟨hSc, ⟨mem_insert_self u _, by rw [he1]; exact hvI⟩,
        ⟨mem_insert_of_mem (mem_insert_self v B), by rw [he2]; exact huI⟩, huv⟩
    · intro ⟨B₁, u₁, v₁⟩ hp₁ ⟨B₂, u₂, v₂⟩ hp₂ heq
      simp only [Sigma.mk.inj_iff, heq_eq_eq, Prod.mk.injEq] at heq
      rcases heq with ⟨hS, rfl, rfl⟩
      simp only [P1, mem_sigma, mem_offDiag, mem_filter, mem_univ, true_and] at hp₁ hp₂
      have hB1 : ((insert u₁ (insert v₁ B₁)).erase u₁).erase v₁ = B₁ := by
        rw [erase_insert (by simp [hp₁.2.2.2, hp₁.2.1.1]), erase_insert hp₁.2.2.1.1]
      have hB2 : ((insert u₁ (insert v₁ B₂)).erase u₁).erase v₁ = B₂ := by
        rw [erase_insert (by simp [hp₂.2.2.2, hp₂.2.1.1]), erase_insert hp₂.2.2.1.1]
      have hBeq : B₁ = B₂ := by rw [← hB1, ← hB2, hS]
      subst hBeq; rfl
    · intro ⟨S, u, v⟩ hp
      simp only [P2, mem_sigma, mem_powersetCard, subset_univ, true_and, mem_offDiag, mem_filter] at hp
      rcases hp with ⟨hSc, ⟨huS, huI⟩, ⟨hvS, hvI⟩, huv⟩
      let B := (S.erase u).erase v
      have hBc : B.card = r - 1 := by
        rw [card_erase_of_mem (mem_erase.mpr ⟨Ne.symm huv, hvS⟩), card_erase_of_mem huS, hSc]
        omega
      have hB_ind : B ∈ ind (r - 1) :=
        mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, hBc⟩,
          hind_sub huI (erase_subset v (S.erase u))⟩
      have hvB : v ∉ B := notMem_erase v (S.erase u)
      have huB : u ∉ B := fun h => notMem_erase u S (erase_subset v _ h)
      have h1 : insert v B = S.erase u := insert_erase (mem_erase.mpr ⟨Ne.symm huv, hvS⟩)
      have h2 : insert u B = S.erase v := by
        rw [show B = (S.erase v).erase u from erase_right_comm]
        exact insert_erase (mem_erase.mpr ⟨huv, huS⟩)
      have hS_eq : insert u (insert v B) = S := by
        rw [h1, insert_erase huS]
      refine ⟨⟨B, u, v⟩, ?_, ?_⟩
      · simp only [P1, mem_sigma, mem_offDiag, mem_filter, mem_univ, true_and]
        exact ⟨hB_ind, ⟨huB, h2 ▸ hvI⟩, ⟨hvB, h1 ▸ huI⟩, huv⟩
      · simp [hS_eq]
  have hsum_m : ∑ S ∈ univ.powersetCard (r + 1), m S = (n - r) * (ind r).card := by
    have h1 : ∑ S ∈ univ.powersetCard (r + 1), m S =
        ∑ S ∈ univ.powersetCard (r + 1), ((ind r).filter (fun A => A ⊆ S)).card := by
      apply sum_congr rfl
      intro S hS
      have hSc : S.card = r + 1 := (mem_powersetCard.mp hS).2
      apply Finset.card_bij (fun x _ => S.erase x)
      · intro x hx
        simp only [mem_filter] at hx ⊢
        exact ⟨hx.2, erase_subset x S⟩
      · intro x₁ hx₁ x₂ hx₂ heq
        simp only [mem_filter] at hx₁ hx₂
        by_contra hne
        have h1 : x₁ ∈ S.erase x₂ := mem_erase.mpr ⟨hne, hx₁.1⟩
        rw [← heq] at h1
        exact notMem_erase x₁ S h1
      · intro A hA
        simp only [mem_filter] at hA
        have hAc : A.card = r := (mem_powersetCard.mp (mem_filter.mp hA.1).1).2
        have hsd : (S \ A).card = 1 := by rw [card_sdiff_of_subset hA.2, hSc, hAc]; omega
        obtain ⟨x, hx⟩ := card_eq_one.mp hsd
        have hxS : x ∈ S := (mem_sdiff.mp (hx ▸ mem_singleton_self x)).1
        have hxA : x ∉ A := (mem_sdiff.mp (hx ▸ mem_singleton_self x)).2
        have hEq : S.erase x = A := by
          symm
          apply Finset.eq_of_subset_of_card_le
          · intro y hy; exact mem_erase.mpr ⟨fun h => hxA (h ▸ hy), hA.2 hy⟩
          · rw [card_erase_of_mem hxS, hSc, hAc]; omega
        exact ⟨x, mem_filter.mpr ⟨hxS, hEq ▸ hA.1⟩, hEq⟩
    rw [h1]
    trans (∑ A ∈ ind r, ((univ.powersetCard (r + 1)).filter (fun S => A ⊆ S)).card)
    · simp_rw [card_eq_sum_ones, sum_filter]
      exact sum_comm
    · calc ∑ A ∈ ind r, ((univ.powersetCard (r + 1)).filter (fun S => A ⊆ S)).card
          = ∑ A ∈ ind r, (n - r) := by
            apply sum_congr rfl
            intro A hA
            have hAc : A.card = r := (mem_powersetCard.mp (mem_filter.mp hA).1).2
            rw [show n - r = Aᶜ.card by simp [card_compl, Fintype.card_fin, hAc]]
            symm
            apply Finset.card_bij (fun v _ => insert v A)
            · intro v hv
              have hvA : v ∉ A := mem_compl.mp hv
              simp only [mem_filter, mem_powersetCard, subset_univ, true_and]
              exact ⟨by rw [card_insert_of_notMem hvA, hAc], subset_insert v A⟩
            · intro v₁ hv₁ v₂ hv₂ heq
              have hv₁A : v₁ ∉ A := mem_compl.mp hv₁
              exact (mem_insert.mp (heq ▸ mem_insert_self v₁ A)).resolve_right hv₁A
            · intro S hS
              simp only [mem_filter, mem_powersetCard, subset_univ, true_and] at hS
              have hsd : (S \ A).card = 1 := by rw [card_sdiff_of_subset hS.2, hS.1, hAc]; omega
              obtain ⟨v, hv⟩ := card_eq_one.mp hsd
              have hvS : v ∈ S := (mem_sdiff.mp (hv ▸ mem_singleton_self v)).1
              have hvA : v ∉ A := (mem_sdiff.mp (hv ▸ mem_singleton_self v)).2
              refine ⟨v, mem_compl.mpr hvA, ?_⟩
              apply Finset.eq_of_subset_of_card_le (insert_subset hvS hS.2)
              rw [card_insert_of_notMem hvA, hAc, hS.1]
        _ = (n - r) * (ind r).card := by rw [sum_const, smul_eq_mul, mul_comm]
  have hsplit_sub : ind (r + 1) ⊆ univ.powersetCard (r + 1) := filter_subset _ _
  have hm_ind : ∀ S ∈ ind (r + 1), m S = r + 1 := by
    intro S hS
    have hSc : S.card = r + 1 := (mem_powersetCard.mp (mem_filter.mp hS).1).2
    have hEq : S.filter (fun x => S.erase x ∈ ind r) = S := by
      apply filter_true_of_mem
      intro x hx
      exact mem_filter.mpr ⟨mem_powersetCard.mpr
        ⟨subset_univ _, by rw [card_erase_of_mem hx, hSc]; omega⟩, hind_sub hS (erase_subset x S)⟩
    rw [show m S = (S.filter (fun x => S.erase x ∈ ind r)).card from rfl, hEq, hSc]
  have hm_bad : ∀ S ∈ (univ.powersetCard (r + 1)) \ ind (r + 1), m S ≤ 3 := by
    intro S hS
    obtain ⟨hSp, hnotI⟩ := mem_sdiff.mp hS
    have hT : ∃ T ∈ E, T ⊆ S := by
      by_contra h
      push Not at h
      exact hnotI (mem_filter.mpr ⟨hSp, h⟩)
    obtain ⟨T, hTE, hTS⟩ := hT
    have hsub : S.filter (fun x => S.erase x ∈ ind r) ⊆ T := by
      intro x hx
      by_contra hxT
      have hTsub : T ⊆ S.erase x := fun y hy => mem_erase.mpr ⟨fun h => hxT (h ▸ hy), hTS hy⟩
      exact (mem_filter.mp (mem_filter.mp hx).2).2 T hTE hTsub
    exact (card_le_card hsub).trans (hE3 T hTE).le
  have hsum_m_split :
      (r + 1) * (ind (r + 1)).card +
        ∑ S ∈ (univ.powersetCard (r + 1)) \ ind (r + 1), m S =
      (n - r) * (ind r).card := by
    rw [← hsum_m, ← sum_sdiff hsplit_sub, add_comm]
    congr 1
    symm
    calc ∑ S ∈ ind (r + 1), m S = ∑ _ ∈ ind (r + 1), (r + 1) := sum_congr rfl hm_ind
      _ = (r + 1) * (ind (r + 1)).card := by rw [sum_const, smul_eq_mul, mul_comm]
  have hsum_m2_le :
      ∑ S ∈ univ.powersetCard (r + 1), m S * (m S - 1) ≤
      (r + 1) * r * (ind (r + 1)).card +
        2 * ∑ S ∈ (univ.powersetCard (r + 1)) \ ind (r + 1), m S := by
    rw [← sum_sdiff hsplit_sub, add_comm]
    apply add_le_add
    · apply le_of_eq
      calc ∑ S ∈ ind (r + 1), m S * (m S - 1)
          = ∑ _ ∈ ind (r + 1), ((r + 1) * r) := by
            apply sum_congr rfl
            intro S hS
            rw [hm_ind S hS, Nat.add_sub_cancel]
        _ = (r + 1) * r * (ind (r + 1)).card := by rw [sum_const, smul_eq_mul, mul_comm]
    · rw [mul_sum]
      apply sum_le_sum
      intro S hS
      have hle := hm_bad S hS
      rcases (by omega : m S = 0 ∨ m S = 1 ∨ m S = 2 ∨ m S = 3) with h | h | h | h <;> simp [h]
  have hdeg2_bound :
      ∑ B ∈ ind (r - 1), deg B * (deg B - 1) ≤
      (r + 1) * (r - 2) * (ind (r + 1)).card + 2 * (n - r) * (ind r).card := by
    rw [hsum_deg2]
    have h1 : (r + 1) * r = (r + 1) * (r - 2) + 2 * (r + 1) := by
      calc (r + 1) * r = (r + 1) * ((r - 2) + 2) := by congr 1; omega
        _ = (r + 1) * (r - 2) + 2 * (r + 1) := by ring
    nlinarith [hsum_m_split, hsum_m2_le]
  have hsum_sq : ∑ B ∈ ind (r - 1), deg B ^ 2 =
      ∑ B ∈ ind (r - 1), deg B * (deg B - 1) + ∑ B ∈ ind (r - 1), deg B := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro B _
    cases deg B with
    | zero => simp
    | succ d => simp only [Nat.add_sub_cancel]; ring
  have hcs : (∑ B ∈ ind (r - 1), deg B) ^ 2 ≤
      (ind (r - 1)).card * ∑ B ∈ ind (r - 1), deg B ^ 2 := by
    have h := sq_sum_le_card_mul_sum_sq (s := ind (r - 1)) (f := fun B => (deg B : ℤ))
    exact_mod_cast h
  have h1 : 2 * (n - r) + r = 2 * n - r := by omega
  have h2 : ∑ B ∈ ind (r - 1), deg B ^ 2 ≤
      (r + 1) * (r - 2) * (ind (r + 1)).card + (2 * n - r) * (ind r).card := by
    rw [hsum_sq, hsum_deg]
    nlinarith [hdeg2_bound, h1]
  have h3 : (r * (ind r).card) ^ 2 = r ^ 2 * (ind r).card ^ 2 := by ring
  rw [hsum_deg, h3] at hcs
  exact hcs.trans (Nat.mul_le_mul_left _ h2)

private lemma de_caen_hypergraph {n k : ℕ} (E : Finset (Finset (Fin n)))
    (hE3 : ∀ T ∈ E, T.card = 3) (hk2 : 2 ≤ k) (hkn : k ≤ n)
    (hno : ∀ S : Finset (Fin n), S.card = k + 1 → ∃ T ∈ E, T ⊆ S) :
    n * (n - 1) * (n - k) ≤ 3 * k * (k - 1) * E.card := by
  by_cases hnk : n = k
  · subst hnk; simp
  have hk_lt_n : k < n := lt_of_le_of_ne hkn (Ne.symm hnk)
  have hn3 : 3 ≤ n := by omega
  let ind : ℕ → Finset (Finset (Fin n)) :=
    fun r => (univ.powersetCard r).filter (fun S => ∀ T ∈ E, ¬ T ⊆ S)
  have hind_sub : ∀ {r : ℕ} {S T : Finset (Fin n)}, S ∈ ind r → T ⊆ S →
      ∀ U ∈ E, ¬ U ⊆ T := fun hS hTS U hU hUT => (mem_filter.mp hS).2 U hU (hUT.trans hTS)
  have hN2 : (ind 2).card = n.choose 2 := by
    have hEq : ind 2 = univ.powersetCard 2 := by
      ext S
      simp only [ind, mem_filter, mem_powersetCard, subset_univ, true_and, and_iff_left_iff_imp]
      intro hSc T hT hTS
      have := card_le_card hTS
      rw [hE3 T hT, hSc] at this
      omega
    rw [hEq, card_powersetCard, card_univ, Fintype.card_fin]
  have hN3 : (ind 3).card + E.card = n.choose 3 := by
    have hEsub : E ⊆ univ.powersetCard 3 := fun T hT =>
      mem_powersetCard.mpr ⟨subset_univ T, hE3 T hT⟩
    have hEq : ind 3 = (univ.powersetCard 3) \ E := by
      ext S
      simp only [ind, mem_filter, mem_sdiff, mem_powersetCard, subset_univ, true_and]
      constructor
      · intro ⟨hSc, hnoT⟩
        exact ⟨hSc, fun hSE => hnoT S hSE Subset.rfl⟩
      · intro ⟨hSc, hnotE⟩
        refine ⟨hSc, fun T hT hTS => hnotE ?_⟩
        rwa [Finset.eq_of_subset_of_card_le hTS (by rw [hE3 T hT, hSc])] at hT
    rw [hEq, card_sdiff_add_card_eq_card hEsub, card_powersetCard, card_univ, Fintype.card_fin]
  have hNk1 : (ind (k + 1)).card = 0 := by
    rw [card_eq_zero, eq_empty_iff_forall_notMem]
    intro S hS
    obtain ⟨hSc, hnoT⟩ := mem_filter.mp hS
    obtain ⟨T, hT, hTS⟩ := hno S (mem_powersetCard.mp hSc).2
    exact hnoT T hT hTS
  let N : ℕ → ℚ := fun r => ((ind r).card : ℚ)
  let Phi : ℕ → ℚ := fun r =>
    ((r : ℚ) / (((r : ℚ) - 1) * ((r : ℚ) - 2))) * (N r / N (r - 1))
  have hstep : ∀ r, 3 ≤ r → r ≤ k →
      Phi r - Phi (r + 1) ≤ (2 * (n : ℚ) - (r : ℚ)) / ((r : ℚ) * ((r : ℚ) - 1) * ((r : ℚ) - 2)) := by
    intro r hr3 hrk
    by_cases hNr0 : (ind r).card = 0
    · have hNrq : N r = 0 := by dsimp only [N]; rw [hNr0]; norm_num
      have hP1 : Phi r = 0 := by dsimp only [Phi]; rw [hNrq, zero_div, mul_zero]
      have hP2 : Phi (r + 1) = 0 := by
        dsimp only [Phi]; rw [Nat.add_sub_cancel, hNrq, div_zero, mul_zero]
      rw [hP1, hP2, sub_zero]
      apply div_nonneg
      · have : (r : ℚ) ≤ 2 * (n : ℚ) := by exact_mod_cast (by omega : r ≤ 2 * n)
        linarith
      · have hrq : (3 : ℚ) ≤ r := by exact_mod_cast hr3
        have h0 : (0 : ℚ) ≤ (r : ℚ) := by linarith
        have h1 : (0 : ℚ) ≤ (r : ℚ) - 1 := by linarith
        have h2 : (0 : ℚ) ≤ (r : ℚ) - 2 := by linarith
        positivity
    have hNr_pos : 0 < (ind r).card := Nat.pos_of_ne_zero hNr0
    have hNr1_pos : 0 < (ind (r - 1)).card := by
      obtain ⟨A, hA⟩ := card_pos.mp hNr_pos
      have hAc : A.card = r := (mem_powersetCard.mp (mem_filter.mp hA).1).2
      obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < A.card)
      refine card_pos.mpr ⟨A.erase x, mem_filter.mpr ⟨mem_powersetCard.mpr
        ⟨subset_univ _, by rw [card_erase_of_mem hx, hAc]⟩, hind_sub hA (erase_subset x A)⟩⟩
    have hnat : r ^ 2 * (ind r).card ^ 2 ≤
        (ind (r - 1)).card *
          ((r + 1) * (r - 2) * (ind (r + 1)).card + (2 * n - r) * (ind r).card) :=
      de_caen_step E hE3 hr3 (by omega)
    have hq : ((r : ℚ) ^ 2) * (N r) ^ 2 ≤
        N (r - 1) * (((r : ℚ) + 1) * ((r : ℚ) - 2) * N (r + 1) +
          (2 * (n : ℚ) - (r : ℚ)) * N r) := by
      have hr2 : (2 : ℕ) ≤ r := by omega
      have hr2n : r ≤ 2 * n := by omega
      have hcast : (((r ^ 2 * (ind r).card ^ 2 : ℕ) : ℚ)) ≤
          (((ind (r - 1)).card *
            ((r + 1) * (r - 2) * (ind (r + 1)).card + (2 * n - r) * (ind r).card) : ℕ) : ℚ) := by
        exact_mod_cast hnat
      push_cast [Nat.cast_sub hr2, Nat.cast_sub hr2n] at hcast
      simpa [N] using hcast
    have hNr_q : (0 : ℚ) < N r := by dsimp only [N]; exact_mod_cast hNr_pos
    have hNr1_q : (0 : ℚ) < N (r - 1) := by dsimp only [N]; exact_mod_cast hNr1_pos
    have hrq : (3 : ℚ) ≤ r := by exact_mod_cast hr3
    have hr0 : (0 : ℚ) < (r : ℚ) := by linarith
    have hr1 : (0 : ℚ) < (r : ℚ) - 1 := by linarith
    have hr2 : (0 : ℚ) < (r : ℚ) - 2 := by linarith
    have hden_pos : (0 : ℚ) < N (r - 1) * N r * (r : ℚ) * ((r : ℚ) - 1) * ((r : ℚ) - 2) := by
      positivity
    have hPhi_r : Phi r = ((r : ℚ) / (((r : ℚ) - 1) * ((r : ℚ) - 2))) * (N r / N (r - 1)) := rfl
    have hPhi_r1 : Phi (r + 1) =
        (((r : ℚ) + 1) / ((r : ℚ) * ((r : ℚ) - 1))) * (N (r + 1) / N r) := by
      dsimp only [Phi]
      rw [Nat.add_sub_cancel]
      push_cast
      ring
    rw [hPhi_r, hPhi_r1, sub_le_iff_le_add]
    have hne1 : (r : ℚ) ≠ 0 := ne_of_gt hr0
    have hne2 : (r : ℚ) - 1 ≠ 0 := ne_of_gt hr1
    have hne3 : (r : ℚ) - 2 ≠ 0 := ne_of_gt hr2
    have hne4 : N (r - 1) ≠ 0 := ne_of_gt hNr1_q
    have hne5 : N r ≠ 0 := ne_of_gt hNr_q
    rw [← sub_nonneg]
    have hnum : (0 : ℚ) ≤
        (N (r - 1) * (((r : ℚ) + 1) * ((r : ℚ) - 2) * N (r + 1) +
          (2 * (n : ℚ) - (r : ℚ)) * N r) - (r : ℚ) ^ 2 * (N r) ^ 2) /
          (N (r - 1) * N r * (r : ℚ) * ((r : ℚ) - 1) * ((r : ℚ) - 2)) :=
      div_nonneg (by linarith) hden_pos.le
    convert hnum using 1
    field_simp
    ring
  have htele : ∀ m, 2 ≤ m → m ≤ k →
      Phi 3 - Phi (m + 1) ≤ ((n : ℚ) - 2) / 2 - ((n : ℚ) - (m : ℚ)) / ((m : ℚ) * ((m : ℚ) - 1)) := by
    intro m hm2
    induction m with
    | zero => omega
    | succ m ih =>
      intro hmk
      by_cases hm2' : m = 1
      · subst hm2'
        have : Phi 3 - Phi (1 + 1 + 1) = 0 := by norm_num
        rw [this]
        have : ((n : ℚ) - 2) / 2 - ((n : ℚ) - ((1 + 1 : ℕ) : ℚ)) /
            (((1 + 1 : ℕ) : ℚ) * (((1 + 1 : ℕ) : ℚ) - 1)) = 0 := by
          push_cast; ring
        linarith
      · have hm_ge2 : 2 ≤ m := by omega
        have hprev := ih hm_ge2 (by omega)
        have hcur := hstep (m + 1) (by omega) hmk
        have hmq : (2 : ℚ) ≤ m := by exact_mod_cast hm_ge2
        have hne1 : (m : ℚ) ≠ 0 := by linarith
        have hne2 : (m : ℚ) - 1 ≠ 0 := by linarith
        have hne3 : (m : ℚ) + 1 ≠ 0 := by linarith
        have hid : (((n : ℚ) - 2) / 2 - ((n : ℚ) - (m : ℚ)) / ((m : ℚ) * ((m : ℚ) - 1))) +
            (2 * (n : ℚ) - ((m + 1 : ℕ) : ℚ)) /
              (((m + 1 : ℕ) : ℚ) * (((m + 1 : ℕ) : ℚ) - 1) * (((m + 1 : ℕ) : ℚ) - 2)) =
            ((n : ℚ) - 2) / 2 -
              ((n : ℚ) - ((m + 1 : ℕ) : ℚ)) / (((m + 1 : ℕ) : ℚ) * (((m + 1 : ℕ) : ℚ) - 1)) := by
          push_cast
          rw [show (m : ℚ) + 1 - 1 = (m : ℚ) by ring,
              show (m : ℚ) + 1 - 2 = (m : ℚ) - 1 by ring]
          field_simp
          ring
        linarith
  have hfinal := htele k hk2 le_rfl
  have hPhik : Phi (k + 1) = 0 := by
    dsimp only [Phi, N]; rw [hNk1]; norm_num
  rw [hPhik, sub_zero] at hfinal
  have hN2q : N 2 = (n : ℚ) * ((n : ℚ) - 1) / 2 := by
    simp only [N, hN2, Nat.choose_two_right]
    have h1 : 1 ≤ n := by omega
    have hdiv : 2 ∣ n * (n - 1) := by
      rcases Nat.even_or_odd n with ⟨c, rfl⟩ | ⟨c, rfl⟩
      · exact ⟨c * (c + c - 1), by ring⟩
      · exact ⟨(2 * c + 1) * c, by simp; ring⟩
    rw [Nat.cast_div hdiv (by norm_num)]
    push_cast [Nat.cast_sub h1]
    ring
  have hN3q : N 3 = (n : ℚ) * ((n : ℚ) - 1) * ((n : ℚ) - 2) / 6 - (E.card : ℚ) := by
    have hch3 : (n.choose 3 : ℚ) = (n : ℚ) * ((n : ℚ) - 1) * ((n : ℚ) - 2) / 6 := by
      have hfact : n.choose 3 * 6 = n * (n - 1) * (n - 2) := by
        have h := Nat.descFactorial_eq_factorial_mul_choose n 3
        simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.factorial_succ,
          Nat.factorial_zero, Nat.sub_zero, mul_one] at h
        have h' : n * (n - 1) * (n - 2) = (n - 2) * ((n - 1) * n) := by ring
        linarith
      have hcast : ((n.choose 3 * 6 : ℕ) : ℚ) = ((n * (n - 1) * (n - 2) : ℕ) : ℚ) := by
        exact_mod_cast hfact
      push_cast [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub (by omega : 2 ≤ n)] at hcast
      linarith
    have hcast : ((ind 3).card : ℚ) + (E.card : ℚ) = (n.choose 3 : ℚ) := by
      exact_mod_cast hN3
    simp only [N]
    linarith
  have hnq : (3 : ℚ) ≤ n := by exact_mod_cast hn3
  have hkq : (2 : ℚ) ≤ k := by exact_mod_cast hk2
  have hPhi3 : Phi 3 = ((n : ℚ) - 2) / 2 - 3 * (E.card : ℚ) / ((n : ℚ) * ((n : ℚ) - 1)) := by
    dsimp only [Phi]
    rw [show (3 - 1 : ℕ) = 2 by rfl, hN2q, hN3q]
    have hne1 : (n : ℚ) ≠ 0 := by linarith
    have hne2 : (n : ℚ) - 1 ≠ 0 := by linarith
    push_cast
    field_simp
    ring
  rw [hPhi3] at hfinal
  have hratio : ((n : ℚ) - (k : ℚ)) / ((k : ℚ) * ((k : ℚ) - 1)) ≤
      3 * (E.card : ℚ) / ((n : ℚ) * ((n : ℚ) - 1)) := by linarith
  have hpos1 : (0 : ℚ) < (k : ℚ) * ((k : ℚ) - 1) := by nlinarith
  have hpos2 : (0 : ℚ) < (n : ℚ) * ((n : ℚ) - 1) := by nlinarith
  have hcross : (n : ℚ) * ((n : ℚ) - 1) * ((n : ℚ) - (k : ℚ)) ≤
      3 * (k : ℚ) * ((k : ℚ) - 1) * (E.card : ℚ) := by
    rw [div_le_div_iff₀ hpos1 hpos2] at hratio
    linarith
  have hcast : ((n * (n - 1) * (n - k) : ℕ) : ℚ) ≤ ((3 * k * (k - 1) * E.card : ℕ) : ℚ) := by
    push_cast [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub hkn,
      Nat.cast_sub (by omega : 1 ≤ k)]
    linarith
  exact_mod_cast hcast

private lemma card_filter_add_not {α : Type*} (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter (fun x => ¬ p x)).card = s.card := by
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr (fun _ _ hp hnp => hnp hp))]
  congr 1
  ext x
  simp only [mem_union, mem_filter]
  tauto

private lemma sum_filter_adj_even {m : ℕ} (G : SimpleGraph (Fin m)) (S : Finset (Fin m)) :
    Even (∑ v ∈ S, (S.filter (G.Adj v)).card) := by
  let P := (S ×ˢ S).filter (fun p => G.Adj p.1 p.2)
  have hcard : ∑ v ∈ S, (S.filter (G.Adj v)).card = P.card := by
    rw [Finset.card_filter, Finset.sum_product]
    apply Finset.sum_congr rfl
    intro v _
    rw [Finset.card_filter]
  rw [hcard]
  let P1 := P.filter (fun p => p.1.val < p.2.val)
  let P2 := P.filter (fun p => p.2.val < p.1.val)
  have hdisj : Disjoint P1 P2 := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have h1 := (mem_filter.mp hp1).2
    have h2 := (mem_filter.mp hp2).2
    omega
  have hunion : P1 ∪ P2 = P := by
    ext p
    simp only [P1, P2, mem_union, mem_filter]
    constructor
    · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
    · intro hp
      have hadj : G.Adj p.1 p.2 := (mem_filter.mp hp).2
      have hne : p.1.val ≠ p.2.val := fun h => hadj.ne (Fin.ext h)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inl ⟨hp, hlt⟩
      · exact Or.inr ⟨hp, hgt⟩
  have hbij : P1.card = P2.card := by
    apply Finset.card_bij (fun p _ => (p.2, p.1))
    · intro p hp
      simp only [P1, P2, P, mem_filter, mem_product] at hp ⊢
      exact ⟨⟨⟨hp.1.1.2, hp.1.1.1⟩, hp.1.2.symm⟩, hp.2⟩
    · intro p₁ _ p₂ _ heq
      cases p₁; cases p₂; simp only [Prod.mk.injEq] at heq; exact Prod.ext heq.2 heq.1
    · intro p hp
      refine ⟨(p.2, p.1), ?_, by simp⟩
      simp only [P1, P2, P, mem_filter, mem_product] at hp ⊢
      exact ⟨⟨⟨hp.1.1.2, hp.1.1.1⟩, hp.1.2.symm⟩, hp.2⟩
  rw [← hunion, Finset.card_union_of_disjoint hdisj, hbij]
  exact ⟨P2.card, rfl⟩

private lemma no_tri_of_adj_cliqueFree4 {m : ℕ} {G : SimpleGraph (Fin m)}
    (h4 : G.CliqueFree 4) (v : Fin m) {S : Finset (Fin m)}
    (hS : ∀ x ∈ S, G.Adj v x) :
    ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c) := by
  intro a ha b hb c hc ⟨hab, hac, hbc⟩
  have hva := hS a ha
  have hvb := hS b hb
  have hvc := hS c hc
  apply h4 {v, a, b, c}
  refine ⟨?_, ?_⟩
  · intro x hx y hy hxy
    simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl
    · exact absurd rfl hxy
    · exact hva
    · exact hvb
    · exact hvc
    · exact hva.symm
    · exact absurd rfl hxy
    · exact hab
    · exact hac
    · exact hvb.symm
    · exact hab.symm
    · exact absurd rfl hxy
    · exact hbc
    · exact hvc.symm
    · exact hac.symm
    · exact hbc.symm
    · exact absurd rfl hxy
  · rw [card_insert_of_notMem (by simp [hva.ne, hvb.ne, hvc.ne]),
      card_insert_of_notMem (by simp [hab.ne, hac.ne]), card_pair hbc.ne]

private lemma ramsey_4_1 {m : ℕ} (G : SimpleGraph (Fin m)) (S : Finset (Fin m))
    (hS : 1 ≤ S.card) :
    ∃ I ⊆ S, I.card = 1 ∧ ∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj a b := by
  obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  refine ⟨{v}, singleton_subset_iff.mpr hv, card_singleton v, ?_⟩
  intro a ha b hb
  rw [mem_singleton.mp ha, mem_singleton.mp hb]
  exact G.loopless.irrefl _

private lemma ramsey_4_2 {m : ℕ} {G : SimpleGraph (Fin m)} (h4 : G.CliqueFree 4)
    (S : Finset (Fin m)) (hS : 4 ≤ S.card) :
    ∃ I ⊆ S, I.card = 2 ∧ ∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj a b := by
  by_contra hno
  push Not at hno
  obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq hS
  apply h4 T
  refine ⟨?_, hTcard⟩
  intro a ha b hb hab
  by_contra hna
  have hsub : ({a, b} : Finset (Fin m)) ⊆ S := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hTS ha
    · exact hTS hb
  obtain ⟨x, hx, y, hy, hxy⟩ := hno {a, b} hsub (card_pair hab)
  simp only [mem_insert, mem_singleton] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact G.loopless.irrefl _ hxy
  · exact hna hxy
  · exact hna hxy.symm
  · exact G.loopless.irrefl _ hxy

private lemma ramsey_3_3 {m : ℕ} {G : SimpleGraph (Fin m)} (S : Finset (Fin m))
    (h3 : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c))
    (hS : 6 ≤ S.card) :
    ∃ I ⊆ S, I.card = 3 ∧ ∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj a b := by
  obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  let N := (S.erase v).filter (G.Adj v)
  let M := (S.erase v).filter (fun u => ¬ G.Adj v u)
  have hNM : N.card + M.card = S.card - 1 := by
    rw [card_filter_add_not, card_erase_of_mem hv]
  by_cases hN : 3 ≤ N.card
  · obtain ⟨I, hIN, hIcard⟩ := Finset.exists_subset_card_eq hN
    refine ⟨I, hIN.trans ((filter_subset _ _).trans (erase_subset _ _)), hIcard, ?_⟩
    intro a ha b hb hab
    have haN := mem_filter.mp (hIN ha)
    have hbN := mem_filter.mp (hIN hb)
    exact h3 v hv a (mem_of_mem_erase haN.1) b (mem_of_mem_erase hbN.1) ⟨haN.2, hbN.2, hab⟩
  · have hM : 3 ≤ M.card := by omega
    by_cases hne : ∃ a ∈ M, ∃ b ∈ M, a ≠ b ∧ ¬ G.Adj a b
    · obtain ⟨a, ha, b, hb, hab, hnab⟩ := hne
      have haM := mem_filter.mp ha
      have hbM := mem_filter.mp hb
      have hva : v ≠ a := (mem_erase.mp haM.1).1.symm
      have hvb : v ≠ b := (mem_erase.mp hbM.1).1.symm
      refine ⟨{v, a, b}, ?_, ?_, ?_⟩
      · intro x hx
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact hv
        · exact mem_of_mem_erase haM.1
        · exact mem_of_mem_erase hbM.1
      · rw [card_insert_of_notMem (by simp [hva, hvb]), card_pair hab]
      · intro x hx y hy hxy
        simp only [mem_insert, mem_singleton] at hx hy
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
        · exact G.loopless.irrefl _ hxy
        · exact haM.2 hxy
        · exact hbM.2 hxy
        · exact haM.2 hxy.symm
        · exact G.loopless.irrefl _ hxy
        · exact hnab hxy
        · exact hbM.2 hxy.symm
        · exact hnab hxy.symm
        · exact G.loopless.irrefl _ hxy
    · push Not at hne
      obtain ⟨T, hTM, hTcard⟩ := Finset.exists_subset_card_eq hM
      obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ :
          ∃ a ∈ T, ∃ b ∈ T, ∃ c ∈ T, a ≠ b ∧ a ≠ c ∧ b ≠ c := by
        obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
        obtain ⟨b, hb⟩ := Finset.card_pos.mp (by rw [card_erase_of_mem ha]; omega : 0 < (T.erase a).card)
        obtain ⟨c, hc⟩ := Finset.card_pos.mp
          (by rw [card_erase_of_mem hb, card_erase_of_mem ha]; omega : 0 < ((T.erase a).erase b).card)
        exact ⟨a, ha, b, mem_of_mem_erase hb, c, mem_of_mem_erase (mem_of_mem_erase hc),
          (mem_erase.mp hb).1.symm, (mem_erase.mp (mem_of_mem_erase hc)).1.symm,
          (mem_erase.mp hc).1.symm⟩
      have haM := hTM ha; have hbM := hTM hb; have hcM := hTM hc
      exact (h3 a (mem_of_mem_erase (mem_filter.mp haM).1)
        b (mem_of_mem_erase (mem_filter.mp hbM).1)
        c (mem_of_mem_erase (mem_filter.mp hcM).1)
        ⟨hne a haM b hbM hab, hne a haM c hcM hac, hne b hbM c hcM hbc⟩).elim

private lemma ramsey_4_3 {m : ℕ} {G : SimpleGraph (Fin m)} (h4 : G.CliqueFree 4)
    (S : Finset (Fin m)) (hS : 9 ≤ S.card) :
    ∃ I ⊆ S, I.card = 3 ∧ ∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj a b := by
  by_cases hdeg6 : ∃ v ∈ S, 6 ≤ (S.filter (G.Adj v)).card
  · obtain ⟨v, _, hN6⟩ := hdeg6
    let N := S.filter (G.Adj v)
    obtain ⟨I, hIN, hIcard, hIind⟩ := ramsey_3_3 N
      (no_tri_of_adj_cliqueFree4 h4 v (fun x hx => (mem_filter.mp hx).2)) hN6
    exact ⟨I, hIN.trans (filter_subset _ _), hIcard, hIind⟩
  · push Not at hdeg6
    have hex : ∃ v ∈ S, 4 ≤ ((S.erase v).filter (fun u => ¬ G.Adj v u)).card := by
      by_cases h10 : 10 ≤ S.card
      · obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
        have hlt := hdeg6 v hv
        have hNle : ((S.erase v).filter (G.Adj v)).card ≤ (S.filter (G.Adj v)).card :=
          Finset.card_le_card (Finset.filter_subset_filter _ (erase_subset _ _))
        have hNM : ((S.erase v).filter (G.Adj v)).card +
            ((S.erase v).filter (fun u => ¬ G.Adj v u)).card = S.card - 1 := by
          rw [card_filter_add_not, card_erase_of_mem hv]
        exact ⟨v, hv, by omega⟩
      · have hS9 : S.card = 9 := by omega
        by_contra hno
        push Not at hno
        have hall5 : ∀ v ∈ S, (S.filter (G.Adj v)).card = 5 := by
          intro v hv
          have hlt := hdeg6 v hv
          have hM := hno v hv
          have hNeq : (S.erase v).filter (G.Adj v) = S.filter (G.Adj v) := by
            ext u
            simp only [mem_filter, mem_erase]
            exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨h.2.ne.symm, h.1⟩, h.2⟩⟩
          have hNM : ((S.erase v).filter (G.Adj v)).card +
              ((S.erase v).filter (fun u => ¬ G.Adj v u)).card = S.card - 1 := by
            rw [card_filter_add_not, card_erase_of_mem hv]
          rw [hNeq] at hNM
          omega
        have hsum : ∑ v ∈ S, (S.filter (G.Adj v)).card = 45 := by
          rw [Finset.sum_congr rfl hall5, Finset.sum_const, smul_eq_mul, hS9]
        obtain ⟨k, hk⟩ := sum_filter_adj_even G S
        omega
    obtain ⟨v, hv, hM4⟩ := hex
    let M := (S.erase v).filter (fun u => ¬ G.Adj v u)
    obtain ⟨J, hJM, hJcard, hJind⟩ := ramsey_4_2 h4 M hM4
    have hvJ : v ∉ J := fun hv' => (mem_erase.mp (mem_filter.mp (hJM hv')).1).1 rfl
    refine ⟨insert v J, insert_subset hv (hJM.trans ((filter_subset _ _).trans (erase_subset _ _))),
      by rw [card_insert_of_notMem hvJ, hJcard], ?_⟩
    intro a ha b hb
    rcases mem_insert.mp ha with rfl | haJ <;> rcases mem_insert.mp hb with rfl | hbJ
    · exact G.loopless.irrefl _
    · exact (mem_filter.mp (hJM hbJ)).2
    · exact fun h => (mem_filter.mp (hJM haJ)).2 h.symm
    · exact hJind a haJ b hbJ

private lemma ramsey_3_4 {m : ℕ} {G : SimpleGraph (Fin m)} (S : Finset (Fin m))
    (h3 : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c))
    (hS : 9 ≤ S.card) :
    ∃ I ⊆ S, I.card = 4 ∧ ∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj a b := by
  by_cases hdeg4 : ∃ v ∈ S, 4 ≤ (S.filter (G.Adj v)).card
  · obtain ⟨v, hv, hN4⟩ := hdeg4
    let N := S.filter (G.Adj v)
    obtain ⟨I, hIN, hIcard⟩ := Finset.exists_subset_card_eq hN4
    refine ⟨I, hIN.trans (filter_subset _ _), hIcard, ?_⟩
    intro a ha b hb hab
    have haN := mem_filter.mp (hIN ha)
    have hbN := mem_filter.mp (hIN hb)
    exact h3 v hv a haN.1 b hbN.1 ⟨haN.2, hbN.2, hab⟩
  · push Not at hdeg4
    have hex : ∃ v ∈ S, 6 ≤ ((S.erase v).filter (fun u => ¬ G.Adj v u)).card := by
      by_cases h10 : 10 ≤ S.card
      · obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
        have hlt := hdeg4 v hv
        have hNle : ((S.erase v).filter (G.Adj v)).card ≤ (S.filter (G.Adj v)).card :=
          Finset.card_le_card (Finset.filter_subset_filter _ (erase_subset _ _))
        have hNM : ((S.erase v).filter (G.Adj v)).card +
            ((S.erase v).filter (fun u => ¬ G.Adj v u)).card = S.card - 1 := by
          rw [card_filter_add_not, card_erase_of_mem hv]
        exact ⟨v, hv, by omega⟩
      · have hS9 : S.card = 9 := by omega
        by_contra hno
        push Not at hno
        have hall3 : ∀ v ∈ S, (S.filter (G.Adj v)).card = 3 := by
          intro v hv
          have hlt := hdeg4 v hv
          have hM := hno v hv
          have hNeq : (S.erase v).filter (G.Adj v) = S.filter (G.Adj v) := by
            ext u
            simp only [mem_filter, mem_erase]
            exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨h.2.ne.symm, h.1⟩, h.2⟩⟩
          have hNM : ((S.erase v).filter (G.Adj v)).card +
              ((S.erase v).filter (fun u => ¬ G.Adj v u)).card = S.card - 1 := by
            rw [card_filter_add_not, card_erase_of_mem hv]
          rw [hNeq] at hNM
          omega
        have hsum : ∑ v ∈ S, (S.filter (G.Adj v)).card = 27 := by
          rw [Finset.sum_congr rfl hall3, Finset.sum_const, smul_eq_mul, hS9]
        obtain ⟨k, hk⟩ := sum_filter_adj_even G S
        omega
    obtain ⟨v, hv, hM6⟩ := hex
    let M := (S.erase v).filter (fun u => ¬ G.Adj v u)
    have hMsub : M ⊆ S := (filter_subset _ _).trans (erase_subset _ _)
    obtain ⟨J, hJM, hJcard, hJind⟩ := ramsey_3_3 M
      (fun a ha b hb c hc => h3 a (hMsub ha) b (hMsub hb) c (hMsub hc)) hM6
    have hvJ : v ∉ J := fun hv' => (mem_erase.mp (mem_filter.mp (hJM hv')).1).1 rfl
    refine ⟨insert v J, insert_subset hv (hJM.trans hMsub),
      by rw [card_insert_of_notMem hvJ, hJcard], ?_⟩
    intro a ha b hb
    rcases mem_insert.mp ha with rfl | haJ <;> rcases mem_insert.mp hb with rfl | hbJ
    · exact G.loopless.irrefl _
    · exact (mem_filter.mp (hJM hbJ)).2
    · exact fun h => (mem_filter.mp (hJM haJ)).2 h.symm
    · exact hJind a haJ b hbJ

private lemma ramsey_4_4 {m : ℕ} {G : SimpleGraph (Fin m)} (h4 : G.CliqueFree 4)
    (S : Finset (Fin m)) (hS : 18 ≤ S.card) :
    ∃ I ⊆ S, I.card = 4 ∧ ∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj a b := by
  obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  let N := (S.erase v).filter (G.Adj v)
  let M := (S.erase v).filter (fun u => ¬ G.Adj v u)
  have hNM : N.card + M.card = S.card - 1 := by
    rw [card_filter_add_not, card_erase_of_mem hv]
  by_cases hN9 : 9 ≤ N.card
  · obtain ⟨I, hIN, hIcard, hIind⟩ := ramsey_3_4 N
      (no_tri_of_adj_cliqueFree4 h4 v (fun x hx => (mem_filter.mp hx).2)) hN9
    exact ⟨I, hIN.trans ((filter_subset _ _).trans (erase_subset _ _)), hIcard, hIind⟩
  · have hM9 : 9 ≤ M.card := by omega
    obtain ⟨J, hJM, hJcard, hJind⟩ := ramsey_4_3 h4 M hM9
    have hvJ : v ∉ J := fun hv' => (mem_erase.mp (mem_filter.mp (hJM hv')).1).1 rfl
    refine ⟨insert v J, insert_subset hv (hJM.trans ((filter_subset _ _).trans (erase_subset _ _))),
      by rw [card_insert_of_notMem hvJ, hJcard], ?_⟩
    intro a ha b hb
    rcases mem_insert.mp ha with rfl | haJ <;> rcases mem_insert.mp hb with rfl | hbJ
    · exact G.loopless.irrefl _
    · exact (mem_filter.mp (hJM hbJ)).2
    · exact fun h => (mem_filter.mp (hJM haJ)).2 h.symm
    · exact hJind a haJ b hbJ

private lemma mantel_ordered_edges {m : ℕ} (G : SimpleGraph (Fin m)) (N : Finset (Fin m))
    (h3 : ∀ a ∈ N, ∀ b ∈ N, ∀ c ∈ N, ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c)) :
    2 * (∑ a ∈ N, (N.filter (G.Adj a)).card) ≤ N.card ^ 2 := by
  let d : Fin m → ℕ := fun a => (N.filter (G.Adj a)).card
  let E : ℕ := ∑ a ∈ N, d a
  by_cases hE0 : E = 0
  · simp only [E, d] at hE0 ⊢; omega
  have hpair : ∀ a ∈ N, ∀ b ∈ N.filter (G.Adj a), d a + d b ≤ N.card := by
    intro a ha b hb
    have hbN := (mem_filter.mp hb).1
    have hab := (mem_filter.mp hb).2
    have hdisj : Disjoint (N.filter (G.Adj a)) (N.filter (G.Adj b)) := by
      rw [Finset.disjoint_left]
      intro c hca hcb
      exact h3 a ha b hbN c (mem_filter.mp hca).1 ⟨hab, (mem_filter.mp hca).2, (mem_filter.mp hcb).2⟩
    have hunion : N.filter (G.Adj a) ∪ N.filter (G.Adj b) ⊆ N :=
      union_subset (filter_subset _ _) (filter_subset _ _)
    calc d a + d b
        = (N.filter (G.Adj a) ∪ N.filter (G.Adj b)).card :=
          (Finset.card_union_of_disjoint hdisj).symm
      _ ≤ N.card := Finset.card_le_card hunion
  have hsum_pair : ∑ a ∈ N, ∑ b ∈ N.filter (G.Adj a), (d a + d b) ≤ E * N.card := by
    calc ∑ a ∈ N, ∑ b ∈ N.filter (G.Adj a), (d a + d b)
        ≤ ∑ a ∈ N, ∑ _b ∈ N.filter (G.Adj a), N.card :=
          Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb => hpair a ha b hb
      _ = ∑ a ∈ N, d a * N.card := by
          apply Finset.sum_congr rfl; intro a _; rw [Finset.sum_const, smul_eq_mul]
      _ = E * N.card := by rw [← Finset.sum_mul]
  have hsum_eq : ∑ a ∈ N, ∑ b ∈ N.filter (G.Adj a), (d a + d b) = 2 * ∑ a ∈ N, d a ^ 2 := by
    have h1 : ∑ a ∈ N, ∑ b ∈ N.filter (G.Adj a), d a = ∑ a ∈ N, d a ^ 2 := by
      apply Finset.sum_congr rfl; intro a _
      rw [Finset.sum_const, smul_eq_mul, sq]
    have h2 : ∑ a ∈ N, ∑ b ∈ N.filter (G.Adj a), d b = ∑ a ∈ N, d a ^ 2 := by
      trans (∑ a ∈ N, ∑ b ∈ N, if G.Adj a b then d b else 0)
      · apply Finset.sum_congr rfl; intro a _; rw [Finset.sum_filter]
      · rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro b _
        have hsym : (∑ a ∈ N, if G.Adj a b then d b else 0) =
            ∑ a ∈ N.filter (G.Adj b), d b := by
          rw [Finset.sum_filter]
          apply Finset.sum_congr rfl; intro a _
          by_cases h : G.Adj a b
          · simp [h, h.symm]
          · have h' : ¬ G.Adj b a := fun hba => h hba.symm
            simp [h, h']
        rw [hsym, Finset.sum_const, smul_eq_mul, sq]
    simp_rw [Finset.sum_add_distrib]
    rw [h1, h2, two_mul]
  have hcs : E ^ 2 ≤ N.card * ∑ a ∈ N, d a ^ 2 := by
    have hnn : (0 : ℤ) ≤ ∑ a ∈ N, ∑ b ∈ N, ((d a : ℤ) - (d b : ℤ)) ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hexp : ∑ a ∈ N, ∑ b ∈ N, ((d a : ℤ) - (d b : ℤ)) ^ 2 =
        2 * (N.card : ℤ) * (∑ a ∈ N, (d a : ℤ) ^ 2) - 2 * (∑ a ∈ N, (d a : ℤ)) ^ 2 := by
      simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
      rw [← Finset.mul_sum]
      ring
    have hle : (∑ a ∈ N, (d a : ℤ)) ^ 2 ≤ (N.card : ℤ) * ∑ a ∈ N, (d a : ℤ) ^ 2 := by linarith
    exact_mod_cast hle
  have hmul : 2 * E ^ 2 ≤ N.card ^ 2 * E := by
    calc 2 * E ^ 2
        ≤ 2 * (N.card * ∑ a ∈ N, d a ^ 2) := Nat.mul_le_mul_left 2 hcs
      _ = N.card * (2 * ∑ a ∈ N, d a ^ 2) := by ring
      _ ≤ N.card * (E * N.card) := Nat.mul_le_mul_left N.card (hsum_eq ▸ hsum_pair)
      _ = N.card ^ 2 * E := by ring
  have hEpos : 0 < E := Nat.pos_of_ne_zero hE0
  exact Nat.le_of_mul_le_mul_right (by linarith [sq E] : 2 * E * E ≤ N.card ^ 2 * E) hEpos

private lemma full_link_peeling {m k r4 : ℕ} {G : SimpleGraph (Fin m)}
    (h4 : G.CliqueFree 4)
    (hdeg : ∀ v, (univ.filter (G.Adj v)).card ≤ k)
    (halpha : ∀ U : Finset (Fin m), U.card = k + 1 →
      ∃ a ∈ U, ∃ b ∈ U, ∃ c ∈ U, G.Adj a b ∧ G.Adj a c ∧ G.Adj b c)
    (w : Fin m)
    (hram : ∀ S : Finset (Fin m), r4 ≤ S.card →
      ∃ I ⊆ S, I.card = k + 1 - (univ.filter (G.Adj w)).card ∧
        ∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj a b) :
    let N := univ.filter (G.Adj w)
    2 * m + ∑ a ∈ N, (N.filter (G.Adj a)).card ≤ N.card * (k + 1) + 2 * r4 := by
  intro N
  set d := N.card
  have hdk : d ≤ k := hdeg w
  let R := (univ.erase w) \ N
  have hwN : w ∉ N := by simp [N]
  have hNR_disj : Disjoint N R := disjoint_sdiff_self_right
  have hRcard : R.card + d + 1 = m := by
    have hsub : N ⊆ univ.erase w := by
      intro x hx
      have hwx : G.Adj w x := (mem_filter.mp hx).2
      exact mem_erase.mpr ⟨hwx.ne.symm, mem_univ x⟩
    have h1 : R.card = (univ.erase w).card - N.card := card_sdiff_of_subset hsub
    have h2 : (univ.erase w).card = m - 1 := by simp [card_erase_of_mem]
    have h3 : 1 ≤ m := by have := w.isLt; omega
    have h4' : d ≤ m - 1 := by
      have := Finset.card_le_card hsub
      omega
    omega
  let A := R.filter (fun u => ∃ a ∈ N, ∃ b ∈ N, G.Adj a b ∧ G.Adj u a ∧ G.Adj u b)
  have hRA : (R \ A).card < r4 := by
    by_contra hge
    push Not at hge
    obtain ⟨I, hIRA, hIcard, hIind⟩ := hram (R \ A) hge
    have hNI_disj : Disjoint N I :=
      Disjoint.mono_right (hIRA.trans sdiff_subset) hNR_disj
    have hUcard : (N ∪ I).card = k + 1 := by
      rw [card_union_of_disjoint hNI_disj, hIcard]
      omega
    obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := halpha (N ∪ I) hUcard
    have hN3 := no_tri_of_adj_cliqueFree4 h4 w (S := N) (fun x hx => (mem_filter.mp hx).2)
    rcases mem_union.mp ha with haN | haI <;>
    rcases mem_union.mp hb with hbN | hbI <;>
    rcases mem_union.mp hc with hcN | hcI
    · exact hN3 a haN b hbN c hcN ⟨hab, hac, hbc⟩
    · have hcR := (mem_sdiff.mp (hIRA hcI)).1
      have hcnotA := (mem_sdiff.mp (hIRA hcI)).2
      exact hcnotA (mem_filter.mpr ⟨hcR, a, haN, b, hbN, hab, hac.symm, hbc.symm⟩)
    · have hbR := (mem_sdiff.mp (hIRA hbI)).1
      have hbnotA := (mem_sdiff.mp (hIRA hbI)).2
      exact hbnotA (mem_filter.mpr ⟨hbR, a, haN, c, hcN, hac, hab.symm, hbc⟩)
    · exact hIind b hbI c hcI hbc
    · have haR := (mem_sdiff.mp (hIRA haI)).1
      have hanotA := (mem_sdiff.mp (hIRA haI)).2
      exact hanotA (mem_filter.mpr ⟨haR, b, hbN, c, hcN, hbc, hab, hac⟩)
    · exact hIind a haI c hcI hac
    · exact hIind a haI b hbI hab
    · exact hIind a haI b hbI hab
  have hAcard : m ≤ d + A.card + r4 := by
    have hAs : A ⊆ R := filter_subset _ _
    have hsd : (R \ A).card = R.card - A.card := card_sdiff_of_subset hAs
    have hAle : A.card ≤ R.card := Finset.card_le_card hAs
    omega
  have hAdeg : ∀ u ∈ A, 2 ≤ (N.filter (G.Adj u)).card := by
    intro u hu
    obtain ⟨a, haN, b, hbN, hab, hua, hub⟩ := (mem_filter.mp hu).2
    have hsub : ({a, b} : Finset (Fin m)) ⊆ N.filter (G.Adj u) := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact mem_filter.mpr ⟨haN, hua⟩
      · exact mem_filter.mpr ⟨hbN, hub⟩
    calc 2 = ({a, b} : Finset (Fin m)).card := (card_pair hab.ne).symm
      _ ≤ (N.filter (G.Adj u)).card := Finset.card_le_card hsub
  have hcross1 : 2 * A.card ≤ ∑ u ∈ R, (N.filter (G.Adj u)).card := by
    calc 2 * A.card
        = ∑ _u ∈ A, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ u ∈ A, (N.filter (G.Adj u)).card := Finset.sum_le_sum hAdeg
      _ ≤ ∑ u ∈ R, (N.filter (G.Adj u)).card :=
          Finset.sum_le_sum_of_subset (filter_subset _ _)
  have hcross2 : ∑ u ∈ R, (N.filter (G.Adj u)).card = ∑ a ∈ N, (R.filter (G.Adj a)).card := by
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro u _
    by_cases h : G.Adj u a
    · simp [h, h.symm]
    · have h' : ¬ G.Adj a u := fun hau => h hau.symm
      simp [h, h']
  have hNdeg : ∀ a ∈ N,
      (R.filter (G.Adj a)).card + (N.filter (G.Adj a)).card + 1 ≤ k := by
    intro a haN
    have hwa : G.Adj w a := (mem_filter.mp haN).2
    have hdisj1 : Disjoint (R.filter (G.Adj a)) (N.filter (G.Adj a)) :=
      Disjoint.mono (filter_subset _ _) (filter_subset _ _) hNR_disj.symm
    have hw_not_mem : w ∉ R.filter (G.Adj a) ∪ N.filter (G.Adj a) := by
      simp only [mem_union, mem_filter, not_or]
      exact ⟨fun h => (mem_erase.mp (mem_sdiff.mp h.1).1).1 rfl, fun h => hwN h.1⟩
    have hsub : insert w (R.filter (G.Adj a) ∪ N.filter (G.Adj a)) ⊆ univ.filter (G.Adj a) := by
      intro x hx
      rcases mem_insert.mp hx with rfl | hx'
      · exact mem_filter.mpr ⟨mem_univ _, hwa.symm⟩
      · rcases mem_union.mp hx' with h1 | h2
        · exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp h1).2⟩
        · exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp h2).2⟩
    have hle := Finset.card_le_card hsub
    rw [card_insert_of_notMem hw_not_mem, card_union_of_disjoint hdisj1] at hle
    exact hle.trans (hdeg a)
  have hsumN : ∑ a ∈ N, (R.filter (G.Adj a)).card +
      ∑ a ∈ N, (N.filter (G.Adj a)).card + d ≤ d * k := by
    have h := Finset.sum_le_sum hNdeg
    simp_rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one] at h
    exact h
  have hdk1 : d * (k + 1) = d * k + d := by ring
  omega

private lemma sum_link_ordered_edges_eq_six_tri {m : ℕ} (G : SimpleGraph (Fin m)) :
    ∑ w : Fin m, ∑ a ∈ univ.filter (G.Adj w),
      ((univ.filter (G.Adj w)).filter (G.Adj a)).card =
    6 * (G.cliqueFinset 3).card := by
  let P := (univ ×ˢ univ ×ˢ univ : Finset (Fin m × Fin m × Fin m)).filter
    (fun t => G.Adj t.1 t.2.1 ∧ G.Adj t.1 t.2.2 ∧ G.Adj t.2.1 t.2.2)
  have hLHS : ∑ w : Fin m, ∑ a ∈ univ.filter (G.Adj w),
      ((univ.filter (G.Adj w)).filter (G.Adj a)).card = P.card := by
    rw [Finset.card_filter, Finset.sum_product]
    simp_rw [Finset.sum_product]
    apply Finset.sum_congr rfl; intro w _
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl; intro a _
    by_cases hwa : G.Adj w a
    · simp only [hwa, ↓reduceIte, true_and]
      rw [Finset.card_filter, Finset.sum_filter]
      apply Finset.sum_congr rfl; intro b _
      by_cases hwb : G.Adj w b <;> by_cases hab : G.Adj a b <;> simp [hwb, hab]
    · simp [hwa]
  rw [hLHS]
  let f : Fin m × Fin m × Fin m → Finset (Fin m) := fun t => {t.1, t.2.1, t.2.2}
  have hf : ∀ t ∈ P, f t ∈ G.cliqueFinset 3 := by
    intro t ht
    obtain ⟨h12, h13, h23⟩ := (mem_filter.mp ht).2
    rw [mem_cliqueFinset_iff]
    refine ⟨?_, ?_⟩
    · intro x hx y hy hxy
      simp only [f, coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      · exact absurd rfl hxy
      · exact h12
      · exact h13
      · exact h12.symm
      · exact absurd rfl hxy
      · exact h23
      · exact h13.symm
      · exact h23.symm
      · exact absurd rfl hxy
    · simp only [f]
      rw [card_insert_of_notMem (by simp [h12.ne, h13.ne]), card_pair h23.ne]
  have hfiber : ∀ T ∈ G.cliqueFinset 3, (P.filter (fun t => f t = T)).card = 6 := by
    intro T hT
    obtain ⟨hTcl, hTcard⟩ := mem_cliqueFinset_iff.mp hT
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ :
        ∃ a b c : Fin m, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ T = {a, b, c} := by
      obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
      obtain ⟨b, hb⟩ := Finset.card_pos.mp (by rw [card_erase_of_mem ha]; omega : 0 < (T.erase a).card)
      obtain ⟨c, hc⟩ := Finset.card_pos.mp
        (by rw [card_erase_of_mem hb, card_erase_of_mem ha]; omega : 0 < ((T.erase a).erase b).card)
      have hba : b ≠ a := (mem_erase.mp hb).1
      have hcb : c ≠ b := (mem_erase.mp hc).1
      have hca : c ≠ a := (mem_erase.mp (mem_of_mem_erase hc)).1
      refine ⟨a, b, c, hba.symm, hca.symm, hcb.symm, ?_⟩
      apply Finset.eq_of_subset_of_card_le
      · intro x hx
        by_contra hnot
        have hx' : x ∈ ((T.erase a).erase b).erase c := by
          simp only [mem_erase, mem_insert, mem_singleton, not_or] at hnot ⊢
          exact ⟨hnot.2.2, hnot.2.1, hnot.1, hx⟩
        have hpos : 0 < (((T.erase a).erase b).erase c).card := Finset.card_pos.mpr ⟨x, hx'⟩
        rw [card_erase_of_mem hc, card_erase_of_mem hb, card_erase_of_mem ha, hTcard] at hpos
        omega
      · rw [card_insert_of_notMem (by simp [hba.symm, hca.symm]), card_pair hcb.symm, hTcard]
    have h_ab : G.Adj a b := hTcl (by simp) (by simp) hab
    have h_ac : G.Adj a c := hTcl (by simp) (by simp) hac
    have h_bc : G.Adj b c := hTcl (by simp) (by simp) hbc
    let S6 : Finset (Fin m × Fin m × Fin m) :=
      {(a, b, c), (a, c, b), (b, a, c), (b, c, a), (c, a, b), (c, b, a)}
    have hEq : P.filter (fun t => f t = {a, b, c}) = S6 := by
      ext ⟨x, y, z⟩
      simp only [S6, P, f, mem_filter, mem_product, mem_univ, true_and,
        mem_insert, mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨hxy, hxz, hyz⟩, hset⟩
        have hx : x ∈ ({a, b, c} : Finset (Fin m)) := hset ▸ by simp
        have hy : y ∈ ({a, b, c} : Finset (Fin m)) := hset ▸ by simp
        have hz : z ∈ ({a, b, c} : Finset (Fin m)) := hset ▸ by simp
        simp only [mem_insert, mem_singleton] at hx hy hz
        rcases hx with rfl | rfl | rfl <;>
        rcases hy with rfl | rfl | rfl <;>
        rcases hz with rfl | rfl | rfl <;>
        first
        | exact absurd rfl hxy.ne
        | exact absurd rfl hxz.ne
        | exact absurd rfl hyz.ne
        | simp
      · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
                ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
        · exact ⟨⟨h_ab, h_ac, h_bc⟩, by ext u; simp⟩
        · exact ⟨⟨h_ac, h_ab, h_bc.symm⟩, by ext u; simp; tauto⟩
        · exact ⟨⟨h_ab.symm, h_bc, h_ac⟩, by ext u; simp; tauto⟩
        · exact ⟨⟨h_bc, h_ab.symm, h_ac.symm⟩, by ext u; simp; tauto⟩
        · exact ⟨⟨h_ac.symm, h_bc.symm, h_ab⟩, by ext u; simp; tauto⟩
        · exact ⟨⟨h_bc.symm, h_ac.symm, h_ab.symm⟩, by ext u; simp; tauto⟩
    rw [hEq]
    simp only [S6]
    rw [card_insert_of_notMem (by simp [hab, hac, hbc, hab.symm, hac.symm, hbc.symm]),
      card_insert_of_notMem (by simp [hab, hac, hbc, hab.symm, hac.symm, hbc.symm]),
      card_insert_of_notMem (by simp [hab, hac, hbc, hab.symm, hac.symm, hbc.symm]),
      card_insert_of_notMem (by simp [hab, hbc, hac.symm, hbc.symm]),
      card_pair (by simp [hab])]
  rw [Finset.card_eq_sum_card_fiberwise hf]
  rw [Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul, mul_comm]

private lemma all_order_full_link_peeling_de_caen {m k : ℕ} (hk : 11 ≤ k) (hm : k + 1 ≤ m)
    (G : SimpleGraph (Fin m))
    (h4 : G.CliqueFree 4)
    (hdeg : ∀ v, (univ.filter (G.Adj v)).card ≤ k)
    (halpha : ∀ U : Finset (Fin m), U.card = k + 1 →
      ∃ a ∈ U, ∃ b ∈ U, ∃ c ∈ U, G.Adj a b ∧ G.Adj a c ∧ G.Adj b c) :
    2 * (m - 1) * (m - k) ≤
      k * (k - 1) * max (k * (k + 1) + 2 - 2 * m) ((k - 4) ^ 2 / 2) := by
  have hlink : ∀ w : Fin m,
      ∑ a ∈ univ.filter (G.Adj w), ((univ.filter (G.Adj w)).filter (G.Adj a)).card ≤
        max (k * (k + 1) + 2 - 2 * m) ((k - 4) ^ 2 / 2) := by
    intro w
    set N := univ.filter (G.Adj w)
    set d := N.card
    have hdk : d ≤ k := hdeg w
    by_cases hd4 : d ≤ k - 4
    · have hmantel := mantel_ordered_edges G N
        (no_tri_of_adj_cliqueFree4 h4 w (fun x hx => (mem_filter.mp hx).2))
      have hd2 : d ^ 2 ≤ (k - 4) ^ 2 := Nat.pow_le_pow_left hd4 2
      have hle : ∑ a ∈ N, (N.filter (G.Adj a)).card ≤ (k - 4) ^ 2 / 2 := by
        change 2 * ∑ a ∈ N, (N.filter (G.Adj a)).card ≤ d ^ 2 at hmantel
        omega
      exact hle.trans (le_max_right _ _)
    · have hd_cases : d = k - 3 ∨ d = k - 2 ∨ d = k - 1 ∨ d = k := by omega
      rcases hd_cases with hd | hd | hd | hd
      · have hp := full_link_peeling (k := k) (r4 := 18) h4 hdeg halpha w
          (fun S hS => by
            have hsub : k + 1 - (univ.filter (G.Adj w)).card = 4 := by
              change k + 1 - d = 4; omega
            rw [hsub]; exact ramsey_4_4 h4 S hS)
        have hcmp : d * (k + 1) + 36 ≤ k * (k + 1) + 2 := by
          have hk3 : 3 ≤ k := by omega
          zify [hk3] at hd ⊢
          nlinarith
        have hle : ∑ a ∈ N, (N.filter (G.Adj a)).card ≤ k * (k + 1) + 2 - 2 * m := by
          change 2 * m + ∑ a ∈ N, (N.filter (G.Adj a)).card ≤ d * (k + 1) + 36 at hp
          omega
        exact hle.trans (le_max_left _ _)
      · have hp := full_link_peeling (k := k) (r4 := 9) h4 hdeg halpha w
          (fun S hS => by
            have hsub : k + 1 - (univ.filter (G.Adj w)).card = 3 := by
              change k + 1 - d = 3; omega
            rw [hsub]; exact ramsey_4_3 h4 S hS)
        have hcmp : d * (k + 1) + 18 ≤ k * (k + 1) + 2 := by
          have hk2 : 2 ≤ k := by omega
          zify [hk2] at hd ⊢
          nlinarith
        have hle : ∑ a ∈ N, (N.filter (G.Adj a)).card ≤ k * (k + 1) + 2 - 2 * m := by
          change 2 * m + ∑ a ∈ N, (N.filter (G.Adj a)).card ≤ d * (k + 1) + 18 at hp
          omega
        exact hle.trans (le_max_left _ _)
      · have hp := full_link_peeling (k := k) (r4 := 4) h4 hdeg halpha w
          (fun S hS => by
            have hsub : k + 1 - (univ.filter (G.Adj w)).card = 2 := by
              change k + 1 - d = 2; omega
            rw [hsub]; exact ramsey_4_2 h4 S hS)
        have hcmp : d * (k + 1) + 8 ≤ k * (k + 1) + 2 := by
          have hk1 : 1 ≤ k := by omega
          zify [hk1] at hd ⊢
          nlinarith
        have hle : ∑ a ∈ N, (N.filter (G.Adj a)).card ≤ k * (k + 1) + 2 - 2 * m := by
          change 2 * m + ∑ a ∈ N, (N.filter (G.Adj a)).card ≤ d * (k + 1) + 8 at hp
          omega
        exact hle.trans (le_max_left _ _)
      · have hp := full_link_peeling (k := k) (r4 := 1) h4 hdeg halpha w
          (fun S hS => by
            have hsub : k + 1 - (univ.filter (G.Adj w)).card = 1 := by
              change k + 1 - d = 1; omega
            rw [hsub]; exact ramsey_4_1 G S hS)
        have hle : ∑ a ∈ N, (N.filter (G.Adj a)).card ≤ k * (k + 1) + 2 - 2 * m := by
          change 2 * m + ∑ a ∈ N, (N.filter (G.Adj a)).card ≤ d * (k + 1) + 2 at hp
          rw [hd] at hp
          omega
        exact hle.trans (le_max_left _ _)
  have hsum_ub : 6 * (G.cliqueFinset 3).card ≤
      m * max (k * (k + 1) + 2 - 2 * m) ((k - 4) ^ 2 / 2) := by
    rw [← sum_link_ordered_edges_eq_six_tri G]
    calc ∑ w : Fin m, ∑ a ∈ univ.filter (G.Adj w),
            ((univ.filter (G.Adj w)).filter (G.Adj a)).card
        ≤ ∑ _w : Fin m, max (k * (k + 1) + 2 - 2 * m) ((k - 4) ^ 2 / 2) :=
            Finset.sum_le_sum fun w _ => hlink w
      _ = m * max (k * (k + 1) + 2 - 2 * m) ((k - 4) ^ 2 / 2) := by simp [Finset.sum_const]
  have hdc := de_caen_hypergraph (n := m) (k := k) (G.cliqueFinset 3)
    (fun T hT => (mem_cliqueFinset_iff.mp hT).2) (by omega) (by omega)
    (fun S hSc => by
      obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := halpha S hSc
      refine ⟨{a, b, c}, mem_cliqueFinset_iff.mpr ⟨?_, ?_⟩, ?_⟩
      · intro x hx y hy hxy
        simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
        · exact absurd rfl hxy
        · exact hab
        · exact hac
        · exact hab.symm
        · exact absurd rfl hxy
        · exact hbc
        · exact hac.symm
        · exact hbc.symm
        · exact absurd rfl hxy
      · rw [card_insert_of_notMem (by simp [hab.ne, hac.ne]), card_pair hbc.ne]
      · intro x hx
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption)
  have hcomb : 2 * m * (m - 1) * (m - k) ≤
      k * (k - 1) * (m * max (k * (k + 1) + 2 - 2 * m) ((k - 4) ^ 2 / 2)) := by
    have h1 : 2 * (m * (m - 1) * (m - k)) ≤ 2 * (3 * k * (k - 1) * (G.cliqueFinset 3).card) :=
      Nat.mul_le_mul_left 2 hdc
    have h2 : k * (k - 1) * (6 * (G.cliqueFinset 3).card) ≤
        k * (k - 1) * (m * max (k * (k + 1) + 2 - 2 * m) ((k - 4) ^ 2 / 2)) :=
      Nat.mul_le_mul_left (k * (k - 1)) hsum_ub
    linarith
  have hmpos : 0 < m := by omega
  exact Nat.le_of_mul_le_mul_left (by linarith : m * (2 * (m - 1) * (m - k)) ≤
    m * (k * (k - 1) * max (k * (k + 1) + 2 - 2 * m) ((k - 4) ^ 2 / 2))) hmpos

private lemma ramsey_3_5 {m : ℕ} {G : SimpleGraph (Fin m)}
    (S : Finset (Fin m))
    (h3 : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c))
    (hS : 14 ≤ S.card) :
    ∃ I ⊆ S, I.card = 5 ∧ ∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj a b := by
  obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  let N := (S.erase v).filter (G.Adj v)
  let M := (S.erase v).filter (fun u => ¬ G.Adj v u)
  have hNM : N.card + M.card = S.card - 1 := by
    rw [card_filter_add_not, card_erase_of_mem hv]
  by_cases hN5 : 5 ≤ N.card
  · obtain ⟨I, hIN, hIcard⟩ := Finset.exists_subset_card_eq hN5
    refine ⟨I, hIN.trans ((filter_subset _ _).trans (erase_subset _ _)), hIcard, ?_⟩
    intro a ha b hb hab
    have ha' := mem_filter.mp (hIN ha)
    have hb' := mem_filter.mp (hIN hb)
    exact h3 v hv a (mem_of_mem_erase ha'.1) b (mem_of_mem_erase hb'.1) ⟨ha'.2, hb'.2, hab⟩
  · have hM9 : 9 ≤ M.card := by omega
    have hMsub : M ⊆ S := (filter_subset _ _).trans (erase_subset _ _)
    obtain ⟨J, hJM, hJcard, hJind⟩ := ramsey_3_4 M
      (fun a ha b hb c hc => h3 a (hMsub ha) b (hMsub hb) c (hMsub hc)) hM9
    have hvJ : v ∉ J := fun hv' => (mem_erase.mp (mem_filter.mp (hJM hv')).1).1 rfl
    refine ⟨insert v J, insert_subset hv (hJM.trans hMsub),
      by rw [card_insert_of_notMem hvJ, hJcard], ?_⟩
    intro a ha b hb
    rcases mem_insert.mp ha with rfl | haJ <;> rcases mem_insert.mp hb with rfl | hbJ
    · exact G.loopless.irrefl _
    · exact (mem_filter.mp (hJM hbJ)).2
    · exact fun h => (mem_filter.mp (hJM haJ)).2 h.symm
    · exact hJind a haJ b hbJ

private lemma ramsey_4_5 {m : ℕ} {G : SimpleGraph (Fin m)} (h4 : G.CliqueFree 4)
    (S : Finset (Fin m)) (hS : 32 ≤ S.card) :
    ∃ I ⊆ S, I.card = 5 ∧ ∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj a b := by
  obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  let N := (S.erase v).filter (G.Adj v)
  let M := (S.erase v).filter (fun u => ¬ G.Adj v u)
  have hNM : N.card + M.card = S.card - 1 := by
    rw [card_filter_add_not, card_erase_of_mem hv]
  by_cases hN14 : 14 ≤ N.card
  · obtain ⟨I, hIN, hIcard, hIind⟩ := ramsey_3_5 N
      (no_tri_of_adj_cliqueFree4 h4 v (fun x hx => (mem_filter.mp hx).2)) hN14
    exact ⟨I, hIN.trans ((filter_subset _ _).trans (erase_subset _ _)), hIcard, hIind⟩
  · have hM18 : 18 ≤ M.card := by omega
    obtain ⟨J, hJM, hJcard, hJind⟩ := ramsey_4_4 h4 M hM18
    have hvJ : v ∉ J := fun hv' => (mem_erase.mp (mem_filter.mp (hJM hv')).1).1 rfl
    refine ⟨insert v J, insert_subset hv (hJM.trans ((filter_subset _ _).trans (erase_subset _ _))),
      by rw [card_insert_of_notMem hvJ, hJcard], ?_⟩
    intro a ha b hb
    rcases mem_insert.mp ha with rfl | haJ <;> rcases mem_insert.mp hb with rfl | hbJ
    · exact G.loopless.irrefl _
    · exact (mem_filter.mp (hJM hbJ)).2
    · exact fun h => (mem_filter.mp (hJM haJ)).2 h.symm
    · exact hJind a haJ b hbJ

private lemma sum_twoS_lower {m : ℕ} {G : SimpleGraph (Fin m)} (h4 : G.CliqueFree 4) :
    36 * (G.cliqueFinset 3).card ≤
      (∑ w : Fin m,
        let N := univ.filter (G.Adj w)
        ∑ z ∈ (univ.erase w) \ N,
          ∑ a ∈ N.filter (G.Adj z), ((N.filter (G.Adj z)).filter (G.Adj a)).card) +
      12 * ∑ w : Fin m, (univ.filter (G.Adj w)).card := by
  let C : Fin m → Fin m → Finset (Fin m) := fun a b =>
    univ.filter (fun w => G.Adj w a ∧ G.Adj w b)
  have hsum_eq :
      (∑ w : Fin m,
        let N := univ.filter (G.Adj w)
        ∑ z ∈ (univ.erase w) \ N,
          ∑ a ∈ N.filter (G.Adj z), ((N.filter (G.Adj z)).filter (G.Adj a)).card) =
      ∑ a : Fin m, ∑ b ∈ univ.filter (G.Adj a), (C a b).card * ((C a b).card - 1) := by
    have hL2 :
        (∑ w : Fin m,
          let N := univ.filter (G.Adj w)
          ∑ z ∈ (univ.erase w) \ N,
            ∑ a ∈ N.filter (G.Adj z), ((N.filter (G.Adj z)).filter (G.Adj a)).card) =
        ∑ w : Fin m, ∑ z : Fin m, ∑ a : Fin m, ∑ b : Fin m,
          if (z ≠ w ∧ G.Adj w a ∧ G.Adj z a ∧ G.Adj w b ∧ G.Adj z b ∧ G.Adj a b)
          then 1 else 0 := by
      apply Finset.sum_congr rfl; intro w _
      dsimp only
      have hRz : (univ.erase w) \ (univ.filter (G.Adj w)) =
          univ.filter (fun z => z ≠ w ∧ ¬ G.Adj w z) := by
        ext z; simp
      rw [hRz, Finset.sum_filter]
      apply Finset.sum_congr rfl; intro z _
      have hNa : (univ.filter (G.Adj w)).filter (G.Adj z) =
          univ.filter (fun a => G.Adj w a ∧ G.Adj z a) := by
        ext a; simp
      rw [hNa, Finset.sum_filter]
      by_cases hz : z ≠ w ∧ ¬ G.Adj w z
      · rw [if_pos hz]
        apply Finset.sum_congr rfl; intro a _
        by_cases ha : G.Adj w a ∧ G.Adj z a
        · rw [if_pos ha, Finset.card_filter, Finset.sum_filter]
          apply Finset.sum_congr rfl; intro b _
          by_cases hwbz : G.Adj w b ∧ G.Adj z b
          · rw [if_pos hwbz]
            by_cases hab : G.Adj a b
            · rw [if_pos hab, if_pos ⟨hz.1, ha.1, ha.2, hwbz.1, hwbz.2, hab⟩]
            · rw [if_neg hab, if_neg]; intro h; exact hab h.2.2.2.2.2
          · rw [if_neg hwbz, if_neg]; intro h; exact hwbz ⟨h.2.2.2.1, h.2.2.2.2.1⟩
        · rw [if_neg ha]
          symm; apply Finset.sum_eq_zero; intro b _
          rw [if_neg]; intro h; exact ha ⟨h.2.1, h.2.2.1⟩
      · rw [if_neg hz]
        symm; apply Finset.sum_eq_zero; intro a _
        apply Finset.sum_eq_zero; intro b _
        rw [if_neg]; intro h
        apply hz
        refine ⟨h.1, fun hwz => ?_⟩
        exact no_tri_of_adj_cliqueFree4 h4 w (S := univ.filter (G.Adj w))
          (fun x hx => (mem_filter.mp hx).2)
          z (mem_filter.mpr ⟨mem_univ _, hwz⟩)
          a (mem_filter.mpr ⟨mem_univ _, h.2.1⟩)
          b (mem_filter.mpr ⟨mem_univ _, h.2.2.2.1⟩)
          ⟨h.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩
    have hR2 :
        (∑ a : Fin m, ∑ b ∈ univ.filter (G.Adj a), (C a b).card * ((C a b).card - 1)) =
        ∑ a : Fin m, ∑ b : Fin m, ∑ w : Fin m, ∑ z : Fin m,
          if (z ≠ w ∧ G.Adj w a ∧ G.Adj z a ∧ G.Adj w b ∧ G.Adj z b ∧ G.Adj a b)
          then 1 else 0 := by
      apply Finset.sum_congr rfl; intro a _
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl; intro b _
      by_cases hab : G.Adj a b
      · rw [if_pos hab]
        have hcc : (C a b).card * ((C a b).card - 1) =
            ∑ w ∈ C a b, ((C a b).erase w).card := by
          trans ∑ _w ∈ C a b, ((C a b).card - 1)
          · rw [Finset.sum_const, smul_eq_mul]
          · apply Finset.sum_congr rfl; intro w hw
            rw [card_erase_of_mem hw]
        rw [hcc, Finset.sum_filter]
        apply Finset.sum_congr rfl; intro w _
        by_cases hw : G.Adj w a ∧ G.Adj w b
        · rw [if_pos hw]
          have her : ((C a b).erase w).card =
              ∑ z : Fin m, if (z ≠ w ∧ G.Adj z a ∧ G.Adj z b) then 1 else 0 := by
            rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
            congr 1; ext z; simp [C]
          rw [her]
          apply Finset.sum_congr rfl; intro z _
          by_cases hz : z ≠ w ∧ G.Adj z a ∧ G.Adj z b
          · rw [if_pos hz, if_pos ⟨hz.1, hw.1, hz.2.1, hw.2, hz.2.2, hab⟩]
          · rw [if_neg hz, if_neg]; intro h; exact hz ⟨h.1, h.2.2.1, h.2.2.2.2.1⟩
        · rw [if_neg hw]
          symm; apply Finset.sum_eq_zero; intro z _
          rw [if_neg]; intro h; exact hw ⟨h.2.1, h.2.2.2.1⟩
      · rw [if_neg hab]
        symm; apply Finset.sum_eq_zero; intro w _
        apply Finset.sum_eq_zero; intro z _
        rw [if_neg]; intro h; exact hab h.2.2.2.2.2
    rw [hL2, hR2]
    -- Swap (w, z, a, b) to (a, b, w, z)
    trans ∑ w : Fin m, ∑ a : Fin m, ∑ b : Fin m, ∑ z : Fin m,
        if (z ≠ w ∧ G.Adj w a ∧ G.Adj z a ∧ G.Adj w b ∧ G.Adj z b ∧ G.Adj a b) then 1 else 0
    · apply Finset.sum_congr rfl; intro w _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro a _
      rw [Finset.sum_comm]
    · rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro a _
      rw [Finset.sum_comm]
  have hsum_c :
      (∑ a : Fin m, ∑ b ∈ univ.filter (G.Adj a), (C a b).card) = 6 * (G.cliqueFinset 3).card := by
    rw [← sum_link_ordered_edges_eq_six_tri G]
    have h1 : (∑ a : Fin m, ∑ b ∈ univ.filter (G.Adj a), (C a b).card) =
        ∑ a : Fin m, ∑ b : Fin m, ∑ w : Fin m,
          if (G.Adj w a ∧ G.Adj w b ∧ G.Adj a b) then 1 else 0 := by
      apply Finset.sum_congr rfl; intro a _
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl; intro b _
      by_cases hab : G.Adj a b
      · rw [if_pos hab, Finset.card_filter]
        apply Finset.sum_congr rfl; intro w _
        simp [hab]
      · rw [if_neg hab]
        symm; apply Finset.sum_eq_zero; intro w _
        simp [hab]
    have h2 : (∑ w : Fin m, ∑ a ∈ univ.filter (G.Adj w),
          ((univ.filter (G.Adj w)).filter (G.Adj a)).card) =
        ∑ w : Fin m, ∑ a : Fin m, ∑ b : Fin m,
          if (G.Adj w a ∧ G.Adj w b ∧ G.Adj a b) then 1 else 0 := by
      apply Finset.sum_congr rfl; intro w _
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl; intro a _
      by_cases hwa : G.Adj w a
      · rw [if_pos hwa, Finset.card_filter, Finset.sum_filter]
        apply Finset.sum_congr rfl; intro b _
        by_cases hwb : G.Adj w b
        · rw [if_pos hwb]
          by_cases hab : G.Adj a b
          · rw [if_pos hab, if_pos ⟨hwa, hwb, hab⟩]
          · rw [if_neg hab, if_neg]; intro h; exact hab h.2.2
        · rw [if_neg hwb, if_neg]; intro h; exact hwb h.2.1
      · rw [if_neg hwa]
        symm; apply Finset.sum_eq_zero; intro b _
        simp [hwa]
    rw [h1, h2]
    trans ∑ a : Fin m, ∑ w : Fin m, ∑ b : Fin m,
        if (G.Adj w a ∧ G.Adj w b ∧ G.Adj a b) then 1 else 0
    · apply Finset.sum_congr rfl; intro a _; exact Finset.sum_comm
    · exact Finset.sum_comm
  have hpt : ∀ c : ℕ, 6 * c ≤ c * (c - 1) + 12 := by
    intro c
    rcases le_or_gt c 3 with h | h
    · interval_cases c <;> omega
    · obtain ⟨k, rfl⟩ : ∃ k, c = k + 4 := ⟨c - 4, by omega⟩
      have hsub : k + 4 - 1 = k + 3 := by omega
      rw [hsub]
      nlinarith
  have hagg :
      ∑ a : Fin m, ∑ b ∈ univ.filter (G.Adj a), 6 * (C a b).card ≤
      ∑ a : Fin m, ∑ b ∈ univ.filter (G.Adj a), ((C a b).card * ((C a b).card - 1) + 12) := by
    refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hpt (C a b).card
  simp_rw [← Finset.mul_sum] at hagg
  rw [hsum_c] at hagg
  simp_rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_comm _ 12] at hagg
  rw [← Finset.mul_sum, ← hsum_eq] at hagg
  omega

private lemma kns_27_7_6 {n k m0 t0 : ℕ} {G : SimpleGraph (Fin n)}
    (h4 : G.CliqueFree 4)
    (hno : ∀ U : Finset (Fin n), U.card = k + 1 →
      ∃ a ∈ U, ∃ b ∈ U, ∃ c ∈ U, G.Adj a b ∧ G.Adj a c ∧ G.Adj b c)
    (hm3 : 3 ≤ m0) (hmn : m0 ≤ n)
    (ht0 : ∀ t : ℕ, 20 * m0 ≤ 27 * k + 6 * t → t0 ≤ t) :
    t0 * n.choose 3 ≤ m0.choose 3 * (G.cliqueFinset 3).card := by
  have hU_lb : ∀ U ∈ univ.powersetCard m0,
      t0 ≤ ((G.cliqueFinset 3).filter (fun T => T ⊆ U)).card := by
    intro U hU
    have hUc : U.card = m0 := (mem_powersetCard.mp hU).2
    let e : {x : Fin n // x ∈ U} ≃ Fin m0 := U.equivFin.trans (finCongr hUc)
    let emb : Fin m0 ↪ Fin n :=
      ⟨fun i => (e.symm i).val, fun i j hij => e.symm.injective (Subtype.ext hij)⟩
    let G' : SimpleGraph (Fin m0) :=
      { Adj := fun i j => G.Adj (emb i) (emb j)
        symm := ⟨fun _ _ h => h.symm⟩
        loopless := ⟨fun i h => G.loopless.irrefl (emb i) h⟩ }
    have h4' : G'.CliqueFree 4 := by
      intro T hT
      apply h4 (T.map emb)
      refine ⟨?_, by rw [card_map, hT.2]⟩
      intro x hx y hy hxy
      simp only [coe_map, Set.mem_image, Finset.mem_coe] at hx hy
      obtain ⟨i, hi, rfl⟩ := hx
      obtain ⟨j, hj, rfl⟩ := hy
      exact hT.1 hi hj (fun h => hxy (congrArg emb h))
    obtain ⟨X, hXhit, hXcard⟩ := transversal_27_7_6 (G := G') h4'
    have hXcompl : (Xᶜ).card ≤ k := by
      by_contra hgt
      push Not at hgt
      obtain ⟨I, hIX, hIc⟩ := Finset.exists_subset_card_eq (by omega : k + 1 ≤ (Xᶜ).card)
      obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := hno (I.map emb) (by rw [card_map, hIc])
      obtain ⟨i, hi, rfl⟩ := mem_map.mp ha
      obtain ⟨j, hj, rfl⟩ := mem_map.mp hb
      obtain ⟨l, hl, rfl⟩ := mem_map.mp hc
      rcases hXhit i j l hab hac hbc with hiX | hjX | hlX
      · exact (mem_compl.mp (hIX hi)) hiX
      · exact (mem_compl.mp (hIX hj)) hjX
      · exact (mem_compl.mp (hIX hl)) hlX
    have hXge : m0 - k ≤ X.card := by
      have hc : X.card + (Xᶜ).card = m0 := by
        simpa [Fintype.card_fin] using card_add_card_compl X
      omega
    have h20 : 20 * m0 ≤ 27 * k + 6 * (G'.cliqueFinset 3).card := by omega
    have hge : t0 ≤ (G'.cliqueFinset 3).card := ht0 _ h20
    have htri_eq : (G'.cliqueFinset 3).card =
        ((G.cliqueFinset 3).filter (fun T => T ⊆ U)).card := by
      apply Finset.card_bij (fun T _ => T.map emb)
      · intro T hT
        rw [SimpleGraph.mem_cliqueFinset_iff] at hT
        refine mem_filter.mpr ⟨SimpleGraph.mem_cliqueFinset_iff.mpr ⟨?_, by rw [card_map, hT.2]⟩, ?_⟩
        · intro x hx y hy hxy
          simp only [coe_map, Set.mem_image, Finset.mem_coe] at hx hy
          obtain ⟨i, hi, rfl⟩ := hx
          obtain ⟨j, hj, rfl⟩ := hy
          exact hT.1 hi hj (fun h => hxy (congrArg emb h))
        · intro x hx
          obtain ⟨i, _, rfl⟩ := mem_map.mp hx
          exact (e.symm i).property
      · intro T1 _ T2 _ heq
        ext i
        constructor <;> intro hi
        · have hmem : emb i ∈ T2.map emb := heq ▸ mem_map.mpr ⟨i, hi, rfl⟩
          obtain ⟨j, hj, hji⟩ := mem_map.mp hmem
          exact (emb.injective hji) ▸ hj
        · have hmem : emb i ∈ T1.map emb := heq.symm ▸ mem_map.mpr ⟨i, hi, rfl⟩
          obtain ⟨j, hj, hji⟩ := mem_map.mp hmem
          exact (emb.injective hji) ▸ hj
      · intro T hT
        obtain ⟨hTcl, hTU⟩ := mem_filter.mp hT
        rw [SimpleGraph.mem_cliqueFinset_iff] at hTcl
        let S : Finset (Fin m0) := T.attach.image (fun x => e ⟨x.val, hTU x.property⟩)
        refine ⟨S, SimpleGraph.mem_cliqueFinset_iff.mpr ⟨?_, ?_⟩, ?_⟩
        · intro i hi j hj hij
          simp only [S, mem_coe, mem_image, mem_attach, true_and, Subtype.exists] at hi hj
          obtain ⟨x, hx, rfl⟩ := hi
          obtain ⟨y, hy, rfl⟩ := hj
          have hxy : x ≠ y := fun h => hij (by subst h; rfl)
          have h1 : emb (e ⟨x, hTU hx⟩) = x := by
            change (e.symm (e ⟨x, hTU hx⟩)).val = x; rw [Equiv.symm_apply_apply]
          have h2 : emb (e ⟨y, hTU hy⟩) = y := by
            change (e.symm (e ⟨y, hTU hy⟩)).val = y; rw [Equiv.symm_apply_apply]
          change G.Adj (emb (e ⟨x, hTU hx⟩)) (emb (e ⟨y, hTU hy⟩))
          rw [h1, h2]
          exact hTcl.1 hx hy hxy
        · rw [card_image_of_injective]
          · simpa using hTcl.2
          · intro x y hxy
            exact Subtype.ext (congrArg (fun z : {a : Fin n // a ∈ U} => z.val) (e.injective hxy))
        · ext x
          simp only [S, mem_map, mem_image, mem_attach, true_and, Subtype.exists]
          constructor
          · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
            have h1 : emb (e ⟨y, hTU hy⟩) = y := by
              change (e.symm (e ⟨y, hTU hy⟩)).val = y; rw [Equiv.symm_apply_apply]
            rwa [h1]
          · intro hx
            refine ⟨e ⟨x, hTU hx⟩, ⟨x, hx, rfl⟩, ?_⟩
            change (e.symm (e ⟨x, hTU hx⟩)).val = x; rw [Equiv.symm_apply_apply]
    omega
  have hsum_lb : t0 * n.choose m0 ≤
      ∑ U ∈ univ.powersetCard m0, ((G.cliqueFinset 3).filter (fun T => T ⊆ U)).card := by
    calc t0 * n.choose m0
        = ∑ _U ∈ univ.powersetCard m0, t0 := by
            rw [Finset.sum_const, card_powersetCard, card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
      _ ≤ ∑ U ∈ univ.powersetCard m0, ((G.cliqueFinset 3).filter (fun T => T ⊆ U)).card :=
            Finset.sum_le_sum hU_lb
  have hdc : ∑ U ∈ univ.powersetCard m0, ((G.cliqueFinset 3).filter (fun T => T ⊆ U)).card =
      (G.cliqueFinset 3).card * (n - 3).choose (m0 - 3) := by
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    calc ∑ T ∈ G.cliqueFinset 3, ∑ U ∈ univ.powersetCard m0, (if T ⊆ U then 1 else 0)
        = ∑ _T ∈ G.cliqueFinset 3, (n - 3).choose (m0 - 3) := by
            apply Finset.sum_congr rfl
            intro T hT
            have hT3 : T.card = 3 := (SimpleGraph.mem_cliqueFinset_iff.mp hT).2
            rw [← Finset.card_filter]
            have hbij : ((univ.powersetCard m0).filter (fun U => T ⊆ U)).card =
                ((univ \ T).powersetCard (m0 - 3)).card := by
              apply Finset.card_bij (fun U _ => U \ T)
              · intro U hU
                obtain ⟨hUm, hTU⟩ := mem_filter.mp hU
                refine mem_powersetCard.mpr ⟨?_, ?_⟩
                · intro x hx
                  exact mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hx).2⟩
                · rw [card_sdiff_of_subset hTU, (mem_powersetCard.mp hUm).2, hT3]
              · intro U1 hU1 U2 hU2 heq
                have h1 := (mem_filter.mp hU1).2
                have h2 := (mem_filter.mp hU2).2
                rw [← sdiff_union_of_subset h1, ← sdiff_union_of_subset h2, heq]
              · intro W hW
                obtain ⟨hWsub, hWcard⟩ := mem_powersetCard.mp hW
                have hdisj : Disjoint W T := by
                  rw [Finset.disjoint_left]
                  intro x hxW hxT
                  exact (mem_sdiff.mp (hWsub hxW)).2 hxT
                refine ⟨W ∪ T, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, ?_⟩, subset_union_right⟩, ?_⟩
                · rw [card_union_of_disjoint hdisj, hWcard, hT3]; omega
                · exact union_sdiff_cancel_right hdisj
            rw [hbij, card_powersetCard, card_sdiff_of_subset (subset_univ T), card_univ,
              Fintype.card_fin, hT3]
      _ = (G.cliqueFinset 3).card * (n - 3).choose (m0 - 3) := by
            rw [Finset.sum_const, smul_eq_mul]
  have hid : n.choose 3 * (n - 3).choose (m0 - 3) = n.choose m0 * m0.choose 3 := by
    have h2 : n.choose 3 * (n - 3).choose (m0 - 3) = n.choose m0 * m0.choose 3 := by
      have hpos2 : 0 < (3 : ℕ).factorial * (m0 - 3).factorial :=
        Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
      have heq :
          (n.choose 3 * (n - 3).choose (m0 - 3)) *
            ((3 : ℕ).factorial * (m0 - 3).factorial * (n - m0).factorial) =
          (n.choose m0 * m0.choose 3) *
            ((3 : ℕ).factorial * (m0 - 3).factorial * (n - m0).factorial) := by
        have hf1 : n.choose 3 * (3 : ℕ).factorial * (n - 3).factorial = n.factorial :=
          Nat.choose_mul_factorial_mul_factorial (by omega : 3 ≤ n)
        have hf2 : (n - 3).choose (m0 - 3) * (m0 - 3).factorial * (n - m0).factorial =
            (n - 3).factorial := by
          have hsub : n - 3 - (m0 - 3) = n - m0 := by omega
          rw [← hsub]
          exact Nat.choose_mul_factorial_mul_factorial (by omega : m0 - 3 ≤ n - 3)
        have hf3 : n.choose m0 * m0.factorial * (n - m0).factorial = n.factorial :=
          Nat.choose_mul_factorial_mul_factorial hmn
        have hf4 : m0.choose 3 * (3 : ℕ).factorial * (m0 - 3).factorial = m0.factorial :=
          Nat.choose_mul_factorial_mul_factorial hm3
        calc (n.choose 3 * (n - 3).choose (m0 - 3)) *
              ((3 : ℕ).factorial * (m0 - 3).factorial * (n - m0).factorial)
            = (n.choose 3 * (3 : ℕ).factorial) *
              ((n - 3).choose (m0 - 3) * (m0 - 3).factorial * (n - m0).factorial) := by ring
          _ = (n.choose 3 * (3 : ℕ).factorial) * (n - 3).factorial := by rw [hf2]
          _ = n.factorial := hf1
          _ = n.choose m0 * m0.factorial * (n - m0).factorial := hf3.symm
          _ = n.choose m0 * (m0.choose 3 * (3 : ℕ).factorial * (m0 - 3).factorial) *
              (n - m0).factorial := by rw [hf4]
          _ = (n.choose m0 * m0.choose 3) *
              ((3 : ℕ).factorial * (m0 - 3).factorial * (n - m0).factorial) := by ring
      exact Nat.eq_of_mul_eq_mul_right (Nat.mul_pos hpos2 (Nat.factorial_pos _)) heq
    exact h2
  have hmul : n.choose m0 * (t0 * n.choose 3) ≤
      n.choose m0 * (m0.choose 3 * (G.cliqueFinset 3).card) := by
    calc n.choose m0 * (t0 * n.choose 3)
        = (t0 * n.choose m0) * n.choose 3 := by ring
      _ ≤ ((G.cliqueFinset 3).card * (n - 3).choose (m0 - 3)) * n.choose 3 := by
            rw [← hdc]; exact Nat.mul_le_mul_right _ hsum_lb
      _ = (G.cliqueFinset 3).card * (n.choose 3 * (n - 3).choose (m0 - 3)) := by ring
      _ = (G.cliqueFinset 3).card * (n.choose m0 * m0.choose 3) := by rw [hid]
      _ = n.choose m0 * (m0.choose 3 * (G.cliqueFinset 3).card) := by ring
  exact Nat.le_of_mul_le_mul_left hmul (Nat.choose_pos hmn)

private lemma ramsey_3_6 {m : ℕ} {G : SimpleGraph (Fin m)}
    (S : Finset (Fin m))
    (h3 : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c))
    (hS : 20 ≤ S.card) :
    ∃ I ⊆ S, I.card = 6 ∧ ∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj a b := by
  obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  let N := (S.erase v).filter (G.Adj v)
  let M := (S.erase v).filter (fun u => ¬ G.Adj v u)
  have hNM : N.card + M.card = S.card - 1 := by
    rw [card_filter_add_not, card_erase_of_mem hv]
  by_cases hN6 : 6 ≤ N.card
  · obtain ⟨I, hIN, hIcard⟩ := Finset.exists_subset_card_eq hN6
    refine ⟨I, hIN.trans ((filter_subset _ _).trans (erase_subset _ _)), hIcard, ?_⟩
    intro a ha b hb hab
    have ha' := mem_filter.mp (hIN ha)
    have hb' := mem_filter.mp (hIN hb)
    exact h3 v hv a (mem_of_mem_erase ha'.1) b (mem_of_mem_erase hb'.1) ⟨ha'.2, hb'.2, hab⟩
  · have hM14 : 14 ≤ M.card := by omega
    have hMsub : M ⊆ S := (filter_subset _ _).trans (erase_subset _ _)
    obtain ⟨J, hJM, hJcard, hJind⟩ := ramsey_3_5 M
      (fun a ha b hb c hc => h3 a (hMsub ha) b (hMsub hb) c (hMsub hc)) hM14
    have hvJ : v ∉ J := fun hv' => (mem_erase.mp (mem_filter.mp (hJM hv')).1).1 rfl
    refine ⟨insert v J, insert_subset hv (hJM.trans hMsub),
      by rw [card_insert_of_notMem hvJ, hJcard], ?_⟩
    intro a ha b hb
    rcases mem_insert.mp ha with rfl | haJ <;> rcases mem_insert.mp hb with rfl | hbJ
    · exact G.loopless.irrefl _
    · exact (mem_filter.mp (hJM hbJ)).2
    · exact fun h => (mem_filter.mp (hJM haJ)).2 h.symm
    · exact hJind a haJ b hbJ

private lemma ramsey_4_6 {m : ℕ} {G : SimpleGraph (Fin m)} (h4 : G.CliqueFree 4)
    (S : Finset (Fin m)) (hS : 52 ≤ S.card) :
    ∃ I ⊆ S, I.card = 6 ∧ ∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj a b := by
  obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  let N := (S.erase v).filter (G.Adj v)
  let M := (S.erase v).filter (fun u => ¬ G.Adj v u)
  have hNM : N.card + M.card = S.card - 1 := by
    rw [card_filter_add_not, card_erase_of_mem hv]
  by_cases hN20 : 20 ≤ N.card
  · obtain ⟨I, hIN, hIcard, hIind⟩ := ramsey_3_6 N
      (no_tri_of_adj_cliqueFree4 h4 v (fun x hx => (mem_filter.mp hx).2)) hN20
    exact ⟨I, hIN.trans ((filter_subset _ _).trans (erase_subset _ _)), hIcard, hIind⟩
  · have hM32 : 32 ≤ M.card := by omega
    obtain ⟨J, hJM, hJcard, hJind⟩ := ramsey_4_5 h4 M hM32
    have hvJ : v ∉ J := fun hv' => (mem_erase.mp (mem_filter.mp (hJM hv')).1).1 rfl
    refine ⟨insert v J, insert_subset hv (hJM.trans ((filter_subset _ _).trans (erase_subset _ _))),
      by rw [card_insert_of_notMem hvJ, hJcard], ?_⟩
    intro a ha b hb
    rcases mem_insert.mp ha with rfl | haJ <;> rcases mem_insert.mp hb with rfl | hbJ
    · exact G.loopless.irrefl _
    · exact (mem_filter.mp (hJM hbJ)).2
    · exact fun h => (mem_filter.mp (hJM haJ)).2 h.symm
    · exact hJind a haJ b hbJ

private lemma local_peeling_setup_gen {m k : ℕ} {G : SimpleGraph (Fin m)}
    (hk1 : 1 ≤ k)
    (h4 : G.CliqueFree 4)
    (hdeg : ∀ v, (univ.filter (G.Adj v)).card ≤ k)
    (halpha : ∀ U : Finset (Fin m), U.card = k + 1 →
      ∃ a ∈ U, ∃ b ∈ U, ∃ c ∈ U, G.Adj a b ∧ G.Adj a c ∧ G.Adj b c)
    (w : Fin m) :
    let N := univ.filter (G.Adj w)
    let R := (univ.erase w) \ N
    let twoT := ∑ a ∈ N, (N.filter (G.Adj a)).card
    let kz : Fin m → ℕ := fun z => (N.filter (G.Adj z)).card
    let twoE : Fin m → ℕ := fun z =>
      ∑ a ∈ N.filter (G.Adj z), ((N.filter (G.Adj z)).filter (G.Adj a)).card
    let A := R.filter (fun z => 0 < twoE z)
    (2 * twoT ≤ N.card * N.card) ∧
    (Even twoT) ∧
    (∑ z ∈ R, twoE z = ∑ z ∈ A, twoE z) ∧
    (Even (∑ z ∈ R, twoE z)) ∧
    ((∑ z ∈ R, kz z) + twoT ≤ (k - 1) * N.card) ∧
    (∀ z ∈ A, 2 ≤ kz z) ∧
    (∀ z ∈ R, 2 * twoE z ≤ kz z * kz z) ∧
    (∀ z ∈ R, twoE z ≤ twoT) ∧
    (∀ z ∈ R, Even (twoE z)) ∧
    (∀ r4 : ℕ, (∀ S : Finset (Fin m), r4 ≤ S.card →
        ∃ I ⊆ S, I.card = (k + 1) - N.card ∧ ∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj a b) →
      m ≤ N.card + A.card + r4) := by
  intro N R twoT kz twoE A
  have hN3 := no_tri_of_adj_cliqueFree4 h4 w (S := N) (fun x hx => (mem_filter.mp hx).2)
  have hMantelT : 2 * twoT ≤ N.card * N.card := by
    simpa [sq] using mantel_ordered_edges G N hN3
  have hEvenT : Even twoT := sum_filter_adj_even G N
  have htwoS_eq : ∑ z ∈ R, twoE z = ∑ z ∈ A, twoE z := by
    symm
    refine Finset.sum_subset (filter_subset _ _) ?_
    intro z hz hnotA
    have : ¬ 0 < twoE z := fun hpos => hnotA (mem_filter.mpr ⟨hz, hpos⟩)
    omega
  have hEvenE : ∀ z ∈ R, Even (twoE z) := fun z _ => sum_filter_adj_even G (N.filter (G.Adj z))
  have hEvenS : Even (∑ z ∈ R, twoE z) := by
    have : ∀ s : Finset (Fin m), (∀ z ∈ s, Even (twoE z)) → Even (∑ z ∈ s, twoE z) := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro _; exact ⟨0, by simp⟩
      | @insert x s hx ih =>
        intro hs
        rw [Finset.sum_insert hx]
        exact (hs x (mem_insert_self x s)).add (ih fun y hy => hs y (mem_insert_of_mem hy))
    exact this R hEvenE
  have hsum_k : (∑ z ∈ R, kz z) + twoT ≤ (k - 1) * N.card := by
    have hcross : ∑ z ∈ R, kz z = ∑ a ∈ N, (R.filter (G.Adj a)).card := by
      simp_rw [kz, Finset.card_filter]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro a _
      apply Finset.sum_congr rfl; intro z _
      by_cases h : G.Adj z a
      · simp [h, h.symm]
      · have h' : ¬ G.Adj a z := fun hau => h hau.symm
        simp [h, h']
    rw [hcross, ← Finset.sum_add_distrib]
    calc ∑ a ∈ N, ((R.filter (G.Adj a)).card + (N.filter (G.Adj a)).card)
        ≤ ∑ _a ∈ N, (k - 1) := by
          refine Finset.sum_le_sum fun a ha => ?_
          have hwa : G.Adj w a := (mem_filter.mp ha).2
          have hNR : Disjoint (R.filter (G.Adj a)) (N.filter (G.Adj a)) :=
            Disjoint.mono (filter_subset _ _) (filter_subset _ _) disjoint_sdiff_self_left
          have hw_not : w ∉ (R.filter (G.Adj a)) ∪ (N.filter (G.Adj a)) := by
            simp [R, N]
          have hsub : insert w ((R.filter (G.Adj a)) ∪ (N.filter (G.Adj a))) ⊆
              univ.filter (G.Adj a) := by
            intro x hx
            rcases mem_insert.mp hx with rfl | hx'
            · exact mem_filter.mpr ⟨mem_univ _, hwa.symm⟩
            · rcases mem_union.mp hx' with hxR | hxN
              · exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hxR).2⟩
              · exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hxN).2⟩
          have hcard := Finset.card_le_card hsub
          rw [card_insert_of_notMem hw_not, card_union_of_disjoint hNR] at hcard
          have hd := hdeg a
          omega
      _ = (k - 1) * N.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hA2 : ∀ z ∈ A, 2 ≤ kz z := by
    intro z hz
    have hpos : 0 < twoE z := (mem_filter.mp hz).2
    have hex : ∃ a ∈ N.filter (G.Adj z), 0 < ((N.filter (G.Adj z)).filter (G.Adj a)).card := by
      by_contra hall
      push Not at hall
      have h0 : twoE z = 0 := Finset.sum_eq_zero fun a ha => Nat.eq_zero_of_le_zero (hall a ha)
      omega
    obtain ⟨a, ha, hpos2⟩ := hex
    obtain ⟨b, hb⟩ := Finset.card_pos.mp hpos2
    have hab : G.Adj a b := (mem_filter.mp hb).2
    have hb' : b ∈ N.filter (G.Adj z) := (mem_filter.mp hb).1
    have hpair : ({a, b} : Finset (Fin m)) ⊆ N.filter (G.Adj z) := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    calc 2 = ({a, b} : Finset (Fin m)).card := (card_pair hab.ne).symm
      _ ≤ kz z := Finset.card_le_card hpair
  have hMantelE : ∀ z ∈ R, 2 * twoE z ≤ kz z * kz z := fun z _ => by
    simpa [sq] using mantel_ordered_edges G (N.filter (G.Adj z))
      (fun a ha b hb c hc => hN3 a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 c (mem_filter.mp hc).1)
  have hEleT : ∀ z ∈ R, twoE z ≤ twoT := by
    intro z _
    calc twoE z
        ≤ ∑ a ∈ N.filter (G.Adj z), (N.filter (G.Adj a)).card :=
          Finset.sum_le_sum fun a _ => Finset.card_le_card (filter_subset_filter _ (filter_subset _ _))
      _ ≤ twoT := Finset.sum_le_sum_of_subset (filter_subset _ _)
  have hRam : ∀ r4 : ℕ, (∀ S : Finset (Fin m), r4 ≤ S.card →
      ∃ I ⊆ S, I.card = (k + 1) - N.card ∧ ∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj a b) →
      m ≤ N.card + A.card + r4 := by
    intro r4 hram
    have hRcard : R.card + N.card + 1 = m := by
      have hsub : N ⊆ univ.erase w := fun x hx =>
        mem_erase.mpr ⟨(mem_filter.mp hx).2.ne.symm, mem_univ x⟩
      have h1 : R.card = (univ.erase w).card - N.card := card_sdiff_of_subset hsub
      have h2 : (univ.erase w).card = m - 1 := by simp [card_erase_of_mem]
      have h3 : 1 ≤ m := by have := w.isLt; omega
      have h4' : N.card ≤ m - 1 := by have := Finset.card_le_card hsub; omega
      omega
    have hRA : (R \ A).card < r4 := by
      by_contra hge
      push Not at hge
      obtain ⟨I, hIRA, hIcard, hIind⟩ := hram (R \ A) hge
      have hNI_disj : Disjoint N I :=
        Disjoint.mono_right (hIRA.trans sdiff_subset) disjoint_sdiff_self_right
      have hUcard : (N ∪ I).card = k + 1 := by
        rw [card_union_of_disjoint hNI_disj, hIcard]
        have hNw : N.card ≤ k := hdeg w
        omega
      obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := halpha (N ∪ I) hUcard
      have hcontra : ∀ u ∈ I, ∀ x ∈ N, ∀ y ∈ N, G.Adj x y → G.Adj u x → G.Adj u y → False := by
        intro u huI x hxN y hyN hxy hux huy
        have huR := (mem_sdiff.mp (hIRA huI)).1
        have hunotA := (mem_sdiff.mp (hIRA huI)).2
        apply hunotA
        refine mem_filter.mpr ⟨huR, ?_⟩
        have hpos1 : 1 ≤ ((N.filter (G.Adj u)).filter (G.Adj x)).card :=
          Finset.card_pos.mpr ⟨y, mem_filter.mpr ⟨mem_filter.mpr ⟨hyN, huy⟩, hxy⟩⟩
        have hle := Finset.single_le_sum (f := fun a => ((N.filter (G.Adj u)).filter (G.Adj a)).card)
          (fun _ _ => Nat.zero_le _) (mem_filter.mpr ⟨hxN, hux⟩)
        change 0 < ∑ a ∈ N.filter (G.Adj u), ((N.filter (G.Adj u)).filter (G.Adj a)).card
        omega
      rcases mem_union.mp ha with haN | haI <;>
      rcases mem_union.mp hb with hbN | hbI <;>
      rcases mem_union.mp hc with hcN | hcI
      · exact hN3 a haN b hbN c hcN ⟨hab, hac, hbc⟩
      · exact hcontra c hcI a haN b hbN hab hac.symm hbc.symm
      · exact hcontra b hbI a haN c hcN hac hab.symm hbc
      · exact hIind b hbI c hcI hbc
      · exact hcontra a haI b hbN c hcN hbc hab hac
      · exact hIind a haI c hcI hac
      · exact hIind a haI b hbI hab
      · exact hIind a haI b hbI hab
    have hAs : A ⊆ R := filter_subset _ _
    have hsd : (R \ A).card = R.card - A.card := card_sdiff_of_subset hAs
    have hAle : A.card ≤ R.card := Finset.card_le_card hAs
    omega
  exact ⟨hMantelT, hEvenT, htwoS_eq, hEvenS, hsum_k, hA2, hMantelE, hEleT, hEvenE, hRam⟩

private lemma local_peeling_setup {m : ℕ} {G : SimpleGraph (Fin m)}
    (h4 : G.CliqueFree 4)
    (hdeg : ∀ v, (univ.filter (G.Adj v)).card ≤ 13)
    (halpha : ∀ U : Finset (Fin m), U.card = 14 →
      ∃ a ∈ U, ∃ b ∈ U, ∃ c ∈ U, G.Adj a b ∧ G.Adj a c ∧ G.Adj b c)
    (w : Fin m) :
    let N := univ.filter (G.Adj w)
    let R := (univ.erase w) \ N
    let twoT := ∑ a ∈ N, (N.filter (G.Adj a)).card
    let k : Fin m → ℕ := fun z => (N.filter (G.Adj z)).card
    let twoE : Fin m → ℕ := fun z =>
      ∑ a ∈ N.filter (G.Adj z), ((N.filter (G.Adj z)).filter (G.Adj a)).card
    let A := R.filter (fun z => 0 < twoE z)
    (2 * twoT ≤ N.card * N.card) ∧
    (Even twoT) ∧
    (∑ z ∈ R, twoE z = ∑ z ∈ A, twoE z) ∧
    (Even (∑ z ∈ R, twoE z)) ∧
    ((∑ z ∈ R, k z) + twoT ≤ 12 * N.card) ∧
    (∀ z ∈ A, 2 ≤ k z) ∧
    (∀ z ∈ R, 2 * twoE z ≤ k z * k z) ∧
    (∀ z ∈ R, twoE z ≤ twoT) ∧
    (∀ z ∈ R, Even (twoE z)) ∧
    (∀ r4 : ℕ, (∀ S : Finset (Fin m), r4 ≤ S.card →
        ∃ I ⊆ S, I.card = 14 - N.card ∧ ∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj a b) →
      m ≤ N.card + A.card + r4) :=
  local_peeling_setup_gen (k := 13) (by omega) h4 hdeg halpha w

private lemma local_bound_m68 {G : SimpleGraph (Fin 68)}
    (h4 : G.CliqueFree 4)
    (hdeg : ∀ v, (univ.filter (G.Adj v)).card ≤ 13)
    (halpha : ∀ U : Finset (Fin 68), U.card = 14 →
      ∃ a ∈ U, ∃ b ∈ U, ∃ c ∈ U, G.Adj a b ∧ G.Adj a c ∧ G.Adj b c)
    (w : Fin 68) :
    let N := univ.filter (G.Adj w)
    let R := (univ.erase w) \ N
    let twoT := ∑ a ∈ N, (N.filter (G.Adj a)).card
    let twoS := ∑ z ∈ R,
      ∑ a ∈ N.filter (G.Adj z), ((N.filter (G.Adj z)).filter (G.Adj a)).card
    6 * twoT + twoS + 12 * N.card ≤ 552 := by
  intro N0 R0 twoT0 twoS0
  obtain ⟨hMantelT, hEvenT, htwoS_eq, _, hsum_k, hA2, hMantelE, hEleT, hEvenE, hRam⟩ :=
    local_peeling_setup h4 hdeg halpha w
  dsimp only [N0, R0, twoT0, twoS0] at *
  set N := univ.filter (G.Adj w)
  set R := (univ.erase w) \ N
  set twoT := ∑ a ∈ N, (N.filter (G.Adj a)).card
  set twoS := ∑ z ∈ R, ∑ a ∈ N.filter (G.Adj z), ((N.filter (G.Adj z)).filter (G.Adj a)).card
  set d := N.card
  have hd13 : d ≤ 13 := hdeg w
  by_cases hd8 : d ≤ 8
  · have hpt : ∀ z ∈ R,
        (∑ a ∈ N.filter (G.Adj z), ((N.filter (G.Adj z)).filter (G.Adj a)).card) ≤
        4 * (N.filter (G.Adj z)).card := by
      intro z hz
      have hkz : (N.filter (G.Adj z)).card ≤ d := Finset.card_le_card (filter_subset _ _)
      have hM := hMantelE z hz
      nlinarith
    have hS : twoS ≤ 4 * ∑ z ∈ R, (N.filter (G.Adj z)).card := by
      calc twoS ≤ ∑ z ∈ R, 4 * (N.filter (G.Adj z)).card := Finset.sum_le_sum hpt
        _ = 4 * ∑ z ∈ R, (N.filter (G.Adj z)).card := (Finset.mul_sum _ _ _).symm
    nlinarith
  · have hd9 : 9 ≤ d := by omega
    set A := R.filter (fun z =>
      0 < ∑ a ∈ N.filter (G.Adj z), ((N.filter (G.Adj z)).filter (G.Adj a)).card)
    have hA_bound : 10 * A.card + 84 * (13 - d) ≥ 540 := by
      -- Prove exact A_min per d in {9, 10, 11, 12, 13}: 84*d - 10*A <= 552
      have hAmin : (d = 9 → 27 ≤ A.card) ∧ (d = 10 → 40 ≤ A.card) ∧
          (d = 11 → 48 ≤ A.card) ∧ (d = 12 → 52 ≤ A.card) ∧ (d = 13 → 54 ≤ A.card) := by
        refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
        · have := hRam 32 (fun S hS => by rw [h]; exact ramsey_4_5 h4 S hS); omega
        · have := hRam 18 (fun S hS => by rw [h]; exact ramsey_4_4 h4 S hS); omega
        · have := hRam 9 (fun S hS => by rw [h]; exact ramsey_4_3 h4 S hS); omega
        · have := hRam 4 (fun S hS => by rw [h]; exact ramsey_4_2 h4 S hS); omega
        · have := hRam 1 (fun S hS => by rw [h]; exact ramsey_4_1 G S hS); omega
      omega
    have h2A : 2 * A.card ≤ ∑ z ∈ A, (N.filter (G.Adj z)).card := by
      calc 2 * A.card = ∑ _z ∈ A, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ z ∈ A, (N.filter (G.Adj z)).card := Finset.sum_le_sum hA2
    have hsumA : ∑ z ∈ A, (N.filter (G.Adj z)).card ≤ ∑ z ∈ R, (N.filter (G.Adj z)).card :=
      Finset.sum_le_sum_of_subset (filter_subset _ _)
    have htwoT48 : twoT ≤ 48 := by
      have h1 : 2 * A.card + twoT ≤ 12 * d := by omega
      have hAmin : (d = 9 → 27 ≤ A.card) ∧ (d = 10 → 40 ≤ A.card) ∧
          (d = 11 → 48 ≤ A.card) ∧ (d = 12 → 52 ≤ A.card) ∧ (d = 13 → 54 ≤ A.card) := by
        refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
        · have := hRam 32 (fun S hS => by rw [h]; exact ramsey_4_5 h4 S hS); omega
        · have := hRam 18 (fun S hS => by rw [h]; exact ramsey_4_4 h4 S hS); omega
        · have := hRam 9 (fun S hS => by rw [h]; exact ramsey_4_3 h4 S hS); omega
        · have := hRam 4 (fun S hS => by rw [h]; exact ramsey_4_2 h4 S hS); omega
        · have := hRam 1 (fun S hS => by rw [h]; exact ramsey_4_1 G S hS); omega
      interval_cases d <;> omega
    have hpt : ∀ z ∈ A,
        (∑ a ∈ N.filter (G.Adj z), ((N.filter (G.Adj z)).filter (G.Adj a)).card) + 10 ≤
        6 * (N.filter (G.Adj z)).card := by
      intro z hz
      have hzR : z ∈ R := (mem_filter.mp hz).1
      have hkz2 := hA2 z hz
      have hM := hMantelE z hzR
      have hle := hEleT z hzR
      set kz := (N.filter (G.Adj z)).card
      set ez := ∑ a ∈ N.filter (G.Adj z), ((N.filter (G.Adj z)).filter (G.Adj a)).card
      by_cases hkz9 : kz ≤ 9
      · interval_cases kz <;> omega
      · omega
    have hS : twoS + 10 * A.card ≤ 6 * ∑ z ∈ A, (N.filter (G.Adj z)).card := by
      calc twoS + 10 * A.card
          = (∑ z ∈ A, ∑ a ∈ N.filter (G.Adj z), ((N.filter (G.Adj z)).filter (G.Adj a)).card) +
              ∑ _z ∈ A, 10 := by
            rw [htwoS_eq, Finset.sum_const, smul_eq_mul, mul_comm]
        _ = ∑ z ∈ A, ((∑ a ∈ N.filter (G.Adj z), ((N.filter (G.Adj z)).filter (G.Adj a)).card) + 10) :=
            (Finset.sum_add_distrib).symm
        _ ≤ ∑ z ∈ A, 6 * (N.filter (G.Adj z)).card := Finset.sum_le_sum hpt
        _ = 6 * ∑ z ∈ A, (N.filter (G.Adj z)).card := (Finset.mul_sum _ _ _).symm
    omega

private lemma no_k4free_k13_m68 (G : SimpleGraph (Fin 68))
    (h4 : G.CliqueFree 4)
    (hdeg : ∀ v, (univ.filter (G.Adj v)).card ≤ 13) :
    ∃ I : Finset (Fin 68), I.card = 14 ∧
      ∀ a ∈ I, ∀ b ∈ I, ∀ c ∈ I, ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c) := by
  by_contra hno
  push Not at hno
  have halpha : ∀ U : Finset (Fin 68), U.card = 14 →
      ∃ a ∈ U, ∃ b ∈ U, ∃ c ∈ U, G.Adj a b ∧ G.Adj a c ∧ G.Adj b c := hno
  let Tset := (univ.powersetCard 3).filter (fun t => G.IsNClique 3 t)
  have hdeCaen : 68 * (68 - 1) * (68 - 13) ≤ 3 * 13 * (13 - 1) * Tset.card := by
    refine de_caen_hypergraph Tset (fun T hT => (mem_powersetCard.mp (mem_filter.mp hT).1).2)
      (by omega) (by omega) ?_
    intro S hScard
    obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := halpha S hScard
    refine ⟨{a, b, c}, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, ?_⟩, ?_⟩, ?_⟩
    · rw [card_insert_of_notMem (by simp [hab.ne, hac.ne]), card_pair hbc.ne]
    · refine ⟨?_, by rw [card_insert_of_notMem (by simp [hab.ne, hac.ne]), card_pair hbc.ne]⟩
      intro x hx y hy hxy
      simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      · exact absurd rfl hxy
      · exact hab
      · exact hac
      · exact hab.symm
      · exact absurd rfl hxy
      · exact hbc
      · exact hac.symm
      · exact hbc.symm
      · exact absurd rfl hxy
    · intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
  have hTeq : Tset = G.cliqueFinset 3 := by
    ext t
    simp [Tset, SimpleGraph.mem_cliqueFinset_iff, mem_powersetCard, SimpleGraph.isNClique_iff]
  have ht536 : 536 ≤ (G.cliqueFinset 3).card := by rw [← hTeq]; omega
  have hTsum := sum_link_ordered_edges_eq_six_tri G
  have hSsum := sum_twoS_lower h4
  have hloc : ∑ w : Fin 68,
      (6 * (∑ a ∈ univ.filter (G.Adj w), ((univ.filter (G.Adj w)).filter (G.Adj a)).card) +
       (∑ z ∈ (univ.erase w) \ (univ.filter (G.Adj w)),
          ∑ a ∈ (univ.filter (G.Adj w)).filter (G.Adj z),
            (((univ.filter (G.Adj w)).filter (G.Adj z)).filter (G.Adj a)).card) +
       12 * (univ.filter (G.Adj w)).card) ≤ 552 * 68 := by
    calc _ ≤ ∑ _w : Fin 68, 552 := Finset.sum_le_sum fun w _ => local_bound_m68 h4 hdeg halpha w
      _ = 552 * 68 := by simp [mul_comm]
  simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hloc
  change 6 * _ + _ + 12 * _ ≤ 552 * 68 at hloc
  dsimp only at hTsum hSsum
  omega

private lemma local_bound_m67 {G : SimpleGraph (Fin 67)}
    (h4 : G.CliqueFree 4)
    (hdeg : ∀ v, (univ.filter (G.Adj v)).card ≤ 13)
    (halpha : ∀ U : Finset (Fin 67), U.card = 14 →
      ∃ a ∈ U, ∃ b ∈ U, ∃ c ∈ U, G.Adj a b ∧ G.Adj a c ∧ G.Adj b c)
    (w : Fin 67) :
    let N := univ.filter (G.Adj w)
    let R := (univ.erase w) \ N
    let twoT := ∑ a ∈ N, (N.filter (G.Adj a)).card
    let twoS := ∑ z ∈ R,
      ∑ a ∈ N.filter (G.Adj z), ((N.filter (G.Adj z)).filter (G.Adj a)).card
    5 * twoT + twoS + 12 * N.card ≤ 512 := by
  intro N0 R0 twoT0 twoS0
  obtain ⟨hMantelT, hEvenT, htwoS_eq, hEvenS, hsum_k, hA2, hMantelE, hEleT, hEvenE, hRam⟩ :=
    local_peeling_setup h4 hdeg halpha w
  dsimp only [N0, R0, twoT0, twoS0] at *
  set N := univ.filter (G.Adj w)
  set R := (univ.erase w) \ N
  set twoT := ∑ a ∈ N, (N.filter (G.Adj a)).card
  set twoS := ∑ z ∈ R, ∑ a ∈ N.filter (G.Adj z), ((N.filter (G.Adj z)).filter (G.Adj a)).card
  set d := N.card
  have hd13 : d ≤ 13 := hdeg w
  by_cases hd8 : d ≤ 8
  · have hpt : ∀ z ∈ R,
        (∑ a ∈ N.filter (G.Adj z), ((N.filter (G.Adj z)).filter (G.Adj a)).card) ≤
        4 * (N.filter (G.Adj z)).card := by
      intro z hz
      have hkz : (N.filter (G.Adj z)).card ≤ d := Finset.card_le_card (filter_subset _ _)
      have hM := hMantelE z hz
      nlinarith
    have hS : twoS ≤ 4 * ∑ z ∈ R, (N.filter (G.Adj z)).card := by
      calc twoS ≤ ∑ z ∈ R, 4 * (N.filter (G.Adj z)).card := Finset.sum_le_sum hpt
        _ = 4 * ∑ z ∈ R, (N.filter (G.Adj z)).card := (Finset.mul_sum _ _ _).symm
    nlinarith
  · set A := R.filter (fun z =>
      0 < ∑ a ∈ N.filter (G.Adj z), ((N.filter (G.Adj z)).filter (G.Adj a)).card)
    have h2A : 2 * A.card ≤ ∑ z ∈ A, (N.filter (G.Adj z)).card := by
      calc 2 * A.card = ∑ _z ∈ A, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ z ∈ A, (N.filter (G.Adj z)).card := Finset.sum_le_sum hA2
    have hsumA : ∑ z ∈ A, (N.filter (G.Adj z)).card ≤ ∑ z ∈ R, (N.filter (G.Adj z)).card :=
      Finset.sum_le_sum_of_subset (filter_subset _ _)
    by_cases hd12 : d ≤ 12
    · have hAmin : (d = 9 → 26 ≤ A.card) ∧ (d = 10 → 39 ≤ A.card) ∧
          (d = 11 → 47 ≤ A.card) ∧ (d = 12 → 51 ≤ A.card) := by
        refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
        · have := hRam 32 (fun S hS => by rw [h]; exact ramsey_4_5 h4 S hS); omega
        · have := hRam 18 (fun S hS => by rw [h]; exact ramsey_4_4 h4 S hS); omega
        · have := hRam 9 (fun S hS => by rw [h]; exact ramsey_4_3 h4 S hS); omega
        · have := hRam 4 (fun S hS => by rw [h]; exact ramsey_4_2 h4 S hS); omega
      have htwoT48 : twoT ≤ 48 := by
        have h1 : 2 * A.card + twoT ≤ 12 * d := by omega
        interval_cases d <;> omega
      have hpt : ∀ z ∈ A,
          (∑ a ∈ N.filter (G.Adj z), ((N.filter (G.Adj z)).filter (G.Adj a)).card) + 10 ≤
          6 * (N.filter (G.Adj z)).card := by
        intro z hz
        have hzR : z ∈ R := (mem_filter.mp hz).1
        have hkz2 := hA2 z hz
        have hM := hMantelE z hzR
        have hle := hEleT z hzR
        set kz := (N.filter (G.Adj z)).card
        by_cases hkz9 : kz ≤ 9
        · interval_cases kz <;> omega
        · omega
      have hS : twoS + 10 * A.card ≤ 6 * ∑ z ∈ A, (N.filter (G.Adj z)).card := by
        calc twoS + 10 * A.card
            = (∑ z ∈ A, ∑ a ∈ N.filter (G.Adj z), ((N.filter (G.Adj z)).filter (G.Adj a)).card) +
                ∑ _z ∈ A, 10 := by
              rw [htwoS_eq, Finset.sum_const, smul_eq_mul, mul_comm]
          _ = ∑ z ∈ A, ((∑ a ∈ N.filter (G.Adj z), ((N.filter (G.Adj z)).filter (G.Adj a)).card) + 10) :=
              (Finset.sum_add_distrib).symm
          _ ≤ ∑ z ∈ A, 6 * (N.filter (G.Adj z)).card := Finset.sum_le_sum hpt
          _ = 6 * ∑ z ∈ A, (N.filter (G.Adj z)).card := (Finset.mul_sum _ _ _).symm
      interval_cases d <;> omega
    · -- d = 13: need 5 * twoT + twoS <= 356
      have hd_eq : d = 13 := by omega
      have hA53 : 53 ≤ A.card := by
        have := hRam 1 (fun S hS => by rw [hd_eq]; exact ramsey_4_1 G S hS)
        omega
      by_cases hall : ∀ z ∈ A,
          (∑ a ∈ N.filter (G.Adj z), ((N.filter (G.Adj z)).filter (G.Adj a)).card) + 8 ≤
          5 * (N.filter (G.Adj z)).card
      · have hS : twoS + 8 * A.card ≤ 5 * ∑ z ∈ A, (N.filter (G.Adj z)).card := by
          calc twoS + 8 * A.card
              = (∑ z ∈ A, ∑ a ∈ N.filter (G.Adj z), ((N.filter (G.Adj z)).filter (G.Adj a)).card) +
                  ∑ _z ∈ A, 8 := by
                rw [htwoS_eq, Finset.sum_const, smul_eq_mul, mul_comm]
            _ = ∑ z ∈ A, ((∑ a ∈ N.filter (G.Adj z), ((N.filter (G.Adj z)).filter (G.Adj a)).card) + 8) :=
                (Finset.sum_add_distrib).symm
            _ ≤ ∑ z ∈ A, 5 * (N.filter (G.Adj z)).card := Finset.sum_le_sum hall
            _ = 5 * ∑ z ∈ A, (N.filter (G.Adj z)).card := (Finset.mul_sum _ _ _).symm
        omega
      · push Not at hall
        obtain ⟨z0, hz0A, hbad⟩ := hall
        have hz0R : z0 ∈ R := (mem_filter.mp hz0A).1
        have hkz0_2 := hA2 z0 hz0A
        have hMz0 := hMantelE z0 hz0R
        have hEz0_le := hEleT z0 hz0R
        have hEz0_even := hEvenE z0 hz0R
        set kz0 := (N.filter (G.Adj z0)).card
        set ez0 := ∑ a ∈ N.filter (G.Adj z0), ((N.filter (G.Adj z0)).filter (G.Adj a)).card
        have hkz0_ge9 : 9 ≤ kz0 := by
          by_contra hlt9
          interval_cases kz0 <;> omega
        have hez0_ge38 : 38 ≤ ez0 := by
          obtain ⟨t0, ht0⟩ := hEz0_even
          omega
        have hsum_er : kz0 + ∑ z ∈ A.erase z0, (N.filter (G.Adj z)).card =
            ∑ z ∈ A, (N.filter (G.Adj z)).card :=
          Finset.add_sum_erase A (fun z => (N.filter (G.Adj z)).card) hz0A
        have hsum_er_lb : 2 * (A.card - 1) ≤ ∑ z ∈ A.erase z0, (N.filter (G.Adj z)).card := by
          calc 2 * (A.card - 1) = ∑ _z ∈ A.erase z0, 2 := by
                rw [Finset.sum_const, card_erase_of_mem hz0A, smul_eq_mul, mul_comm]
            _ ≤ ∑ z ∈ A.erase z0, (N.filter (G.Adj z)).card :=
                Finset.sum_le_sum fun z hz => hA2 z (mem_of_mem_erase hz)
        have htwoT_range : 38 ≤ twoT ∧ twoT ≤ 42 := by
          obtain ⟨tT, htT⟩ := hEvenT
          omega
        have hkz0_eq9 : kz0 = 9 := by omega
        have hkz_other : ∀ z ∈ A.erase z0, (N.filter (G.Adj z)).card + twoT ≤ 45 := by
          intro z hz
          have h1 := Finset.add_sum_erase (A.erase z0) (fun u => (N.filter (G.Adj u)).card) hz
          have h2 : 2 * (A.card - 2) ≤ ∑ u ∈ (A.erase z0).erase z, (N.filter (G.Adj u)).card := by
            calc 2 * (A.card - 2) = ∑ _u ∈ (A.erase z0).erase z, 2 := by
                  rw [Finset.sum_const, card_erase_of_mem hz, card_erase_of_mem hz0A, smul_eq_mul, mul_comm]
                  omega
              _ ≤ ∑ u ∈ (A.erase z0).erase z, (N.filter (G.Adj u)).card :=
                  Finset.sum_le_sum fun u hu => hA2 u (mem_of_mem_erase (mem_of_mem_erase hu))
          omega
        have htwoS_split : twoS = ez0 + ∑ z ∈ A.erase z0,
            ∑ a ∈ N.filter (G.Adj z), ((N.filter (G.Adj z)).filter (G.Adj a)).card := by
          rw [htwoS_eq, ← Finset.add_sum_erase A _ hz0A]
        obtain ⟨tT, htT⟩ := hEvenT
        have htT_cases : twoT = 38 ∨ twoT = 40 ∨ twoT = 42 := by omega
        rcases htT_cases with h38 | h40 | h42
        · -- twoT = 38
          have hpt : ∀ z ∈ A.erase z0,
              (∑ a ∈ N.filter (G.Adj z), ((N.filter (G.Adj z)).filter (G.Adj a)).card) + 8 ≤
              5 * (N.filter (G.Adj z)).card := by
            intro z hz
            have hzA := mem_of_mem_erase hz
            have hkz2 := hA2 z hzA
            have hkz7 : (N.filter (G.Adj z)).card ≤ 7 := by have := hkz_other z hz; omega
            have hM := hMantelE z (mem_filter.mp hzA).1
            set kz := (N.filter (G.Adj z)).card
            interval_cases kz <;> omega
          have hSrem : (∑ z ∈ A.erase z0,
              ∑ a ∈ N.filter (G.Adj z), ((N.filter (G.Adj z)).filter (G.Adj a)).card) +
              8 * (A.card - 1) ≤ 5 * ∑ z ∈ A.erase z0, (N.filter (G.Adj z)).card := by
            calc _ = ∑ z ∈ A.erase z0,
                  ((∑ a ∈ N.filter (G.Adj z), ((N.filter (G.Adj z)).filter (G.Adj a)).card) + 8) := by
                  rw [Finset.sum_add_distrib, Finset.sum_const, card_erase_of_mem hz0A, smul_eq_mul, mul_comm]
              _ ≤ ∑ z ∈ A.erase z0, 5 * (N.filter (G.Adj z)).card := Finset.sum_le_sum hpt
              _ = 5 * ∑ z ∈ A.erase z0, (N.filter (G.Adj z)).card := (Finset.mul_sum _ _ _).symm
          obtain ⟨tS, htS⟩ := hEvenS
          omega
        · -- twoT = 40
          have hpt : ∀ z ∈ A.erase z0,
              (∑ a ∈ N.filter (G.Adj z), ((N.filter (G.Adj z)).filter (G.Adj a)).card) + 6 ≤
              4 * (N.filter (G.Adj z)).card := by
            intro z hz
            have hzA := mem_of_mem_erase hz
            have hkz2 := hA2 z hzA
            have hkz5 : (N.filter (G.Adj z)).card ≤ 5 := by have := hkz_other z hz; omega
            have hM := hMantelE z (mem_filter.mp hzA).1
            set kz := (N.filter (G.Adj z)).card
            interval_cases kz <;> omega
          have hSrem : (∑ z ∈ A.erase z0,
              ∑ a ∈ N.filter (G.Adj z), ((N.filter (G.Adj z)).filter (G.Adj a)).card) +
              6 * (A.card - 1) ≤ 4 * ∑ z ∈ A.erase z0, (N.filter (G.Adj z)).card := by
            calc _ = ∑ z ∈ A.erase z0,
                  ((∑ a ∈ N.filter (G.Adj z), ((N.filter (G.Adj z)).filter (G.Adj a)).card) + 6) := by
                  rw [Finset.sum_add_distrib, Finset.sum_const, card_erase_of_mem hz0A, smul_eq_mul, mul_comm]
              _ ≤ ∑ z ∈ A.erase z0, 4 * (N.filter (G.Adj z)).card := Finset.sum_le_sum hpt
              _ = 4 * ∑ z ∈ A.erase z0, (N.filter (G.Adj z)).card := (Finset.mul_sum _ _ _).symm
          omega
        · -- twoT = 42
          have hez0_40 : ez0 ≤ 40 := by rw [hkz0_eq9] at hMz0; omega
          have hpt : ∀ z ∈ A.erase z0,
              (∑ a ∈ N.filter (G.Adj z), ((N.filter (G.Adj z)).filter (G.Adj a)).card) + 2 ≤
              2 * (N.filter (G.Adj z)).card := by
            intro z hz
            have hzA := mem_of_mem_erase hz
            have hkz2 := hA2 z hzA
            have hkz3 : (N.filter (G.Adj z)).card ≤ 3 := by have := hkz_other z hz; omega
            have hM := hMantelE z (mem_filter.mp hzA).1
            set kz := (N.filter (G.Adj z)).card
            interval_cases kz <;> omega
          have hSrem : (∑ z ∈ A.erase z0,
              ∑ a ∈ N.filter (G.Adj z), ((N.filter (G.Adj z)).filter (G.Adj a)).card) +
              2 * (A.card - 1) ≤ 2 * ∑ z ∈ A.erase z0, (N.filter (G.Adj z)).card := by
            calc _ = ∑ z ∈ A.erase z0,
                  ((∑ a ∈ N.filter (G.Adj z), ((N.filter (G.Adj z)).filter (G.Adj a)).card) + 2) := by
                  rw [Finset.sum_add_distrib, Finset.sum_const, card_erase_of_mem hz0A, smul_eq_mul, mul_comm]
              _ ≤ ∑ z ∈ A.erase z0, 2 * (N.filter (G.Adj z)).card := Finset.sum_le_sum hpt
              _ = 2 * ∑ z ∈ A.erase z0, (N.filter (G.Adj z)).card := (Finset.mul_sum _ _ _).symm
          omega

private lemma no_k4free_k13_m67 (G : SimpleGraph (Fin 67))
    (h4 : G.CliqueFree 4)
    (hdeg : ∀ v, (univ.filter (G.Adj v)).card ≤ 13) :
    ∃ I : Finset (Fin 67), I.card = 14 ∧
      ∀ a ∈ I, ∀ b ∈ I, ∀ c ∈ I, ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c) := by
  by_contra hno
  push Not at hno
  have hkns := kns_27_7_6 (n := 67) (k := 13) (m0 := 25) (t0 := 25) h4 hno
    (by omega) (by omega) (fun t ht => by omega)
  have ht521 : 521 ≤ (G.cliqueFinset 3).card := by
    have hc67 : Nat.choose 67 3 = 47905 := by decide
    have hc25 : Nat.choose 25 3 = 2300 := by decide
    rw [hc67, hc25] at hkns
    omega
  have hTsum := sum_link_ordered_edges_eq_six_tri G
  have hSsum := sum_twoS_lower h4
  have hloc : ∑ w : Fin 67,
      (5 * (∑ a ∈ univ.filter (G.Adj w), ((univ.filter (G.Adj w)).filter (G.Adj a)).card) +
       (∑ z ∈ (univ.erase w) \ (univ.filter (G.Adj w)),
          ∑ a ∈ (univ.filter (G.Adj w)).filter (G.Adj z),
            (((univ.filter (G.Adj w)).filter (G.Adj z)).filter (G.Adj a)).card) +
       12 * (univ.filter (G.Adj w)).card) ≤ 512 * 67 := by
    calc _ ≤ ∑ _w : Fin 67, 512 := Finset.sum_le_sum fun w _ => local_bound_m67 h4 hdeg hno w
      _ = 512 * 67 := by simp [mul_comm]
  simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hloc
  change 5 * _ + _ + 12 * _ ≤ 512 * 67 at hloc
  dsimp only at hTsum hSsum
  omega

private lemma no_k4free_k13 {m : ℕ} (hm : 67 ≤ m) (G : SimpleGraph (Fin m))
    (h4 : G.CliqueFree 4)
    (hdeg : ∀ v, (univ.filter (G.Adj v)).card ≤ 13) :
    ∃ I : Finset (Fin m), I.card = 14 ∧
      ∀ a ∈ I, ∀ b ∈ I, ∀ c ∈ I, ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c) := by
  by_cases hm67 : m = 67
  · subst hm67; exact no_k4free_k13_m67 G h4 hdeg
  by_cases hm68 : m = 68
  · subst hm68; exact no_k4free_k13_m68 G h4 hdeg
  have hm69 : 69 ≤ m := by omega
  by_contra hno
  push Not at hno
  have hbound := all_order_full_link_peeling_de_caen (m := m) (k := 13)
    (by omega) (by omega) G h4 hdeg hno
  change 2 * (m - 1) * (m - 13) ≤ 13 * 12 * max (184 - 2 * m) 40 at hbound
  rcases le_total (184 - 2 * m) 40 with hmax | hmax
  · rw [max_eq_right hmax] at hbound
    have h1 : 1 ≤ m := by omega
    have h13 : 13 ≤ m := by omega
    zify [h1, h13] at hbound
    nlinarith
  · rw [max_eq_left hmax] at hbound
    have h1 : 1 ≤ m := by omega
    have h13 : 13 ≤ m := by omega
    have hm92 : 2 * m ≤ 184 := by omega
    zify [h1, h13, hm92] at hbound
    nlinarith

private lemma local_bound_k14_m77 {G : SimpleGraph (Fin 77)}
    (h4 : G.CliqueFree 4)
    (hdeg : ∀ v, (univ.filter (G.Adj v)).card ≤ 14)
    (halpha : ∀ U : Finset (Fin 77), U.card = 15 →
      ∃ a ∈ U, ∃ b ∈ U, ∃ c ∈ U, G.Adj a b ∧ G.Adj a c ∧ G.Adj b c)
    (w : Fin 77) :
    let N := univ.filter (G.Adj w)
    6 * (∑ a ∈ N, (N.filter (G.Adj a)).card) +
      (∑ z ∈ (univ.erase w) \ N,
        ∑ a ∈ N.filter (G.Adj z), ((N.filter (G.Adj z)).filter (G.Adj a)).card) +
      12 * N.card ≤ 647 := by
  have hsetup := local_peeling_setup_gen (k := 14) (by omega) h4 hdeg halpha w
  dsimp only at hsetup ⊢
  set N := univ.filter (G.Adj w)
  set R := (univ.erase w) \ N
  set twoT := ∑ a ∈ N, (N.filter (G.Adj a)).card
  set twoS := ∑ z ∈ R, ∑ a ∈ N.filter (G.Adj z), ((N.filter (G.Adj z)).filter (G.Adj a)).card
  set A := R.filter (fun z =>
    0 < ∑ a ∈ N.filter (G.Adj z), ((N.filter (G.Adj z)).filter (G.Adj a)).card)
  obtain ⟨hMantelT, hEvenT, htwoS_eq, _, hsum_k, hA2, hMantelE, hEleT, _, hRam⟩ := hsetup
  have hd_le : N.card ≤ 14 := hdeg w
  set d := N.card
  have hsum_k_A : (∑ z ∈ A, (N.filter (G.Adj z)).card) + twoT ≤ 13 * d := by
    have hle : ∑ z ∈ A, (N.filter (G.Adj z)).card ≤ ∑ z ∈ R, (N.filter (G.Adj z)).card :=
      Finset.sum_le_sum_of_subset (filter_subset _ _)
    omega
  have hkz_le_d : ∀ z ∈ A, (N.filter (G.Adj z)).card ≤ d := fun z _ =>
    Finset.card_le_card (filter_subset _ _)
  by_cases hd8 : d ≤ 8
  · have hpt : ∀ z ∈ A,
        (∑ a ∈ N.filter (G.Adj z), ((N.filter (G.Adj z)).filter (G.Adj a)).card) ≤
        4 * (N.filter (G.Adj z)).card := by
      intro z hz
      have hM := hMantelE z (mem_filter.mp hz).1
      have hkd := hkz_le_d z hz
      set kz := (N.filter (G.Adj z)).card
      have : kz * kz ≤ 8 * kz := Nat.mul_le_mul_right kz (by omega)
      omega
    have hS : twoS ≤ 4 * ∑ z ∈ A, (N.filter (G.Adj z)).card := by
      calc twoS = ∑ z ∈ A, ∑ a ∈ N.filter (G.Adj z), ((N.filter (G.Adj z)).filter (G.Adj a)).card :=
            htwoS_eq
        _ ≤ ∑ z ∈ A, 4 * (N.filter (G.Adj z)).card := Finset.sum_le_sum hpt
        _ = 4 * ∑ z ∈ A, (N.filter (G.Adj z)).card := (Finset.mul_sum _ _ _).symm
    interval_cases d <;> omega
  by_cases hd9 : d = 9
  · have hA16 : 16 ≤ A.card := by
      have := hRam 52 (fun S hS => by rw [hd9]; exact ramsey_4_6 h4 S hS)
      omega
    have hpt : ∀ z ∈ A,
        2 * (∑ a ∈ N.filter (G.Adj z), ((N.filter (G.Adj z)).filter (G.Adj a)).card) + 18 ≤
        11 * (N.filter (G.Adj z)).card := by
      intro z hz
      have hkz2 := hA2 z hz
      have hkd := hkz_le_d z hz
      have hM := hMantelE z (mem_filter.mp hz).1
      set kz := (N.filter (G.Adj z)).card
      have hkz9 : kz ≤ 9 := by omega
      interval_cases kz <;> omega
    have hS : 2 * twoS + 18 * A.card ≤ 11 * ∑ z ∈ A, (N.filter (G.Adj z)).card := by
      calc 2 * twoS + 18 * A.card
          = (∑ z ∈ A, 2 * ∑ a ∈ N.filter (G.Adj z), ((N.filter (G.Adj z)).filter (G.Adj a)).card) +
              ∑ _z ∈ A, 18 := by
            rw [htwoS_eq, Finset.mul_sum, Finset.sum_const, smul_eq_mul, mul_comm]
        _ = ∑ z ∈ A, (2 * (∑ a ∈ N.filter (G.Adj z), ((N.filter (G.Adj z)).filter (G.Adj a)).card) + 18) :=
            (Finset.sum_add_distrib).symm
        _ ≤ ∑ z ∈ A, 11 * (N.filter (G.Adj z)).card := Finset.sum_le_sum hpt
        _ = 11 * ∑ z ∈ A, (N.filter (G.Adj z)).card := (Finset.mul_sum _ _ _).symm
    rw [hd9] at hMantelT
    omega
  · have hd10 : 10 ≤ d := by omega
    have hAlb : (d = 10 → 35 ≤ A.card) ∧ (d = 11 → 48 ≤ A.card) ∧
        (d = 12 → 56 ≤ A.card) ∧ (d = 13 → 60 ≤ A.card) ∧ (d = 14 → 62 ≤ A.card) := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro h; have := hRam 32 (fun S hS => by rw [h]; exact ramsey_4_5 h4 S hS); omega
      · intro h; have := hRam 18 (fun S hS => by rw [h]; exact ramsey_4_4 h4 S hS); omega
      · intro h; have := hRam 9 (fun S hS => by rw [h]; exact ramsey_4_3 h4 S hS); omega
      · intro h; have := hRam 4 (fun S hS => by rw [h]; exact ramsey_4_2 h4 S hS); omega
      · intro h; have := hRam 1 (fun S hS => by rw [h]; exact ramsey_4_1 G S hS); omega
    have hpt : ∀ z ∈ A,
        (∑ a ∈ N.filter (G.Adj z), ((N.filter (G.Adj z)).filter (G.Adj a)).card) + 10 ≤
        6 * (N.filter (G.Adj z)).card := by
      intro z hz
      have hkz2 := hA2 z hz
      have hM := hMantelE z (mem_filter.mp hz).1
      have hle := hEleT z (mem_filter.mp hz).1
      have hsum_er := Finset.add_sum_erase A (fun u => (N.filter (G.Adj u)).card) hz
      have h2er : 2 * (A.card - 1) ≤ ∑ u ∈ A.erase z, (N.filter (G.Adj u)).card := by
        calc 2 * (A.card - 1) = ∑ _u ∈ A.erase z, 2 := by
              rw [Finset.sum_const, card_erase_of_mem hz, smul_eq_mul, mul_comm]
          _ ≤ ∑ u ∈ A.erase z, (N.filter (G.Adj u)).card :=
              Finset.sum_le_sum fun u hu => hA2 u (mem_of_mem_erase hu)
      set kz := (N.filter (G.Adj z)).card
      by_cases hkz10 : kz ≤ 10
      · interval_cases kz <;> omega
      · interval_cases d <;> omega
    have hS : twoS + 10 * A.card ≤ 6 * ∑ z ∈ A, (N.filter (G.Adj z)).card := by
      calc twoS + 10 * A.card
          = (∑ z ∈ A, ∑ a ∈ N.filter (G.Adj z), ((N.filter (G.Adj z)).filter (G.Adj a)).card) +
              ∑ _z ∈ A, 10 := by
            rw [htwoS_eq, Finset.sum_const, smul_eq_mul, mul_comm]
        _ = ∑ z ∈ A, ((∑ a ∈ N.filter (G.Adj z), ((N.filter (G.Adj z)).filter (G.Adj a)).card) + 10) :=
            (Finset.sum_add_distrib).symm
        _ ≤ ∑ z ∈ A, 6 * (N.filter (G.Adj z)).card := Finset.sum_le_sum hpt
        _ = 6 * ∑ z ∈ A, (N.filter (G.Adj z)).card := (Finset.mul_sum _ _ _).symm
    interval_cases d <;> omega

private lemma no_k4free_k14_m77 (G : SimpleGraph (Fin 77))
    (h4 : G.CliqueFree 4)
    (hdeg : ∀ v, (univ.filter (G.Adj v)).card ≤ 14) :
    ∃ I : Finset (Fin 77), I.card = 15 ∧
      ∀ a ∈ I, ∀ b ∈ I, ∀ c ∈ I, ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c) := by
  by_contra hno
  push Not at hno
  have hkns := kns_27_7_6 (n := 77) (k := 14) (m0 := 28) (t0 := 31) h4 hno
    (by omega) (by omega) (fun t ht => by omega)
  have ht693 : 693 ≤ (G.cliqueFinset 3).card := by
    have hc77 : Nat.choose 77 3 = 73150 := by decide
    have hc28 : Nat.choose 28 3 = 3276 := by decide
    rw [hc77, hc28] at hkns
    omega
  have hTsum := sum_link_ordered_edges_eq_six_tri G
  have hSsum := sum_twoS_lower h4
  have hloc : ∑ w : Fin 77,
      (6 * (∑ a ∈ univ.filter (G.Adj w), ((univ.filter (G.Adj w)).filter (G.Adj a)).card) +
       (∑ z ∈ (univ.erase w) \ (univ.filter (G.Adj w)),
          ∑ a ∈ (univ.filter (G.Adj w)).filter (G.Adj z),
            (((univ.filter (G.Adj w)).filter (G.Adj z)).filter (G.Adj a)).card) +
       12 * (univ.filter (G.Adj w)).card) ≤ 647 * 77 := by
    calc _ ≤ ∑ _w : Fin 77, 647 := Finset.sum_le_sum fun w _ => local_bound_k14_m77 h4 hdeg hno w
      _ = 647 * 77 := by simp [mul_comm]
  simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hloc
  change 6 * _ + _ + 12 * _ ≤ 647 * 77 at hloc
  dsimp only at hTsum hSsum
  omega

private lemma local_bound_k14_m78 {G : SimpleGraph (Fin 78)}
    (h4 : G.CliqueFree 4)
    (hdeg : ∀ v, (univ.filter (G.Adj v)).card ≤ 14)
    (halpha : ∀ U : Finset (Fin 78), U.card = 15 →
      ∃ a ∈ U, ∃ b ∈ U, ∃ c ∈ U, G.Adj a b ∧ G.Adj a c ∧ G.Adj b c)
    (w : Fin 78) :
    let N := univ.filter (G.Adj w)
    6 * (∑ a ∈ N, (N.filter (G.Adj a)).card) +
      (∑ z ∈ (univ.erase w) \ N,
        ∑ a ∈ N.filter (G.Adj z), ((N.filter (G.Adj z)).filter (G.Adj a)).card) +
      12 * N.card ≤ 664 := by
  have hsetup := local_peeling_setup_gen (k := 14) (by omega) h4 hdeg halpha w
  dsimp only at hsetup ⊢
  set N := univ.filter (G.Adj w)
  set R := (univ.erase w) \ N
  set twoT := ∑ a ∈ N, (N.filter (G.Adj a)).card
  set twoS := ∑ z ∈ R, ∑ a ∈ N.filter (G.Adj z), ((N.filter (G.Adj z)).filter (G.Adj a)).card
  set A := R.filter (fun z =>
    0 < ∑ a ∈ N.filter (G.Adj z), ((N.filter (G.Adj z)).filter (G.Adj a)).card)
  obtain ⟨hMantelT, hEvenT, htwoS_eq, _, hsum_k, hA2, hMantelE, hEleT, _, hRam⟩ := hsetup
  have hd_le : N.card ≤ 14 := hdeg w
  set d := N.card
  have hsum_k_A : (∑ z ∈ A, (N.filter (G.Adj z)).card) + twoT ≤ 13 * d := by
    have hle : ∑ z ∈ A, (N.filter (G.Adj z)).card ≤ ∑ z ∈ R, (N.filter (G.Adj z)).card :=
      Finset.sum_le_sum_of_subset (filter_subset _ _)
    omega
  have hkz_le_d : ∀ z ∈ A, (N.filter (G.Adj z)).card ≤ d := fun z _ =>
    Finset.card_le_card (filter_subset _ _)
  by_cases hd8 : d ≤ 8
  · have hpt : ∀ z ∈ A,
        (∑ a ∈ N.filter (G.Adj z), ((N.filter (G.Adj z)).filter (G.Adj a)).card) ≤
        4 * (N.filter (G.Adj z)).card := by
      intro z hz
      have hM := hMantelE z (mem_filter.mp hz).1
      have hkd := hkz_le_d z hz
      set kz := (N.filter (G.Adj z)).card
      have : kz * kz ≤ 8 * kz := Nat.mul_le_mul_right kz (by omega)
      omega
    have hS : twoS ≤ 4 * ∑ z ∈ A, (N.filter (G.Adj z)).card := by
      calc twoS = ∑ z ∈ A, ∑ a ∈ N.filter (G.Adj z), ((N.filter (G.Adj z)).filter (G.Adj a)).card :=
            htwoS_eq
        _ ≤ ∑ z ∈ A, 4 * (N.filter (G.Adj z)).card := Finset.sum_le_sum hpt
        _ = 4 * ∑ z ∈ A, (N.filter (G.Adj z)).card := (Finset.mul_sum _ _ _).symm
    interval_cases d <;> omega
  · have hd9 : 9 ≤ d := by omega
    have hAlb : (d = 9 → 17 ≤ A.card) ∧ (d = 10 → 36 ≤ A.card) ∧ (d = 11 → 49 ≤ A.card) ∧
        (d = 12 → 57 ≤ A.card) ∧ (d = 13 → 61 ≤ A.card) ∧ (d = 14 → 63 ≤ A.card) := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro h; have := hRam 52 (fun S hS => by rw [h]; exact ramsey_4_6 h4 S hS); omega
      · intro h; have := hRam 32 (fun S hS => by rw [h]; exact ramsey_4_5 h4 S hS); omega
      · intro h; have := hRam 18 (fun S hS => by rw [h]; exact ramsey_4_4 h4 S hS); omega
      · intro h; have := hRam 9 (fun S hS => by rw [h]; exact ramsey_4_3 h4 S hS); omega
      · intro h; have := hRam 4 (fun S hS => by rw [h]; exact ramsey_4_2 h4 S hS); omega
      · intro h; have := hRam 1 (fun S hS => by rw [h]; exact ramsey_4_1 G S hS); omega
    have hpt : ∀ z ∈ A,
        (∑ a ∈ N.filter (G.Adj z), ((N.filter (G.Adj z)).filter (G.Adj a)).card) + 10 ≤
        6 * (N.filter (G.Adj z)).card := by
      intro z hz
      have hkz2 := hA2 z hz
      have hM := hMantelE z (mem_filter.mp hz).1
      have hle := hEleT z (mem_filter.mp hz).1
      have hsum_er := Finset.add_sum_erase A (fun u => (N.filter (G.Adj u)).card) hz
      have h2er : 2 * (A.card - 1) ≤ ∑ u ∈ A.erase z, (N.filter (G.Adj u)).card := by
        calc 2 * (A.card - 1) = ∑ _u ∈ A.erase z, 2 := by
              rw [Finset.sum_const, card_erase_of_mem hz, smul_eq_mul, mul_comm]
          _ ≤ ∑ u ∈ A.erase z, (N.filter (G.Adj u)).card :=
              Finset.sum_le_sum fun u hu => hA2 u (mem_of_mem_erase hu)
      set kz := (N.filter (G.Adj z)).card
      by_cases hkz10 : kz ≤ 10
      · interval_cases kz <;> omega
      · interval_cases d <;> omega
    have hS : twoS + 10 * A.card ≤ 6 * ∑ z ∈ A, (N.filter (G.Adj z)).card := by
      calc twoS + 10 * A.card
          = (∑ z ∈ A, ∑ a ∈ N.filter (G.Adj z), ((N.filter (G.Adj z)).filter (G.Adj a)).card) +
              ∑ _z ∈ A, 10 := by
            rw [htwoS_eq, Finset.sum_const, smul_eq_mul, mul_comm]
        _ = ∑ z ∈ A, ((∑ a ∈ N.filter (G.Adj z), ((N.filter (G.Adj z)).filter (G.Adj a)).card) + 10) :=
            (Finset.sum_add_distrib).symm
        _ ≤ ∑ z ∈ A, 6 * (N.filter (G.Adj z)).card := Finset.sum_le_sum hpt
        _ = 6 * ∑ z ∈ A, (N.filter (G.Adj z)).card := (Finset.mul_sum _ _ _).symm
    interval_cases d <;> omega

private lemma no_k4free_k14_m78 (G : SimpleGraph (Fin 78))
    (h4 : G.CliqueFree 4)
    (hdeg : ∀ v, (univ.filter (G.Adj v)).card ≤ 14) :
    ∃ I : Finset (Fin 78), I.card = 15 ∧
      ∀ a ∈ I, ∀ b ∈ I, ∀ c ∈ I, ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c) := by
  by_contra hno
  push Not at hno
  have hkns := kns_27_7_6 (n := 78) (k := 14) (m0 := 28) (t0 := 31) h4 hno
    (by omega) (by omega) (fun t ht => by omega)
  have ht720 : 720 ≤ (G.cliqueFinset 3).card := by
    have hc78 : Nat.choose 78 3 = 76076 := by decide
    have hc28 : Nat.choose 28 3 = 3276 := by decide
    rw [hc78, hc28] at hkns
    omega
  have hTsum := sum_link_ordered_edges_eq_six_tri G
  have hSsum := sum_twoS_lower h4
  have hloc : ∑ w : Fin 78,
      (6 * (∑ a ∈ univ.filter (G.Adj w), ((univ.filter (G.Adj w)).filter (G.Adj a)).card) +
       (∑ z ∈ (univ.erase w) \ (univ.filter (G.Adj w)),
          ∑ a ∈ (univ.filter (G.Adj w)).filter (G.Adj z),
            (((univ.filter (G.Adj w)).filter (G.Adj z)).filter (G.Adj a)).card) +
       12 * (univ.filter (G.Adj w)).card) ≤ 664 * 78 := by
    calc _ ≤ ∑ _w : Fin 78, 664 := Finset.sum_le_sum fun w _ => local_bound_k14_m78 h4 hdeg hno w
      _ = 664 * 78 := by simp [mul_comm]
  simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hloc
  change 6 * _ + _ + 12 * _ ≤ 664 * 78 at hloc
  dsimp only at hTsum hSsum
  omega

private lemma no_k4free_k14 {m : ℕ} (hm : 77 ≤ m) (G : SimpleGraph (Fin m))
    (h4 : G.CliqueFree 4)
    (hdeg : ∀ v, (univ.filter (G.Adj v)).card ≤ 14) :
    ∃ I : Finset (Fin m), I.card = 15 ∧
      ∀ a ∈ I, ∀ b ∈ I, ∀ c ∈ I, ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c) := by
  by_cases hm77 : m = 77
  · subst hm77; exact no_k4free_k14_m77 G h4 hdeg
  by_cases hm78 : m = 78
  · subst hm78; exact no_k4free_k14_m78 G h4 hdeg
  have hm79 : 79 ≤ m := by omega
  by_contra hno
  push Not at hno
  have hbound := all_order_full_link_peeling_de_caen (m := m) (k := 14)
    (by omega) (by omega) G h4 hdeg hno
  change 2 * (m - 1) * (m - 14) ≤ 14 * 13 * max (212 - 2 * m) 50 at hbound
  rcases le_total (212 - 2 * m) 50 with hmax | hmax
  · rw [max_eq_right hmax] at hbound
    have h1 : 1 ≤ m := by omega
    have h14 : 14 ≤ m := by omega
    zify [h1, h14] at hbound
    nlinarith
  · rw [max_eq_left hmax] at hbound
    have h1 : 1 ≤ m := by omega
    have h14 : 14 ≤ m := by omega
    have hm106 : 2 * m ≤ 212 := by omega
    zify [h1, h14, hm106] at hbound
    nlinarith

private lemma local_bound_k15_m88 {G : SimpleGraph (Fin 88)}
    (h4 : G.CliqueFree 4)
    (hdeg : ∀ v, (univ.filter (G.Adj v)).card ≤ 15)
    (halpha : ∀ U : Finset (Fin 88), U.card = 16 →
      ∃ a ∈ U, ∃ b ∈ U, ∃ c ∈ U, G.Adj a b ∧ G.Adj a c ∧ G.Adj b c)
    (w : Fin 88) :
    let N := univ.filter (G.Adj w)
    6 * (∑ a ∈ N, (N.filter (G.Adj a)).card) +
      (∑ z ∈ (univ.erase w) \ N,
        ∑ a ∈ N.filter (G.Adj z), ((N.filter (G.Adj z)).filter (G.Adj a)).card) +
      12 * N.card ≤ 737 := by
  have hsetup := local_peeling_setup_gen (k := 15) (by omega) h4 hdeg halpha w
  dsimp only at hsetup ⊢
  set N := univ.filter (G.Adj w)
  set R := (univ.erase w) \ N
  set twoT := ∑ a ∈ N, (N.filter (G.Adj a)).card
  set twoS := ∑ z ∈ R, ∑ a ∈ N.filter (G.Adj z), ((N.filter (G.Adj z)).filter (G.Adj a)).card
  set A := R.filter (fun z =>
    0 < ∑ a ∈ N.filter (G.Adj z), ((N.filter (G.Adj z)).filter (G.Adj a)).card)
  obtain ⟨hMantelT, hEvenT, htwoS_eq, _, hsum_k, hA2, hMantelE, hEleT, _, hRam⟩ := hsetup
  have hd_le : N.card ≤ 15 := hdeg w
  set d := N.card
  have hsum_k_A : (∑ z ∈ A, (N.filter (G.Adj z)).card) + twoT ≤ 14 * d := by
    have hle : ∑ z ∈ A, (N.filter (G.Adj z)).card ≤ ∑ z ∈ R, (N.filter (G.Adj z)).card :=
      Finset.sum_le_sum_of_subset (filter_subset _ _)
    omega
  have hkz_le_d : ∀ z ∈ A, (N.filter (G.Adj z)).card ≤ d := fun z _ =>
    Finset.card_le_card (filter_subset _ _)
  by_cases hd9 : d ≤ 9
  · have hpt : ∀ z ∈ A,
        2 * (∑ a ∈ N.filter (G.Adj z), ((N.filter (G.Adj z)).filter (G.Adj a)).card) ≤
        9 * (N.filter (G.Adj z)).card := by
      intro z hz
      have hM := hMantelE z (mem_filter.mp hz).1
      have hkd := hkz_le_d z hz
      set kz := (N.filter (G.Adj z)).card
      have : kz * kz ≤ 9 * kz := Nat.mul_le_mul_right kz (by omega)
      omega
    have hS : 2 * twoS ≤ 9 * ∑ z ∈ A, (N.filter (G.Adj z)).card := by
      calc 2 * twoS = ∑ z ∈ A, 2 * ∑ a ∈ N.filter (G.Adj z), ((N.filter (G.Adj z)).filter (G.Adj a)).card := by
            rw [htwoS_eq, Finset.mul_sum]
        _ ≤ ∑ z ∈ A, 9 * (N.filter (G.Adj z)).card := Finset.sum_le_sum hpt
        _ = 9 * ∑ z ∈ A, (N.filter (G.Adj z)).card := (Finset.mul_sum _ _ _).symm
    interval_cases d <;> omega
  · have hd10 : 10 ≤ d := by omega
    have hAlb : (d = 10 → 26 ≤ A.card) ∧ (d = 11 → 45 ≤ A.card) ∧ (d = 12 → 58 ≤ A.card) ∧
        (d = 13 → 66 ≤ A.card) ∧ (d = 14 → 70 ≤ A.card) ∧ (d = 15 → 72 ≤ A.card) := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro h; have := hRam 52 (fun S hS => by rw [h]; exact ramsey_4_6 h4 S hS); omega
      · intro h; have := hRam 32 (fun S hS => by rw [h]; exact ramsey_4_5 h4 S hS); omega
      · intro h; have := hRam 18 (fun S hS => by rw [h]; exact ramsey_4_4 h4 S hS); omega
      · intro h; have := hRam 9 (fun S hS => by rw [h]; exact ramsey_4_3 h4 S hS); omega
      · intro h; have := hRam 4 (fun S hS => by rw [h]; exact ramsey_4_2 h4 S hS); omega
      · intro h; have := hRam 1 (fun S hS => by rw [h]; exact ramsey_4_1 G S hS); omega
    have hpt : ∀ z ∈ A,
        (∑ a ∈ N.filter (G.Adj z), ((N.filter (G.Adj z)).filter (G.Adj a)).card) + 10 ≤
        6 * (N.filter (G.Adj z)).card := by
      intro z hz
      have hkz2 := hA2 z hz
      have hM := hMantelE z (mem_filter.mp hz).1
      have hle := hEleT z (mem_filter.mp hz).1
      have hsum_er := Finset.add_sum_erase A (fun u => (N.filter (G.Adj u)).card) hz
      have h2er : 2 * (A.card - 1) ≤ ∑ u ∈ A.erase z, (N.filter (G.Adj u)).card := by
        calc 2 * (A.card - 1) = ∑ _u ∈ A.erase z, 2 := by
              rw [Finset.sum_const, card_erase_of_mem hz, smul_eq_mul, mul_comm]
          _ ≤ ∑ u ∈ A.erase z, (N.filter (G.Adj u)).card :=
              Finset.sum_le_sum fun u hu => hA2 u (mem_of_mem_erase hu)
      obtain ⟨tT, htT⟩ := hEvenT
      set kz := (N.filter (G.Adj z)).card
      by_cases hkz10 : kz ≤ 10
      · interval_cases kz <;> omega
      · interval_cases d <;> omega
    have hS : twoS + 10 * A.card ≤ 6 * ∑ z ∈ A, (N.filter (G.Adj z)).card := by
      calc twoS + 10 * A.card
          = (∑ z ∈ A, ∑ a ∈ N.filter (G.Adj z), ((N.filter (G.Adj z)).filter (G.Adj a)).card) +
              ∑ _z ∈ A, 10 := by
            rw [htwoS_eq, Finset.sum_const, smul_eq_mul, mul_comm]
        _ = ∑ z ∈ A, ((∑ a ∈ N.filter (G.Adj z), ((N.filter (G.Adj z)).filter (G.Adj a)).card) + 10) :=
            (Finset.sum_add_distrib).symm
        _ ≤ ∑ z ∈ A, 6 * (N.filter (G.Adj z)).card := Finset.sum_le_sum hpt
        _ = 6 * ∑ z ∈ A, (N.filter (G.Adj z)).card := (Finset.mul_sum _ _ _).symm
    interval_cases d <;> omega

private lemma no_k4free_k15_m88 (G : SimpleGraph (Fin 88))
    (h4 : G.CliqueFree 4)
    (hdeg : ∀ v, (univ.filter (G.Adj v)).card ≤ 15) :
    ∃ I : Finset (Fin 88), I.card = 16 ∧
      ∀ a ∈ I, ∀ b ∈ I, ∀ c ∈ I, ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c) := by
  by_contra hno
  push Not at hno
  have hkns := kns_27_7_6 (n := 88) (k := 15) (m0 := 29) (t0 := 30) h4 hno
    (by omega) (by omega) (fun t ht => by omega)
  have ht901 : 901 ≤ (G.cliqueFinset 3).card := by
    have hc88 : Nat.choose 88 3 = 109736 := by decide
    have hc29 : Nat.choose 29 3 = 3654 := by decide
    rw [hc88, hc29] at hkns
    omega
  have hTsum := sum_link_ordered_edges_eq_six_tri G
  have hSsum := sum_twoS_lower h4
  have hloc : ∑ w : Fin 88,
      (6 * (∑ a ∈ univ.filter (G.Adj w), ((univ.filter (G.Adj w)).filter (G.Adj a)).card) +
       (∑ z ∈ (univ.erase w) \ (univ.filter (G.Adj w)),
          ∑ a ∈ (univ.filter (G.Adj w)).filter (G.Adj z),
            (((univ.filter (G.Adj w)).filter (G.Adj z)).filter (G.Adj a)).card) +
       12 * (univ.filter (G.Adj w)).card) ≤ 737 * 88 := by
    calc _ ≤ ∑ _w : Fin 88, 737 := Finset.sum_le_sum fun w _ => local_bound_k15_m88 h4 hdeg hno w
      _ = 737 * 88 := by simp [mul_comm]
  simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hloc
  change 6 * _ + _ + 12 * _ ≤ 737 * 88 at hloc
  dsimp only at hTsum hSsum
  omega

private lemma local_bound_k15_m89 {G : SimpleGraph (Fin 89)}
    (h4 : G.CliqueFree 4)
    (hdeg : ∀ v, (univ.filter (G.Adj v)).card ≤ 15)
    (halpha : ∀ U : Finset (Fin 89), U.card = 16 →
      ∃ a ∈ U, ∃ b ∈ U, ∃ c ∈ U, G.Adj a b ∧ G.Adj a c ∧ G.Adj b c)
    (w : Fin 89) :
    let N := univ.filter (G.Adj w)
    6 * (∑ a ∈ N, (N.filter (G.Adj a)).card) +
      (∑ z ∈ (univ.erase w) \ N,
        ∑ a ∈ N.filter (G.Adj z), ((N.filter (G.Adj z)).filter (G.Adj a)).card) +
      12 * N.card ≤ 754 := by
  have hsetup := local_peeling_setup_gen (k := 15) (by omega) h4 hdeg halpha w
  dsimp only at hsetup ⊢
  set N := univ.filter (G.Adj w)
  set R := (univ.erase w) \ N
  set twoT := ∑ a ∈ N, (N.filter (G.Adj a)).card
  set twoS := ∑ z ∈ R, ∑ a ∈ N.filter (G.Adj z), ((N.filter (G.Adj z)).filter (G.Adj a)).card
  set A := R.filter (fun z =>
    0 < ∑ a ∈ N.filter (G.Adj z), ((N.filter (G.Adj z)).filter (G.Adj a)).card)
  obtain ⟨hMantelT, hEvenT, htwoS_eq, _, hsum_k, hA2, hMantelE, hEleT, _, hRam⟩ := hsetup
  have hd_le : N.card ≤ 15 := hdeg w
  set d := N.card
  have hsum_k_A : (∑ z ∈ A, (N.filter (G.Adj z)).card) + twoT ≤ 14 * d := by
    have hle : ∑ z ∈ A, (N.filter (G.Adj z)).card ≤ ∑ z ∈ R, (N.filter (G.Adj z)).card :=
      Finset.sum_le_sum_of_subset (filter_subset _ _)
    omega
  have hkz_le_d : ∀ z ∈ A, (N.filter (G.Adj z)).card ≤ d := fun z _ =>
    Finset.card_le_card (filter_subset _ _)
  by_cases hd9 : d ≤ 9
  · have hpt : ∀ z ∈ A,
        2 * (∑ a ∈ N.filter (G.Adj z), ((N.filter (G.Adj z)).filter (G.Adj a)).card) ≤
        9 * (N.filter (G.Adj z)).card := by
      intro z hz
      have hM := hMantelE z (mem_filter.mp hz).1
      have hkd := hkz_le_d z hz
      set kz := (N.filter (G.Adj z)).card
      have : kz * kz ≤ 9 * kz := Nat.mul_le_mul_right kz (by omega)
      omega
    have hS : 2 * twoS ≤ 9 * ∑ z ∈ A, (N.filter (G.Adj z)).card := by
      calc 2 * twoS = ∑ z ∈ A, 2 * ∑ a ∈ N.filter (G.Adj z), ((N.filter (G.Adj z)).filter (G.Adj a)).card := by
            rw [htwoS_eq, Finset.mul_sum]
        _ ≤ ∑ z ∈ A, 9 * (N.filter (G.Adj z)).card := Finset.sum_le_sum hpt
        _ = 9 * ∑ z ∈ A, (N.filter (G.Adj z)).card := (Finset.mul_sum _ _ _).symm
    interval_cases d <;> omega
  · have hd10 : 10 ≤ d := by omega
    have hAlb : (d = 10 → 27 ≤ A.card) ∧ (d = 11 → 46 ≤ A.card) ∧ (d = 12 → 59 ≤ A.card) ∧
        (d = 13 → 67 ≤ A.card) ∧ (d = 14 → 71 ≤ A.card) ∧ (d = 15 → 73 ≤ A.card) := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro h; have := hRam 52 (fun S hS => by rw [h]; exact ramsey_4_6 h4 S hS); omega
      · intro h; have := hRam 32 (fun S hS => by rw [h]; exact ramsey_4_5 h4 S hS); omega
      · intro h; have := hRam 18 (fun S hS => by rw [h]; exact ramsey_4_4 h4 S hS); omega
      · intro h; have := hRam 9 (fun S hS => by rw [h]; exact ramsey_4_3 h4 S hS); omega
      · intro h; have := hRam 4 (fun S hS => by rw [h]; exact ramsey_4_2 h4 S hS); omega
      · intro h; have := hRam 1 (fun S hS => by rw [h]; exact ramsey_4_1 G S hS); omega
    have hpt : ∀ z ∈ A,
        (∑ a ∈ N.filter (G.Adj z), ((N.filter (G.Adj z)).filter (G.Adj a)).card) + 10 ≤
        6 * (N.filter (G.Adj z)).card := by
      intro z hz
      have hkz2 := hA2 z hz
      have hM := hMantelE z (mem_filter.mp hz).1
      have hle := hEleT z (mem_filter.mp hz).1
      have hsum_er := Finset.add_sum_erase A (fun u => (N.filter (G.Adj u)).card) hz
      have h2er : 2 * (A.card - 1) ≤ ∑ u ∈ A.erase z, (N.filter (G.Adj u)).card := by
        calc 2 * (A.card - 1) = ∑ _u ∈ A.erase z, 2 := by
              rw [Finset.sum_const, card_erase_of_mem hz, smul_eq_mul, mul_comm]
          _ ≤ ∑ u ∈ A.erase z, (N.filter (G.Adj u)).card :=
              Finset.sum_le_sum fun u hu => hA2 u (mem_of_mem_erase hu)
      obtain ⟨tT, htT⟩ := hEvenT
      set kz := (N.filter (G.Adj z)).card
      by_cases hkz10 : kz ≤ 10
      · interval_cases kz <;> omega
      · interval_cases d <;> omega
    have hS : twoS + 10 * A.card ≤ 6 * ∑ z ∈ A, (N.filter (G.Adj z)).card := by
      calc twoS + 10 * A.card
          = (∑ z ∈ A, ∑ a ∈ N.filter (G.Adj z), ((N.filter (G.Adj z)).filter (G.Adj a)).card) +
              ∑ _z ∈ A, 10 := by
            rw [htwoS_eq, Finset.sum_const, smul_eq_mul, mul_comm]
        _ = ∑ z ∈ A, ((∑ a ∈ N.filter (G.Adj z), ((N.filter (G.Adj z)).filter (G.Adj a)).card) + 10) :=
            (Finset.sum_add_distrib).symm
        _ ≤ ∑ z ∈ A, 6 * (N.filter (G.Adj z)).card := Finset.sum_le_sum hpt
        _ = 6 * ∑ z ∈ A, (N.filter (G.Adj z)).card := (Finset.mul_sum _ _ _).symm
    interval_cases d <;> omega

private lemma no_k4free_k15_m89 (G : SimpleGraph (Fin 89))
    (h4 : G.CliqueFree 4)
    (hdeg : ∀ v, (univ.filter (G.Adj v)).card ≤ 15) :
    ∃ I : Finset (Fin 89), I.card = 16 ∧
      ∀ a ∈ I, ∀ b ∈ I, ∀ c ∈ I, ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c) := by
  by_contra hno
  push Not at hno
  have hkns := kns_27_7_6 (n := 89) (k := 15) (m0 := 29) (t0 := 30) h4 hno
    (by omega) (by omega) (fun t ht => by omega)
  have ht933 : 933 ≤ (G.cliqueFinset 3).card := by
    have hc89 : Nat.choose 89 3 = 113564 := by decide
    have hc29 : Nat.choose 29 3 = 3654 := by decide
    rw [hc89, hc29] at hkns
    omega
  have hTsum := sum_link_ordered_edges_eq_six_tri G
  have hSsum := sum_twoS_lower h4
  have hloc : ∑ w : Fin 89,
      (6 * (∑ a ∈ univ.filter (G.Adj w), ((univ.filter (G.Adj w)).filter (G.Adj a)).card) +
       (∑ z ∈ (univ.erase w) \ (univ.filter (G.Adj w)),
          ∑ a ∈ (univ.filter (G.Adj w)).filter (G.Adj z),
            (((univ.filter (G.Adj w)).filter (G.Adj z)).filter (G.Adj a)).card) +
       12 * (univ.filter (G.Adj w)).card) ≤ 754 * 89 := by
    calc _ ≤ ∑ _w : Fin 89, 754 := Finset.sum_le_sum fun w _ => local_bound_k15_m89 h4 hdeg hno w
      _ = 754 * 89 := by simp [mul_comm]
  simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hloc
  change 6 * _ + _ + 12 * _ ≤ 754 * 89 at hloc
  dsimp only at hTsum hSsum
  omega

private lemma no_k4free_k15 {m : ℕ} (hm : 88 ≤ m) (G : SimpleGraph (Fin m))
    (h4 : G.CliqueFree 4)
    (hdeg : ∀ v, (univ.filter (G.Adj v)).card ≤ 15) :
    ∃ I : Finset (Fin m), I.card = 16 ∧
      ∀ a ∈ I, ∀ b ∈ I, ∀ c ∈ I, ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c) := by
  by_cases hm88 : m = 88
  · subst hm88; exact no_k4free_k15_m88 G h4 hdeg
  by_cases hm89 : m = 89
  · subst hm89; exact no_k4free_k15_m89 G h4 hdeg
  have hm90 : 90 ≤ m := by omega
  by_contra hno
  push Not at hno
  have hbound := all_order_full_link_peeling_de_caen (m := m) (k := 15)
    (by omega) (by omega) G h4 hdeg hno
  change 2 * (m - 1) * (m - 15) ≤ 15 * 14 * max (242 - 2 * m) 60 at hbound
  rcases le_total (242 - 2 * m) 60 with hmax | hmax
  · rw [max_eq_right hmax] at hbound
    have h1 : 1 ≤ m := by omega
    have h15 : 15 ≤ m := by omega
    zify [h1, h15] at hbound
    nlinarith
  · rw [max_eq_left hmax] at hbound
    have h1 : 1 ≤ m := by omega
    have h15 : 15 ≤ m := by omega
    have hm121 : 2 * m ≤ 242 := by omega
    zify [h1, h15, hm121] at hbound
    nlinarith

private lemma lone_vertex_cover_ge_k13 {n : ℕ} {G : SimpleGraph (Fin n)}
    (hH : Erdos151.H n = 14)
    (h4 : G.CliqueFree 4)
    (hdeg : ∀ v, (univ.filter (G.Adj v)).card < Erdos151.H n)
    (hfail : ¬ cliqueTransversalNumber G ≤ n - Erdos151.H n)
    (C : Finset (Fin n))
    (hC : ∀ u v, G.Adj u v → (¬ ∃ z, G.Adj z u ∧ G.Adj z v) → u ∈ C ∨ v ∈ C) :
    n - 66 ≤ C.card := by
  by_contra hlt
  push Not at hlt
  let W : Finset (Fin n) := univ \ C
  have hWcard : 67 ≤ W.card := by
    rw [card_sdiff_of_subset (subset_univ C), card_univ, Fintype.card_fin]; omega
  let e : {x : Fin n // x ∈ W} ≃ Fin W.card := W.equivFin
  let emb : Fin W.card ↪ Fin n :=
    ⟨fun i => (e.symm i).val, fun i j hij => e.symm.injective (Subtype.ext hij)⟩
  let G' : SimpleGraph (Fin W.card) :=
    { Adj := fun i j => G.Adj (emb i) (emb j)
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun i h => G.loopless.irrefl (emb i) h⟩ }
  obtain ⟨I, hIcard, hItri⟩ := no_k4free_k13 hWcard G'
    (fun T hT => by
      apply h4 (T.map emb)
      refine ⟨?_, by rw [card_map, hT.2]⟩
      intro x hx y hy hxy
      simp only [coe_map, Set.mem_image, Finset.mem_coe] at hx hy
      obtain ⟨i, hi, rfl⟩ := hx
      obtain ⟨j, hj, rfl⟩ := hy
      exact hT.1 hi hj (fun h => hxy (congrArg emb h)))
    (fun i => by
      have hsub : (univ.filter (G'.Adj i)).map emb ⊆ univ.filter (G.Adj (emb i)) := by
        intro x hx
        obtain ⟨j, hj, rfl⟩ := mem_map.mp hx
        exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hj).2⟩
      have hle : (univ.filter (G'.Adj i)).card ≤ (univ.filter (G.Adj (emb i))).card := by
        simpa [card_map] using Finset.card_le_card hsub
      have := hdeg (emb i); omega)
  have htr := transversal_of_free (G := G) (I.map emb)
    (fun a ha b hb c hc ⟨hab, hac, hbc⟩ => by
      obtain ⟨i, hi, rfl⟩ := mem_map.mp ha
      obtain ⟨j, hj, rfl⟩ := mem_map.mp hb
      obtain ⟨k, hk, rfl⟩ := mem_map.mp hc
      exact hItri i hi j hj k hk ⟨hab, hac, hbc⟩)
    (fun a ha b hb hab => by
      by_contra hnolone
      obtain ⟨i, _, rfl⟩ := mem_map.mp ha
      obtain ⟨j, _, rfl⟩ := mem_map.mp hb
      rcases hC (emb i) (emb j) hab hnolone with hiC | hjC
      · exact (mem_sdiff.mp (e.symm i).property).2 hiC
      · exact (mem_sdiff.mp (e.symm j).property).2 hjC)
  rw [card_map, hIcard, ← hH] at htr
  exact hfail htr

private lemma lone_vertex_cover_ge_k14 {n : ℕ} {G : SimpleGraph (Fin n)}
    (hH : Erdos151.H n = 15)
    (h4 : G.CliqueFree 4)
    (hdeg : ∀ v, (univ.filter (G.Adj v)).card < Erdos151.H n)
    (hfail : ¬ cliqueTransversalNumber G ≤ n - Erdos151.H n)
    (C : Finset (Fin n))
    (hC : ∀ u v, G.Adj u v → (¬ ∃ z, G.Adj z u ∧ G.Adj z v) → u ∈ C ∨ v ∈ C) :
    n - 76 ≤ C.card := by
  by_contra hlt
  push Not at hlt
  let W : Finset (Fin n) := univ \ C
  have hWcard : 77 ≤ W.card := by
    rw [card_sdiff_of_subset (subset_univ C), card_univ, Fintype.card_fin]; omega
  let e : {x : Fin n // x ∈ W} ≃ Fin W.card := W.equivFin
  let emb : Fin W.card ↪ Fin n :=
    ⟨fun i => (e.symm i).val, fun i j hij => e.symm.injective (Subtype.ext hij)⟩
  let G' : SimpleGraph (Fin W.card) :=
    { Adj := fun i j => G.Adj (emb i) (emb j)
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun i h => G.loopless.irrefl (emb i) h⟩ }
  obtain ⟨I, hIcard, hItri⟩ := no_k4free_k14 hWcard G'
    (fun T hT => by
      apply h4 (T.map emb)
      refine ⟨?_, by rw [card_map, hT.2]⟩
      intro x hx y hy hxy
      simp only [coe_map, Set.mem_image, Finset.mem_coe] at hx hy
      obtain ⟨i, hi, rfl⟩ := hx
      obtain ⟨j, hj, rfl⟩ := hy
      exact hT.1 hi hj (fun h => hxy (congrArg emb h)))
    (fun i => by
      have hsub : (univ.filter (G'.Adj i)).map emb ⊆ univ.filter (G.Adj (emb i)) := by
        intro x hx
        obtain ⟨j, hj, rfl⟩ := mem_map.mp hx
        exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hj).2⟩
      have hle : (univ.filter (G'.Adj i)).card ≤ (univ.filter (G.Adj (emb i))).card := by
        simpa [card_map] using Finset.card_le_card hsub
      have := hdeg (emb i); omega)
  have htr := transversal_of_free (G := G) (I.map emb)
    (fun a ha b hb c hc ⟨hab, hac, hbc⟩ => by
      obtain ⟨i, hi, rfl⟩ := mem_map.mp ha
      obtain ⟨j, hj, rfl⟩ := mem_map.mp hb
      obtain ⟨k, hk, rfl⟩ := mem_map.mp hc
      exact hItri i hi j hj k hk ⟨hab, hac, hbc⟩)
    (fun a ha b hb hab => by
      by_contra hnolone
      obtain ⟨i, _, rfl⟩ := mem_map.mp ha
      obtain ⟨j, _, rfl⟩ := mem_map.mp hb
      rcases hC (emb i) (emb j) hab hnolone with hiC | hjC
      · exact (mem_sdiff.mp (e.symm i).property).2 hiC
      · exact (mem_sdiff.mp (e.symm j).property).2 hjC)
  rw [card_map, hIcard, ← hH] at htr
  exact hfail htr

private lemma lone_vertex_cover_ge_k15 {n : ℕ} {G : SimpleGraph (Fin n)}
    (hH : Erdos151.H n = 16)
    (h4 : G.CliqueFree 4)
    (hdeg : ∀ v, (univ.filter (G.Adj v)).card < Erdos151.H n)
    (hfail : ¬ cliqueTransversalNumber G ≤ n - Erdos151.H n)
    (C : Finset (Fin n))
    (hC : ∀ u v, G.Adj u v → (¬ ∃ z, G.Adj z u ∧ G.Adj z v) → u ∈ C ∨ v ∈ C) :
    n - 87 ≤ C.card := by
  by_contra hlt
  push Not at hlt
  let W : Finset (Fin n) := univ \ C
  have hWcard : 88 ≤ W.card := by
    rw [card_sdiff_of_subset (subset_univ C), card_univ, Fintype.card_fin]; omega
  let e : {x : Fin n // x ∈ W} ≃ Fin W.card := W.equivFin
  let emb : Fin W.card ↪ Fin n :=
    ⟨fun i => (e.symm i).val, fun i j hij => e.symm.injective (Subtype.ext hij)⟩
  let G' : SimpleGraph (Fin W.card) :=
    { Adj := fun i j => G.Adj (emb i) (emb j)
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun i h => G.loopless.irrefl (emb i) h⟩ }
  obtain ⟨I, hIcard, hItri⟩ := no_k4free_k15 hWcard G'
    (fun T hT => by
      apply h4 (T.map emb)
      refine ⟨?_, by rw [card_map, hT.2]⟩
      intro x hx y hy hxy
      simp only [coe_map, Set.mem_image, Finset.mem_coe] at hx hy
      obtain ⟨i, hi, rfl⟩ := hx
      obtain ⟨j, hj, rfl⟩ := hy
      exact hT.1 hi hj (fun h => hxy (congrArg emb h)))
    (fun i => by
      have hsub : (univ.filter (G'.Adj i)).map emb ⊆ univ.filter (G.Adj (emb i)) := by
        intro x hx
        obtain ⟨j, hj, rfl⟩ := mem_map.mp hx
        exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hj).2⟩
      have hle : (univ.filter (G'.Adj i)).card ≤ (univ.filter (G.Adj (emb i))).card := by
        simpa [card_map] using Finset.card_le_card hsub
      have := hdeg (emb i); omega)
  have htr := transversal_of_free (G := G) (I.map emb)
    (fun a ha b hb c hc ⟨hab, hac, hbc⟩ => by
      obtain ⟨i, hi, rfl⟩ := mem_map.mp ha
      obtain ⟨j, hj, rfl⟩ := mem_map.mp hb
      obtain ⟨k, hk, rfl⟩ := mem_map.mp hc
      exact hItri i hi j hj k hk ⟨hab, hac, hbc⟩)
    (fun a ha b hb hab => by
      by_contra hnolone
      obtain ⟨i, _, rfl⟩ := mem_map.mp ha
      obtain ⟨j, _, rfl⟩ := mem_map.mp hb
      rcases hC (emb i) (emb j) hab hnolone with hiC | hjC
      · exact (mem_sdiff.mp (e.symm i).property).2 hiC
      · exact (mem_sdiff.mp (e.symm j).property).2 hjC)
  rw [card_map, hIcard, ← hH] at htr
  exact hfail htr

private lemma lone_cover_kns_27_7_6 {n : ℕ} {G : SimpleGraph (Fin n)}
    (hH1 : 1 ≤ Erdos151.H n)
    (h4 : G.CliqueFree 4)
    (hfail : ¬ cliqueTransversalNumber G ≤ n - Erdos151.H n)
    (C : Finset (Fin n))
    (hC : ∀ u v, G.Adj u v → (¬ ∃ z, G.Adj z u ∧ G.Adj z v) → u ∈ C ∨ v ∈ C)
    (m0 t0 : ℕ) (hm3 : 3 ≤ m0) (hmn : m0 ≤ n - C.card)
    (ht0 : ∀ t, 20 * m0 ≤ 27 * (Erdos151.H n - 1) + 6 * t → t0 ≤ t) :
    t0 * (n - C.card).choose 3 ≤
      m0.choose 3 * ((G.cliqueFinset 3).filter fun T => Disjoint T C).card := by
  let W : Finset (Fin n) := univ \ C
  have hWcard : W.card = n - C.card := by
    rw [card_sdiff_of_subset (subset_univ C), card_univ, Fintype.card_fin]
  let e : {x : Fin n // x ∈ W} ≃ Fin W.card := W.equivFin
  let emb : Fin W.card ↪ Fin n :=
    ⟨fun i => (e.symm i).val, fun i j hij => e.symm.injective (Subtype.ext hij)⟩
  let G' : SimpleGraph (Fin W.card) :=
    { Adj := fun i j => G.Adj (emb i) (emb j)
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun i h => G.loopless.irrefl (emb i) h⟩ }
  have hkns := kns_27_7_6 (k := Erdos151.H n - 1) (G := G')
    (fun T hT => by
      apply h4 (T.map emb)
      refine ⟨?_, by rw [card_map, hT.2]⟩
      intro x hx y hy hxy
      simp only [coe_map, Set.mem_image, Finset.mem_coe] at hx hy
      obtain ⟨i, hi, rfl⟩ := hx
      obtain ⟨j, hj, rfl⟩ := hy
      exact hT.1 hi hj (fun h => hxy (congrArg emb h)))
    (fun U hUcard => by
      by_contra hno
      push Not at hno
      have htr := transversal_of_free (G := G) (U.map emb)
        (fun a ha b hb c hc ⟨hab, hac, hbc⟩ => by
          obtain ⟨i, hi, rfl⟩ := mem_map.mp ha
          obtain ⟨j, hj, rfl⟩ := mem_map.mp hb
          obtain ⟨k, hk, rfl⟩ := mem_map.mp hc
          exact hno i hi j hj k hk hab hac hbc)
        (fun a ha b hb hab => by
          by_contra hnolone
          obtain ⟨i, _, rfl⟩ := mem_map.mp ha
          obtain ⟨j, _, rfl⟩ := mem_map.mp hb
          rcases hC (emb i) (emb j) hab hnolone with hiC | hjC
          · exact (mem_sdiff.mp (e.symm i).property).2 hiC
          · exact (mem_sdiff.mp (e.symm j).property).2 hjC)
      have hU' : (U.map emb).card = Erdos151.H n := by rw [card_map, hUcard]; omega
      rw [hU'] at htr
      exact hfail htr)
    hm3 (by omega) ht0
  have htri_le : (G'.cliqueFinset 3).card ≤
      ((G.cliqueFinset 3).filter fun T => Disjoint T C).card := by
    refine Finset.card_le_card_of_injOn (fun T => T.map emb) ?_ ?_
    · intro T hT
      have hT3 : G'.IsNClique 3 T := mem_cliqueFinset_iff.mp hT
      refine mem_filter.mpr ⟨mem_cliqueFinset_iff.mpr ⟨?_, by rw [card_map, hT3.2]⟩, ?_⟩
      · intro x hx y hy hxy
        simp only [coe_map, Set.mem_image, Finset.mem_coe] at hx hy
        obtain ⟨i, hi, rfl⟩ := hx
        obtain ⟨j, hj, rfl⟩ := hy
        exact hT3.1 hi hj (fun h => hxy (congrArg emb h))
      · rw [Finset.disjoint_left]
        intro x hx hxC
        obtain ⟨i, _, rfl⟩ := mem_map.mp hx
        exact (mem_sdiff.mp (e.symm i).property).2 hxC
    · intro T1 _ T2 _ hEq
      exact Finset.map_injective emb hEq
  rw [← hWcard]
  exact hkns.trans (Nat.mul_le_mul_left _ htri_le)

private lemma lone_cover_flp_all_order {n : ℕ} {G : SimpleGraph (Fin n)}
    (hH12 : 12 ≤ Erdos151.H n)
    (h4 : G.CliqueFree 4)
    (hdeg : ∀ v, (univ.filter (G.Adj v)).card < Erdos151.H n)
    (hfail : ¬ cliqueTransversalNumber G ≤ n - Erdos151.H n)
    (C : Finset (Fin n))
    (hC : ∀ u v, G.Adj u v → (¬ ∃ z, G.Adj z u ∧ G.Adj z v) → u ∈ C ∨ v ∈ C)
    (hm : Erdos151.H n ≤ n - C.card) :
    let m := n - C.card
    let k := Erdos151.H n - 1
    2 * (m - 1) * (m - k) ≤ k * (k - 1) * max (k * (k + 1) + 2 - 2 * m) ((k - 4) ^ 2 / 2) := by
  let W : Finset (Fin n) := univ \ C
  have hWcard : W.card = n - C.card := by
    rw [card_sdiff_of_subset (subset_univ C), card_univ, Fintype.card_fin]
  let e : {x : Fin n // x ∈ W} ≃ Fin W.card := W.equivFin
  let emb : Fin W.card ↪ Fin n :=
    ⟨fun i => (e.symm i).val, fun i j hij => e.symm.injective (Subtype.ext hij)⟩
  let G' : SimpleGraph (Fin W.card) :=
    { Adj := fun i j => G.Adj (emb i) (emb j)
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun i h => G.loopless.irrefl (emb i) h⟩ }
  have hres := all_order_full_link_peeling_de_caen
    (m := W.card) (k := Erdos151.H n - 1) (by omega) (by omega) G'
    (fun T hT => by
      apply h4 (T.map emb)
      refine ⟨?_, by rw [card_map, hT.2]⟩
      intro x hx y hy hxy
      simp only [coe_map, Set.mem_image, Finset.mem_coe] at hx hy
      obtain ⟨i, hi, rfl⟩ := hx
      obtain ⟨j, hj, rfl⟩ := hy
      exact hT.1 hi hj (fun h => hxy (congrArg emb h)))
    (fun i => by
      have hsub : (univ.filter (G'.Adj i)).map emb ⊆ univ.filter (G.Adj (emb i)) := by
        intro x hx
        obtain ⟨j, hj, rfl⟩ := mem_map.mp hx
        exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hj).2⟩
      have hle : (univ.filter (G'.Adj i)).card ≤ (univ.filter (G.Adj (emb i))).card := by
        simpa [card_map] using Finset.card_le_card hsub
      have := hdeg (emb i); omega)
    (fun U hUcard => by
      by_contra hno
      push Not at hno
      have htr := transversal_of_free (G := G) (U.map emb)
        (fun a ha b hb c hc ⟨hab, hac, hbc⟩ => by
          obtain ⟨i, hi, rfl⟩ := mem_map.mp ha
          obtain ⟨j, hj, rfl⟩ := mem_map.mp hb
          obtain ⟨k, hk, rfl⟩ := mem_map.mp hc
          exact hno i hi j hj k hk hab hac hbc)
        (fun a ha b hb hab => by
          by_contra hnolone
          obtain ⟨i, _, rfl⟩ := mem_map.mp ha
          obtain ⟨j, _, rfl⟩ := mem_map.mp hb
          rcases hC (emb i) (emb j) hab hnolone with hiC | hjC
          · exact (mem_sdiff.mp (e.symm i).property).2 hiC
          · exact (mem_sdiff.mp (e.symm j).property).2 hjC)
      have hU' : (U.map emb).card = Erdos151.H n := by rw [card_map, hUcard]; omega
      rw [hU'] at htr
      exact hfail htr)
  simpa [hWcard] using hres

/-- Residual case 1: lone-edge K_4-free graphs at H(n) = 14 with tau(G_lone) >= n - 66
and the 27*tau_3 <= 7m + 6t KNS bound on every lone-edge vertex-cover complement. -/
def H1 : Prop :=
  ∀ (n : ℕ), Erdos151.H n = 14 → ∀ (G : SimpleGraph (Fin n)),
    G.CliqueFree 4 →
    (∀ v, (univ.filter (G.Adj v)).card < 14) →
    (∃ x y, G.Adj x y ∧ 3 ≤ (univ.filter fun z => G.Adj x z ∧ G.Adj y z).card) →
    (∃ u v, G.Adj u v ∧ ¬ ∃ z, G.Adj z u ∧ G.Adj z v) →
    (∀ x y, G.Adj x y → ∀ S : Finset (Fin n),
      (∀ u ∈ S, (G.Adj x u ∧ ¬ ∃ w, G.Adj w x ∧ G.Adj w u) ∨
                (G.Adj y u ∧ ¬ ∃ w, G.Adj w y ∧ G.Adj w u)) →
      (∀ a ∈ S, ∀ b ∈ S, G.Adj a b → ∃ w, G.Adj w a ∧ G.Adj w b) →
      S.card + (univ.filter fun z => G.Adj x z ∧ G.Adj y z).card < 14) →
    (¬ ∃ R : SimpleGraph (Fin n), R ≤ G ∧ R.CliqueFree 3 ∧
      ∀ a b c, G.Adj a b → G.Adj a c → G.Adj b c → R.Adj a b ∨ R.Adj a c ∨ R.Adj b c) →
    (Erdos151.H (n - 1) = 14 → ∀ v, ¬ ∃ R : SimpleGraph (Fin n), R ≤ G ∧ R.CliqueFree 3 ∧
      ∀ a b c, a ≠ v → b ≠ v → c ≠ v →
        G.Adj a b → G.Adj a c → G.Adj b c → R.Adj a b ∨ R.Adj a c ∨ R.Adj b c) →
    (∀ C : Finset (Fin n),
      (∀ u v, G.Adj u v → (¬ ∃ z, G.Adj z u ∧ G.Adj z v) → u ∈ C ∨ v ∈ C) →
      n - 66 ≤ C.card ∧
      ∀ m0 t0, 3 ≤ m0 → m0 ≤ n - C.card → (∀ t, 20 * m0 ≤ 27 * 13 + 6 * t → t0 ≤ t) →
        t0 * (n - C.card).choose 3 ≤
          m0.choose 3 * ((G.cliqueFinset 3).filter fun T => Disjoint T C).card) →
    cliqueTransversalNumber G ≤ n - 14

/-- Residual case 2: lone-edge K_4-free graphs at H(n) = 15 with tau(G_lone) >= n - 76
and the 27*tau_3 <= 7m + 6t KNS bound on every lone-edge vertex-cover complement. -/
def H2 : Prop :=
  ∀ (n : ℕ), Erdos151.H n = 15 → ∀ (G : SimpleGraph (Fin n)),
    G.CliqueFree 4 →
    (∀ v, (univ.filter (G.Adj v)).card < 15) →
    (∃ x y, G.Adj x y ∧ 3 ≤ (univ.filter fun z => G.Adj x z ∧ G.Adj y z).card) →
    (∃ u v, G.Adj u v ∧ ¬ ∃ z, G.Adj z u ∧ G.Adj z v) →
    (∀ x y, G.Adj x y → ∀ S : Finset (Fin n),
      (∀ u ∈ S, (G.Adj x u ∧ ¬ ∃ w, G.Adj w x ∧ G.Adj w u) ∨
                (G.Adj y u ∧ ¬ ∃ w, G.Adj w y ∧ G.Adj w u)) →
      (∀ a ∈ S, ∀ b ∈ S, G.Adj a b → ∃ w, G.Adj w a ∧ G.Adj w b) →
      S.card + (univ.filter fun z => G.Adj x z ∧ G.Adj y z).card < 15) →
    (¬ ∃ R : SimpleGraph (Fin n), R ≤ G ∧ R.CliqueFree 3 ∧
      ∀ a b c, G.Adj a b → G.Adj a c → G.Adj b c → R.Adj a b ∨ R.Adj a c ∨ R.Adj b c) →
    (Erdos151.H (n - 1) = 15 → ∀ v, ¬ ∃ R : SimpleGraph (Fin n), R ≤ G ∧ R.CliqueFree 3 ∧
      ∀ a b c, a ≠ v → b ≠ v → c ≠ v →
        G.Adj a b → G.Adj a c → G.Adj b c → R.Adj a b ∨ R.Adj a c ∨ R.Adj b c) →
    (∀ C : Finset (Fin n),
      (∀ u v, G.Adj u v → (¬ ∃ z, G.Adj z u ∧ G.Adj z v) → u ∈ C ∨ v ∈ C) →
      n - 76 ≤ C.card ∧
      ∀ m0 t0, 3 ≤ m0 → m0 ≤ n - C.card → (∀ t, 20 * m0 ≤ 27 * 14 + 6 * t → t0 ≤ t) →
        t0 * (n - C.card).choose 3 ≤
          m0.choose 3 * ((G.cliqueFinset 3).filter fun T => Disjoint T C).card) →
    cliqueTransversalNumber G ≤ n - 15

/-- Residual case 3: lone-edge K_4-free graphs at H(n) >= 16 with H(n) = 16 -> tau(G_lone) >= n - 87,
the 27*tau_3 <= 7m + 6t KNS bound, and Full-Link Peeling on every lone-edge vertex-cover complement. -/
def H3 : Prop :=
  ∀ (n : ℕ), 16 ≤ Erdos151.H n → ∀ (G : SimpleGraph (Fin n)),
    G.CliqueFree 4 →
    (∀ v, (univ.filter (G.Adj v)).card < Erdos151.H n) →
    (∃ x y, G.Adj x y ∧ 3 ≤ (univ.filter fun z => G.Adj x z ∧ G.Adj y z).card) →
    (∃ u v, G.Adj u v ∧ ¬ ∃ z, G.Adj z u ∧ G.Adj z v) →
    (∀ x y, G.Adj x y → ∀ S : Finset (Fin n),
      (∀ u ∈ S, (G.Adj x u ∧ ¬ ∃ w, G.Adj w x ∧ G.Adj w u) ∨
                (G.Adj y u ∧ ¬ ∃ w, G.Adj w y ∧ G.Adj w u)) →
      (∀ a ∈ S, ∀ b ∈ S, G.Adj a b → ∃ w, G.Adj w a ∧ G.Adj w b) →
      S.card + (univ.filter fun z => G.Adj x z ∧ G.Adj y z).card < Erdos151.H n) →
    (¬ ∃ R : SimpleGraph (Fin n), R ≤ G ∧ R.CliqueFree 3 ∧
      ∀ a b c, G.Adj a b → G.Adj a c → G.Adj b c → R.Adj a b ∨ R.Adj a c ∨ R.Adj b c) →
    (Erdos151.H (n - 1) = Erdos151.H n → ∀ v, ¬ ∃ R : SimpleGraph (Fin n), R ≤ G ∧ R.CliqueFree 3 ∧
      ∀ a b c, a ≠ v → b ≠ v → c ≠ v →
        G.Adj a b → G.Adj a c → G.Adj b c → R.Adj a b ∨ R.Adj a c ∨ R.Adj b c) →
    (∀ C : Finset (Fin n),
      (∀ u v, G.Adj u v → (¬ ∃ z, G.Adj z u ∧ G.Adj z v) → u ∈ C ∨ v ∈ C) →
      (Erdos151.H n = 16 → n - 87 ≤ C.card) ∧
      (∀ m0 t0, 3 ≤ m0 → m0 ≤ n - C.card →
        (∀ t, 20 * m0 ≤ 27 * (Erdos151.H n - 1) + 6 * t → t0 ≤ t) →
        t0 * (n - C.card).choose 3 ≤
          m0.choose 3 * ((G.cliqueFinset 3).filter fun T => Disjoint T C).card) ∧
      (Erdos151.H n ≤ n - C.card →
        let m := n - C.card
        let k := Erdos151.H n - 1
        2 * (m - 1) * (m - k) ≤ k * (k - 1) * max (k * (k + 1) + 2 - 2 * m) ((k - 4) ^ 2 / 2))) →
    cliqueTransversalNumber G ≤ n - Erdos151.H n

theorem main :
    H1 → H2 → H3 →
    OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R2_H2_R1.H2 := by
  intro h1 h2 h3 n hH14 G h4 hdeg hcod hHasLone hbip hfolk htau2 _hdecaen
  by_contra hfail
  by_cases hH14eq : Erdos151.H n = 14
  · have hres := h1 n hH14eq G h4
      (fun v => by have := hdeg v; omega) hcod hHasLone
      (fun x y hxy S hS hSn => by have := hbip x y hxy S hS hSn; omega)
      hfolk (fun h => htau2 (by omega))
      (fun C hC => ⟨lone_vertex_cover_ge_k13 hH14eq h4 hdeg hfail C hC,
        fun m0 t0 hm3 hmn ht0 =>
          lone_cover_kns_27_7_6 (by omega) h4 hfail C hC m0 t0 hm3 hmn
            (fun t ht => ht0 t (by omega))⟩)
    rw [← hH14eq] at hres
    exact hfail hres
  by_cases hH15eq : Erdos151.H n = 15
  · have hres := h2 n hH15eq G h4
      (fun v => by have := hdeg v; omega) hcod hHasLone
      (fun x y hxy S hS hSn => by have := hbip x y hxy S hS hSn; omega)
      hfolk (fun h => htau2 (by omega))
      (fun C hC => ⟨lone_vertex_cover_ge_k14 hH15eq h4 hdeg hfail C hC,
        fun m0 t0 hm3 hmn ht0 =>
          lone_cover_kns_27_7_6 (by omega) h4 hfail C hC m0 t0 hm3 hmn
            (fun t ht => ht0 t (by omega))⟩)
    rw [← hH15eq] at hres
    exact hfail hres
  have hH16 : 16 ≤ Erdos151.H n := by omega
  exact hfail (h3 n hH16 G h4 hdeg hcod hHasLone hbip hfolk htau2
    (fun C hC => ⟨fun hH16eq => lone_vertex_cover_ge_k15 hH16eq h4 hdeg hfail C hC,
      fun m0 t0 hm3 hmn ht0 =>
        lone_cover_kns_27_7_6 (by omega) h4 hfail C hC m0 t0 hm3 hmn ht0,
      fun hm => lone_cover_flp_all_order (by omega) h4 hdeg hfail C hC hm⟩))

end OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R2_H2_R1_H2_R1
