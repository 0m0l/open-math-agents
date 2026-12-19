import OMAReductions.R_Erdos556_erdos_556_variants_benevides_skokan_large_even_R1_H1_R1

/-!
# Proof of `Erdos556.erdos_556.variants.benevides_skokan_large_even.R1.H1.R1.H2`

Cleaned EC1 endgame with at most one hub per colour: we prove a balanced bipartite Dirac theorem,
assign each pure hub vertex to its majority colour into the largest block's core, and build `C_{2m}`
using either a balanced pair, hub-assisted paths, or a monochromatic matching inside the largest core.
-/

open SimpleGraph Finset

namespace Erdos556H2Proof

private def revFrom (n k : ℕ) (t : Fin n) : Fin n :=
  if h : t.val < k then t else ⟨n + k - 1 - t.val, by omega⟩

private lemma revFrom_invol (n k : ℕ) (_hk : k ≤ n) (t : Fin n) :
    revFrom n k (revFrom n k t) = t := by
  unfold revFrom
  split_ifs with h1 h2
  · rfl
  · exfalso; dsimp only at h2; omega
  · ext; dsimp only; omega

private def revFromPerm (n k : ℕ) (hk : k ≤ n) : Equiv.Perm (Fin n) :=
  ⟨revFrom n k, revFrom n k, revFrom_invol n k hk, revFrom_invol n k hk⟩

private lemma fin_val_add_one {n : ℕ} (hn : 2 ≤ n) [NeZero n] (i : Fin n) :
    (i + 1).val = if i.val + 1 < n then i.val + 1 else 0 := by
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 2 := ⟨n - 2, by omega⟩
  have h1 : ((1 : Fin (n' + 2)) : ℕ) = 1 := Fin.val_one (n' + 1)
  rw [Fin.val_add, h1]
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · have : i.val + 1 = n' + 2 := by omega
    rw [this, Nat.mod_self]

private lemma fin_one_ne_zero {n : ℕ} (hn : 2 ≤ n) [NeZero n] : (1 : Fin n) ≠ 0 := by
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 2 := ⟨n - 2, by omega⟩
  intro h
  have h1 : ((1 : Fin (n' + 2)) : ℕ) = 1 := Fin.val_one (n' + 1)
  have h2 := congrArg Fin.val h
  rw [h1, Fin.val_zero] at h2
  omega

private lemma fin_neg_one_val {n : ℕ} (hn : 2 ≤ n) [NeZero n] :
    ((-1 : Fin n) : ℕ) = n - 1 := by
  have hsum : ((-1 : Fin n) + 1 : Fin n) = 0 := neg_add_cancel 1
  have hv := fin_val_add_one hn (-1 : Fin n)
  rw [hsum] at hv
  simp only [Fin.val_zero] at hv
  split_ifs at hv
  · omega

/-- Balanced bipartite Dirac theorem (Moon-Moser): if every vertex on both sides of a balanced
bipartite graph on `n + n` vertices (`n ≥ 2`) has degree strictly greater than `n / 2`,
then it has a Hamiltonian cycle. -/
private lemma bipartite_dirac (n : ℕ) (hn : 2 ≤ n) [NeZero n]
    (E : Fin n → Fin n → Prop) [DecidableRel E]
    (hL : ∀ x : Fin n, n < 2 * (Finset.univ.filter (fun y => E x y)).card)
    (hR : ∀ y : Fin n, n < 2 * (Finset.univ.filter (fun x => E x y)).card) :
    ∃ (f g : Equiv.Perm (Fin n)), ∀ i : Fin n, E (f i) (g i) ∧ E (f (i + 1)) (g i) := by
  classical
  have hmain : ∀ (k : ℕ) (E : Fin n → Fin n → Prop) [DecidableRel E],
      (Finset.univ.filter (fun p : Fin n × Fin n => ¬ E p.1 p.2)).card = k →
      (∀ x : Fin n, n < 2 * (Finset.univ.filter (fun y => E x y)).card) →
      (∀ y : Fin n, n < 2 * (Finset.univ.filter (fun x => E x y)).card) →
      ∃ (f g : Equiv.Perm (Fin n)), ∀ i : Fin n, E (f i) (g i) ∧ E (f (i + 1)) (g i) := by
    intro k
    induction k with
    | zero =>
      intro E _ hk _ _
      refine ⟨Equiv.refl _, Equiv.refl _, fun i => ⟨?_, ?_⟩⟩
      · by_contra h
        dsimp only [Equiv.refl_apply] at h
        have hmem : (i, i) ∈ Finset.univ.filter (fun p : Fin n × Fin n => ¬ E p.1 p.2) := by
          simp [h]
        have := Finset.card_pos.mpr ⟨(i, i), hmem⟩
        omega
      · by_contra h
        dsimp only [Equiv.refl_apply] at h
        have hmem : (i + 1, i) ∈ Finset.univ.filter (fun p : Fin n × Fin n => ¬ E p.1 p.2) := by
          simp [h]
        have := Finset.card_pos.mpr ⟨(i + 1, i), hmem⟩
        omega
    | succ k ih =>
      intro E _ hk hL hR
      have hpos : 0 < (Finset.univ.filter (fun p : Fin n × Fin n => ¬ E p.1 p.2)).card := by omega
      obtain ⟨⟨x₀, y₀⟩, hxy₀⟩ := Finset.card_pos.mp hpos
      have hnotE : ¬ E x₀ y₀ := (Finset.mem_filter.mp hxy₀).2
      let E' : Fin n → Fin n → Prop := fun x y => E x y ∨ (x = x₀ ∧ y = y₀)
      have hE'_card : (Finset.univ.filter (fun p : Fin n × Fin n => ¬ E' p.1 p.2)).card = k := by
        have heq : Finset.univ.filter (fun p : Fin n × Fin n => ¬ E' p.1 p.2) =
            (Finset.univ.filter (fun p : Fin n × Fin n => ¬ E p.1 p.2)).erase (x₀, y₀) := by
          ext ⟨x, y⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
            ne_eq, Prod.mk.injEq, E']
          tauto
        rw [heq, Finset.card_erase_of_mem hxy₀, hk]
        omega
      have hL' : ∀ x, n < 2 * (Finset.univ.filter (fun y => E' x y)).card := by
        intro x
        have hsub : Finset.univ.filter (fun y => E x y) ⊆ Finset.univ.filter (fun y => E' x y) := by
          intro y hy; simp only [Finset.mem_filter, Finset.mem_univ, true_and, E'] at hy ⊢; exact Or.inl hy
        have := Finset.card_le_card hsub
        have := hL x
        omega
      have hR' : ∀ y, n < 2 * (Finset.univ.filter (fun x => E' x y)).card := by
        intro y
        have hsub : Finset.univ.filter (fun x => E x y) ⊆ Finset.univ.filter (fun x => E' x y) := by
          intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and, E'] at hx ⊢; exact Or.inl hx
        have := Finset.card_le_card hsub
        have := hR y
        omega
      obtain ⟨f, g, hcyc⟩ := ih E' hE'_card hL' hR'
      by_cases hall : ∀ i : Fin n, E (f i) (g i) ∧ E (f (i + 1)) (g i)
      · exact ⟨f, g, hall⟩
      -- Otherwise the Hamiltonian cycle uses the added edge (x₀, y₀), yielding a Hamiltonian path in E
      have hpath : ∃ (f₁ g₁ : Equiv.Perm (Fin n)),
          f₁ 0 = x₀ ∧ g₁ (-1) = y₀ ∧
          (∀ t : Fin n, E (f₁ t) (g₁ t)) ∧
          (∀ t : Fin n, t.val + 1 < n → E (f₁ (t + 1)) (g₁ t)) := by
        push Not at hall
        obtain ⟨j, hj⟩ := hall
        by_cases h1 : ¬ E (f j) (g j)
        · have hfg : f j = x₀ ∧ g j = y₀ := by
            rcases (hcyc j).1 with h | h
            · exact (h1 h).elim
            · exact h
          let f₁ : Equiv.Perm (Fin n) := (Equiv.subLeft j).trans f
          let g₁ : Equiv.Perm (Fin n) := (Equiv.subLeft (j - 1)).trans g
          refine ⟨f₁, g₁, ?_, ?_, ?_, ?_⟩
          · simp [f₁, hfg.1]
          · simp [g₁, hfg.2]
          · intro t
            have hE' : E' (f₁ t) (g₁ t) := by
              have hstep := (hcyc (j - 1 - t)).2
              have hidx : j - 1 - t + 1 = j - t := by abel
              rw [hidx] at hstep
              exact hstep
            rcases hE' with h | ⟨hx, hy⟩
            · exact h
            · exfalso
              have h1' : j - t = j := f.injective (hx.trans hfg.1.symm)
              have h2' : j - 1 - t = j := g.injective (hy.trans hfg.2.symm)
              have ht0 : t = 0 := by
                have := congrArg (fun z => j - z) h1'
                simpa using this
              rw [ht0] at h2'
              have : (1 : Fin n) = 0 := by
                have := congrArg (fun z => j - z) h2'
                simpa using this
              exact fin_one_ne_zero hn this
          · intro t ht
            have hE' : E' (f₁ (t + 1)) (g₁ t) := by
              have hstep := (hcyc (j - 1 - t)).1
              have hidx : j - (t + 1) = j - 1 - t := by abel
              change E' (f (j - (t + 1))) (g (j - 1 - t))
              rw [hidx]
              exact hstep
            rcases hE' with h | ⟨_, hy⟩
            · exact h
            · exfalso
              have h2' : j - 1 - t = j := g.injective (hy.trans hfg.2.symm)
              have htneg : t = -1 := by
                have := congrArg (fun z => j - 1 - z) h2'
                have hsimp : j - 1 - (j - 1 - t) = t := by abel
                have hsimp2 : j - 1 - j = -1 := by abel
                rw [hsimp, hsimp2] at this
                exact this
              have hval := fin_neg_one_val hn
              rw [htneg] at ht
              omega
        · push Not at h1
          have h2 : ¬ E (f (j + 1)) (g j) := hj h1
          have hfg : f (j + 1) = x₀ ∧ g j = y₀ := by
            rcases (hcyc j).2 with h | h
            · exact (h2 h).elim
            · exact h
          let f₁ : Equiv.Perm (Fin n) := (Equiv.addLeft (j + 1)).trans f
          let g₁ : Equiv.Perm (Fin n) := (Equiv.addLeft (j + 1)).trans g
          refine ⟨f₁, g₁, ?_, ?_, ?_, ?_⟩
          · simp [f₁, hfg.1]
          · simp [g₁, hfg.2]
          · intro t
            have hE' : E' (f₁ t) (g₁ t) := (hcyc (j + 1 + t)).1
            rcases hE' with h | ⟨hx, hy⟩
            · exact h
            · exfalso
              have h1' : j + 1 + t = j + 1 := f.injective (hx.trans hfg.1.symm)
              have h2' : j + 1 + t = j := g.injective (hy.trans hfg.2.symm)
              have : j + 1 = j := h1'.symm.trans h2'
              have : (1 : Fin n) = 0 := by
                have := congrArg (fun z => z - j) this
                simpa using this
              exact fin_one_ne_zero hn this
          · intro t ht
            have hE' : E' (f₁ (t + 1)) (g₁ t) := by
              have hstep := (hcyc (j + 1 + t)).2
              have hidx : j + 1 + (t + 1) = j + 1 + t + 1 := by abel
              change E' (f (j + 1 + (t + 1))) (g (j + 1 + t))
              rw [hidx]
              exact hstep
            rcases hE' with h | ⟨_, hy⟩
            · exact h
            · exfalso
              have h2' : j + 1 + t = j := g.injective (hy.trans hfg.2.symm)
              have htneg : t = -1 := by
                have := congrArg (fun z => z - (j + 1)) h2'
                have hsimp1 : j + 1 + t - (j + 1) = t := by abel
                have hsimp2 : j - (j + 1) = -1 := by abel
                rw [hsimp1, hsimp2] at this
                exact this
              have hval := fin_neg_one_val hn
              rw [htneg] at ht
              omega
      obtain ⟨f₁, g₁, hf0, hg1, hpe1, hpe2⟩ := hpath
      -- Pigeonhole on indices i where E (f₁ 0) (g₁ i) and E (f₁ i) (g₁ (-1))
      let A := Finset.univ.filter (fun i : Fin n => E (f₁ 0) (g₁ i))
      let B := Finset.univ.filter (fun i : Fin n => E (f₁ i) (g₁ (-1)))
      have hA_card : A.card = (Finset.univ.filter (fun y => E x₀ y)).card := by
        dsimp only [A]
        rw [hf0]
        refine Finset.card_bij (fun i _ => g₁ i) ?_ ?_ ?_
        · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi
        · intro i₁ _ i₂ _ h; exact g₁.injective h
        · intro y hy
          refine ⟨g₁.symm y, ?_, g₁.apply_symm_apply y⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.apply_symm_apply] at hy ⊢
          exact hy
      have hB_card : B.card = (Finset.univ.filter (fun x => E x y₀)).card := by
        dsimp only [B]
        rw [hg1]
        refine Finset.card_bij (fun i _ => f₁ i) ?_ ?_ ?_
        · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi
        · intro i₁ _ i₂ _ h; exact f₁.injective h
        · intro x hx
          refine ⟨f₁.symm x, ?_, f₁.apply_symm_apply x⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.apply_symm_apply] at hx ⊢
          exact hx
      have hAB : (A ∩ B).Nonempty := by
        by_contra h
        rw [Finset.not_nonempty_iff_eq_empty] at h
        have hdisj : Disjoint A B := Finset.disjoint_iff_inter_eq_empty.mpr h
        have hunion : (A ∪ B).card ≤ n := by
          simpa using Finset.card_le_univ (A ∪ B)
        rw [Finset.card_union_of_disjoint hdisj, hA_card, hB_card] at hunion
        have := hL x₀
        have := hR y₀
        omega
      obtain ⟨i, hi⟩ := hAB
      have hiA : E (f₁ 0) (g₁ i) := (Finset.mem_filter.mp (Finset.mem_inter.mp hi).1).2
      have hiB : E (f₁ i) (g₁ (-1)) := (Finset.mem_filter.mp (Finset.mem_inter.mp hi).2).2
      have hi_ne0 : i.val ≠ 0 := by
        intro h0
        have hi0 : i = 0 := Fin.ext h0
        rw [hi0, hf0, hg1] at hiB
        exact hnotE hiB
      have hi_ne_last : i.val ≠ n - 1 := by
        intro hlast
        have hilast : i = -1 := Fin.ext (hlast.trans (fin_neg_one_val hn).symm)
        rw [hilast, hf0, hg1] at hiA
        exact hnotE hiA
      have hi_ge : 1 ≤ i.val := by omega
      have hi_le : i.val + 1 ≤ n - 1 := by omega
      let k := i.val
      let f' : Equiv.Perm (Fin n) := (revFromPerm n (k + 1) (by omega)).trans f₁
      let g' : Equiv.Perm (Fin n) := (revFromPerm n k (by omega)).trans g₁
      refine ⟨f', g', fun t => ⟨?_, ?_⟩⟩
      · -- E (f' t) (g' t)
        change E (f₁ (revFrom n (k + 1) t)) (g₁ (revFrom n k t))
        by_cases ht1 : t.val < k
        · have hf_eq : revFrom n (k + 1) t = t := by
            unfold revFrom; rw [dif_pos (by omega)]
          have hg_eq : revFrom n k t = t := by
            unfold revFrom; rw [dif_pos ht1]
          rw [hf_eq, hg_eq]
          exact hpe1 t
        · by_cases ht2 : t.val = k
          · have hf_eq : revFrom n (k + 1) t = i := by
              unfold revFrom; rw [dif_pos (by omega)]; exact Fin.ext ht2
            have hg_eq : revFrom n k t = -1 := by
              unfold revFrom; rw [dif_neg ht1]; ext; rw [fin_neg_one_val hn]; simp only; omega
            rw [hf_eq, hg_eq]
            exact hiB
          · -- k < t.val < n
            have hf_eq : revFrom n (k + 1) t = ⟨n + k - t.val, by omega⟩ := by
              unfold revFrom; rw [dif_neg (by omega)]; ext; simp only; omega
            have hg_eq : revFrom n k t = ⟨n + k - 1 - t.val, by omega⟩ := by
              unfold revFrom; rw [dif_neg ht1]
            let s : Fin n := ⟨n + k - 1 - t.val, by omega⟩
            have hs_lt : s.val + 1 < n := by simp only [s]; omega
            have hs_succ : s + 1 = ⟨n + k - t.val, by omega⟩ := by
              ext; rw [fin_val_add_one hn s, if_pos hs_lt]; simp only [s]; omega
            rw [hf_eq, hg_eq, ← hs_succ]
            exact hpe2 s hs_lt
      · -- E (f' (t + 1)) (g' t)
        change E (f₁ (revFrom n (k + 1) (t + 1))) (g₁ (revFrom n k t))
        by_cases ht_last : t.val + 1 = n
        · have ht1_val : (t + 1).val = 0 := by
            rw [fin_val_add_one hn t, if_neg (by omega)]
          have hf_eq : revFrom n (k + 1) (t + 1) = 0 := by
            unfold revFrom; rw [dif_pos (by omega)]; exact Fin.ext ht1_val
          have hg_eq : revFrom n k t = i := by
            unfold revFrom; rw [dif_neg (by omega)]; ext; simp only; omega
          rw [hf_eq, hg_eq]
          exact hiA
        · have ht_lt : t.val + 1 < n := by omega
          have ht1_val : (t + 1).val = t.val + 1 := by
            rw [fin_val_add_one hn t, if_pos ht_lt]
          by_cases htk : t.val < k
          · have hf_eq : revFrom n (k + 1) (t + 1) = t + 1 := by
              unfold revFrom; rw [dif_pos (by omega)]
            have hg_eq : revFrom n k t = t := by
              unfold revFrom; rw [dif_pos htk]
            rw [hf_eq, hg_eq]
            exact hpe2 t ht_lt
          · -- k ≤ t.val < n - 1
            have hf_eq : revFrom n (k + 1) (t + 1) = ⟨n + k - 1 - t.val, by omega⟩ := by
              unfold revFrom; rw [dif_neg (by omega)]; ext; simp only; omega
            have hg_eq : revFrom n k t = ⟨n + k - 1 - t.val, by omega⟩ := by
              unfold revFrom; rw [dif_neg htk]
            rw [hf_eq, hg_eq]
            exact hpe1 ⟨n + k - 1 - t.val, by omega⟩
  exact hmain _ E rfl hL hR

private lemma isChain_flatten_of_adj {V : Type*} (R : V → V → Prop) :
    ∀ (bs : List (List V))
      (hne : ∀ b ∈ bs, b ≠ []),
      (∀ b ∈ bs, List.IsChain R b) →
      (∀ (i : ℕ) (hi : i + 1 < bs.length),
        R (bs[i].getLast (hne bs[i] (List.getElem_mem _)))
          (bs[i + 1].head (hne bs[i + 1] (List.getElem_mem _)))) →
      List.IsChain R bs.flatten := by
  intro bs
  induction bs with
  | nil => intros; simp
  | cons b bs ih =>
    intro hne hch hadj
    simp only [List.flatten_cons]
    cases bs with
    | nil =>
      simp only [List.flatten_nil, List.append_nil]
      exact hch b (by simp)
    | cons b' bs' =>
      have hb_ne : b ≠ [] := hne b (by simp)
      have hb'_ne : b' ≠ [] := hne b' (by simp)
      have hflat_ne : (b' :: bs').flatten ≠ [] := by
        simp only [List.flatten_cons, ne_eq, List.append_eq_nil_iff, not_and]
        intro h; exact (hb'_ne h).elim
      have hhead : ((b' :: bs').flatten).head hflat_ne = b'.head hb'_ne := by
        cases b' with
        | nil => exact (hb'_ne rfl).elim
        | cons x xs => simp
      have hih : List.IsChain R (b' :: bs').flatten := by
        refine ih ?_ ?_ ?_
        · intro x hx; exact hne x (by simp [hx])
        · intro x hx; exact hch x (by simp [hx])
        · intro i hi
          exact hadj (i + 1) (by simpa using Nat.succ_lt_succ hi)
      rw [List.isChain_iff_getElem]
      intro idx hidx
      rw [List.length_append] at hidx
      by_cases h1 : idx + 1 < b.length
      · rw [List.getElem_append_left (by omega), List.getElem_append_left h1]
        exact (List.isChain_iff_getElem.mp (hch b (by simp))) idx h1
      · by_cases h2 : idx + 1 = b.length
        · rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
          have hl : b[idx]'(by omega) = b.getLast hb_ne := by
            rw [List.getLast_eq_getElem]; congr 1; omega
          have hr : ((b' :: bs').flatten)[idx + 1 - b.length]'(by omega) =
              ((b' :: bs').flatten).head hflat_ne := by
            rw [List.head_eq_getElem_zero]; congr 1; omega
          rw [hl, hr, hhead]
          exact hadj 0 (by simp)
        · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
          have hidx' : idx - b.length + 1 < (b' :: bs').flatten.length := by omega
          have hstep := (List.isChain_iff_getElem.mp hih) (idx - b.length) hidx'
          convert hstep using 2; omega

private lemma cycle_of_segments {V : Type*} {N n : ℕ} (hN : 3 ≤ N) (hn : 2 ≤ n) [NeZero n]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (seg : Fin n → List V) (y : Fin n → V)
    (hne : ∀ a, seg a ≠ [])
    (hchain : ∀ a, List.IsChain G.Adj (seg a))
    (hnodup_seg : ∀ a, (seg a).Nodup)
    (hdisj_seg : Pairwise (fun a b => ∀ v, v ∈ seg a → v ∉ seg b))
    (hy_inj : Function.Injective y)
    (hdisj_sy : ∀ a b, y b ∉ seg a)
    (hlen : (∑ a : Fin n, (seg a).length) + n = N)
    (hL : ∀ a : Fin n, n < 2 * (Finset.univ.filter (fun b : Fin n =>
      G.Adj ((seg a).head (hne a)) (y b) ∧ G.Adj ((seg a).getLast (hne a)) (y b))).card)
    (hR : ∀ b : Fin n, n < 2 * (Finset.univ.filter (fun a : Fin n =>
      G.Adj ((seg a).head (hne a)) (y b) ∧ G.Adj ((seg a).getLast (hne a)) (y b))).card) :
    cycleGraph N ⊑ G := by
  classical
  let E : Fin n → Fin n → Prop := fun a b =>
    G.Adj ((seg a).head (hne a)) (y b) ∧ G.Adj ((seg a).getLast (hne a)) (y b)
  obtain ⟨f, g, hcyc⟩ := bipartite_dirac n hn E hL hR
  let blk : Fin n → List V := fun i => seg (f i) ++ [y (g i)]
  have hblk_ne : ∀ i, blk i ≠ [] := fun i => by simp [blk]
  have hblk_head : ∀ i, (blk i).head (hblk_ne i) = (seg (f i)).head (hne (f i)) := by
    intro i; simp only [blk]; exact List.head_append_of_ne_nil (hne (f i))
  have hblk_last : ∀ i, (blk i).getLast (hblk_ne i) = y (g i) := by
    intro i; simp [blk]
  have hblk_chain : ∀ i, List.IsChain G.Adj (blk i) := by
    intro i
    rw [List.isChain_iff_getElem]
    intro idx hidx
    simp only [blk, List.length_append, List.length_singleton] at hidx
    by_cases h1 : idx + 1 < (seg (f i)).length
    · simp only [blk]
      rw [List.getElem_append_left (by omega), List.getElem_append_left h1]
      exact (List.isChain_iff_getElem.mp (hchain (f i))) idx h1
    · simp only [blk]
      rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
      have hl : (seg (f i))[idx]'(by omega) = (seg (f i)).getLast (hne (f i)) := by
        rw [List.getLast_eq_getElem]; congr 1; omega
      have hr : ([y (g i)] : List V)[idx + 1 - (seg (f i)).length]'(by simp; omega) = y (g i) := by
        simp
      rw [hl, hr]
      exact (hcyc i).1.2
  let bs : List (List V) := (List.finRange n).map blk
  let L : List V := bs.flatten
  have hL_len : L.length = N := by
    have h1 : L.length = ∑ i : Fin n, (blk i).length := by
      simp only [L, bs, List.length_flatten, List.map_map, Function.comp_def]
      exact (Fin.sum_univ_def (fun i => (blk i).length)).symm
    rw [h1]
    have h2 : ∑ i : Fin n, (blk i).length = (∑ i : Fin n, (seg (f i)).length) + n := by
      simp only [blk, List.length_append, List.length_singleton, Finset.sum_add_distrib,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
    rw [h2, Equiv.sum_comp f (fun a => (seg a).length), hlen]
  have hL_nodup : L.Nodup := by
    have hL_flat : L = (List.finRange n).flatMap blk := by
      simp only [L, bs, List.flatMap_def]
    rw [hL_flat, List.nodup_flatMap]
    refine ⟨fun i _ => ?_, ?_⟩
    · simp only [blk, List.nodup_append, List.nodup_singleton, true_and, List.mem_singleton]
      refine ⟨hnodup_seg (f i), fun v hv w hw => ?_⟩
      subst hw
      exact fun heq => hdisj_sy (f i) (g i) (heq ▸ hv)
    · refine (List.nodup_finRange n).pairwise_of_forall_ne fun i _ j _ hij => ?_
      dsimp only [Function.onFun]
      rw [List.disjoint_left]
      intro v hvi hvj
      simp only [blk, List.mem_append, List.mem_singleton] at hvi hvj
      rcases hvi with h1 | rfl <;> rcases hvj with h2 | h2
      · exact hdisj_seg (fun h => hij (f.injective h)) v h1 h2
      · exact hdisj_sy (f i) (g j) (h2 ▸ h1)
      · exact hdisj_sy (f j) (g i) h2
      · exact hij (g.injective (hy_inj h2))
  have hL_chain : List.IsChain G.Adj L := by
    refine isChain_flatten_of_adj G.Adj bs ?_ ?_ ?_
    · intro b hb
      rcases List.mem_map.mp hb with ⟨i, _, rfl⟩
      exact hblk_ne i
    · intro b hb
      rcases List.mem_map.mp hb with ⟨i, _, rfl⟩
      exact hblk_chain i
    · intro i hi
      simp only [bs, List.length_map, List.length_finRange] at hi
      have hb1 : bs[i]'(by simp [bs]; omega) = blk ⟨i, by omega⟩ := by
        simp [bs]
      have hb2 : bs[i + 1]'(by simp [bs]; omega) = blk ⟨i + 1, hi⟩ := by
        simp [bs]
      have hsucc : (⟨i, by omega⟩ : Fin n) + 1 = ⟨i + 1, hi⟩ := by
        ext; rw [fin_val_add_one hn]; simp [hi]
      have hadj := (hcyc ⟨i, by omega⟩).2.1.symm
      rw [hsucc] at hadj
      simpa [hb1, hb2, hblk_last, hblk_head] using hadj
  have hL_ne : L ≠ [] := by intro h; rw [h] at hL_len; simp at hL_len; omega
  have hL_head : L.head hL_ne = (blk 0).head (hblk_ne 0) := by
    have hfr : List.finRange n = 0 :: (List.finRange n).tail := by
      cases h : List.finRange n with
      | nil =>
        have := congrArg List.length h
        simp at this; omega
      | cons x xs =>
        have hx : x = 0 := by
          have := congrArg (fun l => l[0]?) h
          simp only [List.getElem?_cons_zero] at this
          rw [List.getElem?_eq_getElem (by simp; omega)] at this
          simpa using this.symm
        subst hx; rfl
    have hL_eq : L = blk 0 ++ ((List.finRange n).tail.map blk).flatten := by
      simp only [L, bs]
      conv_lhs => rw [hfr]
      simp
    have hhead_eq : ∀ {l1 l2 : List V} (h1 : l1 ≠ []) (h2 : l2 ≠ []),
        l1 = l2 → l1.head h1 = l2.head h2 := by
      rintro _ _ _ _ rfl; rfl
    have hne2 : blk 0 ++ ((List.finRange n).tail.map blk).flatten ≠ [] := by
      rw [← hL_eq]; exact hL_ne
    rw [hhead_eq hL_ne hne2 hL_eq]
    exact List.head_append_of_ne_nil (hblk_ne 0)
  have hL_last : L.getLast hL_ne = (blk (-1)).getLast (hblk_ne (-1)) := by
    have hbs_ne : bs ≠ [] := by simp [bs]; omega
    have hbs_last : bs.getLast hbs_ne = blk (-1) := by
      rw [List.getLast_eq_getElem]
      simp only [bs, List.getElem_map, List.getElem_finRange, List.length_map, List.length_finRange]
      congr 1; ext; simp [fin_neg_one_val hn]
    have hdrop : bs = bs.dropLast ++ [bs.getLast hbs_ne] := (List.dropLast_append_getLast hbs_ne).symm
    have hL_eq : L = bs.dropLast.flatten ++ blk (-1) := by
      simp only [L]
      conv_lhs => rw [hdrop]
      rw [List.flatten_append, List.flatten_singleton, hbs_last]
    have hlast_eq : ∀ {l1 l2 : List V} (h1 : l1 ≠ []) (h2 : l2 ≠ []),
        l1 = l2 → l1.getLast h1 = l2.getLast h2 := by
      rintro _ _ _ _ rfl; rfl
    have hne2 : bs.dropLast.flatten ++ blk (-1) ≠ [] := by
      rw [← hL_eq]; exact hL_ne
    rw [hlast_eq hL_ne hne2 hL_eq]
    exact List.getLast_append_of_ne_nil _ (hblk_ne (-1))
  have hL_wrap : G.Adj (L.getLast hL_ne) (L.head hL_ne) := by
    rw [hL_last, hL_head, hblk_last, hblk_head]
    have h0 : (-1 : Fin n) + 1 = 0 := neg_add_cancel 1
    have hadj := (hcyc (-1)).2.1.symm
    rw [h0] at hadj
    exact hadj
  -- Build the graph copy from L
  obtain ⟨N', rfl⟩ : ∃ N', N = N' + 2 := ⟨N - 2, by omega⟩
  have : NeZero (N' + 2) := ⟨by omega⟩
  let φ : Fin (N' + 2) → V := fun i => L[i.val]'(by omega)
  have hφ_inj : Function.Injective φ := by
    intro i j hij
    have := (List.Nodup.getElem_inj_iff hL_nodup).mp hij
    exact Fin.ext this
  have hφ_step : ∀ i : Fin (N' + 2), G.Adj (φ i) (φ (i + 1)) := by
    intro i
    have hv := fin_val_add_one (by omega : 2 ≤ N' + 2) i
    by_cases hlt : i.val + 1 < N' + 2
    · rw [if_pos hlt] at hv
      have hget := (List.isChain_iff_getElem.mp hL_chain) i.val (by omega)
      simpa [φ, hv] using hget
    · rw [if_neg hlt] at hv
      have hlast : φ i = L.getLast hL_ne := by
        simp only [φ, List.getLast_eq_getElem]; congr 1; omega
      have hhead : φ (i + 1) = L.head hL_ne := by
        simp only [φ, hv, List.head_eq_getElem_zero]
      rw [hlast, hhead]
      exact hL_wrap
  refine ⟨⟨⟨φ, fun {u v} huv => ?_⟩, hφ_inj⟩⟩
  rw [cycleGraph_adj] at huv
  rcases huv with h | h
  · have hu : u = v + 1 := by
      have := congrArg (fun z => z + v) h; rw [sub_add_cancel] at this; exact this.trans (add_comm 1 v)
    rw [hu]
    exact (hφ_step v).symm
  · have hv : v = u + 1 := by
      have := congrArg (fun z => z + u) h; rw [sub_add_cancel] at this; exact this.trans (add_comm 1 u)
    rw [hv]
    exact hφ_step u

/-- Pick a subset of `P` of cardinality `k` maximizing overlap with `B ⊆ P`. -/
private lemma pick_subset_prefer {V : Type*} [DecidableEq V]
    (B P : Finset V) (hBP : B ⊆ P) (k : ℕ) (hk : k ≤ P.card) :
    ∃ X : Finset V, X ⊆ P ∧ X.card = k ∧ (X \ B).card ≤ k - B.card := by
  by_cases hle : k ≤ B.card
  · obtain ⟨X, hXB, hXc⟩ := Finset.exists_subset_card_eq hle
    refine ⟨X, hXB.trans hBP, hXc, ?_⟩
    have : X \ B = ∅ := Finset.sdiff_eq_empty_iff_subset.mpr hXB
    simp [this]
  · have hPB : k - B.card ≤ (P \ B).card := by
      have := Finset.card_sdiff_add_card_eq_card hBP
      omega
    obtain ⟨E, hEPB, hEc⟩ := Finset.exists_subset_card_eq hPB
    refine ⟨B ∪ E, Finset.union_subset hBP (hEPB.trans Finset.sdiff_subset), ?_, ?_⟩
    · have hdisj : Disjoint B E :=
        Disjoint.mono_right hEPB Finset.disjoint_sdiff
      rw [Finset.card_union_of_disjoint hdisj, hEc]
      omega
    · have hsub : (B ∪ E) \ B ⊆ E := by
        intro x hx
        rcases Finset.mem_union.mp (Finset.mem_sdiff.mp hx).1 with hB | hE
        · exact ((Finset.mem_sdiff.mp hx).2 hB).elim
        · exact hE
      exact (Finset.card_le_card hsub).trans (by omega)

/-- A matching of size `k` in graph `G` inside vertex set `S`. -/
private def HasMatching {V : Type*} (G : SimpleGraph V) (S : Finset V) (k : ℕ) : Prop :=
  ∃ f : Fin k → V × V,
    (∀ r, (f r).1 ∈ S ∧ (f r).2 ∈ S ∧ G.Adj (f r).1 (f r).2) ∧
    Function.Injective (fun p : Fin k × Bool => if p.2 then (f p.1).1 else (f p.1).2)

private lemma exists_matching_in_three_colouring {V : Type*} [Fintype V] [DecidableEq V]
    (c : Fin 3 → SimpleGraph V)
    (hc : (⊤ : SimpleGraph V).IsEdgeColouring c)
    (S : Finset V) (t : Fin 3 → ℕ)
    (hcard : 2 * (t 0 + t 1 + t 2) + 2 ≤ S.card) :
    ∃ i : Fin 3, HasMatching (c i) S (t i) := by
  classical
  by_contra hno
  push Not at hno
  let k : Fin 3 → ℕ := fun i => Nat.findGreatest (HasMatching (c i) S) (t i)
  have hk_has : ∀ i, HasMatching (c i) S (k i) := fun i =>
    Nat.findGreatest_spec (Nat.zero_le (t i))
      ⟨fun r => Fin.elim0 r, fun r => Fin.elim0 r, fun p => Fin.elim0 p.1⟩
  have hk_le : ∀ i, k i ≤ t i := fun i => Nat.findGreatest_le (t i)
  have hk_lt : ∀ i, k i < t i := by
    intro i
    by_contra h
    have heq : k i = t i := le_antisymm (hk_le i) (by omega)
    exact hno i (heq ▸ hk_has i)
  have hk_max : ∀ i, ¬ HasMatching (c i) S (k i + 1) := fun i =>
    Nat.findGreatest_is_greatest (Nat.lt_succ_self (k i)) (hk_lt i)
  choose f hf_mem hf_inj using hk_has
  let used_i : Fin 3 → Finset V := fun i =>
    (Finset.univ : Finset (Fin (k i) × Bool)).image (fun p => if p.2 then (f i p.1).1 else (f i p.1).2)
  let used : Finset V := used_i 0 ∪ used_i 1 ∪ used_i 2
  have hused_i : ∀ i, (used_i i).card ≤ 2 * k i := by
    intro i
    dsimp only [used_i]
    have h1 := Finset.card_image_le (f := fun p : Fin (k i) × Bool =>
      if p.2 then (f i p.1).1 else (f i p.1).2) (s := Finset.univ)
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at h1
    omega
  have hused_card : used.card ≤ 2 * (t 0 + t 1 + t 2) := by
    have h1 := (Finset.card_union_le (used_i 0 ∪ used_i 1) (used_i 2)).trans
      (Nat.add_le_add_right (Finset.card_union_le (used_i 0) (used_i 1)) _)
    have := hused_i 0; have := hused_i 1; have := hused_i 2
    have := hk_le 0; have := hk_le 1; have := hk_le 2
    dsimp only [used]
    omega
  have hrem : 2 ≤ (S \ used).card := by
    have h2 : S.card ≤ (S \ used).card + used.card := by
      have := Finset.card_le_card_sdiff_add_card (s := S) (t := used)
      omega
    omega
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < (S \ used).card)
  have huS : u ∈ S := (Finset.mem_sdiff.mp hu).1
  have hvS : v ∈ S := (Finset.mem_sdiff.mp hv).1
  have hunot : u ∉ used := (Finset.mem_sdiff.mp hu).2
  have hvnot : v ∉ used := (Finset.mem_sdiff.mp hv).2
  have hedge : (⊤ : SimpleGraph V).Adj u v := huv
  rw [hc.1, SimpleGraph.iSup_adj] at hedge
  obtain ⟨i, hi⟩ := hedge
  have hunot_i : u ∉ used_i i := by
    intro h; apply hunot
    fin_cases i
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ h)
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ h)
    · exact Finset.mem_union_right _ h
  have hvnot_i : v ∉ used_i i := by
    intro h; apply hvnot
    fin_cases i
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ h)
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ h)
    · exact Finset.mem_union_right _ h
  apply hk_max i
  let f' : Fin (k i + 1) → V × V := fun r =>
    if h : r.val < k i then f i ⟨r.val, h⟩ else (u, v)
  refine ⟨f', ?_, ?_⟩
  · intro r
    simp only [f']
    split_ifs with hr
    · exact hf_mem i ⟨r.val, hr⟩
    · exact ⟨huS, hvS, hi⟩
  · rintro ⟨r1, b1⟩ ⟨r2, b2⟩ heq
    simp only [f'] at heq
    by_cases h1 : r1.val < k i <;> by_cases h2 : r2.val < k i
    · simp only [dif_pos h1, dif_pos h2] at heq
      have hpair := hf_inj i (a₁ := (⟨r1.val, h1⟩, b1)) (a₂ := (⟨r2.val, h2⟩, b2)) heq
      simp only [Prod.mk.injEq, Fin.mk.injEq] at hpair
      exact Prod.ext (Fin.ext hpair.1) hpair.2
    · simp only [dif_pos h1, dif_neg h2] at heq
      exfalso
      have hmem : (if b1 then (f i ⟨r1.val, h1⟩).1 else (f i ⟨r1.val, h1⟩).2) ∈ used_i i :=
        Finset.mem_image.mpr ⟨(⟨r1.val, h1⟩, b1), Finset.mem_univ _, rfl⟩
      rw [heq] at hmem
      cases b2 <;> simp at hmem
      · exact hvnot_i hmem
      · exact hunot_i hmem
    · simp only [dif_neg h1, dif_pos h2] at heq
      exfalso
      have hmem : (if b2 then (f i ⟨r2.val, h2⟩).1 else (f i ⟨r2.val, h2⟩).2) ∈ used_i i :=
        Finset.mem_image.mpr ⟨(⟨r2.val, h2⟩, b2), Finset.mem_univ _, rfl⟩
      rw [← heq] at hmem
      cases b1 <;> simp at hmem
      · exact hvnot_i hmem
      · exact hunot_i hmem
    · simp only [dif_neg h1, dif_neg h2] at heq
      have hr : r1 = r2 := Fin.ext (by omega)
      have hb : b1 = b2 := by
        cases b1 <;> cases b2 <;> simp at heq ⊢
        · exact (huv heq.symm).elim
        · exact (huv heq).elim
      exact Prod.ext hr hb

/-- For a set `U` of at most `3` vertices each having at least `32` neighbors of their assigned
color in `B₀`, greedily choose two distinct neighbors in `B₀` for each `u ∈ U`, all pairwise
distinct across `U`. -/
private lemma pick_hub_neighbors {V : Type*} [DecidableEq V]
    (c : Fin 3 → SimpleGraph V) [∀ i, DecidableRel (c i).Adj]
    (B₀ U : Finset V) (colOf : V → Fin 3)
    (hUcard : U.card ≤ 3)
    (hdeg : ∀ u ∈ U, 32 ≤ (B₀.filter ((c (colOf u)).Adj u)).card) :
    ∃ (lx rx : V → V),
      (∀ u ∈ U, lx u ∈ B₀ ∧ rx u ∈ B₀ ∧ (c (colOf u)).Adj u (lx u) ∧ (c (colOf u)).Adj u (rx u) ∧ lx u ≠ rx u) ∧
      (∀ u ∈ U, ∀ v ∈ U, u ≠ v → lx u ≠ lx v ∧ lx u ≠ rx v ∧ rx u ≠ rx v) := by
  classical
  revert hUcard hdeg
  refine Finset.induction_on U ?_ ?_
  · intro _ _
    exact ⟨fun u => u, fun u => u, by simp, by simp⟩
  · intro a s has ih hcard hdeg
    rw [Finset.card_insert_of_notMem has] at hcard
    obtain ⟨lx, rx, hmem, hdisj⟩ := ih (by omega) (fun u hu => hdeg u (Finset.mem_insert_of_mem hu))
    let used : Finset V := s.image lx ∪ s.image rx
    have hused_card : used.card ≤ 2 * s.card := by
      dsimp only [used]
      have h1 := Finset.card_union_le (s.image lx) (s.image rx)
      have h2 := Finset.card_image_le (f := lx) (s := s)
      have h3 := Finset.card_image_le (f := rx) (s := s)
      omega
    let avail := (B₀.filter ((c (colOf a)).Adj a)) \ used
    have havail : 2 ≤ avail.card := by
      dsimp only [avail]
      have ha := hdeg a (Finset.mem_insert_self a s)
      have := Finset.card_le_card_sdiff_add_card (s := B₀.filter ((c (colOf a)).Adj a)) (t := used)
      omega
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < avail.card)
    have hxB : x ∈ B₀ := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx).1).1
    have hxA : (c (colOf a)).Adj a x := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx).1).2
    have hxU : x ∉ used := (Finset.mem_sdiff.mp hx).2
    have hyB : y ∈ B₀ := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hy).1).1
    have hyA : (c (colOf a)).Adj a y := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hy).1).2
    have hyU : y ∉ used := (Finset.mem_sdiff.mp hy).2
    let lx' : V → V := fun u => if u = a then x else lx u
    let rx' : V → V := fun u => if u = a then y else rx u
    refine ⟨lx', rx', ?_, ?_⟩
    · intro u hu
      rcases Finset.mem_insert.mp hu with rfl | hus
      · simp [lx', rx', hxB, hyB, hxA, hyA, hxy]
      · have hua : u ≠ a := fun h => has (h ▸ hus)
        simp only [lx', rx', if_neg hua]
        exact hmem u hus
    · intro u hu v hv huv
      rcases Finset.mem_insert.mp hu with hua_eq | hus <;>
        rcases Finset.mem_insert.mp hv with hva_eq | hvs
      · exact (huv (hua_eq.trans hva_eq.symm)).elim
      · have hva : v ≠ a := fun h => has (h ▸ hvs)
        simp only [lx', rx', if_pos hua_eq, if_neg hva]
        refine ⟨?_, ?_, ?_⟩
        · intro h; exact hxU (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨v, hvs, h.symm⟩))
        · intro h; exact hxU (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨v, hvs, h.symm⟩))
        · intro h; exact hyU (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨v, hvs, h.symm⟩))
      · have hua : u ≠ a := fun h => has (h ▸ hus)
        simp only [lx', rx', if_pos hva_eq, if_neg hua]
        refine ⟨?_, ?_, ?_⟩
        · intro h; exact hxU (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨u, hus, h⟩))
        · intro h; exact hyU (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨u, hus, h⟩))
        · intro h; exact hyU (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨u, hus, h⟩))
      · have hua : u ≠ a := fun h => has (h ▸ hus)
        have hva : v ≠ a := fun h => has (h ▸ hvs)
        simp only [lx', rx', if_neg hua, if_neg hva]
        exact hdisj u hus v hvs huv

/-- Unified endgame builder: given a color graph `G`, two disjoint blocks `(P₀, P₁)` with
almost-complete cores `(B₀, B₁)`, `h_cnt` hub-paths of length 3 (`x - u - z` with `x, z ∈ B₀`),
and `2 * t_cnt` matching edges inside `B₀` disjoint from the hub endpoints, construct `C_{2m}`. -/
private lemma build_cycle_from_pair {V : Type*} [Fintype V] [DecidableEq V]
    (m d : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj]
    (B₀ P₀ B₁ P₁ Y : Finset V)
    (hm : 2 ≤ m) (hd : 1 ≤ d) (h100 : 100 * d ≤ m)
    (hdisjP : Disjoint P₀ P₁)
    (hB₀ : B₀ ⊆ P₀) (hB₀c : m - 4 * d ≤ B₀.card)
    (_hB₁ : B₁ ⊆ P₁) (hB₁c : m - 4 * d ≤ B₁.card)
    (hmissB₀ : ∀ u ∈ B₀, (B₁.filter (fun v => ¬ G.Adj u v)).card ≤ d)
    (hmissP₀ : ∀ u ∈ P₀, (B₁.filter (fun v => ¬ G.Adj u v)).card ≤ 40 * d)
    (hmissB₁ : ∀ u ∈ B₁, (B₀.filter (fun v => ¬ G.Adj u v)).card ≤ d)
    (hmissP₁ : ∀ u ∈ P₁, (B₀.filter (fun v => ¬ G.Adj u v)).card ≤ 40 * d)
    (h_cnt t_cnt : ℕ) (hh_le : h_cnt ≤ 3) (ht_le : t_cnt ≤ 4 * d)
    (hP₀_big : m + t_cnt ≤ P₀.card)
    (hYP₁ : Y ⊆ P₁) (hYcard : Y.card = m - t_cnt - h_cnt)
    (hYbig : m - 4 * d ≤ Y.card)
    (hYdiff : (Y \ B₁).card ≤ 4 * d)
    (hYsub : 0 < t_cnt → B₁ ⊆ Y)
    (hubU : Finset V) (hUcard : hubU.card = h_cnt)
    (hUdisj0 : Disjoint hubU P₀) (hUdisj1 : Disjoint hubU P₁)
    (lx rx : V → V)
    (hlxrx : ∀ u ∈ hubU, lx u ∈ B₀ ∧ rx u ∈ B₀ ∧ G.Adj (lx u) u ∧ G.Adj u (rx u) ∧ lx u ≠ rx u)
    (hlxrx_disj : ∀ u ∈ hubU, ∀ v ∈ hubU, u ≠ v → lx u ≠ lx v ∧ lx u ≠ rx v ∧ rx u ≠ rx v)
    (mat : Fin (2 * t_cnt) → V × V)
    (hmat_mem : ∀ r, (mat r).1 ∈ B₀ ∧ (mat r).2 ∈ B₀ ∧ G.Adj (mat r).1 (mat r).2)
    (hmat_inj : Function.Injective (fun p : Fin (2 * t_cnt) × Bool =>
      if p.2 then (mat p.1).1 else (mat p.1).2))
    (hmat_disj : ∀ r, ∀ u ∈ hubU, (mat r).1 ≠ lx u ∧ (mat r).1 ≠ rx u ∧
      (mat r).2 ≠ lx u ∧ (mat r).2 ≠ rx u) :
    cycleGraph (2 * m) ⊑ G := by
  classical
  let n := m - t_cnt - h_cnt
  have hn_ge : 96 * d ≤ n := by omega
  have hn2 : 2 ≤ n := by omega
  have : NeZero n := ⟨by omega⟩
  have hht_le : h_cnt + 2 * t_cnt ≤ n := by omega
  let s := n - h_cnt - 2 * t_cnt
  -- Index hubU by Fin h_cnt
  let hubEquiv : Fin h_cnt ≃ hubU := (hubU.equivFin.trans (Equiv.cast (by rw [hUcard]))).symm
  let hu : Fin h_cnt → V := fun r => (hubEquiv r).val
  have hu_mem : ∀ r, hu r ∈ hubU := fun r => (hubEquiv r).2
  have hu_inj : Function.Injective hu := fun r1 r2 h => hubEquiv.injective (Subtype.ext h)
  -- Reserved subset R₀ ⊆ B₀ of endpoints of hub and matching segments
  let Rhub : Finset V := (Finset.univ : Finset (Fin h_cnt)).biUnion (fun r => {lx (hu r), rx (hu r)})
  let Rmat : Finset V := (Finset.univ : Finset (Fin (2 * t_cnt))).biUnion (fun r => {(mat r).1, (mat r).2})
  let R₀ : Finset V := Rhub ∪ Rmat
  have hRhub_sub : Rhub ⊆ B₀ := by
    intro v hv
    rcases Finset.mem_biUnion.mp hv with ⟨r, _, hrv⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hrv
    rcases hrv with rfl | rfl
    · exact (hlxrx _ (hu_mem r)).1
    · exact (hlxrx _ (hu_mem r)).2.1
  have hRmat_sub : Rmat ⊆ B₀ := by
    intro v hv
    rcases Finset.mem_biUnion.mp hv with ⟨r, _, hrv⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hrv
    rcases hrv with rfl | rfl
    · exact (hmat_mem r).1
    · exact (hmat_mem r).2.1
  have hR₀_sub : R₀ ⊆ B₀ := Finset.union_subset hRhub_sub hRmat_sub
  have hRhub_card : Rhub.card = 2 * h_cnt := by
    rw [Finset.card_biUnion]
    · have : ∀ r : Fin h_cnt, ({lx (hu r), rx (hu r)} : Finset V).card = 2 := fun r =>
        Finset.card_pair (hlxrx _ (hu_mem r)).2.2.2.2
      simp [this, mul_comm]
    · intro r1 _ r2 _ hr
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv1 hv2
      have hne := hu_inj.ne hr
      have hd12 := hlxrx_disj _ (hu_mem r1) _ (hu_mem r2) hne
      have hd21 := hlxrx_disj _ (hu_mem r2) _ (hu_mem r1) hne.symm
      rcases hv1 with rfl | rfl <;> rcases hv2 with h | h
      · exact hd12.1 h
      · exact hd12.2.1 h
      · exact hd21.2.1 h.symm
      · exact hd12.2.2 h
  have hRmat_card : Rmat.card = 4 * t_cnt := by
    rw [Finset.card_biUnion]
    · have : ∀ r : Fin (2 * t_cnt), ({(mat r).1, (mat r).2} : Finset V).card = 2 := fun r =>
        Finset.card_pair (hmat_mem r).2.2.ne
      simp [this]; omega
    · intro r1 _ r2 _ hr
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv1 hv2
      rcases hv1 with rfl | rfl <;> rcases hv2 with h | h
      · have := hmat_inj (a₁ := (r1, true)) (a₂ := (r2, true)) (by simpa using h)
        exact hr (congrArg Prod.fst this)
      · have := hmat_inj (a₁ := (r1, true)) (a₂ := (r2, false)) (by simpa using h)
        simp at this
      · have := hmat_inj (a₁ := (r1, false)) (a₂ := (r2, true)) (by simpa using h)
        simp at this
      · have := hmat_inj (a₁ := (r1, false)) (a₂ := (r2, false)) (by simpa using h)
        exact hr (congrArg Prod.fst this)
  have hRdisj : Disjoint Rhub Rmat := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    rcases Finset.mem_biUnion.mp hv1 with ⟨r1, _, h1⟩
    rcases Finset.mem_biUnion.mp hv2 with ⟨r2, _, h2⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    have hmd := hmat_disj r2 (hu r1) (hu_mem r1)
    rcases h1 with rfl | rfl <;> rcases h2 with h | h
    · exact hmd.1 h.symm
    · exact hmd.2.2.1 h.symm
    · exact hmd.2.1 h.symm
    · exact hmd.2.2.2 h.symm
  have hR₀_card : R₀.card = 2 * h_cnt + 4 * t_cnt := by
    rw [Finset.card_union_of_disjoint hRdisj, hRhub_card, hRmat_card]
  -- Pick s single vertices from P₀ \ R₀ preferring B₀ \ R₀
  have hs_le : s ≤ (P₀ \ R₀).card := by
    have h1 := Finset.card_sdiff_add_card_eq_card (hR₀_sub.trans hB₀)
    omega
  obtain ⟨S_sing, hS_sub, hS_card, hS_bad⟩ :=
    pick_subset_prefer (B₀ \ R₀) (P₀ \ R₀) (Finset.sdiff_subset_sdiff hB₀ Subset.rfl) s hs_le
  have hS_bad_B₀ : (S_sing \ B₀).card ≤ 4 * d + t_cnt := by
    have h1 : S_sing \ B₀ = S_sing \ (B₀ \ R₀) := by
      ext v
      simp only [Finset.mem_sdiff, not_and, not_not]
      constructor
      · rintro ⟨hv, hvB⟩; exact ⟨hv, fun hvB' => (hvB hvB').elim⟩
      · rintro ⟨hv, hnot⟩
        refine ⟨hv, fun hvB => ?_⟩
        exact (Finset.mem_sdiff.mp (hS_sub hv)).2 (hnot hvB)
    have hBdiff : (B₀ \ R₀).card = B₀.card - R₀.card := by
      have := Finset.card_sdiff_add_card_eq_card hR₀_sub
      omega
    rw [h1]
    omega
  let singEquiv : Fin s ≃ S_sing := (S_sing.equivFin.trans (Equiv.cast (by rw [hS_card]))).symm
  let yEquiv : Fin n ≃ Y := (Y.equivFin.trans (Equiv.cast (by rw [hYcard]))).symm
  let y : Fin n → V := fun b => (yEquiv b).val
  have hy_mem : ∀ b, y b ∈ Y := fun b => (yEquiv b).2
  have hy_inj : Function.Injective y := fun b1 b2 h => yEquiv.injective (Subtype.ext h)
  -- Define segments on Fin n
  let seg : Fin n → List V := fun a =>
    if h1 : a.val < h_cnt then
      [lx (hu ⟨a.val, h1⟩), hu ⟨a.val, h1⟩, rx (hu ⟨a.val, h1⟩)]
    else if h2 : a.val < h_cnt + 2 * t_cnt then
      [(mat ⟨a.val - h_cnt, by omega⟩).1, (mat ⟨a.val - h_cnt, by omega⟩).2]
    else
      [(singEquiv ⟨a.val - h_cnt - 2 * t_cnt, by omega⟩).val]
  have hseg_ne : ∀ a, seg a ≠ [] := by
    intro a; simp only [seg]; split_ifs <;> simp
  have hseg_chain : ∀ a, List.IsChain G.Adj (seg a) := by
    intro a; simp only [seg]
    split_ifs with h1 h2
    · have hh := hlxrx _ (hu_mem ⟨a.val, h1⟩)
      simp [hh.2.2.1, hh.2.2.2.1]
    · exact List.isChain_cons_cons.mpr ⟨(hmat_mem ⟨a.val - h_cnt, by omega⟩).2.2, List.isChain_singleton _⟩
    · exact List.isChain_singleton _
  have hseg_nodup : ∀ a, (seg a).Nodup := by
    intro a; simp only [seg]
    split_ifs with h1 h2
    · have hh := hlxrx _ (hu_mem ⟨a.val, h1⟩)
      have hne1 : lx (hu ⟨a.val, h1⟩) ≠ hu ⟨a.val, h1⟩ := hh.2.2.1.ne
      have hne2 : hu ⟨a.val, h1⟩ ≠ rx (hu ⟨a.val, h1⟩) := hh.2.2.2.1.ne
      have hne3 : lx (hu ⟨a.val, h1⟩) ≠ rx (hu ⟨a.val, h1⟩) := hh.2.2.2.2
      simp [hne1, hne2, hne3]
    · have hne : (mat ⟨a.val - h_cnt, by omega⟩).1 ≠ (mat ⟨a.val - h_cnt, by omega⟩).2 :=
        (hmat_mem _).2.2.ne
      simp [hne]
    · simp
  have hseg_disj : Pairwise (fun a b => ∀ v, v ∈ seg a → v ∉ seg b) := by
    intro a b hab v hva hvb
    simp only [seg] at hva hvb
    by_cases ha1 : a.val < h_cnt <;> by_cases hb1 : b.val < h_cnt
    · simp only [dif_pos ha1, dif_pos hb1, List.mem_cons, List.not_mem_nil, or_false] at hva hvb
      have hrne : (⟨a.val, ha1⟩ : Fin h_cnt) ≠ ⟨b.val, hb1⟩ := fun h =>
        hab (Fin.ext (by simpa using congrArg Fin.val h))
      have hune : hu ⟨a.val, ha1⟩ ≠ hu ⟨b.val, hb1⟩ := hu_inj.ne hrne
      have hdab := hlxrx_disj _ (hu_mem ⟨a.val, ha1⟩) _ (hu_mem ⟨b.val, hb1⟩) hune
      have hdba := hlxrx_disj _ (hu_mem ⟨b.val, hb1⟩) _ (hu_mem ⟨a.val, ha1⟩) hune.symm
      have haB := hlxrx _ (hu_mem ⟨a.val, ha1⟩)
      have hbB := hlxrx _ (hu_mem ⟨b.val, hb1⟩)
      rcases hva with rfl | rfl | rfl <;> rcases hvb with h | h | h
      · exact hdab.1 h
      · exact Finset.disjoint_left.mp hUdisj0 (h ▸ hu_mem _) (hB₀ haB.1)
      · exact hdab.2.1 h
      · exact Finset.disjoint_left.mp hUdisj0 (hu_mem _) (hB₀ (h ▸ hbB.1))
      · exact hune h
      · exact Finset.disjoint_left.mp hUdisj0 (hu_mem _) (hB₀ (h ▸ hbB.2.1))
      · exact hdba.2.1 h.symm
      · exact Finset.disjoint_left.mp hUdisj0 (h ▸ hu_mem _) (hB₀ haB.2.1)
      · exact hdab.2.2 h
    · simp only [dif_pos ha1, dif_neg hb1] at hva hvb
      split_ifs at hvb with hb2
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hva hvb
        have hmd := hmat_disj ⟨b.val - h_cnt, by omega⟩ _ (hu_mem ⟨a.val, ha1⟩)
        have hmb := hmat_mem ⟨b.val - h_cnt, by omega⟩
        rcases hva with rfl | rfl | rfl <;> rcases hvb with h | h
        · exact hmd.1 h.symm
        · exact hmd.2.2.1 h.symm
        · exact Finset.disjoint_left.mp hUdisj0 (hu_mem _) (hB₀ (h ▸ hmb.1))
        · exact Finset.disjoint_left.mp hUdisj0 (hu_mem _) (hB₀ (h ▸ hmb.2.1))
        · exact hmd.2.1 h.symm
        · exact hmd.2.2.2 h.symm
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hva hvb
        have hvS := hS_sub (hvb ▸ (singEquiv ⟨b.val - h_cnt - 2 * t_cnt, by omega⟩).2)
        have hvP := (Finset.mem_sdiff.mp hvS).1
        have hvnotR := (Finset.mem_sdiff.mp hvS).2
        rcases hva with rfl | rfl | rfl
        · exact hvnotR (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨⟨a.val, ha1⟩, Finset.mem_univ _, by simp⟩))
        · exact Finset.disjoint_left.mp hUdisj0 (hu_mem _) hvP
        · exact hvnotR (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨⟨a.val, ha1⟩, Finset.mem_univ _, by simp⟩))
    · simp only [dif_neg ha1, dif_pos hb1] at hva hvb
      split_ifs at hva with ha2
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hva hvb
        have hmd := hmat_disj ⟨a.val - h_cnt, by omega⟩ _ (hu_mem ⟨b.val, hb1⟩)
        have hma := hmat_mem ⟨a.val - h_cnt, by omega⟩
        rcases hva with rfl | rfl <;> rcases hvb with h | h | h
        · exact hmd.1 h
        · exact Finset.disjoint_left.mp hUdisj0 (h ▸ hu_mem _) (hB₀ hma.1)
        · exact hmd.2.1 h
        · exact hmd.2.2.1 h
        · exact Finset.disjoint_left.mp hUdisj0 (h ▸ hu_mem _) (hB₀ hma.2.1)
        · exact hmd.2.2.2 h
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hva hvb
        have hvS := hS_sub (hva ▸ (singEquiv ⟨a.val - h_cnt - 2 * t_cnt, by omega⟩).2)
        have hvP := (Finset.mem_sdiff.mp hvS).1
        have hvnotR := (Finset.mem_sdiff.mp hvS).2
        rcases hvb with rfl | rfl | rfl
        · exact hvnotR (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨⟨b.val, hb1⟩, Finset.mem_univ _, by simp⟩))
        · exact Finset.disjoint_left.mp hUdisj0 (hu_mem _) hvP
        · exact hvnotR (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨⟨b.val, hb1⟩, Finset.mem_univ _, by simp⟩))
    · simp only [dif_neg ha1, dif_neg hb1] at hva hvb
      by_cases ha2 : a.val < h_cnt + 2 * t_cnt <;> by_cases hb2 : b.val < h_cnt + 2 * t_cnt
      · simp only [dif_pos ha2, dif_pos hb2, List.mem_cons, List.not_mem_nil, or_false] at hva hvb
        have hrne : (⟨a.val - h_cnt, by omega⟩ : Fin (2 * t_cnt)) ≠ ⟨b.val - h_cnt, by omega⟩ := by
          intro h; apply hab; ext; have := congrArg Fin.val h; simp at this; omega
        rcases hva with rfl | rfl <;> rcases hvb with h | h
        · have := hmat_inj (a₁ := (⟨a.val - h_cnt, by omega⟩, true))
            (a₂ := (⟨b.val - h_cnt, by omega⟩, true)) (by simpa using h)
          exact hrne (congrArg Prod.fst this)
        · have := hmat_inj (a₁ := (⟨a.val - h_cnt, by omega⟩, true))
            (a₂ := (⟨b.val - h_cnt, by omega⟩, false)) (by simpa using h)
          simp at this
        · have := hmat_inj (a₁ := (⟨a.val - h_cnt, by omega⟩, false))
            (a₂ := (⟨b.val - h_cnt, by omega⟩, true)) (by simpa using h)
          simp at this
        · have := hmat_inj (a₁ := (⟨a.val - h_cnt, by omega⟩, false))
            (a₂ := (⟨b.val - h_cnt, by omega⟩, false)) (by simpa using h)
          exact hrne (congrArg Prod.fst this)
      · simp only [dif_pos ha2, dif_neg hb2, List.mem_cons, List.not_mem_nil, or_false] at hva hvb
        have hvS := hS_sub (hvb ▸ (singEquiv ⟨b.val - h_cnt - 2 * t_cnt, by omega⟩).2)
        have hvnotR := (Finset.mem_sdiff.mp hvS).2
        rcases hva with rfl | rfl
        · exact hvnotR (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
            ⟨⟨a.val - h_cnt, by omega⟩, Finset.mem_univ _, by simp⟩))
        · exact hvnotR (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
            ⟨⟨a.val - h_cnt, by omega⟩, Finset.mem_univ _, by simp⟩))
      · simp only [dif_neg ha2, dif_pos hb2, List.mem_cons, List.not_mem_nil, or_false] at hva hvb
        have hvS := hS_sub (hva ▸ (singEquiv ⟨a.val - h_cnt - 2 * t_cnt, by omega⟩).2)
        have hvnotR := (Finset.mem_sdiff.mp hvS).2
        rcases hvb with rfl | rfl
        · exact hvnotR (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
            ⟨⟨b.val - h_cnt, by omega⟩, Finset.mem_univ _, by simp⟩))
        · exact hvnotR (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
            ⟨⟨b.val - h_cnt, by omega⟩, Finset.mem_univ _, by simp⟩))
      · simp only [dif_neg ha2, dif_neg hb2, List.mem_cons, List.not_mem_nil, or_false] at hva hvb
        have heq := singEquiv.injective (Subtype.ext (hva.symm.trans hvb))
        have hval := congrArg Fin.val heq
        simp only at hval
        exact hab (Fin.ext (by omega))
  have hdisj_sy : ∀ a b, y b ∉ seg a := by
    intro a b hyseg
    have hyP₁ : y b ∈ P₁ := hYP₁ (hy_mem b)
    simp only [seg] at hyseg
    split_ifs at hyseg with h1 h2
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hyseg
      have hh := hlxrx _ (hu_mem ⟨a.val, h1⟩)
      rcases hyseg with h | h | h
      · exact Finset.disjoint_left.mp hdisjP (hB₀ hh.1) (h ▸ hyP₁)
      · exact Finset.disjoint_left.mp hUdisj1 (hu_mem _) (h ▸ hyP₁)
      · exact Finset.disjoint_left.mp hdisjP (hB₀ hh.2.1) (h ▸ hyP₁)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hyseg
      have hm' := hmat_mem ⟨a.val - h_cnt, by omega⟩
      rcases hyseg with h | h
      · exact Finset.disjoint_left.mp hdisjP (hB₀ hm'.1) (h ▸ hyP₁)
      · exact Finset.disjoint_left.mp hdisjP (hB₀ hm'.2.1) (h ▸ hyP₁)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hyseg
      have hvP₀ : (singEquiv ⟨a.val - h_cnt - 2 * t_cnt, by omega⟩).val ∈ P₀ :=
        (Finset.mem_sdiff.mp (hS_sub (singEquiv _).2)).1
      exact Finset.disjoint_left.mp hdisjP hvP₀ (hyseg ▸ hyP₁)
  -- Total length = 2 * m
  have hlen : (∑ a : Fin n, (seg a).length) + n = 2 * m := by
    have hsum : ∑ a : Fin n, (seg a).length = n + 2 * h_cnt + 2 * t_cnt := by
      have hterm : ∀ a : Fin n, (seg a).length =
          1 + (if a.val < h_cnt then 2 else 0) +
          (if h_cnt ≤ a.val ∧ a.val < h_cnt + 2 * t_cnt then 1 else 0) := by
        intro a; simp only [seg]
        split_ifs with h1 h2 <;> simp <;> omega
      simp_rw [hterm, Finset.sum_add_distrib]
      have h1 : ∑ _a : Fin n, 1 = n := by simp
      have h2 : ∑ a : Fin n, (if a.val < h_cnt then 2 else 0) = 2 * h_cnt := by
        rw [← Finset.sum_filter]
        have hfc : (Finset.univ.filter (fun a : Fin n => a.val < h_cnt)).card = (Finset.range h_cnt).card := by
          refine Finset.card_bij (fun a _ => a.val) ?_ ?_ ?_
          · intro a ha; exact Finset.mem_range.mpr (Finset.mem_filter.mp ha).2
          · intro a1 _ a2 _ h; exact Fin.ext h
          · intro r hr
            have hlt : r < h_cnt := Finset.mem_range.mp hr
            exact ⟨⟨r, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩
        rw [Finset.card_range] at hfc
        simp [hfc, mul_comm]
      have h3 : ∑ a : Fin n, (if h_cnt ≤ a.val ∧ a.val < h_cnt + 2 * t_cnt then 1 else 0) = 2 * t_cnt := by
        rw [← Finset.sum_filter]
        have hfc : (Finset.univ.filter (fun a : Fin n => h_cnt ≤ a.val ∧ a.val < h_cnt + 2 * t_cnt)).card =
            (Finset.range (2 * t_cnt)).card := by
          refine Finset.card_bij (fun a _ => a.val - h_cnt) ?_ ?_ ?_
          · intro a ha
            have ha' := (Finset.mem_filter.mp ha).2
            exact Finset.mem_range.mpr (by omega)
          · intro a1 ha1 a2 ha2 h
            have h1' := (Finset.mem_filter.mp ha1).2
            have h2' := (Finset.mem_filter.mp ha2).2
            exact Fin.ext (by omega)
          · intro r hr
            have hlt : r < 2 * t_cnt := Finset.mem_range.mp hr
            exact ⟨⟨h_cnt + r, by omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp only; omega⟩,
              by simp only; omega⟩
        rw [Finset.card_range] at hfc
        simp [hfc]
      rw [h1, h2, h3]
    omega
  -- Check head/last membership in B₀ or P₀
  have hseg_ends : ∀ a : Fin n,
      (a.val < h_cnt + 2 * t_cnt →
        (seg a).head (hseg_ne a) ∈ B₀ ∧ (seg a).getLast (hseg_ne a) ∈ B₀) ∧
      (¬ a.val < h_cnt + 2 * t_cnt →
        (seg a).head (hseg_ne a) ∈ P₀ ∧ (seg a).getLast (hseg_ne a) = (seg a).head (hseg_ne a)) := by
    intro a
    constructor
    · intro hlt
      by_cases h1 : a.val < h_cnt
      · have hh := hlxrx _ (hu_mem ⟨a.val, h1⟩)
        simp only [seg, dif_pos h1, List.head_cons, List.getLast_cons_cons, List.getLast_singleton]
        exact ⟨hh.1, hh.2.1⟩
      · have hm' := hmat_mem ⟨a.val - h_cnt, by omega⟩
        simp only [seg, dif_neg h1, dif_pos hlt, List.head_cons, List.getLast_cons_cons, List.getLast_singleton]
        exact ⟨hm'.1, hm'.2.1⟩
    · intro hge
      have h1 : ¬ a.val < h_cnt := by omega
      have hvP₀ : (singEquiv ⟨a.val - h_cnt - 2 * t_cnt, by omega⟩).val ∈ P₀ :=
        (Finset.mem_sdiff.mp (hS_sub (singEquiv _).2)).1
      simp only [seg, dif_neg h1, dif_neg hge, List.head_cons, List.getLast_singleton]
      exact ⟨hvP₀, trivial⟩
  -- Left degree bound
  have hL_deg : ∀ a : Fin n, n < 2 * (Finset.univ.filter (fun b : Fin n =>
      G.Adj ((seg a).head (hseg_ne a)) (y b) ∧ G.Adj ((seg a).getLast (hseg_ne a)) (y b))).card := by
    intro a
    have hcomp := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
      (fun b : Fin n => G.Adj ((seg a).head (hseg_ne a)) (y b) ∧ G.Adj ((seg a).getLast (hseg_ne a)) (y b))
    simp only [Finset.card_univ, Fintype.card_fin] at hcomp
    let bad := Finset.univ.filter (fun b : Fin n =>
      ¬ (G.Adj ((seg a).head (hseg_ne a)) (y b) ∧ G.Adj ((seg a).getLast (hseg_ne a)) (y b)))
    have hbad_le : bad.card ≤ 44 * d := by
      let u1 := (seg a).head (hseg_ne a)
      let u2 := (seg a).getLast (hseg_ne a)
      have hsub : bad.image y ⊆ (Y \ B₁) ∪ (B₁.filter (fun v => ¬ G.Adj u1 v)) ∪
          (B₁.filter (fun v => ¬ G.Adj u2 v)) := by
        intro v hv
        rcases Finset.mem_image.mp hv with ⟨b, hb, rfl⟩
        have hnot := (Finset.mem_filter.mp hb).2
        by_cases hB : y b ∈ B₁
        · by_cases h1 : G.Adj u1 (y b)
          · have h2 : ¬ G.Adj u2 (y b) := fun h2 => hnot ⟨h1, h2⟩
            exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hB, h2⟩)
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hB, h1⟩))
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hy_mem b, hB⟩))
      have himg : (bad.image y).card = bad.card := Finset.card_image_of_injective bad hy_inj
      by_cases hlt : a.val < h_cnt + 2 * t_cnt
      · have he := (hseg_ends a).1 hlt
        have hc1 := (Finset.card_le_card hsub).trans
          ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
        have hm1 := hmissB₀ u1 he.1
        have hm2 := hmissB₀ u2 he.2
        omega
      · have he := (hseg_ends a).2 hlt
        have hu2eq : u2 = u1 := he.2
        have hsub' : bad.image y ⊆ (Y \ B₁) ∪ (B₁.filter (fun v => ¬ G.Adj u1 v)) := by
          intro v hv
          have hv' := hsub hv
          rw [hu2eq] at hv'
          simp only [Finset.mem_union] at hv' ⊢
          tauto
        have hc1 := (Finset.card_le_card hsub').trans (Finset.card_union_le _ _)
        have hm1 := hmissP₀ u1 he.1
        omega
    dsimp only [bad] at hbad_le
    omega
  -- Right degree bound
  have hR_deg : ∀ b : Fin n, n < 2 * (Finset.univ.filter (fun a : Fin n =>
      G.Adj ((seg a).head (hseg_ne a)) (y b) ∧ G.Adj ((seg a).getLast (hseg_ne a)) (y b))).card := by
    intro b
    have hcomp := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
      (fun a : Fin n => G.Adj ((seg a).head (hseg_ne a)) (y b) ∧ G.Adj ((seg a).getLast (hseg_ne a)) (y b))
    simp only [Finset.card_univ, Fintype.card_fin] at hcomp
    let bad := Finset.univ.filter (fun a : Fin n =>
      ¬ (G.Adj ((seg a).head (hseg_ne a)) (y b) ∧ G.Adj ((seg a).getLast (hseg_ne a)) (y b)))
    let badInB₀ := bad.filter (fun a => (seg a).head (hseg_ne a) ∈ B₀ ∧ (seg a).getLast (hseg_ne a) ∈ B₀)
    let badOut := bad.filter (fun a => ¬ ((seg a).head (hseg_ne a) ∈ B₀ ∧ (seg a).getLast (hseg_ne a) ∈ B₀))
    have hsplit : bad.card = badInB₀.card + badOut.card :=
      (Finset.card_filter_add_card_filter_not _).symm
    -- badOut injects into S_sing \ B₀
    have hbadOut_le : badOut.card ≤ 4 * d + t_cnt := by
      have hinj : Set.InjOn (fun a : Fin n => (seg a).head (hseg_ne a)) (badOut : Set (Fin n)) := by
        intro a1 _ a2 _ heq
        dsimp only at heq
        by_contra hne
        exact hseg_disj hne _ (List.head_mem (hseg_ne a1)) (heq ▸ List.head_mem (hseg_ne a2))
      have hmaps : Set.MapsTo (fun a : Fin n => (seg a).head (hseg_ne a)) (badOut : Set (Fin n)) ((S_sing \ B₀ : Finset V) : Set V) := by
        intro a ha
        have ha' : a ∈ badOut := ha
        have hnotB := (Finset.mem_filter.mp ha').2
        have hge : ¬ a.val < h_cnt + 2 * t_cnt := fun hlt => hnotB ((hseg_ends a).1 hlt)
        have h1 : ¬ a.val < h_cnt := by omega
        have hhd : (seg a).head (hseg_ne a) = (singEquiv ⟨a.val - h_cnt - 2 * t_cnt, by omega⟩).val := by
          simp only [seg, dif_neg h1, dif_neg hge, List.head_cons]
        have hlt_eq := (hseg_ends a).2 hge
        have hnotB1 : (seg a).head (hseg_ne a) ∉ B₀ := fun h => hnotB ⟨h, hlt_eq.2 ▸ h⟩
        have hmemS : (seg a).head (hseg_ne a) ∈ S_sing := hhd ▸ (singEquiv _).2
        exact Finset.mem_coe.mpr (Finset.mem_sdiff.mpr ⟨hmemS, hnotB1⟩)
      exact (Finset.card_le_card_of_injOn _ hmaps hinj).trans hS_bad_B₀
    -- badInB₀ injects into B₀.filter (fun u => ¬ G.Adj (y b) u)
    have hbadIn_le : badInB₀.card ≤ (B₀.filter (fun u => ¬ G.Adj (y b) u)).card := by
      let witness : Fin n → V := fun a =>
        if G.Adj ((seg a).head (hseg_ne a)) (y b) then (seg a).getLast (hseg_ne a)
        else (seg a).head (hseg_ne a)
      have hmaps : Set.MapsTo witness (badInB₀ : Set (Fin n)) ((B₀.filter (fun u => ¬ G.Adj (y b) u) : Finset V) : Set V) := by
        intro a ha
        have ha' : a ∈ badInB₀ := ha
        have ha_bad := (Finset.mem_filter.mp (Finset.mem_filter.mp ha').1).2
        have ha_B := (Finset.mem_filter.mp ha').2
        refine Finset.mem_coe.mpr ?_
        dsimp only [witness]
        split_ifs with h1
        · have h2 : ¬ G.Adj ((seg a).getLast (hseg_ne a)) (y b) := fun h2 => ha_bad ⟨h1, h2⟩
          exact Finset.mem_filter.mpr ⟨ha_B.2, fun h => h2 h.symm⟩
        · exact Finset.mem_filter.mpr ⟨ha_B.1, fun h => h1 h.symm⟩
      have hinj : Set.InjOn witness (badInB₀ : Set (Fin n)) := by
        intro a1 _ a2 _ heq
        by_contra hne
        have hw1 : witness a1 ∈ seg a1 := by
          dsimp only [witness]; split_ifs
          · exact List.getLast_mem (hseg_ne a1)
          · exact List.head_mem (hseg_ne a1)
        have hw2 : witness a2 ∈ seg a2 := by
          dsimp only [witness]; split_ifs
          · exact List.getLast_mem (hseg_ne a2)
          · exact List.head_mem (hseg_ne a2)
        exact hseg_disj hne _ hw1 (heq ▸ hw2)
      exact Finset.card_le_card_of_injOn witness hmaps hinj
    -- Combine bounds
    have hcomp' : (Finset.univ.filter (fun a : Fin n =>
        G.Adj ((seg a).head (hseg_ne a)) (y b) ∧ G.Adj ((seg a).getLast (hseg_ne a)) (y b))).card +
        (badInB₀.card + badOut.card) = n := by
      rw [← hsplit]
      exact hcomp
    by_cases hyB₁ : y b ∈ B₁
    · have hmB := hmissB₁ (y b) hyB₁
      omega
    · have hmP := hmissP₁ (y b) (hYP₁ (hy_mem b))
      by_cases ht0 : t_cnt = 0
      · omega
      · have hB₁subY : B₁ ⊆ Y := hYsub (by omega)
        have hYgt : B₁.card + 1 ≤ Y.card := by
          have hss : B₁ ⊂ Y := Finset.ssubset_iff_subset_ne.mpr
            ⟨hB₁subY, fun heq => hyB₁ (heq ▸ hy_mem b)⟩
          exact Finset.card_lt_card hss
        have hYn : Y.card = n := hYcard
        dsimp only [n] at hcomp' hYn hn_ge ⊢
        omega
  exact cycle_of_segments (by omega) hn2 G seg y hseg_ne hseg_chain hseg_nodup
    hseg_disj hy_inj hdisj_sy hlen hL_deg hR_deg

end Erdos556H2Proof

theorem OMA.solution : OMA.R_Erdos556_erdos_556_variants_benevides_skokan_large_even_R1_H1_R1.H2 := by
  classical
  intro m d c _ B P H hm hd h100 hc hdisjP hBP hHcard hcov col hBmiss hPmiss _ _ _
  -- Pure hub vertices outside P 0 ∪ P 1 ∪ P 2 ∪ P 3
  let U : Finset (Fin (4 * m)) := Finset.univ \ (P 0 ∪ P 1 ∪ P 2 ∪ P 3)
  have hU_sub_H : U ⊆ H 0 ∪ H 1 ∪ H 2 := by
    intro v hv
    have hvnot : v ∉ P 0 ∪ P 1 ∪ P 2 ∪ P 3 := (Finset.mem_sdiff.mp hv).2
    rcases hcov v with ⟨j, hj⟩ | ⟨i, hi⟩
    · exfalso; fin_cases j <;> simp at hvnot <;> tauto
    · fin_cases i
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ hi)
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ hi)
      · exact Finset.mem_union_right _ hi
  have hU_card : U.card ≤ 3 := by
    have h1 := (Finset.card_le_card hU_sub_H).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
    have := hHcard 0; have := hHcard 1; have := hHcard 2
    omega
  have hU_disj : ∀ j, Disjoint U (P j) := by
    intro j
    rw [Finset.disjoint_left]
    intro v hvU hvP
    have hvnot := (Finset.mem_sdiff.mp hvU).2
    fin_cases j <;> simp at hvnot <;> tauto
  have hsum_all : (P 0).card + (P 1).card + (P 2).card + (P 3).card + U.card = 4 * m := by
    have hP01 : Disjoint (P 0) (P 1) := hdisjP (by decide)
    have hP012 : Disjoint (P 0 ∪ P 1) (P 2) :=
      Finset.disjoint_union_left.mpr ⟨hdisjP (by decide), hdisjP (by decide)⟩
    have hP0123 : Disjoint (P 0 ∪ P 1 ∪ P 2) (P 3) :=
      Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr
        ⟨hdisjP (by decide), hdisjP (by decide)⟩, hdisjP (by decide)⟩
    have hcardU : U.card + (P 0 ∪ P 1 ∪ P 2 ∪ P 3).card = 4 * m := by
      have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (P 0 ∪ P 1 ∪ P 2 ∪ P 3))
      simpa [U] using this
    rw [Finset.card_union_of_disjoint hP0123, Finset.card_union_of_disjoint hP012,
      Finset.card_union_of_disjoint hP01] at hcardU
    omega
  -- Choose j₀ maximizing (P j).card
  obtain ⟨j₀, _, hj₀_max⟩ := Finset.exists_max_image Finset.univ (fun j : Fin 4 => (P j).card)
    ⟨0, Finset.mem_univ 0⟩
  have hPj₀_ge : m ≤ (P j₀).card := by
    have h0 := hj₀_max 0 (Finset.mem_univ _)
    have h1 := hj₀_max 1 (Finset.mem_univ _)
    have h2 := hj₀_max 2 (Finset.mem_univ _)
    have h3 := hj₀_max 3 (Finset.mem_univ _)
    omega
  -- Partner block of j₀ in each colour i
  let partner : Fin 4 → Fin 3 → Fin 4 := fun j i =>
    match j, i with
    | 0, 0 => 1 | 0, 1 => 3 | 0, 2 => 2
    | 1, 0 => 0 | 1, 1 => 2 | 1, 2 => 3
    | 2, 0 => 3 | 2, 1 => 1 | 2, 2 => 0
    | 3, 0 => 2 | 3, 1 => 0 | 3, 2 => 1
  have hpart_ne : ∀ i : Fin 3, partner j₀ i ≠ j₀ := by
    intro i; fin_cases j₀ <;> fin_cases i <;> decide
  have hpart_col0 : ∀ i : Fin 3, col j₀ (partner j₀ i) = i := by
    intro i; fin_cases j₀ <;> fin_cases i <;> decide
  have hpart_col1 : ∀ i : Fin 3, col (partner j₀ i) j₀ = i := by
    intro i; fin_cases j₀ <;> fin_cases i <;> decide
  have hsum_part : (P j₀).card + (P (partner j₀ 0)).card + (P (partner j₀ 1)).card +
      (P (partner j₀ 2)).card + U.card = 4 * m := by
    have hj4 : j₀ = 0 ∨ j₀ = 1 ∨ j₀ = 2 ∨ j₀ = 3 := by omega
    rcases hj4 with rfl | rfl | rfl | rfl <;> dsimp only [partner] <;> omega
  -- Assign each u ∈ U a majority colour into B j₀
  have hmaj : ∀ u ∈ U, ∃ i : Fin 3, 32 * d ≤ ((B j₀).filter ((c i).Adj u)).card := by
    intro u hu
    have hu_notB : u ∉ B j₀ := fun h => Finset.disjoint_left.mp (hU_disj j₀) hu ((hBP j₀).1 h)
    have hcovB : B j₀ ⊆ (B j₀).filter ((c 0).Adj u) ∪ (B j₀).filter ((c 1).Adj u) ∪
        (B j₀).filter ((c 2).Adj u) := by
      intro v hv
      have hne : u ≠ v := fun h => hu_notB (h ▸ hv)
      have hedge : (⊤ : SimpleGraph (Fin (4 * m))).Adj u v := hne
      rw [hc.1, SimpleGraph.iSup_adj] at hedge
      obtain ⟨i, hi⟩ := hedge
      fin_cases i
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hv, hi⟩))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hv, hi⟩))
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hv, hi⟩)
    have hsum := (Finset.card_le_card hcovB).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
    have hBj₀ := (hBP j₀).2
    by_contra hall
    push Not at hall
    have := hall 0; have := hall 1; have := hall 2
    omega
  let colOf : Fin (4 * m) → Fin 3 := fun u =>
    if hu : u ∈ U then Classical.choose (hmaj u hu) else 0
  have hcolOf_deg : ∀ u ∈ U, 32 ≤ ((B j₀).filter ((c (colOf u)).Adj u)).card := by
    intro u hu
    have hspec := Classical.choose_spec (hmaj u hu)
    have h32 : 32 ≤ 32 * d := by omega
    exact h32.trans (by simpa [colOf, dif_pos hu] using hspec)
  let Ui : Fin 3 → Finset (Fin (4 * m)) := fun i => U.filter (fun u => colOf u = i)
  have hUi_sum : (Ui 0).card + (Ui 1).card + (Ui 2).card = U.card := by
    have h01 : Disjoint (Ui 0) (Ui 1) := by
      rw [Finset.disjoint_left]; intro u h0 h1
      have e0 := (Finset.mem_filter.mp h0).2; have e1 := (Finset.mem_filter.mp h1).2
      rw [e0] at e1; exact absurd e1 (by decide)
    have h012 : Disjoint (Ui 0 ∪ Ui 1) (Ui 2) := by
      rw [Finset.disjoint_left]; intro u h01' h2
      have e2 := (Finset.mem_filter.mp h2).2
      rcases Finset.mem_union.mp h01' with h0 | h1
      · have e0 := (Finset.mem_filter.mp h0).2; rw [e0] at e2; exact absurd e2 (by decide)
      · have e1 := (Finset.mem_filter.mp h1).2; rw [e1] at e2; exact absurd e2 (by decide)
    have heq : Ui 0 ∪ Ui 1 ∪ Ui 2 = U := by
      ext u; simp only [Ui, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
      · intro hu
        have hc3 : colOf u = 0 ∨ colOf u = 1 ∨ colOf u = 2 := by
          generalize colOf u = i; fin_cases i <;> simp
        rcases hc3 with h | h | h
        · exact Or.inl (Or.inl ⟨hu, h⟩)
        · exact Or.inl (Or.inr ⟨hu, h⟩)
        · exact Or.inr ⟨hu, h⟩
    rw [← heq, Finset.card_union_of_disjoint h012, Finset.card_union_of_disjoint h01]
  -- Pick 2 distinct neighbours in B j₀ for every u ∈ U
  obtain ⟨lx, rx, hlxrx, hlxrx_disj⟩ :=
    Erdos556H2Proof.pick_hub_neighbors c (B j₀) U colOf hU_card hcolOf_deg
  -- Split on whether some colour reaches size m with its assigned hubs
  by_cases hreach : ∃ i : Fin 3, m ≤ (P (partner j₀ i)).card + (Ui i).card
  · obtain ⟨i, hi_reach⟩ := hreach
    let k := partner j₀ i
    have hkj₀ : k ≠ j₀ := hpart_ne i
    have hcol0 : col j₀ k = i := hpart_col0 i
    have hcol1 : col k j₀ = i := hpart_col1 i
    by_cases hPk_big : m ≤ (P k).card
    · -- Subcase 1a: |P k| ≥ m, no hubs or matching needed
      obtain ⟨Y, hYP, hYc, hYdiff⟩ :=
        Erdos556H2Proof.pick_subset_prefer (B k) (P k) (hBP k).1 m hPk_big
      refine ⟨i, Erdos556H2Proof.build_cycle_from_pair m d (c i) (B j₀) (P j₀) (B k) (P k) Y
        hm hd h100 (hdisjP hkj₀.symm) (hBP j₀).1 (hBP j₀).2 (hBP k).1 (hBP k).2
        (by simpa [hcol0] using hBmiss j₀ k hkj₀.symm)
        (by simpa [hcol0] using hPmiss j₀ k hkj₀.symm)
        (by simpa [hcol1] using hBmiss k j₀ hkj₀)
        (by simpa [hcol1] using hPmiss k j₀ hkj₀)
        0 0 (by omega) (by omega) (by omega) hYP (by omega) (by omega)
        (hYdiff.trans (by have := (hBP k).2; omega)) (by omega)
        ∅ (by simp) (by simp) (by simp) lx rx (by simp) (by simp)
        (fun r => Fin.elim0 r) (fun r => Fin.elim0 r) (fun p => Fin.elim0 p.1) (fun r => Fin.elim0 r)⟩
    · -- Subcase 1b: |P k| < m ≤ |P k| + |Ui i|, use h = m - |P k| hubs and no matching
      let h_cnt := m - (P k).card
      have hh_le_Ui : h_cnt ≤ (Ui i).card := by dsimp only [h_cnt, k]; omega
      have hh_le3 : h_cnt ≤ 3 := by
        have : (Ui i).card ≤ U.card := Finset.card_filter_le _ _
        omega
      obtain ⟨hubU, hhubSub, hhubCard⟩ := Finset.exists_subset_card_eq hh_le_Ui
      have hhub_in_U : hubU ⊆ U := hhubSub.trans (Finset.filter_subset _ _)
      have hhub_col : ∀ u ∈ hubU, colOf u = i := fun u hu => (Finset.mem_filter.mp (hhubSub hu)).2
      refine ⟨i, Erdos556H2Proof.build_cycle_from_pair m d (c i) (B j₀) (P j₀) (B k) (P k) (P k)
        hm hd h100 (hdisjP hkj₀.symm) (hBP j₀).1 (hBP j₀).2 (hBP k).1 (hBP k).2
        (by simpa [hcol0] using hBmiss j₀ k hkj₀.symm)
        (by simpa [hcol0] using hPmiss j₀ k hkj₀.symm)
        (by simpa [hcol1] using hBmiss k j₀ hkj₀)
        (by simpa [hcol1] using hPmiss k j₀ hkj₀)
        h_cnt 0 hh_le3 (by omega) (by omega) Subset.rfl (by dsimp only [h_cnt]; omega)
        (by have := (hBP k).2; have := Finset.card_le_card (hBP k).1; omega)
        (by have := Finset.card_sdiff_add_card_eq_card (hBP k).1; have := (hBP k).2; omega)
        (by omega) hubU hhubCard
        (Disjoint.mono_left hhub_in_U (hU_disj j₀))
        (Disjoint.mono_left hhub_in_U (hU_disj k))
        lx rx ?_ ?_
        (fun r => Fin.elim0 r) (fun r => Fin.elim0 r) (fun p => Fin.elim0 p.1) (fun r => Fin.elim0 r)⟩
      · intro u hu
        have h := hlxrx u (hhub_in_U hu)
        rw [hhub_col u hu] at h
        exact ⟨h.1, h.2.1, h.2.2.1.symm, h.2.2.2.1, h.2.2.2.2⟩
      · intro u hu v hv huv
        exact hlxrx_disj u (hhub_in_U hu) v (hhub_in_U hv) huv
  · -- Case 2: ∀ i, |P (partner j₀ i)| + |Ui i| < m
    push Not at hreach
    let t : Fin 3 → ℕ := fun i => m - ((P (partner j₀ i)).card + (Ui i).card)
    have ht_le : ∀ i : Fin 3, t i ≤ 4 * d := by
      intro i
      dsimp only [t]
      have hBk := (hBP (partner j₀ i)).2
      have hsub := Finset.card_le_card (hBP (partner j₀ i)).1
      omega
    have hP₀_eq : (P j₀).card = m + t 0 + t 1 + t 2 := by
      dsimp only [t]
      have h0 := hreach 0; have h1 := hreach 1; have h2 := hreach 2
      omega
    -- Reserve the ≤ 6 hub neighbours in B j₀, find matching in B j₀ \ R_all
    let R_all : Finset (Fin (4 * m)) := U.image lx ∪ U.image rx
    have hR_all_card : R_all.card ≤ 6 := by
      dsimp only [R_all]
      have h1 := Finset.card_union_le (U.image lx) (U.image rx)
      have h2 := Finset.card_image_le (f := lx) (s := U)
      have h3 := Finset.card_image_le (f := rx) (s := U)
      omega
    let S : Finset (Fin (4 * m)) := B j₀ \ R_all
    have hS_card : 2 * (2 * t 0 + 2 * t 1 + 2 * t 2) + 2 ≤ S.card := by
      dsimp only [S]
      have hB := (hBP j₀).2
      have hsd := Finset.card_le_card_sdiff_add_card (s := B j₀) (t := R_all)
      have := ht_le 0; have := ht_le 1; have := ht_le 2
      omega
    obtain ⟨i, mat, hmat_mem, hmat_inj⟩ :=
      Erdos556H2Proof.exists_matching_in_three_colouring c hc S (fun i => 2 * t i) hS_card
    let k := partner j₀ i
    have hkj₀ : k ≠ j₀ := hpart_ne i
    have hcol0 : col j₀ k = i := hpart_col0 i
    have hcol1 : col k j₀ = i := hpart_col1 i
    have hUi_le3 : (Ui i).card ≤ 3 := (Finset.card_filter_le _ _).trans hU_card
    have hUi_sub : Ui i ⊆ U := Finset.filter_subset _ _
    have hP₀_big : m + t i ≤ (P j₀).card := by
      have hi3 : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases hi3 with rfl | rfl | rfl <;> omega
    have hPk_card : (P k).card = m - t i - (Ui i).card := by
      have := hreach i
      dsimp only [k, t]
      omega
    refine ⟨i, Erdos556H2Proof.build_cycle_from_pair m d (c i) (B j₀) (P j₀) (B k) (P k) (P k)
      hm hd h100 (hdisjP hkj₀.symm) (hBP j₀).1 (hBP j₀).2 (hBP k).1 (hBP k).2
      (by simpa [hcol0] using hBmiss j₀ k hkj₀.symm)
      (by simpa [hcol0] using hPmiss j₀ k hkj₀.symm)
      (by simpa [hcol1] using hBmiss k j₀ hkj₀)
      (by simpa [hcol1] using hPmiss k j₀ hkj₀)
      (Ui i).card (t i) hUi_le3 (ht_le i) hP₀_big Subset.rfl hPk_card
      ((hBP k).2.trans (Finset.card_le_card (hBP k).1))
      (by have := Finset.card_sdiff_add_card_eq_card (hBP k).1; have := (hBP k).2; have := hreach i; omega)
      (fun _ => (hBP k).1)
      (Ui i) rfl
      (Disjoint.mono_left hUi_sub (hU_disj j₀))
      (Disjoint.mono_left hUi_sub (hU_disj k))
      lx rx ?_ ?_ mat ?_ hmat_inj ?_⟩
    · intro u hu
      have h := hlxrx u (hUi_sub hu)
      have hc' : colOf u = i := (Finset.mem_filter.mp hu).2
      rw [hc'] at h
      exact ⟨h.1, h.2.1, h.2.2.1.symm, h.2.2.2.1, h.2.2.2.2⟩
    · intro u hu v hv huv
      exact hlxrx_disj u (hUi_sub hu) v (hUi_sub hv) huv
    · intro r
      have hm' := hmat_mem r
      exact ⟨(Finset.mem_sdiff.mp hm'.1).1, (Finset.mem_sdiff.mp hm'.2.1).1, hm'.2.2⟩
    · intro r u hu
      have huU : u ∈ U := hUi_sub hu
      have h1not : (mat r).1 ∉ R_all := (Finset.mem_sdiff.mp (hmat_mem r).1).2
      have h2not : (mat r).2 ∉ R_all := (Finset.mem_sdiff.mp (hmat_mem r).2.1).2
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro h; exact h1not (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨u, huU, h.symm⟩))
      · intro h; exact h1not (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨u, huU, h.symm⟩))
      · intro h; exact h2not (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨u, huU, h.symm⟩))
      · intro h; exact h2not (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨u, huU, h.symm⟩))
