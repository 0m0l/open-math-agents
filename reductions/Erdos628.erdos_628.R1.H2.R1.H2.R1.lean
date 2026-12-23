import OMAReductions.R_Erdos628_erdos_628_R1_H2_R1
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic

-- Reduction Erdos628.erdos_628.R1.H2.R1.H2.R1 of step Erdos628.erdos_628.R1.H2.R1.H2
-- Credit: @nixhound

namespace OMA.Erdos628TriangleFree
open SimpleGraph Finset
open scoped Classical

/-- Merge a color class of the complement into a coloring of S when each member
of that class misses an S-color among its neighbors. -/
theorem recolor_missing {V : Type*} (G : SimpleGraph V) (S : Set V) {a m : ℕ}
    (C : (G.induce S).Coloring (Fin a)) (D : (G.induce Sᶜ).Coloring (Fin m)) (j : Fin m)
    (miss : ∀ v : (Sᶜ : Set V), D v = j → ∃ i : Fin a, ∀ u : S, G.Adj v.val u.val → C u ≠ i) :
    G.Colorable (a + (m - 1)) := by
  classical
  let rest := {i : Fin m // i ≠ j}
  let choice (v : (Sᶜ : Set V)) (hv : D v = j) := (miss v hv).choose
  let paint (x : V) : Fin a ⊕ rest :=
    if hx : x ∈ S then Sum.inl (C ⟨x, hx⟩) else
      let v : (Sᶜ : Set V) := ⟨x, hx⟩
      if hv : D v = j then Sum.inl (choice v hv) else Sum.inr ⟨D v, hv⟩
  have cross (u v : V) (hu : u ∈ S) (hv : v ∉ S) (hadj : G.Adj u v)
      (heq : paint u = paint v) : False := by
    let z : (Sᶜ : Set V) := ⟨v, hv⟩
    by_cases hz : D z = j
    · have hEq : C ⟨u, hu⟩ = choice z hz := by simpa [paint, hu, hv, z, hz] using heq
      exact (miss z hz).choose_spec ⟨u,hu⟩ hadj.symm hEq
    · simp [paint, hu, hv, z, hz] at heq
  let coloring : G.Coloring (Fin a ⊕ rest) := Coloring.mk paint (by
    intro u v hadj heq
    by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
    · have hEq : C ⟨u, hu⟩ = C ⟨v, hv⟩ := by simpa [paint, hu, hv] using heq
      exact C.valid (v := ⟨u, hu⟩) (w := ⟨v, hv⟩) hadj hEq
    · exact cross u v hu hv hadj heq
    · exact cross v u hv hu hadj.symm heq.symm
    · let x : (Sᶜ : Set V) := ⟨u, hu⟩
      let y : (Sᶜ : Set V) := ⟨v, hv⟩
      have hne := D.valid (v := x) (w := y) hadj
      by_cases hx : D x = j <;> by_cases hy : D y = j
      · exact hne (hx.trans hy.symm)
      · simp [paint, hu, hv, x, y, hx, hy] at heq
      · simp [paint, hu, hv, x, y, hx, hy] at heq
      · have pu : paint u = Sum.inr (⟨D x, hx⟩ : rest) := by simp [paint, hu, x, hx]
        have pv : paint v = Sum.inr (⟨D y, hy⟩ : rest) := by simp [paint, hv, y, hy]
        rw [pu, pv] at heq
        exact hne (congrArg Subtype.val (Sum.inr.inj heq)))
  simpa [rest] using coloring.colorable

/-- S suffices for the split if it is a-chromatic and admits an a-coloring
such that every vertex outside S misses a color among its neighbors in S. -/
theorem split_of_missing {V : Type*} (G : SimpleGraph V) {S : Set V} {a b k : ℕ}
    (hG : G.chromaticNumber = (k : ℕ∞)) (hb : 2 ≤ b) (hs : a + b = k + 1)
    (hS : (a : ℕ∞) ≤ (G.induce S).chromaticNumber) (C : (G.induce S).Coloring (Fin a))
    (miss : ∀ v : (Sᶜ : Set V), ∃ i : Fin a, ∀ u : S, G.Adj v.val u.val → C u ≠ i) :
    ∃ T : Set V, (a : ℕ∞) ≤ (G.induce T).chromaticNumber ∧ (b : ℕ∞) ≤ (G.induce Tᶜ).chromaticNumber := by
  refine ⟨S, hS, ?_⟩
  by_contra! h
  have hD : (G.induce Sᶜ).Colorable (b - 1) := by
    apply chromaticNumber_le_iff_colorable.mp
    apply ENat.lt_natCast_add_one_iff.mp
    have eq : ((b - 1 : ℕ) : ℕ∞) + 1 = (b : ℕ∞) := by
      exact_mod_cast (show b - 1 + 1 = b by omega)
    rwa [eq]
  let j : Fin (b - 1) := ⟨0, by omega⟩
  have hlow := (recolor_missing G S C hD.some j (fun v _ => miss v)).chromaticNumber_le
  rw [hG, ENat.natCast_le_natCast] at hlow
  omega

/-- If every outside vertex has fewer than a neighbors in the chosen a-chromatic
subgraph then there is a Tihany partition. -/
theorem split_of_small_neighborhoods {V : Type*} [Fintype V] (G : SimpleGraph V)
    {S : Set V} {a b k : ℕ} (hG : G.chromaticNumber = (k : ℕ∞)) (hb : 2 ≤ b)
    (hs : a + b = k + 1) (hS : (a : ℕ∞) ≤ (G.induce S).chromaticNumber)
    (C : (G.induce S).Coloring (Fin a))
    (few : ∀ v : (Sᶜ : Set V), Nat.card {u : S // G.Adj v.val u.val} < a) :
    ∃ T : Set V, (a : ℕ∞) ≤ (G.induce T).chromaticNumber ∧ (b : ℕ∞) ≤ (G.induce Tᶜ).chromaticNumber := by
  classical
  apply split_of_missing G hG hb hs hS C
  intro v
  let color : {u : S // G.Adj v.val u.val} → Fin a := fun u => C u.val
  have hn : ¬ Function.Surjective color := by
    intro onto
    have bound := Fintype.card_le_of_surjective color onto
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card] at bound
    exact (few v).not_ge bound
  unfold Function.Surjective at hn
  push Not at hn
  obtain ⟨i, hi⟩ := hn
  exact ⟨i, fun u hu => hi ⟨u, hu⟩⟩


-- The three shortest odd cycle helpers are taken from @iskamag’s merged
-- reduction Erdos128.erdos_128.R2, under the repository license.
lemma not_adj_of_cliqueFree_three {V : Type} {G : SimpleGraph V}
    (hTF : G.CliqueFree 3) {a b c : V} (hab : G.Adj a b) (hbc : G.Adj b c) (hac : G.Adj a c) :
    False := by
  classical
  have hne_ab : a ≠ b := G.ne_of_adj hab
  have hne_bc : b ≠ c := G.ne_of_adj hbc
  have hne_ac : a ≠ c := G.ne_of_adj hac
  apply hTF {a, b, c}
  refine ⟨?_, ?_⟩
  · intro x hx y hy hxy
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    all_goals first | exact (hxy rfl).elim | exact hab | exact hab.symm | exact hbc | exact hbc.symm | exact hac | exact hac.symm
  · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hne_bc]
    · simp [hne_ab, hne_ac]

lemma exists_shortest_odd_walk_of_nonbip {V : Type} [Fintype V] (G : SimpleGraph V)
    (hTF : G.CliqueFree 3) (hnot2col : ¬ G.Colorable 2) :
    ∃ L : ℕ, Odd L ∧ 5 ≤ L ∧
      (∀ L' < L, Odd L' → ¬ ∃ g : ℕ → V, g L' = g 0 ∧ ∀ i < L', G.Adj (g i) (g (i + 1))) ∧
      ∃ f : ℕ → V, f L = f 0 ∧ (∀ i < L, G.Adj (f i) (f (i + 1))) ∧
        (∀ i j, i < j → j < L → f i ≠ f j) ∧
        (∀ i j, i + 2 ≤ j → j < L → j - i ≤ L - 2 → ¬ G.Adj (f i) (f j)) := by
  classical
  have hex_odd : ∃ L : ℕ, Odd L ∧ ∃ f : ℕ → V, f L = f 0 ∧ ∀ i < L, G.Adj (f i) (f (i + 1)) := by
    rw [SimpleGraph.two_colorable_iff_forall_loop_even] at hnot2col
    push Not at hnot2col
    obtain ⟨u, w, hneven⟩ := hnot2col
    refine ⟨w.length, Nat.not_even_iff_odd.mp hneven, fun i => w.getVert i, ?_, ?_⟩
    · simp
    · intro i hi
      exact w.adj_getVert_succ hi
  set L := Nat.find hex_odd with hL_def
  have hL_spec : Odd L ∧ ∃ f : ℕ → V, f L = f 0 ∧ ∀ i < L, G.Adj (f i) (f (i + 1)) :=
    Nat.find_spec hex_odd
  have hL_min : ∀ L' < L, Odd L' → ¬ ∃ g : ℕ → V, g L' = g 0 ∧ ∀ i < L', G.Adj (g i) (g (i + 1)) :=
    fun L' hlt hodd => fun h => Nat.find_min hex_odd hlt ⟨hodd, h⟩
  obtain ⟨hL_odd, f, hf_loop, hf_adj⟩ := hL_spec
  have hL5 : 5 ≤ L := by
    obtain ⟨k, hk⟩ := hL_odd
    have hk0 : k ≠ 0 := by
      rintro rfl
      have h01 := hf_adj 0 (by omega)
      rw [show (0 + 1 : ℕ) = L by omega, hf_loop] at h01
      exact G.loopless.irrefl _ h01
    have hk1 : k ≠ 1 := by
      rintro rfl
      have h01 := hf_adj 0 (by omega)
      have h12 := hf_adj 1 (by omega)
      have h23 := hf_adj 2 (by omega)
      rw [show (2 + 1 : ℕ) = L by omega, hf_loop] at h23
      exact not_adj_of_cliqueFree_three hTF h01 h12 h23.symm
    omega
  have hf_inj : ∀ i j, i < j → j < L → f i ≠ f j := by
    intro i j hij hjL heq
    by_cases hodd1 : Odd (j - i)
    · apply hL_min (j - i) (by omega) hodd1
      refine ⟨fun t => f (i + t), ?_, ?_⟩
      · dsimp only; rw [show i + (j - i) = j by omega, add_zero, heq.symm]
      · intro t ht
        dsimp only
        rw [show i + (t + 1) = (i + t) + 1 by omega]
        exact hf_adj (i + t) (by omega)
    · have hodd2 : Odd (L - (j - i)) := by
        obtain ⟨a, ha⟩ := hL_odd
        obtain ⟨b, hb⟩ := Nat.not_odd_iff_even.mp hodd1
        exact ⟨a - b, by omega⟩
      apply hL_min (L - (j - i)) (by omega) hodd2
      refine ⟨fun t => if t ≤ L - j then f (j + t) else f (t - (L - j)), ?_, ?_⟩
      · dsimp only
        by_cases hi0 : i = 0
        · subst hi0
          rw [if_pos (by omega), if_pos (by omega), show j + (L - (j - 0)) = L by omega, add_zero, hf_loop, heq]
        · rw [if_neg (by omega), if_pos (by omega), show L - (j - i) - (L - j) = i by omega, add_zero, heq]
      · intro t ht
        dsimp only
        by_cases ht1 : t + 1 ≤ L - j
        · rw [if_pos (by omega), if_pos ht1, show j + (t + 1) = (j + t) + 1 by omega]
          exact hf_adj (j + t) (by omega)
        · by_cases ht0 : t ≤ L - j
          · have hteq : t = L - j := by omega
            subst hteq
            rw [if_pos (le_refl _), if_neg (by omega), show j + (L - j) = L by omega, hf_loop,
              show L - j + 1 - (L - j) = 1 by omega]
            exact hf_adj 0 (by omega)
          · rw [if_neg ht0, if_neg ht1, show t + 1 - (L - j) = (t - (L - j)) + 1 by omega]
            exact hf_adj (t - (L - j)) (by omega)
  have hf_nochord : ∀ i j, i + 2 ≤ j → j < L → j - i ≤ L - 2 → ¬ G.Adj (f i) (f j) := by
    intro i j hij hjL hgap hadj
    by_cases heven1 : Even (j - i)
    · have hodd1 : Odd (j - i + 1) := by obtain ⟨b, hb⟩ := heven1; exact ⟨b, by omega⟩
      apply hL_min (j - i + 1) (by omega) hodd1
      refine ⟨fun t => if t ≤ j - i then f (i + t) else f i, ?_, ?_⟩
      · dsimp only
        rw [if_neg (by omega), if_pos (by omega), add_zero]
      · intro t ht
        dsimp only
        by_cases ht1 : t + 1 ≤ j - i
        · rw [if_pos (by omega), if_pos ht1, show i + (t + 1) = (i + t) + 1 by omega]
          exact hf_adj (i + t) (by omega)
        · have hteq : t = j - i := by omega
          subst hteq
          rw [if_pos (le_refl _), if_neg (by omega), show i + (j - i) = j by omega]
          exact hadj.symm
    · have heven2 : Even (L - (j - i)) := by
        obtain ⟨a, ha⟩ := hL_odd
        obtain ⟨b, hb⟩ := Nat.not_even_iff_odd.mp heven1
        exact ⟨a - b, by omega⟩
      have hodd2 : Odd (L - (j - i) + 1) := by obtain ⟨b, hb⟩ := heven2; exact ⟨b, by omega⟩
      apply hL_min (L - (j - i) + 1) (by omega) hodd2
      refine ⟨fun t => if t ≤ L - j then f (j + t) else if t ≤ L - (j - i) then f (t - (L - j)) else f j, ?_, ?_⟩
      · dsimp only
        rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), add_zero]
      · intro t ht
        dsimp only
        by_cases ht1 : t + 1 ≤ L - j
        · rw [if_pos (by omega), if_pos ht1, show j + (t + 1) = (j + t) + 1 by omega]
          exact hf_adj (j + t) (by omega)
        · by_cases ht0 : t ≤ L - j
          · have hteq : t = L - j := by omega
            subst hteq
            by_cases hi0 : i = 0
            · subst hi0
              rw [if_pos (le_refl _), if_neg (by omega), if_neg (by omega),
                show j + (L - j) = L by omega, hf_loop]
              exact hadj
            · rw [if_pos (le_refl _), if_neg (by omega), if_pos (by omega),
                show j + (L - j) = L by omega, hf_loop, show L - j + 1 - (L - j) = 1 by omega]
              exact hf_adj 0 (by omega)
          · by_cases ht2 : t + 1 ≤ L - (j - i)
            · rw [if_neg ht0, if_pos (by omega), if_neg ht1, if_pos ht2,
                show t + 1 - (L - j) = (t - (L - j)) + 1 by omega]
              exact hf_adj (t - (L - j)) (by omega)
            · have hteq : t = L - (j - i) := by omega
              subst hteq
              rw [if_neg ht0, if_pos (le_refl _), if_neg ht1, if_neg (by omega),
                show L - (j - i) - (L - j) = i by omega]
              exact hadj
  exact ⟨L, hL_odd, hL5, hL_min, f, hf_loop, hf_adj, hf_inj, hf_nochord⟩

lemma shortest_odd_walk_deg_le_two {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hTF : G.CliqueFree 3) {L : ℕ} (hL_odd : Odd L) (hL5 : 5 ≤ L)
    (hL_min : ∀ L' < L, Odd L' → ¬ ∃ g : ℕ → V, g L' = g 0 ∧ ∀ i < L', G.Adj (g i) (g (i + 1)))
    {f : ℕ → V} (hf_loop : f L = f 0) (hf_adj : ∀ i < L, G.Adj (f i) (f (i + 1)))
    (w : V) :
    #((Finset.range L).filter (fun i => G.Adj w (f i))) ≤ 2 := by
  by_contra hgt
  have hge3 : 3 ≤ #((Finset.range L).filter (fun i => G.Adj w (f i))) := by omega
  obtain ⟨T, hTsub, hT3⟩ := Finset.exists_subset_card_eq hge3
  obtain ⟨a0, b0, c0, hab0, hac0, hbc0, rfl⟩ := Finset.card_eq_three.mp hT3
  -- Sort {a0, b0, c0} into i < j < k < L
  have hsort : ∃ i j k : ℕ, i < j ∧ j < k ∧ k < L ∧ G.Adj w (f i) ∧ G.Adj w (f j) ∧ G.Adj w (f k) := by
    have ha := Finset.mem_filter.mp (hTsub (by simp : a0 ∈ ({a0, b0, c0} : Finset ℕ)))
    have hb := Finset.mem_filter.mp (hTsub (by simp : b0 ∈ ({a0, b0, c0} : Finset ℕ)))
    have hc := Finset.mem_filter.mp (hTsub (by simp : c0 ∈ ({a0, b0, c0} : Finset ℕ)))
    have haL := Finset.mem_range.mp ha.1
    have hbL := Finset.mem_range.mp hb.1
    have hcL := Finset.mem_range.mp hc.1
    rcases lt_or_gt_of_ne hab0 with hab | hba <;>
    rcases lt_or_gt_of_ne hbc0 with hbc | hcb <;>
    rcases lt_or_gt_of_ne hac0 with hac | hca
    · exact ⟨a0, b0, c0, hab, hbc, hcL, ha.2, hb.2, hc.2⟩
    · omega
    · exact ⟨a0, c0, b0, hac, hcb, hbL, ha.2, hc.2, hb.2⟩
    · exact ⟨c0, a0, b0, hca, hab, hbL, hc.2, ha.2, hb.2⟩
    · exact ⟨b0, a0, c0, hba, hac, hcL, hb.2, ha.2, hc.2⟩
    · exact ⟨b0, c0, a0, hbc, hca, haL, hb.2, hc.2, ha.2⟩
    · omega
    · exact ⟨c0, b0, a0, hcb, hba, haL, hc.2, hb.2, ha.2⟩
  obtain ⟨i, j, k, hij, hjk, hkL, hwi, hwj, hwk⟩ := hsort
  -- No two of i, j, k can be adjacent on the cycle (triangle-free)
  have hd1 : 2 ≤ j - i := by
    by_contra h1
    have hj_eq : j = i + 1 := by omega
    rw [hj_eq] at hwj
    exact not_adj_of_cliqueFree_three hTF hwi (hf_adj i (by omega)) hwj
  have hd2 : 2 ≤ k - j := by
    by_contra h2
    have hk_eq : k = j + 1 := by omega
    rw [hk_eq] at hwk
    exact not_adj_of_cliqueFree_three hTF hwj (hf_adj j (by omega)) hwk
  have hd3 : 2 ≤ L - (k - i) := by
    by_contra h3
    have hki : k = L - 1 ∧ i = 0 := by omega
    have hk_adj : G.Adj (f k) (f 0) := by
      have := hf_adj k (by omega)
      rwa [show k + 1 = L by omega, hf_loop] at this
    rw [hki.2] at hwi
    exact not_adj_of_cliqueFree_three hTF hwk hk_adj hwi
  -- Helper: an odd arc from p to q (with p < q < L, q - p + 2 < L) gives a shorter odd closed walk via w
  have harc_short : ∀ p q : ℕ, p < q → q < L → Odd (q - p) → q - p + 2 < L →
      G.Adj w (f p) → G.Adj w (f q) → False := by
    intro p q hpq hqL hodd hshort hwp hwq
    have hodd2 : Odd (q - p + 2) := by obtain ⟨t, ht⟩ := hodd; exact ⟨t + 1, by omega⟩
    apply hL_min (q - p + 2) hshort hodd2
    refine ⟨fun t => if t = 0 then w else if t ≤ q - p + 1 then f (p + (t - 1)) else w, ?_, ?_⟩
    · dsimp only
      rw [if_neg (by omega), if_neg (by omega), if_pos rfl]
    · intro t ht
      dsimp only
      by_cases ht0 : t = 0
      · subst ht0
        rw [if_pos rfl, if_neg (by omega), if_pos (by omega)]
        simpa using hwp
      · by_cases ht1 : t + 1 ≤ q - p + 1
        · rw [if_neg ht0, if_pos (by omega), if_neg (by omega), if_pos ht1,
            show p + (t + 1 - 1) = (p + (t - 1)) + 1 by omega]
          exact hf_adj (p + (t - 1)) (by omega)
        · have hteq : t = q - p + 1 := by omega
          subst hteq
          rw [if_neg ht0, if_pos (le_refl _), if_neg (by omega), if_neg (by omega),
            show p + (q - p + 1 - 1) = q by omega]
          exact hwq.symm
  -- Since (j - i) + (k - j) + (L - (k - i)) = L is odd, at least one of the three arcs is odd!
  by_cases ho1 : Odd (j - i)
  · exact harc_short i j hij (by omega) ho1 (by omega) hwi hwj
  · by_cases ho2 : Odd (k - j)
    · exact harc_short j k hjk hkL ho2 (by omega) hwj hwk
    · -- Third arc L - (k - i) must be odd, length d3 + 2 <= L - 2 < L
      have ho3 : Odd (L - (k - i) + 2) := by
        obtain ⟨a, ha⟩ := hL_odd
        obtain ⟨b, hb⟩ := Nat.not_odd_iff_even.mp ho1
        obtain ⟨c, hc⟩ := Nat.not_odd_iff_even.mp ho2
        exact ⟨a - b - c + 1, by omega⟩
      apply hL_min (L - (k - i) + 2) (by omega) ho3
      refine ⟨fun t =>
        if t = 0 then w
        else if t ≤ L - k + 1 then f (k + (t - 1))
        else if t ≤ L - (k - i) + 1 then f (t - (L - k + 1))
        else w, ?_, ?_⟩
      · dsimp only
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]
      · intro t ht
        dsimp only
        by_cases ht0 : t = 0
        · subst ht0
          rw [if_pos rfl, if_neg (by omega), if_pos (by omega)]
          simpa using hwk
        · by_cases ht1 : t + 1 ≤ L - k + 1
          · rw [if_neg ht0, if_pos (by omega), if_neg (by omega), if_pos ht1,
              show k + (t + 1 - 1) = (k + (t - 1)) + 1 by omega]
            exact hf_adj (k + (t - 1)) (by omega)
          · by_cases ht2 : t ≤ L - k + 1
            · have hteq : t = L - k + 1 := by omega
              subst hteq
              by_cases hi0 : i = 0
              · subst hi0
                rw [if_neg ht0, if_pos (le_refl _), if_neg (by omega), if_neg (by omega),
                  if_neg (by omega), show k + (L - k + 1 - 1) = L by omega, hf_loop]
                exact hwi.symm
              · rw [if_neg ht0, if_pos (le_refl _), if_neg (by omega), if_neg (by omega),
                  if_pos (by omega), show k + (L - k + 1 - 1) = L by omega, hf_loop,
                  show L - k + 1 + 1 - (L - k + 1) = 1 by omega]
                exact hf_adj 0 (by omega)
            · by_cases ht3 : t + 1 ≤ L - (k - i) + 1
              · rw [if_neg ht0, if_neg ht2, if_pos (by omega), if_neg (by omega), if_neg ht1, if_pos ht3,
                  show t + 1 - (L - k + 1) = (t - (L - k + 1)) + 1 by omega]
                exact hf_adj (t - (L - k + 1)) (by omega)
              · have hteq : t = L - (k - i) + 1 := by omega
                subst hteq
                rw [if_neg ht0, if_neg ht2, if_pos (le_refl _), if_neg (by omega), if_neg ht1, if_neg (by omega),
                  show L - (k - i) + 1 - (L - k + 1) = i by omega]
                exact hwi.symm
/-- Observation 3.3 of The Erdős–Lovász Tihany conjecture and complete minors
(2011). A shortest odd cycle is 3-chromatic. Every outside vertex sees at
most two cycle vertices, so an entire outside color class can be merged into
the three cycle colors. -/
theorem triangle_free_split {V : Type} [Fintype V] (G : SimpleGraph V) {b k : ℕ}
    (hG : G.chromaticNumber = (k : ℕ∞)) (hb : 3 ≤ b) (hs : 3 + b = k + 1)
    (htri : G.CliqueFree 3) :
    ∃ T : Set V, (3 : ℕ∞) ≤ (G.induce T).chromaticNumber ∧ (b : ℕ∞) ≤ (G.induce Tᶜ).chromaticNumber := by
  classical
  have hn : ¬ G.Colorable 2 := by
    intro h
    have bound := h.chromaticNumber_le
    rw [hG, ENat.natCast_le_natCast] at bound
    omega
  obtain ⟨L, odd, hL, hmin, f, hclose, hedges, hinj, hchord⟩ :=
    exists_shortest_odd_walk_of_nonbip G htri hn
  let vertex (i : Fin L) := f i.val
  have inj : Function.Injective vertex := by
    intro i j eq
    rcases lt_trichotomy i.val j.val with h | h | h
    · exact (hinj i j h j.isLt eq).elim
    · exact Fin.ext h
    · exact (hinj j i h i.isLt eq.symm).elim
  let S := Set.range vertex
  let e : Fin L ≃ S := Equiv.ofInjective vertex inj
  have ordered (i j : Fin L) (ij : i < j) :
      (cycleGraph L).Adj i j ↔ G.Adj (vertex i) (vertex j) := by
    rw [cycleGraph_adj', Fin.coe_sub_iff_lt.mpr ij, Fin.sub_val_of_le ij.le]
    have hi := i.isLt
    have hj := j.isLt
    change i.val < j.val at ij
    constructor
    · rintro (wrap | succ)
      · have iz : i.val = 0 := by omega
        have jl : j.val + 1 = L := by omega
        have ed := hedges j.val hj
        rw [jl, hclose, ← iz] at ed
        exact ed.symm
      · have js : j.val = i.val + 1 := by omega
        show G.Adj (f i.val) (f j.val)
        rw [js]
        exact hedges _ hi
    · intro adj
      by_contra! h
      exact hchord i.val j.val (by omega) hj (by omega) adj
  let iso : (cycleGraph L) ≃g G.induce S :=
    { toEquiv := e, map_rel_iff' := by
        intro i j
        change G.Adj (vertex i) (vertex j) ↔ (cycleGraph L).Adj i j
        rcases lt_trichotomy i j with ij | rfl | ji
        · exact (ordered i j ij).symm
        · simp
        · rw [G.adj_comm, (cycleGraph L).adj_comm]
          exact (ordered j i ji).symm }
  have chrom : (G.induce S).chromaticNumber = 3 :=
    (SimpleGraph.chromaticNumber_congr iso).symm.trans (chromaticNumber_cycleGraph_of_odd L (by omega) odd)
  have C : (G.induce S).Colorable 3 := chromaticNumber_le_iff_colorable.mp (by simpa using chrom.le)
  apply split_of_small_neighborhoods G hG (by omega : 2 ≤ b) hs (by simpa using chrom.ge) C.some
  intro v
  let idx := (Finset.range L).filter (fun i => G.Adj v.val (f i))
  let slot (u : {u : S // G.Adj v.val u.val}) : idx :=
    let i := e.symm u.val
    ⟨i.val, mem_filter.mpr ⟨mem_range.mpr i.isLt, by
      have he : vertex i = u.val.val := Equiv.apply_ofInjective_symm inj u.val
      change G.Adj v.val (vertex i)
      rw [he]
      exact u.property⟩⟩
  have slotInj : Function.Injective slot := by
    intro x y he
    apply Subtype.ext
    apply e.symm.injective
    exact Fin.ext (congrArg Subtype.val he)
  have bound := Fintype.card_le_of_injective slot slotInj
  rw [← Nat.card_eq_fintype_card, Fintype.card_coe] at bound
  have card := shortest_odd_walk_deg_le_two G htri odd hL hmin hclose hedges v.val
  exact lt_of_le_of_lt (bound.trans card) (by decide)

/-- Failure to split forces at least b-1 vertices seeing all colors of any
optimal coloring of an a-chromatic induced subgraph. -/
theorem many_neighbors {V : Type*} [Fintype V] (G : SimpleGraph V) {a b k : ℕ}
    (hG : G.chromaticNumber = (k : ℕ∞)) (hb : 2 ≤ b) (hs : a + b = k + 1)
    (noSplit : ¬ ∃ T : Set V, (a : ℕ∞) ≤ (G.induce T).chromaticNumber ∧
      (b : ℕ∞) ≤ (G.induce Tᶜ).chromaticNumber) (S : Set V)
    (hS : (a : ℕ∞) ≤ (G.induce S).chromaticNumber) (C : (G.induce S).Coloring (Fin a)) :
    b - 1 ≤ Nat.card {v : (Sᶜ : Set V) // ∀ i : Fin a, ∃ u : S, G.Adj v.val u.val ∧ C u = i} := by
  classical
  have low : (G.induce Sᶜ).chromaticNumber < (b : ℕ∞) :=
    lt_of_not_ge (fun h => noSplit ⟨S, hS, h⟩)
  have colorable : (G.induce Sᶜ).Colorable (b - 1) := by
    apply chromaticNumber_le_iff_colorable.mp
    apply ENat.lt_natCast_add_one_iff.mp
    have eq : ((b - 1 : ℕ) : ℕ∞) + 1 = (b : ℕ∞) := by
      exact_mod_cast (show b - 1 + 1 = b by omega)
    rwa [eq]
  let D := colorable.some
  let R := {v : (Sᶜ : Set V) // ∀ i : Fin a, ∃ u : S, G.Adj v.val u.val ∧ C u = i}
  let classOf (v : R) : Fin (b - 1) := D v.val
  have onto : Function.Surjective classOf := by
    intro j
    by_contra absent
    have misses (v : (Sᶜ : Set V)) (hv : D v = j) :
        ∃ i : Fin a, ∀ u : S, G.Adj v.val u.val → C u ≠ i := by
      by_contra! h
      exact absent ⟨⟨v,h⟩,hv⟩
    have impossible := (recolor_missing G S C D j misses).chromaticNumber_le
    rw [hG, ENat.natCast_le_natCast] at impossible
    omega
  rw [Nat.card_eq_fintype_card]
  simpa only [Fintype.card_fin] using Fintype.card_le_of_surjective classOf onto

end OMA.Erdos628TriangleFree

namespace OMA.R_Erdos628_erdos_628_R1_H2_R1_H2_R1

/-- The clique number is a-1. Every optimal coloring of an a-chromatic set
has at least b-1 outside vertices seeing every color on that set. -/
def H1 : Prop := ∀ (n k : ℕ) (G : SimpleGraph (Fin n)),
    G.chromaticNumber = (k : ℕ∞) → G.CliqueFree k →
    (∀ v : Fin n, (G.induce ({v}ᶜ : Set (Fin n))).chromaticNumber < (k : ℕ∞)) →
    ∀ a b : ℕ, 4 ≤ a → a ≤ b → a + b = k + 1 → G.CliqueFree a →
    (¬ G.CliqueFree (a - 1)) →
    (∀ (S : Set (Fin n)), (a : ℕ∞) ≤ (G.induce S).chromaticNumber →
      ∀ C : (G.induce S).Coloring (Fin a), b - 1 ≤
        Nat.card {v : (Sᶜ : Set (Fin n)) // ∀ i : Fin a, ∃ u : S, G.Adj v.val u.val ∧ C u = i}) →
    ∃ T : Set (Fin n), (a : ℕ∞) ≤ (G.induce T).chromaticNumber ∧
      (b : ℕ∞) ≤ (G.induce Tᶜ).chromaticNumber

/-- The clique number is at most a-2, with the same constraint on the
external neighbors of each optimally colored a-chromatic set. -/
def H2 : Prop := ∀ (n k : ℕ) (G : SimpleGraph (Fin n)),
    G.chromaticNumber = (k : ℕ∞) → G.CliqueFree k →
    (∀ v : Fin n, (G.induce ({v}ᶜ : Set (Fin n))).chromaticNumber < (k : ℕ∞)) →
    ∀ a b : ℕ, 4 ≤ a → a ≤ b → a + b = k + 1 → G.CliqueFree a →
    G.CliqueFree (a - 1) →
    (∀ (S : Set (Fin n)), (a : ℕ∞) ≤ (G.induce S).chromaticNumber →
      ∀ C : (G.induce S).Coloring (Fin a), b - 1 ≤
        Nat.card {v : (Sᶜ : Set (Fin n)) // ∀ i : Fin a, ∃ u : S, G.Adj v.val u.val ∧ C u = i}) →
    ∃ T : Set (Fin n), (a : ℕ∞) ≤ (G.induce T).chromaticNumber ∧
      (b : ℕ∞) ≤ (G.induce Tᶜ).chromaticNumber

theorem main : H1 → H2 → OMA.R_Erdos628_erdos_628_R1_H2_R1.H2 := by
  intro hNear hSmall n k G hG hK hCritical a b ha hab hsum hFree
  by_cases h3 : a = 3
  · subst a
    exact OMA.Erdos628TriangleFree.triangle_free_split G hG hab hsum hFree
  · by_contra noSplit
    have hMany := OMA.Erdos628TriangleFree.many_neighbors G hG (by omega : 2 ≤ b) hsum noSplit
    by_cases small : G.CliqueFree (a - 1)
    · exact noSplit (hSmall n k G hG hK hCritical a b (by omega) hab hsum hFree small hMany)
    · exact noSplit (hNear n k G hG hK hCritical a b (by omega) hab hsum hFree small hMany)

end OMA.R_Erdos628_erdos_628_R1_H2_R1_H2_R1
