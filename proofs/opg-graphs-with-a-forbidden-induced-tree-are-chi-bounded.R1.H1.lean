import OMAReductions.R_opg_graphs_with_a_forbidden_induced_tree_are_chi_bounded_R1

-- Step opg-graphs-with-a-forbidden-induced-tree-are-chi-bounded.R1.H1:
-- every tree on four vertices is the path P4 or the claw K_{1,3}; P4-free graphs satisfy
-- chi <= 2^omega - 1 (split at a vertex v into N(v), the non-neighbours seen from N(v), and the rest),
-- claw-free graphs have max degree < R(omega, 3), so greedy colouring gives chi <= gR omega + 1.
-- The triangle-to-cycle walk argument in `classify_aux` follows `exists_p3_in_tree_three` by
-- @DevinWatson (reductions/opg-graphs-with-a-forbidden-induced-tree-are-chi-bounded.R1.lean).

namespace F2ChiB

open Finset

variable {V : Type}

/-- `c` properly colours the vertices of `S` with colours `< m`. -/
def Col (G : SimpleGraph V) (S : Finset V) (m : ℕ) : Prop :=
  ∃ c : V → ℕ, (∀ u ∈ S, c u < m) ∧ ∀ u ∈ S, ∀ w ∈ S, G.Adj u w → c u ≠ c w

/-- every clique inside `S` has at most `k` vertices. -/
def CB (G : SimpleGraph V) (S : Finset V) (k : ℕ) : Prop :=
  ∀ s ⊆ S, G.IsClique (s : Set V) → s.card ≤ k

def NoP4 (G : SimpleGraph V) : Prop :=
  ∀ a b c d, G.Adj a b → G.Adj b c → G.Adj c d → ¬ G.Adj a c → ¬ G.Adj b d → ¬ G.Adj a d → False

def NoClaw (G : SimpleGraph V) : Prop :=
  ∀ c x y z, G.Adj c x → G.Adj c y → G.Adj c z → x ≠ y → x ≠ z → y ≠ z →
    ¬ G.Adj x y → ¬ G.Adj x z → ¬ G.Adj y z → False

def fP : ℕ → ℕ
  | 0 => 0
  | k + 1 => 2 * fP k + 1

def gR : ℕ → ℕ
  | 0 => 0
  | m + 1 => gR m + m + 2

lemma cb_zero_empty {G : SimpleGraph V} {S : Finset V} (h : CB G S 0) : S = ∅ := by
  rcases S.eq_empty_or_nonempty with h' | ⟨u, hu⟩
  · exact h'
  · exfalso
    have := h {u} (by simpa using hu) (by simp)
    simp at this

lemma cb_mono {G : SimpleGraph V} {S S' : Finset V} {k : ℕ} (h : CB G S k) (hs : S' ⊆ S) :
    CB G S' k := fun s hs' hcl => h s (hs'.trans hs) hcl

theorem p4_col (G : SimpleGraph V) (hP : NoP4 G) :
    ∀ k (S : Finset V), CB G S k → Col G S (fP k) := by
  classical
  intro k
  induction k with
  | zero =>
    intro S hS
    rw [cb_zero_empty hS]
    exact ⟨fun _ => 0, by simp, by simp⟩
  | succ k ih =>
    intro S
    induction S using Finset.strongInduction with
    | H S ihS =>
    intro hS
    rcases S.eq_empty_or_nonempty with hSe | ⟨v, hv⟩
    · subst hSe; exact ⟨fun _ => 0, by simp, by simp⟩
    set N := S.filter (fun u => G.Adj v u) with hN
    set R := S.filter (fun u => u ≠ v ∧ ¬ G.Adj v u) with hR
    set M2 := R.filter (fun u => ∃ x ∈ N, G.Adj x u) with hM2
    set M3 := R.filter (fun u => ¬ ∃ x ∈ N, G.Adj x u) with hM3
    have hNS : N ⊆ S := filter_subset _ _
    have hRS : R ⊆ S := filter_subset _ _
    have hM2R : M2 ⊆ R := filter_subset _ _
    have hM3R : M3 ⊆ R := filter_subset _ _
    have memN : ∀ u, u ∈ N ↔ u ∈ S ∧ G.Adj v u := fun u => by simp [hN]
    have memR : ∀ u, u ∈ R ↔ u ∈ S ∧ u ≠ v ∧ ¬ G.Adj v u := fun u => by simp [hR]
    have memM2 : ∀ u, u ∈ M2 ↔ u ∈ R ∧ ∃ x ∈ N, G.Adj x u := fun u => by simp [hM2]
    have memM3 : ∀ u, u ∈ M3 ↔ u ∈ R ∧ ¬ ∃ x ∈ N, G.Adj x u := fun u => by simp [hM3]
    -- clique bound on N
    have hCBN : CB G N k := by
      intro s hs hcl
      have hvs : v ∉ s := fun h => by
        have := (memN v).1 (hs h); exact G.irrefl this.2
      have hcl' : G.IsClique ((insert v s : Finset V) : Set V) := by
        rw [coe_insert]
        refine hcl.insert ?_
        intro u hu _
        exact ((memN u).1 (hs hu)).2
      have := hS (insert v s) (insert_subset hv (hs.trans hNS)) hcl'
      rw [card_insert_of_notMem hvs] at this
      omega
    -- clique bound on M2
    have hCBM2 : CB G M2 k := by
      intro s hs hcl
      rcases s.eq_empty_or_nonempty with hse | ⟨s0, hs0⟩
      · subst hse; simp
      obtain ⟨hs0R, x, hxN, hxs0⟩ := (memM2 s0).1 (hs hs0)
      have hs0R' := (memR s0).1 hs0R
      have hxN' := (memN x).1 hxN
      have hxall : ∀ t ∈ s, G.Adj x t := by
        intro t ht
        by_cases hts : t = s0
        · subst hts; exact hxs0
        by_contra hxt
        have htR := (memR t).1 (hM2R (hs ht))
        exact hP t s0 x v (hcl ht hs0 hts) hxs0.symm hxN'.2.symm (fun h => hxt h.symm)
          (fun h => hs0R'.2.2 h.symm) (fun h => htR.2.2 h.symm)
      have hxs : x ∉ s := fun h => by
        have := (memR x).1 (hM2R (hs h)); exact this.2.2 hxN'.2
      have hcl' : G.IsClique ((insert x s : Finset V) : Set V) := by
        rw [coe_insert]
        exact hcl.insert (fun u hu _ => hxall u hu)
      have := hS (insert x s) (insert_subset hxN'.1 (hs.trans (hM2R.trans hRS))) hcl'
      rw [card_insert_of_notMem hxs] at this
      omega
    -- M3 is strictly smaller
    have hM3ss : M3 ⊂ S := by
      refine ⟨hM3R.trans hRS, fun h => ?_⟩
      have := (memR v).1 (hM3R (h hv)); exact this.2.1 rfl
    obtain ⟨cN, hcNb, hcNp⟩ := ih N hCBN
    obtain ⟨c2, hc2b, hc2p⟩ := ih M2 hCBM2
    obtain ⟨c3, hc3b, hc3p⟩ := ihS M3 hM3ss (cb_mono hS (hM3R.trans hRS))
    -- separation of M3
    have hsep : ∀ z ∈ M3, ∀ u ∈ S, u ∉ M3 → ¬ G.Adj z u := by
      intro z hz u hu hu3 hzu
      obtain ⟨hzR, hzN⟩ := (memM3 z).1 hz
      have hzR' := (memR z).1 hzR
      by_cases huv : u = v
      · subst huv; exact hzR'.2.2 hzu.symm
      by_cases huN : G.Adj v u
      · exact hzN ⟨u, (memN u).2 ⟨hu, huN⟩, hzu.symm⟩
      have huR : u ∈ R := (memR u).2 ⟨hu, huv, huN⟩
      have : ∃ x ∈ N, G.Adj x u := by
        by_contra hne; exact hu3 ((memM3 u).2 ⟨huR, hne⟩)
      obtain ⟨x, hxN, hxu⟩ := this
      have hxN' := (memN x).1 hxN
      exact hP z u x v hzu hxu.symm hxN'.2.symm (fun h => hzN ⟨x, hxN, h.symm⟩)
        (fun h => huN h.symm) (fun h => hzR'.2.2 h.symm)
    have hcls : ∀ u ∈ S, u = v ∨ u ∈ N ∨ u ∈ M2 ∨ u ∈ M3 := by
      intro u hu
      by_cases huv : u = v
      · exact Or.inl huv
      by_cases huN : G.Adj v u
      · exact Or.inr (Or.inl ((memN u).2 ⟨hu, huN⟩))
      have huR : u ∈ R := (memR u).2 ⟨hu, huv, huN⟩
      by_cases hex : ∃ x ∈ N, G.Adj x u
      · exact Or.inr (Or.inr (Or.inl ((memM2 u).2 ⟨huR, hex⟩)))
      · exact Or.inr (Or.inr (Or.inr ((memM3 u).2 ⟨huR, hex⟩)))
    have hN3 : ∀ u ∈ N, u ∉ M3 := fun u hu h3 => by
      have := (memR u).1 (hM3R h3); exact this.2.2 ((memN u).1 hu).2
    have hN2 : ∀ u ∈ N, u ∉ M2 := fun u hu h2 => by
      have := (memR u).1 (hM2R h2); exact this.2.2 ((memN u).1 hu).2
    have h23 : ∀ u ∈ M2, u ∉ M3 := fun u hu h3 => ((memM3 u).1 h3).2 ((memM2 u).1 hu).2
    have hvN : v ∉ N := fun h => G.irrefl ((memN v).1 h).2
    have hvR : v ∉ R := fun h => ((memR v).1 h).2.1 rfl
    let c : V → ℕ := fun u =>
      if u ∈ M3 then c3 u else if u ∈ N then cN u else if u ∈ M2 then fP k + c2 u else 2 * fP k
    have ec3 : ∀ u ∈ M3, c u = c3 u := fun u hu => by simp [c, hu]
    have ecN : ∀ u ∈ N, c u = cN u := fun u hu => by simp [c, hu, hN3 u hu]
    have ec2 : ∀ u ∈ M2, c u = fP k + c2 u := fun u hu => by
      have hun : u ∉ N := fun h => hN2 u h hu
      simp [c, hu, h23 u hu, hun]
    have ecv : c v = 2 * fP k := by
      have h3 : v ∉ M3 := fun h => hvR (hM3R h)
      have h2 : v ∉ M2 := fun h => hvR (hM2R h)
      simp [c, h3, h2, hvN]
    have hfs : fP (k + 1) = 2 * fP k + 1 := rfl
    refine ⟨c, ?_, ?_⟩
    · intro u hu
      rcases hcls u hu with h | h | h | h
      · subst h; rw [ecv]; omega
      · rw [ecN u h]; have := hcNb u h; omega
      · rw [ec2 u h]; have := hc2b u h; omega
      · rw [ec3 u h]; exact hc3b u h
    · intro u hu w hw huw
      have hv2 : ∀ y ∈ M2, ¬ G.Adj v y := fun y hy => ((memR y).1 (hM2R hy)).2.2
      rcases hcls u hu with h1 | h1 | h1 | h1 <;> rcases hcls w hw with h2 | h2 | h2 | h2
      · subst h1; subst h2; exact (G.irrefl huw).elim
      · subst h1; rw [ecv, ecN w h2]; have := hcNb w h2; omega
      · subst h1; exact absurd huw (hv2 w h2)
      · exact absurd huw.symm (hsep w h2 u hu (by subst h1; exact fun h => hvR (hM3R h)))
      · subst h2; rw [ecv, ecN u h1]; have := hcNb u h1; omega
      · rw [ecN u h1, ecN w h2]; exact hcNp u h1 w h2 huw
      · rw [ecN u h1, ec2 w h2]; have := hcNb u h1; omega
      · exact absurd huw.symm (hsep w h2 u hu (hN3 u h1))
      · subst h2; exact absurd huw.symm (hv2 u h1)
      · rw [ec2 u h1, ecN w h2]; have := hcNb w h2; omega
      · rw [ec2 u h1, ec2 w h2]; have := hc2p u h1 w h2 huw; omega
      · exact absurd huw.symm (hsep w h2 u hu (h23 u h1))
      · exact absurd huw (hsep u h1 w hw (by subst h2; exact fun h => hvR (hM3R h)))
      · exact absurd huw (hsep u h1 w hw (hN3 w h2))
      · exact absurd huw (hsep u h1 w hw (h23 w h2))
      · rw [ec3 u h1, ec3 w h2]; exact hc3p u h1 w h2 huw

theorem ramsey3 (G : SimpleGraph V) : ∀ m (s : Finset V),
    (∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, x ≠ y → x ≠ z → y ≠ z → G.Adj x y ∨ G.Adj x z ∨ G.Adj y z) →
    CB G s m → s.card ≤ gR m := by
  classical
  intro m
  induction m with
  | zero => intro s _ hs; rw [cb_zero_empty hs]; simp [gR]
  | succ m ih =>
    intro s htri hs
    rcases s.eq_empty_or_nonempty with hse | ⟨u, hu⟩
    · subst hse; simp
    set A := s.filter (fun w => G.Adj u w) with hA
    set B := s.filter (fun w => w ≠ u ∧ ¬ G.Adj u w) with hB
    have memA : ∀ w, w ∈ A ↔ w ∈ s ∧ G.Adj u w := fun w => by simp [hA]
    have memB : ∀ w, w ∈ B ↔ w ∈ s ∧ w ≠ u ∧ ¬ G.Adj u w := fun w => by simp [hB]
    have hsub : s ⊆ insert u (A ∪ B) := by
      intro w hw
      by_cases h1 : w = u
      · simp [h1]
      by_cases h2 : G.Adj u w
      · exact mem_insert_of_mem (mem_union_left _ ((memA w).2 ⟨hw, h2⟩))
      · exact mem_insert_of_mem (mem_union_right _ ((memB w).2 ⟨hw, h1, h2⟩))
    have hAc : A.card ≤ gR m := by
      refine ih A ?_ ?_
      · intro x hx y hy z hz
        exact htri x ((memA x).1 hx).1 y ((memA y).1 hy).1 z ((memA z).1 hz).1
      · intro t ht hcl
        have hut : u ∉ t := fun h => G.irrefl ((memA u).1 (ht h)).2
        have hcl' : G.IsClique ((insert u t : Finset V) : Set V) := by
          rw [coe_insert]
          exact hcl.insert (fun w hw _ => ((memA w).1 (ht hw)).2)
        have := hs (insert u t) (insert_subset hu (ht.trans (filter_subset _ _))) hcl'
        rw [card_insert_of_notMem hut] at this
        omega
    have hBc : B.card ≤ m + 1 := by
      refine hs B (filter_subset _ _) ?_
      intro x hx y hy hxy
      have hx' := (memB x).1 hx
      have hy' := (memB y).1 hy
      rcases htri u hu x hx'.1 y hy'.1 (Ne.symm hx'.2.1) (Ne.symm hy'.2.1) hxy with h | h | h
      · exact absurd h hx'.2.2
      · exact absurd h hy'.2.2
      · exact h
    calc s.card ≤ (insert u (A ∪ B)).card := card_le_card hsub
      _ ≤ (A ∪ B).card + 1 := card_insert_le _ _
      _ ≤ A.card + B.card + 1 := by have := card_union_le A B; omega
      _ ≤ gR (m + 1) := by simp only [gR]; omega

theorem claw_col (G : SimpleGraph V) (hC : NoClaw G) (k : ℕ) :
    ∀ S : Finset V, CB G S k → Col G S (gR k + 1) := by
  classical
  intro S
  induction S using Finset.strongInduction with
  | H S ihS =>
  intro hS
  rcases S.eq_empty_or_nonempty with hSe | ⟨v, hv⟩
  · subst hSe; exact ⟨fun _ => 0, by simp, by simp⟩
  obtain ⟨c', hc'b, hc'p⟩ := ihS (S.erase v) (erase_ssubset hv) (cb_mono hS (erase_subset _ _))
  set N := S.filter (fun u => G.Adj v u) with hN
  have memN : ∀ u, u ∈ N ↔ u ∈ S ∧ G.Adj v u := fun u => by simp [hN]
  have hNcard : N.card ≤ gR k := by
    refine ramsey3 G k N ?_ (cb_mono hS (filter_subset _ _))
    intro x hx y hy z hz hxy hxz hyz
    by_contra hne
    simp only [not_or] at hne
    exact hC v x y z ((memN x).1 hx).2 ((memN y).1 hy).2 ((memN z).1 hz).2 hxy hxz hyz
      hne.1 hne.2.1 hne.2.2
  have hlt : (N.image c').card < (range (gR k + 1)).card := by
    rw [card_range]
    exact lt_of_le_of_lt (card_image_le.trans hNcard) (Nat.lt_succ_self _)
  obtain ⟨j, hj, hjn⟩ := exists_mem_notMem_of_card_lt_card hlt
  refine ⟨fun u => if u = v then j else c' u, ?_, ?_⟩
  · intro u hu
    by_cases h : u = v
    · simp only [h, if_true]; exact mem_range.mp hj
    · simp only [h, if_false]; have := hc'b u (mem_erase.mpr ⟨h, hu⟩); omega
  · intro u hu w hw huw
    by_cases h1 : u = v <;> by_cases h2 : w = v
    · subst h1; subst h2; exact (G.irrefl huw).elim
    · subst h1
      simp only [if_true, h2, if_false]
      intro hjeq; apply hjn; rw [hjeq]
      exact mem_image_of_mem _ ((memN w).2 ⟨hw, huw⟩)
    · subst h2
      simp only [if_true, h1, if_false]
      intro hjeq; apply hjn; rw [← hjeq]
      exact mem_image_of_mem _ ((memN u).2 ⟨hu, huw.symm⟩)
    · simp only [h1, h2, if_false]
      exact hc'p u (mem_erase.mpr ⟨h1, hu⟩) w (mem_erase.mpr ⟨h2, hw⟩) huw

theorem chrom_of_col (G : SimpleGraph V) [Fintype V] (m : ℕ) (h : Col G Finset.univ m) :
    G.chromaticNumber ≤ (m : ℕ∞) := by
  obtain ⟨c, hb, hp⟩ := h
  have hcol : G.Colorable m :=
    ⟨SimpleGraph.Coloring.mk (fun v => ⟨c v, hb v (mem_univ v)⟩)
      (fun {u w} huw h => hp u (mem_univ _) w (mem_univ _) huw (congrArg Fin.val h))⟩
  exact hcol.chromaticNumber_le

theorem cb_univ (G : SimpleGraph V) [Fintype V] : CB G Finset.univ G.cliqueNum :=
  fun _ _ hcl => SimpleGraph.IsClique.card_le_cliqueNum (tc := hcl)


/-- Propositional core: a connected graph on four labelled vertices with no triangle and
no 4-cycle is one of the 12 paths or 4 stars. -/
lemma prop4 (P01 P02 P03 P12 P13 P23 : Prop)
    (c0 : P01 ∨ P02 ∨ P03) (c1 : P01 ∨ P12 ∨ P13) (c2 : P02 ∨ P12 ∨ P23) (c3 : P03 ∨ P13 ∨ P23)
    (d01 : P02 ∨ P03 ∨ P12 ∨ P13) (d02 : P01 ∨ P03 ∨ P12 ∨ P23) (d03 : P01 ∨ P02 ∨ P13 ∨ P23)
    (t0 : ¬(P01 ∧ P12 ∧ P02)) (t1 : ¬(P01 ∧ P13 ∧ P03)) (t2 : ¬(P02 ∧ P23 ∧ P03))
    (t3 : ¬(P12 ∧ P23 ∧ P13))
    (q0 : ¬(P01 ∧ P12 ∧ P23 ∧ P03)) (q1 : ¬(P01 ∧ P13 ∧ P23 ∧ P02))
    (q2 : ¬(P02 ∧ P12 ∧ P13 ∧ P03)) :
    -- paths a-b-c-d listed as (ab, bc, cd, ¬ac, ¬bd, ¬ad)
    (P01 ∧ P12 ∧ P23 ∧ ¬P02 ∧ ¬P13 ∧ ¬P03) ∨   -- 0123
    (P01 ∧ P13 ∧ P23 ∧ ¬P03 ∧ ¬P12 ∧ ¬P02) ∨   -- 0132
    (P02 ∧ P12 ∧ P13 ∧ ¬P01 ∧ ¬P23 ∧ ¬P03) ∨   -- 0213
    (P02 ∧ P23 ∧ P13 ∧ ¬P03 ∧ ¬P12 ∧ ¬P01) ∨   -- 0231
    (P03 ∧ P13 ∧ P12 ∧ ¬P01 ∧ ¬P23 ∧ ¬P02) ∨   -- 0312
    (P03 ∧ P23 ∧ P12 ∧ ¬P02 ∧ ¬P13 ∧ ¬P01) ∨   -- 0321
    (P01 ∧ P02 ∧ P23 ∧ ¬P12 ∧ ¬P03 ∧ ¬P13) ∨   -- 1023
    (P01 ∧ P03 ∧ P23 ∧ ¬P13 ∧ ¬P02 ∧ ¬P12) ∨   -- 1032
    (P12 ∧ P02 ∧ P03 ∧ ¬P01 ∧ ¬P23 ∧ ¬P13) ∨   -- 1203
    (P13 ∧ P03 ∧ P02 ∧ ¬P01 ∧ ¬P23 ∧ ¬P12) ∨   -- 1302
    (P02 ∧ P01 ∧ P13 ∧ ¬P12 ∧ ¬P03 ∧ ¬P23) ∨   -- 2013
    (P12 ∧ P01 ∧ P03 ∧ ¬P02 ∧ ¬P13 ∧ ¬P23) ∨   -- 2103
    -- stars with centre a and leaves b c d listed as (ab, ac, ad, ¬bc, ¬bd, ¬cd)
    (P01 ∧ P02 ∧ P03 ∧ ¬P12 ∧ ¬P13 ∧ ¬P23) ∨   -- centre 0
    (P01 ∧ P12 ∧ P13 ∧ ¬P02 ∧ ¬P03 ∧ ¬P23) ∨   -- centre 1
    (P02 ∧ P12 ∧ P23 ∧ ¬P01 ∧ ¬P03 ∧ ¬P13) ∨   -- centre 2
    (P03 ∧ P13 ∧ P23 ∧ ¬P01 ∧ ¬P02 ∧ ¬P12) := by  -- centre 3
  by_cases h01 : P01 <;> by_cases h02 : P02 <;> by_cases h03 : P03 <;>
    by_cases h12 : P12 <;> by_cases h13 : P13 <;> by_cases h23 : P23 <;> simp_all

variable {W : Type}

/-- The result of the classification: `a b c d` list `W`, and `T` is the path `a-b-c-d` or the
star with centre `a`. -/
def Shape (T : SimpleGraph W) (a b c d : W) : Prop :=
  a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧ (∀ w, w = a ∨ w = b ∨ w = c ∨ w = d) ∧
  ((T.Adj a b ∧ T.Adj b c ∧ T.Adj c d ∧ ¬ T.Adj a c ∧ ¬ T.Adj b d ∧ ¬ T.Adj a d) ∨
   (T.Adj a b ∧ T.Adj a c ∧ T.Adj a d ∧ ¬ T.Adj b c ∧ ¬ T.Adj b d ∧ ¬ T.Adj c d))

lemma classify_aux (T : SimpleGraph W) (hT : T.IsTree) (w0 w1 w2 w3 : W)
    (hcov : ∀ w, w = w0 ∨ w = w1 ∨ w = w2 ∨ w = w3)
    (e01 : w0 ≠ w1) (e02 : w0 ≠ w2) (e03 : w0 ≠ w3) (e12 : w1 ≠ w2) (e13 : w1 ≠ w3)
    (e23 : w2 ≠ w3) : ∃ a b c d, Shape T a b c d := by
  have tri : ∀ x y z, x ≠ y → y ≠ z → x ≠ z → T.Adj x y → T.Adj y z → T.Adj x z → False := by
    intro x y z hxy hyz hxz h1 h2 h3
    have hc : (SimpleGraph.Walk.cons h1 (SimpleGraph.Walk.cons h2
        (SimpleGraph.Walk.cons h3.symm .nil))).IsCycle := by
      simp [SimpleGraph.Walk.isCycle_def, SimpleGraph.Walk.isTrail_def,
        hxy, hxz, hyz, hxy.symm, hxz.symm, hyz.symm]
    exact hT.isAcyclic _ hc
  have quad : ∀ x y z t, x ≠ y → x ≠ z → x ≠ t → y ≠ z → y ≠ t → z ≠ t →
      T.Adj x y → T.Adj y z → T.Adj z t → T.Adj t x → False := by
    intro x y z t hxy hxz hxt hyz hyt hzt h1 h2 h3 h4
    have hc : (SimpleGraph.Walk.cons h1 (SimpleGraph.Walk.cons h2
        (SimpleGraph.Walk.cons h3 (SimpleGraph.Walk.cons h4 .nil)))).IsCycle := by
      simp [SimpleGraph.Walk.isCycle_def, SimpleGraph.Walk.isTrail_def,
        hxy, hxz, hyz, hxt, hyt, hzt, hxy.symm, hxz.symm, hyz.symm, hxt.symm, hyt.symm, hzt.symm]
    exact hT.isAcyclic _ hc
  have cross : ∀ (S : Set W) (u w : W), u ∈ S → w ∉ S → ∃ x ∈ S, ∃ y, y ∉ S ∧ T.Adj x y := by
    intro S u w hu hw
    obtain ⟨p⟩ := hT.connected u w
    obtain ⟨d, -, hd1, hd2⟩ := p.exists_boundary_dart S hu hw
    exact ⟨d.fst, hd1, d.snd, hd2, d.adj⟩
  have cross1 : ∀ a b, a ≠ b → ∃ y, y ≠ a ∧ T.Adj a y := by
    intro a b hab
    obtain ⟨x, hx, y, hy, hxy⟩ := cross {a} a b rfl (by simpa using hab.symm)
    rw [Set.mem_singleton_iff] at hx hy
    subst hx
    exact ⟨y, hy, hxy⟩
  have cross2 : ∀ a b c, c ≠ a → c ≠ b → ∃ x, (x = a ∨ x = b) ∧ ∃ y, y ≠ a ∧ y ≠ b ∧ T.Adj x y := by
    intro a b c hca hcb
    obtain ⟨x, hx, y, hy, hxy⟩ := cross {a, b} a c (by simp) (by simp [hca, hcb])
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hx hy
    exact ⟨x, hx, y, hy.1, hy.2, hxy⟩
  have c0 : T.Adj w0 w1 ∨ T.Adj w0 w2 ∨ T.Adj w0 w3 := by
    obtain ⟨y, hy, h⟩ := cross1 w0 w1 e01
    rcases hcov y with rfl | rfl | rfl | rfl
    · exact absurd rfl hy
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  have c1 : T.Adj w0 w1 ∨ T.Adj w1 w2 ∨ T.Adj w1 w3 := by
    obtain ⟨y, hy, h⟩ := cross1 w1 w0 e01.symm
    rcases hcov y with rfl | rfl | rfl | rfl
    · exact Or.inl h.symm
    · exact absurd rfl hy
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  have c2 : T.Adj w0 w2 ∨ T.Adj w1 w2 ∨ T.Adj w2 w3 := by
    obtain ⟨y, hy, h⟩ := cross1 w2 w0 e02.symm
    rcases hcov y with rfl | rfl | rfl | rfl
    · exact Or.inl h.symm
    · exact Or.inr (Or.inl h.symm)
    · exact absurd rfl hy
    · exact Or.inr (Or.inr h)
  have c3 : T.Adj w0 w3 ∨ T.Adj w1 w3 ∨ T.Adj w2 w3 := by
    obtain ⟨y, hy, h⟩ := cross1 w3 w0 e03.symm
    rcases hcov y with rfl | rfl | rfl | rfl
    · exact Or.inl h.symm
    · exact Or.inr (Or.inl h.symm)
    · exact Or.inr (Or.inr h.symm)
    · exact absurd rfl hy
  have d01 : T.Adj w0 w2 ∨ T.Adj w0 w3 ∨ T.Adj w1 w2 ∨ T.Adj w1 w3 := by
    obtain ⟨x, hx, y, hya, hyb, h⟩ := cross2 w0 w1 w2 e02.symm e12.symm
    rcases hx with rfl | rfl <;> rcases hcov y with rfl | rfl | rfl | rfl <;>
      first
      | exact absurd rfl hya
      | exact absurd rfl hyb
      | simp [h]
      | simp [h.symm]
  have d02 : T.Adj w0 w1 ∨ T.Adj w0 w3 ∨ T.Adj w1 w2 ∨ T.Adj w2 w3 := by
    obtain ⟨x, hx, y, hya, hyb, h⟩ := cross2 w0 w2 w1 e01.symm e12
    rcases hx with rfl | rfl <;> rcases hcov y with rfl | rfl | rfl | rfl <;>
      first
      | exact absurd rfl hya
      | exact absurd rfl hyb
      | simp [h]
      | simp [h.symm]
  have d03 : T.Adj w0 w1 ∨ T.Adj w0 w2 ∨ T.Adj w1 w3 ∨ T.Adj w2 w3 := by
    obtain ⟨x, hx, y, hya, hyb, h⟩ := cross2 w0 w3 w1 e01.symm e13
    rcases hx with rfl | rfl <;> rcases hcov y with rfl | rfl | rfl | rfl <;>
      first
      | exact absurd rfl hya
      | exact absurd rfl hyb
      | simp [h]
      | simp [h.symm]
  have t0 : ¬(T.Adj w0 w1 ∧ T.Adj w1 w2 ∧ T.Adj w0 w2) :=
    fun ⟨h1, h2, h3⟩ => tri w0 w1 w2 e01 e12 e02 h1 h2 h3
  have t1 : ¬(T.Adj w0 w1 ∧ T.Adj w1 w3 ∧ T.Adj w0 w3) :=
    fun ⟨h1, h2, h3⟩ => tri w0 w1 w3 e01 e13 e03 h1 h2 h3
  have t2 : ¬(T.Adj w0 w2 ∧ T.Adj w2 w3 ∧ T.Adj w0 w3) :=
    fun ⟨h1, h2, h3⟩ => tri w0 w2 w3 e02 e23 e03 h1 h2 h3
  have t3 : ¬(T.Adj w1 w2 ∧ T.Adj w2 w3 ∧ T.Adj w1 w3) :=
    fun ⟨h1, h2, h3⟩ => tri w1 w2 w3 e12 e23 e13 h1 h2 h3
  -- 0-1-2-3-0
  have q0 : ¬(T.Adj w0 w1 ∧ T.Adj w1 w2 ∧ T.Adj w2 w3 ∧ T.Adj w0 w3) :=
    fun ⟨h1, h2, h3, h4⟩ => quad w0 w1 w2 w3 e01 e02 e03 e12 e13 e23 h1 h2 h3 h4.symm
  -- 0-1-3-2-0
  have q1 : ¬(T.Adj w0 w1 ∧ T.Adj w1 w3 ∧ T.Adj w2 w3 ∧ T.Adj w0 w2) :=
    fun ⟨h1, h2, h3, h4⟩ => quad w0 w1 w3 w2 e01 e03 e02 e13 e12 e23.symm h1 h2 h3.symm h4.symm
  -- 0-2-1-3-0
  have q2 : ¬(T.Adj w0 w2 ∧ T.Adj w1 w2 ∧ T.Adj w1 w3 ∧ T.Adj w0 w3) :=
    fun ⟨h1, h2, h3, h4⟩ => quad w0 w2 w1 w3 e02 e01 e03 e12.symm e23 e13 h1 h2.symm h3 h4.symm
  have cov : ∀ a b c d : W, (∀ w, w = w0 ∨ w = w1 ∨ w = w2 ∨ w = w3) →
      (w0 = a ∨ w0 = b ∨ w0 = c ∨ w0 = d) → (w1 = a ∨ w1 = b ∨ w1 = c ∨ w1 = d) →
      (w2 = a ∨ w2 = b ∨ w2 = c ∨ w2 = d) → (w3 = a ∨ w3 = b ∨ w3 = c ∨ w3 = d) →
      ∀ w, w = a ∨ w = b ∨ w = c ∨ w = d := by
    intro a b c d h h0 h1 h2 h3 w
    rcases h w with rfl | rfl | rfl | rfl <;> assumption
  rcases prop4 _ _ _ _ _ _ c0 c1 c2 c3 d01 d02 d03 t0 t1 t2 t3 q0 q1 q2 with
    h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · -- p 0123
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
    exact ⟨w0, w1, w2, w3, e01, e02, e03, e12, e13, e23,
      cov _ _ _ _ hcov (by simp) (by simp) (by simp) (by simp),
      Or.inl ⟨(by first | exact h1 | exact h1.symm | exact fun h' => h1 h'.symm), (by first | exact h2 | exact h2.symm | exact fun h' => h2 h'.symm), (by first | exact h3 | exact h3.symm | exact fun h' => h3 h'.symm), (by first | exact h4 | exact h4.symm | exact fun h' => h4 h'.symm), (by first | exact h5 | exact h5.symm | exact fun h' => h5 h'.symm), (by first | exact h6 | exact h6.symm | exact fun h' => h6 h'.symm)⟩⟩
  · -- p 0132
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
    exact ⟨w0, w1, w3, w2, e01, e03, e02, e13, e12, e23.symm,
      cov _ _ _ _ hcov (by simp) (by simp) (by simp) (by simp),
      Or.inl ⟨(by first | exact h1 | exact h1.symm | exact fun h' => h1 h'.symm), (by first | exact h2 | exact h2.symm | exact fun h' => h2 h'.symm), (by first | exact h3 | exact h3.symm | exact fun h' => h3 h'.symm), (by first | exact h4 | exact h4.symm | exact fun h' => h4 h'.symm), (by first | exact h5 | exact h5.symm | exact fun h' => h5 h'.symm), (by first | exact h6 | exact h6.symm | exact fun h' => h6 h'.symm)⟩⟩
  · -- p 0213
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
    exact ⟨w0, w2, w1, w3, e02, e01, e03, e12.symm, e23, e13,
      cov _ _ _ _ hcov (by simp) (by simp) (by simp) (by simp),
      Or.inl ⟨(by first | exact h1 | exact h1.symm | exact fun h' => h1 h'.symm), (by first | exact h2 | exact h2.symm | exact fun h' => h2 h'.symm), (by first | exact h3 | exact h3.symm | exact fun h' => h3 h'.symm), (by first | exact h4 | exact h4.symm | exact fun h' => h4 h'.symm), (by first | exact h5 | exact h5.symm | exact fun h' => h5 h'.symm), (by first | exact h6 | exact h6.symm | exact fun h' => h6 h'.symm)⟩⟩
  · -- p 0231
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
    exact ⟨w0, w2, w3, w1, e02, e03, e01, e23, e12.symm, e13.symm,
      cov _ _ _ _ hcov (by simp) (by simp) (by simp) (by simp),
      Or.inl ⟨(by first | exact h1 | exact h1.symm | exact fun h' => h1 h'.symm), (by first | exact h2 | exact h2.symm | exact fun h' => h2 h'.symm), (by first | exact h3 | exact h3.symm | exact fun h' => h3 h'.symm), (by first | exact h4 | exact h4.symm | exact fun h' => h4 h'.symm), (by first | exact h5 | exact h5.symm | exact fun h' => h5 h'.symm), (by first | exact h6 | exact h6.symm | exact fun h' => h6 h'.symm)⟩⟩
  · -- p 0312
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
    exact ⟨w0, w3, w1, w2, e03, e01, e02, e13.symm, e23.symm, e12,
      cov _ _ _ _ hcov (by simp) (by simp) (by simp) (by simp),
      Or.inl ⟨(by first | exact h1 | exact h1.symm | exact fun h' => h1 h'.symm), (by first | exact h2 | exact h2.symm | exact fun h' => h2 h'.symm), (by first | exact h3 | exact h3.symm | exact fun h' => h3 h'.symm), (by first | exact h4 | exact h4.symm | exact fun h' => h4 h'.symm), (by first | exact h5 | exact h5.symm | exact fun h' => h5 h'.symm), (by first | exact h6 | exact h6.symm | exact fun h' => h6 h'.symm)⟩⟩
  · -- p 0321
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
    exact ⟨w0, w3, w2, w1, e03, e02, e01, e23.symm, e13.symm, e12.symm,
      cov _ _ _ _ hcov (by simp) (by simp) (by simp) (by simp),
      Or.inl ⟨(by first | exact h1 | exact h1.symm | exact fun h' => h1 h'.symm), (by first | exact h2 | exact h2.symm | exact fun h' => h2 h'.symm), (by first | exact h3 | exact h3.symm | exact fun h' => h3 h'.symm), (by first | exact h4 | exact h4.symm | exact fun h' => h4 h'.symm), (by first | exact h5 | exact h5.symm | exact fun h' => h5 h'.symm), (by first | exact h6 | exact h6.symm | exact fun h' => h6 h'.symm)⟩⟩
  · -- p 1023
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
    exact ⟨w1, w0, w2, w3, e01.symm, e12, e13, e02, e03, e23,
      cov _ _ _ _ hcov (by simp) (by simp) (by simp) (by simp),
      Or.inl ⟨(by first | exact h1 | exact h1.symm | exact fun h' => h1 h'.symm), (by first | exact h2 | exact h2.symm | exact fun h' => h2 h'.symm), (by first | exact h3 | exact h3.symm | exact fun h' => h3 h'.symm), (by first | exact h4 | exact h4.symm | exact fun h' => h4 h'.symm), (by first | exact h5 | exact h5.symm | exact fun h' => h5 h'.symm), (by first | exact h6 | exact h6.symm | exact fun h' => h6 h'.symm)⟩⟩
  · -- p 1032
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
    exact ⟨w1, w0, w3, w2, e01.symm, e13, e12, e03, e02, e23.symm,
      cov _ _ _ _ hcov (by simp) (by simp) (by simp) (by simp),
      Or.inl ⟨(by first | exact h1 | exact h1.symm | exact fun h' => h1 h'.symm), (by first | exact h2 | exact h2.symm | exact fun h' => h2 h'.symm), (by first | exact h3 | exact h3.symm | exact fun h' => h3 h'.symm), (by first | exact h4 | exact h4.symm | exact fun h' => h4 h'.symm), (by first | exact h5 | exact h5.symm | exact fun h' => h5 h'.symm), (by first | exact h6 | exact h6.symm | exact fun h' => h6 h'.symm)⟩⟩
  · -- p 1203
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
    exact ⟨w1, w2, w0, w3, e12, e01.symm, e13, e02.symm, e23, e03,
      cov _ _ _ _ hcov (by simp) (by simp) (by simp) (by simp),
      Or.inl ⟨(by first | exact h1 | exact h1.symm | exact fun h' => h1 h'.symm), (by first | exact h2 | exact h2.symm | exact fun h' => h2 h'.symm), (by first | exact h3 | exact h3.symm | exact fun h' => h3 h'.symm), (by first | exact h4 | exact h4.symm | exact fun h' => h4 h'.symm), (by first | exact h5 | exact h5.symm | exact fun h' => h5 h'.symm), (by first | exact h6 | exact h6.symm | exact fun h' => h6 h'.symm)⟩⟩
  · -- p 1302
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
    exact ⟨w1, w3, w0, w2, e13, e01.symm, e12, e03.symm, e23.symm, e02,
      cov _ _ _ _ hcov (by simp) (by simp) (by simp) (by simp),
      Or.inl ⟨(by first | exact h1 | exact h1.symm | exact fun h' => h1 h'.symm), (by first | exact h2 | exact h2.symm | exact fun h' => h2 h'.symm), (by first | exact h3 | exact h3.symm | exact fun h' => h3 h'.symm), (by first | exact h4 | exact h4.symm | exact fun h' => h4 h'.symm), (by first | exact h5 | exact h5.symm | exact fun h' => h5 h'.symm), (by first | exact h6 | exact h6.symm | exact fun h' => h6 h'.symm)⟩⟩
  · -- p 2013
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
    exact ⟨w2, w0, w1, w3, e02.symm, e12.symm, e23, e01, e03, e13,
      cov _ _ _ _ hcov (by simp) (by simp) (by simp) (by simp),
      Or.inl ⟨(by first | exact h1 | exact h1.symm | exact fun h' => h1 h'.symm), (by first | exact h2 | exact h2.symm | exact fun h' => h2 h'.symm), (by first | exact h3 | exact h3.symm | exact fun h' => h3 h'.symm), (by first | exact h4 | exact h4.symm | exact fun h' => h4 h'.symm), (by first | exact h5 | exact h5.symm | exact fun h' => h5 h'.symm), (by first | exact h6 | exact h6.symm | exact fun h' => h6 h'.symm)⟩⟩
  · -- p 2103
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
    exact ⟨w2, w1, w0, w3, e12.symm, e02.symm, e23, e01.symm, e13, e03,
      cov _ _ _ _ hcov (by simp) (by simp) (by simp) (by simp),
      Or.inl ⟨(by first | exact h1 | exact h1.symm | exact fun h' => h1 h'.symm), (by first | exact h2 | exact h2.symm | exact fun h' => h2 h'.symm), (by first | exact h3 | exact h3.symm | exact fun h' => h3 h'.symm), (by first | exact h4 | exact h4.symm | exact fun h' => h4 h'.symm), (by first | exact h5 | exact h5.symm | exact fun h' => h5 h'.symm), (by first | exact h6 | exact h6.symm | exact fun h' => h6 h'.symm)⟩⟩
  · -- s 0123
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
    exact ⟨w0, w1, w2, w3, e01, e02, e03, e12, e13, e23,
      cov _ _ _ _ hcov (by simp) (by simp) (by simp) (by simp),
      Or.inr ⟨(by first | exact h1 | exact h1.symm | exact fun h' => h1 h'.symm), (by first | exact h2 | exact h2.symm | exact fun h' => h2 h'.symm), (by first | exact h3 | exact h3.symm | exact fun h' => h3 h'.symm), (by first | exact h4 | exact h4.symm | exact fun h' => h4 h'.symm), (by first | exact h5 | exact h5.symm | exact fun h' => h5 h'.symm), (by first | exact h6 | exact h6.symm | exact fun h' => h6 h'.symm)⟩⟩
  · -- s 1023
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
    exact ⟨w1, w0, w2, w3, e01.symm, e12, e13, e02, e03, e23,
      cov _ _ _ _ hcov (by simp) (by simp) (by simp) (by simp),
      Or.inr ⟨(by first | exact h1 | exact h1.symm | exact fun h' => h1 h'.symm), (by first | exact h2 | exact h2.symm | exact fun h' => h2 h'.symm), (by first | exact h3 | exact h3.symm | exact fun h' => h3 h'.symm), (by first | exact h4 | exact h4.symm | exact fun h' => h4 h'.symm), (by first | exact h5 | exact h5.symm | exact fun h' => h5 h'.symm), (by first | exact h6 | exact h6.symm | exact fun h' => h6 h'.symm)⟩⟩
  · -- s 2013
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
    exact ⟨w2, w0, w1, w3, e02.symm, e12.symm, e23, e01, e03, e13,
      cov _ _ _ _ hcov (by simp) (by simp) (by simp) (by simp),
      Or.inr ⟨(by first | exact h1 | exact h1.symm | exact fun h' => h1 h'.symm), (by first | exact h2 | exact h2.symm | exact fun h' => h2 h'.symm), (by first | exact h3 | exact h3.symm | exact fun h' => h3 h'.symm), (by first | exact h4 | exact h4.symm | exact fun h' => h4 h'.symm), (by first | exact h5 | exact h5.symm | exact fun h' => h5 h'.symm), (by first | exact h6 | exact h6.symm | exact fun h' => h6 h'.symm)⟩⟩
  · -- s 3012
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
    exact ⟨w3, w0, w1, w2, e03.symm, e13.symm, e23.symm, e01, e02, e12,
      cov _ _ _ _ hcov (by simp) (by simp) (by simp) (by simp),
      Or.inr ⟨(by first | exact h1 | exact h1.symm | exact fun h' => h1 h'.symm), (by first | exact h2 | exact h2.symm | exact fun h' => h2 h'.symm), (by first | exact h3 | exact h3.symm | exact fun h' => h3 h'.symm), (by first | exact h4 | exact h4.symm | exact fun h' => h4 h'.symm), (by first | exact h5 | exact h5.symm | exact fun h' => h5 h'.symm), (by first | exact h6 | exact h6.symm | exact fun h' => h6 h'.symm)⟩⟩


lemma embed4 {V : Type} (T : SimpleGraph W) (G : SimpleGraph V) (a b c d : W)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hcov : ∀ w, w = a ∨ w = b ∨ w = c ∨ w = d)
    (x y z t : V) (xy : x ≠ y) (xz : x ≠ z) (xt : x ≠ t) (yz : y ≠ z) (yt : y ≠ t) (zt : z ≠ t)
    (i1 : G.Adj x y ↔ T.Adj a b) (i2 : G.Adj x z ↔ T.Adj a c) (i3 : G.Adj x t ↔ T.Adj a d)
    (i4 : G.Adj y z ↔ T.Adj b c) (i5 : G.Adj y t ↔ T.Adj b d) (i6 : G.Adj z t ↔ T.Adj c d) :
    T.IsIndContained G := by
  classical
  let φ : W → V := fun w => if w = a then x else if w = b then y else if w = c then z else t
  have ea : φ a = x := by simp [φ]
  have eb : φ b = y := by simp [φ, hab.symm]
  have ec : φ c = z := by simp [φ, hac.symm, hbc.symm]
  have ed : φ d = t := by simp [φ, had.symm, hbd.symm, hcd.symm]
  have j1 : G.Adj y x ↔ T.Adj b a := by rw [G.adj_comm, T.adj_comm]; exact i1
  have j2 : G.Adj z x ↔ T.Adj c a := by rw [G.adj_comm, T.adj_comm]; exact i2
  have j3 : G.Adj t x ↔ T.Adj d a := by rw [G.adj_comm, T.adj_comm]; exact i3
  have j4 : G.Adj z y ↔ T.Adj c b := by rw [G.adj_comm, T.adj_comm]; exact i4
  have j5 : G.Adj t y ↔ T.Adj d b := by rw [G.adj_comm, T.adj_comm]; exact i5
  have j6 : G.Adj t z ↔ T.Adj d c := by rw [G.adj_comm, T.adj_comm]; exact i6
  have hinj : Function.Injective φ := by
    intro w1 w2
    rcases hcov w1 with h1 | h1 | h1 | h1 <;> rcases hcov w2 with h2 | h2 | h2 | h2 <;>
      simp only [h1, h2, ea, eb, ec, ed] <;>
      simp [xy, xz, xt, yz, yt, zt, xy.symm, xz.symm, xt.symm, yz.symm, yt.symm, zt.symm]
  refine ⟨⟨⟨φ, hinj⟩, ?_⟩⟩
  intro w1 w2
  simp only [Function.Embedding.coeFn_mk]
  rcases hcov w1 with h1 | h1 | h1 | h1 <;> rcases hcov w2 with h2 | h2 | h2 | h2 <;>
    rw [h1, h2] <;> simp only [ea, eb, ec, ed] <;>
    first
    | exact i1 | exact i2 | exact i3 | exact i4 | exact i5 | exact i6
    | exact j1 | exact j2 | exact j3 | exact j4 | exact j5 | exact j6
    | simp

theorem h1_proof : ∀ (W : Type) [Fintype W] (T : SimpleGraph W), T.IsTree → Fintype.card W = 4 →
    ∃ f : ℕ → ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
      ¬ T.IsIndContained G → G.chromaticNumber ≤ (f G.cliqueNum : ℕ∞) := by
  intro W _ T hT hcard
  let e := Fintype.equivFinOfCardEq hcard
  have hinj : ∀ i j : Fin 4, i ≠ j → e.symm i ≠ e.symm j := fun i j h h' => h (e.symm.injective h')
  have hfin : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  have hcov : ∀ w, w = e.symm 0 ∨ w = e.symm 1 ∨ w = e.symm 2 ∨ w = e.symm 3 := by
    intro w
    rcases hfin (e w) with h | h | h | h
    · exact Or.inl (by rw [← h]; simp)
    · exact Or.inr (Or.inl (by rw [← h]; simp))
    · exact Or.inr (Or.inr (Or.inl (by rw [← h]; simp)))
    · exact Or.inr (Or.inr (Or.inr (by rw [← h]; simp)))
  obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, hcv, hshape⟩ :=
    classify_aux T hT (e.symm 0) (e.symm 1) (e.symm 2) (e.symm 3) hcov
      (hinj 0 1 (by decide)) (hinj 0 2 (by decide)) (hinj 0 3 (by decide))
      (hinj 1 2 (by decide)) (hinj 1 3 (by decide)) (hinj 2 3 (by decide))
  rcases hshape with ⟨t1, t2, t3, t4, t5, t6⟩ | ⟨t1, t2, t3, t4, t5, t6⟩
  · refine ⟨fP, fun V _ G hfree => ?_⟩
    have hP : NoP4 G := by
      intro x y z u g1 g2 g3 g4 g5 g6
      have xz : x ≠ z := fun h => by subst h; exact g6 g3
      have yu : y ≠ u := fun h => by subst h; exact g6 g1
      have xu : x ≠ u := fun h => by subst h; exact g4 g3.symm
      exact hfree (embed4 T G a b c d hab hac had hbc hbd hcd hcv x y z u g1.ne xz xu g2.ne yu g3.ne
        (iff_of_true g1 t1) (iff_of_false g4 t4) (iff_of_false g6 t6) (iff_of_true g2 t2)
        (iff_of_false g5 t5) (iff_of_true g3 t3))
    exact chrom_of_col G _ (p4_col G hP _ _ (cb_univ G))
  · refine ⟨fun k => gR k + 1, fun V _ G hfree => ?_⟩
    have hC : NoClaw G := by
      intro c' x y z g1 g2 g3 xy xz yz g4 g5 g6
      exact hfree (embed4 T G a b c d hab hac had hbc hbd hcd hcv c' x y z g1.ne g2.ne g3.ne
        xy xz yz (iff_of_true g1 t1) (iff_of_true g2 t2) (iff_of_true g3 t3) (iff_of_false g4 t4)
        (iff_of_false g5 t5) (iff_of_false g6 t6))
    exact chrom_of_col G _ (claw_col G hC _ _ (cb_univ G))

end F2ChiB

theorem OMA.solution : OMA.R_opg_graphs_with_a_forbidden_induced_tree_are_chi_bounded_R1.H1 := by
  intro W _ T hT hc
  exact F2ChiB.h1_proof W T hT hc
