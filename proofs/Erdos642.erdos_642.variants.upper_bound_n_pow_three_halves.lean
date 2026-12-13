import FormalConjectures.ErdosProblems.«642»

/-! Shortened proof of the Chen–Erdős–Staton bound f(n) = O(n^(3/2)) for Erdős Problem 642.

Argument (reused from the incumbent proof, credited to @senamakel): if a graph has more than
2(⌊√n⌋+1)·n edges, maximising e(S) - δ|S| over vertex sets gives a set S in which every vertex has
at least δ = 2(⌊√n⌋+1) neighbours; a longest path in S (encoded as `IsP`), its rotations (`rot`)
at neighbours of the endpoint, the farthest neighbour index J and the double count of the pairs
(rotated endpoint, neighbour) give a cycle with δ² ≤ 2(chords + length), contradicting chords <
length ≤ n. All of this (IsP, ext_lemma, rot and its lemmas, core, edges_le, the final real
estimate) is the incumbent's.

New here: the cycle is built from an upward walk `wk` (via `Walk.concat`) whose support is
`(List.range (k+1)).map g`, so path-ness is `List.Nodup.map_on` and cycle-ness follows from
`Walk.isCycle_iff_isPath_tail_and_le_length`, removing the edge-membership lemmas; J ≥ 2 comes
from E ⊆ [1, J]; chords and cycle edges are counted in one `Set.ncard` union bound; the cycle
length bound uses `IsPath.length_lt`; the final step uses `Erdos642.exists_maxEdges`. -/

open Finset

namespace OMA642

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V)

def IsP (S : Finset V) (m : ℕ) (f : ℕ → V) : Prop :=
  (∀ k ≤ m, f k ∈ S) ∧ (∀ k < m, G.Adj (f k) (f (k + 1))) ∧
    (∀ a ≤ m, ∀ b ≤ m, f a = f b → a = b)

def wk (g : ℕ → V) : (k : ℕ) → (∀ j < k, G.Adj (g j) (g (j + 1))) → G.Walk (g 0) (g k)
  | 0, _ => .nil
  | k + 1, h => (wk g k fun j hj => h j (by omega)).concat (h k (by omega))

variable {G}

lemma wk_supp (g : ℕ → V) : ∀ k h, (wk G g k h).support = (List.range (k + 1)).map g
  | 0, _ => rfl
  | k + 1, h => by simp [wk, wk_supp g k, List.range_succ, SimpleGraph.Walk.support_concat]

lemma wk_len (g : ℕ → V) : ∀ k h, (wk G g k h).length = k
  | 0, _ => rfl
  | k + 1, h => by simp [wk, wk_len g k]

lemma ext_lemma {S : Finset V} {M : ℕ} {f : ℕ → V} (hf : IsP G S M f)
    (hmax : ∀ g, ¬ IsP G S (M + 1) g) :
    ∀ w ∈ S, G.Adj (f 0) w → ∃ k ≤ M, f k = w := by
  intro w hw hadj
  by_contra hc
  push Not at hc
  obtain ⟨h1, h2, h3⟩ := hf
  apply hmax (fun k => if k = 0 then w else f (k - 1))
  refine ⟨?_, ?_, ?_⟩
  · intro k hk
    dsimp only
    split_ifs
    · exact hw
    · exact h1 _ (by omega)
  · intro k hk
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · simpa using hadj.symm
    · simp only [show k ≠ 0 by omega, show k + 1 ≠ 0 by omega, if_false]
      have := h2 (k - 1) (by omega)
      rwa [show k - 1 + 1 = k + 1 - 1 by omega] at this
  · intro a ha b hb hab
    by_cases ha0 : a = 0 <;> by_cases hb0 : b = 0
    · omega
    · simp only [ha0, hb0, if_true, if_false] at hab
      exact absurd hab.symm (hc _ (by omega))
    · simp only [ha0, hb0, if_true, if_false] at hab
      exact absurd hab (hc _ (by omega))
    · simp only [ha0, hb0, if_false] at hab
      have := h3 _ (by omega) _ (by omega) hab
      omega

/-- rotation of a path at a neighbour `f i` of the endpoint `f 0` -/
def rot (f : ℕ → V) (i : ℕ) : ℕ → V := fun k => if k < i then f (i - 1 - k) else f k

lemma rot_isP {S : Finset V} {M : ℕ} {f : ℕ → V} (hf : IsP G S M f) {i : ℕ}
    (hiM : i ≤ M) (hadj : G.Adj (f 0) (f i)) : IsP G S M (rot f i) := by
  obtain ⟨h1, h2, h3⟩ := hf
  refine ⟨?_, ?_, ?_⟩
  · intro k hk
    unfold rot; split_ifs
    · exact h1 _ (by omega)
    · exact h1 _ hk
  · intro k hk
    unfold rot
    by_cases hk1 : k + 1 < i
    · rw [if_pos (by omega), if_pos hk1]
      have := h2 (i - 1 - (k + 1)) (by omega)
      rw [show i - 1 - (k + 1) + 1 = i - 1 - k by omega] at this
      exact this.symm
    · by_cases hk2 : k + 1 = i
      · rw [if_pos (by omega), if_neg (by omega), show i - 1 - k = 0 by omega, hk2]
        exact hadj
      · rw [if_neg (by omega), if_neg (by omega)]
        exact h2 k hk
  · intro a ha b hb hab
    unfold rot at hab
    split_ifs at hab <;> have := h3 _ (by omega) _ (by omega) hab <;> omega

lemma rot_image {f : ℕ → V} {i M : ℕ} (hiM : i ≤ M) :
    ∀ k ≤ M, ∃ k' ≤ M, rot f i k = f k' := by
  intro k hk
  unfold rot
  split_ifs
  · exact ⟨i - 1 - k, by omega, rfl⟩
  · exact ⟨k, hk, rfl⟩


lemma rot_zero {f : ℕ → V} {i : ℕ} (hi : 1 ≤ i) : rot f i 0 = f (i - 1) := by
  simp [rot, show 0 < i by omega]

lemma rot_ge {f : ℕ → V} {i k : ℕ} (hk : i ≤ k) : rot f i k = f k := by
  simp [rot, show ¬ k < i by omega]

lemma rot_surj {f : ℕ → V} {i J : ℕ} (hiJ : i ≤ J) :
    ∀ t ≤ J, ∃ j ≤ J, rot f i j = f t := by
  intro t ht
  by_cases h : t < i
  · refine ⟨i - 1 - t, by omega, ?_⟩
    simp [rot, show i - 1 - t < i by omega, show i - 1 - (i - 1 - t) = t by omega]
  · exact ⟨t, ht, rot_ge (by omega)⟩

theorem core [Fintype V] [DecidableRel G.Adj] (S : Finset V) (δ : ℕ) (hδ2 : 2 ≤ δ)
    (hne : S.Nonempty) (hdeg : ∀ v ∈ S, δ ≤ #(S.filter (G.Adj v))) :
    ∃ u, ∃ c : G.Walk u u, c.IsCycle ∧
      δ * δ ≤ 2 * ({e | c.IsChord e}.ncard + c.length) := by
  classical
  -- a longest path in S
  obtain ⟨v0, hv0⟩ := hne
  have hex0 : ∃ f, IsP G S 0 f :=
    ⟨fun _ => v0, fun _ _ => hv0, fun k hk => absurd hk (by omega), fun a ha b hb _ => by omega⟩
  have hbound : ∀ m f, IsP G S m f → m + 1 ≤ #S := by
    intro m f hf
    have := Finset.card_le_card_of_injOn f (s := range (m + 1)) (t := S)
      (fun k hk => hf.1 k (by simp at hk; omega))
      (fun a ha b hb hab => hf.2.2 a (by simp at ha; omega) b (by simp at hb; omega) hab)
    simpa using this
  set M := Nat.findGreatest (fun m => ∃ f, IsP G S m f) #S with hMdef
  have hMspec := Nat.findGreatest_spec (P := fun m => ∃ f, IsP G S m f) (m := 0) (n := #S)
    (Nat.zero_le _) hex0
  rw [← hMdef] at hMspec
  obtain ⟨f, hf⟩ := hMspec
  have hmax : ∀ g, ¬ IsP G S (M + 1) g := by
    intro g hg
    have h1 := hbound _ _ hg
    have h2 : M + 1 ≤ M := Nat.le_findGreatest (by omega) ⟨g, hg⟩
    omega
  obtain ⟨hfS, hfadj, hfinj⟩ := hf
  -- neighbours of endpoints of rotated paths lie on the path
  have hnbr : ∀ i, 1 ≤ i → i ≤ M → G.Adj (f 0) (f i) →
      ∀ w ∈ S, G.Adj (f (i - 1)) w → ∃ k ≤ M, f k = w := by
    intro i hi1 hiM hadj w hw hw'
    have hr := rot_isP ⟨hfS, hfadj, hfinj⟩ hiM hadj
    obtain ⟨k', hk', hk'w⟩ := ext_lemma hr hmax w hw (by rw [rot_zero hi1]; exact hw')
    obtain ⟨k'', hk'', he⟩ := rot_image (f := f) hiM k' hk'
    exact ⟨k'', hk'', he ▸ hk'w⟩
  have hnbr0 : ∀ w ∈ S, G.Adj (f 0) w → ∃ k ≤ M, f k = w :=
    ext_lemma ⟨hfS, hfadj, hfinj⟩ hmax
  -- the index set of neighbours of f 0
  set E := (range (M + 1)).filter (fun i => 1 ≤ i ∧ G.Adj (f 0) (f i)) with hEdef
  have hE_card : δ ≤ #E := by
    refine (hdeg _ (hfS 0 (by omega))).trans ?_
    calc #(S.filter (G.Adj (f 0))) ≤ #(E.image f) := by
          refine Finset.card_le_card (fun w hw => ?_)
          rw [Finset.mem_filter] at hw
          obtain ⟨k, hk, rfl⟩ := hnbr0 w hw.1 hw.2
          have hk0 : k ≠ 0 := by rintro rfl; exact G.irrefl hw.2
          exact Finset.mem_image.2 ⟨k, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega),
            by omega, hw.2⟩, rfl⟩
      _ ≤ #E := Finset.card_image_le
  have hEmem : ∀ i ∈ E, 1 ≤ i ∧ i ≤ M ∧ G.Adj (f 0) (f i) := by
    intro i hi
    simp only [hEdef, Finset.mem_filter, Finset.mem_range] at hi
    exact ⟨hi.2.1, by omega, hi.2.2⟩
  have hM1 : 1 ≤ M := by
    obtain ⟨i, hi⟩ := Finset.card_pos.1 (by omega : 0 < #E)
    have := hEmem i hi; omega
  -- the farthest neighbour index J
  set Pairs := (E ×ˢ range (M + 1)).filter (fun p => G.Adj (f (p.1 - 1)) (f p.2)) with hPdef
  have hPmem : ∀ i ∈ E, (i, i) ∈ Pairs := by
    intro i hi
    obtain ⟨h1, h2, _⟩ := hEmem i hi
    simp only [hPdef, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    refine ⟨⟨hi, by omega⟩, ?_⟩
    have := hfadj (i - 1) (by omega)
    rwa [show i - 1 + 1 = i by omega] at this
  have hPne : Pairs.Nonempty := by
    obtain ⟨i, hi⟩ := Finset.card_pos.1 (by omega : 0 < #E)
    exact ⟨_, hPmem i hi⟩
  obtain ⟨⟨i0, J⟩, hp, hmaxJ⟩ := Finset.exists_max_image Pairs (fun p => p.2) hPne
  simp only [hPdef, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
  obtain ⟨⟨hi0E, hJM⟩, hadjJ⟩ := hp
  obtain ⟨hi01, hi0M, hi0adj⟩ := hEmem i0 hi0E
  have hJall : ∀ i ∈ E, ∀ k ≤ M, G.Adj (f (i - 1)) (f k) → k ≤ J := by
    intro i hi k hk hadj
    have : (i, k) ∈ Pairs := by
      simp only [hPdef, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      exact ⟨⟨hi, by omega⟩, hadj⟩
    exact hmaxJ _ this
  have hi0J : i0 ≤ J := hmaxJ _ (hPmem i0 hi0E)
  have hJ2 : 2 ≤ J := by
    have := Finset.card_le_card (show E ⊆ Icc 1 J from fun i hi => by
      have := hEmem i hi; have : i ≤ J := hmaxJ _ (hPmem i hi); simp only [Finset.mem_Icc]; omega)
    simp at this; omega
  set g := rot f i0
  obtain ⟨-, hgadj, hginj⟩ := rot_isP ⟨hfS, hfadj, hfinj⟩ hi0M hi0adj
  have hadjc : G.Adj (g J) (g 0) := by
    rw [show g 0 = f (i0 - 1) from rot_zero hi01, show g J = f J from rot_ge hi0J]
    exact hadjJ.symm
  set c : G.Walk (g J) (g J) := .cons hadjc (wk G g J fun j hj => hgadj j (by omega)) with hcdef
  have hcyc : c.IsCycle := SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length.2 ⟨by
      rw [hcdef, SimpleGraph.Walk.tail_cons]
      refine (SimpleGraph.Walk.isPath_copy _ _ _).2 ?_
      rw [SimpleGraph.Walk.isPath_def, wk_supp]
      exact List.nodup_range.map_on fun a ha b hb => hginj a (by simp at ha; omega) b
        (by simp at hb; omega),
    by rw [hcdef, SimpleGraph.Walk.length_cons, wk_len]; omega⟩
  have hcsupp : ∀ t ≤ J, f t ∈ c.support := by
    intro t ht
    obtain ⟨j, hj, hjt⟩ := rot_surj (f := f) hi0J t ht
    rw [hcdef, SimpleGraph.Walk.support_cons, wk_supp]
    exact List.mem_cons_of_mem _ (List.mem_map.2 ⟨j, List.mem_range.2 (by omega), hjt⟩)
  refine ⟨g J, c, hcyc, ?_⟩
  -- double counting
  set D := E.sigma (fun i => S.filter (G.Adj (f (i - 1)))) with hDdef
  set φ : (Σ _ : ℕ, V) → Sym2 V := fun p => s(f (p.1 - 1), p.2) with hφdef
  have hD : δ * δ ≤ #D := by
    rw [hDdef, Finset.card_sigma]
    calc δ * δ ≤ #E * δ := Nat.mul_le_mul_right _ hE_card
      _ = ∑ _i ∈ E, δ := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum (fun i hi => hdeg _ (hfS _ (by have := hEmem i hi; omega)))
  have hfib : #D ≤ 2 * #(D.image φ) := by
    refine Finset.card_le_mul_card_image (f := φ) D 2 (fun e he => ?_)
    obtain ⟨p0, hp0, rfl⟩ := Finset.mem_image.1 he
    refine (Finset.card_le_card_of_injOn (fun p => p.2) (t := {f (p0.1 - 1), p0.2})
      ?_ ?_).trans (Finset.card_le_two)
    · intro p hp
      rw [Finset.coe_filter] at hp
      obtain ⟨-, hpe⟩ := hp
      simp only [hφdef] at hpe
      have : p.2 ∈ s(f (p0.1 - 1), p0.2) := by rw [← hpe]; exact Sym2.mem_mk_right _ _
      rw [Sym2.mem_iff] at this
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact this
    · intro p hp q hq hpq
      rw [Finset.coe_filter] at hp hq
      obtain ⟨hpD, hpe⟩ := hp
      obtain ⟨hqD, hqe⟩ := hq
      simp only at hpq
      have hpq' : s(f (p.1 - 1), p.2) = s(f (q.1 - 1), q.2) := by
        simp only [hφdef] at hpe hqe; rw [hpe, hqe]
      rw [hpq, Sym2.congr_left] at hpq'
      rw [hDdef, Finset.mem_sigma] at hpD hqD
      have h1 := hEmem _ hpD.1
      have h2 := hEmem _ hqD.1
      have := hfinj _ (by omega) _ (by omega) hpq'
      have hp1 : p.1 = q.1 := by omega
      exact Sigma.ext hp1 (heq_of_eq hpq)
  -- the image is made of chords or cycle edges
  have hCh : #(D.image φ) ≤ {e | c.IsChord e}.ncard + c.length := by
    rw [← Set.ncard_coe_finset, ← c.length_edges]
    refine (Set.ncard_le_ncard (t := {e | c.IsChord e} ∪ ↑c.edges.toFinset) (fun e he => ?_)
      (Set.toFinite _)).trans ((Set.ncard_union_le _ _).trans (by
        rw [Set.ncard_coe_finset]; exact Nat.add_le_add_left (List.toFinset_card_le _) _))
    by_cases hnot : e ∈ c.edges
    · exact Or.inr (List.mem_toFinset.2 hnot)
    left
    obtain ⟨⟨i, w⟩, hpD, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 he)
    simp only [hDdef, Finset.mem_sigma, Finset.mem_filter] at hpD
    obtain ⟨hiE, hwS, hadj⟩ := hpD
    obtain ⟨hi1, hiM, hi0⟩ := hEmem i hiE
    obtain ⟨k, hkM, rfl⟩ := hnbr i hi1 hiM hi0 w hwS hadj
    have hiJ : i ≤ J := hmaxJ _ (hPmem i hiE)
    show c.IsChord s(f (i - 1), f k)
    rw [SimpleGraph.Walk.isChord_sym2Mk]
    exact ⟨hadj, hnot, hcsupp _ (by omega), hcsupp _ (hJall i hiE k hkM hadj)⟩
  omega


theorem edges_le [Fintype V] (G : SimpleGraph V)
    (hG : ∀ (v : V) (c : G.Walk v v), c.IsCycle → {e : Sym2 V | c.IsChord e}.ncard < c.length) :
    G.edgeSet.ncard ≤ 2 * (Nat.sqrt (Fintype.card V) + 1) * Fintype.card V := by
  classical
  set δ := 2 * (Nat.sqrt (Fintype.card V) + 1) with hδ
  set n := Fintype.card V with hn
  by_contra hcon
  push Not at hcon
  rw [← G.coe_edgeFinset, Set.ncard_coe_finset] at hcon
  -- edges inside a set
  let eS : Finset V → ℕ := fun S => #(G.edgeFinset.filter (fun e => ∀ v ∈ e, v ∈ S))
  let obj : Finset V → ℤ := fun S => (eS S : ℤ) - δ * #S
  obtain ⟨S, -, hSmax⟩ := Finset.exists_max_image (univ : Finset V).powerset obj
    ⟨univ, Finset.mem_powerset.2 subset_rfl⟩
  have huniv : obj univ ≥ 1 := by
    have : eS univ = #G.edgeFinset := by
      simp only [eS]; congr 1; ext e; simp
    simp only [obj, this, Finset.card_univ, ← hn]
    linarith [(by exact_mod_cast hcon : (δ * n : ℤ) < #G.edgeFinset)]
  have hS1 : obj S ≥ 1 := le_trans huniv (hSmax univ (Finset.mem_powerset.2 subset_rfl))
  have hSne : S.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    have : eS ∅ = 0 := by
      simp only [eS, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro e he hall
      induction e using Sym2.ind with
      | _ a b => exact absurd (hall a (Sym2.mem_mk_left a b)) (by simp)
    simp [obj, this] at hS1
  have hdeg : ∀ v ∈ S, δ ≤ #(S.filter (G.Adj v)) := by
    intro v hv
    by_contra hlt
    push Not at hlt
    have hsplit : eS S ≤ eS (S.erase v) + #(S.filter (G.Adj v)) := by
      have hsub : G.edgeFinset.filter (fun e => ∀ u ∈ e, u ∈ S) ⊆
          G.edgeFinset.filter (fun e => ∀ u ∈ e, u ∈ S.erase v) ∪
            (S.filter (G.Adj v)).image (fun w => s(v, w)) := by
        intro e he
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_image, Finset.mem_erase] at he ⊢
        by_cases hve : v ∈ e
        · obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.1 hve
          exact Or.inr ⟨w, ⟨he.2 w (Sym2.mem_mk_right v w), by simpa using he.1⟩, rfl⟩
        · exact Or.inl ⟨he.1, fun u hu => ⟨by rintro rfl; exact hve hu, he.2 u hu⟩⟩
      exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
        (Nat.add_le_add_left Finset.card_image_le _))
    have hmax := hSmax (S.erase v) (Finset.mem_powerset.2 (Finset.subset_univ _))
    simp only [obj] at hmax
    rw [Finset.card_erase_of_mem hv] at hmax
    have hS0 : 1 ≤ #S := Finset.card_pos.2 hSne
    push_cast [hS0] at hmax
    have : (eS S : ℤ) ≤ eS (S.erase v) + #(S.filter (G.Adj v)) := by exact_mod_cast hsplit
    have : (#(S.filter (G.Adj v)) : ℤ) < δ := by exact_mod_cast hlt
    linarith
  have hδ2 : 2 ≤ δ := by omega
  obtain ⟨u, c, hc, hineq⟩ := core (G := G) S δ hδ2 hSne hdeg
  have hlt := hG u c hc
  have hlen : c.length ≤ n := by
    have := hc.isPath_tail.length_lt
    rw [SimpleGraph.Walk.length_tail] at this
    omega
  have hsq : n < (Nat.sqrt n + 1) * (Nat.sqrt n + 1) := Nat.lt_succ_sqrt n
  have : δ * δ = 4 * ((Nat.sqrt n + 1) * (Nat.sqrt n + 1)) := by rw [hδ]; ring
  nlinarith

end OMA642

theorem OMA.solution : type_of% @Erdos642.erdos_642.variants.upper_bound_n_pow_three_halves := by
  refine Asymptotics.IsBigO.of_bound 4 ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  obtain ⟨G, hG, he⟩ := Erdos642.exists_maxEdges n
  have hle := OMA642.edges_le G hG
  rw [he, Fintype.card_fin] at hle
  have hs : ((Nat.sqrt n : ℕ) : ℝ) ≤ Real.sqrt n := Real.nat_sqrt_le_real_sqrt
  have h1 : (1 : ℝ) ≤ Real.sqrt n := Real.one_le_sqrt.2 (by exact_mod_cast hn)
  have hpow : (n : ℝ) ^ (3 / 2 : ℝ) = n * Real.sqrt n := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add' n.cast_nonneg (by norm_num),
      Real.rpow_one, Real.sqrt_eq_rpow]
  have hR : (Erdos642.maxEdges n : ℝ) ≤ 2 * ((Nat.sqrt n : ℝ) + 1) * n := by exact_mod_cast hle
  rw [Real.norm_natCast, hpow, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right hs n.cast_nonneg, mul_le_mul_of_nonneg_right h1 n.cast_nonneg]
