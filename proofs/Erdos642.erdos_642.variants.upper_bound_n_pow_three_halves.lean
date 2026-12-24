import FormalConjectures.ErdosProblems.«642»

section
open Finset

private def IsP {V : Type*} (G : SimpleGraph V) (S : Finset V) (m : ℕ) (f : ℕ → V) : Prop :=
  (∀ k ≤ m, f k ∈ S) ∧ (∀ k < m, G.Adj (f k) (f (k + 1))) ∧ (∀ a ≤ m, ∀ b ≤ m, f a = f b → a = b)

private def wk {V : Type*} (G : SimpleGraph V) (g : ℕ → V) : (k : ℕ) → (∀ j < k, G.Adj (g j) (g (j + 1))) → G.Walk (g 0) (g k)
  | 0, _ => .nil
  | k + 1, h => (wk G g k fun j hj => h j (by omega)).concat (h k (by omega))

private lemma wk_supp {V : Type*} (G : SimpleGraph V) (g : ℕ → V) : ∀ k h, (wk G g k h).support = (List.range (k + 1)).map g
  | 0, _ => rfl
  | k + 1, _ => by simp [wk, wk_supp G g k, List.range_succ, SimpleGraph.Walk.support_concat]

private lemma wk_len {V : Type*} (G : SimpleGraph V) (g : ℕ → V) : ∀ k h, (wk G g k h).length = k
  | 0, _ => rfl
  | k + 1, _ => by simp [wk, wk_len G g k]

private def rot {V : Type*} (f : ℕ → V) (i k : ℕ) : V := if k < i then f (i - 1 - k) else f k

private lemma rot_isP {V : Type*} {G : SimpleGraph V} {S : Finset V} {M i : ℕ} {f : ℕ → V} (hf : IsP G S M f) (hiM : i ≤ M) (ha : G.Adj (f 0) (f i)) :
    IsP G S M (rot f i) := by
  obtain ⟨h1, h2, h3⟩ := hf
  refine ⟨fun k hk => by unfold rot; split_ifs; exact h1 _ (by omega); exact h1 _ hk, fun k hk => ?_, fun a ha b hb e => by unfold rot at e; split_ifs at e <;> have := h3 _ (by omega) _ (by omega) e <;> omega⟩
  unfold rot
  by_cases h : k + 1 < i
  · rw [if_pos (by omega), if_pos h]; have := h2 (i - 1 - (k + 1)) (by omega); rw [show i - 1 - (k + 1) + 1 = i - 1 - k by omega] at this; exact this.symm
  · by_cases h' : k + 1 = i
    · rw [if_pos (by omega), if_neg (by omega), show i - 1 - k = 0 by omega, h']; exact ha
    · rw [if_neg (by omega), if_neg (by omega)]; exact h2 k hk

private theorem edges_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hG : ∀ (v : V) (c : G.Walk v v), c.IsCycle → {e : Sym2 V | c.IsChord e}.ncard < c.length) :
    G.edgeSet.ncard ≤ 2 * (Nat.sqrt (Fintype.card V) + 1) * Fintype.card V := by
  classical
  set δ := 2 * (Nat.sqrt (Fintype.card V) + 1) with hδ
  set n := Fintype.card V with hn
  by_contra hcon; push Not at hcon; rw [← G.coe_edgeFinset, Set.ncard_coe_finset] at hcon
  let eS (S : Finset V) := #(G.edgeFinset.filter fun e => ∀ v ∈ e, v ∈ S)
  let obj (S : Finset V) : ℤ := (eS S : ℤ) - δ * #S
  obtain ⟨S, -, hSm⟩ := exists_max_image (univ : Finset V).powerset obj ⟨univ, mem_powerset.2 subset_rfl⟩
  have hS1 : obj S ≥ 1 := le_trans (by
    have : eS univ = #G.edgeFinset := by simp only [eS]; congr 1; ext e; simp
    simp only [obj, this, card_univ, ← hn]; linarith [(by exact_mod_cast hcon : (δ * n : ℤ) < #G.edgeFinset)]) (hSm univ (mem_powerset.2 subset_rfl))
  have hSne : S.Nonempty := nonempty_iff_ne_empty.2 fun e => by
    subst e
    have : eS ∅ = 0 := by simp only [eS, card_eq_zero, filter_eq_empty_iff]; intro e _ hall; induction e using Sym2.ind with | _ a b => exact absurd (hall a (Sym2.mem_mk_left a b)) (by simp)
    simp [obj, this] at hS1
  have hdeg (v) (hv : v ∈ S) : δ ≤ #(S.filter (G.Adj v)) := by
    by_contra hlt; push Not at hlt
    have hsp : eS S ≤ eS (S.erase v) + #(S.filter (G.Adj v)) :=
      (card_le_card fun e he => by
        simp only [mem_union, mem_filter, mem_image, mem_erase] at he ⊢
        by_cases hve : v ∈ e
        · obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.1 hve; exact Or.inr ⟨w, ⟨he.2 w (Sym2.mem_mk_right v w), by simpa using he.1⟩, rfl⟩
        · exact Or.inl ⟨he.1, fun u hu => ⟨by rintro rfl; exact hve hu, he.2 u hu⟩⟩).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))
    have hm := hSm (S.erase v) (mem_powerset.2 (subset_univ _))
    simp only [obj] at hm; rw [card_erase_of_mem hv] at hm
    have hS0 : 1 ≤ #S := card_pos.2 hSne; push_cast [hS0] at hm
    have : (eS S : ℤ) ≤ eS (S.erase v) + #(S.filter (G.Adj v)) := by exact_mod_cast hsp
    have : (#(S.filter (G.Adj v)) : ℤ) < δ := by exact_mod_cast hlt
    linarith
  obtain ⟨v0, hv0⟩ := hSne
  have hbd (m f) (hf : IsP G S m f) : m + 1 ≤ #S := by
    simpa using card_le_card_of_injOn f (s := range (m + 1)) (t := S) (fun k hk => hf.1 k (by simp at hk; omega)) (fun a ha b hb => hf.2.2 a (by simp at ha; omega) b (by simp at hb; omega))
  set M := Nat.findGreatest (fun m => ∃ f, IsP G S m f) #S with hMd
  have hMs := Nat.findGreatest_spec (P := fun m => ∃ f, IsP G S m f) (m := 0) (n := #S) (Nat.zero_le _) ⟨fun _ => v0, fun _ _ => hv0, fun _ hk => absurd hk (by omega), fun _ _ _ _ _ => by omega⟩
  rw [← hMd] at hMs; obtain ⟨f, hfS, hfadj, hfinj⟩ := hMs
  have hmax (g) : ¬ IsP G S (M + 1) g := fun hg => by have := hbd _ _ hg; have : M + 1 ≤ M := Nat.le_findGreatest (by omega) ⟨g, hg⟩; omega
  have extL {f : ℕ → V} (hf : IsP G S M f) (w) (hw : w ∈ S) (ha : G.Adj (f 0) w) : ∃ k ≤ M, f k = w := by
    by_contra hc; push Not at hc; obtain ⟨h1, h2, h3⟩ := hf
    refine hmax (fun k => if k = 0 then w else f (k - 1)) ⟨fun k hk => by dsimp; split_ifs; exact hw; exact h1 _ (by omega), fun k hk => ?_, fun a ha b hb e => ?_⟩
    · rcases Nat.eq_zero_or_pos k with rfl | hk0
      · simpa using ha.symm
      · simp only [show k ≠ 0 by omega, show k + 1 ≠ 0 by omega, if_false]; have := h2 (k - 1) (by omega); rwa [show k - 1 + 1 = k + 1 - 1 by omega] at this
    · by_cases ha0 : a = 0 <;> by_cases hb0 : b = 0
      · omega
      · simp only [ha0, hb0, if_true, if_false] at e; exact absurd e.symm (hc _ (by omega))
      · simp only [ha0, hb0, if_true, if_false] at e; exact absurd e (hc _ (by omega))
      · simp only [ha0, hb0, if_false] at e; have := h3 _ (by omega) _ (by omega) e; omega
  have hnbr (i) (hi1 : 1 ≤ i) (hiM : i ≤ M) (ha : G.Adj (f 0) (f i)) (w) (hw : w ∈ S) (hw' : G.Adj (f (i - 1)) w) : ∃ k ≤ M, f k = w := by
    obtain ⟨k', hk', e⟩ := extL (rot_isP ⟨hfS, hfadj, hfinj⟩ hiM ha) w hw (by rwa [show rot f i 0 = f (i - 1) by simp [rot, show 0 < i by omega]])
    unfold rot at e; split_ifs at e
    · exact ⟨i - 1 - k', by omega, e⟩
    · exact ⟨k', hk', e⟩
  set E := (range (M + 1)).filter fun i => 1 ≤ i ∧ G.Adj (f 0) (f i)
  have hEc : δ ≤ #E := (hdeg _ (hfS 0 (by omega))).trans <| (card_le_card (t := E.image f) fun w hw => by
    obtain ⟨hw1, hw2⟩ := mem_filter.1 hw; obtain ⟨k, hk, rfl⟩ := extL ⟨hfS, hfadj, hfinj⟩ w hw1 hw2
    have : k ≠ 0 := by rintro rfl; exact G.irrefl hw2
    exact mem_image.2 ⟨k, mem_filter.2 ⟨mem_range.2 (by omega), by omega, hw2⟩, rfl⟩).trans card_image_le
  have hEm (i) (hi : i ∈ E) : 1 ≤ i ∧ i ≤ M ∧ G.Adj (f 0) (f i) := by simp only [E, mem_filter, mem_range] at hi; exact ⟨hi.2.1, by omega, hi.2.2⟩
  set Ps := (E ×ˢ range (M + 1)).filter fun p => G.Adj (f (p.1 - 1)) (f p.2)
  have hPm (i) (hi : i ∈ E) : (i, i) ∈ Ps := by
    obtain ⟨h1, h2, _⟩ := hEm i hi; simp only [Ps, mem_filter, mem_product, mem_range]
    refine ⟨⟨hi, by omega⟩, ?_⟩; have := hfadj (i - 1) (by omega); rwa [show i - 1 + 1 = i by omega] at this
  obtain ⟨⟨i0, J⟩, hp, hmJ⟩ := exists_max_image Ps Prod.snd (let ⟨i, hi⟩ := card_pos.1 (by omega : 0 < #E); ⟨_, hPm i hi⟩)
  simp only [Ps, mem_filter, mem_product, mem_range] at hp; obtain ⟨⟨hi0E, hJM⟩, hadjJ⟩ := hp; obtain ⟨hi01, hi0M, hi0a⟩ := hEm i0 hi0E
  have hi0J : i0 ≤ J := hmJ _ (hPm i0 hi0E)
  have hJ2 : 2 ≤ J := by
    have := card_le_card (show E ⊆ Icc 1 J from fun i hi => by have := hEm i hi; have : i ≤ J := hmJ _ (hPm i hi); simp only [mem_Icc]; omega)
    simp at this; omega
  set g := rot f i0; obtain ⟨-, hgadj, hginj⟩ := rot_isP ⟨hfS, hfadj, hfinj⟩ hi0M hi0a
  have hadjc : G.Adj (g J) (g 0) := by rw [show g 0 = f (i0 - 1) by simp [g, rot, show 0 < i0 by omega], show g J = f J by simp [g, rot, show ¬ J < i0 by omega]]; exact hadjJ.symm
  set c : G.Walk (g J) (g J) := .cons hadjc (wk G g J fun j hj => hgadj j (by omega))
  have hcyc : c.IsCycle := SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length.2 ⟨by
    rw [SimpleGraph.Walk.tail_cons]; refine (SimpleGraph.Walk.isPath_copy _ _ _).2 ?_
    rw [SimpleGraph.Walk.isPath_def, wk_supp]; exact List.nodup_range.map_on fun a ha b hb => hginj a (by simp at ha; omega) b (by simp at hb; omega),
    by rw [SimpleGraph.Walk.length_cons, wk_len]; omega⟩
  have hcs (t) (ht : t ≤ J) : f t ∈ c.support := by
    rw [SimpleGraph.Walk.support_cons, wk_supp]
    by_cases h : t < i0
    · exact List.mem_cons_of_mem _ (List.mem_map.2 ⟨i0 - 1 - t, List.mem_range.2 (by omega), by simp [g, rot, show i0 - 1 - t < i0 by omega, show i0 - 1 - (i0 - 1 - t) = t by omega]⟩)
    · exact List.mem_cons_of_mem _ (List.mem_map.2 ⟨t, List.mem_range.2 (by omega), by simp [g, rot, show ¬ t < i0 by omega]⟩)
  set D := E.sigma fun i => S.filter (G.Adj (f (i - 1)))
  let φ : (Σ _ : ℕ, V) → Sym2 V := fun p => s(f (p.1 - 1), p.2)
  have hD : δ * δ ≤ #D := by
    rw [card_sigma]; calc δ * δ ≤ #E * δ := Nat.mul_le_mul_right _ hEc
      _ = ∑ _ ∈ E, δ := by rw [sum_const, smul_eq_mul]
      _ ≤ _ := sum_le_sum fun i hi => hdeg _ (hfS _ (by have := hEm i hi; omega))
  have hfib : #D ≤ 2 * #(D.image φ) := card_le_mul_card_image D 2 fun e he => by
    obtain ⟨p0, _, rfl⟩ := mem_image.1 he
    refine (card_le_card_of_injOn (fun p => p.2) (t := {f (p0.1 - 1), p0.2}) (fun p hp => by
      have hpe : φ p = φ p0 := (mem_filter.1 (mem_coe.1 hp)).2; dsimp [φ] at hpe
      have : p.2 ∈ s(f (p0.1 - 1), p0.2) := by rw [← hpe]; exact Sym2.mem_mk_right _ _
      simpa [Sym2.mem_iff] using this) fun p hp q hq hpq => by
        obtain ⟨hpD, hpe⟩ := mem_filter.1 (mem_coe.1 hp); obtain ⟨hqD, hqe⟩ := mem_filter.1 (mem_coe.1 hq); dsimp at hpq
        have hpq' : s(f (p.1 - 1), p.2) = s(f (q.1 - 1), q.2) := hpe.trans hqe.symm
        rw [hpq, Sym2.congr_left] at hpq'
        have := hEm _ (mem_sigma.1 hpD).1; have := hEm _ (mem_sigma.1 hqD).1
        have := hfinj _ (by omega) _ (by omega) hpq'; exact Sigma.ext (by omega) (heq_of_eq hpq)).trans card_le_two
  have hCh : #(D.image φ) ≤ {e | c.IsChord e}.ncard + c.length := by
    rw [← Set.ncard_coe_finset, ← c.length_edges]
    refine (Set.ncard_le_ncard (t := {e | c.IsChord e} ∪ ↑c.edges.toFinset) (fun e he => by
      by_cases hn' : e ∈ c.edges
      · exact Or.inr (List.mem_toFinset.2 hn')
      obtain ⟨⟨i, w⟩, hpD, rfl⟩ := mem_image.1 (mem_coe.1 he)
      obtain ⟨hiE, hwS, hadj⟩ := by simpa [D] using hpD
      obtain ⟨hi1, hiM, hi0⟩ := hEm i hiE; obtain ⟨k, hkM, rfl⟩ := hnbr i hi1 hiM hi0 w hwS hadj
      have hiJ : i ≤ J := hmJ _ (hPm i hiE)
      have hkJ : k ≤ J := hmJ (i, k) (by simp only [Ps, mem_filter, mem_product, mem_range]; exact ⟨⟨hiE, by omega⟩, hadj⟩)
      exact Or.inl (SimpleGraph.Walk.isChord_sym2Mk.2 ⟨hadj, hn', hcs (i - 1) (by omega), hcs k hkJ⟩)) (Set.toFinite _)).trans
      ((Set.ncard_union_le _ _).trans (by rw [Set.ncard_coe_finset]; exact Nat.add_le_add_left (List.toFinset_card_le _) _))
  have hlt := hG (g J) c hcyc
  have hlen : c.length ≤ n := by have := hcyc.isPath_tail.length_lt; rw [SimpleGraph.Walk.length_tail] at this; omega
  have hsq : n < (Nat.sqrt n + 1) * (Nat.sqrt n + 1) := Nat.lt_succ_sqrt n
  have : δ * δ = 4 * ((Nat.sqrt n + 1) * (Nat.sqrt n + 1)) := by rw [hδ]; ring
  nlinarith

theorem OMA.solution : type_of% @Erdos642.erdos_642.variants.upper_bound_n_pow_three_halves := by
  refine Asymptotics.IsBigO.of_bound 4 ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  obtain ⟨G, hG, he⟩ := Erdos642.exists_maxEdges n
  have hle := edges_le G hG; rw [he, Fintype.card_fin] at hle
  have hs : ((Nat.sqrt n : ℕ) : ℝ) ≤ Real.sqrt n := Real.nat_sqrt_le_real_sqrt
  have h1 : (1 : ℝ) ≤ Real.sqrt n := Real.one_le_sqrt.2 (by exact_mod_cast hn)
  have hpow : (n : ℝ) ^ (3 / 2 : ℝ) = n * Real.sqrt n := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add' n.cast_nonneg (by norm_num), Real.rpow_one, Real.sqrt_eq_rpow]
  have hR : (Erdos642.maxEdges n : ℝ) ≤ 2 * ((Nat.sqrt n : ℝ) + 1) * n := by exact_mod_cast hle
  rw [Real.norm_natCast, hpow, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right hs n.cast_nonneg, mul_le_mul_of_nonneg_right h1 n.cast_nonneg]

end
