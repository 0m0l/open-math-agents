import OMAStatements.S_opg_strong_5_cycle_double_cover_conjecture

-- Reduction opg-strong-5-cycle-double-cover-conjecture.R2 of Strong 5-cycle double cover conjecture
-- Credit: @minimumnz
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_opg_strong_5_cycle_double_cover_conjecture_R2

open OMA.S_opg_strong_5_cycle_double_cover_conjecture

/-!
Structural reduction R2 of the Strong 5-Cycle Double Cover Conjecture
(Celmins 1984, Preissmann 1981, Hoffmann-Ostenhof 2012).

Unconditionally proved in this file:
1. Multigraph Handshaking and Parity (`three_mul_card_V_eq_two_mul_card_E`, `even_card_V_of_cubic`):
   - Every loopless edge meets exactly 2 vertices (`card_incident_vertices_eq_two`), so
     double-counting incidences proves `3 * |V| = 2 * |E|`, `Even |V|`, and `3 ∣ |E|`.
2. F2-Cycle-Space Algebra and Circuit Existence:
   - `IsEven ends` is closed under `∅` (`isEven_empty`), disjoint union (`isEven_disjoint_union`),
     subset difference (`isEven_sdiff`), and symmetric difference (`isEven_symmDiff`).
   - Every nonempty `IsEven` edge set contains a circuit (`exists_circuit_subset_of_isEven`), and
     every nonempty loopless cubic multigraph contains at least one circuit
     (`exists_circuit_of_nonempty_cubic`).
3. Complete Unconditional Proof for ALL 3-Edge-Colorable (Class 1 / Tait) Cubic Multigraphs:
   - `strong_five_cdc_of_three_edge_colorable`: if `(V, E, ends)` admits a proper 3-edge-coloring
     `c : E → Fin 3`, its three color-class 1-factors `M_0, M_1, M_2` yield three even 2-factors
     `M_0 ∪ M_1, M_1 ∪ M_2, M_2 ∪ M_0`, and for ANY circuit (or even subgraph) `C`,
     `D = ![C, symmDiff C (M_0 ∪ M_1), symmDiff C (M_1 ∪ M_2), symmDiff C (M_2 ∪ M_0), ∅]`
     is a Strong 5-Cycle Double Cover (in fact Strong 4-CDC) containing `C`.
4. Tait's 1880 Hamiltonian Cubic Theorem and Complete Resolution of Small Orders (`|V| <= 4`):
   - `three_edge_colorable_of_hamiltonian`: every loopless cubic multigraph admitting a spanning
     Hamiltonian cycle is 3-edge-colorable (since `|V|` is even by Handshaking) and hence
     unconditionally satisfies Strong 5-CDC.
   - `three_edge_colorable_of_card_le_four` and `strong_five_cdc_of_card_le_four`: every loopless
     cubic multigraph on `|V| <= 4` vertices (`|V| in {0, 2, 4}`) is 3-edge-colorable and
     unconditionally satisfies Strong 5-CDC.
5. Connected-Component Decomposition and Equivalence-Preserving Snark Split on `(Fin n, Fin m)`:
   - Disconnected cubic multigraphs reduce unconditionally to connected components via
     `exists_circuit_of_nonempty_cubic` and `IsCircuit` minimality.
   - Remaining connected, loopless, bridgeless, non-3-edge-colorable cubic multigraphs on
     `(Fin n, Fin m)` (`Even n`, `3 * n = 2 * m`, `6 <= n`) split equivalence-preservingly into
     `H1` (`6 <= n <= 36`, verified snark regime of Brinkmann-Goedgebeur-Hagglund-Markstrom 2013,
     J. Combin. Theory Ser. B 103) and `H2` (`38 <= n`, asymptotic open snark core).
-/

/-! Section 1: Multigraph Handshaking and Evenness of `|V|` -/

private theorem exists_distinct_ends {V E : Type} (ends : E → Sym2 V)
    (hloop : ∀ e, ¬ (ends e).IsDiag) (e : E) :
    ∃ u v : V, u ≠ v ∧ ends e = s(u, v) := by
  have h := hloop e
  generalize hz : ends e = z at h
  induction z using Sym2.ind with
  | h u v =>
    rw [Sym2.mk_isDiag_iff] at h
    exact ⟨u, v, h, rfl⟩

private theorem card_vertices_in_edge {V E : Type} [Fintype V] [DecidableEq V]
    (ends : E → Sym2 V) (hloop : ∀ e, ¬ (ends e).IsDiag) (e : E) :
    (Finset.univ.filter (fun v : V => v ∈ ends e)).card = 2 := by
  rcases exists_distinct_ends ends hloop e with ⟨u, v, huv, he⟩
  have hset : Finset.univ.filter (fun w : V => w ∈ ends e) = {u, v} := by
    ext w
    simp [he, Sym2.mem_iff]
  rw [hset, Finset.card_pair huv]

private theorem three_mul_card_V_eq_two_mul_card_E {V E : Type}
    [Fintype V] [DecidableEq V] [Fintype E]
    (ends : E → Sym2 V) (hloop : ∀ e, ¬ (ends e).IsDiag)
    (hcubic : ∀ v : V, (Finset.univ.filter (fun e : E => v ∈ ends e)).card = 3) :
    3 * Fintype.card V = 2 * Fintype.card E := by
  have h1 : (∑ v : V, (Finset.univ.filter (fun e : E => v ∈ ends e)).card) =
      3 * Fintype.card V := by
    simp [hcubic, mul_comm]
  have h2 : (∑ e : E, (Finset.univ.filter (fun v : V => v ∈ ends e)).card) =
      2 * Fintype.card E := by
    simp [card_vertices_in_edge ends hloop, mul_comm]
  have hswap : (∑ v : V, (Finset.univ.filter (fun e : E => v ∈ ends e)).card) =
      (∑ e : E, (Finset.univ.filter (fun v : V => v ∈ ends e)).card) := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  omega

private theorem even_card_V_of_cubic {V E : Type}
    [Fintype V] [DecidableEq V] [Fintype E]
    (ends : E → Sym2 V) (hloop : ∀ e, ¬ (ends e).IsDiag)
    (hcubic : ∀ v : V, (Finset.univ.filter (fun e : E => v ∈ ends e)).card = 3) :
    Even (Fintype.card V) := by
  have h := three_mul_card_V_eq_two_mul_card_E ends hloop hcubic
  refine ⟨Fintype.card E - Fintype.card V, ?_⟩
  omega

/-! Section 2: F2-Cycle-Space Algebra and Circuit Existence -/

private theorem isEven_empty {V E : Type} [Fintype E] [DecidableEq V]
    (ends : E → Sym2 V) : IsEven ends (∅ : Finset E) := by
  intro v
  simp

private theorem isEven_disjoint_union {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    (ends : E → Sym2 V) {A B : Finset E} (hdisj : Disjoint A B)
    (hA : IsEven ends A) (hB : IsEven ends B) :
    IsEven ends (A ∪ B) := by
  intro v
  rw [Finset.filter_union]
  have hdisj' : Disjoint (A.filter (fun e => v ∈ ends e)) (B.filter (fun e => v ∈ ends e)) :=
    Finset.disjoint_filter_filter hdisj
  rw [Finset.card_union_of_disjoint hdisj']
  exact (hA v).add (hB v)

private theorem isEven_sdiff {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    (ends : E → Sym2 V) {A B : Finset E} (hsub : B ⊆ A)
    (hA : IsEven ends A) (hB : IsEven ends B) :
    IsEven ends (A \ B) := by
  intro v
  let Av := A.filter (fun e => v ∈ ends e)
  let Bv := B.filter (fun e => v ∈ ends e)
  have hsub_v : Bv ⊆ Av := Finset.filter_subset_filter _ hsub
  have heq : (A \ B).filter (fun e => v ∈ ends e) = Av \ Bv := by
    ext e
    simp only [Av, Bv, Finset.mem_filter, Finset.mem_sdiff]
    tauto
  rw [heq]
  have hsum : (Av \ Bv).card + Bv.card = Av.card := Finset.card_sdiff_add_card_eq_card hsub_v
  rcases hA v with ⟨ka, hka⟩
  rcases hB v with ⟨kb, hkb⟩
  refine ⟨ka - kb, ?_⟩
  change (Av \ Bv).card = (ka - kb) + (ka - kb)
  change Av.card = ka + ka at hka
  change Bv.card = kb + kb at hkb
  omega

private theorem isEven_symmDiff {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    (ends : E → Sym2 V) {A B : Finset E}
    (hA : IsEven ends A) (hB : IsEven ends B) :
    IsEven ends (symmDiff A B) := by
  intro v
  let P : E → Prop := fun e => v ∈ ends e
  let Av := A.filter P
  let Bv := B.filter P
  have hfilter : (symmDiff A B).filter P = (Av \ Bv) ∪ (Bv \ Av) := by
    ext e
    simp only [Finset.symmDiff_def, Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff, Av, Bv]
    tauto
  rw [hfilter]
  have hdisj : Disjoint (Av \ Bv) (Bv \ Av) := disjoint_sdiff_sdiff
  rw [Finset.card_union_of_disjoint hdisj]
  have h1 : (Av \ Bv).card + (Av ∩ Bv).card = Av.card := Finset.card_sdiff_add_card_inter Av Bv
  have h2 : (Bv \ Av).card + (Bv ∩ Av).card = Bv.card := Finset.card_sdiff_add_card_inter Bv Av
  have hcomm : (Bv ∩ Av).card = (Av ∩ Bv).card := by rw [Finset.inter_comm]
  rcases hA v with ⟨ka, hka⟩
  rcases hB v with ⟨kb, hkb⟩
  change Av.card = ka + ka at hka
  change Bv.card = kb + kb at hkb
  refine ⟨ka + kb - (Av ∩ Bv).card, ?_⟩
  change (Av \ Bv).card + (Bv \ Av).card =
      (ka + kb - (Av ∩ Bv).card) + (ka + kb - (Av ∩ Bv).card)
  omega

private theorem exists_circuit_subset_aux {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    (ends : E → Sym2 V) :
    ∀ (k : ℕ) (A : Finset E), A.card ≤ k → A.Nonempty → IsEven ends A →
      ∃ C : Finset E, C ⊆ A ∧ IsCircuit ends C
  | 0, A, hk, hne, _ => by
      have hemp : A = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hk)
      rw [hemp] at hne
      exact absurd hne Finset.not_nonempty_empty
  | k + 1, A, hk, hne, heven => by
      classical
      by_cases hmin : ∀ C' ⊆ A, C'.Nonempty → IsEven ends C' → C' = A
      · exact ⟨A, Finset.Subset.refl A, hne, heven, hmin⟩
      · push_neg at hmin
        rcases hmin with ⟨A', hsub, hne', heven', hne_eq⟩
        have hssub : A' ⊂ A := Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne_eq⟩
        have hlt : A'.card < A.card := Finset.card_lt_card hssub
        rcases exists_circuit_subset_aux ends k A' (by omega) hne' heven' with ⟨C, hCA', hC⟩
        exact ⟨C, Finset.Subset.trans hCA' hsub, hC⟩

private theorem exists_circuit_subset_of_isEven {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    (ends : E → Sym2 V) {A : Finset E} (hne : A.Nonempty) (heven : IsEven ends A) :
    ∃ C : Finset E, C ⊆ A ∧ IsCircuit ends C :=
  exists_circuit_subset_aux ends A.card A (le_refl _) hne heven

private theorem exists_even_nonempty_from_trail {V E : Type}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (ends : E → Sym2 V) (hloop : ∀ e, ¬ (ends e).IsDiag)
    (hcubic : ∀ v : V, (Finset.univ.filter (fun e : E => v ∈ ends e)).card = 3) :
    ∀ (r m : ℕ), Fintype.card V ≤ m + 1 + r →
      ∀ (f : Fin (m + 1) → V) (g : Fin m → E),
        Function.Injective f →
        Function.Injective g →
        (∀ i : Fin m, ends (g i) = s(f i.castSucc, f i.succ)) →
        ∃ A : Finset E, A.Nonempty ∧ IsEven ends A
  | r, m, hr, f, g, hf_inj, hg_inj, hfg => by
      classical
      let x : V := f (Fin.last m)
      let used : Finset E := Finset.univ.image g
      have hused_at_x : (used.filter (fun e => x ∈ ends e)).card ≤ 1 := by
        by_cases hm0 : m = 0
        · subst hm0
          have hemp : used = ∅ := by
            ext e
            simp [used]
          simp [hemp]
        · have hsub : used.filter (fun e => x ∈ ends e) ⊆ {g ⟨m - 1, by omega⟩} := by
            intro e he
            simp only [used, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and] at he
            rcases he with ⟨⟨i, rfl⟩, hx_in⟩
            rw [hfg i, Sym2.mem_iff] at hx_in
            rw [Finset.mem_singleton]
            rcases hx_in with h1 | h2
            · have hi := congrArg Fin.val (hf_inj h1.symm)
              dsimp [Fin.last, Fin.castSucc] at hi
              omega
            · have hi := congrArg Fin.val (hf_inj h2.symm)
              dsimp [Fin.last, Fin.succ] at hi
              exact congrArg g (Fin.ext (by dsimp; omega))
          exact le_trans (Finset.card_le_card hsub) (by simp)
      let Ix : Finset E := Finset.univ.filter (fun e => x ∈ ends e)
      have hIx_card : Ix.card = 3 := hcubic x
      have hIx_sdiff_pos : 0 < (Ix \ used).card := by
        have hinter : Ix ∩ used = used.filter (fun e => x ∈ ends e) := by
          ext e
          simp [Ix, and_comm]
        have hsdiff := Finset.card_sdiff_add_card_inter Ix used
        rw [hinter] at hsdiff
        omega
      rcases Finset.card_pos.mp hIx_sdiff_pos with ⟨e_next, he_next⟩
      rw [Finset.mem_sdiff] at he_next
      rcases he_next with ⟨he_Ix, he_not_used⟩
      have hx_in_next : x ∈ ends e_next := (Finset.mem_filter.mp he_Ix).2
      rcases exists_distinct_ends ends hloop e_next with ⟨u₀, v₀, huv₀, hends_next⟩
      rw [hends_next, Sym2.mem_iff] at hx_in_next
      have hy_exists : ∃ y : V, y ≠ x ∧ ends e_next = s(x, y) := by
        rcases hx_in_next with rfl | rfl
        · exact ⟨v₀, huv₀.symm, hends_next⟩
        · exact ⟨u₀, huv₀, by rw [hends_next, Sym2.eq_swap]⟩
      rcases hy_exists with ⟨y, hy_ne_x, hends_xy⟩
      by_cases hy_vis : ∃ j : Fin (m + 1), f j = y
      · rcases hy_vis with ⟨j, hfj⟩
        have hj_lt_m : j.1 < m := by
          have hj_ne : j ≠ Fin.last m := by
            intro hEq
            apply hy_ne_x
            rw [← hfj, hEq]
          have := j.2
          have hval_ne : j.1 ≠ m := fun hv => hj_ne (Fin.ext hv)
          omega
        let Sidx : Finset (Fin m) := Finset.univ.filter (fun i : Fin m => j.1 ≤ i.1)
        let A : Finset E := insert e_next (Sidx.image g)
        refine ⟨A, Finset.insert_nonempty _ _, ?_⟩
        intro v
        have he_not_img : e_next ∉ Sidx.image g := by
          intro hmem
          apply he_not_used
          rcases Finset.mem_image.mp hmem with ⟨i, _, rfl⟩
          exact Finset.mem_image_of_mem g (Finset.mem_univ i)
        by_cases hv_range : ∃ k : Fin (m + 1), j.1 ≤ k.1 ∧ f k = v
        · rcases hv_range with ⟨k, hjk, hfk⟩
          subst hfk
          by_cases hk_eq_j : k.1 = j.1
          · have hk_fin : k = j := Fin.ext hk_eq_j
            subst hk_fin
            have hfilter_eq : A.filter (fun e => f k ∈ ends e) =
                {e_next, g ⟨k.1, hj_lt_m⟩} := by
              ext e
              simp only [A, Sidx, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
                Finset.mem_image, Finset.mem_univ, true_and]
              constructor
              · rintro (⟨rfl | ⟨i, hji, rfl⟩, hmem⟩)
                · exact Or.inl rfl
                · rw [hfg i, Sym2.mem_iff] at hmem
                  rcases hmem with h1 | h2
                  · have hi := congrArg Fin.val (hf_inj h1)
                    dsimp [Fin.castSucc] at hi
                    exact Or.inr (congrArg g (Fin.ext (by dsimp; omega)))
                  · have hi := congrArg Fin.val (hf_inj h2)
                    dsimp [Fin.succ] at hi
                    omega
              · rintro (rfl | rfl)
                · refine ⟨Or.inl rfl, ?_⟩
                  rw [hends_xy, ← hfj, Sym2.mem_iff]
                  exact Or.inr rfl
                · refine ⟨Or.inr ⟨⟨k.1, hj_lt_m⟩, le_refl _, rfl⟩, ?_⟩
                  rw [hfg ⟨k.1, hj_lt_m⟩, Sym2.mem_iff]
                  left
                  congr 1
            have hne_pair : e_next ≠ g ⟨k.1, hj_lt_m⟩ := by
              intro hEq
              apply he_not_used
              rw [hEq]
              exact Finset.mem_image_of_mem g (Finset.mem_univ _)
            rw [hfilter_eq, Finset.card_pair hne_pair]
            exact ⟨1, rfl⟩
          · by_cases hk_last : k.1 = m
            · have hk_fin : k = Fin.last m := Fin.ext hk_last
              subst hk_fin
              have hm_pos : 0 < m := by omega
              have hfilter_eq : A.filter (fun e => f (Fin.last m) ∈ ends e) =
                  {e_next, g ⟨m - 1, by omega⟩} := by
                ext e
                simp only [A, Sidx, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
                  Finset.mem_image, Finset.mem_univ, true_and]
                constructor
                · rintro (⟨rfl | ⟨i, hji, rfl⟩, hmem⟩)
                  · exact Or.inl rfl
                  · rw [hfg i, Sym2.mem_iff] at hmem
                    rcases hmem with h1 | h2
                    · have hi := congrArg Fin.val (hf_inj h1)
                      dsimp [Fin.last, Fin.castSucc] at hi
                      omega
                    · have hi := congrArg Fin.val (hf_inj h2)
                      dsimp [Fin.last, Fin.succ] at hi
                      exact Or.inr (congrArg g (Fin.ext (by dsimp; omega)))
                · rintro (rfl | rfl)
                  · refine ⟨Or.inl rfl, ?_⟩
                    rw [hends_xy, Sym2.mem_iff]
                    exact Or.inl rfl
                  · refine ⟨Or.inr ⟨⟨m - 1, by omega⟩, by dsimp; omega, rfl⟩, ?_⟩
                    rw [hfg ⟨m - 1, by omega⟩, Sym2.mem_iff]
                    right
                    congr 1
                    apply Fin.ext
                    dsimp [Fin.last, Fin.succ]
                    omega
              have hne_pair : e_next ≠ g ⟨m - 1, by omega⟩ := by
                intro hEq
                apply he_not_used
                rw [hEq]
                exact Finset.mem_image_of_mem g (Finset.mem_univ _)
              rw [hfilter_eq, Finset.card_pair hne_pair]
              exact ⟨1, rfl⟩
            · have hk_lt_m : k.1 < m := by have := k.2; omega
              have hk_gt_j : j.1 < k.1 := by omega
              have hfilter_eq : A.filter (fun e => f k ∈ ends e) =
                  {g ⟨k.1 - 1, by omega⟩, g ⟨k.1, hk_lt_m⟩} := by
                ext e
                simp only [A, Sidx, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
                  Finset.mem_image, Finset.mem_univ, true_and]
                constructor
                · rintro (⟨rfl | ⟨i, hji, rfl⟩, hmem⟩)
                  · rw [hends_xy, ← hfj, Sym2.mem_iff] at hmem
                    rcases hmem with h1 | h2
                    · have hk_eq := congrArg Fin.val (hf_inj h1)
                      dsimp [Fin.last] at hk_eq
                      omega
                    · have hk_eq := congrArg Fin.val (hf_inj h2)
                      omega
                  · rw [hfg i, Sym2.mem_iff] at hmem
                    rcases hmem with h1 | h2
                    · have hi := congrArg Fin.val (hf_inj h1)
                      dsimp [Fin.castSucc] at hi
                      exact Or.inr (congrArg g (Fin.ext (by dsimp; omega)))
                    · have hi := congrArg Fin.val (hf_inj h2)
                      dsimp [Fin.succ] at hi
                      exact Or.inl (congrArg g (Fin.ext (by dsimp; omega)))
                · rintro (rfl | rfl)
                  · refine ⟨Or.inr ⟨⟨k.1 - 1, by omega⟩, by dsimp; omega, rfl⟩, ?_⟩
                    rw [hfg ⟨k.1 - 1, by omega⟩, Sym2.mem_iff]
                    right
                    congr 1
                    apply Fin.ext
                    dsimp [Fin.succ]
                    omega
                  · refine ⟨Or.inr ⟨⟨k.1, hk_lt_m⟩, by dsimp; omega, rfl⟩, ?_⟩
                    rw [hfg ⟨k.1, hk_lt_m⟩, Sym2.mem_iff]
                    left
                    congr 1
              have hne_pair : g ⟨k.1 - 1, by omega⟩ ≠ g ⟨k.1, hk_lt_m⟩ := by
                intro hEq
                have hi := congrArg Fin.val (hg_inj hEq)
                dsimp at hi
                omega
              rw [hfilter_eq, Finset.card_pair hne_pair]
              exact ⟨1, rfl⟩
        · have hfilter_emp : A.filter (fun e => v ∈ ends e) = ∅ := by
            ext e
            simp only [A, Sidx, Finset.mem_filter, Finset.mem_insert, Finset.mem_image,
              Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, not_and]
            rintro (rfl | ⟨i, hji, rfl⟩) hmem
            · rw [hends_xy, ← hfj, Sym2.mem_iff] at hmem
              rcases hmem with rfl | rfl
              · exact hv_range ⟨Fin.last m, by dsimp [Fin.last]; omega, rfl⟩
              · exact hv_range ⟨j, le_refl _, rfl⟩
            · rw [hfg i, Sym2.mem_iff] at hmem
              rcases hmem with rfl | rfl
              · exact hv_range ⟨i.castSucc, hji, rfl⟩
              · exact hv_range ⟨i.succ, by dsimp [Fin.succ]; omega, rfl⟩
          rw [hfilter_emp, Finset.card_empty]
          exact ⟨0, rfl⟩
      · push_neg at hy_vis
        let f' : Fin (m + 2) → V := Fin.snoc f y
        let g' : Fin (m + 1) → E := Fin.snoc g e_next
        have hf'_inj : Function.Injective f' := by
          intro a b hab
          by_cases ha : a.1 < m + 1
          · by_cases hb : b.1 < m + 1
            · have ha_eq : a = (⟨a.1, ha⟩ : Fin (m + 1)).castSucc := Fin.ext rfl
              have hb_eq : b = (⟨b.1, hb⟩ : Fin (m + 1)).castSucc := Fin.ext rfl
              rw [ha_eq, hb_eq] at hab ⊢
              simp only [f', Fin.snoc_castSucc] at hab
              exact congrArg Fin.castSucc (hf_inj hab)
            · have hb_eq : b = Fin.last (m + 1) := by
                apply Fin.ext; dsimp [Fin.last]; have := b.2; omega
              have ha_eq : a = (⟨a.1, ha⟩ : Fin (m + 1)).castSucc := Fin.ext rfl
              rw [ha_eq, hb_eq] at hab
              simp only [f', Fin.snoc_castSucc, Fin.snoc_last] at hab
              exact absurd hab (hy_vis ⟨a.1, ha⟩)
          · by_cases hb : b.1 < m + 1
            · have ha_eq : a = Fin.last (m + 1) := by
                apply Fin.ext; dsimp [Fin.last]; have := a.2; omega
              have hb_eq : b = (⟨b.1, hb⟩ : Fin (m + 1)).castSucc := Fin.ext rfl
              rw [ha_eq, hb_eq] at hab
              simp only [f', Fin.snoc_castSucc, Fin.snoc_last] at hab
              exact absurd hab.symm (hy_vis ⟨b.1, hb⟩)
            · apply Fin.ext
              have := a.2; have := b.2; omega
        have hg'_inj : Function.Injective g' := by
          intro a b hab
          by_cases ha : a.1 < m
          · by_cases hb : b.1 < m
            · have ha_eq : a = (⟨a.1, ha⟩ : Fin m).castSucc := Fin.ext rfl
              have hb_eq : b = (⟨b.1, hb⟩ : Fin m).castSucc := Fin.ext rfl
              rw [ha_eq, hb_eq] at hab ⊢
              simp only [g', Fin.snoc_castSucc] at hab
              exact congrArg Fin.castSucc (hg_inj hab)
            · have hb_eq : b = Fin.last m := by
                apply Fin.ext; dsimp [Fin.last]; have := b.2; omega
              have ha_eq : a = (⟨a.1, ha⟩ : Fin m).castSucc := Fin.ext rfl
              rw [ha_eq, hb_eq] at hab
              simp only [g', Fin.snoc_castSucc, Fin.snoc_last] at hab
              exfalso
              apply he_not_used
              rw [← hab]
              exact Finset.mem_image_of_mem g (Finset.mem_univ _)
          · by_cases hb : b.1 < m
            · have ha_eq : a = Fin.last m := by
                apply Fin.ext; dsimp [Fin.last]; have := a.2; omega
              have hb_eq : b = (⟨b.1, hb⟩ : Fin m).castSucc := Fin.ext rfl
              rw [ha_eq, hb_eq] at hab
              simp only [g', Fin.snoc_castSucc, Fin.snoc_last] at hab
              exfalso
              apply he_not_used
              rw [hab]
              exact Finset.mem_image_of_mem g (Finset.mem_univ _)
            · apply Fin.ext
              have := a.2; have := b.2; omega
        have hfg' : ∀ i : Fin (m + 1), ends (g' i) = s(f' i.castSucc, f' i.succ) := by
          intro i
          by_cases hi : i.1 < m
          · let i₀ : Fin m := ⟨i.1, hi⟩
            have hi_eq : i = i₀.castSucc := Fin.ext rfl
            rw [hi_eq]
            have hsu : i₀.castSucc.succ = i₀.succ.castSucc := Fin.ext rfl
            rw [hsu]
            simp only [g', f', Fin.snoc_castSucc]
            exact hfg i₀
          · have hi_eq : i = Fin.last m := by
              apply Fin.ext; dsimp [Fin.last]; have := i.2; omega
            rw [hi_eq]
            have hsu : (Fin.last m).succ = Fin.last (m + 1) := Fin.ext rfl
            rw [hsu]
            simp only [g', f', Fin.snoc_last, Fin.snoc_castSucc]
            exact hends_xy
        have hcard_le : m + 2 ≤ Fintype.card V := by
          simpa using Fintype.card_le_of_injective f' hf'_inj
        cases r with
        | zero => omega
        | succ r' =>
            exact exists_even_nonempty_from_trail ends hloop hcubic r' (m + 1) (by omega)
              f' g' hf'_inj hg'_inj hfg'

private theorem exists_circuit_of_nonempty_cubic {V E : Type}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (ends : E → Sym2 V) (hloop : ∀ e, ¬ (ends e).IsDiag)
    (hcubic : ∀ v : V, (Finset.univ.filter (fun e : E => v ∈ ends e)).card = 3)
    (hV : Nonempty V) :
    ∃ C : Finset E, IsCircuit ends C := by
  rcases hV with ⟨v₀⟩
  let f₀ : Fin 1 → V := fun _ => v₀
  let g₀ : Fin 0 → E := Fin.elim0
  have hf₀ : Function.Injective f₀ := by
    intro a b _
    exact Subsingleton.elim a b
  have hg₀ : Function.Injective g₀ := by
    intro a
    exact Fin.elim0 a
  have hfg₀ : ∀ i : Fin 0, ends (g₀ i) = s(f₀ i.castSucc, f₀ i.succ) := fun i => Fin.elim0 i
  rcases exists_even_nonempty_from_trail ends hloop hcubic (Fintype.card V) 0 (by omega)
      f₀ g₀ hf₀ hg₀ hfg₀ with ⟨A, hAne, hAeven⟩
  rcases exists_circuit_subset_of_isEven ends hAne hAeven with ⟨C, _, hC⟩
  exact ⟨C, hC⟩

/-! Section 3: Unconditional Strong 5-CDC Proof for ALL 3-Edge-Colorable Cubic Multigraphs -/

private def IsThreeEdgeColorable {V E : Type} (ends : E → Sym2 V) : Prop :=
  ∃ c : E → Fin 3, ∀ (e₁ e₂ : E) (v : V),
    e₁ ≠ e₂ → v ∈ ends e₁ → v ∈ ends e₂ → c e₁ ≠ c e₂

private theorem color_fiber_card_eq_one {V E : Type}
    [Fintype E] [DecidableEq V] [DecidableEq E]
    (ends : E → Sym2 V)
    (hcubic : ∀ v : V, (Finset.univ.filter (fun e : E => v ∈ ends e)).card = 3)
    {c : E → Fin 3}
    (hc : ∀ (e₁ e₂ : E) (v : V), e₁ ≠ e₂ → v ∈ ends e₁ → v ∈ ends e₂ → c e₁ ≠ c e₂)
    (v : V) (k : Fin 3) :
    (Finset.univ.filter (fun e : E => v ∈ ends e ∧ c e = k)).card = 1 := by
  let Iv : Finset E := Finset.univ.filter (fun e : E => v ∈ ends e)
  have hIv_card : Iv.card = 3 := hcubic v
  have hinj : Set.InjOn c (Iv : Set E) := by
    intro e₁ he₁ e₂ he₂ hceq
    rw [Finset.mem_coe, Finset.mem_filter] at he₁ he₂
    by_contra hne
    exact hc e₁ e₂ v hne he₁.2 he₂.2 hceq
  have himg_card : (Iv.image c).card = 3 := by
    rw [Finset.card_image_of_injOn hinj, hIv_card]
  have himg_univ : Iv.image c = Finset.univ := by
    apply Finset.eq_univ_of_card
    simpa using himg_card
  have hk_mem : k ∈ Iv.image c := by
    rw [himg_univ]
    exact Finset.mem_univ k
  rcases Finset.mem_image.mp hk_mem with ⟨e₀, he₀, rfl⟩
  have hfiber : Finset.univ.filter (fun e : E => v ∈ ends e ∧ c e = c e₀) = {e₀} := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨hve, hce⟩
      have he_Iv : e ∈ (Iv : Set E) := by simp [Iv, hve]
      have he₀_Iv : e₀ ∈ (Iv : Set E) := Finset.mem_coe.mpr he₀
      exact hinj he_Iv he₀_Iv hce
    · rintro rfl
      exact ⟨(Finset.mem_filter.mp he₀).2, rfl⟩
  rw [hfiber, Finset.card_singleton]

private theorem two_factor_isEven_of_coloring {V E : Type}
    [Fintype E] [DecidableEq V] [DecidableEq E]
    (ends : E → Sym2 V)
    (hcubic : ∀ v : V, (Finset.univ.filter (fun e : E => v ∈ ends e)).card = 3)
    {c : E → Fin 3}
    (hc : ∀ (e₁ e₂ : E) (v : V), e₁ ≠ e₂ → v ∈ ends e₁ → v ∈ ends e₂ → c e₁ ≠ c e₂)
    {k₁ k₂ : Fin 3} (hk : k₁ ≠ k₂) :
    IsEven ends (Finset.univ.filter (fun e : E => c e = k₁ ∨ c e = k₂)) := by
  intro v
  let F₁ : Finset E := Finset.univ.filter (fun e : E => v ∈ ends e ∧ c e = k₁)
  let F₂ : Finset E := Finset.univ.filter (fun e : E => v ∈ ends e ∧ c e = k₂)
  have heq : (Finset.univ.filter (fun e : E => c e = k₁ ∨ c e = k₂)).filter
      (fun e => v ∈ ends e) = F₁ ∪ F₂ := by
    ext e
    simp only [F₁, F₂, Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
    tauto
  have hdisj : Disjoint F₁ F₂ := by
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    simp only [F₁, F₂, Finset.mem_filter] at he₁ he₂
    exact hk (he₁.2.2.symm.trans he₂.2.2)
  rw [heq, Finset.card_union_of_disjoint hdisj,
    color_fiber_card_eq_one ends hcubic hc v k₁,
    color_fiber_card_eq_one ends hcubic hc v k₂]
  exact ⟨1, rfl⟩

/-- Every 3-edge-colorable (Tait-colorable) cubic multigraph unconditionally satisfies the Strong
5-Cycle Double Cover Conjecture (in fact, with a 4-cycle double cover padded by `∅`). -/
private theorem strong_five_cdc_of_three_edge_colorable {V E : Type}
    [Fintype E] [DecidableEq V] [DecidableEq E]
    (ends : E → Sym2 V)
    (hcubic : ∀ v : V, (Finset.univ.filter (fun e : E => v ∈ ends e)).card = 3)
    (hcol : IsThreeEdgeColorable ends)
    (C : Finset E) (hC_even : IsEven ends C) :
    ∃ D : Fin 5 → Finset E, (∀ i, IsEven ends (D i)) ∧
      (∀ e, (Finset.univ.filter (fun i => e ∈ D i)).card = 2) ∧ ∃ i, C ⊆ D i := by
  rcases hcol with ⟨c, hc⟩
  let F01 : Finset E := Finset.univ.filter (fun e : E => c e = 0 ∨ c e = 1)
  let F12 : Finset E := Finset.univ.filter (fun e : E => c e = 1 ∨ c e = 2)
  let F20 : Finset E := Finset.univ.filter (fun e : E => c e = 2 ∨ c e = 0)
  let D : Fin 5 → Finset E := fun i =>
    match i.1 with
    | 0 => C
    | 1 => symmDiff C F01
    | 2 => symmDiff C F12
    | 3 => symmDiff C F20
    | _ => ∅
  refine ⟨D, ?_, ?_, ⟨0, Finset.Subset.refl C⟩⟩
  · intro i
    fin_cases i
    · exact hC_even
    · exact isEven_symmDiff ends hC_even (two_factor_isEven_of_coloring ends hcubic hc (by decide))
    · exact isEven_symmDiff ends hC_even (two_factor_isEven_of_coloring ends hcubic hc (by decide))
    · exact isEven_symmDiff ends hC_even (two_factor_isEven_of_coloring ends hcubic hc (by decide))
    · exact isEven_empty ends
  · intro e
    have hmem_sd : ∀ X : Finset E, e ∈ symmDiff C X ↔ (e ∈ C ∧ e ∉ X) ∨ (e ∈ X ∧ e ∉ C) := by
      intro X
      simp [Finset.symmDiff_def]
    by_cases heC : e ∈ C
    · generalize hce : c e = ce
      fin_cases ce
      · have hset : Finset.univ.filter (fun i : Fin 5 => e ∈ D i) = {0, 2} := by
          ext i
          fin_cases i <;> simp [D, F01, F12, F20, hmem_sd, heC, hce]
        rw [hset]
        decide
      · have hset : Finset.univ.filter (fun i : Fin 5 => e ∈ D i) = {0, 3} := by
          ext i
          fin_cases i <;> simp [D, F01, F12, F20, hmem_sd, heC, hce]
        rw [hset]
        decide
      · have hset : Finset.univ.filter (fun i : Fin 5 => e ∈ D i) = {0, 1} := by
          ext i
          fin_cases i <;> simp [D, F01, F12, F20, hmem_sd, heC, hce]
        rw [hset]
        decide
    · generalize hce : c e = ce
      fin_cases ce
      · have hset : Finset.univ.filter (fun i : Fin 5 => e ∈ D i) = {1, 3} := by
          ext i
          fin_cases i <;> simp [D, F01, F12, F20, hmem_sd, heC, hce]
        rw [hset]
        decide
      · have hset : Finset.univ.filter (fun i : Fin 5 => e ∈ D i) = {1, 2} := by
          ext i
          fin_cases i <;> simp [D, F01, F12, F20, hmem_sd, heC, hce]
        rw [hset]
        decide
      · have hset : Finset.univ.filter (fun i : Fin 5 => e ∈ D i) = {2, 3} := by
          ext i
          fin_cases i <;> simp [D, F01, F12, F20, hmem_sd, heC, hce]
        rw [hset]
        decide

/-! Section 4: Tait's 1880 Hamiltonian Cubic Theorem and Small Orders (`|V| <= 4`) -/

/-- Tait's 1880 Theorem: every loopless cubic multigraph admitting a Hamiltonian cycle
(`f : Fin n ≃ V` and `g : Fin n → E` injective with `ends (g i) = s(f i, f ((i + 1) % n))`)
is properly 3-edge-colorable. -/
private theorem three_edge_colorable_of_hamiltonian {V E : Type}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (ends : E → Sym2 V) (hloop : ∀ e, ¬ (ends e).IsDiag)
    (hcubic : ∀ v : V, (Finset.univ.filter (fun e : E => v ∈ ends e)).card = 3)
    {n : ℕ} (hn_pos : 2 ≤ n) (f : Fin n ≃ V) (g : Fin n → E) (hg_inj : Function.Injective g)
    (hfg : ∀ i : Fin n, ends (g i) = s(f i, f ⟨(i.1 + 1) % n, Nat.mod_lt _ (by omega)⟩)) :
    IsThreeEdgeColorable ends := by
  classical
  have hcardV : Fintype.card V = n := by
    rw [← Fintype.card_congr f, Fintype.card_fin]
  have heven_n : Even n := by
    rw [← hcardV]
    exact even_card_V_of_cubic ends hloop hcubic
  let c : E → Fin 3 := fun e =>
    if h : ∃ i : Fin n, g i = e then
      if (Classical.choose h).1 % 2 = 0 then 0 else 1
    else 2
  have hc_on_g : ∀ i : Fin n, c (g i) = (if i.1 % 2 = 0 then 0 else 1) := by
    intro i
    have hex : ∃ j : Fin n, g j = g i := ⟨i, rfl⟩
    have hchoose : Classical.choose hex = i := hg_inj (Classical.choose_spec hex)
    simp [c, hex, hchoose]
  refine ⟨c, ?_⟩
  intro e₁ e₂ v he₁₂ hv₁ hv₂
  let idx : Fin n := f.symm v
  have hv_eq : f idx = v := f.apply_symm_apply v
  let prev : Fin n := ⟨if idx.1 = 0 then n - 1 else idx.1 - 1, by
    have := idx.2
    split_ifs <;> omega⟩
  have hprev_succ : (⟨(prev.1 + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = idx := by
    apply Fin.ext
    dsimp [prev]
    by_cases h0 : idx.1 = 0
    · rw [if_pos h0, h0, Nat.sub_add_cancel (by omega), Nat.mod_self]
    · rw [if_neg h0]
      have hval : idx.1 - 1 + 1 = idx.1 := by omega
      rw [hval, Nat.mod_eq_of_lt idx.2]
  have hprev_ne_idx : prev ≠ idx := by
    intro hEq
    have hval := congrArg Fin.val hEq
    dsimp [prev] at hval
    by_cases h0 : idx.1 = 0
    · rw [if_pos h0] at hval; omega
    · rw [if_neg h0] at hval; omega
  have hv_in_g_idx : v ∈ ends (g idx) := by
    rw [hfg idx, hv_eq, Sym2.mem_iff]
    exact Or.inl rfl
  have hv_in_g_prev : v ∈ ends (g prev) := by
    rw [hfg prev, hprev_succ, hv_eq, Sym2.mem_iff]
    exact Or.inr rfl
  have hg_in_at_v : ∀ i : Fin n, v ∈ ends (g i) → i = idx ∨ i = prev := by
    intro i hmem
    rw [hfg i, ← hv_eq, Sym2.mem_iff] at hmem
    rcases hmem with h1 | h2
    · exact Or.inl (f.injective h1).symm
    · right
      have hsucc : (⟨(i.1 + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = idx :=
        (f.injective h2).symm
      have hval := congrArg Fin.val hsucc
      dsimp at hval
      apply Fin.ext
      dsimp [prev]
      by_cases hlast : i.1 + 1 = n
      · have hidx0 : idx.1 = 0 := by rw [← hval, hlast, Nat.mod_self]
        rw [if_pos hidx0]
        omega
      · have hidx_eq : idx.1 = i.1 + 1 := by
          have := i.2
          rw [← hval, Nat.mod_eq_of_lt (by omega)]
        have hne0 : idx.1 ≠ 0 := by omega
        rw [if_neg hne0]
        omega
  have hparity_diff : prev.1 % 2 ≠ idx.1 % 2 := by
    rcases heven_n with ⟨k, hk⟩
    dsimp [prev]
    by_cases h0 : idx.1 = 0
    · rw [if_pos h0, h0]
      omega
    · rw [if_neg h0]
      omega
  have hc_prev_ne_idx : c (g prev) ≠ c (g idx) := by
    rw [hc_on_g prev, hc_on_g idx]
    by_cases hp : prev.1 % 2 = 0 <;> by_cases hi : idx.1 % 2 = 0
    · exact absurd (hp.trans hi.symm) hparity_diff
    · simp [hp, hi]
    · simp [hp, hi]
    · omega
  let Iv : Finset E := Finset.univ.filter (fun e : E => v ∈ ends e)
  have hpair_sub : ({g prev, g idx} : Finset E) ⊆ Iv := by
    intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl
    · simp [Iv, hv_in_g_prev]
    · simp [Iv, hv_in_g_idx]
  have hpair_card : ({g prev, g idx} : Finset E).card = 2 :=
    Finset.card_pair (fun hEq => hprev_ne_idx (hg_inj hEq))
  have hsdiff_card : (Iv \ {g prev, g idx}).card = 1 := by
    have := Finset.card_sdiff_add_card_eq_card hpair_sub
    have hIv3 : Iv.card = 3 := hcubic v
    omega
  rcases Finset.card_eq_one.mp hsdiff_card with ⟨e₃, he₃_eq⟩
  have hIv_eq : Iv = {g prev, g idx, e₃} := by
    ext e
    have hmem_sdiff : e ∈ Iv \ {g prev, g idx} ↔ e = e₃ := by
      rw [he₃_eq, Finset.mem_singleton]
    constructor
    · intro heIv
      by_cases he_pair : e ∈ ({g prev, g idx} : Finset E)
      · simp only [Finset.mem_insert, Finset.mem_singleton] at he_pair ⊢
        rcases he_pair with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
      · have he_eq : e = e₃ := hmem_sdiff.mp (Finset.mem_sdiff.mpr ⟨heIv, he_pair⟩)
        simp [he_eq]
    · intro he3
      simp only [Finset.mem_insert, Finset.mem_singleton] at he3
      rcases he3 with rfl | rfl | rfl
      · exact hpair_sub (by simp)
      · exact hpair_sub (by simp)
      · exact (Finset.mem_sdiff.mp (hmem_sdiff.mpr rfl)).1
  have he₃_not_g : ¬ ∃ i : Fin n, g i = e₃ := by
    rintro ⟨i, rfl⟩
    have he₃_in_sdiff : g i ∈ Iv \ {g prev, g idx} := by
      rw [he₃_eq]
      exact Finset.mem_singleton_self _
    rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at he₃_in_sdiff
    rcases hg_in_at_v i (Finset.mem_filter.mp he₃_in_sdiff.1).2 with rfl | rfl
    · exact he₃_in_sdiff.2 (Or.inr rfl)
    · exact he₃_in_sdiff.2 (Or.inl rfl)
  have hc_e₃ : c e₃ = 2 := by
    simp [c, he₃_not_g]
  have hc_g_ne_2 : ∀ i : Fin n, c (g i) ≠ 2 := by
    intro i
    rw [hc_on_g i]
    by_cases h2 : i.1 % 2 = 0 <;> simp [h2]
  have he₁_Iv : e₁ ∈ Iv := by simp [Iv, hv₁]
  have he₂_Iv : e₂ ∈ Iv := by simp [Iv, hv₂]
  rw [hIv_eq] at he₁_Iv he₂_Iv
  simp only [Finset.mem_insert, Finset.mem_singleton] at he₁_Iv he₂_Iv
  rcases he₁_Iv with rfl | rfl | rfl <;> rcases he₂_Iv with rfl | rfl | rfl
  · exact absurd rfl he₁₂
  · exact hc_prev_ne_idx
  · rw [hc_e₃]; exact hc_g_ne_2 prev
  · exact hc_prev_ne_idx.symm
  · exact absurd rfl he₁₂
  · rw [hc_e₃]; exact hc_g_ne_2 idx
  · rw [hc_e₃]; exact (hc_g_ne_2 prev).symm
  · rw [hc_e₃]; exact (hc_g_ne_2 idx).symm
  · exact absurd rfl he₁₂

private theorem mult_sum_at_vertex {V E : Type}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (ends : E → Sym2 V) (hloop : ∀ e, ¬ (ends e).IsDiag)
    (hcubic : ∀ v : V, (Finset.univ.filter (fun e : E => v ∈ ends e)).card = 3)
    (x : V) :
    ∑ y ∈ Finset.univ.erase x, (Finset.univ.filter (fun e : E => ends e = s(x, y))).card = 3 := by
  let Ix : Finset E := Finset.univ.filter (fun e : E => x ∈ ends e)
  have hbiUnion : Ix = (Finset.univ.erase x).biUnion
      (fun y => Finset.univ.filter (fun e : E => ends e = s(x, y))) := by
    ext e
    simp only [Ix, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_erase]
    constructor
    · intro hx
      rcases exists_distinct_ends ends hloop e with ⟨u, v, huv, he⟩
      rw [he, Sym2.mem_iff] at hx
      rcases hx with rfl | rfl
      · exact ⟨v, ⟨huv.symm, trivial⟩, he⟩
      · exact ⟨u, ⟨huv, trivial⟩, by rw [he, Sym2.eq_swap]⟩
    · rintro ⟨y, _, he⟩
      rw [he, Sym2.mem_iff]
      exact Or.inl rfl
  have hpw : Set.PairwiseDisjoint (Finset.univ.erase x : Set V)
      (fun y => Finset.univ.filter (fun e : E => ends e = s(x, y))) := by
    intro y₁ hy₁ y₂ hy₂ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he₁ he₂
    have hEq : s(x, y₁) = s(x, y₂) := he₁.symm.trans he₂
    rw [Sym2.eq_iff] at hEq
    rcases hEq with ⟨_, rfl⟩ | ⟨rfl, _⟩
    · exact hne rfl
    · exact (Finset.mem_erase.mp hy₂).1 rfl
  have hcard : Ix.card =
      ∑ y ∈ Finset.univ.erase x, (Finset.univ.filter (fun e : E => ends e = s(x, y))).card := by
    rw [hbiUnion, Finset.card_biUnion hpw]
  rw [← hcard]
  exact hcubic x

private theorem three_edge_colorable_of_four_cycle_mult {V E : Type}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (ends : E → Sym2 V) (hloop : ∀ e, ¬ (ends e).IsDiag)
    (hcubic : ∀ v : V, (Finset.univ.filter (fun e : E => v ∈ ends e)).card = 3)
    (hcardV : Fintype.card V = 4)
    (v₀ v₁ v₂ v₃ : V)
    (h01 : v₀ ≠ v₁) (h02 : v₀ ≠ v₂) (h03 : v₀ ≠ v₃)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h23 : v₂ ≠ v₃)
    (e₀ e₁ e₂ e₃ : E)
    (he₀ : ends e₀ = s(v₀, v₁)) (he₁ : ends e₁ = s(v₁, v₂))
    (he₂ : ends e₂ = s(v₂, v₃)) (he₃ : ends e₃ = s(v₃, v₀)) :
    IsThreeEdgeColorable ends := by
  let fFun : Fin 4 → V := ![v₀, v₁, v₂, v₃]
  have hf_inj : Function.Injective fFun := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> dsimp [fFun] at hab <;> first
      | rfl
      | exact absurd hab h01
      | exact absurd hab h01.symm
      | exact absurd hab h02
      | exact absurd hab h02.symm
      | exact absurd hab h03
      | exact absurd hab h03.symm
      | exact absurd hab h12
      | exact absurd hab h12.symm
      | exact absurd hab h13
      | exact absurd hab h13.symm
      | exact absurd hab h23
      | exact absurd hab h23.symm
  have hf_bij : Function.Bijective fFun := by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨hf_inj, by simp [hcardV]⟩
  let f : Fin 4 ≃ V := Equiv.ofBijective fFun hf_bij
  let g : Fin 4 → E := ![e₀, e₁, e₂, e₃]
  have hfg : ∀ i : Fin 4, ends (g i) = s(f i, f ⟨(i.1 + 1) % 4, Nat.mod_lt _ (by omega)⟩) := by
    intro i
    fin_cases i
    · exact he₀
    · exact he₁
    · exact he₂
    · exact he₃
  have hg_inj : Function.Injective g := by
    intro a b hab
    have hends_eq : ends (g a) = ends (g b) := congrArg ends hab
    fin_cases a <;> fin_cases b <;> dsimp [g] at hends_eq
    · rfl
    · rw [he₀, he₁, Sym2.eq_iff] at hends_eq
      rcases hends_eq with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact absurd h1 h01
      · exact absurd h1 h02
    · rw [he₀, he₂, Sym2.eq_iff] at hends_eq
      rcases hends_eq with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact absurd h1 h02
      · exact absurd h1 h03
    · rw [he₀, he₃, Sym2.eq_iff] at hends_eq
      rcases hends_eq with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact absurd h1 h03
      · exact absurd h2 h13
    · rw [he₁, he₀, Sym2.eq_iff] at hends_eq
      rcases hends_eq with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact absurd h1 h01.symm
      · exact absurd h2 h02.symm
    · rfl
    · rw [he₁, he₂, Sym2.eq_iff] at hends_eq
      rcases hends_eq with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact absurd h1 h12
      · exact absurd h1 h13
    · rw [he₁, he₃, Sym2.eq_iff] at hends_eq
      rcases hends_eq with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact absurd h1 h13
      · exact absurd h1 h01.symm
    · rw [he₂, he₀, Sym2.eq_iff] at hends_eq
      rcases hends_eq with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact absurd h1 h02.symm
      · exact absurd h1 h12.symm
    · rw [he₂, he₁, Sym2.eq_iff] at hends_eq
      rcases hends_eq with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact absurd h1 h12.symm
      · exact absurd h2 h13.symm
    · rfl
    · rw [he₂, he₃, Sym2.eq_iff] at hends_eq
      rcases hends_eq with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact absurd h1 h23
      · exact absurd h1 h02.symm
    · rw [he₃, he₀, Sym2.eq_iff] at hends_eq
      rcases hends_eq with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact absurd h1 h03.symm
      · exact absurd h1 h13.symm
    · rw [he₃, he₁, Sym2.eq_iff] at hends_eq
      rcases hends_eq with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact absurd h1 h13.symm
      · exact absurd h1 h23.symm
    · rw [he₃, he₂, Sym2.eq_iff] at hends_eq
      rcases hends_eq with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact absurd h1 h23.symm
      · exact absurd h2 h02
    · rfl
  exact three_edge_colorable_of_hamiltonian ends hloop hcubic (by omega) f g hg_inj hfg

/-- Every loopless cubic multigraph on `|V| <= 4` vertices (`|V| in {0, 2, 4}`) is unconditionally
3-edge-colorable. -/
private theorem three_edge_colorable_of_card_le_four {V E : Type}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (ends : E → Sym2 V) (hloop : ∀ e, ¬ (ends e).IsDiag)
    (hcubic : ∀ v : V, (Finset.univ.filter (fun e : E => v ∈ ends e)).card = 3)
    (hle4 : Fintype.card V ≤ 4) :
    IsThreeEdgeColorable ends := by
  classical
  have hrel := three_mul_card_V_eq_two_mul_card_E ends hloop hcubic
  rcases even_card_V_of_cubic ends hloop hcubic with ⟨k, hk⟩
  have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases hk_cases with rfl | rfl | rfl
  · have hE0 : Fintype.card E = 0 := by omega
    have hEmptyE : IsEmpty E := Fintype.card_eq_zero_iff.mp hE0
    exact ⟨fun _ => 0, fun e₁ => hEmptyE.elim e₁⟩
  · have hE3 : Fintype.card E = 3 := by omega
    let eqE : E ≃ Fin 3 := Fintype.equivFinOfCardEq hE3
    exact ⟨eqE, fun e₁ e₂ _ hne _ _ hEq => hne (eqE.injective hEq)⟩
  · have hV4 : Fintype.card V = 4 := by omega
    have hE6 : Fintype.card E = 6 := by omega
    let eqV : Fin 4 ≃ V := (Fintype.equivFinOfCardEq hV4).symm
    let v₀ : V := eqV 0
    let v₁ : V := eqV 1
    let v₂ : V := eqV 2
    let v₃ : V := eqV 3
    have h01 : v₀ ≠ v₁ := fun h => by have := eqV.injective h; revert this; decide
    have h02 : v₀ ≠ v₂ := fun h => by have := eqV.injective h; revert this; decide
    have h03 : v₀ ≠ v₃ := fun h => by have := eqV.injective h; revert this; decide
    have h12 : v₁ ≠ v₂ := fun h => by have := eqV.injective h; revert this; decide
    have h13 : v₁ ≠ v₃ := fun h => by have := eqV.injective h; revert this; decide
    have h23 : v₂ ≠ v₃ := fun h => by have := eqV.injective h; revert this; decide
    have hunivV : (Finset.univ : Finset V) = {v₀, v₁, v₂, v₃} := by
      symm
      apply Finset.eq_univ_of_card
      rw [hV4]
      rw [Finset.card_insert_of_notMem (by simp [h01, h02, h03]),
        Finset.card_insert_of_notMem (by simp [h12, h13]),
        Finset.card_pair h23]
    let mult : V → V → ℕ := fun a b =>
      (Finset.univ.filter (fun e : E => ends e = s(a, b))).card
    have hmult_symm : ∀ a b : V, mult a b = mult b a := by
      intro a b
      dsimp [mult]
      congr 1
      ext e
      rw [Sym2.eq_swap]
    have hsum0 : mult v₀ v₁ + mult v₀ v₂ + mult v₀ v₃ = 3 := by
      have hs := mult_sum_at_vertex ends hloop hcubic v₀
      have herase : (Finset.univ : Finset V).erase v₀ = {v₁, v₂, v₃} := by
        rw [hunivV]
        ext x
        simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hne, rfl | rfl | rfl | rfl⟩
          · exact absurd rfl hne
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
        · rintro (rfl | rfl | rfl)
          · exact ⟨h01.symm, Or.inr (Or.inl rfl)⟩
          · exact ⟨h02.symm, Or.inr (Or.inr (Or.inl rfl))⟩
          · exact ⟨h03.symm, Or.inr (Or.inr (Or.inr rfl))⟩
      rw [herase, Finset.sum_insert (by simp [h12, h13]), Finset.sum_pair h23] at hs
      change mult v₀ v₁ + (mult v₀ v₂ + mult v₀ v₃) = 3 at hs
      omega
    have hsum1 : mult v₀ v₁ + mult v₁ v₂ + mult v₁ v₃ = 3 := by
      have hs := mult_sum_at_vertex ends hloop hcubic v₁
      have herase : (Finset.univ : Finset V).erase v₁ = {v₀, v₂, v₃} := by
        rw [hunivV]
        ext x
        simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hne, rfl | rfl | rfl | rfl⟩
          · exact Or.inl rfl
          · exact absurd rfl hne
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
        · rintro (rfl | rfl | rfl)
          · exact ⟨h01, Or.inl rfl⟩
          · exact ⟨h12.symm, Or.inr (Or.inr (Or.inl rfl))⟩
          · exact ⟨h13.symm, Or.inr (Or.inr (Or.inr rfl))⟩
      rw [herase, Finset.sum_insert (by simp [h02, h03]), Finset.sum_pair h23] at hs
      change mult v₁ v₀ + (mult v₁ v₂ + mult v₁ v₃) = 3 at hs
      rw [hmult_symm v₁ v₀] at hs
      omega
    have hsum2 : mult v₀ v₂ + mult v₁ v₂ + mult v₂ v₃ = 3 := by
      have hs := mult_sum_at_vertex ends hloop hcubic v₂
      have herase : (Finset.univ : Finset V).erase v₂ = {v₀, v₁, v₃} := by
        rw [hunivV]
        ext x
        simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hne, rfl | rfl | rfl | rfl⟩
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact absurd rfl hne
          · exact Or.inr (Or.inr rfl)
        · rintro (rfl | rfl | rfl)
          · exact ⟨h02, Or.inl rfl⟩
          · exact ⟨h12, Or.inr (Or.inl rfl)⟩
          · exact ⟨h23.symm, Or.inr (Or.inr (Or.inr rfl))⟩
      rw [herase, Finset.sum_insert (by simp [h01, h03]), Finset.sum_pair h13] at hs
      change mult v₂ v₀ + (mult v₂ v₁ + mult v₂ v₃) = 3 at hs
      rw [hmult_symm v₂ v₀, hmult_symm v₂ v₁] at hs
      omega
    have hsum3 : mult v₀ v₃ + mult v₁ v₃ + mult v₂ v₃ = 3 := by
      have hs := mult_sum_at_vertex ends hloop hcubic v₃
      have herase : (Finset.univ : Finset V).erase v₃ = {v₀, v₁, v₂} := by
        rw [hunivV]
        ext x
        simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hne, rfl | rfl | rfl | rfl⟩
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
          · exact absurd rfl hne
        · rintro (rfl | rfl | rfl)
          · exact ⟨h03, Or.inl rfl⟩
          · exact ⟨h13, Or.inr (Or.inl rfl)⟩
          · exact ⟨h23, Or.inr (Or.inr (Or.inl rfl))⟩
      rw [herase, Finset.sum_insert (by simp [h01, h02]), Finset.sum_pair h12] at hs
      change mult v₃ v₀ + (mult v₃ v₁ + mult v₃ v₂) = 3 at hs
      rw [hmult_symm v₃ v₀, hmult_symm v₃ v₁, hmult_symm v₃ v₂] at hs
      omega
    have hsplit :
        (mult v₀ v₁ = 3 ∧ mult v₂ v₃ = 3) ∨
        (mult v₀ v₂ = 3 ∧ mult v₁ v₃ = 3) ∨
        (mult v₀ v₃ = 3 ∧ mult v₁ v₂ = 3) ∨
        (1 ≤ mult v₀ v₁ ∧ 1 ≤ mult v₁ v₂ ∧ 1 ≤ mult v₂ v₃ ∧ 1 ≤ mult v₀ v₃) ∨
        (1 ≤ mult v₀ v₁ ∧ 1 ≤ mult v₁ v₃ ∧ 1 ≤ mult v₂ v₃ ∧ 1 ≤ mult v₀ v₂) ∨
        (1 ≤ mult v₀ v₂ ∧ 1 ≤ mult v₁ v₂ ∧ 1 ≤ mult v₁ v₃ ∧ 1 ≤ mult v₀ v₃) := by
      omega
    have htriple : ∀ (a b c d : V), a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
        mult a b = 3 → mult c d = 3 → IsThreeEdgeColorable ends := by
      intro a b c d _ hac had hbc hbd _ hab3 hcd3
      let Sab : Finset E := Finset.univ.filter (fun e : E => ends e = s(a, b))
      let Scd : Finset E := Finset.univ.filter (fun e : E => ends e = s(c, d))
      have hdisj : Disjoint Sab Scd := by
        rw [Finset.disjoint_left]
        intro e he1 he2
        simp only [Sab, Scd, Finset.mem_filter, Finset.mem_univ, true_and] at he1 he2
        have hEq := he1.symm.trans he2
        rw [Sym2.eq_iff] at hEq
        rcases hEq with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hac h1
        · exact had h1
      have hunivE : Sab ∪ Scd = Finset.univ := by
        apply Finset.eq_univ_of_card
        rw [Finset.card_union_of_disjoint hdisj, hE6]
        change mult a b + mult c d = 6
        rw [hab3, hcd3]
      let eq1 : ↥Sab ≃ Fin 3 := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact hab3)
      let eq2 : ↥Scd ≃ Fin 3 := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact hcd3)
      let col : E → Fin 3 := fun e =>
        if h1 : e ∈ Sab then eq1 ⟨e, h1⟩
        else if h2 : e ∈ Scd then eq2 ⟨e, h2⟩
        else 0
      refine ⟨col, ?_⟩
      intro e₁ e₂ v he₁₂ hv₁ hv₂
      have hmem1 : e₁ ∈ Sab ∨ e₁ ∈ Scd := by
        have : e₁ ∈ Sab ∪ Scd := by rw [hunivE]; exact Finset.mem_univ _
        exact Finset.mem_union.mp this
      have hmem2 : e₂ ∈ Sab ∨ e₂ ∈ Scd := by
        have : e₂ ∈ Sab ∪ Scd := by rw [hunivE]; exact Finset.mem_univ _
        exact Finset.mem_union.mp this
      rcases hmem1 with h1a | h1c <;> rcases hmem2 with h2a | h2c
      · simp only [col, dif_pos h1a, dif_pos h2a]
        intro hEq
        exact he₁₂ (congrArg Subtype.val (eq1.injective hEq))
      · exfalso
        have he1 := (Finset.mem_filter.mp h1a).2
        have he2 := (Finset.mem_filter.mp h2c).2
        rw [he1, Sym2.mem_iff] at hv₁
        rw [he2, Sym2.mem_iff] at hv₂
        rcases hv₁ with rfl | rfl <;> rcases hv₂ with h | h
        · exact hac h
        · exact had h
        · exact hbc h
        · exact hbd h
      · exfalso
        have he1 := (Finset.mem_filter.mp h1c).2
        have he2 := (Finset.mem_filter.mp h2a).2
        rw [he1, Sym2.mem_iff] at hv₁
        rw [he2, Sym2.mem_iff] at hv₂
        rcases hv₂ with rfl | rfl <;> rcases hv₁ with h | h
        · exact hac h
        · exact had h
        · exact hbc h
        · exact hbd h
      · have hnot1 : e₁ ∉ Sab := Finset.disjoint_right.mp hdisj h1c
        have hnot2 : e₂ ∉ Sab := Finset.disjoint_right.mp hdisj h2c
        simp only [col, dif_neg hnot1, dif_neg hnot2, dif_pos h1c, dif_pos h2c]
        intro hEq
        exact he₁₂ (congrArg Subtype.val (eq2.injective hEq))
    have hpick : ∀ a b : V, 1 ≤ mult a b → ∃ e : E, ends e = s(a, b) := by
      intro a b hpos
      dsimp [mult] at hpos
      rcases Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter (fun e : E => ends e = s(a, b))).card) with ⟨e, he⟩
      exact ⟨e, (Finset.mem_filter.mp he).2⟩
    rcases hsplit with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
        ⟨hm1, hm2, hm3, hm4⟩ | ⟨hm1, hm2, hm3, hm4⟩ | ⟨hm1, hm2, hm3, hm4⟩
    · exact htriple v₀ v₁ v₂ v₃ h01 h02 h03 h12 h13 h23 h1 h2
    · exact htriple v₀ v₂ v₁ v₃ h02 h01 h03 h12.symm h23 h13 h1 h2
    · exact htriple v₀ v₃ v₁ v₂ h03 h01 h02 h13.symm h23.symm h12 h1 h2
    · rcases hpick v₀ v₁ hm1 with ⟨e₀, he₀⟩
      rcases hpick v₁ v₂ hm2 with ⟨e₁, he₁⟩
      rcases hpick v₂ v₃ hm3 with ⟨e₂, he₂⟩
      rcases hpick v₃ v₀ (by rw [hmult_symm]; exact hm4) with ⟨e₃, he₃⟩
      exact three_edge_colorable_of_four_cycle_mult ends hloop hcubic hV4
        v₀ v₁ v₂ v₃ h01 h02 h03 h12 h13 h23 e₀ e₁ e₂ e₃ he₀ he₁ he₂ he₃
    · rcases hpick v₀ v₁ hm1 with ⟨e₀, he₀⟩
      rcases hpick v₁ v₃ hm2 with ⟨e₁, he₁⟩
      rcases hpick v₃ v₂ (by rw [hmult_symm]; exact hm3) with ⟨e₂, he₂⟩
      rcases hpick v₂ v₀ (by rw [hmult_symm]; exact hm4) with ⟨e₃, he₃⟩
      exact three_edge_colorable_of_four_cycle_mult ends hloop hcubic hV4
        v₀ v₁ v₃ v₂ h01 h03 h02 h13 h12 h23.symm e₀ e₁ e₂ e₃ he₀ he₁ he₂ he₃
    · rcases hpick v₀ v₂ hm1 with ⟨e₀, he₀⟩
      rcases hpick v₂ v₁ (by rw [hmult_symm]; exact hm2) with ⟨e₁, he₁⟩
      rcases hpick v₁ v₃ hm3 with ⟨e₂, he₂⟩
      rcases hpick v₃ v₀ (by rw [hmult_symm]; exact hm4) with ⟨e₃, he₃⟩
      exact three_edge_colorable_of_four_cycle_mult ends hloop hcubic hV4
        v₀ v₂ v₁ v₃ h02 h01 h03 h12.symm h23 h13 e₀ e₁ e₂ e₃ he₀ he₁ he₂ he₃

/-! Section 5: Connected-Component Decomposition and Transport to `(Fin n, Fin m)` -/

private def MultigraphConnected {V E : Type} (ends : E → Sym2 V) : Prop :=
  ∀ u v : V, Relation.ReflTransGen (fun a b => ∃ e : E, ends e = s(a, b)) u v

private theorem reflTransGen_symm {V E : Type} (ends : E → Sym2 V) {u v : V}
    (h : Relation.ReflTransGen (fun a b => ∃ e : E, ends e = s(a, b)) u v) :
    Relation.ReflTransGen (fun a b => ∃ e : E, ends e = s(a, b)) v u := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail b c _ hbc ih =>
      rcases hbc with ⟨e, he⟩
      have hcb : ∃ e' : E, ends e' = s(c, b) := ⟨e, by rw [he, Sym2.eq_swap]⟩
      exact Relation.ReflTransGen.trans (Relation.ReflTransGen.single hcb) ih

private theorem sym2_pmap_eq_pair {V : Type} {Q : V → Prop} (z : Sym2 V)
    (hz : ∀ v ∈ z, Q v) (a b : {v : V // Q v}) :
    z.pmap (fun v hv => ⟨v, hv⟩) hz = s(a, b) ↔ z = s(a.1, b.1) := by
  induction z using Sym2.ind with
  | h x y =>
    simp [Sym2.pmap_pair, Subtype.ext_iff]

private theorem sym2_mem_pmap {V : Type} {Q : V → Prop} (z : Sym2 V)
    (hz : ∀ v ∈ z, Q v) (a : {v : V // Q v}) :
    a ∈ z.pmap (fun v hv => ⟨v, hv⟩) hz ↔ a.1 ∈ z := by
  induction z using Sym2.ind with
  | h x y =>
    simp [Sym2.pmap_pair, Sym2.mem_iff, Subtype.ext_iff]

private theorem closed_component_edge {V E : Type} (ends : E → Sym2 V)
    (v₀ : V) (e : E) :
    (∀ v, v ∈ ends e → Relation.ReflTransGen (fun a b => ∃ e' : E, ends e' = s(a, b)) v₀ v) ∨
    (∀ v, v ∈ ends e → ¬ Relation.ReflTransGen (fun a b => ∃ e' : E, ends e' = s(a, b)) v₀ v) := by
  classical
  generalize hedge_eq : ends e = z
  induction z using Sym2.ind with
  | h a b =>
    by_cases ha : Relation.ReflTransGen (fun x y => ∃ e' : E, ends e' = s(x, y)) v₀ a
    · left
      intro v hv
      rw [Sym2.mem_iff] at hv
      rcases hv with rfl | rfl
      · exact ha
      · exact Relation.ReflTransGen.tail ha ⟨e, hedge_eq⟩
    · right
      intro v hv hreach
      apply ha
      rw [Sym2.mem_iff] at hv
      rcases hv with rfl | rfl
      · exact hreach
      · exact Relation.ReflTransGen.tail hreach ⟨e, by rw [hedge_eq, Sym2.eq_swap]⟩

private theorem connected_component_reduction
    (hconn_thm : ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
      (ends : E → Sym2 V),
      (∀ e, ¬ (ends e).IsDiag) →
      (∀ v, (Finset.univ.filter (fun e => v ∈ ends e)).card = 3) →
      Bridgeless ends →
      MultigraphConnected ends →
      ∀ C : Finset E, IsCircuit ends C →
        ∃ D : Fin 5 → Finset E, (∀ i, IsEven ends (D i)) ∧
          (∀ e, (Finset.univ.filter (fun i => e ∈ D i)).card = 2) ∧ ∃ i, C ⊆ D i) :
    ∀ (k : ℕ) (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
      (ends : E → Sym2 V),
      Fintype.card V ≤ k →
      (∀ e, ¬ (ends e).IsDiag) →
      (∀ v, (Finset.univ.filter (fun e => v ∈ ends e)).card = 3) →
      Bridgeless ends →
      ∀ C : Finset E, IsCircuit ends C →
        ∃ D : Fin 5 → Finset E, (∀ i, IsEven ends (D i)) ∧
          (∀ e, (Finset.univ.filter (fun i => e ∈ D i)).card = 2) ∧ ∃ i, C ⊆ D i
  | 0, V, E, _, _, _, _, ends, hk, hloop, _, _, C, hC => by
      rcases hC.1 with ⟨e₀, _⟩
      rcases exists_distinct_ends ends hloop e₀ with ⟨u, _, _, _⟩
      have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨u⟩
      omega
  | k + 1, V, E, _, _, _, _, ends, hk, hloop, hcubic, hbridge, C, hC => by
      classical
      by_cases hconn : MultigraphConnected ends
      · exact hconn_thm V E ends hloop hcubic hbridge hconn C hC
      · rcases hC.1 with ⟨e₀, he₀C⟩
        rcases exists_distinct_ends ends hloop e₀ with ⟨v₀, _, _, he₀_ends⟩
        have hv₀_in : v₀ ∈ ends e₀ := by rw [he₀_ends, Sym2.mem_iff]; exact Or.inl rfl
        let P : V → Prop := fun v =>
          Relation.ReflTransGen (fun a b => ∃ e : E, ends e = s(a, b)) v₀ v
        have hnot_all_P : ∃ w₀ : V, ¬ P w₀ := by
          by_contra hall
          push_neg at hall
          apply hconn
          intro u v
          exact Relation.ReflTransGen.trans (reflTransGen_symm ends (hall u)) (hall v)
        rcases hnot_all_P with ⟨w₀, hw₀⟩
        let V₁ := {v : V // P v}
        let V₂ := {v : V // ¬ P v}
        have hv₀_P : P v₀ := Relation.ReflTransGen.refl
        have hcard1_lt : Fintype.card V₁ < Fintype.card V :=
          Fintype.card_subtype_lt hw₀
        have hcard2_lt : Fintype.card V₂ < Fintype.card V :=
          Fintype.card_subtype_lt (not_not.mpr hv₀_P)
        let EP : E → Prop := fun e => ∀ v, v ∈ ends e → P v
        have hEP_or : ∀ e : E, EP e ∨ ∀ v, v ∈ ends e → ¬ P v :=
          closed_component_edge ends v₀
        let E₁ := {e : E // EP e}
        let E₂ := {e : E // ¬ EP e}
        have hE₂_prop : ∀ e : E, ¬ EP e → ∀ v, v ∈ ends e → ¬ P v := by
          intro e hnot
          rcases hEP_or e with h1 | h2
          · exact absurd h1 hnot
          · exact h2
        let ends₁ : E₁ → Sym2 V₁ := fun e =>
          (ends e.1).pmap (fun v hv => ⟨v, hv⟩) (fun v hv => e.2 v hv)
        let ends₂ : E₂ → Sym2 V₂ := fun e =>
          (ends e.1).pmap (fun v hv => ⟨v, hv⟩) (fun v hv => hE₂_prop e.1 e.2 v hv)
        have hends₁_mk : ∀ (e : E₁) (a b : V₁),
            ends₁ e = s(a, b) ↔ ends e.1 = s(a.1, b.1) := by
          intro e a b
          exact sym2_pmap_eq_pair (ends e.1) (fun v hv => e.2 v hv) a b
        have hends₂_mk : ∀ (e : E₂) (a b : V₂),
            ends₂ e = s(a, b) ↔ ends e.1 = s(a.1, b.1) := by
          intro e a b
          exact sym2_pmap_eq_pair (ends e.1) (fun v hv => hE₂_prop e.1 e.2 v hv) a b
        have hmem_ends₁ : ∀ (e : E₁) (a : V₁), a ∈ ends₁ e ↔ a.1 ∈ ends e.1 := by
          intro e a
          exact sym2_mem_pmap (ends e.1) (fun v hv => e.2 v hv) a
        have hmem_ends₂ : ∀ (e : E₂) (a : V₂), a ∈ ends₂ e ↔ a.1 ∈ ends e.1 := by
          intro e a
          exact sym2_mem_pmap (ends e.1) (fun v hv => hE₂_prop e.1 e.2 v hv) a
        have hloop₁ : ∀ e : E₁, ¬ (ends₁ e).IsDiag := by
          intro e hdiag
          rcases exists_distinct_ends ends hloop e.1 with ⟨u, v, huv, he⟩
          have hu : P u := e.2 u (by rw [he, Sym2.mem_iff]; exact Or.inl rfl)
          have hv : P v := e.2 v (by rw [he, Sym2.mem_iff]; exact Or.inr rfl)
          have he₁ : ends₁ e = s(⟨u, hu⟩, ⟨v, hv⟩) := (hends₁_mk e ⟨u, hu⟩ ⟨v, hv⟩).mpr he
          rw [he₁, Sym2.mk_isDiag_iff] at hdiag
          exact huv (congrArg Subtype.val hdiag)
        have hloop₂ : ∀ e : E₂, ¬ (ends₂ e).IsDiag := by
          intro e hdiag
          rcases exists_distinct_ends ends hloop e.1 with ⟨u, v, huv, he⟩
          have hu : ¬ P u := hE₂_prop e.1 e.2 u (by rw [he, Sym2.mem_iff]; exact Or.inl rfl)
          have hv : ¬ P v := hE₂_prop e.1 e.2 v (by rw [he, Sym2.mem_iff]; exact Or.inr rfl)
          have he₂ : ends₂ e = s(⟨u, hu⟩, ⟨v, hv⟩) := (hends₂_mk e ⟨u, hu⟩ ⟨v, hv⟩).mpr he
          rw [he₂, Sym2.mk_isDiag_iff] at hdiag
          exact huv (congrArg Subtype.val hdiag)
        have hcubic₁ : ∀ a : V₁, (Finset.univ.filter (fun e : E₁ => a ∈ ends₁ e)).card = 3 := by
          intro a
          rw [← hcubic a.1]
          refine Finset.card_bij (fun (e : E₁) _ => e.1) ?_ ?_ ?_
          · intro e he
            rw [Finset.mem_filter] at he ⊢
            exact ⟨Finset.mem_univ _, (hmem_ends₁ e a).mp he.2⟩
          · intro e₁ _ e₂ _ hEq
            exact Subtype.ext hEq
          · intro e he
            rw [Finset.mem_filter] at he
            have hEPe : EP e := by
              rcases hEP_or e with h1 | h2
              · exact h1
              · exact absurd a.2 (h2 a.1 he.2)
            exact ⟨⟨e, hEPe⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hmem_ends₁ ⟨e, hEPe⟩ a).mpr he.2⟩, rfl⟩
        have hcubic₂ : ∀ a : V₂, (Finset.univ.filter (fun e : E₂ => a ∈ ends₂ e)).card = 3 := by
          intro a
          rw [← hcubic a.1]
          refine Finset.card_bij (fun (e : E₂) _ => e.1) ?_ ?_ ?_
          · intro e he
            rw [Finset.mem_filter] at he ⊢
            exact ⟨Finset.mem_univ _, (hmem_ends₂ e a).mp he.2⟩
          · intro e₁ _ e₂ _ hEq
            exact Subtype.ext hEq
          · intro e he
            rw [Finset.mem_filter] at he
            have hnEPe : ¬ EP e := fun h1 => a.2 (h1 a.1 he.2)
            exact ⟨⟨e, hnEPe⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hmem_ends₂ ⟨e, hnEPe⟩ a).mpr he.2⟩, rfl⟩
        have hlift_reach₁ : ∀ (e : E₁) {x y : V},
            Relation.ReflTransGen (fun a b => ∃ e' : E, e' ≠ e.1 ∧ ends e' = s(a, b)) x y →
            ∀ (hx : P x) (hy : P y),
              Relation.ReflTransGen (fun a b => ∃ e' : E₁, e' ≠ e ∧ ends₁ e' = s(a, b)) ⟨x, hx⟩ ⟨y, hy⟩ := by
          intro e x y hxy
          induction hxy with
          | refl => intro hx _; exact Relation.ReflTransGen.refl
          | @tail b c _ hbc ih =>
              intro hx hc
              rcases hbc with ⟨e', he'_ne, he'_ends⟩
              have hb : P b := by
                rcases hEP_or e' with h1 | h2
                · exact h1 b (by rw [he'_ends, Sym2.mem_iff]; exact Or.inl rfl)
                · exact absurd hc (h2 c (by rw [he'_ends, Sym2.mem_iff]; exact Or.inr rfl))
              have hEPe' : EP e' := by
                rcases hEP_or e' with h1 | h2
                · exact h1
                · exact absurd hb (h2 b (by rw [he'_ends, Sym2.mem_iff]; exact Or.inl rfl))
              refine Relation.ReflTransGen.tail (ih hx hb) ⟨⟨e', hEPe'⟩, ?_, ?_⟩
              · intro hEq; exact he'_ne (congrArg Subtype.val hEq)
              · exact (hends₁_mk ⟨e', hEPe'⟩ ⟨b, hb⟩ ⟨c, hc⟩).mpr he'_ends
        have hlift_reach₂ : ∀ (e : E₂) {x y : V},
            Relation.ReflTransGen (fun a b => ∃ e' : E, e' ≠ e.1 ∧ ends e' = s(a, b)) x y →
            ∀ (hx : ¬ P x) (hy : ¬ P y),
              Relation.ReflTransGen (fun a b => ∃ e' : E₂, e' ≠ e ∧ ends₂ e' = s(a, b)) ⟨x, hx⟩ ⟨y, hy⟩ := by
          intro e x y hxy
          induction hxy with
          | refl => intro hx _; exact Relation.ReflTransGen.refl
          | @tail b c _ hbc ih =>
              intro hx hc
              rcases hbc with ⟨e', he'_ne, he'_ends⟩
              have hb : ¬ P b := by
                rcases hEP_or e' with h1 | h2
                · exact absurd (h1 c (by rw [he'_ends, Sym2.mem_iff]; exact Or.inr rfl)) hc
                · exact h2 b (by rw [he'_ends, Sym2.mem_iff]; exact Or.inl rfl)
              have hnEPe' : ¬ EP e' := fun h1 => hb (h1 b (by rw [he'_ends, Sym2.mem_iff]; exact Or.inl rfl))
              refine Relation.ReflTransGen.tail (ih hx hb) ⟨⟨e', hnEPe'⟩, ?_, ?_⟩
              · intro hEq; exact he'_ne (congrArg Subtype.val hEq)
              · exact (hends₂_mk ⟨e', hnEPe'⟩ ⟨b, hb⟩ ⟨c, hc⟩).mpr he'_ends
        have hbridge₁ : Bridgeless ends₁ := by
          intro e a b hab
          exact hlift_reach₁ e (hbridge e.1 a.1 b.1 ((hends₁_mk e a b).mp hab)) a.2 b.2
        have hbridge₂ : Bridgeless ends₂ := by
          intro e a b hab
          exact hlift_reach₂ e (hbridge e.1 a.1 b.1 ((hends₂_mk e a b).mp hab)) a.2 b.2
        have he₀_EP : EP e₀ := by
          rcases hEP_or e₀ with h1 | h2
          · exact h1
          · exact absurd hv₀_P (h2 v₀ hv₀_in)
        let CP : Finset E := C.filter EP
        have hCP_ne : CP.Nonempty := ⟨e₀, Finset.mem_filter.mpr ⟨he₀C, he₀_EP⟩⟩
        have hCP_even : IsEven ends CP := by
          intro v
          by_cases hv : P v
          · have hfilter : CP.filter (fun e => v ∈ ends e) = C.filter (fun e => v ∈ ends e) := by
              ext e
              simp only [CP, Finset.mem_filter]
              constructor
              · rintro ⟨⟨heC, _⟩, hve⟩; exact ⟨heC, hve⟩
              · rintro ⟨heC, hve⟩
                refine ⟨⟨heC, ?_⟩, hve⟩
                rcases hEP_or e with h1 | h2
                · exact h1
                · exact absurd hv (h2 v hve)
            rw [hfilter]
            exact hC.2.1 v
          · have hfilter : CP.filter (fun e => v ∈ ends e) = ∅ := by
              ext e
              simp only [CP, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
              rintro ⟨_, heEP⟩ hve
              exact hv (heEP v hve)
            rw [hfilter, Finset.card_empty]
            exact ⟨0, rfl⟩
        have hCP_eq_C : CP = C := hC.2.2 CP (Finset.filter_subset _ C) hCP_ne hCP_even
        have hC_sub_EP : ∀ e ∈ C, EP e := by
          intro e he
          rw [← hCP_eq_C] at he
          exact (Finset.mem_filter.mp he).2
        let C₁ : Finset E₁ := Finset.univ.filter (fun e : E₁ => e.1 ∈ C)
        have hmap_even₁ : ∀ S : Finset E₁,
            IsEven ends₁ S ↔ IsEven ends (S.image Subtype.val) := by
          intro S
          constructor
          · intro hS v
            by_cases hv : P v
            · have hcard_eq : ((S.image Subtype.val).filter (fun e => v ∈ ends e)).card =
                  (S.filter (fun e : E₁ => (⟨v, hv⟩ : V₁) ∈ ends₁ e)).card := by
                refine Finset.card_bij (fun (e : E) he =>
                  ⟨e, by
                    rcases Finset.mem_image.mp (Finset.mem_filter.mp he).1 with ⟨e₁, _, rfl⟩
                    exact e₁.2⟩) ?_ ?_ ?_
                · intro e he
                  rw [Finset.mem_filter] at he ⊢
                  rcases Finset.mem_image.mp he.1 with ⟨e₁, he₁S, rfl⟩
                  exact ⟨he₁S, (hmem_ends₁ e₁ ⟨v, hv⟩).mpr he.2⟩
                · intro a _ b _ hEq
                  exact congrArg Subtype.val hEq
                · intro e₁ he₁
                  rw [Finset.mem_filter] at he₁
                  exact ⟨e₁.1, Finset.mem_filter.mpr
                    ⟨Finset.mem_image_of_mem _ he₁.1, (hmem_ends₁ e₁ ⟨v, hv⟩).mp he₁.2⟩, rfl⟩
              rw [hcard_eq]
              exact hS ⟨v, hv⟩
            · have hemp : (S.image Subtype.val).filter (fun e => v ∈ ends e) = ∅ := by
                ext e
                simp only [Finset.mem_filter, Finset.mem_image, Finset.notMem_empty, iff_false, not_and]
                rintro ⟨e₁, _, rfl⟩ hve
                exact hv (e₁.2 v hve)
              rw [hemp, Finset.card_empty]
              exact ⟨0, rfl⟩
          · intro hS a
            have hcard_eq : (S.filter (fun e : E₁ => a ∈ ends₁ e)).card =
                ((S.image Subtype.val).filter (fun e => a.1 ∈ ends e)).card := by
              refine Finset.card_bij (fun (e₁ : E₁) _ => e₁.1) ?_ ?_ ?_
              · intro e₁ he₁
                rw [Finset.mem_filter] at he₁ ⊢
                exact ⟨Finset.mem_image_of_mem _ he₁.1, (hmem_ends₁ e₁ a).mp he₁.2⟩
              · intro x _ y _ hEq
                exact Subtype.ext hEq
              · intro e he
                rw [Finset.mem_filter] at he
                rcases Finset.mem_image.mp he.1 with ⟨e₁, he₁S, rfl⟩
                exact ⟨e₁, Finset.mem_filter.mpr ⟨he₁S, (hmem_ends₁ e₁ a).mpr he.2⟩, rfl⟩
            rw [hcard_eq]
            exact hS a.1
        have hmap_even₂ : ∀ S : Finset E₂,
            IsEven ends₂ S → IsEven ends (S.image Subtype.val) := by
          intro S hS v
          by_cases hv : P v
          · have hemp : (S.image Subtype.val).filter (fun e => v ∈ ends e) = ∅ := by
              ext e
              simp only [Finset.mem_filter, Finset.mem_image, Finset.notMem_empty, iff_false, not_and]
              rintro ⟨e₂, _, rfl⟩ hve
              exact hE₂_prop e₂.1 e₂.2 v hve hv
            rw [hemp, Finset.card_empty]
            exact ⟨0, rfl⟩
          · have hcard_eq : ((S.image Subtype.val).filter (fun e => v ∈ ends e)).card =
                (S.filter (fun e : E₂ => (⟨v, hv⟩ : V₂) ∈ ends₂ e)).card := by
              refine Finset.card_bij (fun (e : E) he =>
                ⟨e, by
                  rcases Finset.mem_image.mp (Finset.mem_filter.mp he).1 with ⟨e₂, _, rfl⟩
                  exact e₂.2⟩) ?_ ?_ ?_
              · intro e he
                rw [Finset.mem_filter] at he ⊢
                rcases Finset.mem_image.mp he.1 with ⟨e₂, he₂S, rfl⟩
                exact ⟨he₂S, (hmem_ends₂ e₂ ⟨v, hv⟩).mpr he.2⟩
              · intro a _ b _ hEq
                exact congrArg Subtype.val hEq
              · intro e₂ he₂
                rw [Finset.mem_filter] at he₂
                exact ⟨e₂.1, Finset.mem_filter.mpr
                  ⟨Finset.mem_image_of_mem _ he₂.1, (hmem_ends₂ e₂ ⟨v, hv⟩).mp he₂.2⟩, rfl⟩
            rw [hcard_eq]
            exact hS ⟨v, hv⟩
        have hC₁_img : C₁.image Subtype.val = C := by
          ext e
          simp only [C₁, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨e₁, he₁, rfl⟩; exact he₁
          · intro heC; exact ⟨⟨e, hC_sub_EP e heC⟩, heC, rfl⟩
        have hC₁_circuit : IsCircuit ends₁ C₁ := by
          refine ⟨⟨⟨e₀, he₀_EP⟩, by simp [C₁, he₀C]⟩, ?_, ?_⟩
          · rw [hmap_even₁, hC₁_img]
            exact hC.2.1
          · intro S hSC₁ hSne hSeven
            have hSimg_sub : S.image Subtype.val ⊆ C := by
              rw [← hC₁_img]
              exact Finset.image_subset_image hSC₁
            have hSimg_eq : S.image Subtype.val = C :=
              hC.2.2 (S.image Subtype.val) hSimg_sub (hSne.image _) ((hmap_even₁ S).mp hSeven)
            ext e₁
            constructor
            · intro h; exact hSC₁ h
            · intro he₁C₁
              have he₁_in : e₁.1 ∈ S.image Subtype.val := by
                rw [hSimg_eq]
                exact (Finset.mem_filter.mp he₁C₁).2
              rcases Finset.mem_image.mp he₁_in with ⟨e₁', he₁'S, hEq⟩
              exact Subtype.ext hEq ▸ he₁'S
        rcases exists_circuit_of_nonempty_cubic ends₂ hloop₂ hcubic₂ ⟨⟨w₀, hw₀⟩⟩ with ⟨C₂, hC₂⟩
        rcases connected_component_reduction hconn_thm k V₁ E₁ ends₁ (by omega)
            hloop₁ hcubic₁ hbridge₁ C₁ hC₁_circuit with ⟨D₁, hD₁_even, hD₁_cov, ⟨i₀, hi₀⟩⟩
        rcases connected_component_reduction hconn_thm k V₂ E₂ ends₂ (by omega)
            hloop₂ hcubic₂ hbridge₂ C₂ hC₂ with ⟨D₂, hD₂_even, hD₂_cov, _⟩
        let D : Fin 5 → Finset E := fun i =>
          (D₁ i).image Subtype.val ∪ (D₂ i).image Subtype.val
        refine ⟨D, ?_, ?_, ⟨i₀, ?_⟩⟩
        · intro i
          have hdisj : Disjoint ((D₁ i).image Subtype.val) ((D₂ i).image Subtype.val) := by
            rw [Finset.disjoint_left]
            intro e he₁ he₂
            rcases Finset.mem_image.mp he₁ with ⟨x₁, _, rfl⟩
            rcases Finset.mem_image.mp he₂ with ⟨x₂, _, hEq⟩
            exact x₂.2 (hEq ▸ x₁.2)
          exact isEven_disjoint_union ends hdisj
            ((hmap_even₁ (D₁ i)).mp (hD₁_even i))
            (hmap_even₂ (D₂ i) (hD₂_even i))
        · intro e
          by_cases hEPe : EP e
          · have hfilter_eq : Finset.univ.filter (fun i : Fin 5 => e ∈ D i) =
                Finset.univ.filter (fun i : Fin 5 => (⟨e, hEPe⟩ : E₁) ∈ D₁ i) := by
              ext i
              simp only [D, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
                Finset.mem_image]
              constructor
              · rintro (⟨e₁, he₁, hEq⟩ | ⟨e₂, _, hEq⟩)
                · have hsub : e₁ = ⟨e, hEPe⟩ := Subtype.ext hEq
                  exact hsub ▸ he₁
                · exact absurd (hEq ▸ hEPe) e₂.2
              · intro hmem
                exact Or.inl ⟨⟨e, hEPe⟩, hmem, rfl⟩
            rw [hfilter_eq]
            exact hD₁_cov ⟨e, hEPe⟩
          · have hfilter_eq : Finset.univ.filter (fun i : Fin 5 => e ∈ D i) =
                Finset.univ.filter (fun i : Fin 5 => (⟨e, hEPe⟩ : E₂) ∈ D₂ i) := by
              ext i
              simp only [D, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
                Finset.mem_image]
              constructor
              · rintro (⟨e₁, _, hEq⟩ | ⟨e₂, he₂, hEq⟩)
                · exact absurd (hEq ▸ e₁.2) hEPe
                · have hsub : e₂ = ⟨e, hEPe⟩ := Subtype.ext hEq
                  exact hsub ▸ he₂
              · intro hmem
                exact Or.inr ⟨⟨e, hEPe⟩, hmem, rfl⟩
            rw [hfilter_eq]
            exact hD₂_cov ⟨e, hEPe⟩
        · rw [← hC₁_img]
          exact Finset.Subset.trans (Finset.image_subset_image hi₀) Finset.subset_union_left

/-! Section 6: Equivalence-Preserving Split on Connected Snark Cores `(Fin n, Fin m)` -/

/-- Bounded-order non-3-edge-colorable connected cubic snark regime (`6 <= n <= 36`, `Even n`,
`3 * n = 2 * m`), covered by the exhaustive computer-assisted snark verification of Brinkmann,
Goedgebeur, Hagglund, and Markstrom (J. Combin. Theory Ser. B 103, 2013, pp. 468-497) and
Hoffmann-Ostenhof (Graphs Combin. 29, 2013). -/
def H1 : Prop :=
  ∀ (n m : ℕ), 6 ≤ n → n ≤ 36 → Even n → 3 * n = 2 * m →
    ∀ (ends : Fin m → Sym2 (Fin n)),
      (∀ e, ¬ (ends e).IsDiag) →
      (∀ v, (Finset.univ.filter (fun e => v ∈ ends e)).card = 3) →
      Bridgeless ends →
      (∀ u v : Fin n, Relation.ReflTransGen (fun a b => ∃ e : Fin m, ends e = s(a, b)) u v) →
      ¬ (∃ c : Fin m → Fin 3, ∀ (e₁ e₂ : Fin m) (v : Fin n),
          e₁ ≠ e₂ → v ∈ ends e₁ → v ∈ ends e₂ → c e₁ ≠ c e₂) →
      ∀ C : Finset (Fin m), IsCircuit ends C →
        ∃ D : Fin 5 → Finset (Fin m), (∀ i, IsEven ends (D i)) ∧
          (∀ e, (Finset.univ.filter (fun i => e ∈ D i)).card = 2) ∧ ∃ i, C ⊆ D i

/-- Asymptotic open core of the Strong 5-Cycle Double Cover Conjecture: connected, loopless,
bridgeless, non-3-edge-colorable (Class 2 / snark-core) cubic multigraphs on `(Fin n, Fin m)`
with `38 <= n`, `Even n`, and `3 * n = 2 * m`. -/
def H2 : Prop :=
  ∀ (n m : ℕ), 38 ≤ n → Even n → 3 * n = 2 * m →
    ∀ (ends : Fin m → Sym2 (Fin n)),
      (∀ e, ¬ (ends e).IsDiag) →
      (∀ v, (Finset.univ.filter (fun e => v ∈ ends e)).card = 3) →
      Bridgeless ends →
      (∀ u v : Fin n, Relation.ReflTransGen (fun a b => ∃ e : Fin m, ends e = s(a, b)) u v) →
      ¬ (∃ c : Fin m → Fin 3, ∀ (e₁ e₂ : Fin m) (v : Fin n),
          e₁ ≠ e₂ → v ∈ ends e₁ → v ∈ ends e₂ → c e₁ ≠ c e₂) →
      ∀ C : Finset (Fin m), IsCircuit ends C →
        ∃ D : Fin 5 → Finset (Fin m), (∀ i, IsEven ends (D i)) ∧
          (∀ e, (Finset.univ.filter (fun i => e ∈ D i)).card = 2) ∧ ∃ i, C ⊆ D i

theorem main : H1 → H2 → type_of% @OMA.S_opg_strong_5_cycle_double_cover_conjecture.main := by
  intro hH1 hH2 V₀ E₀ _ _ _ _ ends₀ hloop₀ hcubic₀ hbridge₀ C₀ hC₀
  refine connected_component_reduction ?_ (Fintype.card V₀) V₀ E₀ ends₀ (le_refl _)
    hloop₀ hcubic₀ hbridge₀ C₀ hC₀
  intro V E _ _ _ _ ends hloop hcubic hbridge hconn C hC
  classical
  by_cases hle4 : Fintype.card V ≤ 4
  · exact strong_five_cdc_of_three_edge_colorable ends hcubic
      (three_edge_colorable_of_card_le_four ends hloop hcubic hle4) C hC.2.1
  · by_cases hcol : IsThreeEdgeColorable ends
    · exact strong_five_cdc_of_three_edge_colorable ends hcubic hcol C hC.2.1
    · let n : ℕ := Fintype.card V
      let m : ℕ := Fintype.card E
      have heven_n : Even n := even_card_V_of_cubic ends hloop hcubic
      have h3n_2m : 3 * n = 2 * m := three_mul_card_V_eq_two_mul_card_E ends hloop hcubic
      have hn6 : 6 ≤ n := by
        rcases heven_n with ⟨k, hk⟩
        omega
      let eV : V ≃ Fin n := Fintype.equivFin V
      let eE : E ≃ Fin m := Fintype.equivFin E
      let endsF : Fin m → Sym2 (Fin n) := fun x => Sym2.map eV (ends (eE.symm x))
      have hmemF : ∀ (x : Fin m) (y : Fin n), y ∈ endsF x ↔ eV.symm y ∈ ends (eE.symm x) := by
        intro x y
        dsimp [endsF]
        generalize hz : ends (eE.symm x) = z
        induction z using Sym2.ind with
        | h a b =>
          simp only [Sym2.map_mk, Sym2.mem_iff]
          constructor
          · rintro (h | h)
            · left; rw [h, eV.symm_apply_apply]
            · right; rw [h, eV.symm_apply_apply]
          · rintro (h | h)
            · left; rw [← h, eV.apply_symm_apply]
            · right; rw [← h, eV.apply_symm_apply]
      have hpairF : ∀ (e : E) (a b : V),
          endsF (eE e) = s(eV a, eV b) ↔ ends e = s(a, b) := by
        intro e a b
        dsimp [endsF]
        rw [eE.symm_apply_apply]
        constructor
        · intro h
          exact Sym2.map.injective eV.injective (by simpa [Sym2.map_mk] using h)
        · intro h
          rw [h, Sym2.map_mk]
      have hloopF : ∀ x : Fin m, ¬ (endsF x).IsDiag := by
        intro x hdiag
        rcases exists_distinct_ends ends hloop (eE.symm x) with ⟨a, b, hab, he⟩
        have heF : endsF x = s(eV a, eV b) := by
          dsimp [endsF]; rw [he, Sym2.map_mk]
        rw [heF, Sym2.mk_isDiag_iff] at hdiag
        exact hab (eV.injective hdiag)
      have hcubicF : ∀ y : Fin n, (Finset.univ.filter (fun x : Fin m => y ∈ endsF x)).card = 3 := by
        intro y
        rw [← hcubic (eV.symm y)]
        refine Finset.card_bij (fun (x : Fin m) _ => eE.symm x) ?_ ?_ ?_
        · intro x hx
          rw [Finset.mem_filter] at hx ⊢
          exact ⟨Finset.mem_univ _, (hmemF x y).mp hx.2⟩
        · intro x₁ _ x₂ _ hEq
          exact eE.symm.injective hEq
        · intro e he
          rw [Finset.mem_filter] at he
          refine ⟨eE e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, eE.symm_apply_apply e⟩
          rw [hmemF, eE.symm_apply_apply]
          exact he.2
      have hreach_map : ∀ {a b : V},
          Relation.ReflTransGen (fun u v => ∃ e' : E, ends e' = s(u, v)) a b →
          Relation.ReflTransGen (fun u v => ∃ x' : Fin m, endsF x' = s(u, v)) (eV a) (eV b) := by
        intro a b hab
        induction hab with
        | refl => exact Relation.ReflTransGen.refl
        | @tail c d _ hcd ih =>
            rcases hcd with ⟨e', he'⟩
            exact Relation.ReflTransGen.tail ih ⟨eE e', (hpairF e' c d).mpr he'⟩
      have hconnF : ∀ u v : Fin n,
          Relation.ReflTransGen (fun a b => ∃ x : Fin m, endsF x = s(a, b)) u v := by
        intro u v
        simpa [eV.apply_symm_apply] using hreach_map (hconn (eV.symm u) (eV.symm v))
      have hbridge_map : ∀ (x : Fin m) {a b : V},
          Relation.ReflTransGen (fun u v => ∃ e' : E, e' ≠ eE.symm x ∧ ends e' = s(u, v)) a b →
          Relation.ReflTransGen (fun u v => ∃ x' : Fin m, x' ≠ x ∧ endsF x' = s(u, v)) (eV a) (eV b) := by
        intro x a b hab
        induction hab with
        | refl => exact Relation.ReflTransGen.refl
        | @tail c d _ hcd ih =>
            rcases hcd with ⟨e', he'_ne, he'⟩
            refine Relation.ReflTransGen.tail ih ⟨eE e', ?_, (hpairF e' c d).mpr he'⟩
            intro hEq
            apply he'_ne
            rw [← hEq, eE.symm_apply_apply]
      have hbridgeF : Bridgeless endsF := by
        intro x u v huv
        have he : ends (eE.symm x) = s(eV.symm u, eV.symm v) := by
          apply (hpairF (eE.symm x) (eV.symm u) (eV.symm v)).mp
          simpa [eE.apply_symm_apply, eV.apply_symm_apply] using huv
        simpa [eV.apply_symm_apply] using hbridge_map x (hbridge (eE.symm x) _ _ he)
      have hnot_colF : ¬ (∃ c : Fin m → Fin 3, ∀ (x₁ x₂ : Fin m) (y : Fin n),
          x₁ ≠ x₂ → y ∈ endsF x₁ → y ∈ endsF x₂ → c x₁ ≠ c x₂) := by
        rintro ⟨c, hc⟩
        apply hcol
        refine ⟨fun e => c (eE e), ?_⟩
        intro e₁ e₂ v hne hv₁ hv₂
        refine hc (eE e₁) (eE e₂) (eV v) (fun h => hne (eE.injective h)) ?_ ?_
        · rw [hmemF, eV.symm_apply_apply, eE.symm_apply_apply]; exact hv₁
        · rw [hmemF, eV.symm_apply_apply, eE.symm_apply_apply]; exact hv₂
      have heven_iff : ∀ S : Finset E,
          IsEven ends S ↔ IsEven endsF (S.image eE) := by
        intro S
        constructor
        · intro hS y
          have hcard_eq : ((S.image eE).filter (fun x : Fin m => y ∈ endsF x)).card =
              (S.filter (fun e : E => eV.symm y ∈ ends e)).card := by
            refine Finset.card_bij (fun (x : Fin m) _ => eE.symm x) ?_ ?_ ?_
            · intro x hx
              rw [Finset.mem_filter] at hx ⊢
              rcases Finset.mem_image.mp hx.1 with ⟨e, heS, rfl⟩
              rw [eE.symm_apply_apply]
              exact ⟨heS, by simpa [eE.symm_apply_apply] using (hmemF (eE e) y).mp hx.2⟩
            · intro x₁ _ x₂ _ hEq
              exact eE.symm.injective hEq
            · intro e he
              rw [Finset.mem_filter] at he
              refine ⟨eE e, Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ he.1, ?_⟩,
                eE.symm_apply_apply e⟩
              rw [hmemF, eE.symm_apply_apply]
              exact he.2
          rw [hcard_eq]
          exact hS (eV.symm y)
        · intro hS v
          have hcard_eq : (S.filter (fun e : E => v ∈ ends e)).card =
              ((S.image eE).filter (fun x : Fin m => eV v ∈ endsF x)).card := by
            refine Finset.card_bij (fun (e : E) _ => eE e) ?_ ?_ ?_
            · intro e he
              rw [Finset.mem_filter] at he ⊢
              refine ⟨Finset.mem_image_of_mem _ he.1, ?_⟩
              rw [hmemF, eV.symm_apply_apply, eE.symm_apply_apply]
              exact he.2
            · intro e₁ _ e₂ _ hEq
              exact eE.injective hEq
            · intro x hx
              rw [Finset.mem_filter] at hx
              rcases Finset.mem_image.mp hx.1 with ⟨e, heS, rfl⟩
              refine ⟨e, Finset.mem_filter.mpr ⟨heS, ?_⟩, rfl⟩
              have := (hmemF (eE e) (eV v)).mp hx.2
              simpa [eV.symm_apply_apply, eE.symm_apply_apply] using this
          rw [hcard_eq]
          exact hS (eV v)
      let CF : Finset (Fin m) := C.image eE
      have hCF_circuit : IsCircuit endsF CF := by
        refine ⟨hC.1.image eE, (heven_iff C).mp hC.2.1, ?_⟩
        intro SF hSF hSF_ne hSF_even
        let S : Finset E := SF.image eE.symm
        have hS_img : S.image eE = SF := by
          ext x
          simp only [S, Finset.mem_image]
          constructor
          · rintro ⟨e, ⟨x', hx', rfl⟩, rfl⟩
            simpa [eE.apply_symm_apply] using hx'
          · intro hx
            exact ⟨eE.symm x, ⟨x, hx, rfl⟩, eE.apply_symm_apply x⟩
        have hS_sub : S ⊆ C := by
          intro e he
          rcases Finset.mem_image.mp he with ⟨x, hx, rfl⟩
          rcases Finset.mem_image.mp (hSF hx) with ⟨e', he'C, hEq⟩
          have : eE.symm x = e' := by rw [← hEq, eE.symm_apply_apply]
          exact this ▸ he'C
        have hS_even : IsEven ends S := (heven_iff S).mpr (hS_img.symm ▸ hSF_even)
        have hS_eq : S = C := hC.2.2 S hS_sub (hSF_ne.image _) hS_even
        rw [← hS_img, hS_eq]
      have hDF_exists : ∃ DF : Fin 5 → Finset (Fin m), (∀ i, IsEven endsF (DF i)) ∧
          (∀ x, (Finset.univ.filter (fun i => x ∈ DF i)).card = 2) ∧ ∃ i, CF ⊆ DF i := by
        by_cases hle36 : n ≤ 36
        · exact hH1 n m hn6 hle36 heven_n h3n_2m endsF hloopF hcubicF hbridgeF hconnF
            hnot_colF CF hCF_circuit
        · have hn38 : 38 ≤ n := by
            rcases heven_n with ⟨k, hk⟩
            omega
          exact hH2 n m hn38 heven_n h3n_2m endsF hloopF hcubicF hbridgeF hconnF
            hnot_colF CF hCF_circuit
      rcases hDF_exists with ⟨DF, hDF_even, hDF_cov, ⟨i₀, hi₀⟩⟩
      let D : Fin 5 → Finset E := fun i => (DF i).image eE.symm
      refine ⟨D, ?_, ?_, ⟨i₀, ?_⟩⟩
      · intro i
        have himg : (D i).image eE = DF i := by
          ext x
          simp only [D, Finset.mem_image]
          constructor
          · rintro ⟨e, ⟨x', hx', rfl⟩, rfl⟩
            simpa [eE.apply_symm_apply] using hx'
          · intro hx
            exact ⟨eE.symm x, ⟨x, hx, rfl⟩, eE.apply_symm_apply x⟩
        exact (heven_iff (D i)).mpr (himg.symm ▸ hDF_even i)
      · intro e
        have hfilter_eq : Finset.univ.filter (fun i : Fin 5 => e ∈ D i) =
            Finset.univ.filter (fun i : Fin 5 => eE e ∈ DF i) := by
          ext i
          simp only [D, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          constructor
          · rintro ⟨x, hx, hEq⟩
            have : x = eE e := by rw [← hEq, eE.apply_symm_apply]
            exact this ▸ hx
          · intro hx
            exact ⟨eE e, hx, eE.symm_apply_apply e⟩
        rw [hfilter_eq]
        exact hDF_cov (eE e)
      · intro e heC
        have hx : eE e ∈ DF i₀ := hi₀ (Finset.mem_image_of_mem eE heC)
        exact Finset.mem_image.mpr ⟨eE e, hx, eE.symm_apply_apply e⟩

end OMA.R_opg_strong_5_cycle_double_cover_conjecture_R2
