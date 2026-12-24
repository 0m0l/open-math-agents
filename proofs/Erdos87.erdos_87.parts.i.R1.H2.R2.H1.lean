import OMAReductions.R_Erdos87_erdos_87_parts_i_R1_H2_R2

open SimpleGraph Finset

private lemma completeGraph_mono {a b : ℕ} (h : a ≤ b) :
    completeGraph (Fin a) ⊑ completeGraph (Fin b) :=
  ⟨⟨⟨Fin.castLE h, fun {u v} huv => by
      simpa [completeGraph] using (Fin.castLE_injective h).ne huv⟩,
    Fin.castLE_injective h⟩⟩

private lemma ramsey_offdiag_nonempty (a b : ℕ) :
    {n : ℕ | ∀ C : SimpleGraph (Fin n),
      completeGraph (Fin a) ⊑ C ∨ completeGraph (Fin b) ⊑ Cᶜ}.Nonempty := by
  obtain ⟨N, hN⟩ :=
    OMA.R_Erdos87_erdos_87_parts_i_R1.ramsey_nonempty (completeGraph (Fin (max a b)))
  refine ⟨N, fun C => ?_⟩
  rcases hN C with h | h
  · exact Or.inl ((completeGraph_mono (le_max_left a b)).trans h)
  · exact Or.inr ((completeGraph_mono (le_max_right a b)).trans h)

private lemma classicalRamsey_mono {a b a' b' : ℕ} (ha : a ≤ a') (hb : b ≤ b') :
    classicalRamsey a b ≤ classicalRamsey a' b' := by
  unfold classicalRamsey graphRamsey
  apply Nat.sInf_le
  intro C
  rcases Nat.sInf_mem (ramsey_offdiag_nonempty a' b') C with h | h
  · exact Or.inl ((completeGraph_mono ha).trans h)
  · exact Or.inr ((completeGraph_mono hb).trans h)

private lemma classicalRamsey_one_left (b : ℕ) : classicalRamsey 1 b ≤ 1 := by
  unfold classicalRamsey graphRamsey
  apply Nat.sInf_le
  intro C
  left
  exact ⟨⟨⟨id, fun {u v} huv => by exfalso; exact huv (Subsingleton.elim u v)⟩,
    Function.injective_id⟩⟩

private lemma classicalRamsey_one_right (a : ℕ) : classicalRamsey a 1 ≤ 1 := by
  unfold classicalRamsey graphRamsey
  apply Nat.sInf_le
  intro C
  right
  exact ⟨⟨⟨id, fun {u v} huv => by exfalso; exact huv (Subsingleton.elim u v)⟩,
    Function.injective_id⟩⟩

private lemma pos_of_classicalRamsey {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    1 ≤ classicalRamsey a b := by
  unfold classicalRamsey graphRamsey
  refine le_csInf (ramsey_offdiag_nonempty a b) (fun n hn => ?_)
  by_contra h0
  have hn0 : n = 0 := by omega
  subst hn0
  rcases hn ⊥ with h | h
  · obtain ⟨f⟩ := h
    exact Fin.elim0 (f ⟨0, by omega⟩)
  · obtain ⟨f⟩ := h
    exact Fin.elim0 (f ⟨0, by omega⟩)

private lemma extend_clique {N a : ℕ} {C : SimpleGraph (Fin N)}
    {v0 : Fin N} {S : Finset (Fin N)}
    (hv0 : v0 ∉ S) (hadj : ∀ w ∈ S, C.Adj v0 w)
    {ι : Fin a → Fin N} (hι_inj : Function.Injective ι)
    (hι_mem : ∀ i, ι i ∈ S)
    (hι_adj : ∀ i j, i ≠ j → C.Adj (ι i) (ι j)) :
    completeGraph (Fin (a + 1)) ⊑ C := by
  let g : Fin (a + 1) → Fin N := Fin.snoc ι v0
  have hginj : Function.Injective g := by
    intro i j
    refine Fin.lastCases ?_ (fun i' => ?_) i
    · refine Fin.lastCases (fun _ => rfl) (fun j' hij => ?_) j
      simp only [g, Fin.snoc_last, Fin.snoc_castSucc] at hij
      exact (hv0 (hij ▸ hι_mem j')).elim
    · refine Fin.lastCases (fun hij => ?_) (fun j' hij => ?_) j
      · simp only [g, Fin.snoc_last, Fin.snoc_castSucc] at hij
        exact (hv0 (hij.symm ▸ hι_mem i')).elim
      · simp only [g, Fin.snoc_castSucc] at hij
        exact congrArg Fin.castSucc (hι_inj hij)
  refine ⟨⟨⟨g, fun {i j} hij => ?_⟩, hginj⟩⟩
  have hne : i ≠ j := by simpa [completeGraph] using hij
  revert hne
  refine Fin.lastCases ?_ (fun i' => ?_) i
  · refine Fin.lastCases (fun h => (h rfl).elim) (fun j' _ => ?_) j
    simp only [g, Fin.snoc_last, Fin.snoc_castSucc]
    exact hadj (ι j') (hι_mem j')
  · refine Fin.lastCases (fun _ => ?_) (fun j' h => ?_) j
    · simp only [g, Fin.snoc_last, Fin.snoc_castSucc]
      exact (hadj (ι i') (hι_mem i')).symm
    · simp only [g, Fin.snoc_castSucc]
      exact hι_adj i' j' (fun heq => h (congrArg Fin.castSucc heq))

private lemma classicalRamsey_add_le {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    classicalRamsey (a + 1) (b + 1) ≤ classicalRamsey a (b + 1) + classicalRamsey (a + 1) b := by
  classical
  set n1 := classicalRamsey a (b + 1)
  set n2 := classicalRamsey (a + 1) b
  have hn1 : 1 ≤ n1 := pos_of_classicalRamsey ha (by omega)
  have hn2 : 1 ≤ n2 := pos_of_classicalRamsey (by omega) hb
  unfold classicalRamsey graphRamsey
  apply Nat.sInf_le
  set N := n1 + n2
  intro C
  let v0 : Fin N := ⟨0, by omega⟩
  let S1 : Finset (Fin N) := (Finset.univ.erase v0).filter (fun w => C.Adj v0 w)
  let S2 : Finset (Fin N) := (Finset.univ.erase v0).filter (fun w => ¬ C.Adj v0 w)
  have hsum : S1.card + S2.card = N - 1 := by
    have h := Finset.sum_filter_add_sum_filter_not (s := Finset.univ.erase v0)
      (p := fun w => C.Adj v0 w) (f := fun _ => (1 : ℕ))
    simp only [Finset.sum_const, smul_eq_mul, mul_one,
      Finset.card_erase_of_mem (Finset.mem_univ v0), Finset.card_univ, Fintype.card_fin] at h
    exact h
  have hsplit : n1 ≤ S1.card ∨ n2 ≤ S2.card := by omega
  rcases hsplit with h1 | h2
  · let e := S1.equivFin.symm
    let emb : Fin n1 → Fin N := fun i => (e (Fin.castLE h1 i)).1
    have hemb_inj : Function.Injective emb := by
      intro i j hij
      apply Fin.castLE_injective h1
      apply e.injective
      exact Subtype.ext hij
    have hemb_mem : ∀ i, emb i ∈ S1 := fun i => (e (Fin.castLE h1 i)).2
    let C' : SimpleGraph (Fin n1) := SimpleGraph.comap emb C
    rcases Nat.sInf_mem (ramsey_offdiag_nonempty a (b + 1)) C' with h | h
    · obtain ⟨f⟩ := h
      left
      refine extend_clique (C := C) (v0 := v0) (S := S1)
        (hv0 := fun hv => (Finset.mem_erase.mp (Finset.mem_filter.mp hv).1).1 rfl)
        (hadj := fun w hw => (Finset.mem_filter.mp hw).2)
        (ι := emb ∘ f.toHom)
        (hι_inj := hemb_inj.comp f.injective)
        (hι_mem := fun i => hemb_mem (f.toHom i))
        (hι_adj := fun i j hij => f.toHom.map_rel' (by simpa [completeGraph] using hij))
    · obtain ⟨g⟩ := h
      right
      refine ⟨⟨⟨emb ∘ g.toHom, fun {i j} hij => ?_⟩, hemb_inj.comp g.injective⟩⟩
      have hcg := g.toHom.map_rel' hij
      exact ⟨hemb_inj.ne hcg.1, hcg.2⟩
  · let e := S2.equivFin.symm
    let emb : Fin n2 → Fin N := fun i => (e (Fin.castLE h2 i)).1
    have hemb_inj : Function.Injective emb := by
      intro i j hij
      apply Fin.castLE_injective h2
      apply e.injective
      exact Subtype.ext hij
    have hemb_mem : ∀ i, emb i ∈ S2 := fun i => (e (Fin.castLE h2 i)).2
    let C' : SimpleGraph (Fin n2) := SimpleGraph.comap emb C
    rcases Nat.sInf_mem (ramsey_offdiag_nonempty (a + 1) b) C' with h | h
    · obtain ⟨f⟩ := h
      left
      exact ⟨⟨⟨emb ∘ f.toHom, fun {i j} hij => f.toHom.map_rel' hij⟩, hemb_inj.comp f.injective⟩⟩
    · obtain ⟨g⟩ := h
      right
      refine extend_clique (C := Cᶜ) (v0 := v0) (S := S2)
        (hv0 := fun hv => (Finset.mem_erase.mp (Finset.mem_filter.mp hv).1).1 rfl)
        (hadj := fun w hw => by
          rw [SimpleGraph.compl_adj]
          exact ⟨(Finset.mem_erase.mp (Finset.mem_filter.mp hw).1).1.symm,
            (Finset.mem_filter.mp hw).2⟩)
        (ι := emb ∘ g.toHom)
        (hι_inj := hemb_inj.comp g.injective)
        (hι_mem := fun i => hemb_mem (g.toHom i))
        (hι_adj := fun i j hij => by
          have hcg := g.toHom.map_rel' (by simpa [completeGraph] using hij)
          exact ⟨hemb_inj.ne hcg.1, hcg.2⟩)

private lemma smoothness_aux (m : ℕ) (hm : 1 ≤ m) (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    ∀ s a b : ℕ, a + b = s → 1 ≤ a → 1 ≤ b →
      (1 - δ) ^ (a + b) * δ ^ ((a - m) + (b - m)) * (classicalRamsey a b : ℝ) ≤
        (diagonalRamsey m : ℝ) := by
  have h1δ_pos : 0 < 1 - δ := by linarith
  have h1δ_le : 1 - δ ≤ 1 := by linarith
  have hδ_le : δ ≤ 1 := by linarith
  have hRm_ge1 : (1 : ℝ) ≤ (diagonalRamsey m : ℝ) := by
    have h1 := OMA.R_Erdos87_erdos_87_parts_i_R1.card_le_graphRamsey (completeGraph (Fin m))
    simp only [Fintype.card_fin] at h1
    change m ≤ diagonalRamsey m at h1
    exact_mod_cast (le_trans hm h1)
  intro s
  induction s using Nat.strong_induction_on with
  | h s ih =>
    intro a b hab ha hb
    have hphi_le1 : (1 - δ) ^ (a + b) * δ ^ ((a - m) + (b - m)) ≤ 1 := by
      have h1 : (1 - δ) ^ (a + b) ≤ 1 := pow_le_one₀ h1δ_pos.le h1δ_le
      have h2 : δ ^ ((a - m) + (b - m)) ≤ 1 := pow_le_one₀ hδ0.le hδ_le
      have h2nn : 0 ≤ δ ^ ((a - m) + (b - m)) := pow_nonneg hδ0.le _
      nlinarith
    by_cases hbase : a ≤ m ∧ b ≤ m
    · have hmono : (classicalRamsey a b : ℝ) ≤ (diagonalRamsey m : ℝ) := by
        exact_mod_cast classicalRamsey_mono hbase.1 hbase.2
      have hRnn : (0 : ℝ) ≤ (classicalRamsey a b : ℝ) := Nat.cast_nonneg _
      nlinarith
    · by_cases ha1 : a = 1
      · subst ha1
        have hle1 : (classicalRamsey 1 b : ℝ) ≤ 1 := by exact_mod_cast classicalRamsey_one_left b
        have hRnn : (0 : ℝ) ≤ (classicalRamsey 1 b : ℝ) := Nat.cast_nonneg _
        nlinarith
      · by_cases hb1 : b = 1
        · subst hb1
          have hle1 : (classicalRamsey a 1 : ℝ) ≤ 1 := by exact_mod_cast classicalRamsey_one_right a
          have hRnn : (0 : ℝ) ≤ (classicalRamsey a 1 : ℝ) := Nat.cast_nonneg _
          nlinarith
        · obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
          obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
          have ha' : 1 ≤ a' := by omega
          have hb' : 1 ≤ b' := by omega
          have hadd : (classicalRamsey (a' + 1) (b' + 1) : ℝ) ≤
              (classicalRamsey a' (b' + 1) : ℝ) + (classicalRamsey (a' + 1) b' : ℝ) := by
            exact_mod_cast classicalRamsey_add_le ha' hb'
          have ih1 := ih (a' + (b' + 1)) (by omega) a' (b' + 1) rfl ha' (by omega)
          have ih2 := ih ((a' + 1) + b') (by omega) (a' + 1) b' rfl (by omega) hb'
          have hR1nn : (0 : ℝ) ≤ (classicalRamsey a' (b' + 1) : ℝ) := Nat.cast_nonneg _
          have hR2nn : (0 : ℝ) ≤ (classicalRamsey (a' + 1) b' : ℝ) := Nat.cast_nonneg _
          have hphi_nn : 0 ≤ (1 - δ) ^ (a' + 1 + (b' + 1)) *
              δ ^ ((a' + 1 - m) + (b' + 1 - m)) := by positivity
          have hstep_le : ∀ (p1 p2 : ℝ), 0 ≤ p1 → 0 ≤ p2 →
              (1 - δ) ^ (a' + 1 + (b' + 1)) * δ ^ ((a' + 1 - m) + (b' + 1 - m)) ≤
                p1 * ((1 - δ) ^ (a' + (b' + 1)) * δ ^ ((a' - m) + (b' + 1 - m))) →
              (1 - δ) ^ (a' + 1 + (b' + 1)) * δ ^ ((a' + 1 - m) + (b' + 1 - m)) ≤
                p2 * ((1 - δ) ^ ((a' + 1) + b') * δ ^ ((a' + 1 - m) + (b' - m))) →
              p1 + p2 = 1 →
              (1 - δ) ^ (a' + 1 + (b' + 1)) * δ ^ ((a' + 1 - m) + (b' + 1 - m)) *
                (classicalRamsey (a' + 1) (b' + 1) : ℝ) ≤ (diagonalRamsey m : ℝ) := by
            intro p1 p2 hp1 hp2 hle1 hle2 hsum
            calc
              (1 - δ) ^ (a' + 1 + (b' + 1)) * δ ^ ((a' + 1 - m) + (b' + 1 - m)) *
                  (classicalRamsey (a' + 1) (b' + 1) : ℝ)
                  ≤ (1 - δ) ^ (a' + 1 + (b' + 1)) * δ ^ ((a' + 1 - m) + (b' + 1 - m)) *
                    ((classicalRamsey a' (b' + 1) : ℝ) + (classicalRamsey (a' + 1) b' : ℝ)) := by
                    nlinarith
              _ = (1 - δ) ^ (a' + 1 + (b' + 1)) * δ ^ ((a' + 1 - m) + (b' + 1 - m)) *
                    (classicalRamsey a' (b' + 1) : ℝ) +
                  (1 - δ) ^ (a' + 1 + (b' + 1)) * δ ^ ((a' + 1 - m) + (b' + 1 - m)) *
                    (classicalRamsey (a' + 1) b' : ℝ) := by ring
              _ ≤ p1 * ((1 - δ) ^ (a' + (b' + 1)) * δ ^ ((a' - m) + (b' + 1 - m)) *
                    (classicalRamsey a' (b' + 1) : ℝ)) +
                  p2 * ((1 - δ) ^ ((a' + 1) + b') * δ ^ ((a' + 1 - m) + (b' - m)) *
                    (classicalRamsey (a' + 1) b' : ℝ)) := by nlinarith
              _ ≤ p1 * (diagonalRamsey m : ℝ) + p2 * (diagonalRamsey m : ℝ) := by nlinarith
              _ = (diagonalRamsey m : ℝ) := by linear_combination (diagonalRamsey m : ℝ) * hsum
          have hgt : m < a' + 1 ∨ m < b' + 1 := by omega
          rcases hgt with ha_gt | hb_gt
          · apply hstep_le δ (1 - δ) hδ0.le h1δ_pos.le
            · have he1 : a' + 1 + (b' + 1) = (a' + (b' + 1)) + 1 := by omega
              have he2 : (a' + 1 - m) + (b' + 1 - m) = ((a' - m) + (b' + 1 - m)) + 1 := by omega
              rw [he1, he2, pow_succ, pow_succ]
              have hnn : 0 ≤ δ * ((1 - δ) ^ (a' + (b' + 1)) * δ ^ ((a' - m) + (b' + 1 - m))) := by
                positivity
              nlinarith
            · have he1 : a' + 1 + (b' + 1) = ((a' + 1) + b') + 1 := by omega
              have he2 : (a' + 1 - m) + (b' - m) ≤ (a' + 1 - m) + (b' + 1 - m) := by omega
              have hdp : δ ^ ((a' + 1 - m) + (b' + 1 - m)) ≤ δ ^ ((a' + 1 - m) + (b' - m)) :=
                pow_le_pow_of_le_one hδ0.le hδ_le he2
              rw [he1, pow_succ]
              have hnn : 0 ≤ (1 - δ) ^ ((a' + 1) + b') * (1 - δ) := by positivity
              nlinarith
            · ring
          · apply hstep_le (1 - δ) δ h1δ_pos.le hδ0.le
            · have he1 : a' + 1 + (b' + 1) = (a' + (b' + 1)) + 1 := by omega
              have he2 : (a' - m) + (b' + 1 - m) ≤ (a' + 1 - m) + (b' + 1 - m) := by omega
              have hdp : δ ^ ((a' + 1 - m) + (b' + 1 - m)) ≤ δ ^ ((a' - m) + (b' + 1 - m)) :=
                pow_le_pow_of_le_one hδ0.le hδ_le he2
              rw [he1, pow_succ]
              have hnn : 0 ≤ (1 - δ) ^ (a' + (b' + 1)) * (1 - δ) := by positivity
              nlinarith
            · have he1 : a' + 1 + (b' + 1) = ((a' + 1) + b') + 1 := by omega
              have he2 : (a' + 1 - m) + (b' + 1 - m) = ((a' + 1 - m) + (b' - m)) + 1 := by omega
              rw [he1, he2, pow_succ, pow_succ]
              have hnn : 0 ≤ δ * ((1 - δ) ^ ((a' + 1) + b') * δ ^ ((a' + 1 - m) + (b' - m))) := by
                positivity
              nlinarith
            · ring

theorem OMA.solution : OMA.R_Erdos87_erdos_87_parts_i_R1_H2_R2.H1 := by
  intro m k hm hmk δ hδ0 hδ1
  have h := smoothness_aux m hm δ hδ0 hδ1 (k + k) k k rfl (by omega) (by omega)
  have hpow : ((1 - δ) ^ k * δ ^ (k - m)) ^ 2 =
      (1 - δ) ^ (k + k) * δ ^ ((k - m) + (k - m)) := by
    rw [mul_pow, ← pow_mul, ← pow_mul, mul_two, mul_two]
  rw [hpow]
  exact h
