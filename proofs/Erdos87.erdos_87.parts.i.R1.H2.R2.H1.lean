import OMAReductions.R_Erdos87_erdos_87_parts_i_R1_H2_R2

/-!
# A finite comparison of diagonal Ramsey numbers

Credit: @Cameron-Lyons
Erdős problem 87(i), finite estimate in @Falcury's reduction.
The proof follows the two-colour recursion proposed there. The finset
argument uses the method of @rickmanelius's ramsey_finset in
reductions/Erdos87.erdos_87.parts.i.R1.lean (Apache-2.0).
-/

namespace WeightedRamsey

open SimpleGraph Finset OMA.R_Erdos87_erdos_87_parts_i_R1

/-- A threshold for the two targets, on any finite set of vertices. -/
def forces (a b n : ℕ) : Prop :=
  ∀ {V : Type} (G : SimpleGraph V) (S : Finset V), n ≤ S.card →
    (∃ K ⊆ S, G.IsNClique a K) ∨ ∃ K ⊆ S, Gᶜ.IsNClique b K

lemma within {V : Type} {G : SimpleGraph V} {S : Finset V} {a : ℕ}
    (h : completeGraph (Fin a) ⊑ G.induce (S : Set V)) :
    ∃ K ⊆ S, G.IsNClique a K := by
  classical
  have cl := isNClique_map_copy_top h.some
  rw [Fintype.card_fin] at cl
  refine ⟨_,?_,(isNClique_induce_iff _ _ _).mp cl⟩
  intro v hv
  obtain ⟨w,_,rfl⟩ := Finset.mem_map.mp hv
  exact w.property

lemma stop {a b m : ℕ} (ha : a ≤ m) (hb : b ≤ m) :
    forces a b (diagonalRamsey m) := by
  classical
  intro V G S hs
  obtain ⟨e⟩ : Nonempty (Fin (diagonalRamsey m) ↪ ↥(S : Set V)) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hs)
  let H := G.induce (S : Set V)
  let f := SimpleGraph.Embedding.comap e H
  have A : completeGraph (Fin a) ⊑ completeGraph (Fin m) :=
    isContained_top_iff.mpr ⟨Fin.castLEEmb ha⟩
  have B : completeGraph (Fin b) ⊑ completeGraph (Fin m) :=
    isContained_top_iff.mpr ⟨Fin.castLEEmb hb⟩
  rcases Nat.sInf_mem (ramsey_nonempty (completeGraph (Fin m))) (H.comap e) with red|blue
  · exact Or.inl (within (A.trans (red.trans f.isContained)))
  · right
    apply within
    have eq : Gᶜ.induce (S : Set V) = Hᶜ := by
      ext v w
      change Gᶜ.Adj v.val w.val ↔ Hᶜ.Adj v w
      rw [compl_adj,compl_adj]
      exact and_congr (not_congr Subtype.val_inj) Iff.rfl
    rw [eq]
    exact B.trans (blue.trans f.complEquiv.isContained)

/-- The two thresholds add. Splitting the other vertices after choosing
one vertex accounts for the single vertex lost to rounding. -/
lemma join {a b u v : ℕ} (hu : 0 < u) (left : forces a (b+1) u)
    (right : forces (a+1) b v) : forces (a+1) (b+1) (u+v) := by
  classical
  intro V G S h
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
  let A := (S.erase x).filter (G.Adj x)
  let B := (S.erase x).filter (fun w => ¬G.Adj x w)
  have count : A.card + B.card = S.card-1 := by
    dsimp only [A,B]
    rw [card_filter_add_card_filter_not,card_erase_of_mem hx]
  have asub : A ⊆ S := (filter_subset _ _).trans (erase_subset _ _)
  have bsub : B ⊆ S := (filter_subset _ _).trans (erase_subset _ _)
  by_cases big : u ≤ A.card
  · rcases left G A big with ⟨K,sub,cl⟩ | ⟨K,sub,cl⟩
    · exact Or.inl ⟨insert x K, insert_subset hx (sub.trans asub),
        cl.insert fun z hz => (mem_filter.mp (sub hz)).2⟩
    · exact Or.inr ⟨K,sub.trans asub,cl⟩
  · rcases right G B (by omega) with ⟨K,sub,cl⟩ | ⟨K,sub,cl⟩
    · exact Or.inl ⟨K,sub.trans bsub,cl⟩
    · refine Or.inr ⟨insert x K,insert_subset hx (sub.trans bsub),cl.insert ?_⟩
      intro z hz
      obtain ⟨mem,na⟩ := mem_filter.mp (sub hz)
      exact (G.compl_adj _ _).mpr ⟨(mem_erase.mp mem).1.symm,na⟩

noncomputable def w (m : ℕ) (δ : ℝ) (i : ℕ) :=
  (1-δ)^(min i m) * δ^(i-m)

noncomputable def ratio (m : ℕ) (δ : ℝ) (i : ℕ) :=
  if i < m then 1-δ else δ

lemma step (m : ℕ) (δ : ℝ) (i : ℕ) : w m δ (i+1) = ratio m δ i * w m δ i := by
  by_cases hi : i < m
  · have hi' : i+1 ≤ m := hi
    rw [ratio, if_pos hi, w, w, min_eq_left hi', min_eq_left hi.le, Nat.sub_eq_zero_of_le hi',
      Nat.sub_eq_zero_of_le hi.le, pow_succ', mul_assoc]
  · have h : m ≤ i := by omega
    rw [ratio,if_neg hi,w,w,min_eq_right h,min_eq_right (show m ≤ i+1 by omega),
      show i+1-m=i-m+1 by omega,pow_succ]
    ring

lemma construct (m : ℕ) (hm : 1 ≤ m) (δ : ℝ) (hd : 0 < δ) (hh : δ ≤ 1/2) (a b : ℕ) :
    ∃ n : ℕ, 0 < n ∧ forces a b n ∧
      w m δ a * w m δ b * (n : ℝ) ≤ (diagonalRamsey m : ℝ) := by
  have mp : 0 < diagonalRamsey m := by
    have h := card_le_graphRamsey (completeGraph (Fin m))
    rw [Fintype.card_fin] at h
    exact hm.trans h
  have hd' : 0 < 1-δ := by linarith
  have pos (i : ℕ) : 0 ≤ w m δ i := by unfold w; positivity
  have one (i : ℕ) : w m δ i ≤ 1 :=
    mul_le_one₀ (pow_le_one₀ hd'.le (by linarith)) (by positivity)
      (pow_le_one₀ hd.le (by linarith))
  have base (i j : ℕ) (good : forces i j (diagonalRamsey m)) :
      ∃ n : ℕ, 0 < n ∧ forces i j n ∧
        w m δ i * w m δ j * (n : ℝ) ≤ (diagonalRamsey m : ℝ) :=
    ⟨_,mp,good, mul_le_of_le_one_left (by positivity) (mul_le_one₀ (one _) (pos _) (one _))⟩
  induction a generalizing b with
  | zero => exact base 0 b (fun _ _ _ => Or.inl ⟨∅,empty_subset _,by simp⟩)
  | succ a ia =>
    induction b with
    | zero => exact base (a+1) 0 (fun _ _ _ => Or.inr ⟨∅,empty_subset _,by simp⟩)
    | succ b ib =>
      by_cases done : a < m ∧ b < m
      · exact base _ _ (stop done.1 done.2)
      obtain ⟨u,hu,gu,bu⟩ := ia (b+1)
      obtain ⟨v,_,gv,bv⟩ := ib
      have nonneg (i : ℕ) : 0 ≤ ratio m δ i := by unfold ratio; split <;> linarith
      have sum : ratio m δ a + ratio m δ b ≤ 1 := by
        unfold ratio
        split_ifs <;> first | omega | linarith
      refine ⟨u+v,by omega,join hu gu gv,?_⟩
      calc
        _ = ratio m δ a * (w m δ a * w m δ (b+1) * (u : ℝ)) +
            ratio m δ b * (w m δ (a+1) * w m δ b * (v : ℝ)) := by
          rw [Nat.cast_add,step m δ a,step m δ b];ring
        _ ≤ ratio m δ a * diagonalRamsey m + ratio m δ b * diagonalRamsey m :=
          add_le_add (mul_le_mul_of_nonneg_left bu (nonneg _))
            (mul_le_mul_of_nonneg_left bv (nonneg _))
        _ ≤ _ := by rw [← add_mul];exact mul_le_of_le_one_left (by positivity) sum

theorem smooth (m k : ℕ) (hm : 1 ≤ m) (hk : m ≤ k) (δ : ℝ) (hd : 0 < δ) (hh : δ ≤ 1/2) :
    ((1-δ)^m * δ^(k-m))^2 * (diagonalRamsey k : ℝ) ≤ (diagonalRamsey m : ℝ) := by
  obtain ⟨n,_,good,bound⟩ := construct m hm δ hd hh k k
  have upper : diagonalRamsey k ≤ n := by
    apply Nat.sInf_le
    intro G
    rcases good G univ (by simp) with ⟨_,_,cl⟩ | ⟨_,_,cl⟩
    · exact Or.inl ((not_cliqueFree_iff_top_isContained _).mp cl.not_cliqueFree)
    · exact Or.inr ((not_cliqueFree_iff_top_isContained _).mp cl.not_cliqueFree)
  rw [← sq, w, min_eq_right hk] at bound
  exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr upper) (sq_nonneg _)).trans bound

end WeightedRamsey

theorem OMA.solution : OMA.R_Erdos87_erdos_87_parts_i_R1_H2_R2.H1 := by
  intro m k hm hk δ hd hh
  have h : 0 ≤ 1-δ := by linarith
  apply le_trans _ (WeightedRamsey.smooth m k hm hk δ hd hh)
  have cmp := pow_le_pow_of_le_one h (show 1-δ ≤ 1 by linarith) hk
  gcongr

