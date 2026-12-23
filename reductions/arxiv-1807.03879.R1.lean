import OMAStatements.S_arxiv_1807_03879

namespace OMA.R_arxiv_1807_03879_R1

open Filter Topology

def H1 : Prop :=
  ∃ k : ℕ, 2 ≤ k ∧ ∃ m : ℕ, ∀ j : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    1 - 1 / ((j + 1 : ℕ) : ℝ) ≤
      (Nat.card {x : Fin k → alternatingGroup (Fin n) //
        ∀ Y : Finset (alternatingGroup (Fin n)), Y.card ≤ n →
          (1 / ((m + 1 : ℕ) : ℝ)) * (Y.card : ℝ) ≤
            (OMA.S_arxiv_1807_03879.edgesOut
              (OMA.S_arxiv_1807_03879.symmGens x) Y : ℝ)} : ℝ) /
        (Fintype.card (alternatingGroup (Fin n)) : ℝ) ^ k

def H2 : Prop :=
  ∃ k : ℕ, 2 ≤ k ∧ ∃ m : ℕ, ∀ j : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    1 - 1 / ((j + 1 : ℕ) : ℝ) ≤
      (Nat.card {x : Fin k → alternatingGroup (Fin n) //
        ∀ Y : Finset (alternatingGroup (Fin n)),
          n < Y.card → 2 * Y.card ≤ Fintype.card (alternatingGroup (Fin n)) →
          (1 / ((m + 1 : ℕ) : ℝ)) * (Y.card : ℝ) ≤
            (OMA.S_arxiv_1807_03879.edgesOut
              (OMA.S_arxiv_1807_03879.symmGens x) Y : ℝ)} : ℝ) /
        (Fintype.card (alternatingGroup (Fin n)) : ℝ) ^ k

section Helpers

private theorem edgesOut_mono {G : Type*} [Group G] [DecidableEq G]
    {S1 S2 : Finset G} (hsub : S1 ⊆ S2) (Y : Finset G) :
    OMA.S_arxiv_1807_03879.edgesOut S1 Y ≤ OMA.S_arxiv_1807_03879.edgesOut S2 Y := by
  unfold OMA.S_arxiv_1807_03879.edgesOut
  apply Finset.card_le_card
  intro p hp
  simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
  exact ⟨⟨hp.1.1, hsub hp.1.2⟩, hp.2⟩

private theorem symmGens_castLE_subset {G : Type*} [Group G] [DecidableEq G]
    {k1 k : ℕ} (hk : k1 ≤ k) (x : Fin k → G) :
    OMA.S_arxiv_1807_03879.symmGens (fun i : Fin k1 => x (Fin.castLE hk i)) ⊆
      OMA.S_arxiv_1807_03879.symmGens x := by
  intro g hg
  simp only [OMA.S_arxiv_1807_03879.symmGens, Finset.mem_union, Finset.mem_image,
    Finset.mem_univ, true_and] at hg ⊢
  rcases hg with ⟨i, hi⟩ | ⟨i, hi⟩
  · exact Or.inl ⟨Fin.castLE hk i, hi⟩
  · exact Or.inr ⟨Fin.castLE hk i, hi⟩

private theorem card_monotone_k {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {k1 k : ℕ} (hk : k1 ≤ k)
    (P : Finset G → Prop)
    (hmono : ∀ {S1 S2 : Finset G}, S1 ⊆ S2 → P S1 → P S2) :
    Nat.card {x : Fin k1 → G // P (OMA.S_arxiv_1807_03879.symmGens x)} *
      Fintype.card G ^ (k - k1) ≤
    Nat.card {x : Fin k → G // P (OMA.S_arxiv_1807_03879.symmGens x)} := by
  classical
  have hsum : k1 + (k - k1) = k := Nat.add_sub_of_le hk
  let e : (Fin k1 → G) × (Fin (k - k1) → G) ≃ (Fin k → G) :=
    { toFun := fun p i =>
        match finSumFinEquiv.symm (Fin.cast hsum.symm i) with
        | Sum.inl a => p.1 a
        | Sum.inr b => p.2 b
      invFun := fun x =>
        (fun a => x (Fin.cast hsum (finSumFinEquiv (Sum.inl a))),
         fun b => x (Fin.cast hsum (finSumFinEquiv (Sum.inr b))))
      left_inv := by
        intro p
        ext a <;> simp [finSumFinEquiv]
      right_inv := by
        intro x
        funext i
        cases h : finSumFinEquiv.symm (Fin.cast hsum.symm i) with
        | inl a =>
          have hi : i = Fin.cast hsum (finSumFinEquiv (Sum.inl a)) := by
            apply Fin.ext
            have := congrArg finSumFinEquiv h
            simp only [Equiv.apply_symm_apply] at this
            simpa using congrArg Fin.val this
          simp [hi]
        | inr b =>
          have hi : i = Fin.cast hsum (finSumFinEquiv (Sum.inr b)) := by
            apply Fin.ext
            have := congrArg finSumFinEquiv h
            simp only [Equiv.apply_symm_apply] at this
            simpa using congrArg Fin.val this
          simp [hi] }
  let f : {x : Fin k1 → G // P (OMA.S_arxiv_1807_03879.symmGens x)} × (Fin (k - k1) → G) →
      {x : Fin k → G // P (OMA.S_arxiv_1807_03879.symmGens x)} := fun p =>
    ⟨e (p.1.val, p.2), by
      apply hmono (S1 := OMA.S_arxiv_1807_03879.symmGens p.1.val)
      · intro g hg
        simp only [OMA.S_arxiv_1807_03879.symmGens, Finset.mem_union, Finset.mem_image,
          Finset.mem_univ, true_and] at hg ⊢
        rcases hg with ⟨a, ha⟩ | ⟨a, ha⟩
        · refine Or.inl ⟨Fin.cast hsum (finSumFinEquiv (Sum.inl a)), ?_⟩
          simpa [e] using ha
        · refine Or.inr ⟨Fin.cast hsum (finSumFinEquiv (Sum.inl a)), ?_⟩
          simpa [e] using ha
      · exact p.1.property⟩
  have hf_inj : Function.Injective f := by
    intro p q hpq
    have he : e (p.1.val, p.2) = e (q.1.val, q.2) := congrArg Subtype.val hpq
    have hp : (p.1.val, p.2) = (q.1.val, q.2) := e.injective he
    cases p; cases q
    simp only [Prod.mk.injEq] at hp
    rcases hp with ⟨h1, h2⟩
    exact Prod.ext (Subtype.ext h1) h2
  have hle :
      Nat.card ({x : Fin k1 → G // P (OMA.S_arxiv_1807_03879.symmGens x)} ×
        (Fin (k - k1) → G)) ≤
      Nat.card {x : Fin k → G // P (OMA.S_arxiv_1807_03879.symmGens x)} :=
    Nat.card_le_card_of_injective f hf_inj
  have hprod :
      Nat.card ({x : Fin k1 → G // P (OMA.S_arxiv_1807_03879.symmGens x)} ×
        (Fin (k - k1) → G)) =
      Nat.card {x : Fin k1 → G // P (OMA.S_arxiv_1807_03879.symmGens x)} *
        Fintype.card G ^ (k - k1) := by
    rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Fin (k - k1) → G), Fintype.card_fun,
      Fintype.card_fin]
  rwa [hprod] at hle

private theorem prob_mono_k {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {k1 k : ℕ} (hk : k1 ≤ k)
    (P : Finset G → Prop)
    (hmono : ∀ {S1 S2 : Finset G}, S1 ⊆ S2 → P S1 → P S2) :
    (Nat.card {x : Fin k1 → G // P (OMA.S_arxiv_1807_03879.symmGens x)} : ℝ) /
      (Fintype.card G : ℝ) ^ k1 ≤
    (Nat.card {x : Fin k → G // P (OMA.S_arxiv_1807_03879.symmGens x)} : ℝ) /
      (Fintype.card G : ℝ) ^ k := by
  have hcard_pos : (0 : ℝ) < (Fintype.card G : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := G)
  have hmul := card_monotone_k hk P hmono
  have hmulR :
      (Nat.card {x : Fin k1 → G // P (OMA.S_arxiv_1807_03879.symmGens x)} : ℝ) *
        (Fintype.card G : ℝ) ^ (k - k1) ≤
      (Nat.card {x : Fin k → G // P (OMA.S_arxiv_1807_03879.symmGens x)} : ℝ) := by
    exact_mod_cast hmul
  have hpow : (Fintype.card G : ℝ) ^ k1 * (Fintype.card G : ℝ) ^ (k - k1) =
      (Fintype.card G : ℝ) ^ k := by
    rw [← pow_add, Nat.add_sub_of_le hk]
  rw [div_le_div_iff₀ (pow_pos hcard_pos k1) (pow_pos hcard_pos k)]
  calc (Nat.card {x : Fin k1 → G // P (OMA.S_arxiv_1807_03879.symmGens x)} : ℝ) *
        (Fintype.card G : ℝ) ^ k
      = (Nat.card {x : Fin k1 → G // P (OMA.S_arxiv_1807_03879.symmGens x)} : ℝ) *
        (Fintype.card G : ℝ) ^ (k - k1) * (Fintype.card G : ℝ) ^ k1 := by
        rw [← hpow]; ring
    _ ≤ (Nat.card {x : Fin k → G // P (OMA.S_arxiv_1807_03879.symmGens x)} : ℝ) *
        (Fintype.card G : ℝ) ^ k1 := by
        exact mul_le_mul_of_nonneg_right hmulR (pow_pos hcard_pos k1).le

private theorem prob_mono_pred {α : Type*} [Fintype α]
    {P Q : α → Prop} (himp : ∀ a, P a → Q a) :
    Nat.card {a : α // P a} ≤ Nat.card {a : α // Q a} := by
  apply Nat.card_le_card_of_injective (fun x => ⟨x.val, himp x.val x.property⟩)
  intro x y hxy
  cases x; cases y
  simpa using hxy

private theorem expandingProbability_le_one (n k : ℕ) (ε : ℝ) :
    OMA.S_arxiv_1807_03879.expandingProbability n k ε ≤ 1 := by
  unfold OMA.S_arxiv_1807_03879.expandingProbability
  have hpos : (0 : ℝ) < (Fintype.card (alternatingGroup (Fin n)) : ℝ) ^ k :=
    pow_pos (by exact_mod_cast Fintype.card_pos (α := alternatingGroup (Fin n))) k
  rw [div_le_one hpos]
  have hcard :
      Nat.card {x : Fin k → alternatingGroup (Fin n) //
        OMA.S_arxiv_1807_03879.IsExpanding ε (OMA.S_arxiv_1807_03879.symmGens x)} ≤
      Fintype.card (Fin k → alternatingGroup (Fin n)) := by
    classical
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_subtype_le _
  have hfun : Fintype.card (Fin k → alternatingGroup (Fin n)) =
      Fintype.card (alternatingGroup (Fin n)) ^ k := by
    simp
  rw [hfun] at hcard
  exact_mod_cast hcard

private theorem union_bound_card {α : Type*} [Fintype α] (P1 P2 : α → Prop) :
    Nat.card {a : α // P1 a} + Nat.card {a : α // P2 a} ≤
      Nat.card {a : α // P1 a ∧ P2 a} + Fintype.card α := by
  classical
  let A : Finset α := Finset.univ.filter P1
  let B : Finset α := Finset.univ.filter P2
  have hAB : (A ∩ B).card + (A ∪ B).card = A.card + B.card :=
    Finset.card_inter_add_card_union A B
  have hU : (A ∪ B).card ≤ Fintype.card α :=
    Finset.card_le_univ (A ∪ B)
  have hA : Nat.card {a : α // P1 a} = A.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hB : Nat.card {a : α // P2 a} = B.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hI : Nat.card {a : α // P1 a ∧ P2 a} = (A ∩ B).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1
    ext a
    simp [A, B]
  rw [hA, hB, hI]
  omega

end Helpers

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_1807_03879.main := by
  intro h1 h2
  rcases h1 with ⟨k1, hk1, m1, hbound1⟩
  rcases h2 with ⟨k2, hk2, m2, hbound2⟩
  let k : ℕ := max k1 k2
  let m : ℕ := max m1 m2
  let ε : ℝ := 1 / ((m + 1 : ℕ) : ℝ)
  have hk : 2 ≤ k := le_trans hk1 (le_max_left k1 k2)
  have hε : 0 < ε := by positivity
  refine ⟨k, hk, ε, hε, ?_⟩
  rw [Metric.tendsto_atTop]
  intro δ hδ
  obtain ⟨j, hj⟩ := exists_nat_gt (1 / δ)
  let j' : ℕ := 2 * j + 1
  rcases hbound1 j' with ⟨N1, hN1⟩
  rcases hbound2 j' with ⟨N2, hN2⟩
  refine ⟨max N1 N2, fun n hn => ?_⟩
  have hn1 : N1 ≤ n := le_trans (le_max_left N1 N2) hn
  have hn2 : N2 ≤ n := le_trans (le_max_right N1 N2) hn
  have hdenom_pos : (0 : ℝ) < (Fintype.card (alternatingGroup (Fin n)) : ℝ) ^ k :=
    pow_pos (by exact_mod_cast Fintype.card_pos (α := alternatingGroup (Fin n))) k
  let P1 : (Fin k → alternatingGroup (Fin n)) → Prop := fun x =>
    ∀ Y : Finset (alternatingGroup (Fin n)), Y.card ≤ n →
      ε * (Y.card : ℝ) ≤
        (OMA.S_arxiv_1807_03879.edgesOut (OMA.S_arxiv_1807_03879.symmGens x) Y : ℝ)
  let P2 : (Fin k → alternatingGroup (Fin n)) → Prop := fun x =>
    ∀ Y : Finset (alternatingGroup (Fin n)),
      n < Y.card → 2 * Y.card ≤ Fintype.card (alternatingGroup (Fin n)) →
      ε * (Y.card : ℝ) ≤
        (OMA.S_arxiv_1807_03879.edgesOut (OMA.S_arxiv_1807_03879.symmGens x) Y : ℝ)
  have hε1 : ε ≤ 1 / ((m1 + 1 : ℕ) : ℝ) := by
    apply one_div_le_one_div_of_le (by positivity)
    exact_mod_cast Nat.add_le_add_right (le_max_left m1 m2) 1
  have hε2 : ε ≤ 1 / ((m2 + 1 : ℕ) : ℝ) := by
    apply one_div_le_one_div_of_le (by positivity)
    exact_mod_cast Nat.add_le_add_right (le_max_right m1 m2) 1
  have hP1 : 1 - 1 / ((j' + 1 : ℕ) : ℝ) ≤
      (Nat.card {x : Fin k → alternatingGroup (Fin n) // P1 x} : ℝ) /
        (Fintype.card (alternatingGroup (Fin n)) : ℝ) ^ k := by
    have hstep1 := hN1 n hn1
    have hstep2 :
        (Nat.card {x : Fin k1 → alternatingGroup (Fin n) //
          ∀ Y : Finset (alternatingGroup (Fin n)), Y.card ≤ n →
            (1 / ((m1 + 1 : ℕ) : ℝ)) * (Y.card : ℝ) ≤
              (OMA.S_arxiv_1807_03879.edgesOut
                (OMA.S_arxiv_1807_03879.symmGens x) Y : ℝ)} : ℝ) /
          (Fintype.card (alternatingGroup (Fin n)) : ℝ) ^ k1 ≤
        (Nat.card {x : Fin k → alternatingGroup (Fin n) //
          ∀ Y : Finset (alternatingGroup (Fin n)), Y.card ≤ n →
            (1 / ((m1 + 1 : ℕ) : ℝ)) * (Y.card : ℝ) ≤
              (OMA.S_arxiv_1807_03879.edgesOut
                (OMA.S_arxiv_1807_03879.symmGens x) Y : ℝ)} : ℝ) /
          (Fintype.card (alternatingGroup (Fin n)) : ℝ) ^ k :=
      prob_mono_k (le_max_left k1 k2)
        (fun S => ∀ Y : Finset (alternatingGroup (Fin n)), Y.card ≤ n →
          (1 / ((m1 + 1 : ℕ) : ℝ)) * (Y.card : ℝ) ≤
            (OMA.S_arxiv_1807_03879.edgesOut S Y : ℝ))
        (fun hsub h Y hY => le_trans (h Y hY) (by exact_mod_cast edgesOut_mono hsub Y))
    have hstep3 :
        (Nat.card {x : Fin k → alternatingGroup (Fin n) //
          ∀ Y : Finset (alternatingGroup (Fin n)), Y.card ≤ n →
            (1 / ((m1 + 1 : ℕ) : ℝ)) * (Y.card : ℝ) ≤
              (OMA.S_arxiv_1807_03879.edgesOut
                (OMA.S_arxiv_1807_03879.symmGens x) Y : ℝ)} : ℝ) /
          (Fintype.card (alternatingGroup (Fin n)) : ℝ) ^ k ≤
        (Nat.card {x : Fin k → alternatingGroup (Fin n) // P1 x} : ℝ) /
          (Fintype.card (alternatingGroup (Fin n)) : ℝ) ^ k := by
      apply div_le_div_of_nonneg_right _ hdenom_pos.le
      exact_mod_cast prob_mono_pred
        (P := fun x : Fin k → alternatingGroup (Fin n) =>
          ∀ Y : Finset (alternatingGroup (Fin n)), Y.card ≤ n →
            (1 / ((m1 + 1 : ℕ) : ℝ)) * (Y.card : ℝ) ≤
              (OMA.S_arxiv_1807_03879.edgesOut
                (OMA.S_arxiv_1807_03879.symmGens x) Y : ℝ))
        (Q := P1)
        (fun x hx Y hY =>
          le_trans (mul_le_mul_of_nonneg_right hε1 (Nat.cast_nonneg _)) (hx Y hY))
    exact le_trans hstep1 (le_trans hstep2 hstep3)
  have hP2 : 1 - 1 / ((j' + 1 : ℕ) : ℝ) ≤
      (Nat.card {x : Fin k → alternatingGroup (Fin n) // P2 x} : ℝ) /
        (Fintype.card (alternatingGroup (Fin n)) : ℝ) ^ k := by
    have hstep1 := hN2 n hn2
    have hstep2 :
        (Nat.card {x : Fin k2 → alternatingGroup (Fin n) //
          ∀ Y : Finset (alternatingGroup (Fin n)),
            n < Y.card → 2 * Y.card ≤ Fintype.card (alternatingGroup (Fin n)) →
            (1 / ((m2 + 1 : ℕ) : ℝ)) * (Y.card : ℝ) ≤
              (OMA.S_arxiv_1807_03879.edgesOut
                (OMA.S_arxiv_1807_03879.symmGens x) Y : ℝ)} : ℝ) /
          (Fintype.card (alternatingGroup (Fin n)) : ℝ) ^ k2 ≤
        (Nat.card {x : Fin k → alternatingGroup (Fin n) //
          ∀ Y : Finset (alternatingGroup (Fin n)),
            n < Y.card → 2 * Y.card ≤ Fintype.card (alternatingGroup (Fin n)) →
            (1 / ((m2 + 1 : ℕ) : ℝ)) * (Y.card : ℝ) ≤
              (OMA.S_arxiv_1807_03879.edgesOut
                (OMA.S_arxiv_1807_03879.symmGens x) Y : ℝ)} : ℝ) /
          (Fintype.card (alternatingGroup (Fin n)) : ℝ) ^ k :=
      prob_mono_k (le_max_right k1 k2)
        (fun S => ∀ Y : Finset (alternatingGroup (Fin n)),
          n < Y.card → 2 * Y.card ≤ Fintype.card (alternatingGroup (Fin n)) →
          (1 / ((m2 + 1 : ℕ) : ℝ)) * (Y.card : ℝ) ≤
            (OMA.S_arxiv_1807_03879.edgesOut S Y : ℝ))
        (fun hsub h Y hY1 hY2 =>
          le_trans (h Y hY1 hY2) (by exact_mod_cast edgesOut_mono hsub Y))
    have hstep3 :
        (Nat.card {x : Fin k → alternatingGroup (Fin n) //
          ∀ Y : Finset (alternatingGroup (Fin n)),
            n < Y.card → 2 * Y.card ≤ Fintype.card (alternatingGroup (Fin n)) →
            (1 / ((m2 + 1 : ℕ) : ℝ)) * (Y.card : ℝ) ≤
              (OMA.S_arxiv_1807_03879.edgesOut
                (OMA.S_arxiv_1807_03879.symmGens x) Y : ℝ)} : ℝ) /
          (Fintype.card (alternatingGroup (Fin n)) : ℝ) ^ k ≤
        (Nat.card {x : Fin k → alternatingGroup (Fin n) // P2 x} : ℝ) /
          (Fintype.card (alternatingGroup (Fin n)) : ℝ) ^ k := by
      apply div_le_div_of_nonneg_right _ hdenom_pos.le
      exact_mod_cast prob_mono_pred
        (P := fun x : Fin k → alternatingGroup (Fin n) =>
          ∀ Y : Finset (alternatingGroup (Fin n)),
            n < Y.card → 2 * Y.card ≤ Fintype.card (alternatingGroup (Fin n)) →
            (1 / ((m2 + 1 : ℕ) : ℝ)) * (Y.card : ℝ) ≤
              (OMA.S_arxiv_1807_03879.edgesOut
                (OMA.S_arxiv_1807_03879.symmGens x) Y : ℝ))
        (Q := P2)
        (fun x hx Y hY1 hY2 =>
          le_trans (mul_le_mul_of_nonneg_right hε2 (Nat.cast_nonneg _)) (hx Y hY1 hY2))
    exact le_trans hstep1 (le_trans hstep2 hstep3)
  have hub := union_bound_card P1 P2
  have hubR :
      (Nat.card {x : Fin k → alternatingGroup (Fin n) // P1 x} : ℝ) +
        (Nat.card {x : Fin k → alternatingGroup (Fin n) // P2 x} : ℝ) ≤
      (Nat.card {x : Fin k → alternatingGroup (Fin n) // P1 x ∧ P2 x} : ℝ) +
        (Fintype.card (alternatingGroup (Fin n)) : ℝ) ^ k := by
    have hcard_fun : Fintype.card (Fin k → alternatingGroup (Fin n)) =
        Fintype.card (alternatingGroup (Fin n)) ^ k := by
      simp
    rw [hcard_fun] at hub
    exact_mod_cast hub
  have hcomb :
      Nat.card {x : Fin k → alternatingGroup (Fin n) // P1 x ∧ P2 x} ≤
      Nat.card {x : Fin k → alternatingGroup (Fin n) //
        OMA.S_arxiv_1807_03879.IsExpanding ε (OMA.S_arxiv_1807_03879.symmGens x)} :=
    prob_mono_pred (fun x ⟨hx1, hx2⟩ Y hY => by
      by_cases hle : Y.card ≤ n
      · exact hx1 Y hle
      · exact hx2 Y (Nat.lt_of_not_ge hle) hY)
  have hprob_lb :
      1 - 1 / ((j + 1 : ℕ) : ℝ) ≤
      OMA.S_arxiv_1807_03879.expandingProbability n k ε := by
    unfold OMA.S_arxiv_1807_03879.expandingProbability
    have hdiv :
        (Nat.card {x : Fin k → alternatingGroup (Fin n) // P1 x} : ℝ) /
          (Fintype.card (alternatingGroup (Fin n)) : ℝ) ^ k +
        (Nat.card {x : Fin k → alternatingGroup (Fin n) // P2 x} : ℝ) /
          (Fintype.card (alternatingGroup (Fin n)) : ℝ) ^ k - 1 ≤
        (Nat.card {x : Fin k → alternatingGroup (Fin n) // P1 x ∧ P2 x} : ℝ) /
          (Fintype.card (alternatingGroup (Fin n)) : ℝ) ^ k := by
      rw [← add_div, sub_le_iff_le_add]
      have h1div : (1 : ℝ) = (Fintype.card (alternatingGroup (Fin n)) : ℝ) ^ k /
          (Fintype.card (alternatingGroup (Fin n)) : ℝ) ^ k := (div_self hdenom_pos.ne').symm
      rw [h1div, ← add_div]
      exact div_le_div_of_nonneg_right hubR hdenom_pos.le
    have hdiv2 :
        (Nat.card {x : Fin k → alternatingGroup (Fin n) // P1 x ∧ P2 x} : ℝ) /
          (Fintype.card (alternatingGroup (Fin n)) : ℝ) ^ k ≤
        (Nat.card {x : Fin k → alternatingGroup (Fin n) //
          OMA.S_arxiv_1807_03879.IsExpanding ε (OMA.S_arxiv_1807_03879.symmGens x)} : ℝ) /
          (Fintype.card (alternatingGroup (Fin n)) : ℝ) ^ k :=
      div_le_div_of_nonneg_right (by exact_mod_cast hcomb) hdenom_pos.le
    have hj_eq : 1 - 1 / ((j' + 1 : ℕ) : ℝ) + (1 - 1 / ((j' + 1 : ℕ) : ℝ)) - 1 =
        1 - 1 / ((j + 1 : ℕ) : ℝ) := by
      have hpos : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hj'cast : ((j' + 1 : ℕ) : ℝ) = 2 * ((j + 1 : ℕ) : ℝ) := by
        dsimp [j']
        push_cast
        ring
      rw [hj'cast]
      field_simp [hpos]
      ring
    linarith
  have hprob_ub : OMA.S_arxiv_1807_03879.expandingProbability n k ε ≤ 1 :=
    expandingProbability_le_one n k ε
  have hj_lt : 1 / ((j + 1 : ℕ) : ℝ) < δ := by
    have h1j : 1 / δ < ((j + 1 : ℕ) : ℝ) := by
      push_cast
      linarith
    have hpos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
    rw [div_lt_iff₀ hpos]
    have := (div_lt_iff₀ hδ).mp h1j
    linarith
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end OMA.R_arxiv_1807_03879_R1
