import OMAStatements.S_mo_345667
import Mathlib

namespace OMA_mo_345667_proof

section Helpers

variable {m : ℕ}

private def dotR (u w : Fin m → ℝ) : ℝ := ∑ i : Fin m, u i * w i
private def dotZ (u : Fin m → ℤ) (w : Fin m → ℝ) : ℝ := ∑ i : Fin m, (u i : ℝ) * w i
private def dotN (u : Fin m →₀ ℕ) (w : Fin m → ℝ) : ℝ := ∑ i : Fin m, (u i : ℝ) * w i

private lemma dotN_add (u v : Fin m →₀ ℕ) (w : Fin m → ℝ) :
    dotN (u + v) w = dotN u w + dotN v w := by
  simp only [dotN, Finsupp.add_apply, Nat.cast_add, add_mul, Finset.sum_add_distrib]

private lemma dotN_nonneg (u : Fin m →₀ ℕ) {w : Fin m → ℝ} (hw : ∀ i, 0 ≤ w i) :
    0 ≤ dotN u w :=
  Finset.sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (hw i)

private lemma dotN_mono {u v : Fin m →₀ ℕ} (huv : ∀ i, u i ≤ v i) {w : Fin m → ℝ}
    (hw : ∀ i, 0 ≤ w i) : dotN u w ≤ dotN v w :=
  Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (huv i)) (hw i)

private lemma dotZ_smul (u : Fin m → ℤ) (c : ℝ) (w : Fin m → ℝ) :
    dotZ u (c • w) = c * dotZ u w := by
  simp only [dotZ, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by ring

private lemma dotZ_add_right (u : Fin m → ℤ) (w₁ w₂ : Fin m → ℝ) :
    dotZ u (w₁ + w₂) = dotZ u w₁ + dotZ u w₂ := by
  simp only [dotZ, Pi.add_apply, mul_add, Finset.sum_add_distrib]

private lemma continuous_dotZ (u : Fin m → ℤ) : Continuous (fun w : Fin m → ℝ => dotZ u w) := by
  unfold dotZ
  exact continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i)

-- Every nonempty set of functions Fin m → ℕ contains a coordinatewise minimal finite basis (Dickson's lemma)
-- Actually we only need that u ↦ dotN u w attains its minimum on any nonempty S ⊆ Fin m →₀ ℕ!
private lemma exists_min_dotN (m : ℕ) (S : Set (Fin m → ℕ)) (hS : S.Nonempty)
    (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i) :
    ∃ u ∈ S, ∀ v ∈ S, ∑ i : Fin m, (u i : ℝ) * w i ≤ ∑ i : Fin m, (v i : ℝ) * w i := by
  classical
  have hfin_dom : ∃ F : Finset (Fin m → ℕ), (F : Set _) ⊆ S ∧ ∀ x ∈ S, ∃ y ∈ F, ∀ i, y i ≤ x i := by
    by_contra hno
    push Not at hno
    have hstep : ∀ F : Finset (Fin m → ℕ), (F : Set _) ⊆ S → ∃ x ∈ S, ∀ y ∈ F, ¬(y ≤ x) := by
      intro F hFsub
      obtain ⟨x, hxS, hx⟩ := hno F hFsub
      exact ⟨x, hxS, fun y hy hle => by obtain ⟨i, hi⟩ := hx y hy; exact not_le_of_gt hi (hle i)⟩
    let build : ℕ → {F : Finset (Fin m → ℕ) // (F : Set _) ⊆ S} :=
      Nat.rec ⟨∅, by simp⟩ fun _ ih =>
        let hs := hstep ih.1 ih.2
        ⟨insert hs.choose ih.1, by rw [Finset.coe_insert]; exact Set.insert_subset hs.choose_spec.1 ih.2⟩
    let seq (n : ℕ) : Fin m → ℕ := (hstep (build n).1 (build n).2).choose
    have hseq_mem : ∀ n, seq n ∈ S := fun n => (hstep (build n).1 (build n).2).choose_spec.1
    have hbuild_succ : ∀ j, (build (j + 1)).1 = insert (seq j) (build j).1 := fun _ => rfl
    have hsub_seq : ∀ i j, i < j → seq i ∈ (build j).1 := fun i j hij => by
      induction j with
      | zero => omega
      | succ j ih =>
        rw [hbuild_succ]
        by_cases heq : i = j
        · subst heq; exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (ih (by omega))
    have hnot_le : ∀ i j, i < j → ¬(seq i ≤ seq j) := fun i j hij =>
      (hstep (build j).1 (build j).2).choose_spec.2 (seq i) (hsub_seq i j hij)
    have hpwo : S.IsPWO := Set.isPWO_of_wellQuasiOrderedLE S
    obtain ⟨φ, hseq_mono⟩ := (Set.isPWO_iff_exists_monotone_subseq.mp hpwo) seq hseq_mem
    exact hnot_le (φ 0) (φ 1) (φ.strictMono Nat.zero_lt_one) (hseq_mono (Nat.zero_le 1))
  obtain ⟨F, hFsub, hFdom⟩ := hfin_dom
  have hFne : F.Nonempty := by
    obtain ⟨x, hx⟩ := hS
    obtain ⟨y, hyF, _⟩ := hFdom x hx
    exact ⟨y, hyF⟩
  obtain ⟨u, huF, hu_min⟩ := F.exists_min_image (fun x => ∑ i : Fin m, (x i : ℝ) * w i) hFne
  refine ⟨u, hFsub huF, fun v hv => ?_⟩
  obtain ⟨y, hyF, hyv⟩ := hFdom v hv
  exact (hu_min y hyF).trans
    (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hyv i)) (hw i))

-- Lexicographic order on Fin m → ℕ is a well-order: every nonempty set has a lex-minimum
private def lexLt : ∀ {m : ℕ}, (Fin m → ℕ) → (Fin m → ℕ) → Prop
  | 0, _, _ => False
  | _ + 1, u, v => u 0 < v 0 ∨ (u 0 = v 0 ∧ lexLt (fun i => u i.succ) (fun i => v i.succ))

private lemma lexLt_irrefl : ∀ {m : ℕ} (u : Fin m → ℕ), ¬lexLt u u
  | 0, _, h => h
  | _ + 1, u, h => by
    rcases h with hlt | ⟨_, htail⟩
    · exact lt_irrefl _ hlt
    · exact lexLt_irrefl _ htail

private lemma lexLt_trans : ∀ {m : ℕ} {u v w : Fin m → ℕ}, lexLt u v → lexLt v w → lexLt u w
  | 0, _, _, _, h, _ => h.elim
  | _ + 1, u, v, w, h1, h2 => by
    rcases h1 with hlt1 | ⟨heq1, ht1⟩ <;> rcases h2 with hlt2 | ⟨heq2, ht2⟩
    · exact Or.inl (lt_trans hlt1 hlt2)
    · exact Or.inl (heq2 ▸ hlt1)
    · exact Or.inl (heq1.symm ▸ hlt2)
    · exact Or.inr ⟨heq1.trans heq2, lexLt_trans ht1 ht2⟩

private lemma lexLt_trichotomy : ∀ {m : ℕ} (u v : Fin m → ℕ), lexLt u v ∨ u = v ∨ lexLt v u
  | 0, u, v => Or.inr (Or.inl (funext fun i => i.elim0))
  | _ + 1, u, v => by
    rcases lt_trichotomy (u 0) (v 0) with hlt | heq | hgt
    · exact Or.inl (Or.inl hlt)
    · rcases lexLt_trichotomy (fun i => u i.succ) (fun i => v i.succ) with h1 | h2 | h3
      · exact Or.inl (Or.inr ⟨heq, h1⟩)
      · refine Or.inr (Or.inl (funext fun i => ?_))
        refine Fin.cases heq (fun j => congrFun h2 j) i
      · exact Or.inr (Or.inr (Or.inr ⟨heq.symm, h3⟩))
    · exact Or.inr (Or.inr (Or.inl hgt))

private lemma lexLt_add_left : ∀ {m : ℕ} {u₁ u₂ v : Fin m → ℕ},
    lexLt u₁ u₂ → lexLt (u₁ + v) (u₂ + v)
  | 0, _, _, _, h => h.elim
  | _ + 1, u₁, u₂, v, h => by
    rcases h with hlt | ⟨heq, ht⟩
    · exact Or.inl (Nat.add_lt_add_right hlt (v 0))
    · exact Or.inr ⟨congrArg (· + v 0) heq, lexLt_add_left ht⟩

private lemma lexLt_add_right : ∀ {m : ℕ} {u v₁ v₂ : Fin m → ℕ},
    lexLt v₁ v₂ → lexLt (u + v₁) (u + v₂)
  | 0, _, _, _, h => h.elim
  | _ + 1, u, v₁, v₂, h => by
    rcases h with hlt | ⟨heq, ht⟩
    · exact Or.inl (Nat.add_lt_add_left hlt (u 0))
    · exact Or.inr ⟨congrArg (u 0 + ·) heq, lexLt_add_right ht⟩

private lemma lex_exists_min : ∀ {m : ℕ} (S : Set (Fin m → ℕ)), S.Nonempty →
    ∃ u ∈ S, ∀ v ∈ S, u = v ∨ lexLt u v
  | 0, S, ⟨u, hu⟩ => ⟨u, hu, fun v _ => Or.inl (funext fun i => i.elim0)⟩
  | m + 1, S, hS => by
    classical
    let h0 : ∃ k : ℕ, ∃ u ∈ S, u 0 = k := by
      obtain ⟨u, hu⟩ := hS; exact ⟨u 0, u, hu, rfl⟩
    let k₀ : ℕ := Nat.find h0
    have hk₀_spec : ∃ u ∈ S, u 0 = k₀ := Nat.find_spec h0
    have hk₀_min : ∀ u ∈ S, k₀ ≤ u 0 := fun u hu => Nat.find_min' h0 ⟨u, hu, rfl⟩
    let T : Set (Fin m → ℕ) := {t | Fin.cons k₀ t ∈ S}
    have hTne : T.Nonempty := by
      obtain ⟨u, huS, hu0⟩ := hk₀_spec
      refine ⟨fun i => u i.succ, ?_⟩
      have heq : Fin.cons k₀ (fun i => u i.succ) = u := by
        funext i; refine Fin.cases hu0.symm (fun _ => rfl) i
      simpa [T, heq] using huS
    obtain ⟨t₀, ht₀T, ht₀_min⟩ := lex_exists_min T hTne
    refine ⟨Fin.cons k₀ t₀, ht₀T, fun v hv => ?_⟩
    rcases eq_or_lt_of_le (hk₀_min v hv) with heq | hlt
    · have hv_eq : Fin.cons k₀ (fun i => v i.succ) = v := by
        funext i; refine Fin.cases heq (fun _ => rfl) i
      have hvT : (fun i => v i.succ) ∈ T := by simpa [T, hv_eq] using hv
      rcases ht₀_min _ hvT with hteq | hlt'
      · exact Or.inl (by rw [hteq, hv_eq])
      · exact Or.inr (Or.inr ⟨by simpa using heq, hlt'⟩)
    · exact Or.inr (Or.inl (by simpa using hlt))

private lemma exists_min_lex_dotN (S : Set (Fin m →₀ ℕ)) (hS : S.Nonempty)
    (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i) :
    ∃ u ∈ S, (∀ v ∈ S, dotN u w ≤ dotN v w) ∧
      ∀ v ∈ S, dotN v w = dotN u w → (u = v ∨ lexLt (u : Fin m → ℕ) (v : Fin m → ℕ)) := by
  let Sfn : Set (Fin m → ℕ) := (fun u : Fin m →₀ ℕ => (u : Fin m → ℕ)) '' S
  have hSfn : Sfn.Nonempty := hS.image _
  obtain ⟨ufn, ⟨u1, hu1S, rfl⟩, hu1_min⟩ := exists_min_dotN m Sfn hSfn w hw
  let a : ℝ := dotN u1 w
  let F : Set (Fin m → ℕ) := {x | x ∈ Sfn ∧ ∑ i : Fin m, (x i : ℝ) * w i = a}
  have hFne : F.Nonempty := ⟨u1, ⟨u1, hu1S, rfl⟩, rfl⟩
  obtain ⟨x₀, ⟨⟨u₀, hu₀S, rfl⟩, hx₀_eq⟩, hx₀_min⟩ := lex_exists_min F hFne
  have ha_eq : dotN u₀ w = a := hx₀_eq
  refine ⟨u₀, hu₀S, fun v hv => ?_, fun v hv hveq => ?_⟩
  · change dotN u₀ w ≤ ∑ i : Fin m, (v i : ℝ) * w i
    rw [ha_eq]
    exact hu1_min v ⟨v, hv, rfl⟩
  · have hvF : (v : Fin m → ℕ) ∈ F := ⟨⟨v, hv, rfl⟩, hveq.trans ha_eq⟩
    rcases hx₀_min v hvF with heq | hlt
    · exact Or.inl (DFunLike.coe_injective heq)
    · exact Or.inr hlt

end Helpers

theorem main_proof (m : ℕ) {K : Type u} [Field K] :
    let dotR (u w : Fin m → ℝ) : ℝ := ∑ i : Fin m, u i * w i
    let dotZ (u : Fin m → ℤ) (w : Fin m → ℝ) : ℝ := ∑ i : Fin m, (u i : ℝ) * w i
    let dotN (u : Fin m →₀ ℕ) (w : Fin m → ℝ) : ℝ := ∑ i : Fin m, (u i : ℝ) * w i
    let dualCone (σ : Set (Fin m → ℝ)) : Set (Fin m → ℝ) := {u | ∀ w ∈ σ, 0 ≤ dotR u w}
    let toricAlg (σ : Set (Fin m → ℝ)) : Subalgebra K (AddMonoidAlgebra K (Fin m → ℤ)) :=
      Algebra.adjoin K ((fun u : Fin m → ℤ => AddMonoidAlgebra.single u (1 : K)) ''
        {u | (fun i => (u i : ℝ)) ∈ dualCone σ})
    let trop (f : AddMonoidAlgebra K (Fin m → ℤ)) : Set (Fin m → ℝ) :=
      {w | ∃ u₁ ∈ f.coeff.support, ∃ u₂ ∈ f.coeff.support, u₁ ≠ u₂ ∧ dotZ u₁ w = dotZ u₂ w ∧
        ∀ u ∈ f.coeff.support, dotZ u₁ w ≤ dotZ u w}
    (∀ σ : Set (Fin m → ℝ),
      ((∀ w ∈ σ, ∀ i : Fin m, 0 ≤ w i) ↔ (∀ i : Fin m, Pi.single i (1 : ℝ) ∈ dualCone σ)) ∧
      ((∀ i : Fin m, Pi.single i (1 : ℝ) ∈ dualCone σ) ↔
        (∀ i : Fin m, AddMonoidAlgebra.single (Pi.single i (1 : ℤ)) (1 : K) ∈ toricAlg σ))) ∧
    (∀ w : Fin m → ℝ, (∀ i : Fin m, 0 ≤ w i) ↔
      (∀ f : MvPowerSeries (Fin m) K, f ≠ 0 →
        ∃ u : Fin m →₀ ℕ, MvPowerSeries.coeff u f ≠ 0 ∧ 0 ≤ dotN u w ∧
          ∀ u' : Fin m →₀ ℕ, MvPowerSeries.coeff u' f ≠ 0 → dotN u w ≤ dotN u' w)) ∧
    (∀ w : Fin m → ℝ, (∀ i : Fin m, 0 ≤ w i) →
      ∀ f g : MvPowerSeries (Fin m) K, f ≠ 0 → g ≠ 0 →
        let val (h : MvPowerSeries (Fin m) K) : ℝ :=
          ⨅ u : {u : Fin m →₀ ℕ // MvPowerSeries.coeff u h ≠ 0}, dotN u.1 w
        val (f * g) = val f + val g ∧ (f + g ≠ 0 → min (val f) (val g) ≤ val (f + g))) ∧
    (∀ f : AddMonoidAlgebra K (Fin m → ℤ), f ≠ 0 →
      IsClosed (trop f) ∧
      (∀ c : ℝ, 0 < c → ∀ w ∈ trop f, c • w ∈ trop f) ∧
      (∃ (s : Finset (Set (Fin m → ℝ))),
        (∀ C ∈ s, IsClosed C ∧ Convex ℝ C ∧ ∀ c : ℝ, 0 ≤ c → ∀ w ∈ C, c • w ∈ C) ∧
        trop f = ⋃ C ∈ s, C) ∧
      (trop f = ∅ ↔ f.coeff.support.card = 1)) := by
  intro dotR' dotZ' dotN' dualCone toricAlg trop
  have hpart1 : ∀ σ : Set (Fin m → ℝ),
      ((∀ w ∈ σ, ∀ i : Fin m, 0 ≤ w i) ↔ (∀ i : Fin m, Pi.single i (1 : ℝ) ∈ dualCone σ)) ∧
      ((∀ i : Fin m, Pi.single i (1 : ℝ) ∈ dualCone σ) ↔
        (∀ i : Fin m, AddMonoidAlgebra.single (Pi.single i (1 : ℤ)) (1 : K) ∈ toricAlg σ)) := by
    intro σ
    constructor
    · constructor
      · intro h i w hw
        simp only [dotR', Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
          Finset.mem_univ, if_true]
        exact h w hw i
      · intro h w hw i
        have := h i w hw
        simp only [dotR', Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
          Finset.mem_univ, if_true] at this
        exact this
    · constructor
      · intro h i
        refine Algebra.subset_adjoin ⟨Pi.single i (1 : ℤ), ?_, rfl⟩
        show (fun j : Fin m => (((Pi.single i (1 : ℤ) : Fin m → ℤ) j : ℤ) : ℝ)) ∈ dualCone σ
        have heq : (fun j : Fin m => (((Pi.single i (1 : ℤ) : Fin m → ℤ) j : ℤ) : ℝ)) =
            Pi.single i (1 : ℝ) := by
          funext j; by_cases hj : j = i <;> simp [hj]
        rw [heq]
        exact h i
      · intro h i
        let M : Set (Fin m → ℤ) := {u | (fun j => (u j : ℝ)) ∈ dualCone σ}
        have hM0 : (0 : Fin m → ℤ) ∈ M := fun w _ => by simp [dotR']
        have hMadd : ∀ u v, u ∈ M → v ∈ M → u + v ∈ M := fun u v hu hv w hw => by
          have := add_nonneg (hu w hw) (hv w hw)
          simpa [dotR', add_mul, Finset.sum_add_distrib] using this
        let A : Subalgebra K (AddMonoidAlgebra K (Fin m → ℤ)) :=
          { carrier := {f | ∀ u ∈ f.coeff.support, u ∈ M}
            mul_mem' := by
              intro f g hf hg u hu
              have hne : (f * g).coeff u ≠ 0 := Finsupp.mem_support_iff.mp hu
              rw [AddMonoidAlgebra.coeff_mul] at hne
              obtain ⟨a, ha, hne1⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
              obtain ⟨b, hb, hne2⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne1
              by_cases hab : a + b = u
              · rw [← hab]; exact hMadd a b (hf a ha) (hg b hb)
              · exact absurd (by simp [hab]) hne2
            one_mem' := fun u hu => by
              have hu' : u ∈ (Finsupp.single (0 : Fin m → ℤ) (1 : K)).support := by
                have h1 : (1 : AddMonoidAlgebra K (Fin m → ℤ)).coeff =
                    Finsupp.single (0 : Fin m → ℤ) (1 : K) := rfl
                rwa [h1] at hu
              rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hu')]
              exact hM0
            add_mem' := fun hf hg u hu => by
              rcases Finset.mem_union.mp (Finsupp.support_add hu) with h1 | h2
              · exact hf u h1
              · exact hg u h2
            zero_mem' := fun u hu => by simp at hu
            algebraMap_mem' := fun c u hu => by
              have hu0 : u = 0 := by
                have h1 : u ∈ (c • (1 : AddMonoidAlgebra K (Fin m → ℤ))).coeff.support := by
                  simpa only [Algebra.algebraMap_eq_smul_one] using hu
                have h2 : u ∈ (c • (Finsupp.single (0 : Fin m → ℤ) (1 : K))).support := h1
                exact Finset.mem_singleton.mp (Finsupp.support_single_subset (Finsupp.support_smul h2))
              rw [hu0]; exact hM0 }
        have hsub : toricAlg σ ≤ A := Algebra.adjoin_le fun _ ⟨u, huM, heq⟩ => by
          rw [← heq]
          intro v hv
          have hv' : v ∈ (Finsupp.single u (1 : K)).support := hv
          rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hv')]
          exact huM
        have hmem : Pi.single i (1 : ℤ) ∈ M :=
          hsub (h i) (Pi.single i (1 : ℤ))
            (Finsupp.mem_support_iff.mpr (by
              have : (Finsupp.single (Pi.single i (1 : ℤ) : Fin m → ℤ) (1 : K))
                  (Pi.single i (1 : ℤ) : Fin m → ℤ) = 1 := by simp
              rw [show (AddMonoidAlgebra.single (Pi.single i (1 : ℤ) : Fin m → ℤ) (1 : K)).coeff
                  (Pi.single i (1 : ℤ) : Fin m → ℤ) = 1 from this]
              exact one_ne_zero))
        have heq : (fun j : Fin m => (((Pi.single i (1 : ℤ) : Fin m → ℤ) j : ℤ) : ℝ)) =
            Pi.single i (1 : ℝ) := by
          funext j; by_cases hj : j = i <;> simp [hj]
        change (fun j : Fin m => (((Pi.single i (1 : ℤ) : Fin m → ℤ) j : ℤ) : ℝ)) ∈ dualCone σ at hmem
        rwa [heq] at hmem
  have hpart2 : ∀ w : Fin m → ℝ, (∀ i : Fin m, 0 ≤ w i) ↔
      (∀ f : MvPowerSeries (Fin m) K, f ≠ 0 →
        ∃ u : Fin m →₀ ℕ, MvPowerSeries.coeff u f ≠ 0 ∧ 0 ≤ dotN' u w ∧
          ∀ u' : Fin m →₀ ℕ, MvPowerSeries.coeff u' f ≠ 0 → dotN' u w ≤ dotN' u' w) := by
    intro w
    constructor
    · intro hw f hf
      have hne : {u : Fin m →₀ ℕ | MvPowerSeries.coeff u f ≠ 0}.Nonempty := by
        by_contra hemp
        rw [Set.not_nonempty_iff_eq_empty] at hemp
        apply hf; ext u
        by_contra hcu
        have : u ∈ ({u : Fin m →₀ ℕ | MvPowerSeries.coeff u f ≠ 0} : Set _) := hcu
        simp [hemp] at this
      obtain ⟨u, hu, hmin, _⟩ := exists_min_lex_dotN {u | MvPowerSeries.coeff u f ≠ 0} hne w hw
      exact ⟨u, hu, dotN_nonneg u hw, hmin⟩
    · intro h i
      let f : MvPowerSeries (Fin m) K := MvPowerSeries.X i
      have hfne : f ≠ 0 := fun h0 => by
        have := congrArg (MvPowerSeries.coeff (Finsupp.single i 1)) h0
        simp [f, MvPowerSeries.coeff_X] at this
      obtain ⟨u, hu, hnn, _⟩ := h f hfne
      have hueq : u = Finsupp.single i 1 := by
        by_contra hne
        simp [f, MvPowerSeries.coeff_X, hne] at hu
      rw [hueq] at hnn
      simpa [dotN', Finsupp.single_apply, ite_mul, one_mul, zero_mul] using hnn
  have hpart3 : ∀ w : Fin m → ℝ, (∀ i : Fin m, 0 ≤ w i) →
      ∀ f g : MvPowerSeries (Fin m) K, f ≠ 0 → g ≠ 0 →
        let val (h : MvPowerSeries (Fin m) K) : ℝ :=
          ⨅ u : {u : Fin m →₀ ℕ // MvPowerSeries.coeff u h ≠ 0}, dotN' u.1 w
        val (f * g) = val f + val g ∧ (f + g ≠ 0 → min (val f) (val g) ≤ val (f + g)) := by
    intro w hw f g hf hg val
    have hne_f : {u : Fin m →₀ ℕ | MvPowerSeries.coeff u f ≠ 0}.Nonempty := by
      by_contra h; rw [Set.not_nonempty_iff_eq_empty] at h
      exact hf (MvPowerSeries.ext fun u => by by_contra hc; exact (Set.eq_empty_iff_forall_notMem.mp h u) hc)
    have hne_g : {u : Fin m →₀ ℕ | MvPowerSeries.coeff u g ≠ 0}.Nonempty := by
      by_contra h; rw [Set.not_nonempty_iff_eq_empty] at h
      exact hg (MvPowerSeries.ext fun u => by by_contra hc; exact (Set.eq_empty_iff_forall_notMem.mp h u) hc)
    obtain ⟨u₀, hu₀, hu₀_min, hu₀_lex⟩ := exists_min_lex_dotN _ hne_f w hw
    obtain ⟨v₀, hv₀, hv₀_min, hv₀_lex⟩ := exists_min_lex_dotN _ hne_g w hw
    have hval_eq : ∀ h : MvPowerSeries (Fin m) K, ∀ x : Fin m →₀ ℕ,
        MvPowerSeries.coeff x h ≠ 0 →
        (∀ y : Fin m →₀ ℕ, MvPowerSeries.coeff y h ≠ 0 → dotN' x w ≤ dotN' y w) →
        val h = dotN' x w := fun h x hx hxmin => by
      haveI : Nonempty {y : Fin m →₀ ℕ // MvPowerSeries.coeff y h ≠ 0} := ⟨⟨x, hx⟩⟩
      have hbdd : BddBelow (Set.range fun y : {y : Fin m →₀ ℕ // MvPowerSeries.coeff y h ≠ 0} => dotN' y.1 w) :=
        ⟨dotN' x w, by rintro _ ⟨y, rfl⟩; exact hxmin y.1 y.2⟩
      exact le_antisymm (ciInf_le hbdd ⟨x, hx⟩) (le_ciInf fun y => hxmin y.1 y.2)
    have hvf : val f = dotN' u₀ w := hval_eq f u₀ hu₀ hu₀_min
    have hvg : val g = dotN' v₀ w := hval_eq g v₀ hv₀ hv₀_min
    have hcoeff_prod : MvPowerSeries.coeff (u₀ + v₀) (f * g) =
        MvPowerSeries.coeff u₀ f * MvPowerSeries.coeff v₀ g := by
      classical
      rw [MvPowerSeries.coeff_mul]
      refine Finset.sum_eq_single (u₀, v₀) ?_ ?_
      · intro p hp hne
        have hsum : p.1 + p.2 = u₀ + v₀ := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
        by_contra hprod_ne
        have hp1 : MvPowerSeries.coeff p.1 f ≠ 0 := left_ne_zero_of_mul hprod_ne
        have hp2 : MvPowerSeries.coeff p.2 g ≠ 0 := right_ne_zero_of_mul hprod_ne
        have hd_sum : dotN p.1 w + dotN p.2 w = dotN u₀ w + dotN v₀ w := by
          rw [← dotN_add, ← dotN_add, hsum]
        have h1_le : dotN u₀ w ≤ dotN p.1 w := hu₀_min p.1 hp1
        have h2_le : dotN v₀ w ≤ dotN p.2 w := hv₀_min p.2 hp2
        have h1_eq : dotN p.1 w = dotN u₀ w := by linarith
        have h2_eq : dotN p.2 w = dotN v₀ w := by linarith
        have hl1 := hu₀_lex p.1 hp1 h1_eq
        have hl2 := hv₀_lex p.2 hp2 h2_eq
        have hfn_sum : (u₀ : Fin m → ℕ) + (v₀ : Fin m → ℕ) = (p.1 : Fin m → ℕ) + (p.2 : Fin m → ℕ) := by
          funext i; exact congrArg (fun x : Fin m →₀ ℕ => x i) hsum.symm
        rcases hl1 with he1 | hlt1 <;> rcases hl2 with he2 | hlt2
        · exact hne (Prod.ext he1.symm he2.symm)
        · have hlt := lexLt_add_right (u := (u₀ : Fin m → ℕ)) hlt2
          rw [← he1] at hfn_sum
          rw [hfn_sum] at hlt
          exact lexLt_irrefl _ hlt
        · have hlt := lexLt_add_left (v := (v₀ : Fin m → ℕ)) hlt1
          rw [← he2] at hfn_sum
          rw [hfn_sum] at hlt
          exact lexLt_irrefl _ hlt
        · have hlt := lexLt_trans (lexLt_add_left (v := (v₀ : Fin m → ℕ)) hlt1)
            (lexLt_add_right (u := (p.1 : Fin m → ℕ)) hlt2)
          rw [hfn_sum] at hlt
          exact lexLt_irrefl _ hlt
      · intro hnot; exact absurd (by simp [Finset.HasAntidiagonal.mem_antidiagonal]) hnot
    have hprod_ne : MvPowerSeries.coeff (u₀ + v₀) (f * g) ≠ 0 := by
      rw [hcoeff_prod]; exact mul_ne_zero hu₀ hv₀
    have hprod_min : ∀ z : Fin m →₀ ℕ, MvPowerSeries.coeff z (f * g) ≠ 0 →
        dotN' (u₀ + v₀) w ≤ dotN' z w := fun z hz => by
      rw [MvPowerSeries.coeff_mul] at hz
      obtain ⟨p, hp, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hz
      have hsum : p.1 + p.2 = z := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      change dotN (u₀ + v₀) w ≤ dotN z w
      rw [← hsum, dotN_add, dotN_add]
      exact add_le_add (hu₀_min p.1 (left_ne_zero_of_mul hterm))
        (hv₀_min p.2 (right_ne_zero_of_mul hterm))
    constructor
    · change val (f * g) = val f + val g
      rw [hval_eq (f * g) (u₀ + v₀) hprod_ne hprod_min, hvf, hvg]
      exact dotN_add u₀ v₀ w
    · intro hfg
      haveI : Nonempty {y : Fin m →₀ ℕ // MvPowerSeries.coeff y (f + g) ≠ 0} := by
        by_contra h
        rw [not_nonempty_iff] at h
        exact hfg (MvPowerSeries.ext fun u => by by_contra hc; exact h.false ⟨u, hc⟩)
      refine le_ciInf fun y => ?_
      have hc : MvPowerSeries.coeff y.1 f ≠ 0 ∨ MvPowerSeries.coeff y.1 g ≠ 0 := by
        by_contra hboth; push Not at hboth
        exact y.2 (by rw [map_add, hboth.1, hboth.2, add_zero])
      rcases hc with hcf | hcg
      · exact (min_le_left _ _).trans (hvf ▸ hu₀_min y.1 hcf)
      · exact (min_le_right _ _).trans (hvg ▸ hv₀_min y.1 hcg)
  have hpart4 : ∀ f : AddMonoidAlgebra K (Fin m → ℤ), f ≠ 0 →
      IsClosed (trop f) ∧
      (∀ c : ℝ, 0 < c → ∀ w ∈ trop f, c • w ∈ trop f) ∧
      (∃ (s : Finset (Set (Fin m → ℝ))),
        (∀ C ∈ s, IsClosed C ∧ Convex ℝ C ∧ ∀ c : ℝ, 0 ≤ c → ∀ w ∈ C, c • w ∈ C) ∧
        trop f = ⋃ C ∈ s, C) ∧
      (trop f = ∅ ↔ f.coeff.support.card = 1) := by
    classical
    intro f hf
    have hdotZ_eq : dotZ' = dotZ := rfl
    let C (p : (Fin m → ℤ) × (Fin m → ℤ)) : Set (Fin m → ℝ) :=
      {w | dotZ p.1 w = dotZ p.2 w ∧ ∀ u ∈ f.coeff.support, dotZ p.1 w ≤ dotZ u w}
    let pairs : Finset ((Fin m → ℤ) × (Fin m → ℤ)) :=
      (f.coeff.support ×ˢ f.coeff.support).filter fun p => p.1 ≠ p.2
    let s : Finset (Set (Fin m → ℝ)) := pairs.image C
    have hC_props : ∀ p, IsClosed (C p) ∧ Convex ℝ (C p) ∧ ∀ c : ℝ, 0 ≤ c → ∀ w ∈ C p, c • w ∈ C p := by
      intro p
      refine ⟨?_, ?_, ?_⟩
      · have h1 : IsClosed {w : Fin m → ℝ | dotZ p.1 w = dotZ p.2 w} :=
          isClosed_eq (continuous_dotZ p.1) (continuous_dotZ p.2)
        have h2 : IsClosed (⋂ u ∈ f.coeff.support, {w : Fin m → ℝ | dotZ p.1 w ≤ dotZ u w}) :=
          isClosed_biInter fun u _ => isClosed_le (continuous_dotZ p.1) (continuous_dotZ u)
        convert h1.inter h2 using 1
        ext w; simp [C]
      · intro w₁ hw₁ w₂ hw₂ a b ha hb _
        constructor
        · calc dotZ p.1 (a • w₁ + b • w₂) = a * dotZ p.1 w₁ + b * dotZ p.1 w₂ := by
                rw [dotZ_add_right, dotZ_smul, dotZ_smul]
            _ = a * dotZ p.2 w₁ + b * dotZ p.2 w₂ := by rw [hw₁.1, hw₂.1]
            _ = dotZ p.2 (a • w₁ + b • w₂) := by
                rw [dotZ_add_right, dotZ_smul, dotZ_smul]
        · intro u hu
          calc dotZ p.1 (a • w₁ + b • w₂) = a * dotZ p.1 w₁ + b * dotZ p.1 w₂ := by
                rw [dotZ_add_right, dotZ_smul, dotZ_smul]
            _ ≤ a * dotZ u w₁ + b * dotZ u w₂ :=
                add_le_add (mul_le_mul_of_nonneg_left (hw₁.2 u hu) ha)
                  (mul_le_mul_of_nonneg_left (hw₂.2 u hu) hb)
            _ = dotZ u (a • w₁ + b • w₂) := by
                rw [dotZ_add_right, dotZ_smul, dotZ_smul]
      · intro c hc w hw
        refine ⟨by rw [dotZ_smul, dotZ_smul, hw.1], fun u hu => ?_⟩
        rw [dotZ_smul, dotZ_smul]
        exact mul_le_mul_of_nonneg_left (hw.2 u hu) hc
    have heq_union : trop f = ⋃ D ∈ s, D := by
      ext w
      simp only [trop, Set.mem_setOf_eq, Set.mem_iUnion, s, Finset.mem_image, pairs,
        Finset.mem_filter, Finset.mem_product, C, hdotZ_eq]
      constructor
      · rintro ⟨u₁, hu₁, u₂, hu₂, hne, heq, hmin⟩
        exact ⟨C (u₁, u₂), ⟨(u₁, u₂), ⟨⟨hu₁, hu₂⟩, hne⟩, rfl⟩, heq, hmin⟩
      · rintro ⟨D, ⟨⟨u₁, u₂⟩, ⟨⟨hu₁, hu₂⟩, hne⟩, rfl⟩, heq, hmin⟩
        exact ⟨u₁, hu₁, u₂, hu₂, hne, heq, hmin⟩
    have hclosed : IsClosed (trop f) := by
      rw [heq_union]
      exact s.finite_toSet.isClosed_biUnion fun D hD => by
        obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hD
        exact (hC_props p).1
    have hscale : ∀ c : ℝ, 0 < c → ∀ w ∈ trop f, c • w ∈ trop f := by
      rintro c hc w ⟨u₁, hu₁, u₂, hu₂, hne, heq, hmin⟩
      refine ⟨u₁, hu₁, u₂, hu₂, hne, by change dotZ u₁ (c • w) = dotZ u₂ (c • w); rw [dotZ_smul, dotZ_smul]; exact congrArg (c * ·) heq,
        fun u hu => ?_⟩
      change dotZ u₁ (c • w) ≤ dotZ u (c • w)
      rw [dotZ_smul, dotZ_smul]
      exact mul_le_mul_of_nonneg_left (hmin u hu) hc.le
    have hfinite_cone : ∃ s' : Finset (Set (Fin m → ℝ)),
        (∀ D ∈ s', IsClosed D ∧ Convex ℝ D ∧ ∀ c : ℝ, 0 ≤ c → ∀ w ∈ D, c • w ∈ D) ∧
        trop f = ⋃ D ∈ s', D :=
      ⟨s, fun D hD => by
        obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hD
        exact hC_props p, heq_union⟩
    have hemp_iff : trop f = ∅ ↔ f.coeff.support.card = 1 := by
      constructor
      · intro hemp
        have hne_coeff : f.coeff ≠ 0 := fun h0 => hf (by ext u; exact congrArg (fun x => x u) h0)
        have hpos : 0 < f.coeff.support.card := Finset.card_pos.mpr (Finsupp.support_nonempty_iff.mpr hne_coeff)
        by_contra hne1
        have hge2 : 1 < f.coeff.support.card := by omega
        obtain ⟨u₁, hu₁, u₂, hu₂, hne⟩ := Finset.one_lt_card.mp hge2
        have h0mem : (0 : Fin m → ℝ) ∈ trop f :=
          ⟨u₁, hu₁, u₂, hu₂, hne, by simp [dotZ'], fun u _ => by simp [dotZ']⟩
        rw [hemp] at h0mem
        exact h0mem
      · intro hcard
        obtain ⟨u₀, hu₀⟩ := Finset.card_eq_one.mp hcard
        ext w; simp only [trop, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨u₁, hu₁, u₂, hu₂, hne, _, _⟩
        rw [hu₀, Finset.mem_singleton] at hu₁ hu₂
        exact hne (hu₁.trans hu₂.symm)
    exact ⟨hclosed, hscale, hfinite_cone, hemp_iff⟩
  exact ⟨hpart1, hpart2, hpart3, hpart4⟩

end OMA_mo_345667_proof

theorem OMA.solution : type_of% @OMA.S_mo_345667.main :=
  fun m => OMA_mo_345667_proof.main_proof m
