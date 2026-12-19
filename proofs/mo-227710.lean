import OMAStatements.S_mo_227710

open OMA.S_mo_227710
open MeasureTheory MeasurableSpace Set Function
open scoped symmDiff ENNReal

namespace OMA.P_mo_227710

lemma split {X : Type} [MeasurableSpace X] (μ : Measure X)
    (hz : ∀ x : X, μ {x} = 0) (f : X → ℕ → Bool) (hf : Measurable f)
    (hi : Injective f) (B : Set X) (hB : MeasurableSet B) (hp : μ B ≠ 0) :
    ∃ C : Set X, MeasurableSet C ∧ C ⊆ B ∧ μ C ≠ 0 ∧ μ (B \ C) ≠ 0 := by
  classical
  let E (n : ℕ) := {x | f x n = true}
  have hE (n : ℕ) : MeasurableSet (E n) :=
    (measurable_pi_apply n |>.comp hf) (measurableSet_singleton true)
  by_contra! hn
  have hc (n : ℕ) : ∃ b : Bool, ∀ᵐ x ∂μ.restrict B, f x n = b := by
    by_cases h : μ (B ∩ E n) = 0
    · refine ⟨false, (ae_restrict_iff' hB).2 ?_⟩
      rw [ae_iff]
      rw [show {x | ¬ (x ∈ B → f x n = false)} = B ∩ E n by
        ext x
        cases hfx : f x n <;> simp [E, hfx]]
      exact h
    · have hd := hn (B ∩ E n) (hB.inter (hE n)) inter_subset_left h
      refine ⟨true, (ae_restrict_iff' hB).2 ?_⟩
      rw [ae_iff]
      rw [show {x | ¬ (x ∈ B → f x n = true)} = B \ (B ∩ E n) by
        ext x
        simp [E, and_comm]]
      exact hd
  choose b hb using hc
  have he : ∀ᵐ x ∂μ.restrict B, f x = b := (ae_all_iff.2 hb).mono fun x hx => funext hx
  let D : Set X := {x | f x = b}
  have hd : μ.restrict B D = μ B := by
    rw [measure_of_measure_compl_eq_zero (mem_ae_iff.1 he), Measure.restrict_apply_univ]
  have hzero : μ D = 0 := by
    by_cases h : D.Nonempty
    · obtain ⟨x, hx⟩ := h
      exact measure_mono_null (fun y hy => mem_singleton_iff.2 (hi (hy.trans hx.symm))) (hz x)
    · rw [Set.not_nonempty_iff_eq_empty.mp h, measure_empty]
  exact hp (le_antisymm (hd.symm.trans_le ((Measure.restrict_le_self (μ := μ) (s := B) D).trans_eq hzero)) bot_le)

end OMA.P_mo_227710

open OMA.P_mo_227710

set_option maxHeartbeats 3000000 in
theorem OMA.solution : type_of% @OMA.S_mo_227710.main := by
  classical
  intro X _ _ μ _ T h0 hmul hm hfree herg
  have hinv (g : Finset ℕ) (x : X) : T g (T g x) = x := by
    rw [← hmul, symmDiff_self]
    exact h0 x
  have hz (x : X) : μ {x} = 0 := by
    by_contra h
    have hx : Injective (fun g => T g x) := by
      by_contra hh
      exact h (measure_mono_null (by simpa using hh) (ae_iff.1 hfree))
    let s (n : ℕ) : Set X := {T {n} x}
    have hd : Pairwise (Disjoint on s) := by
      intro i j hij
      simpa [s, Set.disjoint_singleton_left] using
        (fun h' : T {i} x = T {j} x => hij (by simpa using hx h'))
    have hs (n : ℕ) : μ (s n) = μ {x} := by
      rw [← (hm {n}).measure_preimage (MeasurableSet.singleton (T {n} x)).nullMeasurableSet]
      congr 1
      ext y
      simp only [mem_preimage, mem_singleton_iff]
      exact ⟨fun h' => by rw [← hinv {n} y, h', hinv], fun h' => h' ▸ rfl⟩
    have ht := measure_iUnion hd (fun n => MeasurableSet.singleton (T {n} x)) (μ := μ)
    rw [show (fun n => μ (s n)) = fun _ => μ {x} from funext hs,
      ENNReal.tsum_const_eq_top_of_ne_zero h] at ht
    exact measure_ne_top μ _ ht
  obtain ⟨f, hf, hi⟩ := measurable_injection_nat_bool_of_countablySeparated (α := X)
  let Y := {B : Set X // MeasurableSet B ∧ μ B ≠ 0}
  have step (B : Y) : ∃ C : Y, C.val ⊆ B.val ∧ μ (B.val \ C.val) ≠ 0 := by
    obtain ⟨C, hc, hsub, hp, hdiff⟩ := split μ hz f hf hi B.val B.property.1 B.property.2
    exact ⟨⟨C, hc, hp⟩, hsub, hdiff⟩
  let B : ℕ → Y := Nat.rec ⟨univ, MeasurableSet.univ, by simp⟩ fun _ b => (step b).choose
  have hB (n : ℕ) : (B (n+1)).val ⊆ (B n).val ∧ μ ((B n).val \ (B (n+1)).val) ≠ 0 :=
    (step (B n)).choose_spec
  have hanti : Antitone (fun n => (B n).val) := antitone_nat_of_succ_le fun n => (hB n).1
  let A (n : ℕ) := (B n).val \ (B (n+1)).val
  have hA (n : ℕ) : MeasurableSet (A n) := (B n).property.1.diff (B (n+1)).property.1
  have hD : Pairwise (Disjoint on A) := by
    intro i j hij
    have aux (i j : ℕ) (hij : i < j) : Disjoint (A i) (A j) := by
      rw [Set.disjoint_left]
      intro x hx hy
      exact hx.2 (hanti hij hy.1)
    exact (lt_or_gt_of_ne hij).elim (aux i j) (fun h => (aux j i h).symm)
  let U (n : ℕ) (F : Finset (Finset ℕ)) := ⋃ g ∈ F, T g ⁻¹' A n
  let V (n : ℕ) := ⋃ g, T g ⁻¹' A n
  have hU (n : ℕ) (F : Finset (Finset ℕ)) : MeasurableSet (U n F) :=
    F.measurableSet_biUnion fun g _ => (hm g).measurable (hA n)
  have hV (n : ℕ) : μ (V n)ᶜ = 0 := by
    have hv : MeasurableSet (V n) := MeasurableSet.iUnion fun g => (hm g).measurable (hA n)
    have hin (g : Finset ℕ) : T g ⁻¹' V n = V n := by
      ext x
      simp only [V, mem_preimage, mem_iUnion, ← hmul]
      exact ⟨fun ⟨h, hh⟩ => ⟨h ∆ g, hh⟩, fun ⟨h, hh⟩ =>
        ⟨h ∆ g, by simpa [symmDiff_symmDiff_cancel_right] using hh⟩⟩
    have hp : μ (V n) ≠ 0 := by
      intro h
      exact (hB n).2 (measure_mono_null (fun x hx =>
        mem_iUnion.2 ⟨∅, by change T ∅ x ∈ A n; rw [h0]; exact hx⟩) h)
    have he := (herg (V n) hv fun g => Filter.EventuallyEq.of_eq (hin g)).resolve_left hp
    rw [measure_compl hv (measure_ne_top μ _), he, measure_univ, tsub_self]
  have approx (n : ℕ) : ∃ F, μ (U n F)ᶜ < (n : ℝ≥0∞)⁻¹ := by
    have ha : Antitone (fun F => (U n F)ᶜ) := by
      intro F G h
      exact compl_subset_compl.mpr (by exact iUnion_mono fun g => iUnion_mono' fun hg => ⟨h hg, Subset.rfl⟩)
    have he : (⋂ F, (U n F)ᶜ) = (V n)ᶜ := by
      ext x
      simp only [U, V, mem_iInter, mem_compl_iff, mem_iUnion, not_exists]
      exact ⟨fun h g => h {g} g (by simp), fun h F g _ => h g⟩
    have hh := ha.measure_iInter (μ := μ) (fun F => (hU n F).compl.nullMeasurableSet)
      ⟨∅, measure_ne_top μ _⟩
    rw [he, hV] at hh
    apply iInf_lt_iff.1
    rw [← hh]
    exact ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top n)
  choose F hF using approx
  let S : Set X := ⋂ k : ℕ, ⋃ n ≥ k, U n (F n)
  have hS : MeasurableSet S := MeasurableSet.iInter fun k =>
    MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun _ : n ≥ k => hU n (F n)
  have hS0 : μ Sᶜ = 0 := by
    rw [show Sᶜ = ⋃ k : ℕ, (⋃ n ≥ k, U n (F n))ᶜ by simp [S, compl_iInter]]
    apply measure_iUnion_null
    intro k
    by_contra hn
    obtain ⟨m, hm'⟩ := ENNReal.exists_inv_nat_lt hn
    let n := max m k
    have hle : (⋃ j ≥ k, U j (F j))ᶜ ⊆ (U n (F n))ᶜ :=
      compl_subset_compl.mpr (fun x hx => mem_iUnion₂.2 ⟨n, le_max_right m k, hx⟩)
    exact (not_lt_of_ge (measure_mono hle)) ((hF n).trans
      ((ENNReal.inv_le_inv.mpr (by exact_mod_cast le_max_left m k)).trans_lt hm'))
  let C (n : ℕ) (x : X) : Finset (ℕ × Finset ℕ) :=
    ((Finset.range n).product (F n)).filter fun p => f (T p.2 x) p.1 = true
  have hC (n : ℕ) : Measurable (C n) := by
    rw [measurable_finset_iff]
    intro p
    by_cases hp : p ∈ (Finset.range n).product (F n)
    · simpa only [C, Finset.mem_filter, hp, true_and, Function.comp_apply] using
        (measurable_pi_apply p.1 |>.comp hf |>.comp (hm p.2).measurable).eq (measurable_const (a := true))
    · simpa only [C, Finset.mem_filter, hp, false_and] using (measurable_const (a := False) : Measurable (fun _ : X => False))
  let D : Option ℕ → Set X := fun i => i.elim (⋃ n, A n)ᶜ A
  letI : MeasurableSpace (Option (ℕ × Finset (ℕ × Finset ℕ))) := ⊤
  letI : MeasurableSingletonClass (Option (ℕ × Finset (ℕ × Finset ℕ))) := ⟨fun _ => trivial⟩
  let L : Option ℕ → X → Option (ℕ × Finset (ℕ × Finset ℕ)) :=
    fun i x => i.map fun n => (n, C n x)
  have hDm (i : Option ℕ) : MeasurableSet (D i) := by
    cases i with
    | none => exact (MeasurableSet.iUnion hA).compl
    | some n => exact hA n
  have hLm (i : Option ℕ) : Measurable (L i) := by
    cases i with
    | none => exact measurable_const
    | some n => exact (measurable_of_countable (fun c : Finset (ℕ × Finset ℕ) => some (n,c))).comp (hC n)
  have hDL : Pairwise fun i j => EqOn (L i) (L j) (D i ∩ D j) := by
    intro i j hij x hx
    cases i <;> cases j <;> simp [D] at hx hij
    · exact False.elim (hx.1 _ hx.2)
    · exact False.elim (hx.2 _ hx.1)
    · exact False.elim (Set.disjoint_left.1 (hD hij) hx.1 hx.2)
  obtain ⟨Q, hQ, hQL⟩ := exists_measurable_piecewise D hDm L hLm hDL
  refine ⟨Encodable.encode ∘ Q, (measurable_of_countable _).comp hQ, S, hS, hS0, ?_⟩
  intro x hx y hy hxy
  apply hi
  funext k
  obtain ⟨n, hnk, hxn⟩ := mem_iUnion₂.1 (mem_iInter.1 hx (k+1))
  obtain ⟨g, hg, hxg⟩ := mem_iUnion₂.1 hxn
  have hEq : Q (T g x) = Q (T g y) := Encodable.encode_injective (congr_fun hxy g)
  have heq := hQL (some n) hxg
  rw [heq] at hEq
  have hyA : ∃ m, T g y ∈ A m := by
    by_contra hn
    have hyD : T g y ∈ D none := by simpa [D] using hn
    rw [hQL none hyD] at hEq
    simp [L] at hEq
  obtain ⟨m, hym⟩ := hyA
  rw [hQL (some m) hym] at hEq
  simp [L] at hEq
  obtain ⟨rfl, hc⟩ := hEq
  have hmem := congrArg (fun c : Finset (ℕ × Finset ℕ) => (k,g) ∈ c) hc
  have hk : k < n := by omega
  have hp : (k,g) ∈ (Finset.range n).product (F n) :=
    Finset.mem_product.mpr ⟨Finset.mem_range.mpr hk, hg⟩
  have heq' : (f x k = true) = (f y k = true) := by
    simpa only [C, Finset.mem_filter, hp, true_and, hinv] using hmem
  cases fx : f x k <;> cases fy : f y k <;> simp [fx, fy] at heq' ⊢
