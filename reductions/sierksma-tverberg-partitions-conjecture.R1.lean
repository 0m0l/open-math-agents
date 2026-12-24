import OMAStatements.S_sierksma_tverberg_partitions_conjecture

/-!
The one-dimensional count comes from the median singleton and all bijections of
the indices below the median with the indices above it. See T. Schöneborn and
G. M. Ziegler, *The Topological Tverberg Theorem and Winding Numbers*,
https://page.math.tu-berlin.de/~schoenei/papers/The_Topological_Tverberg_Theorem_and_Winding_Numbers.pdf.
We keep the indices distinct even if some coordinates coincide. For two parts,
Radon's theorem gives an affine-dependent partition, and the two orders give
distinct codes. Dimension zero and the single-part case use singleton fibers.
-/

namespace OMA.R_sierksma_tverberg_partitions_conjecture_R1

open OMA.S_sierksma_tverberg_partitions_conjecture

private theorem mem_fibers {n r : ℕ} (f : Fin n → Fin r) (i : Fin r) (k : Fin n) :
    k ∈ Finset.univ.filter (fun j => f j = i) ↔ f k = i := by
  simp

private theorem fibers_injective {n r : ℕ} :
    Function.Injective (fun (f : Fin n → Fin r) i => Finset.univ.filter (fun k => f k = i)) := by
  intro f g h
  funext k
  have eq : Finset.univ.filter (fun j => f j = f k) =
      Finset.univ.filter (fun j => g j = f k) := congrFun h (f k)
  have hk := (mem_fibers f (f k) k).mpr rfl
  rw [eq] at hk
  exact ((mem_fibers g (f k) k).mp hk).symm

private theorem fibers_partition {d n r : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d))
    (f : Fin n → Fin r) (hf : Function.Surjective f) (z : EuclideanSpace ℝ (Fin d))
    (hz : ∀ i, z ∈ convexHull ℝ (x '' (Finset.univ.filter (fun k => f k = i) : Set (Fin n)))) :
    IsTverbergPartition x (fun i => Finset.univ.filter (fun k => f k = i)) := by
  refine ⟨?_, ?_, ?_, z, hz⟩
  · intro i
    obtain ⟨k, hk⟩ := hf i
    exact ⟨k, (mem_fibers f i k).mpr hk⟩
  · intro i j hij
    apply Finset.disjoint_left.mpr
    intro k hi hj
    exact hij (((mem_fibers f i k).mp hi).symm.trans ((mem_fibers f j k).mp hj))
  · intro k
    exact ⟨f k, (mem_fibers f (f k) k).mpr rfl⟩

private theorem count_partitions {α : Type} [Fintype α] {d n r : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin d))
    (F : α → Fin r → Finset (Fin n)) (hF : Function.Injective F)
    (hparts : ∀ j, IsTverbergPartition x (F j)) :
    Fintype.card α ≤ Set.ncard (tverbergPartitionSet (r := r) x) := by
  classical
  letI : Fintype (tverbergPartitionSet (r := r) x) := Fintype.ofFinite _
  let into (j : α) : tverbergPartitionSet (r := r) x := ⟨F j, hparts j⟩
  rw [Set.ncard_eq_toFinset_card', Set.toFinset_card]
  exact Fintype.card_le_of_injective into (fun _ _ h => hF (congrArg Subtype.val h))

private theorem factorial_of_fibers {d n r : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d))
    (f : Fin n → Fin r) (hf : Function.Surjective f) (z : EuclideanSpace ℝ (Fin d))
    (hz : ∀ i, z ∈ convexHull ℝ (x '' (Finset.univ.filter (fun k => f k = i) : Set (Fin n)))) :
    r.factorial ≤ Set.ncard (tverbergPartitionSet (r := r) x) := by
  classical
  let F (e : Equiv.Perm (Fin r)) (i : Fin r) := Finset.univ.filter (fun k => e (f k) = i)
  have relabelled (e : Equiv.Perm (Fin r)) (i : Fin r) :
      F e i = Finset.univ.filter (fun k => f k = e.symm i) := by
    ext k
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.apply_eq_iff_eq_symm_apply]
  have hi : Function.Injective F := by
    intro e e' h
    apply Equiv.ext
    intro i
    obtain ⟨k, hk⟩ := hf i
    have eqFun : e ∘ f = e' ∘ f := by
      apply fibers_injective
      exact h
    have eq := congrFun eqFun k
    simpa [Function.comp_apply, hk] using eq
  have hc := count_partitions x F hi (fun e => fibers_partition x (e ∘ f)
    (e.surjective.comp hf) z (fun i => by
      change z ∈ convexHull ℝ (x '' (F e i : Set (Fin n)))
      rw [relabelled e i]
      exact hz (e.symm i)))
  simpa only [Fintype.card_perm, Fintype.card_fin] using hc

private theorem one_part {d : ℕ} (x : Fin 1 → EuclideanSpace ℝ (Fin d)) :
    1 ≤ Set.ncard (tverbergPartitionSet (r := 1) x) := by
  have h := factorial_of_fibers x id Function.surjective_id (x 0) (fun i => by
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    exact subset_convexHull ℝ _ ⟨0, (mem_fibers id 0 0).mpr rfl, rfl⟩)
  simpa using h

private theorem dimension_zero (m : ℕ) (x : Fin (m + 1) → EuclideanSpace ℝ (Fin 0)) :
    (m + 1).factorial ≤ Set.ncard (tverbergPartitionSet (r := m + 1) x) := by
  refine factorial_of_fibers x id Function.surjective_id (x 0) ?_
  intro i
  have hi : x 0 = x i := PiLp.ext fun j => Fin.elim0 j
  rw [hi]
  exact subset_convexHull ℝ _ ⟨i, (mem_fibers id i i).mpr rfl, rfl⟩

private theorem mem_convex_between {a b z : EuclideanSpace ℝ (Fin 1)}
    {C : Set (EuclideanSpace ℝ (Fin 1))} (ha : a 0 ≤ z 0) (hb : z 0 ≤ b 0)
    (hC : Convex ℝ C) (haC : a ∈ C) (hbC : b ∈ C) : z ∈ C := by
  by_cases he : a 0 = b 0
  · have hz : z = a := by
      apply PiLp.ext
      intro i
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      linarith
    simpa only [hz] using haC
  · have hpos : 0 < b 0 - a 0 := sub_pos.mpr (lt_of_le_of_ne (ha.trans hb) he)
    let w : ℝ := (z 0 - a 0) / (b 0 - a 0)
    have hw : w ∈ Set.Icc (0 : ℝ) 1 := by
      exact ⟨div_nonneg (sub_nonneg.mpr ha) hpos.le,
        (div_le_iff₀ hpos).mpr (by linarith)⟩
    have hz : z = a + w • (b - a) := by
      apply PiLp.ext
      intro i
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, w]
      rw [div_mul_cancel₀ _ hpos.ne']
      ring
    rw [hz]
    exact hC.add_smul_sub_mem haC hbC hw

private theorem dimension_one (m : ℕ) (x : Fin (m * 2 + 1) → EuclideanSpace ℝ (Fin 1)) :
    (m + 1).factorial * m.factorial ≤ Set.ncard (tverbergPartitionSet (r := m + 1) x) := by
  classical
  let lowerPos (i : Fin m) : Fin (m * 2 + 1) := ⟨i.val, by have := i.isLt; omega⟩
  let medianPos : Fin (m * 2 + 1) := ⟨m, by omega⟩
  let upperPos (i : Fin m) : Fin (m * 2 + 1) := ⟨m + 1 + i.val, by have := i.isLt; omega⟩
  let medianTag (p : Equiv.Perm (Fin m)) (k : Fin (m * 2 + 1)) : Fin (m + 1) :=
    if h : k.val < m then (⟨k.val, h⟩ : Fin m).castSucc
    else if h' : k.val = m then Fin.last m
    else (p.symm ⟨k.val - (m + 1), by have := k.isLt; omega⟩).castSucc
  have tag_lower (p : Equiv.Perm (Fin m)) (i : Fin m) :
      medianTag p (lowerPos i) = i.castSucc := by
    dsimp only [medianTag]
    rw [dif_pos (show (lowerPos i).val < m from i.isLt)]
  have tag_median (p : Equiv.Perm (Fin m)) : medianTag p medianPos = Fin.last m := by
    dsimp only [medianTag]
    rw [dif_neg (show ¬ medianPos.val < m from Nat.lt_irrefl _), dif_pos rfl]
  have tag_upper (p : Equiv.Perm (Fin m)) (i : Fin m) :
      medianTag p (upperPos i) = (p.symm i).castSucc := by
    dsimp only [medianTag]
    have hlt : ¬ (upperPos i).val < m := by dsimp [upperPos]; omega
    have heq : ¬ (upperPos i).val = m := by dsimp [upperPos]; omega
    rw [dif_neg hlt, dif_neg heq]
    refine congrArg (fun j : Fin m => (p.symm j).castSucc) ?_
    apply Fin.ext
    change m + 1 + i.val - (m + 1) = i.val
    omega
  have tag_surjective (p : Equiv.Perm (Fin m)) : Function.Surjective (medianTag p) := by
    intro i
    refine Fin.lastCases (motive := fun j => ∃ k, medianTag p k = j) ?_ ?_ i
    · exact ⟨medianPos, tag_median p⟩
    · exact fun j => ⟨lowerPos j, tag_lower p j⟩
  let s := Tuple.sort fun k => x k 0
  have increasing : Monotone (fun k => x (s k) 0) := Tuple.monotone_sort (fun k => x k 0)
  let Params := Equiv.Perm (Fin (m + 1)) × Equiv.Perm (Fin m)
  let assign (p : Params) (k : Fin (m * 2 + 1)) := p.1 (medianTag p.2 (s.symm k))
  let F (p : Params) (j : Fin (m + 1)) := Finset.univ.filter (fun k => assign p k = j)
  have assign_at (p : Params) (k : Fin (m * 2 + 1)) :
      assign p (s k) = p.1 (medianTag p.2 k) := by
    simp [assign]
  have hinj : Function.Injective F := by
    intro p q eq
    have eqFun : assign p = assign q := by
      apply fibers_injective
      exact eq
    have eqAt (k : Fin (m * 2 + 1)) :
        p.1 (medianTag p.2 k) = q.1 (medianTag q.2 k) := by
      simpa only [assign_at] using congrFun eqFun (s k)
    have hlabel : p.1 = q.1 := by
      apply Equiv.ext
      intro i
      refine Fin.lastCases (motive := fun j => p.1 j = q.1 j) ?_ ?_ i
      · simpa only [tag_median] using eqAt medianPos
      · intro j
        simpa only [tag_lower] using eqAt (lowerPos j)
    have hpair : p.2.symm = q.2.symm := by
      apply Equiv.ext
      intro i
      have h := eqAt (upperPos i)
      simp only [tag_upper, hlabel] at h
      apply Fin.ext
      exact congrArg (fun j : Fin (m + 1) => j.val) (q.1.injective h)
    exact Prod.ext hlabel (congrArg (fun e : Equiv.Perm (Fin m) => e.symm) hpair)
  have hpart (p : Params) : IsTverbergPartition x (F p) := by
    have onto : Function.Surjective (assign p) :=
      p.1.surjective.comp ((tag_surjective p.2).comp s.symm.surjective)
    have hmed (j : Fin (m + 1)) : x (s medianPos) ∈
        convexHull ℝ (x '' (F p (p.1 j) : Set (Fin (m * 2 + 1)))) := by
      refine Fin.lastCases (motive := fun i => x (s medianPos) ∈
        convexHull ℝ (x '' (F p (p.1 i) : Set (Fin (m * 2 + 1))))) ?_ ?_ j
      · apply subset_convexHull ℝ _
        refine ⟨s medianPos, (mem_fibers _ _ _).mpr ?_, rfl⟩
        rw [assign_at, tag_median]
      · intro i
        have hleft : s (lowerPos i) ∈ F p (p.1 i.castSucc) := by
          apply (mem_fibers _ _ _).mpr
          rw [assign_at, tag_lower]
        have hright : s (upperPos (p.2 i)) ∈ F p (p.1 i.castSucc) := by
          apply (mem_fibers _ _ _).mpr
          rw [assign_at, tag_upper, Equiv.symm_apply_apply]
        have hl : lowerPos i ≤ medianPos := by
          change i.val ≤ m
          exact i.isLt.le
        have hr : medianPos ≤ upperPos (p.2 i) := by
          change m ≤ m + 1 + (p.2 i).val
          omega
        exact mem_convex_between (increasing hl) (increasing hr) (convex_convexHull ℝ _)
          (subset_convexHull ℝ _ ⟨_, hleft, rfl⟩)
          (subset_convexHull ℝ _ ⟨_, hright, rfl⟩)
    exact fibers_partition x (assign p) onto (x (s medianPos)) (fun j => by
      simpa only [Equiv.apply_symm_apply] using hmed (p.1.symm j))
  have hcount := count_partitions x F hinj hpart
  simpa only [Params, Fintype.card_prod, Fintype.card_perm, Fintype.card_fin] using hcount

private theorem two_parts (d : ℕ) (x : Fin (d + 2) → EuclideanSpace ℝ (Fin d)) :
    2 ≤ Set.ncard (tverbergPartitionSet (r := 2) x) := by
  classical
  have notIndependent : ¬ AffineIndependent ℝ x := by
    intro h
    have bound := h.card_le_finrank_succ
    rw [Fintype.card_fin] at bound
    have spanBound := Submodule.finrank_le (vectorSpan ℝ (Set.range x))
    rw [finrank_euclideanSpace_fin] at spanBound
    omega
  obtain ⟨I, z, hz0, hz1⟩ := Convex.radon_partition notIndependent
  have hi : I.Nonempty := by
    by_contra hn
    have eq : I = ∅ := Set.not_nonempty_iff_eq_empty.mp hn
    simpa [eq, convexHull_empty] using hz0
  have hic : Iᶜ.Nonempty := by
    by_contra hn
    have eq : Iᶜ = ∅ := Set.not_nonempty_iff_eq_empty.mp hn
    simpa [eq, convexHull_empty] using hz1
  let f (k : Fin (d + 2)) : Fin 2 := if k ∈ I then 0 else 1
  have f0 (k : Fin (d + 2)) : f k = 0 ↔ k ∈ I := by
    by_cases h : k ∈ I <;> simp [f, h]
  have f1 (k : Fin (d + 2)) : f k = 1 ↔ k ∈ Iᶜ := by
    by_cases h : k ∈ I <;> simp [f, h]
  have onto : Function.Surjective f := by
    intro j
    fin_cases j
    · obtain ⟨k, hk⟩ := hi
      exact ⟨k, (f0 k).mpr hk⟩
    · obtain ⟨k, hk⟩ := hic
      exact ⟨k, (f1 k).mpr hk⟩
  have eq0 : (Finset.univ.filter (fun k => f k = 0) : Set (Fin (d + 2))) = I := by
    ext k
    exact (mem_fibers f 0 k).trans (f0 k)
  have eq1 : (Finset.univ.filter (fun k => f k = 1) : Set (Fin (d + 2))) = Iᶜ := by
    ext k
    exact (mem_fibers f 1 k).trans (f1 k)
  have hcount := factorial_of_fibers x f onto z (fun j => by
    fin_cases j
    · change z ∈ convexHull ℝ (x '' (Finset.univ.filter (fun k => f k = 0) : Set (Fin (d + 2))))
      rw [eq0]
      exact hz0
    · change z ∈ convexHull ℝ (x '' (Finset.univ.filter (fun k => f k = 1) : Set (Fin (d + 2))))
      rw [eq1]
      exact hz1)
  exact hcount

def H1 : Prop :=
  ∀ r : ℕ, 3 ≤ r →
    ∀ x : Fin ((r - 1) * (2 + 1) + 1) → EuclideanSpace ℝ (Fin 2),
      r.factorial * (r - 1).factorial ^ 2 ≤
        Set.ncard (tverbergPartitionSet (d := 2) (r := r) x)

def H2 : Prop :=
  ∀ (d r : ℕ), 3 ≤ d → 3 ≤ r →
    ∀ x : Fin ((r - 1) * (d + 1) + 1) → EuclideanSpace ℝ (Fin d),
      r.factorial * (r - 1).factorial ^ d ≤
        Set.ncard (tverbergPartitionSet (d := d) (r := r) x)

theorem main : H1 → H2 → type_of% @OMA.S_sierksma_tverberg_partitions_conjecture.main := by
  intro small large d r hr
  rcases Nat.exists_eq_succ_of_ne_zero (show r ≠ 0 by omega) with ⟨m, rfl⟩
  by_cases hm : m = 0
  · subst m
    change ∀ x : Fin (0 * (d + 1) + 1) → EuclideanSpace ℝ (Fin d),
      (1 : ℕ).factorial * (0 : ℕ).factorial ^ d ≤ Set.ncard (tverbergPartitionSet (r := 1) x)
    rw [show 0 * (d + 1) + 1 = 1 by omega]
    simpa using (one_part (d := d))
  by_cases hm' : m = 1
  · subst m
    change ∀ x : Fin (1 * (d + 1) + 1) → EuclideanSpace ℝ (Fin d),
      (2 : ℕ).factorial * (1 : ℕ).factorial ^ d ≤ Set.ncard (tverbergPartitionSet (r := 2) x)
    rw [show 1 * (d + 1) + 1 = d + 2 by omega]
    simpa using two_parts d
  by_cases hd0 : d = 0
  · subst d
    change ∀ x : Fin (m * 1 + 1) → EuclideanSpace ℝ (Fin 0),
      (m + 1).factorial * m.factorial ^ 0 ≤ Set.ncard (tverbergPartitionSet (r := m + 1) x)
    rw [show m * 1 + 1 = m + 1 by omega]
    simpa using dimension_zero m
  by_cases hd1 : d = 1
  · subst d
    simpa using dimension_one m
  by_cases hd2 : d = 2
  · subst d
    exact small (m + 1) (by omega)
  · exact large d (m + 1) (by omega) (by omega)

end OMA.R_sierksma_tverberg_partitions_conjecture_R1
