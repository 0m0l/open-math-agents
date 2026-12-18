import OMAStatements.S_mo_422483

open OMA.S_mo_422483 Finset Filter Topology
open scoped BigOperators

namespace SparseAssignmentProof

private def conflict {n : ℕ} (a b : Cell n) : Prop :=
  (a.1 = b.1 ∧ a.2 ≠ b.2) ∨ (a.1 ≠ b.1 ∧ a.2 = b.2)

private instance {n : ℕ} (a b : Cell n) : Decidable (conflict a b) :=
  inferInstanceAs (Decidable ((_ ∧ _) ∨ (_ ∧ _)))

private theorem conflict_symm {n : ℕ} {a b : Cell n} :
    conflict a b → conflict b a
  | .inl ⟨h, h'⟩ => .inl ⟨h.symm, Ne.symm h'⟩
  | .inr ⟨h, h'⟩ => .inr ⟨Ne.symm h, h'.symm⟩

private theorem not_conflict_self {n : ℕ} (a : Cell n) : ¬conflict a a := by
  simp [conflict]

private def adjacent {m n : ℕ} (z : Placement m n) (i : Fin m) : Finset (Fin m) :=
  univ.filter fun j => conflict (z i) (z j)

private noncomputable def edges {m n : ℕ} (z : Placement m n) : Finset (Finset (Fin m)) := by
  classical
  exact (univ.powersetCard 2).filter fun e => ∃ i ∈ e, ∃ j ∈ e, conflict (z i) (z j)

private def wedgeCount {m n : ℕ} (z : Placement m n) : ℕ :=
  ∑ i, ((adjacent z i).card).choose 2

private theorem pair_mem {m n : ℕ} {z : Placement m n} {i j : Fin m}
    (hc : conflict (z i) (z j)) : {i, j} ∈ edges z := by
  classical
  have hij : i ≠ j := fun h => not_conflict_self (z i) (h ▸ hc)
  exact mem_filter.mpr
    ⟨mem_powersetCard.mpr ⟨subset_univ _, card_eq_two.mpr ⟨i, j, hij, rfl⟩⟩,
      i, by simp, j, by simp, hc⟩

private theorem edge_card {m n : ℕ} {z : Placement m n} {e : Finset (Fin m)}
    (he : e ∈ edges z) : e.card = 2 :=
  (mem_powersetCard.mp (mem_filter.mp he).1).2

private theorem edge_cases {m n : ℕ} {z : Placement m n} {e : Finset (Fin m)}
    (he : e ∈ edges z) : ∃ i j, conflict (z i) (z j) ∧ e = {i, j} := by
  classical
  obtain ⟨i, hi, j, hj, hc⟩ := (mem_filter.mp he).2
  have hij : i ≠ j := fun h => not_conflict_self (z i) (h ▸ hc)
  have hs : {i, j} ⊆ e := by
    intro k hk
    simp only [mem_insert, mem_singleton] at hk
    rcases hk with rfl | rfl
    · exact hi
    · exact hj
  exact ⟨i, j, hc, (eq_of_subset_of_card_le hs
    (by rw [edge_card he, card_eq_two.mpr ⟨i, j, hij, rfl⟩])).symm⟩

private theorem extend {m n : ℕ} (z : Placement m n) (s : Finset (Fin m))
    (h : ∀ i ∈ s, ∀ j ∈ s, ¬conflict (z i) (z j)) :
    ∃ π : Equiv.Perm (Fin n), s ⊆ selected z π := by
  let cells := s.image z
  let row (a : cells) := a.val.1
  let col (a : cells) := a.val.2
  have hc (a b : cells) : ¬conflict a.val b.val := by
    obtain ⟨i, hi, hi'⟩ := mem_image.mp a.property
    obtain ⟨j, hj, hj'⟩ := mem_image.mp b.property
    rw [← hi', ← hj']
    exact h i hi j hj
  have hr : Function.Injective row := by
    intro a b he
    apply Subtype.ext
    apply Prod.ext he
    exact not_not.mp (fun hne => hc a b (.inl ⟨he, hne⟩))
  have hl : Function.Injective col := by
    intro a b he
    apply Subtype.ext
    apply Prod.ext _ he
    exact not_not.mp (fun hne => hc a b (.inr ⟨hne, he⟩))
  obtain ⟨π, hπ⟩ := Equiv.Perm.exists_extending_pair row col hr hl
  exact ⟨π, fun i hi => mem_filter.mpr ⟨mem_univ _, hπ ⟨z i, mem_image_of_mem z hi⟩⟩⟩

private theorem selected_compatible {m n : ℕ} {z : Placement m n}
    (π : Equiv.Perm (Fin n)) {i j : Fin m} (hi : i ∈ selected z π)
    (hj : j ∈ selected z π) (hc : conflict (z i) (z j)) : False := by
  have he := (mem_filter.mp hi).2
  have he' := (mem_filter.mp hj).2
  rcases hc with ⟨hr, hne⟩ | ⟨hne, hl⟩
  · exact hne (he.symm.trans ((congrArg π hr).trans he'))
  · exact hne (π.injective (he.trans (hl.trans he'.symm)))

private theorem choose_two_ge {d : ℕ} (h : d ≠ 0) : d ≤ 1 + d.choose 2 := by
  cases d with
  | zero => contradiction
  | succ d =>
    cases d with
    | zero => decide
    | succ d =>
      rw [Nat.choose_succ_succ, Nat.choose_one_right]
      omega

private theorem deterministic_lower {m n : ℕ} (z : Placement m n) :
    ((edges z).card : ℝ) - (wedgeCount z : ℝ) ≤ (m : ℝ) - optimalScore z := by
  classical
  have h_nonempty : (univ : Finset (Equiv.Perm (Fin n))).Nonempty :=
    ⟨Equiv.refl _, mem_univ _⟩
  obtain ⟨π, -, hπ⟩ := exists_mem_eq_sup univ h_nonempty
    (fun π : Equiv.Perm (Fin n) => (selected z π).card)
  let removed : Finset (Fin m) := univ \ selected z π
  let incident (i : Fin m) : Finset (Finset (Fin m)) := (adjacent z i).image fun j => {i, j}
  have hs : edges z ⊆ removed.biUnion incident := by
    intro e he
    obtain ⟨i, j, hc, rfl⟩ := edge_cases he
    have hAdj : j ∈ adjacent z i := mem_filter.mpr ⟨mem_univ _, hc⟩
    have hii : {i, j} ∈ incident i := by
      simp only [incident, mem_image]
      exact ⟨j, hAdj, rfl⟩
    by_cases hi : i ∈ selected z π
    · have hj : j ∉ selected z π := fun hj => selected_compatible π hi hj hc
      have hAdj' : i ∈ adjacent z j := mem_filter.mpr ⟨mem_univ _, conflict_symm hc⟩
      have hjj : {j, i} ∈ incident j := by
        simp only [incident, mem_image]
        exact ⟨i, hAdj', rfl⟩
      exact mem_biUnion.mpr ⟨j, mem_sdiff.mpr ⟨mem_univ _, hj⟩,
        by simpa only [pair_comm] using hjj⟩
    · exact mem_biUnion.mpr ⟨i, mem_sdiff.mpr ⟨mem_univ _, hi⟩, hii⟩
  have h_inc (i : Fin m) : (incident i).card ≤ 1 + ((adjacent z i).card).choose 2 := by
    refine card_image_le.trans ?_
    by_cases hi : (adjacent z i).card = 0
    · simp [hi]
    · exact choose_two_ge hi
  have hsum : (edges z).card ≤ removed.card + wedgeCount z := calc
    (edges z).card ≤ (removed.biUnion incident).card := card_le_card hs
    _ ≤ ∑ i ∈ removed, (incident i).card := card_biUnion_le
    _ ≤ ∑ i ∈ removed, (1 + ((adjacent z i).card).choose 2) :=
      sum_le_sum fun i _ => h_inc i
    _ ≤ removed.card + wedgeCount z := by
      simp only [sum_add_distrib, sum_const, smul_eq_mul, mul_one]
      exact Nat.add_le_add_left (sum_le_sum_of_subset (subset_univ _)) _
  have hremoved : removed.card + optimalScore z = m := by
    change removed.card + univ.sup (fun π : Equiv.Perm (Fin n) => (selected z π).card) = m
    rw [hπ]
    simpa [removed] using card_sdiff_add_card_eq_card (subset_univ (selected z π))
  have hr : (removed.card : ℝ) + (optimalScore z : ℝ) = (m : ℝ) := by exact_mod_cast hremoved
  have hbound : ((edges z).card : ℝ) ≤ (removed.card : ℝ) + (wedgeCount z : ℝ) := by
    exact_mod_cast hsum
  linarith

private theorem deterministic_upper {m n : ℕ} (z : Placement m n) :
    (m : ℝ) - optimalScore z ≤ ((edges z).card : ℝ) := by
  classical
  let endpoint (e : {e // e ∈ edges z}) : Fin m :=
    e.val.min' (by
      have hc : e.val.card = 2 := edge_card e.property
      exact card_pos.mp (by omega))
  let removed := (edges z).attach.image endpoint
  let kept : Finset (Fin m) := univ \ removed
  have hkept : ∀ i ∈ kept, ∀ j ∈ kept, ¬conflict (z i) (z j) := by
    intro i hi j hj hc
    let e : {e // e ∈ edges z} := ⟨{i, j}, pair_mem hc⟩
    have h1 : endpoint e ∈ removed := mem_image_of_mem _ (mem_attach _ e)
    have h2 : endpoint e ∈ ({i, j} : Finset (Fin m)) := min'_mem _ _
    rcases mem_insert.mp h2 with hh | hh
    · exact (mem_sdiff.mp hi).2 (hh ▸ h1)
    · have hh' := mem_singleton.mp hh
      exact (mem_sdiff.mp hj).2 (hh' ▸ h1)
  obtain ⟨π, hπ⟩ := extend z kept hkept
  have hπle : (selected z π).card ≤ optimalScore z := by
    unfold optimalScore
    exact le_sup (f := fun σ => (selected z σ).card) (mem_univ π)
  have hle : kept.card ≤ optimalScore z := (card_le_card hπ).trans hπle
  have hr : removed.card ≤ (edges z).card := by
    simpa [removed] using (card_image_le (f := endpoint) (s := (edges z).attach))
  have hpart : kept.card + removed.card = m := by
    simpa [kept] using card_sdiff_add_card_eq_card (subset_univ removed)
  have hbound : m ≤ optimalScore z + (edges z).card := by omega
  have hb : (m : ℝ) ≤ (optimalScore z : ℝ) + ((edges z).card : ℝ) := by exact_mod_cast hbound
  linarith

private theorem mean_mono {m n : ℕ} {f g : Placement m n → ℝ} (h : ∀ z, f z ≤ g z) :
    mean f ≤ mean g := by
  unfold mean
  exact div_le_div_of_nonneg_right (sum_le_sum fun z _ => h z) (by positivity)

private theorem mean_sub {m n : ℕ} (f g : Placement m n → ℝ) :
    mean (fun z => f z - g z) = mean f - mean g := by
  unfold mean
  rw [sum_sub_distrib, sub_div]

private theorem mean_sum {m n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Placement m n → ℝ) :
    mean (fun z => ∑ i ∈ s, f i z) = ∑ i ∈ s, mean (f i) := by
  unfold mean
  rw [sum_comm]
  simp only [div_eq_mul_inv, sum_mul]

private def ind (p : Prop) [Decidable p] : ℝ := if p then 1 else 0

private noncomputable def cellMean {n : ℕ} (f : Cell n → ℝ) : ℝ :=
  (∑ a, f a) / (Fintype.card (Cell n) : ℝ)

private theorem cellMean_const_one {n : ℕ} (hn : 0 < n) :
    cellMean (fun _ : Cell n => 1) = 1 := by
  simp [cellMean, Nat.ne_of_gt hn]

private theorem cellMean_indicator_eq {n : ℕ} (a : Cell n) :
    cellMean (fun b => ind (b = a)) = 1 / (Fintype.card (Cell n) : ℝ) := by
  unfold cellMean
  congr 1
  simp [ind]

private theorem cellMean_conflict {n : ℕ} (a : Cell n) :
    cellMean (fun b => ind (conflict a b)) = conflictProb n := by
  let sameRow : Finset (Cell n) := {a.1} ×ˢ (univ.erase a.2)
  let sameCol : Finset (Cell n) := (univ.erase a.1) ×ˢ {a.2}
  have hf : univ.filter (conflict a) = sameRow ∪ sameCol := by
    ext b
    simp only [sameRow, sameCol, mem_filter, mem_univ, true_and, mem_union, mem_product,
      mem_singleton, mem_erase]
    unfold conflict
    aesop
  have hd : Disjoint sameRow sameCol := by
    refine disjoint_left.mpr ?_
    intro b hb hb'
    exact (mem_erase.mp (mem_product.mp hb').1).1 (mem_singleton.mp (mem_product.mp hb).1)
  have hnrows : sameRow.card = n - 1 := by simp [sameRow]
  have hncols : sameCol.card = n - 1 := by simp [sameCol]
  unfold cellMean conflictProb
  rw [show (∑ b : Cell n, ind (conflict a b)) = ((univ.filter (conflict a)).card : ℝ)
    from sum_boole (conflict a) univ]
  rw [hf, card_union_of_disjoint hd, hnrows, hncols, Nat.cast_add,
    Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, pow_two, two_mul]

private theorem cell_product_mean {m n : ℕ} (f : Fin m → Cell n → ℝ) :
    mean (fun z => ∏ i, f i (z i)) = ∏ i, cellMean (f i) := by
  have h := prod_univ_sum (fun _ : Fin m => (univ : Finset (Cell n))) f
  simp only [Fintype.piFinset_univ] at h
  unfold mean cellMean
  rw [← h, prod_div_distrib]
  simp only [Placement, Fintype.card_pi, Nat.cast_prod]

private theorem conditional_conflicts {m n : ℕ} (hn : 0 < n) (k : Fin m) (s : Finset (Fin m))
    (hk : k ∉ s) (a : Cell n) :
    mean (fun z => ind (z k = a) * ∏ i ∈ s, ind (conflict a (z i))) =
      (1 / (Fintype.card (Cell n) : ℝ)) * conflictProb n ^ s.card := by
  let g (i : Fin m) (b : Cell n) := if i = k then ind (b = a) else ind (conflict a b)
  let f (i : Fin m) (b : Cell n) := if i ∈ insert k s then g i b else 1
  have hprod (z : Placement m n) :
      (∏ i, f i (z i)) = ind (z k = a) * ∏ i ∈ s, ind (conflict a (z i)) := by
    simp only [f, Fintype.prod_ite_mem, prod_insert hk, g, if_true]
    congr 1
    apply prod_congr rfl
    intro i hi
    have hne : i ≠ k := fun h => hk (h ▸ hi)
    simp only [if_neg hne]
  rw [show (fun z => ind (z k = a) * ∏ i ∈ s, ind (conflict a (z i))) =
      (fun z => ∏ i, f i (z i)) from funext fun z => (hprod z).symm,
    cell_product_mean]
  have hmean (i : Fin m) : cellMean (f i) =
      if i ∈ insert k s then cellMean (g i) else 1 := by
    by_cases hi : i ∈ insert k s
    · simp only [f, if_pos hi]
    · simp only [f, if_neg hi, cellMean_const_one hn]
  simp only [hmean, Fintype.prod_ite_mem, prod_insert hk, g, if_true, cellMean_indicator_eq]
  congr 1
  rw [← prod_const]
  apply prod_congr rfl
  intro i hi
  have hne : i ≠ k := fun h => hk (h ▸ hi)
  simp only [if_neg hne, cellMean_conflict]

private theorem mean_conflicts {m n : ℕ} (hn : 0 < n) (k : Fin m) (s : Finset (Fin m))
    (hk : k ∉ s) :
    mean (fun z : Placement m n => ∏ i ∈ s, ind (conflict (z k) (z i))) = conflictProb n ^ s.card := by
  have hprod (z : Placement m n) : (∏ i ∈ s, ind (conflict (z k) (z i))) =
      ∑ a : Cell n, ind (z k = a) * ∏ i ∈ s, ind (conflict a (z i)) := by
    simp [ind]
  rw [show (fun z : Placement m n => ∏ i ∈ s, ind (conflict (z k) (z i))) =
    (fun z => ∑ a : Cell n, ind (z k = a) * ∏ i ∈ s, ind (conflict a (z i))) from funext hprod,
    mean_sum]
  simp only [conditional_conflicts hn k s hk, sum_const, nsmul_eq_mul, card_univ]
  have hc : (Fintype.card (Cell n) : ℝ) ≠ 0 := by simp [Nat.ne_of_gt hn]
  field_simp

private theorem mean_edge_count {m n : ℕ} (hn : 0 < n) :
    mean (fun z : Placement m n => ((edges z).card : ℝ)) =
      (m.choose 2 : ℝ) * conflictProb n := by
  classical
  let pairs := (univ : Finset (Fin m)).powersetCard 2
  have hsum (z : Placement m n) : ((edges z).card : ℝ) =
      ∑ e ∈ pairs, ind (∃ i ∈ e, ∃ j ∈ e, conflict (z i) (z j)) := by
    exact (sum_boole _ _).symm
  rw [show (fun z : Placement m n => ((edges z).card : ℝ)) = _ from funext hsum, mean_sum]
  calc
    _ = ∑ _e ∈ pairs, conflictProb n := by
      apply sum_congr rfl
      intro e he
      obtain ⟨i, j, hij, rfl⟩ := card_eq_two.mp (mem_powersetCard.mp he).2
      have h_event (z : Placement m n) :
          (∃ k ∈ ({i, j} : Finset (Fin m)), ∃ l ∈ ({i, j} : Finset (Fin m)),
            conflict (z k) (z l)) ↔ conflict (z i) (z j) := by
        simp only [mem_insert, mem_singleton, exists_eq_or_imp, exists_eq_left,
          not_conflict_self, false_or, or_false]
        exact ⟨fun h => h.elim id conflict_symm, Or.inl⟩
      simp_rw [h_event]
      simpa using mean_conflicts hn i {j} (by simpa using hij)
    _ = _ := by simp [pairs, nsmul_eq_mul]

private theorem mean_wedge_count {m n : ℕ} (hn : 0 < n) :
    mean (fun z : Placement m n => (wedgeCount z : ℝ)) =
      (m : ℝ) * ((m - 1).choose 2 : ℝ) * conflictProb n ^ 2 := by
  classical
  have hsum (z : Placement m n) (k : Fin m) :
      (((adjacent z k).card).choose 2 : ℝ) =
        ∑ e ∈ (univ.erase k).powersetCard 2, ∏ i ∈ e, ind (conflict (z k) (z i)) := by
    have hfilter : ((univ.erase k).powersetCard 2).filter
        (fun e => ∀ i ∈ e, conflict (z k) (z i)) = (adjacent z k).powersetCard 2 := by
      ext e
      simp only [mem_filter, mem_powersetCard]
      constructor
      · intro h
        exact ⟨fun i hi => mem_filter.mpr ⟨mem_univ _, h.2 i hi⟩, h.1.2⟩
      · intro h
        refine ⟨⟨fun i hi => mem_erase.mpr ⟨?_, mem_univ _⟩, h.2⟩,
          fun i hi => (mem_filter.mp (h.1 hi)).2⟩
        have hc := (mem_filter.mp (h.1 hi)).2
        exact fun he => not_conflict_self (z k) (he ▸ hc)
    have hprod (e : Finset (Fin m)) :
        (∏ i ∈ e, ind (conflict (z k) (z i))) = ind (∀ i ∈ e, conflict (z k) (z i)) := by
      simp [ind, prod_ite_zero]
    simp_rw [hprod, ind]
    rw [sum_boole, hfilter, card_powersetCard]
  simp only [wedgeCount, Nat.cast_sum]
  simp_rw [hsum]
  rw [mean_sum]
  calc
    _ = ∑ k : Fin m, ∑ _e ∈ (univ.erase k).powersetCard 2, conflictProb n ^ 2 := by
      apply sum_congr rfl
      intro k _
      rw [mean_sum]
      apply sum_congr rfl
      intro e he
      obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp he
      have hk : k ∉ e := fun hi => notMem_erase k univ (hsub hi)
      rw [mean_conflicts hn k e hk, hcard]
    _ = _ := by simp [nsmul_eq_mul, mul_assoc]

theorem bounds (m n : ℕ) (hn : 0 < n) :
    (m.choose 2 : ℝ) * conflictProb n -
        (m : ℝ) * ((m - 1).choose 2 : ℝ) * conflictProb n ^ 2
      ≤ mean (fun z : Placement m n => (m : ℝ) - optimalScore z) ∧
      mean (fun z : Placement m n => (m : ℝ) - optimalScore z)
        ≤ (m.choose 2 : ℝ) * conflictProb n := by
  have hlow := mean_mono (m := m) (n := n) deterministic_lower
  have hupp := mean_mono (m := m) (n := n) deterministic_upper
  rw [mean_sub, mean_edge_count hn, mean_wedge_count hn] at hlow
  rw [mean_edge_count hn] at hupp
  exact ⟨hlow, hupp⟩

private theorem cast_choose_two (k : ℕ) (hk : 1 ≤ k) :
    (k.choose 2 : ℝ) = (k : ℝ) * ((k : ℝ) - 1) / 2 := by
  have h : k.choose 2 * 2 = k * (k - 1) := by
    rw [Nat.choose_two_right, Nat.div_two_mul_two_of_even (Nat.even_mul_pred_self k)]
  have hr : (k.choose 2 : ℝ) * 2 = (k : ℝ) * (↑(k - 1 : ℕ) : ℝ) := by exact_mod_cast h
  rw [Nat.cast_sub hk, Nat.cast_one] at hr
  linarith

private theorem normalized_bounds (m n : ℕ) (hm : 2 ≤ m) (hn : 1 ≤ n) :
    1 - (n : ℝ)⁻¹ - 2 * ((m : ℝ) / (n : ℝ)) ≤ normalizedLoss m n ∧
    normalizedLoss m n ≤ 1 := by
  let base := (m : ℝ) * ((m : ℝ) - 1) / (n : ℝ)
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hbase : 0 < base := div_pos (mul_pos (by linarith) (by linarith)) hnR
  have hq : conflictProb n = 2 * ((n : ℝ) - 1) / (n : ℝ) ^ 2 := by
    unfold conflictProb
    rw [Nat.cast_sub hn, Nat.cast_one]
  have hq0 : 0 ≤ conflictProb n := by unfold conflictProb; positivity
  have hqle : conflictProb n ≤ 2 / (n : ℝ) := by
    rw [hq]
    apply (div_le_iff₀ (pow_pos hnR 2)).mpr
    rw [pow_two, ← mul_assoc, div_mul_cancel₀ _ hnR.ne']
    linarith
  have hfirst : (m.choose 2 : ℝ) * conflictProb n = base * (1 - (n : ℝ)⁻¹) := by
    rw [cast_choose_two m (by omega), hq]
    dsimp [base]
    field_simp
  have hm1 : 1 ≤ m - 1 := by omega
  have hc : ((m - 1).choose 2 : ℝ) = ((m : ℝ) - 1) * ((m : ℝ) - 2) / 2 := by
    rw [cast_choose_two _ hm1, Nat.cast_sub (show 1 ≤ m by omega), Nat.cast_one]
    ring
  have hw : (m : ℝ) * ((m - 1).choose 2 : ℝ) * conflictProb n ^ 2 ≤
      base * (2 * ((m : ℝ) / (n : ℝ))) := calc
    _ ≤ (m : ℝ) * ((m - 1).choose 2 : ℝ) * (2 / (n : ℝ)) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq0 hqle 2) (by positivity)
    _ = base * (2 * (((m : ℝ) - 2) / (n : ℝ))) := by
      rw [hc]
      dsimp [base]
      field_simp
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hbase.le
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact div_le_div_of_nonneg_right (by linarith) hnR.le
  obtain ⟨hl, hu⟩ := bounds m n (by omega)
  change _ ≤ _ / base ∧ _ / base ≤ _
  constructor
  · apply (le_div_iff₀ hbase).mpr
    rw [hfirst] at hl
    calc
      _ = base * (1 - (n : ℝ)⁻¹) - base * (2 * ((m : ℝ) / (n : ℝ))) := by ring
      _ ≤ _ := (sub_le_sub_left hw _).trans hl
  · apply (div_le_iff₀ hbase).mpr
    rw [hfirst] at hu
    refine hu.trans ?_
    rw [one_mul]
    exact mul_le_of_le_one_right hbase.le (by linarith [inv_nonneg.mpr hnR.le])

theorem weak_sparse_loss_limit (m : ℕ → ℕ)
    (hm : Tendsto (fun n : ℕ => (m n : ℝ) / (n : ℝ)) atTop (𝓝 0))
    (hm2 : ∀ᶠ n in atTop, 2 ≤ m n) :
    Tendsto (fun n => normalizedLoss (m n) n) atTop (𝓝 1) := by
  have hinv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have ht : Tendsto (fun n : ℕ => (1 : ℝ) - (n : ℝ)⁻¹ - 2 * ((m n : ℝ) / n))
      atTop (𝓝 1) := by
    have hl := (tendsto_const_nhds (x := (1 : ℝ))).sub hinv
    have hm' := (tendsto_const_nhds (x := (2 : ℝ))).mul hm
    simpa using hl.sub hm'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ht tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℕ), hm2] with n hn hm2'
    exact (normalized_bounds (m n) n hm2' hn).1
  · filter_upwards [eventually_ge_atTop (1 : ℕ), hm2] with n hn hm2'
    exact (normalized_bounds (m n) n hm2' hn).2

end SparseAssignmentProof

theorem OMA.solution : type_of% @OMA.S_mo_422483.main :=
  ⟨SparseAssignmentProof.bounds, SparseAssignmentProof.weak_sparse_loss_limit⟩
