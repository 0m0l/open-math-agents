import OMAReductions.R_Erdos142_erdos_142_variants_lower_R48_H1_R2_H1_R1

open scoped Classical

private def nbr {α : Type*} [DecidableEq α]
    (A : Finset α) (E : Finset (α × α)) (v : α) : Finset α :=
  A.filter fun u => u ≠ v ∧ ((v, u) ∈ E ∨ (u, v) ∈ E)

private def deg {α : Type*} [DecidableEq α]
    (A : Finset α) (E : Finset (α × α)) (v : α) : ℕ :=
  (nbr A E v).card

private theorem caro_wei {α : Type*} [DecidableEq α] :
    ∀ (n : ℕ) (A : Finset α) (E : Finset (α × α)), A.card = n →
      ∃ B ⊆ A, (∀ xy ∈ B.offDiag, xy ∉ E) ∧
        ∑ v ∈ A, (1 : ℝ) / (1 + (deg A E v : ℝ)) ≤ (B.card : ℝ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro A E hcard
    rcases A.eq_empty_or_nonempty with rfl | hAne
    · exact ⟨∅, Finset.Subset.refl _, by simp, by simp⟩
    · obtain ⟨v₀, hv₀A, hv₀min⟩ := Finset.exists_min_image A (fun v => deg A E v) hAne
      let S := insert v₀ (nbr A E v₀)
      let A' := A \ S
      have hv₀_not_nbr : v₀ ∉ nbr A E v₀ := by simp [nbr]
      have hSA : S ⊆ A := Finset.insert_subset_iff.mpr ⟨hv₀A, Finset.filter_subset _ _⟩
      have hScard : S.card = 1 + deg A E v₀ := by
        rw [Finset.card_insert_of_notMem hv₀_not_nbr, add_comm, deg]
      have hlt : A'.card < n := by
        rw [← hcard]
        exact Finset.card_lt_card (Finset.sdiff_ssubset hSA ⟨v₀, Finset.mem_insert_self _ _⟩)
      obtain ⟨B', hB'A', hB'indep, hB'sum⟩ := ih A'.card hlt A' E rfl
      refine ⟨insert v₀ B', Finset.insert_subset_iff.mpr ⟨hv₀A, hB'A'.trans Finset.sdiff_subset⟩,
        ?_, ?_⟩
      · rintro ⟨x, y⟩ hxy he
        obtain ⟨hxB, hyB, hne⟩ := Finset.mem_offDiag.mp hxy
        dsimp only at hxB hyB hne
        rcases Finset.mem_insert.mp hxB with hx_eq | hxB' <;>
          rcases Finset.mem_insert.mp hyB with hy_eq | hyB'
        · exact hne (hx_eq.trans hy_eq.symm)
        · have hyA' := hB'A' hyB'
          rw [Finset.mem_sdiff] at hyA'
          exact hyA'.2 (Finset.mem_insert_of_mem
            (Finset.mem_filter.mpr ⟨hyA'.1, by rw [← hx_eq]; exact hne.symm,
              Or.inl (by rw [← hx_eq]; exact he)⟩))
        · have hxA' := hB'A' hxB'
          rw [Finset.mem_sdiff] at hxA'
          exact hxA'.2 (Finset.mem_insert_of_mem
            (Finset.mem_filter.mpr ⟨hxA'.1, by rw [← hy_eq]; exact hne,
              Or.inr (by rw [← hy_eq]; exact he)⟩))
        · exact hB'indep (x, y) (Finset.mem_offDiag.mpr ⟨hxB', hyB', hne⟩) he
      · have hv₀_not_B' : v₀ ∉ B' := fun hv =>
          (Finset.mem_sdiff.mp (hB'A' hv)).2 (Finset.mem_insert_self _ _)
        have hdisj : Disjoint S A' :=
          Finset.disjoint_left.mpr fun _ hx h => (Finset.mem_sdiff.mp h).2 hx
        have hU : S ∪ A' = A := Finset.union_sdiff_of_subset hSA
        have hsplit : ∑ v ∈ A, (1 : ℝ) / (1 + (deg A E v : ℝ)) =
            ∑ v ∈ S, (1 : ℝ) / (1 + (deg A E v : ℝ)) +
            ∑ v ∈ A', (1 : ℝ) / (1 + (deg A E v : ℝ)) := by
          rw [← hU, Finset.sum_union hdisj]
        have hS_le : ∑ v ∈ S, (1 : ℝ) / (1 + (deg A E v : ℝ)) ≤ 1 := by
          calc
            ∑ v ∈ S, (1 : ℝ) / (1 + (deg A E v : ℝ))
                ≤ ∑ _v ∈ S, (1 : ℝ) / (1 + (deg A E v₀ : ℝ)) := by
                  refine Finset.sum_le_sum fun v hv => ?_
                  exact one_div_le_one_div_of_le (by positivity)
                    (by exact_mod_cast Nat.add_le_add_left (hv₀min v (hSA hv)) 1)
            _ = (S.card : ℝ) * ((1 : ℝ) / (1 + (deg A E v₀ : ℝ))) := by simp
            _ = (1 + (deg A E v₀ : ℝ)) / (1 + (deg A E v₀ : ℝ)) := by
                  rw [hScard]; push_cast; ring
            _ = 1 := div_self (by positivity)
        have hA'_le : ∑ v ∈ A', (1 : ℝ) / (1 + (deg A E v : ℝ)) ≤
            ∑ v ∈ A', (1 : ℝ) / (1 + (deg A' E v : ℝ)) := by
          refine Finset.sum_le_sum fun v _ => ?_
          refine one_div_le_one_div_of_le (by positivity) ?_
          have hsub : nbr A' E v ⊆ nbr A E v :=
            Finset.filter_subset_filter _ Finset.sdiff_subset
          exact_mod_cast Nat.add_le_add_left (Finset.card_le_card hsub) 1
        calc
          ∑ v ∈ A, (1 : ℝ) / (1 + (deg A E v : ℝ))
              = ∑ v ∈ S, (1 : ℝ) / (1 + (deg A E v : ℝ)) +
                  ∑ v ∈ A', (1 : ℝ) / (1 + (deg A E v : ℝ)) := hsplit
          _ ≤ 1 + ∑ v ∈ A', (1 : ℝ) / (1 + (deg A' E v : ℝ)) := add_le_add hS_le hA'_le
          _ ≤ 1 + (B'.card : ℝ) := by linarith
          _ = ((insert v₀ B').card : ℝ) := by
                rw [Finset.card_insert_of_notMem hv₀_not_B']; push_cast; ring

private theorem handshaking {α : Type*} [DecidableEq α]
    (A : Finset α) (E : Finset (α × α)) (hEA : E ⊆ A.offDiag) :
    ∑ v ∈ A, deg A E v ≤ 2 * E.card := by
  have hdeg : ∀ v ∈ A, deg A E v ≤
      (E.filter fun e => e.1 = v).card + (E.filter fun e => e.2 = v).card := by
    intro v _
    have hsub : nbr A E v ⊆
        (E.filter fun e => e.1 = v).image Prod.snd ∪
        (E.filter fun e => e.2 = v).image Prod.fst := by
      intro u hu
      obtain ⟨_, _, hmem⟩ := Finset.mem_filter.mp hu
      rcases hmem with hvu | huv
      · exact Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨(v, u), Finset.mem_filter.mpr ⟨hvu, rfl⟩, rfl⟩)
      · exact Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨(u, v), Finset.mem_filter.mpr ⟨huv, rfl⟩, rfl⟩)
    calc
      deg A E v ≤ ((E.filter fun e => e.1 = v).image Prod.snd ∪
          (E.filter fun e => e.2 = v).image Prod.fst).card := Finset.card_le_card hsub
      _ ≤ ((E.filter fun e => e.1 = v).image Prod.snd).card +
          ((E.filter fun e => e.2 = v).image Prod.fst).card := Finset.card_union_le _ _
      _ ≤ (E.filter fun e => e.1 = v).card + (E.filter fun e => e.2 = v).card :=
          Nat.add_le_add Finset.card_image_le Finset.card_image_le
  have hsum1 : ∑ v ∈ A, (E.filter fun e => e.1 = v).card = E.card :=
    (Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (s := E) (t := A)
      fun e he => (Finset.mem_offDiag.mp (hEA he)).1).symm
  have hsum2 : ∑ v ∈ A, (E.filter fun e => e.2 = v).card = E.card :=
    (Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (s := E) (t := A)
      fun e he => (Finset.mem_offDiag.mp (hEA he)).2.1).symm
  calc
    ∑ v ∈ A, deg A E v
        ≤ ∑ v ∈ A, ((E.filter fun e => e.1 = v).card + (E.filter fun e => e.2 = v).card) :=
          Finset.sum_le_sum hdeg
    _ = (∑ v ∈ A, (E.filter fun e => e.1 = v).card) +
        (∑ v ∈ A, (E.filter fun e => e.2 = v).card) := Finset.sum_add_distrib
    _ = 2 * E.card := by rw [hsum1, hsum2, two_mul]

theorem OMA.solution :
    OMA.R_Erdos142_erdos_142_variants_lower_R48_H1_R2_H1_R1.H2 := by
  intro p A E hEA
  obtain ⟨B, hBA, hBindep, hBsum⟩ := caro_wei A.card A E rfl
  refine ⟨B, hBA, hBindep, ?_⟩
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq A
    (fun v => (1 : ℝ) / Real.sqrt (1 + (deg A E v : ℝ)))
    (fun v => Real.sqrt (1 + (deg A E v : ℝ)))
  have hlhs : (∑ v ∈ A, (1 : ℝ) / Real.sqrt (1 + (deg A E v : ℝ)) *
      Real.sqrt (1 + (deg A E v : ℝ))) = (A.card : ℝ) := by
    have h1 : ∀ v ∈ A, (1 : ℝ) / Real.sqrt (1 + (deg A E v : ℝ)) *
        Real.sqrt (1 + (deg A E v : ℝ)) = 1 := fun v _ =>
      div_mul_cancel₀ 1 (Real.sqrt_ne_zero'.mpr (by positivity))
    rw [Finset.sum_congr rfl h1]
    simp
  have hf2 : ∑ v ∈ A, ((1 : ℝ) / Real.sqrt (1 + (deg A E v : ℝ))) ^ 2 =
      ∑ v ∈ A, (1 : ℝ) / (1 + (deg A E v : ℝ)) := by
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [div_pow, one_pow, Real.sq_sqrt (by positivity)]
  have hg2 : ∑ v ∈ A, (Real.sqrt (1 + (deg A E v : ℝ))) ^ 2 =
      (A.card : ℝ) + ∑ v ∈ A, (deg A E v : ℝ) := by
    have h2 : ∀ v ∈ A, (Real.sqrt (1 + (deg A E v : ℝ))) ^ 2 = 1 + (deg A E v : ℝ) :=
      fun v _ => Real.sq_sqrt (by positivity)
    rw [Finset.sum_congr rfl h2, Finset.sum_add_distrib]
    simp
  have hhand : (A.card : ℝ) + ∑ v ∈ A, (deg A E v : ℝ) ≤
      (A.card : ℝ) + 2 * (E.card : ℝ) := by
    have hhs : ∑ v ∈ A, (deg A E v : ℝ) ≤ 2 * (E.card : ℝ) := by
      exact_mod_cast handshaking A E hEA
    linarith
  have hreal : (A.card : ℝ) ^ 2 ≤ (B.card : ℝ) * ((A.card : ℝ) + 2 * (E.card : ℝ)) := by
    rw [hlhs, hf2, hg2] at hcs
    calc
      (A.card : ℝ) ^ 2
          ≤ (∑ v ∈ A, (1 : ℝ) / (1 + (deg A E v : ℝ))) *
              ((A.card : ℝ) + ∑ v ∈ A, (deg A E v : ℝ)) := hcs
      _ ≤ (B.card : ℝ) * ((A.card : ℝ) + 2 * (E.card : ℝ)) :=
          mul_le_mul hBsum hhand (by positivity) (by positivity)
  exact_mod_cast hreal
