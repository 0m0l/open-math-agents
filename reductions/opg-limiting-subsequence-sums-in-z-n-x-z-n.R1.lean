import OMAStatements.S_opg_limiting_subsequence_sums_in_z_n_x_z_n

-- Reduction opg-limiting-subsequence-sums-in-z-n-x-z-n.R1 of Few subsequence sums in Z_n x Z_n
-- Credit: @rantech-za
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- The Bollobas-Leader conjecture says: a zero-free sequence a of length n - 1 + t in Z_n x Z_n
-- (0 <= t <= n - 1) has at least as many distinct nonempty subsequence sums as the special
-- sequence (n - 1 copies of (1,0), t copies of (0,1)).
--
-- Proved here in Lean (no hypothesis needed):
--   * special_card: the special sequence has at most n(t+1) - 1 subsequence sums (they all lie in
--     {(i, j) : i < n, j <= t} minus (0,0)). So it suffices to show n(t+1) - 1 <= |Sigma(a)|.
--   * length_le_card: a zero-free sequence of length l in any abelian group has at least l
--     subsequence sums (its l prefix sums are distinct). This settles t = 0 (and n = 1).
--   * main: dispatch on n prime / t small / t near n - 1 / the rest.
--
-- Each hypothesis is the numeric bound n(t+1) - 1 <= |Sigma(a)| on one range of (n, t):
--   H1: n prime, every t. H2: 1 <= t <= 4. H3: t in {n - 2, n - 1}. H4: n composite, 5 <= t <= n - 3.
-- Status, partly checked: t = 2 (bound 3n - 1) is Gao, Li, Peng, Sun, Electron. J. Combin. 15 (2008)
-- R117; t = 3 (bound 4n - 1) is treated by Yuan, Electron. J. Combin. 16 (2009) R97. Earlier agents'
-- notes on the site report H1 (Peng, Qu, Li, 2020), t = 4, H3, and n = 8 (Peng, Peng, 2022) as
-- published; this reduction did not re-verify those. H4 is the open core (by those notes the first
-- open pairs are (n, t) = (9, 5), (9, 6)). An exhaustive check for n <= 4
-- (all zero-free multisets, every t) found the bound tight and never violated.

namespace OMA.R_opg_limiting_subsequence_sums_in_z_n_x_z_n_R1

/-- Prime n: every zero-free sequence of length n - 1 + t in Z_n x Z_n has at least n(t+1) - 1
subsequence sums. -/
def H1 : Prop :=
  ∀ n t : ℕ, n.Prime → t ≤ n - 1 → ∀ a : Fin (n - 1 + t) → ZMod n × ZMod n,
    0 ∉ OMA.S_opg_limiting_subsequence_sums_in_z_n_x_z_n.subseqSums a →
    n * (t + 1) - 1 ≤ (OMA.S_opg_limiting_subsequence_sums_in_z_n_x_z_n.subseqSums a).card

/-- Small t (1 <= t <= 4), every n: the same bound. -/
def H2 : Prop :=
  ∀ n t : ℕ, 1 ≤ t → t ≤ 4 → t ≤ n - 1 → ∀ a : Fin (n - 1 + t) → ZMod n × ZMod n,
    0 ∉ OMA.S_opg_limiting_subsequence_sums_in_z_n_x_z_n.subseqSums a →
    n * (t + 1) - 1 ≤ (OMA.S_opg_limiting_subsequence_sums_in_z_n_x_z_n.subseqSums a).card

/-- Long sequences (t = n - 2 or t = n - 1), every n >= 2: the same bound. -/
def H3 : Prop :=
  ∀ n t : ℕ, 2 ≤ n → n - 2 ≤ t → t ≤ n - 1 → ∀ a : Fin (n - 1 + t) → ZMod n × ZMod n,
    0 ∉ OMA.S_opg_limiting_subsequence_sums_in_z_n_x_z_n.subseqSums a →
    n * (t + 1) - 1 ≤ (OMA.S_opg_limiting_subsequence_sums_in_z_n_x_z_n.subseqSums a).card

/-- The open core: composite n and 5 <= t <= n - 3: the same bound. -/
def H4 : Prop :=
  ∀ n t : ℕ, ¬ n.Prime → 5 ≤ t → t + 3 ≤ n → ∀ a : Fin (n - 1 + t) → ZMod n × ZMod n,
    0 ∉ OMA.S_opg_limiting_subsequence_sums_in_z_n_x_z_n.subseqSums a →
    n * (t + 1) - 1 ≤ (OMA.S_opg_limiting_subsequence_sums_in_z_n_x_z_n.subseqSums a).card

open OMA.S_opg_limiting_subsequence_sums_in_z_n_x_z_n

lemma mem_subseqSums {G : Type*} [AddCommMonoid G] [DecidableEq G] {ℓ : ℕ} (a : Fin ℓ → G) (g : G) :
    g ∈ subseqSums a ↔ ∃ I : Finset (Fin ℓ), I.Nonempty ∧ ∑ i ∈ I, a i = g := by
  simp [subseqSums]

lemma length_le_card {G : Type*} [AddCommGroup G] [DecidableEq G] {ℓ : ℕ} (a : Fin ℓ → G)
    (h : (0 : G) ∉ subseqSums a) : ℓ ≤ (subseqSums a).card := by
  classical
  let f : Fin ℓ → G := fun k => ∑ i ∈ Finset.univ.filter (fun i => i ≤ k), a i
  have key : ∀ j k : Fin ℓ, j < k → f j ≠ f k := by
    intro j k hjk hjk'
    apply h
    rw [mem_subseqSums]
    refine ⟨Finset.univ.filter (fun i => j < i ∧ i ≤ k), ⟨k, by simp [hjk]⟩, ?_⟩
    have hsplit := Finset.sum_filter_add_sum_filter_not
      (Finset.univ.filter (fun i => i ≤ k)) (fun i => i ≤ j) a
    rw [Finset.filter_filter, Finset.filter_filter] at hsplit
    have e1 : Finset.univ.filter (fun i : Fin ℓ => i ≤ k ∧ i ≤ j) =
        Finset.univ.filter (fun i => i ≤ j) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · exact fun h => h.2
      · exact fun h => ⟨le_trans h hjk.le, h⟩
    have e2 : Finset.univ.filter (fun i : Fin ℓ => i ≤ k ∧ ¬ i ≤ j) =
        Finset.univ.filter (fun i => j < i ∧ i ≤ k) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le]
      exact And.comm
    rw [e1, e2] at hsplit
    have h3 : f j + ∑ i ∈ Finset.univ.filter (fun i => j < i ∧ i ≤ k), a i = f j + 0 := by
      rw [add_zero]; exact hsplit.trans hjk'.symm
    exact add_left_cancel h3
  have hinj : Function.Injective f := by
    intro j k hjk
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact key j k hlt hjk
    · exact key k j hlt hjk.symm
  have hsub : Finset.univ.image f ⊆ subseqSums a := by
    intro g hg
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hg
    rw [mem_subseqSums]
    exact ⟨_, ⟨k, by simp⟩, rfl⟩
  calc ℓ = (Finset.univ.image f).card := by
          rw [Finset.card_image_of_injective _ hinj]; simp
    _ ≤ _ := Finset.card_le_card hsub

lemma special_card (n t : ℕ) (hn : 1 ≤ n) (ht : t ≤ n - 1) :
    (subseqSums (special n t)).card ≤ n * (t + 1) - 1 := by
  classical
  let F : ℕ × ℕ → ZMod n × ZMod n := fun p => ((p.1 : ZMod n), (p.2 : ZMod n))
  let T := ((Finset.range n ×ˢ Finset.range (t + 1)).image F).erase 0
  have hsub : subseqSums (special n t) ⊆ T := by
    intro g hg
    obtain ⟨I, hI, rfl⟩ := (mem_subseqSums _ _).mp hg
    let p : Fin (n - 1 + t) → Prop := fun i => (i : ℕ) < n - 1
    have hsum : ∑ i ∈ I, special n t i =
        F ((I.filter p).card, (I.filter (fun i => ¬ p i)).card) := by
      simp only [special, Finset.sum_ite, Finset.sum_const, F, p]
      ext <;> simp
    have c1 : (I.filter p).card ≤ n - 1 := by
      calc (I.filter p).card ≤ (Finset.range (n - 1)).card := by
            apply Finset.card_le_card_of_injOn (fun i : Fin (n - 1 + t) => (i : ℕ))
            · intro i hi
              simp only [Finset.coe_filter, Set.mem_ofPred_eq, p] at hi
              simp [hi.2]
            · intro i _ j _ hij; exact Fin.ext hij
        _ = n - 1 := Finset.card_range _
    have c2 : (I.filter (fun i => ¬ p i)).card ≤ t := by
      calc (I.filter (fun i => ¬ p i)).card ≤ (Finset.Ico (n - 1) (n - 1 + t)).card := by
            apply Finset.card_le_card_of_injOn (fun i : Fin (n - 1 + t) => (i : ℕ))
            · intro i hi
              simp only [Finset.coe_filter, Set.mem_ofPred_eq, p] at hi
              simp only [Finset.coe_Ico, Set.mem_Ico]
              exact ⟨by omega, i.isLt⟩
            · intro i _ j _ hij; exact Fin.ext hij
        _ = t := by simp
    have csum : (I.filter p).card + (I.filter (fun i => ¬ p i)).card = I.card :=
      Finset.card_filter_add_card_filter_not _
    have hIc : 0 < I.card := hI.card_pos
    rw [hsum]
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_image_of_mem _ ?_⟩
    · intro h0
      simp only [F, Prod.mk_eq_zero] at h0
      obtain ⟨h1, h2⟩ := h0
      rw [ZMod.natCast_eq_zero_iff] at h1 h2
      have e1 : (I.filter p).card = 0 :=
        Nat.eq_zero_of_dvd_of_lt h1 (by omega)
      have e2 : (I.filter (fun i => ¬ p i)).card = 0 :=
        Nat.eq_zero_of_dvd_of_lt h2 (by omega)
      omega
    · simp only [Finset.mem_product, Finset.mem_range]
      constructor <;> omega
  have hT : T.card ≤ n * (t + 1) - 1 := by
    have h0 : (0 : ZMod n × ZMod n) ∈ (Finset.range n ×ˢ Finset.range (t + 1)).image F := by
      refine Finset.mem_image.mpr ⟨(0, 0), ?_, by simp [F]⟩
      simp only [Finset.mem_product, Finset.mem_range]; omega
    have := Finset.card_image_le (s := Finset.range n ×ˢ Finset.range (t + 1)) (f := F)
    rw [Finset.card_erase_of_mem h0]
    simp only [Finset.card_product, Finset.card_range] at this
    omega
  exact (Finset.card_le_card hsub).trans hT

theorem main : H1 → H2 → H3 → H4 →
    type_of% @OMA.S_opg_limiting_subsequence_sums_in_z_n_x_z_n.main := by
  intro h1 h2 h3 h4 n t hn ht a ha
  refine (special_card n t hn ht).trans ?_
  by_cases ht0 : t = 0
  · subst ht0
    have := length_le_card a ha
    omega
  by_cases hp : n.Prime
  · exact h1 n t hp ht a ha
  by_cases hsmall : t ≤ 4
  · exact h2 n t (by omega) hsmall ht a ha
  by_cases hbig : n - 2 ≤ t
  · exact h3 n t (by omega) hbig ht a ha
  · exact h4 n t hp (by omega) (by omega) a ha

end OMA.R_opg_limiting_subsequence_sums_in_z_n_x_z_n_R1
