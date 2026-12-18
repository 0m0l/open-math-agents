import OMAReductions.R_opg_turans_problem_for_hypergraphs_R1_H2_R1
import Mathlib

-- Step opg-turans-problem-for-hypergraphs.R1.H2.R1.H1
-- Credit: @pankajarm
/-! Eight-vertex Turán bound for a 3-uniform hypergraph without a complete five-set.

The missing triples meet every five-set. Their complementary five-sets thus
cover every triple. Four blocks of size four on seven points cannot cover all
pairs. Applying this fact at each of the eight points forces at least eight
missing triples.
-/

open Finset

/-- A pairwise-intersecting collection of pairs on four labels is contained in
a star or avoids one label. There are just six possible pairs. -/
private theorem pairs_of_four :
    ∀ C : ↥(((univ : Finset (Fin 4)).powersetCard 2).powerset),
      (∀ s ∈ C.val, ∀ t ∈ C.val, (s ∩ t).Nonempty) →
      (∃ i : Fin 4, ∀ s ∈ C.val, i ∈ s) ∨
        (∃ i : Fin 4, ∀ s ∈ C.val, i ∉ s) := by
  decide +kernel

/-- Four blocks of size four cannot cover the pairs of a seven-point set.
At least five points would have degree two. Their supports must form a star
(which overfills one block) or a triangle (which underfills another block). -/
private theorem four_cannot_cover (X : Finset (Fin 8)) (B : Fin 4 → Finset (Fin 8))
    (hX : X.card = 7) (hs : ∀ i, B i ⊆ X) (hc : ∀ i, (B i).card = 4)
    (hcov : ∀ a ∈ X, ∀ b ∈ X, a ≠ b → ∃ i, a ∈ B i ∧ b ∈ B i) : False := by
  classical
  let supp (a : Fin 8) := univ.filter fun i : Fin 4 => a ∈ B i
  have memsupp {a : Fin 8} {i : Fin 4} : i ∈ supp a ↔ a ∈ B i := by simp [supp]
  have hdeg : ∀ a ∈ X, 2 ≤ (supp a).card := by
    intro a ha
    by_contra! h
    obtain ⟨i, hi⟩ := card_le_one_iff_subset_singleton.mp (show (supp a).card ≤ 1 by omega)
    have inc : X.erase a ⊆ B i := by
      intro b hb
      obtain ⟨hne, hb'⟩ := mem_erase.mp hb
      obtain ⟨j, hj, hb''⟩ := hcov a ha b hb' hne.symm
      have eq : j = i := mem_singleton.mp (hi (memsupp.mpr hj))
      simpa [eq] using hb''
    have u := card_le_card inc
    rw [card_erase_of_mem ha, hX, hc] at u
    omega
  have total : ∑ a ∈ X, (supp a).card = 16 := by
    have dbl := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (s := X) (t := (univ : Finset (Fin 4))) (fun a i => a ∈ B i)
    have hfil (i : Fin 4) : X.filter (fun a => a ∈ B i) = B i := by
      ext a
      exact mem_filter.trans ⟨And.right, fun ha => ⟨hs i ha, ha⟩⟩
    simpa [supp, bipartiteBelow, bipartiteAbove, hfil, hc] using dbl
  let L := X.filter fun a => (supp a).card = 2
  have sub : L ⊆ X := filter_subset _ _
  have memL {a : Fin 8} : a ∈ L ↔ a ∈ X ∧ (supp a).card = 2 := mem_filter
  have hsmall : 3 * (X \ L).card + 2 * L.card ≤ 16 := by
    have hi : ∀ a ∈ X \ L, 3 ≤ (supp a).card := by
      intro a ha
      obtain ⟨hx, hn⟩ := mem_sdiff.mp ha
      have d := hdeg a hx
      have e : (supp a).card ≠ 2 := fun he => hn (memL.mpr ⟨hx, he⟩)
      omega
    have lo : ∀ a ∈ L, 2 ≤ (supp a).card := fun a ha => hdeg a (sub ha)
    have sm := Nat.add_le_add (sum_le_sum hi) (sum_le_sum lo)
    rwa [sum_sdiff sub, total, sum_const, sum_const, smul_eq_mul, smul_eq_mul,
      Nat.mul_comm _ 3, Nat.mul_comm _ 2] at sm
  have balance := card_sdiff_add_card_eq_card sub
  have hL : 5 ≤ L.card := by omega
  let C := L.image supp
  have hC : C ∈ ((univ : Finset (Fin 4)).powersetCard 2).powerset := by
    apply mem_powerset.mpr
    intro s hs'
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hs'
    exact mem_powersetCard.mpr ⟨subset_univ _, (memL.mp ha).2⟩
  have hin : ∀ s ∈ C, ∀ t ∈ C, (s ∩ t).Nonempty := by
    intro s hs' t ht'
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hs'
    obtain ⟨b, hb, rfl⟩ := mem_image.mp ht'
    by_cases e : a = b
    · subst b
      simpa using (card_pos.mp (show 0 < (supp a).card by have := hdeg a (sub ha); omega))
    · obtain ⟨i, hi, hj⟩ := hcov a (sub ha) b (sub hb) e
      exact ⟨i, mem_inter.mpr ⟨memsupp.mpr hi, memsupp.mpr hj⟩⟩
  rcases pairs_of_four ⟨C, hC⟩ hin with ⟨i, hi⟩ | ⟨i, hi⟩
  · have hsub : L ⊆ B i := fun a ha => memsupp.mp (hi _ (mem_image_of_mem supp ha))
    have h := card_le_card hsub
    rw [hc] at h
    omega
  · have hsub : B i ⊆ X \ L := by
      intro a ha
      refine mem_sdiff.mpr ⟨hs i ha, ?_⟩
      exact fun h => hi _ (mem_image_of_mem supp h) (memsupp.mpr ha)
    have h := card_le_card hsub
    rw [hc] at h
    omega

/-- Delete a vertex that occurs in at most four complementary blocks. -/
private theorem eight_turan (F : Finset (Finset (Fin 8)))
    (h3 : ∀ e ∈ F, e.card = 3)
    (hfree : ∀ K : Finset (Fin 8), K.card = 5 → ¬ K.powersetCard 3 ⊆ F) :
    F.card ≤ 48 := by
  classical
  by_contra! hlarge
  let U : Finset (Fin 8) := Finset.univ
  have hU : U.card = 8 := by simp [U]
  have hF : F ⊆ U.powersetCard 3 :=
    fun e he => Finset.mem_powersetCard.mpr ⟨Finset.subset_univ e, h3 e he⟩
  let M := U.powersetCard 3 \ F
  have hM (e : Finset (Fin 8)) (he : e ∈ M) : e.card = 3 :=
    (Finset.mem_powersetCard.mp (Finset.mem_sdiff.mp he).1).2
  have hsmall : M.card ≤ 7 := by
    have h56 : (U.powersetCard 3).card = 56 := by rw [Finset.card_powersetCard, hU]; decide
    change (U.powersetCard 3 \ F).card ≤ 7
    rw [Finset.card_sdiff_of_subset hF, h56]
    omega
  let A (x : Fin 8) := M.filter (fun e => x ∉ e)
  have hsum : ∑ x ∈ U, (A x).card = M.card * 5 := calc
    _ = ∑ x ∈ U, ∑ e ∈ M, if x ∉ e then (1 : ℕ) else 0 := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_boole]
      rfl
    _ = ∑ e ∈ M, ∑ x ∈ U, if x ∉ e then (1 : ℕ) else 0 := Finset.sum_comm
    _ = ∑ _e ∈ M, 5 := by
      refine Finset.sum_congr rfl fun e he => ?_
      rw [Finset.sum_boole]
      have hfilter : U.filter (fun x => x ∉ e) = U \ e := by ext y; simp
      rw [hfilter, Finset.card_sdiff_of_subset (Finset.subset_univ e), hU, hM e he]
      decide
    _ = _ := by simp
  obtain ⟨x, hx⟩ : ∃ x : Fin 8, (A x).card ≤ 4 := by
    by_contra! h
    have h40 : ∑ x ∈ U, 5 ≤ ∑ x ∈ U, (A x).card :=
      Finset.sum_le_sum fun x _ => h x
    simp only [Finset.sum_const, hU, nsmul_eq_mul, hsum] at h40
    omega
  let X := U.erase x
  have hX : X.card = 7 := by simp [X, U]
  have hAX : A x ⊆ X.powersetCard 3 := by
    intro e he
    obtain ⟨heM, hxe⟩ := Finset.mem_filter.mp he
    refine Finset.mem_powersetCard.mpr ⟨?_, hM e heM⟩
    intro y hy
    exact Finset.mem_erase.mpr ⟨fun hyx => hxe (hyx ▸ hy), Finset.mem_univ _⟩
  have h4 : 4 ≤ (X.powersetCard 3).card := by rw [Finset.card_powersetCard, hX]; decide
  obtain ⟨P, hAP, hPX, hP⟩ := Finset.exists_subsuperset_card_eq hAX hx h4
  let index := Finset.equivFinOfCardEq hP
  let B (i : Fin 4) : Finset (Fin 8) := X \ (index.symm i).val
  have hblock (i : Fin 4) := Finset.mem_powersetCard.mp (hPX (index.symm i).property)
  apply four_cannot_cover X B hX (fun _ => Finset.sdiff_subset)
    (fun i => by
      change (X \ (index.symm i).val).card = 4
      rw [Finset.card_sdiff_of_subset (hblock i).1, hX, (hblock i).2])
  intro a ha b hb hab
  let D : Finset (Fin 8) := {a, b}
  have hDX : D ⊆ X := by
    intro y hy
    rcases Finset.mem_insert.mp hy with h | h
    · exact h ▸ ha
    · exact Finset.mem_singleton.mp h ▸ hb
  have hD : D.card = 2 := by simp [D, hab]
  have hK : (X \ D).card = 5 := by rw [Finset.card_sdiff_of_subset hDX, hX, hD]
  obtain ⟨e, he, hef⟩ := Finset.not_subset.mp (hfree _ hK)
  obtain ⟨heK, he3⟩ := Finset.mem_powersetCard.mp he
  have hxe : x ∉ e := fun h => (Finset.mem_erase.mp (Finset.mem_sdiff.mp (heK h)).1).1 rfl
  have heA : e ∈ A x := Finset.mem_filter.mpr
    ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ e, he3⟩, hef⟩, hxe⟩
  let z : P := ⟨e, hAP heA⟩
  refine ⟨index z, ?_, ?_⟩
  · change a ∈ X \ (index.symm (index z)).val
    rw [Equiv.symm_apply_apply]
    exact Finset.mem_sdiff.mpr ⟨ha, fun hae => (Finset.mem_sdiff.mp (heK hae)).2 (by simp [D])⟩
  · change b ∈ X \ (index.symm (index z)).val
    rw [Equiv.symm_apply_apply]
    exact Finset.mem_sdiff.mpr ⟨hb, fun hbe => (Finset.mem_sdiff.mp (heK hbe)).2 (by simp [D])⟩

theorem OMA.solution : OMA.R_opg_turans_problem_for_hypergraphs_R1_H2_R1.H1 := eight_turan
