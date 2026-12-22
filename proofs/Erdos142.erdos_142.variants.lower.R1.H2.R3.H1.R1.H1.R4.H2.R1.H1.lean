import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R4_H2_R1

open Finset

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R4_H2_R1.H1 := by
  classical
  intro k p L M hp hk hL hLp hmax A
  have : Fact p.Prime := ⟨hp⟩
  let C := (univ : Finset (ZMod p)) ×ˢ (univ.erase (0 : ZMod p))
  let F (u : ZMod p × ZMod p) : Finset ℕ := (Icc 1 L).filter (fun i : ℕ => u.1 + (i : ZMod p) * u.2 ∈ A)
  let P := univ.filter fun u : ZMod p × ZMod p => u.2 ≠ 0 ∧
    ∀ i : Fin k, u.1 + (i.val : ZMod p) * u.2 ∈ A
  let Bad := C.filter fun u => ¬ (∀ a d : ℕ, 0 < d → ∃ i : Fin k, a + i.val * d ∉ F u)
  have shift (c : ZMod p) : (∑ x : ZMod p, if x + c ∈ A then 1 else 0) = A.card := by
    rw [Fintype.sum_equiv (Equiv.addRight c) (fun x => if x + c ∈ A then 1 else 0)
      (fun x => if x ∈ A then 1 else 0) (fun _ => rfl), sum_boole]
    simp
  have mass : ∑ u ∈ C, (F u).card = (p - 1) * (L * A.card) := by
    simp only [C, F, card_filter, sum_product]
    rw [sum_comm]
    calc
      _ = ∑ _y ∈ (univ : Finset (ZMod p)).erase 0, L * A.card := by
        apply sum_congr rfl
        intro y _
        rw [sum_comm]
        simp [shift, Nat.card_Icc, smul_eq_mul]
      _ = _ := by simp [card_erase_of_mem, ZMod.card]
  have cc : C.card = p * (p - 1) := by simp [C, card_erase_of_mem, ZMod.card]
  have bound u (hu : u ∈ C) : (F u).card ≤ M + (if u ∈ Bad then L else 0) := by
    by_cases hb : u ∈ Bad
    · have hcard : (F u).card ≤ L := by
        simpa [F, Nat.card_Icc] using card_filter_le (Icc 1 L) (fun i : ℕ => u.1 + (i : ZMod p) * u.2 ∈ A)
      simp only [if_pos hb]
      exact hcard.trans (Nat.le_add_left L M)
    · have hq : ∀ a d : ℕ, 0 < d → ∃ i : Fin k, a + i.val * d ∉ F u := by
        have hnb : ¬ ¬ (∀ a d : ℕ, 0 < d → ∃ i : Fin k, a + i.val * d ∉ F u) := by
          intro hn
          exact hb (mem_filter.2 ⟨hu, hn⟩)
        exact Classical.not_not.mp hnb
      have hcard := hmax (F u) (filter_subset _ _) hq
      simp only [if_neg hb, add_zero]
      exact hcard.trans (Nat.le_add_right M 0)
  have ifsum : (∑ x ∈ C, if x ∈ Bad then L else 0) = L * Bad.card := by
    rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.2 (filter_subset _ _), sum_const, nsmul_eq_mul, mul_comm]
    rfl
  have large := sum_le_sum bound
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, ifsum, mass, cc] at large
  have W (u : {u // u ∈ Bad}) : ∃ a d : ℕ,
      a ∈ Icc 1 L ∧ d ∈ Icc 1 L ∧ ∀ i : Fin k, a + i.val * d ∈ F u.val := by
    have hb := (mem_filter.1 u.property).2
    push_neg at hb
    obtain ⟨a, d, hdpos, hall⟩ := hb
    have haI : a ∈ Icc 1 L := by
      simpa using (mem_filter.1 (hall ⟨0, by omega⟩)).1
    have h1I : a + 1 * d ∈ Icc 1 L := (mem_filter.1 (hall ⟨1, by omega⟩)).1
    have h0mem := haI
    have h1mem := h1I
    simp at h0mem h1mem
    have hdI : d ∈ Icc 1 L := by
      exact mem_Icc.2 ⟨hdpos, by omega⟩
    exact ⟨a, d, haI, hdI, hall⟩
  choose a d ha hd hap using W
  let E (u : {u // u ∈ Bad}) :=
    ((u.val.1 + (a u : ZMod p) * u.val.2, (d u : ZMod p) * u.val.2), a u, d u)
  have hposk : 0 < k := by omega
  have honek : 1 < k := by omega
  have dlt (u : {u // u ∈ Bad}) : d u < L := by
    have h0mem := (mem_filter.1 (hap u ⟨0, hposk⟩)).1
    have h1mem := (mem_filter.1 (hap u ⟨1, honek⟩)).1
    simp at h0mem h1mem
    omega
  have nz (u : {u // u ∈ Bad}) : (d u : ZMod p) ≠ 0 := by
    rw [ne_eq, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (mem_Icc.1 (hd u)).1 ((dlt u).trans_le hLp)
  have into (u : {u // u ∈ Bad}) : E u ∈ P ×ˢ (Icc 1 L ×ˢ Icc 1 L) := by
    have hu : u.val ∈ C := (mem_filter.1 u.property).1
    have hu0 := (mem_erase.1 (mem_product.1 hu).2).1
    refine mem_product.2 ⟨mem_filter.2 ⟨mem_univ _, mul_ne_zero (nz u) hu0, ?_⟩,
      mem_product.2 ⟨ha u, hd u⟩⟩
    intro i
    have hi := (mem_filter.1 (hap u i)).2
    convert hi using 1
    simp only [E, Nat.cast_add, Nat.cast_mul]
    ring
  have inj : Function.Injective E := by
    intro u v h
    simp only [E, Prod.mk.injEq] at h
    obtain ⟨⟨hx, hy⟩, hfirst, hdiff⟩ := h
    rw [← hdiff] at hy
    have hq := mul_left_cancel₀ (nz u) hy
    rw [hfirst, hq] at hx
    exact Subtype.ext (Prod.ext (add_right_cancel hx) hq)
  have hcard := card_le_card_of_injOn (s := (univ : Finset {u // u ∈ Bad}))
    (t := P ×ˢ (Icc 1 L ×ˢ Icc 1 L)) E (fun u _ => into u) inj.injOn
  have hbadsize : Bad.card ≤ P.card * (L * L) := by
    simpa [card_product, Nat.card_Icc, Fintype.card_coe] using hcard
  have hfinal : (p - 1) * (L * A.card) ≤ M * (p * (p - 1)) + L * (P.card * (L * L)) := by
    nlinarith [large, hbadsize]
  have htarget : (p - 1) * L * A.card ≤ (p - 1) * p * M + L ^ 3 * P.card := by
    nlinarith [hfinal]
  exact htarget
