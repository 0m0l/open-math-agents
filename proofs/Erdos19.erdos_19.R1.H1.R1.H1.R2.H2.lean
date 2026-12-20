import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R2

/-!
Proof of `Erdos19.erdos_19.R1.H1.R1.H1.R2.H2`: classification of all 11 graphs `(P, S)`
satisfying the degree, parity, and triangle-freeness hypotheses of `H2`.
-/

open Finset
open scoped Classical

namespace OMA.Proof_Erdos19_R2_H2

noncomputable section

private def targetList : List (List (ℕ × ℕ)) := [
  [(0,1), (0,3), (0,4), (0,5), (1,3), (1,6), (1,7), (2,4), (2,5), (2,6), (2,7)],
  [(0,1), (0,2), (0,3), (0,4), (1,3), (1,5), (1,6), (2,4), (2,5), (2,6)],
  [(0,1), (0,2), (0,3), (0,4), (1,3), (1,4), (1,5), (2,3), (2,4), (2,5)],
  [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (1,2), (1,3), (1,4), (2,5), (2,6)],
  [(0,1), (0,2), (0,3), (0,4), (1,2), (1,3), (1,5), (2,4), (2,5)],
  [(0,1), (0,2), (0,3), (0,4), (1,2), (1,3), (1,4), (2,3), (2,4)],
  [(0,1), (0,2), (0,3), (0,4), (1,2), (1,3), (1,4), (2,5), (2,6), (3,5), (3,6)],
  [(0,1), (0,2), (0,3), (0,4), (1,2), (1,3), (1,5), (2,4), (2,6), (3,5), (3,6)],
  [(0,1), (0,2), (0,3), (0,4), (1,2), (1,3), (1,4), (2,3), (2,5), (3,5)],
  [(0,1), (0,2), (0,3), (0,4), (1,2), (1,3), (1,4), (2,3), (2,4), (3,5), (4,5)],
  [(0,1), (0,2), (0,3), (0,4), (1,2), (1,3), (1,4), (2,3), (2,4), (3,4)]
]

private def deg (S : Finset (Finset (Fin 13))) (x : Fin 13) : ℕ :=
  (S.filter (fun b => x ∈ b)).card

private def nbrs (S : Finset (Finset (Fin 13))) (x : Fin 13) : Finset (Fin 13) :=
  (Finset.univ.erase x).filter (fun y => ({x, y} : Finset (Fin 13)) ∈ S)

private lemma mem_nbrs_iff {S : Finset (Finset (Fin 13))} {x y : Fin 13} :
    y ∈ nbrs S x ↔ y ≠ x ∧ ({x, y} : Finset (Fin 13)) ∈ S := by
  simp [nbrs]

private lemma pair_comm {x y : Fin 13} :
    ({x, y} : Finset (Fin 13)) = {y, x} := Finset.pair_comm x y

private lemma deg_eq_card_nbrs {S : Finset (Finset (Fin 13))}
    (h2 : ∀ e ∈ S, e.card = 2) (x : Fin 13) :
    deg S x = (nbrs S x).card := by
  dsimp only [deg]
  symm
  refine Finset.card_bij (fun y _ => ({x, y} : Finset (Fin 13))) ?_ ?_ ?_
  · intro y hy
    obtain ⟨hne, hmem⟩ := mem_nbrs_iff.mp hy
    exact mem_filter.mpr ⟨hmem, mem_insert_self x {y}⟩
  · intro y₁ hy₁ y₂ hy₂ heq
    have hne1 : y₁ ≠ x := (mem_nbrs_iff.mp hy₁).1
    have hne2 : y₂ ≠ x := (mem_nbrs_iff.mp hy₂).1
    have hy1_mem : y₁ ∈ ({x, y₂} : Finset (Fin 13)) := heq ▸ mem_insert_of_mem (mem_singleton_self y₁)
    simp only [mem_insert, mem_singleton] at hy1_mem
    exact hy1_mem.resolve_left hne1
  · intro e he
    obtain ⟨heS, hxe⟩ := mem_filter.mp he
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (h2 e heS)
    simp only [mem_insert, mem_singleton] at hxe
    rcases hxe with rfl | rfl
    · exact ⟨b, mem_nbrs_iff.mpr ⟨hab.symm, heS⟩, rfl⟩
    · exact ⟨a, mem_nbrs_iff.mpr ⟨hab, by rwa [pair_comm]⟩, pair_comm⟩

private lemma handshaking {S : Finset (Finset (Fin 13))} (h2 : ∀ e ∈ S, e.card = 2) :
    ∑ x : Fin 13, deg S x = 2 * S.card := by
  calc ∑ x : Fin 13, deg S x
      = ∑ x : Fin 13, ∑ e ∈ S, if x ∈ e then 1 else 0 := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [deg, Finset.card_filter]
    _ = ∑ e ∈ S, ∑ x : Fin 13, if x ∈ e then 1 else 0 := Finset.sum_comm
    _ = ∑ e ∈ S, e.card := by
          refine Finset.sum_congr rfl fun e _ => ?_
          simp
    _ = ∑ _e ∈ S, 2 := Finset.sum_congr rfl fun e he => h2 e he
    _ = 2 * S.card := by simp [mul_comm]

private lemma sum_deg_subset {S : Finset (Finset (Fin 13))} {A : Finset (Fin 13)} :
    ∑ x ∈ A, deg S x = ∑ e ∈ S, (e ∩ A).card := by
  calc ∑ x ∈ A, deg S x
      = ∑ x ∈ A, ∑ e ∈ S, if x ∈ e then 1 else 0 := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [deg, Finset.card_filter]
    _ = ∑ e ∈ S, ∑ x ∈ A, if x ∈ e then 1 else 0 := Finset.sum_comm
    _ = ∑ e ∈ S, (e ∩ A).card := by
          refine Finset.sum_congr rfl fun e _ => ?_
          have h : A.filter (fun x => x ∈ e) = e ∩ A := by
            ext x; simp [and_comm]
          rw [← Finset.card_filter, h]

private lemma card_eq_four_iff {α : Type*} [DecidableEq α] {A : Finset α} :
    A.card = 4 ↔ ∃ a b c d : α, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      A = {a, b, c, d} := by
  constructor
  · intro h
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
    have h3 : (A.erase a).card = 3 := by rw [Finset.card_erase_of_mem ha, h]
    obtain ⟨b, c, d, hbc, hbd, hcd, hbcd⟩ := Finset.card_eq_three.mp h3
    have hab : a ≠ b := (mem_erase.mp (hbcd.symm ▸ (by simp : b ∈ ({b, c, d} : Finset α)))).1.symm
    have hac : a ≠ c := (mem_erase.mp (hbcd.symm ▸ (by simp : c ∈ ({b, c, d} : Finset α)))).1.symm
    have had : a ≠ d := (mem_erase.mp (hbcd.symm ▸ (by simp : d ∈ ({b, c, d} : Finset α)))).1.symm
    refine ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, ?_⟩
    rw [← Finset.insert_erase ha, hbcd]
  · rintro ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, rfl⟩
    simp [hab, hac, had, hbc, hbd, hcd]

private lemma card_eq_five_iff {α : Type*} [DecidableEq α] {A : Finset α} :
    A.card = 5 ↔ ∃ a b c d e : α,
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e ∧ b ≠ c ∧ b ≠ d ∧ b ≠ e ∧ c ≠ d ∧ c ≠ e ∧ d ≠ e ∧
      A = {a, b, c, d, e} := by
  constructor
  · intro h
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
    have h4 : (A.erase a).card = 4 := by rw [Finset.card_erase_of_mem ha, h]
    obtain ⟨b, c, d, e, hbc, hbd, hbe, hcd, hce, hde, hbcde⟩ := card_eq_four_iff.mp h4
    have hab : a ≠ b := (mem_erase.mp (hbcde.symm ▸ (by simp : b ∈ ({b, c, d, e} : Finset α)))).1.symm
    have hac : a ≠ c := (mem_erase.mp (hbcde.symm ▸ (by simp : c ∈ ({b, c, d, e} : Finset α)))).1.symm
    have had : a ≠ d := (mem_erase.mp (hbcde.symm ▸ (by simp : d ∈ ({b, c, d, e} : Finset α)))).1.symm
    have hae : a ≠ e := (mem_erase.mp (hbcde.symm ▸ (by simp : e ∈ ({b, c, d, e} : Finset α)))).1.symm
    refine ⟨a, b, c, d, e, hab, hac, had, hae, hbc, hbd, hbe, hcd, hce, hde, ?_⟩
    rw [← Finset.insert_erase ha, hbcde]
  · rintro ⟨a, b, c, d, e, hab, hac, had, hae, hbc, hbd, hbe, hcd, hce, hde, rfl⟩
    simp [hab, hac, had, hae, hbc, hbd, hbe, hcd, hce, hde]

private lemma match_target (S : Finset (Finset (Fin 13))) (E : List (ℕ × ℕ)) (m : ℕ)
    (hE_mem : E ∈ targetList) (hE_nd : E.Nodup) (hE_lt : ∀ p ∈ E, p.1 < p.2 ∧ p.2 < m)
    (hScard : S.card ≤ E.length) (f : ℕ → Fin 13)
    (hf : ∀ a b, a < m → b < m → f a = f b → a = b)
    (hEdges : ∀ p ∈ E, ({f p.1, f p.2} : Finset (Fin 13)) ∈ S) :
    ∃ E' : List (ℕ × ℕ), E' ∈ targetList ∧
      ∃ (idx : Fin E'.length ≃ ↥S) (v : Fin 13 → ℕ), Function.Injective v ∧
        ∀ i, ∃ x y, v x = (E'.get i).1 ∧ v y = (E'.get i).2 ∧ (idx i).val = {x, y} := by
  let v : Fin 13 → ℕ := fun z =>
    if h : ∃ k : ℕ, k < m ∧ f k = z then Classical.choose h else m + z.1
  have hv_f : ∀ k : ℕ, k < m → v (f k) = k := by
    intro k hk
    have hex : ∃ j : ℕ, j < m ∧ f j = f k := ⟨k, hk, rfl⟩
    dsimp only [v]
    rw [dif_pos hex]
    exact hf _ _ (Classical.choose_spec hex).1 hk (Classical.choose_spec hex).2
  have hv_inj : Function.Injective v := by
    intro z₁ z₂ h
    dsimp only [v] at h
    split_ifs at h with h1 h2 h2
    · have hc1 := Classical.choose_spec h1
      have hc2 := Classical.choose_spec h2
      rw [← hc1.2, ← hc2.2, h]
    · have hc1 := Classical.choose_spec h1
      omega
    · have hc2 := Classical.choose_spec h2
      omega
    · exact Fin.ext (by omega)
  let g : Fin E.length → ↥S := fun i =>
    ⟨{f (E.get i).1, f (E.get i).2}, hEdges (E.get i) (List.get_mem E i)⟩
  have hg_inj : Function.Injective g := by
    intro i₁ i₂ heq
    have hset : ({f (E.get i₁).1, f (E.get i₁).2} : Finset (Fin 13)) =
        {f (E.get i₂).1, f (E.get i₂).2} := congrArg Subtype.val heq
    have hlt1 := hE_lt (E.get i₁) (List.get_mem E i₁)
    have hlt2 := hE_lt (E.get i₂) (List.get_mem E i₂)
    have hm1 : f (E.get i₁).1 ∈ ({f (E.get i₂).1, f (E.get i₂).2} : Finset (Fin 13)) :=
      hset ▸ mem_insert_self _ _
    have hm2 : f (E.get i₁).2 ∈ ({f (E.get i₂).1, f (E.get i₂).2} : Finset (Fin 13)) :=
      hset ▸ mem_insert_of_mem (mem_singleton_self _)
    simp only [mem_insert, mem_singleton] at hm1 hm2
    have hpair : E.get i₁ = E.get i₂ := by
      rcases hm1 with h1 | h1 <;> rcases hm2 with h2 | h2
      · have e1 := hf _ _ (by omega) (by omega) h1
        have e2 := hf _ _ (by omega) (by omega) h2
        omega
      · have e1 := hf _ _ (by omega) (by omega) h1
        have e2 := hf _ _ (by omega) (by omega) h2
        exact Prod.ext e1 e2
      · have e1 := hf _ _ (by omega) (by omega) h1
        have e2 := hf _ _ (by omega) (by omega) h2
        omega
      · have e1 := hf _ _ (by omega) (by omega) h1
        have e2 := hf _ _ (by omega) (by omega) h2
        omega
    exact (List.Nodup.get_inj_iff hE_nd).mp hpair
  have hcard_eq : Fintype.card (Fin E.length) = Fintype.card ↥S := by
    have hle : Fintype.card (Fin E.length) ≤ Fintype.card ↥S := Fintype.card_le_of_injective g hg_inj
    simp only [Fintype.card_fin, Fintype.card_coe] at hle ⊢
    omega
  have hg_bij : Function.Bijective g := (Fintype.bijective_iff_injective_and_card g).mpr ⟨hg_inj, hcard_eq⟩
  refine ⟨E, hE_mem, Equiv.ofBijective g hg_bij, v, hv_inj, fun i => ?_⟩
  have hlt := hE_lt (E.get i) (List.get_mem E i)
  exact ⟨f (E.get i).1, f (E.get i).2, hv_f _ (by omega), hv_f _ hlt.2, rfl⟩

private abbrev Goal (S : Finset (Finset (Fin 13))) : Prop :=
  ∃ E : List (ℕ × ℕ), E ∈ targetList ∧
    ∃ (idx : Fin E.length ≃ ↥S) (v : Fin 13 → ℕ), Function.Injective v ∧
      ∀ i, ∃ x y, v x = (E.get i).1 ∧ v y = (E.get i).2 ∧ (idx i).val = {x, y}

private def H_of (S : Finset (Finset (Fin 13))) : Finset (Fin 13) :=
  Finset.univ.filter (fun x => 4 ≤ deg S x)

private def L_of (S : Finset (Finset (Fin 13))) : Finset (Fin 13) :=
  Finset.univ.filter (fun x => 1 ≤ deg S x ∧ deg S x ≤ 3)

private def EH_of (S : Finset (Finset (Fin 13))) : Finset (Finset (Fin 13)) :=
  S.filter (fun e => e ⊆ H_of S)

private def EL_of (S : Finset (Finset (Fin 13))) : Finset (Finset (Fin 13)) :=
  S \ EH_of S

private structure Ctx (S : Finset (Finset (Fin 13))) : Prop where
  hS2 : ∀ e ∈ S, e.card = 2
  hScard : S.card ≤ 11
  hhand : ∑ x : Fin 13, deg S x = 2 * S.card
  hdegsum : ∀ x y : Fin 13, x ≠ y → ({x, y} : Finset (Fin 13)) ∈ S →
    3 ≤ deg S x / 2 + deg S y / 2
  hScard_split : S.card = (EH_of S).card + (EL_of S).card
  hsum_H : ∑ x ∈ H_of S, deg S x = 2 * (EH_of S).card + (EL_of S).card
  hsum_L : ∑ w ∈ L_of S, deg S w = (EL_of S).card
  hnbrs_L_sub_H : ∀ w ∈ L_of S, nbrs S w ⊆ H_of S
  hEH_le : (EH_of S).card ≤ (H_of S).card.choose 2
  hpar11 : S.card = 11 → ∀ z : Fin 13, deg S z % 2 = 0
  hpar10 : S.card = 10 →
    (∀ z : Fin 13, deg S z % 2 = 0) ∨
    (∃ a b : Fin 13, a ≠ b ∧ ({a, b} : Finset (Fin 13)) ∉ S ∧
      ∀ z : Fin 13, deg S z % 2 = 1 ↔ z = a ∨ z = b)
  hL_ge2 : ∀ w ∈ L_of S, 2 ≤ deg S w
  hdeg_split_H : ∀ h ∈ H_of S,
    deg S h = (((H_of S).erase h).filter (fun x => ({h, x} : Finset (Fin 13)) ∈ S)).card +
              ((L_of S).filter (fun w => ({h, w} : Finset (Fin 13)) ∈ S)).card

private structure H3Ctx (S : Finset (Finset (Fin 13))) (u0 u1 u2 : Fin 13) : Prop where
  hu01 : u0 ≠ u1
  hu02 : u0 ≠ u2
  hu12 : u1 ≠ u2
  hHu : H_of S = {u0, u1, u2}
  hdisj_01_02 : Disjoint ((L_of S).filter (fun w => nbrs S w = {u0, u1})) ((L_of S).filter (fun w => nbrs S w = {u0, u2}))
  hdisj_01_12 : Disjoint ((L_of S).filter (fun w => nbrs S w = {u0, u1})) ((L_of S).filter (fun w => nbrs S w = {u1, u2}))
  hdisj_02_12 : Disjoint ((L_of S).filter (fun w => nbrs S w = {u0, u2})) ((L_of S).filter (fun w => nbrs S w = {u1, u2}))
  hdisj_01_012 : Disjoint ((L_of S).filter (fun w => nbrs S w = {u0, u1})) ((L_of S).filter (fun w => nbrs S w = {u0, u1, u2}))
  hdisj_02_012 : Disjoint ((L_of S).filter (fun w => nbrs S w = {u0, u2})) ((L_of S).filter (fun w => nbrs S w = {u0, u1, u2}))
  hdisj_12_012 : Disjoint ((L_of S).filter (fun w => nbrs S w = {u1, u2})) ((L_of S).filter (fun w => nbrs S w = {u0, u1, u2}))
  hEL_eq : (EL_of S).card =
    2 * ((L_of S).filter (fun w => nbrs S w = {u0, u1})).card +
    2 * ((L_of S).filter (fun w => nbrs S w = {u0, u2})).card +
    2 * ((L_of S).filter (fun w => nbrs S w = {u1, u2})).card +
    3 * ((L_of S).filter (fun w => nbrs S w = {u0, u1, u2})).card
  hLu0 : ((L_of S).filter (fun w => ({u0, w} : Finset (Fin 13)) ∈ S)).card =
    ((L_of S).filter (fun w => nbrs S w = {u0, u1})).card +
    ((L_of S).filter (fun w => nbrs S w = {u0, u2})).card +
    ((L_of S).filter (fun w => nbrs S w = {u0, u1, u2})).card
  hLu1 : ((L_of S).filter (fun w => ({u1, w} : Finset (Fin 13)) ∈ S)).card =
    ((L_of S).filter (fun w => nbrs S w = {u0, u1})).card +
    ((L_of S).filter (fun w => nbrs S w = {u1, u2})).card +
    ((L_of S).filter (fun w => nbrs S w = {u0, u1, u2})).card
  hLu2 : ((L_of S).filter (fun w => ({u2, w} : Finset (Fin 13)) ∈ S)).card =
    ((L_of S).filter (fun w => nbrs S w = {u0, u2})).card +
    ((L_of S).filter (fun w => nbrs S w = {u1, u2})).card +
    ((L_of S).filter (fun w => nbrs S w = {u0, u1, u2})).card
  hne_u_L : ∀ w ∈ L_of S, w ≠ u0 ∧ w ≠ u1 ∧ w ≠ u2
  hmem_edge_L : ∀ w,
    (w ∈ (L_of S).filter (fun w => nbrs S w = {u0, u1}) → ({u0, w} : Finset (Fin 13)) ∈ S ∧ ({u1, w} : Finset (Fin 13)) ∈ S) ∧
    (w ∈ (L_of S).filter (fun w => nbrs S w = {u0, u2}) → ({u0, w} : Finset (Fin 13)) ∈ S ∧ ({u2, w} : Finset (Fin 13)) ∈ S) ∧
    (w ∈ (L_of S).filter (fun w => nbrs S w = {u1, u2}) → ({u1, w} : Finset (Fin 13)) ∈ S ∧ ({u2, w} : Finset (Fin 13)) ∈ S) ∧
    (w ∈ (L_of S).filter (fun w => nbrs S w = {u0, u1, u2}) → ({u0, w} : Finset (Fin 13)) ∈ S ∧ ({u1, w} : Finset (Fin 13)) ∈ S ∧ ({u2, w} : Finset (Fin 13)) ∈ S)
  hu0_ge4 : 4 ≤ deg S u0
  hu1_ge4 : 4 ≤ deg S u1
  hu2_ge4 : 4 ≤ deg S u2
  hL012_deg : ∀ w ∈ (L_of S).filter (fun w => nbrs S w = {u0, u1, u2}), deg S w = 3
  hno_t1_10 : S.card = 10 → ((L_of S).filter (fun w => nbrs S w = {u0, u1, u2})).card = 1 → False

private lemma solve_H3_e1 (S : Finset (Finset (Fin 13))) (ctx : Ctx S) (u0 u1 u2 : Fin 13)
    (h3ctx : H3Ctx S u0 u1 u2)
    (he01 : ({u0, u1} : Finset (Fin 13)) ∈ S) (he02n : ({u0, u2} : Finset (Fin 13)) ∉ S)
    (he12n : ({u1, u2} : Finset (Fin 13)) ∉ S) : Goal S := by
  obtain ⟨hS2, hScard, hhand, _, hScard_split, hsum_H, hsum_L, _, hEH_le, hpar11, _, _, hdeg_split_H⟩ := ctx
  obtain ⟨hu01, hu02, hu12, hHu, hdisj_01_02, hdisj_01_12, hdisj_02_12, _, _, _, hEL_eq, hLu0, hLu1, hLu2, hne_u_L, hmem_edge_L, hu0_ge4, hu1_ge4, hu2_ge4, hL012_deg, _⟩ := h3ctx
  set L01 := (L_of S).filter (fun w => nbrs S w = {u0, u1})
  set L02 := (L_of S).filter (fun w => nbrs S w = {u0, u2})
  set L12 := (L_of S).filter (fun w => nbrs S w = {u1, u2})
  set L012 := (L_of S).filter (fun w => nbrs S w = {u0, u1, u2})
  set H := H_of S
  set EH := EH_of S
  have hEH1 : EH.card = 1 := by
    have hEq : EH = {{u0, u1}} := by
      ext e; simp only [EH, EH_of, mem_filter, mem_singleton]; constructor
      · rintro ⟨heS, hesub⟩
        obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp (hS2 e heS)
        have hx : x ∈ ({u0, u1, u2} : Finset (Fin 13)) := hHu ▸ hesub (mem_insert_self _ _)
        have hy : y ∈ ({u0, u1, u2} : Finset (Fin 13)) := hHu ▸ hesub (mem_insert_of_mem (mem_singleton_self _))
        simp only [mem_insert, mem_singleton] at hx hy
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
        · exact absurd rfl hxy
        · rfl
        · exact absurd heS he02n
        · exact pair_comm
        · exact absurd rfl hxy
        · exact absurd heS he12n
        · exact absurd (by rwa [pair_comm]) he02n
        · exact absurd (by rwa [pair_comm]) he12n
        · exact absurd rfl hxy
      · rintro rfl; exact ⟨he01, by change _ ⊆ H; rw [hHu]; intro z hz; simp only [mem_insert, mem_singleton] at hz ⊢; rcases hz with rfl | rfl <;> simp⟩
    rw [hEq, Finset.card_singleton]
  have hd0 : deg S u0 = 1 + L01.card + L02.card + L012.card := by
    have h := hdeg_split_H u0 (hHu ▸ by simp)
    have hH0 : ((H.erase u0).filter (fun x => ({u0, x} : Finset (Fin 13)) ∈ S)) = {u1} := by
      ext x; simp only [mem_filter, mem_erase, hHu, mem_insert, mem_singleton]; constructor
      · rintro ⟨⟨hne, rfl | rfl | rfl⟩, hmem⟩
        · exact absurd rfl hne
        · rfl
        · exact absurd hmem he02n
      · rintro rfl; exact ⟨⟨hu01.symm, Or.inr (Or.inl rfl)⟩, he01⟩
    rw [hH0, Finset.card_singleton, hLu0] at h; omega
  have hd1 : deg S u1 = 1 + L01.card + L12.card + L012.card := by
    have h := hdeg_split_H u1 (hHu ▸ by simp)
    have hH1 : ((H.erase u1).filter (fun x => ({u1, x} : Finset (Fin 13)) ∈ S)) = {u0} := by
      ext x; simp only [mem_filter, mem_erase, hHu, mem_insert, mem_singleton]; constructor
      · rintro ⟨⟨hne, rfl | rfl | rfl⟩, hmem⟩
        · rfl
        · exact absurd rfl hne
        · exact absurd hmem he12n
      · rintro rfl; exact ⟨⟨hu01, Or.inl rfl⟩, by rwa [pair_comm]⟩
    rw [hH1, Finset.card_singleton, hLu1] at h; omega
  have hd2 : deg S u2 = L02.card + L12.card + L012.card := by
    have h := hdeg_split_H u2 (hHu ▸ by simp)
    have hH2 : ((H.erase u2).filter (fun x => ({u2, x} : Finset (Fin 13)) ∈ S)) = ∅ := by
      ext x; simp only [mem_filter, mem_erase, hHu, mem_insert, mem_singleton, notMem_empty, iff_false]
      rintro ⟨⟨hne, rfl | rfl | rfl⟩, hmem⟩
      · exact he02n (by rwa [pair_comm])
      · exact he12n (by rwa [pair_comm])
      · exact hne rfl
    rw [hH2, Finset.card_empty, hLu2] at h; omega
  have hS11 : S.card = 11 := by omega
  have ht0 : L012.card = 0 := by
    by_contra hne
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < L012.card)
    have := hpar11 hS11 w; rw [hL012_deg w hw] at this; omega
  have ha1 : L01.card = 1 := by omega
  have hb2 : L02.card = 2 := by omega
  have hc2 : L12.card = 2 := by omega
  obtain ⟨w3, hw3_eq⟩ := Finset.card_eq_one.mp ha1
  obtain ⟨w4, w5, h45, hw45_eq⟩ := Finset.card_eq_two.mp hb2
  obtain ⟨w6, w7, h67, hw67_eq⟩ := Finset.card_eq_two.mp hc2
  have hw3 : w3 ∈ L01 := hw3_eq ▸ by simp
  have hw4 : w4 ∈ L02 := hw45_eq ▸ by simp
  have hw5 : w5 ∈ L02 := hw45_eq ▸ by simp
  have hw6 : w6 ∈ L12 := hw67_eq ▸ by simp
  have hw7 : w7 ∈ L12 := hw67_eq ▸ by simp
  let f : ℕ → Fin 13 := fun k => match k with
    | 0 => u0 | 1 => u1 | 2 => u2 | 3 => w3 | 4 => w4 | 5 => w5 | 6 => w6 | _ => w7
  refine match_target S (targetList.get ⟨0, by decide⟩) 8 (List.get_mem _ _) (by decide) (by decide)
    (by simp [targetList]; omega) f ?_ ?_
  · intro a b ha hb heq
    obtain ⟨d3_0, d3_1, d3_2⟩ := hne_u_L w3 (mem_filter.mp hw3).1
    obtain ⟨d4_0, d4_1, d4_2⟩ := hne_u_L w4 (mem_filter.mp hw4).1
    obtain ⟨d5_0, d5_1, d5_2⟩ := hne_u_L w5 (mem_filter.mp hw5).1
    obtain ⟨d6_0, d6_1, d6_2⟩ := hne_u_L w6 (mem_filter.mp hw6).1
    obtain ⟨d7_0, d7_1, d7_2⟩ := hne_u_L w7 (mem_filter.mp hw7).1
    have n34 : w3 ≠ w4 := fun h => Finset.disjoint_left.mp hdisj_01_02 hw3 (h ▸ hw4)
    have n35 : w3 ≠ w5 := fun h => Finset.disjoint_left.mp hdisj_01_02 hw3 (h ▸ hw5)
    have n36 : w3 ≠ w6 := fun h => Finset.disjoint_left.mp hdisj_01_12 hw3 (h ▸ hw6)
    have n37 : w3 ≠ w7 := fun h => Finset.disjoint_left.mp hdisj_01_12 hw3 (h ▸ hw7)
    have n46 : w4 ≠ w6 := fun h => Finset.disjoint_left.mp hdisj_02_12 hw4 (h ▸ hw6)
    have n47 : w4 ≠ w7 := fun h => Finset.disjoint_left.mp hdisj_02_12 hw4 (h ▸ hw7)
    have n56 : w5 ≠ w6 := fun h => Finset.disjoint_left.mp hdisj_02_12 hw5 (h ▸ hw6)
    have n57 : w5 ≠ w7 := fun h => Finset.disjoint_left.mp hdisj_02_12 hw5 (h ▸ hw7)
    interval_cases a <;> interval_cases b <;> dsimp only [f] at heq <;>
      first | rfl | exact absurd heq (by assumption) | exact absurd heq.symm (by assumption)
  · intro p hp
    simp only [targetList, List.get_eq_getElem, List.getElem_cons_zero, List.mem_cons,
      List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [f]
    · exact he01
    · exact ((hmem_edge_L w3).1 hw3).1
    · exact ((hmem_edge_L w4).2.1 hw4).1
    · exact ((hmem_edge_L w5).2.1 hw5).1
    · exact ((hmem_edge_L w3).1 hw3).2
    · exact ((hmem_edge_L w6).2.2.1 hw6).1
    · exact ((hmem_edge_L w7).2.2.1 hw7).1
    · exact ((hmem_edge_L w4).2.1 hw4).2
    · exact ((hmem_edge_L w5).2.1 hw5).2
    · exact ((hmem_edge_L w6).2.2.1 hw6).2
    · exact ((hmem_edge_L w7).2.2.1 hw7).2

private lemma solve_H3_e2 (S : Finset (Finset (Fin 13))) (ctx : Ctx S) (u0 u1 u2 : Fin 13)
    (h3ctx : H3Ctx S u0 u1 u2)
    (he01 : ({u0, u1} : Finset (Fin 13)) ∈ S) (he02 : ({u0, u2} : Finset (Fin 13)) ∈ S)
    (he12n : ({u1, u2} : Finset (Fin 13)) ∉ S) : Goal S := by
  obtain ⟨hS2, hScard, hhand, _, hScard_split, hsum_H, hsum_L, _, hEH_le, hpar11, _, _, hdeg_split_H⟩ := ctx
  obtain ⟨hu01, hu02, hu12, hHu, hdisj_01_02, hdisj_01_12, hdisj_02_12, _, _, hdisj_12_012, hEL_eq, hLu0, hLu1, hLu2, hne_u_L, hmem_edge_L, hu0_ge4, hu1_ge4, hu2_ge4, hL012_deg, hno_t1_10⟩ := h3ctx
  set L01 := (L_of S).filter (fun w => nbrs S w = {u0, u1})
  set L02 := (L_of S).filter (fun w => nbrs S w = {u0, u2})
  set L12 := (L_of S).filter (fun w => nbrs S w = {u1, u2})
  set L012 := (L_of S).filter (fun w => nbrs S w = {u0, u1, u2})
  set H := H_of S
  set EH := EH_of S
  have hEH2 : EH.card = 2 := by
    have hEq : EH = {{u0, u1}, {u0, u2}} := by
      ext e; simp only [EH, EH_of, mem_filter, mem_insert, mem_singleton]; constructor
      · rintro ⟨heS, hesub⟩
        obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp (hS2 e heS)
        have hx : x ∈ ({u0, u1, u2} : Finset (Fin 13)) := hHu ▸ hesub (mem_insert_self _ _)
        have hy : y ∈ ({u0, u1, u2} : Finset (Fin 13)) := hHu ▸ hesub (mem_insert_of_mem (mem_singleton_self _))
        simp only [mem_insert, mem_singleton] at hx hy
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
        · exact absurd rfl hxy
        · left; rfl
        · right; rfl
        · left; exact pair_comm
        · exact absurd rfl hxy
        · exact absurd heS he12n
        · right; exact pair_comm
        · exact absurd (by rwa [pair_comm]) he12n
        · exact absurd rfl hxy
      · rintro (rfl | rfl)
        · exact ⟨he01, by change _ ⊆ H; rw [hHu]; intro z hz; simp only [mem_insert, mem_singleton] at hz ⊢; rcases hz with rfl | rfl <;> simp⟩
        · exact ⟨he02, by change _ ⊆ H; rw [hHu]; intro z hz; simp only [mem_insert, mem_singleton] at hz ⊢; rcases hz with rfl | rfl <;> simp⟩
    rw [hEq, Finset.card_pair]
    intro hEq
    have : u1 ∈ ({u0, u2} : Finset (Fin 13)) := hEq ▸ by simp
    simp [hu01.symm, hu12] at this
  have hd0 : deg S u0 = 2 + L01.card + L02.card + L012.card := by
    have h := hdeg_split_H u0 (hHu ▸ by simp)
    have hH0 : ((H.erase u0).filter (fun x => ({u0, x} : Finset (Fin 13)) ∈ S)) = {u1, u2} := by
      ext x; simp only [mem_filter, mem_erase, hHu, mem_insert, mem_singleton]; constructor
      · rintro ⟨⟨hne, rfl | rfl | rfl⟩, _⟩
        · exact absurd rfl hne
        · left; rfl
        · right; rfl
      · rintro (rfl | rfl)
        · exact ⟨⟨hu01.symm, Or.inr (Or.inl rfl)⟩, he01⟩
        · exact ⟨⟨hu02.symm, Or.inr (Or.inr rfl)⟩, he02⟩
    rw [hH0, Finset.card_pair hu12, hLu0] at h; omega
  have hd1 : deg S u1 = 1 + L01.card + L12.card + L012.card := by
    have h := hdeg_split_H u1 (hHu ▸ by simp)
    have hH1 : ((H.erase u1).filter (fun x => ({u1, x} : Finset (Fin 13)) ∈ S)) = {u0} := by
      ext x; simp only [mem_filter, mem_erase, hHu, mem_insert, mem_singleton]; constructor
      · rintro ⟨⟨hne, rfl | rfl | rfl⟩, hmem⟩
        · rfl
        · exact absurd rfl hne
        · exact absurd hmem he12n
      · rintro rfl; exact ⟨⟨hu01, Or.inl rfl⟩, by rwa [pair_comm]⟩
    rw [hH1, Finset.card_singleton, hLu1] at h; omega
  have hd2 : deg S u2 = 1 + L02.card + L12.card + L012.card := by
    have h := hdeg_split_H u2 (hHu ▸ by simp)
    have hH2 : ((H.erase u2).filter (fun x => ({u2, x} : Finset (Fin 13)) ∈ S)) = {u0} := by
      ext x; simp only [mem_filter, mem_erase, hHu, mem_insert, mem_singleton]; constructor
      · rintro ⟨⟨hne, rfl | rfl | rfl⟩, hmem⟩
        · rfl
        · exact absurd (by rwa [pair_comm]) he12n
        · exact absurd rfl hne
      · rintro rfl; exact ⟨⟨hu02, Or.inl rfl⟩, by rwa [pair_comm]⟩
    rw [hH2, Finset.card_singleton, hLu2] at h; omega
  have hS10 : S.card = 10 := by
    by_cases h11 : S.card = 11
    · exfalso
      have e0 := hpar11 h11 u0
      have e1 := hpar11 h11 u1
      have e2 := hpar11 h11 u2
      have ht0 : L012.card = 0 := by
        by_contra hne
        obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < L012.card)
        have := hpar11 h11 w; rw [hL012_deg w hw] at this; omega
      omega
    · omega
  have ht_cases : L012.card = 0 ∨ L012.card = 2 := by
    have : L012.card ≤ 2 := by omega
    by_cases ht1 : L012.card = 1
    · exact absurd ht1 (hno_t1_10 hS10)
    · omega
  rcases ht_cases with ht0 | ht2
  · -- Graph #1: a=1, b=1, c=2, t=0!
    have ha1 : L01.card = 1 := by omega
    have hb1 : L02.card = 1 := by omega
    have hc2 : L12.card = 2 := by omega
    obtain ⟨w3, hw3_eq⟩ := Finset.card_eq_one.mp ha1
    obtain ⟨w4, hw4_eq⟩ := Finset.card_eq_one.mp hb1
    obtain ⟨w5, w6, h56, hw56_eq⟩ := Finset.card_eq_two.mp hc2
    have hw3 : w3 ∈ L01 := hw3_eq ▸ by simp
    have hw4 : w4 ∈ L02 := hw4_eq ▸ by simp
    have hw5 : w5 ∈ L12 := hw56_eq ▸ by simp
    have hw6 : w6 ∈ L12 := hw56_eq ▸ by simp
    let f : ℕ → Fin 13 := fun k => match k with
      | 0 => u0 | 1 => u1 | 2 => u2 | 3 => w3 | 4 => w4 | 5 => w5 | _ => w6
    refine match_target S (targetList.get ⟨1, by decide⟩) 7 (List.get_mem _ _) (by decide) (by decide)
      (by simp [targetList]; omega) f ?_ ?_
    · intro a b ha hb heq
      obtain ⟨d3_0, d3_1, d3_2⟩ := hne_u_L w3 (mem_filter.mp hw3).1
      obtain ⟨d4_0, d4_1, d4_2⟩ := hne_u_L w4 (mem_filter.mp hw4).1
      obtain ⟨d5_0, d5_1, d5_2⟩ := hne_u_L w5 (mem_filter.mp hw5).1
      obtain ⟨d6_0, d6_1, d6_2⟩ := hne_u_L w6 (mem_filter.mp hw6).1
      have n34 : w3 ≠ w4 := fun h => Finset.disjoint_left.mp hdisj_01_02 hw3 (h ▸ hw4)
      have n35 : w3 ≠ w5 := fun h => Finset.disjoint_left.mp hdisj_01_12 hw3 (h ▸ hw5)
      have n36 : w3 ≠ w6 := fun h => Finset.disjoint_left.mp hdisj_01_12 hw3 (h ▸ hw6)
      have n45 : w4 ≠ w5 := fun h => Finset.disjoint_left.mp hdisj_02_12 hw4 (h ▸ hw5)
      have n46 : w4 ≠ w6 := fun h => Finset.disjoint_left.mp hdisj_02_12 hw4 (h ▸ hw6)
      interval_cases a <;> interval_cases b <;> dsimp only [f] at heq <;>
        first | rfl | exact absurd heq (by assumption) | exact absurd heq.symm (by assumption)
    · intro p hp
      simp only [targetList, List.get_eq_getElem, List.getElem_cons_succ, List.getElem_cons_zero,
        List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [f]
      · exact he01
      · exact he02
      · exact ((hmem_edge_L w3).1 hw3).1
      · exact ((hmem_edge_L w4).2.1 hw4).1
      · exact ((hmem_edge_L w3).1 hw3).2
      · exact ((hmem_edge_L w5).2.2.1 hw5).1
      · exact ((hmem_edge_L w6).2.2.1 hw6).1
      · exact ((hmem_edge_L w4).2.1 hw4).2
      · exact ((hmem_edge_L w5).2.2.1 hw5).2
      · exact ((hmem_edge_L w6).2.2.1 hw6).2
  · -- Graph #2: a=0, b=0, c=1, t=2!
    have hc1 : L12.card = 1 := by omega
    obtain ⟨w3, w4, h34, hw34_eq⟩ := Finset.card_eq_two.mp ht2
    obtain ⟨w5, hw5_eq⟩ := Finset.card_eq_one.mp hc1
    have hw3 : w3 ∈ L012 := hw34_eq ▸ by simp
    have hw4 : w4 ∈ L012 := hw34_eq ▸ by simp
    have hw5 : w5 ∈ L12 := hw5_eq ▸ by simp
    let f : ℕ → Fin 13 := fun k => match k with
      | 0 => u0 | 1 => u1 | 2 => u2 | 3 => w3 | 4 => w4 | _ => w5
    refine match_target S (targetList.get ⟨2, by decide⟩) 6 (List.get_mem _ _) (by decide) (by decide)
      (by simp [targetList]; omega) f ?_ ?_
    · intro a b ha hb heq
      obtain ⟨d3_0, d3_1, d3_2⟩ := hne_u_L w3 (mem_filter.mp hw3).1
      obtain ⟨d4_0, d4_1, d4_2⟩ := hne_u_L w4 (mem_filter.mp hw4).1
      obtain ⟨d5_0, d5_1, d5_2⟩ := hne_u_L w5 (mem_filter.mp hw5).1
      have n35 : w3 ≠ w5 := fun h => Finset.disjoint_left.mp hdisj_12_012 hw5 (h ▸ hw3)
      have n45 : w4 ≠ w5 := fun h => Finset.disjoint_left.mp hdisj_12_012 hw5 (h ▸ hw4)
      interval_cases a <;> interval_cases b <;> dsimp only [f] at heq <;>
        first | rfl | exact absurd heq (by assumption) | exact absurd heq.symm (by assumption)
    · intro p hp
      simp only [targetList, List.get_eq_getElem, List.getElem_cons_succ, List.getElem_cons_zero,
        List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [f]
      · exact he01
      · exact he02
      · exact ((hmem_edge_L w3).2.2.2 hw3).1
      · exact ((hmem_edge_L w4).2.2.2 hw4).1
      · exact ((hmem_edge_L w3).2.2.2 hw3).2.1
      · exact ((hmem_edge_L w4).2.2.2 hw4).2.1
      · exact ((hmem_edge_L w5).2.2.1 hw5).1
      · exact ((hmem_edge_L w3).2.2.2 hw3).2.2
      · exact ((hmem_edge_L w4).2.2.2 hw4).2.2
      · exact ((hmem_edge_L w5).2.2.1 hw5).2

private lemma solve_H3_e3_11 (S : Finset (Finset (Fin 13))) (ctx : Ctx S) (u0 u1 u2 : Fin 13)
    (h3ctx : H3Ctx S u0 u1 u2)
    (he01 : ({u0, u1} : Finset (Fin 13)) ∈ S) (he02 : ({u0, u2} : Finset (Fin 13)) ∈ S)
    (he12 : ({u1, u2} : Finset (Fin 13)) ∈ S)
    (hEH3 : (EH_of S).card = 3)
    (hd0 : deg S u0 = 2 + ((L_of S).filter (fun w => nbrs S w = {u0, u1})).card + ((L_of S).filter (fun w => nbrs S w = {u0, u2})).card + ((L_of S).filter (fun w => nbrs S w = {u0, u1, u2})).card)
    (hd1 : deg S u1 = 2 + ((L_of S).filter (fun w => nbrs S w = {u0, u1})).card + ((L_of S).filter (fun w => nbrs S w = {u1, u2})).card + ((L_of S).filter (fun w => nbrs S w = {u0, u1, u2})).card)
    (hd2 : deg S u2 = 2 + ((L_of S).filter (fun w => nbrs S w = {u0, u2})).card + ((L_of S).filter (fun w => nbrs S w = {u1, u2})).card + ((L_of S).filter (fun w => nbrs S w = {u0, u1, u2})).card)
    (hS11 : S.card = 11) : Goal S := by
  obtain ⟨_, hScard, hhand, _, hScard_split, hsum_H, hsum_L, _, hEH_le, hpar11, _, _, _⟩ := ctx
  obtain ⟨hu01, hu02, hu12, hHu, hdisj_01_02, hdisj_01_12, hdisj_02_12, _, _, _, hEL_eq, hLu0, hLu1, hLu2, _, hmem_edge_L, hu0_ge4, hu1_ge4, hu2_ge4, hL012_deg, _⟩ := h3ctx
  set L01 := (L_of S).filter (fun w => nbrs S w = {u0, u1})
  set L02 := (L_of S).filter (fun w => nbrs S w = {u0, u2})
  set L12 := (L_of S).filter (fun w => nbrs S w = {u1, u2})
  set L012 := (L_of S).filter (fun w => nbrs S w = {u0, u1, u2})
  set H := H_of S
  set L := L_of S
  set EH := EH_of S
  have ht0 : L012.card = 0 := by
    by_contra hne
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < L012.card)
    have := hpar11 hS11 w; rw [hL012_deg w hw] at this; omega
  have e0 := hpar11 hS11 u0; rw [hd0] at e0
  have e1 := hpar11 hS11 u1; rw [hd1] at e1
  have e2 := hpar11 hS11 u2; rw [hd2] at e2
  have hsum4 : L01.card + L02.card + L12.card = 4 := by omega
  have hcase11 : (L01.card = 2 ∧ L02.card = 2 ∧ L12.card = 0) ∨
      (L01.card = 2 ∧ L12.card = 2 ∧ L02.card = 0) ∨
      (L02.card = 2 ∧ L12.card = 2 ∧ L01.card = 0) := by
    have ha : 2 ≤ L01.card + L02.card := by omega
    have hb : 2 ≤ L01.card + L12.card := by omega
    have hc : 2 ≤ L02.card + L12.card := by omega
    omega
  -- Helper for Graph #3 given the degree-6 vertex v0, other two v1, v2, and two 2-sets!
  have mk3 : ∀ (v0 v1 v2 : Fin 13) (A B : Finset (Fin 13)),
      v0 ≠ v1 → v0 ≠ v2 → v1 ≠ v2 →
      ({v0, v1} : Finset (Fin 13)) ∈ S → ({v0, v2} : Finset (Fin 13)) ∈ S → ({v1, v2} : Finset (Fin 13)) ∈ S →
      A.card = 2 → B.card = 2 → Disjoint A B →
      (∀ w ∈ A, w ∈ L ∧ ({v0, w} : Finset (Fin 13)) ∈ S ∧ ({v1, w} : Finset (Fin 13)) ∈ S) →
      (∀ w ∈ B, w ∈ L ∧ ({v0, w} : Finset (Fin 13)) ∈ S ∧ ({v2, w} : Finset (Fin 13)) ∈ S) →
      (v0 ∈ H ∧ v1 ∈ H ∧ v2 ∈ H) →
      ∃ E : List (ℕ × ℕ), E ∈ targetList ∧
        ∃ (idx : Fin E.length ≃ ↥S) (v : Fin 13 → ℕ), Function.Injective v ∧
          ∀ i, ∃ x y, v x = (E.get i).1 ∧ v y = (E.get i).2 ∧ (idx i).val = {x, y} := by
    intro v0 v1 v2 A B hv01 hv02 hv12 h01s h02s h12s hA2 hB2 hAB hAprop hBprop ⟨hv0H, hv1H, hv2H⟩
    obtain ⟨w3, w4, h34, hAeq⟩ := Finset.card_eq_two.mp hA2
    obtain ⟨w5, w6, h56, hBeq⟩ := Finset.card_eq_two.mp hB2
    have hw3 : w3 ∈ A := hAeq ▸ by simp
    have hw4 : w4 ∈ A := hAeq ▸ by simp
    have hw5 : w5 ∈ B := hBeq ▸ by simp
    have hw6 : w6 ∈ B := hBeq ▸ by simp
    have hneH : ∀ w ∈ L, w ≠ v0 ∧ w ≠ v1 ∧ w ≠ v2 := by
      intro w hw
      simp only [H, L, H_of, L_of, mem_filter, mem_univ, true_and] at hv0H hv1H hv2H hw
      exact ⟨by rintro rfl; omega, by rintro rfl; omega, by rintro rfl; omega⟩
    let f : ℕ → Fin 13 := fun k => match k with
      | 0 => v0 | 1 => v1 | 2 => v2 | 3 => w3 | 4 => w4 | 5 => w5 | _ => w6
    refine match_target S (targetList.get ⟨3, by decide⟩) 7 (List.get_mem _ _) (by decide) (by decide)
      (by simp [targetList]; omega) f ?_ ?_
    · intro a b ha hb heq
      obtain ⟨d3_0, d3_1, d3_2⟩ := hneH w3 (hAprop w3 hw3).1
      obtain ⟨d4_0, d4_1, d4_2⟩ := hneH w4 (hAprop w4 hw4).1
      obtain ⟨d5_0, d5_1, d5_2⟩ := hneH w5 (hBprop w5 hw5).1
      obtain ⟨d6_0, d6_1, d6_2⟩ := hneH w6 (hBprop w6 hw6).1
      have n35 : w3 ≠ w5 := fun h => Finset.disjoint_left.mp hAB hw3 (h ▸ hw5)
      have n36 : w3 ≠ w6 := fun h => Finset.disjoint_left.mp hAB hw3 (h ▸ hw6)
      have n45 : w4 ≠ w5 := fun h => Finset.disjoint_left.mp hAB hw4 (h ▸ hw5)
      have n46 : w4 ≠ w6 := fun h => Finset.disjoint_left.mp hAB hw4 (h ▸ hw6)
      interval_cases a <;> interval_cases b <;> dsimp only [f] at heq <;>
        first | rfl | exact absurd heq (by assumption) | exact absurd heq.symm (by assumption)
    · intro p hp
      simp only [targetList, List.get_eq_getElem, List.getElem_cons_succ, List.getElem_cons_zero,
        List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [f]
      · exact h01s
      · exact h02s
      · exact (hAprop w3 hw3).2.1
      · exact (hAprop w4 hw4).2.1
      · exact (hBprop w5 hw5).2.1
      · exact (hBprop w6 hw6).2.1
      · exact h12s
      · exact (hAprop w3 hw3).2.2
      · exact (hAprop w4 hw4).2.2
      · exact (hBprop w5 hw5).2.2
      · exact (hBprop w6 hw6).2.2
  have huH : u0 ∈ H ∧ u1 ∈ H ∧ u2 ∈ H := ⟨hHu ▸ by simp, hHu ▸ by simp, hHu ▸ by simp⟩
  rcases hcase11 with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩
  · exact mk3 u0 u1 u2 L01 L02 hu01 hu02 hu12 he01 he02 he12 h1 h2 hdisj_01_02
      (fun w hw => ⟨(mem_filter.mp hw).1, (hmem_edge_L w).1 hw⟩)
      (fun w hw => ⟨(mem_filter.mp hw).1, (hmem_edge_L w).2.1 hw⟩) huH
  · exact mk3 u1 u0 u2 L01 L12 hu01.symm hu12 hu02 (by rwa [pair_comm]) he12 he02 h1 h2 hdisj_01_12
      (fun w hw => ⟨(mem_filter.mp hw).1, ((hmem_edge_L w).1 hw).2, ((hmem_edge_L w).1 hw).1⟩)
      (fun w hw => ⟨(mem_filter.mp hw).1, (hmem_edge_L w).2.2.1 hw⟩) ⟨huH.2.1, huH.1, huH.2.2⟩
  · exact mk3 u2 u0 u1 L02 L12 hu02.symm hu12.symm hu01 (by rwa [pair_comm]) (by rwa [pair_comm]) he01
      h1 h2 hdisj_02_12
      (fun w hw => ⟨(mem_filter.mp hw).1, ((hmem_edge_L w).2.1 hw).2, ((hmem_edge_L w).2.1 hw).1⟩)
      (fun w hw => ⟨(mem_filter.mp hw).1, ((hmem_edge_L w).2.2.1 hw).2, ((hmem_edge_L w).2.2.1 hw).1⟩)
      ⟨huH.2.2, huH.1, huH.2.1⟩

private lemma solve_H3_e3 (S : Finset (Finset (Fin 13))) (ctx : Ctx S) (u0 u1 u2 : Fin 13)
    (h3ctx : H3Ctx S u0 u1 u2)
    (he01 : ({u0, u1} : Finset (Fin 13)) ∈ S) (he02 : ({u0, u2} : Finset (Fin 13)) ∈ S)
    (he12 : ({u1, u2} : Finset (Fin 13)) ∈ S) : Goal S := by
  have ⟨hS2, hScard, hhand, _, hScard_split, hsum_H, hsum_L, _, hEH_le, hpar11, _, _, hdeg_split_H⟩ := ctx
  have ⟨hu01, hu02, hu12, hHu, hdisj_01_02, hdisj_01_12, hdisj_02_12, _, _, _, hEL_eq, hLu0, hLu1, hLu2, hne_u_L, hmem_edge_L, hu0_ge4, hu1_ge4, hu2_ge4, hL012_deg, hno_t1_10⟩ := h3ctx
  set L01 := (L_of S).filter (fun w => nbrs S w = {u0, u1})
  set L02 := (L_of S).filter (fun w => nbrs S w = {u0, u2})
  set L12 := (L_of S).filter (fun w => nbrs S w = {u1, u2})
  set L012 := (L_of S).filter (fun w => nbrs S w = {u0, u1, u2})
  set H := H_of S
  set L := L_of S
  set EH := EH_of S
  have hEH3 : EH.card = 3 := by
    have hEq : EH = {{u0, u1}, {u0, u2}, {u1, u2}} := by
      ext e; simp only [EH, EH_of, mem_filter, mem_insert, mem_singleton]; constructor
      · rintro ⟨heS, hesub⟩
        obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp (hS2 e heS)
        have hx : x ∈ ({u0, u1, u2} : Finset (Fin 13)) := hHu ▸ hesub (mem_insert_self _ _)
        have hy : y ∈ ({u0, u1, u2} : Finset (Fin 13)) := hHu ▸ hesub (mem_insert_of_mem (mem_singleton_self _))
        simp only [mem_insert, mem_singleton] at hx hy
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
        · exact absurd rfl hxy
        · left; rfl
        · right; left; rfl
        · left; exact pair_comm
        · exact absurd rfl hxy
        · right; right; rfl
        · right; left; exact pair_comm
        · right; right; exact pair_comm
        · exact absurd rfl hxy
      · rintro (rfl | rfl | rfl)
        · exact ⟨he01, by change _ ⊆ H; rw [hHu]; intro z hz; simp only [mem_insert, mem_singleton] at hz ⊢; rcases hz with rfl | rfl <;> simp⟩
        · exact ⟨he02, by change _ ⊆ H; rw [hHu]; intro z hz; simp only [mem_insert, mem_singleton] at hz ⊢; rcases hz with rfl | rfl <;> simp⟩
        · exact ⟨he12, by change _ ⊆ H; rw [hHu]; intro z hz; simp only [mem_insert, mem_singleton] at hz ⊢; rcases hz with rfl | rfl <;> simp⟩
    rw [hEq, Finset.card_insert_of_notMem, Finset.card_pair]
    · intro hEq; have : u0 ∈ ({u1, u2} : Finset (Fin 13)) := (hEq ▸ by simp); simp [hu01, hu02] at this
    · simp only [mem_insert, mem_singleton, not_or]; constructor
      · intro hEq; have : u1 ∈ ({u0, u2} : Finset (Fin 13)) := (hEq ▸ by simp); simp [hu01.symm, hu12] at this
      · intro hEq; have : u0 ∈ ({u1, u2} : Finset (Fin 13)) := (hEq ▸ by simp); simp [hu01, hu02] at this
  have hd0 : deg S u0 = 2 + L01.card + L02.card + L012.card := by
    have h := hdeg_split_H u0 (hHu ▸ by simp)
    have hH0 : ((H.erase u0).filter (fun x => ({u0, x} : Finset (Fin 13)) ∈ S)) = {u1, u2} := by
      ext x; simp only [mem_filter, mem_erase, hHu, mem_insert, mem_singleton]; constructor
      · rintro ⟨⟨hne, rfl | rfl | rfl⟩, _⟩; exact absurd rfl hne; left; rfl; right; rfl
      · rintro (rfl | rfl); exact ⟨⟨hu01.symm, Or.inr (Or.inl rfl)⟩, he01⟩; exact ⟨⟨hu02.symm, Or.inr (Or.inr rfl)⟩, he02⟩
    rw [hH0, Finset.card_pair hu12, hLu0] at h; omega
  have hd1 : deg S u1 = 2 + L01.card + L12.card + L012.card := by
    have h := hdeg_split_H u1 (hHu ▸ by simp)
    have hH1 : ((H.erase u1).filter (fun x => ({u1, x} : Finset (Fin 13)) ∈ S)) = {u0, u2} := by
      ext x; simp only [mem_filter, mem_erase, hHu, mem_insert, mem_singleton]; constructor
      · rintro ⟨⟨hne, rfl | rfl | rfl⟩, _⟩; left; rfl; exact absurd rfl hne; right; rfl
      · rintro (rfl | rfl); exact ⟨⟨hu01, Or.inl rfl⟩, by rwa [pair_comm]⟩; exact ⟨⟨hu12.symm, Or.inr (Or.inr rfl)⟩, he12⟩
    rw [hH1, Finset.card_pair hu02, hLu1] at h; omega
  have hd2 : deg S u2 = 2 + L02.card + L12.card + L012.card := by
    have h := hdeg_split_H u2 (hHu ▸ by simp)
    have hH2 : ((H.erase u2).filter (fun x => ({u2, x} : Finset (Fin 13)) ∈ S)) = {u0, u1} := by
      ext x; simp only [mem_filter, mem_erase, hHu, mem_insert, mem_singleton]; constructor
      · rintro ⟨⟨hne, rfl | rfl | rfl⟩, _⟩; left; rfl; right; rfl; exact absurd rfl hne
      · rintro (rfl | rfl); exact ⟨⟨hu02, Or.inl rfl⟩, by rwa [pair_comm]⟩; exact ⟨⟨hu12, Or.inr (Or.inl rfl)⟩, by rwa [pair_comm]⟩
    rw [hH2, Finset.card_pair hu01, hLu2] at h; omega
  have hS_cases : S.card = 9 ∨ S.card = 10 ∨ S.card = 11 := by omega
  rcases hS_cases with hS9 | hS10 | hS11
  · -- S.card = 9 -> Graph #4 (a=b=c=1, t=0) or Graph #5 (a=b=c=0, t=2)!
    have hcase9 : (L01.card = 1 ∧ L02.card = 1 ∧ L12.card = 1 ∧ L012.card = 0) ∨
        (L01.card = 0 ∧ L02.card = 0 ∧ L12.card = 0 ∧ L012.card = 2) := by omega
    rcases hcase9 with ⟨ha1, hb1, hc1, _⟩ | ⟨_, _, _, ht2⟩
    · obtain ⟨w3, hw3_eq⟩ := Finset.card_eq_one.mp ha1
      obtain ⟨w4, hw4_eq⟩ := Finset.card_eq_one.mp hb1
      obtain ⟨w5, hw5_eq⟩ := Finset.card_eq_one.mp hc1
      have hw3 : w3 ∈ L01 := hw3_eq ▸ by simp
      have hw4 : w4 ∈ L02 := hw4_eq ▸ by simp
      have hw5 : w5 ∈ L12 := hw5_eq ▸ by simp
      let f : ℕ → Fin 13 := fun k => match k with
        | 0 => u0 | 1 => u1 | 2 => u2 | 3 => w3 | 4 => w4 | _ => w5
      refine match_target S (targetList.get ⟨4, by decide⟩) 6 (List.get_mem _ _) (by decide) (by decide)
        (by simp [targetList]; omega) f ?_ ?_
      · intro a b ha hb heq
        obtain ⟨d3_0, d3_1, d3_2⟩ := hne_u_L w3 (mem_filter.mp hw3).1
        obtain ⟨d4_0, d4_1, d4_2⟩ := hne_u_L w4 (mem_filter.mp hw4).1
        obtain ⟨d5_0, d5_1, d5_2⟩ := hne_u_L w5 (mem_filter.mp hw5).1
        have n34 : w3 ≠ w4 := fun h => Finset.disjoint_left.mp hdisj_01_02 hw3 (h ▸ hw4)
        have n35 : w3 ≠ w5 := fun h => Finset.disjoint_left.mp hdisj_01_12 hw3 (h ▸ hw5)
        have n45 : w4 ≠ w5 := fun h => Finset.disjoint_left.mp hdisj_02_12 hw4 (h ▸ hw5)
        interval_cases a <;> interval_cases b <;> dsimp only [f] at heq <;>
          first | rfl | exact absurd heq (by assumption) | exact absurd heq.symm (by assumption)
      · intro p hp
        simp only [targetList, List.get_eq_getElem, List.getElem_cons_succ, List.getElem_cons_zero,
          List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [f]
        · exact he01
        · exact he02
        · exact ((hmem_edge_L w3).1 hw3).1
        · exact ((hmem_edge_L w4).2.1 hw4).1
        · exact he12
        · exact ((hmem_edge_L w3).1 hw3).2
        · exact ((hmem_edge_L w5).2.2.1 hw5).1
        · exact ((hmem_edge_L w4).2.1 hw4).2
        · exact ((hmem_edge_L w5).2.2.1 hw5).2
    · obtain ⟨w3, w4, h34, hw34_eq⟩ := Finset.card_eq_two.mp ht2
      have hw3 : w3 ∈ L012 := hw34_eq ▸ by simp
      have hw4 : w4 ∈ L012 := hw34_eq ▸ by simp
      let f : ℕ → Fin 13 := fun k => match k with
        | 0 => u0 | 1 => u1 | 2 => u2 | 3 => w3 | _ => w4
      refine match_target S (targetList.get ⟨5, by decide⟩) 5 (List.get_mem _ _) (by decide) (by decide)
        (by simp [targetList]; omega) f ?_ ?_
      · intro a b ha hb heq
        obtain ⟨d3_0, d3_1, d3_2⟩ := hne_u_L w3 (mem_filter.mp hw3).1
        obtain ⟨d4_0, d4_1, d4_2⟩ := hne_u_L w4 (mem_filter.mp hw4).1
        interval_cases a <;> interval_cases b <;> dsimp only [f] at heq <;>
          first | rfl | exact absurd heq (by assumption) | exact absurd heq.symm (by assumption)
      · intro p hp
        simp only [targetList, List.get_eq_getElem, List.getElem_cons_succ, List.getElem_cons_zero,
          List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [f]
        · exact he01
        · exact he02
        · exact ((hmem_edge_L w3).2.2.2 hw3).1
        · exact ((hmem_edge_L w4).2.2.2 hw4).1
        · exact he12
        · exact ((hmem_edge_L w3).2.2.2 hw3).2.1
        · exact ((hmem_edge_L w4).2.2.2 hw4).2.1
        · exact ((hmem_edge_L w3).2.2.2 hw3).2.2
        · exact ((hmem_edge_L w4).2.2.2 hw4).2.2
  · -- S.card = 10 -> L012.card = 1 -> impossible!
    exfalso
    exact hno_t1_10 hS10 (by omega)
  · exact solve_H3_e3_11 S ctx u0 u1 u2 h3ctx he01 he02 he12 hEH3 hd0 hd1 hd2 hS11

private lemma solve_H3_main (S : Finset (Finset (Fin 13))) (ctx : Ctx S)
    (u0 u1 u2 : Fin 13) (hu01 : u0 ≠ u1) (hu02 : u0 ≠ u2) (hu12 : u1 ≠ u2)
    (hHu : H_of S = {u0, u1, u2})
    (hshape : (({u0, u1} : Finset (Fin 13)) ∈ S ∧ ({u0, u2} : Finset (Fin 13)) ∉ S ∧ ({u1, u2} : Finset (Fin 13)) ∉ S) ∨
              (({u0, u1} : Finset (Fin 13)) ∈ S ∧ ({u0, u2} : Finset (Fin 13)) ∈ S ∧ ({u1, u2} : Finset (Fin 13)) ∉ S) ∨
              (({u0, u1} : Finset (Fin 13)) ∈ S ∧ ({u0, u2} : Finset (Fin 13)) ∈ S ∧ ({u1, u2} : Finset (Fin 13)) ∈ S)) :
    Goal S := by
  have ⟨hS2, hScard, hhand, _, hScard_split, hsum_H, hsum_L, hnbrs_L_sub_H, hEH_le, _, hpar10, hL_ge2, _⟩ := ctx
  set H := H_of S
  set L := L_of S
  set EL := EL_of S
  let L01 := L.filter (fun w => nbrs S w = {u0, u1})
  let L02 := L.filter (fun w => nbrs S w = {u0, u2})
  let L12 := L.filter (fun w => nbrs S w = {u1, u2})
  let L012 := L.filter (fun w => nbrs S w = {u0, u1, u2})
  have hL_part : ∀ w ∈ L, w ∈ L01 ∨ w ∈ L02 ∨ w ∈ L12 ∨ w ∈ L012 := by
    intro w hw
    have hsub : nbrs S w ⊆ {u0, u1, u2} := hHu ▸ hnbrs_L_sub_H w hw
    have hge2 : 2 ≤ (nbrs S w).card := by rw [← deg_eq_card_nbrs hS2]; exact hL_ge2 w hw
    by_cases h0m : u0 ∈ nbrs S w <;> by_cases h1m : u1 ∈ nbrs S w <;> by_cases h2m : u2 ∈ nbrs S w
    · right; right; right; refine mem_filter.mpr ⟨hw, ?_⟩
      ext x; simp only [mem_insert, mem_singleton]; constructor
      · intro hx; have := hsub hx; simpa using this
      · rintro (rfl | rfl | rfl) <;> assumption
    · left; refine mem_filter.mpr ⟨hw, ?_⟩
      ext x; simp only [mem_insert, mem_singleton]; constructor
      · intro hx; have := hsub hx; simp only [mem_insert, mem_singleton] at this
        rcases this with rfl | rfl | rfl; left; rfl; right; rfl; exact absurd hx h2m
      · rintro (rfl | rfl) <;> assumption
    · right; left; refine mem_filter.mpr ⟨hw, ?_⟩
      ext x; simp only [mem_insert, mem_singleton]; constructor
      · intro hx; have := hsub hx; simp only [mem_insert, mem_singleton] at this
        rcases this with rfl | rfl | rfl; left; rfl; exact absurd hx h1m; right; rfl
      · rintro (rfl | rfl) <;> assumption
    · exfalso
      have : nbrs S w ⊆ {u0} := by
        intro x hx; have := hsub hx; simp only [mem_insert, mem_singleton] at this ⊢
        rcases this with rfl | rfl | rfl; rfl; exact absurd hx h1m; exact absurd hx h2m
      have := Finset.card_le_card this; simp at this; omega
    · right; right; left; refine mem_filter.mpr ⟨hw, ?_⟩
      ext x; simp only [mem_insert, mem_singleton]; constructor
      · intro hx; have := hsub hx; simp only [mem_insert, mem_singleton] at this
        rcases this with rfl | rfl | rfl; exact absurd hx h0m; left; rfl; right; rfl
      · rintro (rfl | rfl) <;> assumption
    · exfalso
      have : nbrs S w ⊆ {u1} := by
        intro x hx; have := hsub hx; simp only [mem_insert, mem_singleton] at this ⊢
        rcases this with rfl | rfl | rfl; exact absurd hx h0m; rfl; exact absurd hx h2m
      have := Finset.card_le_card this; simp at this; omega
    · exfalso
      have : nbrs S w ⊆ {u2} := by
        intro x hx; have := hsub hx; simp only [mem_insert, mem_singleton] at this ⊢
        rcases this with rfl | rfl | rfl; exact absurd hx h0m; exact absurd hx h1m; rfl
      have := Finset.card_le_card this; simp at this; omega
    · exfalso
      have : nbrs S w = ∅ := by
        ext x; simp only [notMem_empty, iff_false]; intro hx
        have := hsub hx; simp only [mem_insert, mem_singleton] at this
        rcases this with rfl | rfl | rfl; exact h0m hx; exact h1m hx; exact h2m hx
      rw [this, Finset.card_empty] at hge2; omega
  have hdisj_01_02 : Disjoint L01 L02 := by
    rw [Finset.disjoint_left]; intro w h1 h2
    have hEq := (mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2
    have : u1 ∈ ({u0, u2} : Finset (Fin 13)) := hEq ▸ by simp
    simp [hu01.symm, hu12] at this
  have hdisj_01_12 : Disjoint L01 L12 := by
    rw [Finset.disjoint_left]; intro w h1 h2
    have hEq := (mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2
    have : u0 ∈ ({u1, u2} : Finset (Fin 13)) := hEq ▸ by simp
    simp [hu01, hu02] at this
  have hdisj_02_12 : Disjoint L02 L12 := by
    rw [Finset.disjoint_left]; intro w h1 h2
    have hEq := (mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2
    have : u0 ∈ ({u1, u2} : Finset (Fin 13)) := hEq ▸ by simp
    simp [hu01, hu02] at this
  have hdisj_01_012 : Disjoint L01 L012 := by
    rw [Finset.disjoint_left]; intro w h1 h2
    have hEq := (mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2
    have := congrArg Finset.card hEq
    simp [hu01, hu02, hu12] at this
  have hdisj_02_012 : Disjoint L02 L012 := by
    rw [Finset.disjoint_left]; intro w h1 h2
    have hEq := (mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2
    have := congrArg Finset.card hEq
    simp [hu01, hu02, hu12] at this
  have hdisj_12_012 : Disjoint L12 L012 := by
    rw [Finset.disjoint_left]; intro w h1 h2
    have hEq := (mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2
    have := congrArg Finset.card hEq
    simp [hu01, hu02, hu12] at this
  have hL_union : L = L01 ∪ L02 ∪ L12 ∪ L012 := by
    ext w; simp only [mem_union]; constructor
    · intro hw
      rcases hL_part w hw with h | h | h | h
      · exact Or.inl (Or.inl (Or.inl h))
      · exact Or.inl (Or.inl (Or.inr h))
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
    · rintro (((h | h) | h) | h) <;> exact (mem_filter.mp h).1
  have hEL_eq : EL.card = 2 * L01.card + 2 * L02.card + 2 * L12.card + 3 * L012.card := by
    rw [← hsum_L, hL_union]
    rw [Finset.sum_union (by simp [Finset.disjoint_union_left, hdisj_01_012, hdisj_02_012, hdisj_12_012])]
    rw [Finset.sum_union (by simp [Finset.disjoint_union_left, hdisj_01_12, hdisj_02_12])]
    rw [Finset.sum_union hdisj_01_02]
    have s1 : ∑ w ∈ L01, deg S w = 2 * L01.card := by
      have : ∀ w ∈ L01, deg S w = 2 := fun w hw => by
        rw [deg_eq_card_nbrs hS2, (mem_filter.mp hw).2, Finset.card_pair hu01]
      rw [Finset.sum_congr rfl this]; simp [mul_comm]
    have s2 : ∑ w ∈ L02, deg S w = 2 * L02.card := by
      have : ∀ w ∈ L02, deg S w = 2 := fun w hw => by
        rw [deg_eq_card_nbrs hS2, (mem_filter.mp hw).2, Finset.card_pair hu02]
      rw [Finset.sum_congr rfl this]; simp [mul_comm]
    have s3 : ∑ w ∈ L12, deg S w = 2 * L12.card := by
      have : ∀ w ∈ L12, deg S w = 2 := fun w hw => by
        rw [deg_eq_card_nbrs hS2, (mem_filter.mp hw).2, Finset.card_pair hu12]
      rw [Finset.sum_congr rfl this]; simp [mul_comm]
    have s4 : ∑ w ∈ L012, deg S w = 3 * L012.card := by
      have : ∀ w ∈ L012, deg S w = 3 := fun w hw => by
        rw [deg_eq_card_nbrs hS2, (mem_filter.mp hw).2]; simp [hu01, hu02, hu12]
      rw [Finset.sum_congr rfl this]; simp [mul_comm]
    rw [s1, s2, s3, s4]
  -- Counts of L-neighbors of u0, u1, u2
  have hLu0 : (L.filter (fun w => ({u0, w} : Finset (Fin 13)) ∈ S)).card = L01.card + L02.card + L012.card := by
    have hEq : L.filter (fun w => ({u0, w} : Finset (Fin 13)) ∈ S) = L01 ∪ L02 ∪ L012 := by
      ext w; simp only [mem_filter, mem_union]
      constructor
      · rintro ⟨hw, hmem⟩
        have hu0_nb : u0 ∈ nbrs S w := mem_nbrs_iff.mpr ⟨by
          intro hEq; subst hEq; have h0H : u0 ∈ H := hHu ▸ by simp
          simp only [H, L, H_of, L_of, mem_filter, mem_univ, true_and] at h0H hw; omega,
          by rwa [pair_comm]⟩
        rcases hL_part w hw with h | h | h | h
        · left; left; exact h
        · left; right; exact h
        · rw [(mem_filter.mp h).2] at hu0_nb; simp [hu01, hu02] at hu0_nb
        · right; exact h
      · rintro ((h | h) | h)
        · have hw := (mem_filter.mp h).1
          have hm : u0 ∈ nbrs S w := (mem_filter.mp h).2 ▸ by simp
          exact ⟨hw, by rw [pair_comm]; exact (mem_nbrs_iff.mp hm).2⟩
        · have hw := (mem_filter.mp h).1
          have hm : u0 ∈ nbrs S w := (mem_filter.mp h).2 ▸ by simp
          exact ⟨hw, by rw [pair_comm]; exact (mem_nbrs_iff.mp hm).2⟩
        · have hw := (mem_filter.mp h).1
          have hm : u0 ∈ nbrs S w := (mem_filter.mp h).2 ▸ by simp
          exact ⟨hw, by rw [pair_comm]; exact (mem_nbrs_iff.mp hm).2⟩
    rw [hEq, Finset.card_union_of_disjoint (by simp [Finset.disjoint_union_left, hdisj_01_012, hdisj_02_012]),
      Finset.card_union_of_disjoint hdisj_01_02]
  have hLu1 : (L.filter (fun w => ({u1, w} : Finset (Fin 13)) ∈ S)).card = L01.card + L12.card + L012.card := by
    have hEq : L.filter (fun w => ({u1, w} : Finset (Fin 13)) ∈ S) = L01 ∪ L12 ∪ L012 := by
      ext w; simp only [mem_filter, mem_union]
      constructor
      · rintro ⟨hw, hmem⟩
        have hu1_nb : u1 ∈ nbrs S w := mem_nbrs_iff.mpr ⟨by
          intro hEq; subst hEq; have h1H : u1 ∈ H := hHu ▸ by simp
          simp only [H, L, H_of, L_of, mem_filter, mem_univ, true_and] at h1H hw; omega,
          by rwa [pair_comm]⟩
        rcases hL_part w hw with h | h | h | h
        · left; left; exact h
        · rw [(mem_filter.mp h).2] at hu1_nb; simp [hu01.symm, hu12] at hu1_nb
        · left; right; exact h
        · right; exact h
      · rintro ((h | h) | h)
        · have hw := (mem_filter.mp h).1
          have hm : u1 ∈ nbrs S w := (mem_filter.mp h).2 ▸ by simp
          exact ⟨hw, by rw [pair_comm]; exact (mem_nbrs_iff.mp hm).2⟩
        · have hw := (mem_filter.mp h).1
          have hm : u1 ∈ nbrs S w := (mem_filter.mp h).2 ▸ by simp
          exact ⟨hw, by rw [pair_comm]; exact (mem_nbrs_iff.mp hm).2⟩
        · have hw := (mem_filter.mp h).1
          have hm : u1 ∈ nbrs S w := (mem_filter.mp h).2 ▸ by simp
          exact ⟨hw, by rw [pair_comm]; exact (mem_nbrs_iff.mp hm).2⟩
    rw [hEq, Finset.card_union_of_disjoint (by simp [Finset.disjoint_union_left, hdisj_01_012, hdisj_12_012]),
      Finset.card_union_of_disjoint hdisj_01_12]
  have hLu2 : (L.filter (fun w => ({u2, w} : Finset (Fin 13)) ∈ S)).card = L02.card + L12.card + L012.card := by
    have hEq : L.filter (fun w => ({u2, w} : Finset (Fin 13)) ∈ S) = L02 ∪ L12 ∪ L012 := by
      ext w; simp only [mem_filter, mem_union]
      constructor
      · rintro ⟨hw, hmem⟩
        have hu2_nb : u2 ∈ nbrs S w := mem_nbrs_iff.mpr ⟨by
          intro hEq; subst hEq; have h2H : u2 ∈ H := hHu ▸ by simp
          simp only [H, L, H_of, L_of, mem_filter, mem_univ, true_and] at h2H hw; omega,
          by rwa [pair_comm]⟩
        rcases hL_part w hw with h | h | h | h
        · rw [(mem_filter.mp h).2] at hu2_nb; simp [hu02.symm, hu12.symm] at hu2_nb
        · left; left; exact h
        · left; right; exact h
        · right; exact h
      · rintro ((h | h) | h)
        · have hw := (mem_filter.mp h).1
          have hm : u2 ∈ nbrs S w := (mem_filter.mp h).2 ▸ by simp
          exact ⟨hw, by rw [pair_comm]; exact (mem_nbrs_iff.mp hm).2⟩
        · have hw := (mem_filter.mp h).1
          have hm : u2 ∈ nbrs S w := (mem_filter.mp h).2 ▸ by simp
          exact ⟨hw, by rw [pair_comm]; exact (mem_nbrs_iff.mp hm).2⟩
        · have hw := (mem_filter.mp h).1
          have hm : u2 ∈ nbrs S w := (mem_filter.mp h).2 ▸ by simp
          exact ⟨hw, by rw [pair_comm]; exact (mem_nbrs_iff.mp hm).2⟩
    rw [hEq, Finset.card_union_of_disjoint (by simp [Finset.disjoint_union_left, hdisj_02_012, hdisj_12_012]),
      Finset.card_union_of_disjoint hdisj_02_12]
  have hne_u_L : ∀ w ∈ L, w ≠ u0 ∧ w ≠ u1 ∧ w ≠ u2 := by
    intro w hw
    have h0H : u0 ∈ H := hHu ▸ by simp
    have h1H : u1 ∈ H := hHu ▸ by simp
    have h2H : u2 ∈ H := hHu ▸ by simp
    simp only [H, L, H_of, L_of, mem_filter, mem_univ, true_and] at h0H h1H h2H hw
    exact ⟨by rintro rfl; omega, by rintro rfl; omega, by rintro rfl; omega⟩
  have hmem_edge_L : ∀ w, (w ∈ L01 → ({u0, w} : Finset (Fin 13)) ∈ S ∧ ({u1, w} : Finset (Fin 13)) ∈ S) ∧
      (w ∈ L02 → ({u0, w} : Finset (Fin 13)) ∈ S ∧ ({u2, w} : Finset (Fin 13)) ∈ S) ∧
      (w ∈ L12 → ({u1, w} : Finset (Fin 13)) ∈ S ∧ ({u2, w} : Finset (Fin 13)) ∈ S) ∧
      (w ∈ L012 → ({u0, w} : Finset (Fin 13)) ∈ S ∧ ({u1, w} : Finset (Fin 13)) ∈ S ∧ ({u2, w} : Finset (Fin 13)) ∈ S) := by
    intro w
    refine ⟨fun hw => ?_, fun hw => ?_, fun hw => ?_, fun hw => ?_⟩
    · have hnb := (mem_filter.mp hw).2
      exact ⟨by rw [pair_comm]; exact (mem_nbrs_iff.mp (hnb ▸ by simp)).2,
             by rw [pair_comm]; exact (mem_nbrs_iff.mp (hnb ▸ by simp)).2⟩
    · have hnb := (mem_filter.mp hw).2
      exact ⟨by rw [pair_comm]; exact (mem_nbrs_iff.mp (hnb ▸ by simp)).2,
             by rw [pair_comm]; exact (mem_nbrs_iff.mp (hnb ▸ by simp)).2⟩
    · have hnb := (mem_filter.mp hw).2
      exact ⟨by rw [pair_comm]; exact (mem_nbrs_iff.mp (hnb ▸ by simp)).2,
             by rw [pair_comm]; exact (mem_nbrs_iff.mp (hnb ▸ by simp)).2⟩
    · have hnb := (mem_filter.mp hw).2
      exact ⟨by rw [pair_comm]; exact (mem_nbrs_iff.mp (hnb ▸ by simp)).2,
             by rw [pair_comm]; exact (mem_nbrs_iff.mp (hnb ▸ by simp)).2,
             by rw [pair_comm]; exact (mem_nbrs_iff.mp (hnb ▸ by simp)).2⟩
  have hu0_ge4 : 4 ≤ deg S u0 := (mem_filter.mp (hHu ▸ by simp : u0 ∈ H)).2
  have hu1_ge4 : 4 ≤ deg S u1 := (mem_filter.mp (hHu ▸ by simp : u1 ∈ H)).2
  have hu2_ge4 : 4 ≤ deg S u2 := (mem_filter.mp (hHu ▸ by simp : u2 ∈ H)).2
  have hL012_deg : ∀ w ∈ L012, deg S w = 3 := fun w hw => by
    rw [deg_eq_card_nbrs hS2, (mem_filter.mp hw).2]; simp [hu01, hu02, hu12]
  -- Helper to rule out L012.card = 1 when S.card = 10
  have hno_t1_10 : S.card = 10 → L012.card = 1 → False := by
    intro hS10 ht1
    obtain ⟨w0, hw0_eq⟩ := Finset.card_eq_one.mp ht1
    have hw0 : w0 ∈ L012 := hw0_eq ▸ mem_singleton_self w0
    have hw0_odd : deg S w0 % 2 = 1 := by rw [hL012_deg w0 hw0]
    rcases hpar10 hS10 with hall | ⟨a, b, hab, hab_not, hodd⟩
    · have := hall w0; omega
    · have hw0_ab : w0 = a ∨ w0 = b := (hodd w0).mp hw0_odd
      -- The other odd vertex must have odd degree > 0, so it is in H or L!
      -- Every vertex in L \ {w0} has even degree 2!
      have hother : ∀ z : Fin 13, z ≠ w0 → deg S z % 2 = 1 → z ∈ H := by
        intro z hzw hzodd
        have hzpos : 1 ≤ deg S z := by omega
        by_cases hzH : 4 ≤ deg S z
        · exact mem_filter.mpr ⟨mem_univ _, hzH⟩
        · exfalso
          have hzL : z ∈ L := mem_filter.mpr ⟨mem_univ _, hzpos, by omega⟩
          rcases hL_part z hzL with h | h | h | h
          · have : deg S z = 2 := by rw [deg_eq_card_nbrs hS2, (mem_filter.mp h).2, Finset.card_pair hu01]
            omega
          · have : deg S z = 2 := by rw [deg_eq_card_nbrs hS2, (mem_filter.mp h).2, Finset.card_pair hu02]
            omega
          · have : deg S z = 2 := by rw [deg_eq_card_nbrs hS2, (mem_filter.mp h).2, Finset.card_pair hu12]
            omega
          · rw [hw0_eq, mem_singleton] at h; exact hzw h
      rcases hw0_ab with rfl | rfl
      · have hbH := hother b hab.symm ((hodd b).mpr (Or.inr rfl))
        rw [hHu] at hbH
        simp only [mem_insert, mem_singleton] at hbH
        rcases hbH with rfl | rfl | rfl
        · exact hab_not (by rw [pair_comm]; exact (hmem_edge_L w0).2.2.2 hw0 |>.1)
        · exact hab_not (by rw [pair_comm]; exact (hmem_edge_L w0).2.2.2 hw0 |>.2.1)
        · exact hab_not (by rw [pair_comm]; exact (hmem_edge_L w0).2.2.2 hw0 |>.2.2)
      · have haH := hother a hab ((hodd a).mpr (Or.inl rfl))
        rw [hHu] at haH
        simp only [mem_insert, mem_singleton] at haH
        rcases haH with rfl | rfl | rfl
        · exact hab_not ((hmem_edge_L w0).2.2.2 hw0).1
        · exact hab_not ((hmem_edge_L w0).2.2.2 hw0).2.1
        · exact hab_not ((hmem_edge_L w0).2.2.2 hw0).2.2
  have h3ctx : H3Ctx S u0 u1 u2 :=
    ⟨hu01, hu02, hu12, hHu, hdisj_01_02, hdisj_01_12, hdisj_02_12,
     hdisj_01_012, hdisj_02_012, hdisj_12_012, hEL_eq, hLu0, hLu1, hLu2,
     hne_u_L, hmem_edge_L, hu0_ge4, hu1_ge4, hu2_ge4, hL012_deg, hno_t1_10⟩
  rcases hshape with ⟨he01, he02n, he12n⟩ | ⟨he01, he02, he12n⟩ | ⟨he01, he02, he12⟩
  · exact solve_H3_e1 S ctx u0 u1 u2 h3ctx he01 he02n he12n
  · exact solve_H3_e2 S ctx u0 u1 u2 h3ctx he01 he02 he12n
  · exact solve_H3_e3 S ctx u0 u1 u2 h3ctx he01 he02 he12

private lemma case_H3 (S : Finset (Finset (Fin 13))) (ctx : Ctx S) (hH3eq : (H_of S).card = 3) : Goal S := by
  have ⟨hS2, hScard, hhand, _, hScard_split, hsum_H, hsum_L, _, hEH_le, _, _, _, _⟩ := ctx
  set H := H_of S
  set EH := EH_of S
  obtain ⟨h0, h1, h2, h01, h02, h12, hHeq⟩ := Finset.card_eq_three.mp hH3eq
  -- Order h0, h1, h2 so the existing edges match one of the 3 canonical shapes!
  by_cases e01 : ({h0, h1} : Finset (Fin 13)) ∈ S <;>
  by_cases e02 : ({h0, h2} : Finset (Fin 13)) ∈ S <;>
  by_cases e12 : ({h1, h2} : Finset (Fin 13)) ∈ S
  · exact solve_H3_main S ctx h0 h1 h2 h01 h02 h12 hHeq (Or.inr (Or.inr ⟨e01, e02, e12⟩))
  · exact solve_H3_main S ctx h0 h1 h2 h01 h02 h12 hHeq (Or.inr (Or.inl ⟨e01, e02, e12⟩))
  · exact solve_H3_main S ctx h1 h0 h2 h01.symm h12 h02 (by change H = _; rw [hHeq]; ext x; simp only [mem_insert, mem_singleton]; exact ⟨by rintro (rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl) <;> simp⟩)
      (Or.inr (Or.inl ⟨by rwa [pair_comm], e12, e02⟩))
  · exact solve_H3_main S ctx h0 h1 h2 h01 h02 h12 hHeq (Or.inl ⟨e01, e02, e12⟩)
  · exact solve_H3_main S ctx h2 h0 h1 h02.symm h12.symm h01 (by change H = _; rw [hHeq]; ext x; simp only [mem_insert, mem_singleton]; exact ⟨by rintro (rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl) <;> simp⟩)
      (Or.inr (Or.inl ⟨by rwa [pair_comm], by rwa [pair_comm], e01⟩))
  · exact solve_H3_main S ctx h0 h2 h1 h02 h01 h12.symm (by change H = _; rw [hHeq]; ext x; simp only [mem_insert, mem_singleton]; exact ⟨by rintro (rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl) <;> simp⟩)
      (Or.inl ⟨e02, e01, by rwa [pair_comm]⟩)
  · exact solve_H3_main S ctx h1 h2 h0 h12 h01.symm h02.symm (by change H = _; rw [hHeq]; ext x; simp only [mem_insert, mem_singleton]; exact ⟨by rintro (rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl) <;> simp⟩)
      (Or.inl ⟨e12, by rwa [pair_comm], by rwa [pair_comm]⟩)
  · -- EH = ∅ impossible!
    exfalso
    have hEH0 : EH = ∅ := by
      ext e; simp only [EH, EH_of, mem_filter, notMem_empty, iff_false]
      rintro ⟨heS, hesub⟩
      obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp (hS2 e heS)
      have hx : x ∈ ({h0, h1, h2} : Finset (Fin 13)) := hHeq ▸ hesub (mem_insert_self _ _)
      have hy : y ∈ ({h0, h1, h2} : Finset (Fin 13)) := hHeq ▸ hesub (mem_insert_of_mem (mem_singleton_self _))
      simp only [mem_insert, mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      · exact hxy rfl
      · exact e01 heS
      · exact e02 heS
      · exact e01 (by rwa [pair_comm])
      · exact hxy rfl
      · exact e12 heS
      · exact e02 (by rwa [pair_comm])
      · exact e12 (by rwa [pair_comm])
      · exact hxy rfl
    have h1 : 12 ≤ ∑ x ∈ H, deg S x := by
      calc 12 = ∑ _x ∈ H, 4 := by rw [Finset.sum_const, hH3eq]; norm_num
        _ ≤ ∑ x ∈ H, deg S x := Finset.sum_le_sum fun x hx => (mem_filter.mp hx).2
    rw [hEH0, Finset.card_empty] at hsum_H hScard_split
    omega

private lemma case_H4_k4 (S : Finset (Finset (Fin 13))) (ctx : Ctx S)
    (hH4eq : (H_of S).card = 4) (hHsum_ge16 : 16 ≤ ∑ x ∈ H_of S, deg S x)
    (hEH6 : (EH_of S).card = 6) : Goal S := by
  obtain ⟨hS2, hScard, hhand, _, hScard_split, hsum_H, hsum_L, hnbrs_L_sub_H, hEH_le, hpar11, _, hL_ge2, hdeg_split_H⟩ := ctx
  set H := H_of S
  set L := L_of S
  set EH := EH_of S
  set EL := EL_of S
  have hEH_eq : EH = H.powersetCard 2 :=
    Finset.eq_of_subset_of_card_le
      (fun e he => mem_powersetCard.mpr ⟨(mem_filter.mp he).2, hS2 e (mem_filter.mp he).1⟩)
      (by rw [Finset.card_powersetCard, hH4eq, hEH6]; decide)
  have hall_H : ∀ x ∈ H, ∀ y ∈ H, x ≠ y → ({x, y} : Finset (Fin 13)) ∈ S := by
    intro x hx y hy hxy
    have hmem : ({x, y} : Finset (Fin 13)) ∈ EH := by
      rw [hEH_eq, mem_powersetCard]
      exact ⟨by intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption,
             Finset.card_pair hxy⟩
    exact (mem_filter.mp hmem).1
  have hEL_le5 : EL.card = 4 ∨ EL.card = 5 := by omega
  rcases hEL_le5 with hEL4 | hEL5
  · -- EL.card = 4, S.card = 10 -> every w ∈ L has deg 2, |L| = 2, disjoint pairs of H -> Graph #8!
    have hL_card2 : L.card = 2 := by
      have h1 : 2 * L.card ≤ ∑ w ∈ L, deg S w := by
        calc 2 * L.card = ∑ _w ∈ L, 2 := by simp [mul_comm]
          _ ≤ ∑ w ∈ L, deg S w := Finset.sum_le_sum hL_ge2
      have h2 : ∑ w ∈ L, deg S w ≤ 3 * L.card := by
        calc ∑ w ∈ L, deg S w ≤ ∑ _w ∈ L, 3 := Finset.sum_le_sum fun w hw => (mem_filter.mp hw).2.2
          _ = 3 * L.card := by simp [mul_comm]
      omega
    obtain ⟨w4, w5, h45, hLeq⟩ := Finset.card_eq_two.mp hL_card2
    have hw4L : w4 ∈ L := hLeq ▸ by simp
    have hw5L : w5 ∈ L := hLeq ▸ by simp
    have hd45 : deg S w4 = 2 ∧ deg S w5 = 2 := by
      have hs := hsum_L
      rw [hLeq, Finset.sum_pair h45, hEL4] at hs
      have := hL_ge2 w4 hw4L; have := hL_ge2 w5 hw5L; omega
    have hn4 : (nbrs S w4).card = 2 := by rw [← deg_eq_card_nbrs hS2, hd45.1]
    have hn5 : (nbrs S w5).card = 2 := by rw [← deg_eq_card_nbrs hS2, hd45.2]
    -- Every h ∈ H has ≥ 1 neighbor in L, so nbrs S w4 ∪ nbrs S w5 = H!
    have hcov : nbrs S w4 ∪ nbrs S w5 = H := by
      ext x; simp only [mem_union]; constructor
      · rintro (h | h); exact hnbrs_L_sub_H w4 hw4L h; exact hnbrs_L_sub_H w5 hw5L h
      · intro hxH
        have hdeg := hdeg_split_H x hxH
        have hHdeg : ((H.erase x).filter (fun y => ({x, y} : Finset (Fin 13)) ∈ S)).card = 3 := by
          have hEq : (H.erase x).filter (fun y => ({x, y} : Finset (Fin 13)) ∈ S) = H.erase x := by
            ext y; simp only [mem_filter, and_iff_left_iff_imp]; intro hy
            exact hall_H x hxH y (mem_of_mem_erase hy) (mem_erase.mp hy).1.symm
          rw [hEq, Finset.card_erase_of_mem hxH, hH4eq]
        have hx4 : 4 ≤ deg S x := (mem_filter.mp hxH).2
        have hpos : 0 < (L.filter (fun w => ({x, w} : Finset (Fin 13)) ∈ S)).card := by omega
        obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
        have hwL := (mem_filter.mp hw).1
        have hxe := (mem_filter.mp hw).2
        have hne : x ≠ w := by
          rintro rfl; simp only [H, L, H_of, L_of, mem_filter, mem_univ, true_and] at hxH hwL; omega
        rw [hLeq, mem_insert, mem_singleton] at hwL
        rcases hwL with rfl | rfl
        · left; exact mem_nbrs_iff.mpr ⟨hne, by rwa [pair_comm]⟩
        · right; exact mem_nbrs_iff.mpr ⟨hne, by rwa [pair_comm]⟩
    have hdisj45 : Disjoint (nbrs S w4) (nbrs S w5) := by
      have hiu := Finset.card_union_add_card_inter (nbrs S w4) (nbrs S w5)
      rw [hcov, hH4eq, hn4, hn5] at hiu
      exact Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp (by omega))
    obtain ⟨u0, u1, hu01, h4eq⟩ := Finset.card_eq_two.mp hn4
    obtain ⟨u2, u3, hu23, h5eq⟩ := Finset.card_eq_two.mp hn5
    have hu0 : u0 ∈ nbrs S w4 := h4eq ▸ by simp
    have hu1 : u1 ∈ nbrs S w4 := h4eq ▸ by simp
    have hu2 : u2 ∈ nbrs S w5 := h5eq ▸ by simp
    have hu3 : u3 ∈ nbrs S w5 := h5eq ▸ by simp
    have hu0H : u0 ∈ H := hnbrs_L_sub_H w4 hw4L hu0
    have hu1H : u1 ∈ H := hnbrs_L_sub_H w4 hw4L hu1
    have hu2H : u2 ∈ H := hnbrs_L_sub_H w5 hw5L hu2
    have hu3H : u3 ∈ H := hnbrs_L_sub_H w5 hw5L hu3
    have hu02 : u0 ≠ u2 := fun h => Finset.disjoint_left.mp hdisj45 hu0 (h ▸ hu2)
    have hu03 : u0 ≠ u3 := fun h => Finset.disjoint_left.mp hdisj45 hu0 (h ▸ hu3)
    have hu12 : u1 ≠ u2 := fun h => Finset.disjoint_left.mp hdisj45 hu1 (h ▸ hu2)
    have hu13 : u1 ≠ u3 := fun h => Finset.disjoint_left.mp hdisj45 hu1 (h ▸ hu3)
    have hne_HL : ∀ x ∈ H, ∀ w ∈ L, x ≠ w := by
      intro x hx w hw; rintro rfl
      simp only [H, L, H_of, L_of, mem_filter, mem_univ, true_and] at hx hw; omega
    let f : ℕ → Fin 13 := fun k => match k with
      | 0 => u0 | 1 => u1 | 2 => u2 | 3 => u3 | 4 => w4 | _ => w5
    refine match_target S (targetList.get ⟨8, by decide⟩) 6 (List.get_mem _ _) (by decide) (by decide)
      (by simp [targetList]; omega) f ?_ ?_
    · intro a b ha hb heq
      have d04 := hne_HL u0 hu0H w4 hw4L; have d05 := hne_HL u0 hu0H w5 hw5L
      have d14 := hne_HL u1 hu1H w4 hw4L; have d15 := hne_HL u1 hu1H w5 hw5L
      have d24 := hne_HL u2 hu2H w4 hw4L; have d25 := hne_HL u2 hu2H w5 hw5L
      have d34 := hne_HL u3 hu3H w4 hw4L; have d35 := hne_HL u3 hu3H w5 hw5L
      interval_cases a <;> interval_cases b <;> dsimp only [f] at heq <;>
        first | rfl | exact absurd heq (by assumption) | exact absurd heq.symm (by assumption)
    · intro p hp
      simp only [targetList, List.get_eq_getElem, List.getElem_cons_succ, List.getElem_cons_zero,
        List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [f]
      · exact hall_H u0 hu0H u1 hu1H hu01
      · exact hall_H u0 hu0H u2 hu2H hu02
      · exact hall_H u0 hu0H u3 hu3H hu03
      · rw [pair_comm]; exact (mem_nbrs_iff.mp hu0).2
      · exact hall_H u1 hu1H u2 hu2H hu12
      · exact hall_H u1 hu1H u3 hu3H hu13
      · rw [pair_comm]; exact (mem_nbrs_iff.mp hu1).2
      · exact hall_H u2 hu2H u3 hu3H hu23
      · rw [pair_comm]; exact (mem_nbrs_iff.mp hu2).2
      · rw [pair_comm]; exact (mem_nbrs_iff.mp hu3).2
  · -- EL.card = 5, S.card = 11 -> all w ∈ L have even deg 2, contradiction!
    exfalso
    have hS11 : S.card = 11 := by omega
    have hall2 : ∀ w ∈ L, deg S w = 2 := by
      intro w hw
      have hge := hL_ge2 w hw; have hle := (mem_filter.mp hw).2.2; have hev := hpar11 hS11 w
      omega
    have h2L : EL.card = 2 * L.card := by
      rw [← hsum_L, Finset.sum_congr rfl hall2]; simp [mul_comm]
    omega

private lemma case_H4_k4m (S : Finset (Finset (Fin 13))) (ctx : Ctx S)
    (hH4eq : (H_of S).card = 4) (hHsum_ge16 : 16 ≤ ∑ x ∈ H_of S, deg S x)
    (hEH5 : (EH_of S).card = 5) : Goal S := by
  obtain ⟨hS2, hScard, hhand, _, hScard_split, hsum_H, hsum_L, hnbrs_L_sub_H, hEH_le, hpar11, _, hL_ge2, hdeg_split_H⟩ := ctx
  set H := H_of S
  set L := L_of S
  set EH := EH_of S
  set EL := EL_of S
  have hS11 : S.card = 11 := by omega
  have hEL6 : EL.card = 6 := by omega
  have hall2 : ∀ w ∈ L, deg S w = 2 := by
    intro w hw
    have hge := hL_ge2 w hw; have hle := (mem_filter.mp hw).2.2; have hev := hpar11 hS11 w
    omega
  have hL3 : L.card = 3 := by
    have h2L : EL.card = 2 * L.card := by
      rw [← hsum_L, Finset.sum_congr rfl hall2]; simp [mul_comm]
    omega
  have hmiss_card : (H.powersetCard 2 \ EH).card = 1 := by
    have hsub : EH ⊆ H.powersetCard 2 :=
      fun e he => mem_powersetCard.mpr ⟨(mem_filter.mp he).2, hS2 e (mem_filter.mp he).1⟩
    have h := Finset.card_sdiff_add_card_eq_card hsub
    rw [Finset.card_powersetCard, hH4eq, hEH5] at h
    change (H.powersetCard 2 \ EH).card + 5 = 6 at h; omega
  obtain ⟨emiss, hemiss_eq⟩ := Finset.card_eq_one.mp hmiss_card
  have hemiss_mem : emiss ∈ H.powersetCard 2 \ EH := hemiss_eq ▸ by simp
  have hemiss_p : emiss ∈ H.powersetCard 2 := (mem_sdiff.mp hemiss_mem).1
  have hemiss_not : emiss ∉ EH := (mem_sdiff.mp hemiss_mem).2
  obtain ⟨u2, u3, hu23, hemiss_pair⟩ := Finset.card_eq_two.mp (mem_powersetCard.mp hemiss_p).2
  have hu2H : u2 ∈ H := (mem_powersetCard.mp hemiss_p).1 (hemiss_pair ▸ by simp)
  have hu3H : u3 ∈ H := (mem_powersetCard.mp hemiss_p).1 (hemiss_pair ▸ by simp)
  have hrest_card : (H \ {u2, u3}).card = 2 := by
    have hsub : ({u2, u3} : Finset (Fin 13)) ⊆ H := by
      intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption
    have h := Finset.card_sdiff_add_card_eq_card hsub
    rw [Finset.card_pair hu23, hH4eq] at h; omega
  obtain ⟨u0, u1, hu01, hrest_eq⟩ := Finset.card_eq_two.mp hrest_card
  have hu0_mem : u0 ∈ H \ {u2, u3} := hrest_eq ▸ by simp
  have hu1_mem : u1 ∈ H \ {u2, u3} := hrest_eq ▸ by simp
  have hu0H : u0 ∈ H := (mem_sdiff.mp hu0_mem).1
  have hu1H : u1 ∈ H := (mem_sdiff.mp hu1_mem).1
  have hu02 : u0 ≠ u2 := fun h => (mem_sdiff.mp hu0_mem).2 (h ▸ by simp)
  have hu03 : u0 ≠ u3 := fun h => (mem_sdiff.mp hu0_mem).2 (h ▸ by simp)
  have hu12 : u1 ≠ u2 := fun h => (mem_sdiff.mp hu1_mem).2 (h ▸ by simp)
  have hu13 : u1 ≠ u3 := fun h => (mem_sdiff.mp hu1_mem).2 (h ▸ by simp)
  have hHeq : H = {u0, u1, u2, u3} := by
    ext x; simp only [mem_insert, mem_singleton]; constructor
    · intro hx
      by_cases h23 : x ∈ ({u2, u3} : Finset (Fin 13))
      · simp only [mem_insert, mem_singleton] at h23; rcases h23 with rfl | rfl <;> simp
      · have : x ∈ H \ {u2, u3} := mem_sdiff.mpr ⟨hx, h23⟩
        rw [hrest_eq, mem_insert, mem_singleton] at this; rcases this with rfl | rfl <;> simp
    · rintro (rfl | rfl | rfl | rfl) <;> assumption
  have hEdgeH : ∀ x ∈ H, ∀ y ∈ H, x ≠ y → ({x, y} : Finset (Fin 13)) ≠ {u2, u3} →
      ({x, y} : Finset (Fin 13)) ∈ S := by
    intro x hx y hy hxy hne
    have hp : ({x, y} : Finset (Fin 13)) ∈ H.powersetCard 2 :=
      mem_powersetCard.mpr ⟨by intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption,
        Finset.card_pair hxy⟩
    by_contra hnotS
    have hnotEH : ({x, y} : Finset (Fin 13)) ∉ EH := fun h => hnotS (mem_filter.mp h).1
    have hmem : ({x, y} : Finset (Fin 13)) ∈ H.powersetCard 2 \ EH := mem_sdiff.mpr ⟨hp, hnotEH⟩
    rw [hemiss_eq, mem_singleton, hemiss_pair] at hmem
    exact hne hmem
  have h23_notS : ({u2, u3} : Finset (Fin 13)) ∉ S := by
    intro hS
    apply hemiss_not
    rw [hemiss_pair]
    exact mem_filter.mpr ⟨hS, by intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption⟩
  have he01 : ({u0, u1} : Finset (Fin 13)) ∈ S :=
    hEdgeH u0 hu0H u1 hu1H hu01 (fun h => by have : u0 ∈ ({u2, u3} : Finset (Fin 13)) := (h ▸ by simp); simp [hu02, hu03] at this)
  have he02 : ({u0, u2} : Finset (Fin 13)) ∈ S :=
    hEdgeH u0 hu0H u2 hu2H hu02 (fun h => by have : u0 ∈ ({u2, u3} : Finset (Fin 13)) := (h ▸ by simp); simp [hu02, hu03] at this)
  have he03 : ({u0, u3} : Finset (Fin 13)) ∈ S :=
    hEdgeH u0 hu0H u3 hu3H hu03 (fun h => by have : u0 ∈ ({u2, u3} : Finset (Fin 13)) := (h ▸ by simp); simp [hu02, hu03] at this)
  have he12 : ({u1, u2} : Finset (Fin 13)) ∈ S :=
    hEdgeH u1 hu1H u2 hu2H hu12 (fun h => by have : u1 ∈ ({u2, u3} : Finset (Fin 13)) := (h ▸ by simp); simp [hu12, hu13] at this)
  have he13 : ({u1, u3} : Finset (Fin 13)) ∈ S :=
    hEdgeH u1 hu1H u3 hu3H hu13 (fun h => by have : u1 ∈ ({u2, u3} : Finset (Fin 13)) := (h ▸ by simp); simp [hu12, hu13] at this)
  -- Count L-neighbors of u0, u1, u2, u3: must be (1, 1, 2, 2)!
  let Lu : Fin 13 → Finset (Fin 13) := fun u => L.filter (fun w => ({u, w} : Finset (Fin 13)) ∈ S)
  have hdeg0 : deg S u0 = 3 + (Lu u0).card := by
    have h := hdeg_split_H u0 hu0H
    have hH0 : (H.erase u0).filter (fun y => ({u0, y} : Finset (Fin 13)) ∈ S) = H.erase u0 := by
      ext y; simp only [mem_filter, and_iff_left_iff_imp]; intro hy
      have hyH := mem_of_mem_erase hy
      rw [hHeq] at hyH; simp only [mem_insert, mem_singleton] at hyH
      rcases hyH with rfl | rfl | rfl | rfl
      · exact absurd rfl (mem_erase.mp hy).1
      · exact he01
      · exact he02
      · exact he03
    rw [hH0, Finset.card_erase_of_mem hu0H, hH4eq] at h; exact h
  have hdeg1 : deg S u1 = 3 + (Lu u1).card := by
    have h := hdeg_split_H u1 hu1H
    have hH1 : (H.erase u1).filter (fun y => ({u1, y} : Finset (Fin 13)) ∈ S) = H.erase u1 := by
      ext y; simp only [mem_filter, and_iff_left_iff_imp]; intro hy
      have hyH := mem_of_mem_erase hy
      rw [hHeq] at hyH; simp only [mem_insert, mem_singleton] at hyH
      rcases hyH with rfl | rfl | rfl | rfl
      · rw [pair_comm]; exact he01
      · exact absurd rfl (mem_erase.mp hy).1
      · exact he12
      · exact he13
    rw [hH1, Finset.card_erase_of_mem hu1H, hH4eq] at h; exact h
  have hdeg2 : deg S u2 = 2 + (Lu u2).card := by
    have h := hdeg_split_H u2 hu2H
    have hH2 : (H.erase u2).filter (fun y => ({u2, y} : Finset (Fin 13)) ∈ S) = {u0, u1} := by
      ext y; simp only [mem_filter, mem_erase, hHeq, mem_insert, mem_singleton]; constructor
      · rintro ⟨⟨hne, rfl | rfl | rfl | rfl⟩, hmem⟩
        · left; rfl
        · right; rfl
        · exact absurd rfl hne
        · exact absurd hmem h23_notS
      · rintro (rfl | rfl)
        · exact ⟨⟨hu02, Or.inl rfl⟩, by rwa [pair_comm]⟩
        · exact ⟨⟨hu12, Or.inr (Or.inl rfl)⟩, by rwa [pair_comm]⟩
    rw [hH2, Finset.card_pair hu01] at h; exact h
  have hdeg3 : deg S u3 = 2 + (Lu u3).card := by
    have h := hdeg_split_H u3 hu3H
    have hH3d : (H.erase u3).filter (fun y => ({u3, y} : Finset (Fin 13)) ∈ S) = {u0, u1} := by
      ext y; simp only [mem_filter, mem_erase, hHeq, mem_insert, mem_singleton]; constructor
      · rintro ⟨⟨hne, rfl | rfl | rfl | rfl⟩, hmem⟩
        · left; rfl
        · right; rfl
        · exact absurd (by rwa [pair_comm]) h23_notS
        · exact absurd rfl hne
      · rintro (rfl | rfl)
        · exact ⟨⟨hu03, Or.inl rfl⟩, by rwa [pair_comm]⟩
        · exact ⟨⟨hu13, Or.inr (Or.inl rfl)⟩, by rwa [pair_comm]⟩
    rw [hH3d, Finset.card_pair hu01] at h; exact h
  have hdeg_tot : deg S u0 + deg S u1 + deg S u2 + deg S u3 = 16 := by
    have hs := hsum_H
    rw [hHeq, Finset.sum_insert (by simp [hu01, hu02, hu03]),
      Finset.sum_insert (by simp [hu12, hu13]), Finset.sum_pair hu23, hEH5, hEL6] at hs
    omega
  have hu0_4 : 4 ≤ deg S u0 := (mem_filter.mp hu0H).2
  have hu1_4 : 4 ≤ deg S u1 := (mem_filter.mp hu1H).2
  have hu2_4 : 4 ≤ deg S u2 := (mem_filter.mp hu2H).2
  have hu3_4 : 4 ≤ deg S u3 := (mem_filter.mp hu3H).2
  have hLu0_1 : (Lu u0).card = 1 := by omega
  have hLu1_1 : (Lu u1).card = 1 := by omega
  have hLu2_2 : (Lu u2).card = 2 := by omega
  have hLu3_2 : (Lu u3).card = 2 := by omega
  obtain ⟨wa, hwa_eq⟩ := Finset.card_eq_one.mp hLu0_1
  obtain ⟨wb, hwb_eq⟩ := Finset.card_eq_one.mp hLu1_1
  have hwa_mem : wa ∈ Lu u0 := hwa_eq ▸ by simp
  have hwb_mem : wb ∈ Lu u1 := hwb_eq ▸ by simp
  have hwaL : wa ∈ L := (mem_filter.mp hwa_mem).1
  have hwbL : wb ∈ L := (mem_filter.mp hwb_mem).1
  have hne_HL : ∀ x ∈ H, ∀ w ∈ L, x ≠ w := by
    intro x hx w hw; rintro rfl
    simp only [H, L, H_of, L_of, mem_filter, mem_univ, true_and] at hx hw; omega
  have hnot_u0 : ∀ w ∈ L, w ≠ wa → ({u0, w} : Finset (Fin 13)) ∉ S := by
    intro w hw hne hS
    have : w ∈ Lu u0 := mem_filter.mpr ⟨hw, hS⟩
    rw [hwa_eq, mem_singleton] at this; exact hne this
  have hnot_u1 : ∀ w ∈ L, w ≠ wb → ({u1, w} : Finset (Fin 13)) ∉ S := by
    intro w hw hne hS
    have : w ∈ Lu u1 := mem_filter.mpr ⟨hw, hS⟩
    rw [hwb_eq, mem_singleton] at this; exact hne this
  -- Any w ∈ L with w ≠ wa and w ≠ wb has nbrs S w = {u2, u3}!
  have hnbrs_23 : ∀ w ∈ L, w ≠ wa → w ≠ wb →
      ({u2, w} : Finset (Fin 13)) ∈ S ∧ ({u3, w} : Finset (Fin 13)) ∈ S := by
    intro w hw hna hnb
    have hsub : nbrs S w ⊆ {u2, u3} := by
      intro x hx
      have hxH := hnbrs_L_sub_H w hw hx
      rw [hHeq] at hxH; simp only [mem_insert, mem_singleton] at hxH ⊢
      rcases hxH with rfl | rfl | rfl | rfl
      · exact absurd (by rw [pair_comm]; exact (mem_nbrs_iff.mp hx).2) (hnot_u0 w hw hna)
      · exact absurd (by rw [pair_comm]; exact (mem_nbrs_iff.mp hx).2) (hnot_u1 w hw hnb)
      · left; rfl
      · right; rfl
    have hEq : nbrs S w = {u2, u3} := Finset.eq_of_subset_of_card_le hsub
      (by rw [Finset.card_pair hu23, ← deg_eq_card_nbrs hS2, hall2 w hw])
    exact ⟨by rw [pair_comm]; exact (mem_nbrs_iff.mp (hEq ▸ by simp)).2,
           by rw [pair_comm]; exact (mem_nbrs_iff.mp (hEq ▸ by simp)).2⟩
  by_cases hab_eq : wa = wb
  · -- Graph #6: wa = wb, two remaining vertices w5, w6 in L \ {wa} both adj to {u2, u3}!
    subst hab_eq
    have hrem : (L.erase wa).card = 2 := by rw [Finset.card_erase_of_mem hwaL, hL3]
    obtain ⟨w5, w6, h56, hrem_eq⟩ := Finset.card_eq_two.mp hrem
    have hw5_mem : w5 ∈ L.erase wa := hrem_eq ▸ by simp
    have hw6_mem : w6 ∈ L.erase wa := hrem_eq ▸ by simp
    have hw5L : w5 ∈ L := mem_of_mem_erase hw5_mem
    have hw6L : w6 ∈ L := mem_of_mem_erase hw6_mem
    have h5a : w5 ≠ wa := (mem_erase.mp hw5_mem).1
    have h6a : w6 ≠ wa := (mem_erase.mp hw6_mem).1
    have h5_23 := hnbrs_23 w5 hw5L h5a h5a
    have h6_23 := hnbrs_23 w6 hw6L h6a h6a
    let f : ℕ → Fin 13 := fun k => match k with
      | 0 => u0 | 1 => u1 | 2 => u2 | 3 => u3 | 4 => wa | 5 => w5 | _ => w6
    refine match_target S (targetList.get ⟨6, by decide⟩) 7 (List.get_mem _ _) (by decide) (by decide)
      (by simp [targetList]; omega) f ?_ ?_
    · intro a b ha hb heq
      have d0a := hne_HL u0 hu0H wa hwaL; have d05 := hne_HL u0 hu0H w5 hw5L; have d06 := hne_HL u0 hu0H w6 hw6L
      have d1a := hne_HL u1 hu1H wa hwaL; have d15 := hne_HL u1 hu1H w5 hw5L; have d16 := hne_HL u1 hu1H w6 hw6L
      have d2a := hne_HL u2 hu2H wa hwaL; have d25 := hne_HL u2 hu2H w5 hw5L; have d26 := hne_HL u2 hu2H w6 hw6L
      have d3a := hne_HL u3 hu3H wa hwaL; have d35 := hne_HL u3 hu3H w5 hw5L; have d36 := hne_HL u3 hu3H w6 hw6L
      interval_cases a <;> interval_cases b <;> dsimp only [f] at heq <;>
        first | rfl | exact absurd heq (by assumption) | exact absurd heq.symm (by assumption)
    · intro p hp
      simp only [targetList, List.get_eq_getElem, List.getElem_cons_succ, List.getElem_cons_zero,
        List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [f]
      · exact he01
      · exact he02
      · exact he03
      · exact (mem_filter.mp hwa_mem).2
      · exact he12
      · exact he13
      · exact (mem_filter.mp hwb_mem).2
      · exact h5_23.1
      · exact h6_23.1
      · exact h5_23.2
      · exact h6_23.2
  · -- Graph #7: wa ≠ wb, 3rd vertex wc ∈ L \ {wa, wb} adj to {u2, u3}!
    have hrem : (L \ {wa, wb}).card = 1 := by
      have hsub : ({wa, wb} : Finset (Fin 13)) ⊆ L := by
        intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption
      have h := Finset.card_sdiff_add_card_eq_card hsub
      rw [Finset.card_pair hab_eq, hL3] at h; omega
    obtain ⟨wc, hwc_eq⟩ := Finset.card_eq_one.mp hrem
    have hwc_mem : wc ∈ L \ {wa, wb} := hwc_eq ▸ by simp
    have hwcL : wc ∈ L := (mem_sdiff.mp hwc_mem).1
    have hca : wc ≠ wa := fun h => (mem_sdiff.mp hwc_mem).2 (h ▸ by simp)
    have hcb : wc ≠ wb := fun h => (mem_sdiff.mp hwc_mem).2 (h ▸ by simp)
    have hc_23 := hnbrs_23 wc hwcL hca hcb
    -- wa has deg 2, adj to u0, not u1 -> adj to exactly one of u2, u3!
    have hwa_23 : ({u2, wa} : Finset (Fin 13)) ∈ S ∨ ({u3, wa} : Finset (Fin 13)) ∈ S := by
      by_contra hnone; push Not at hnone
      have hsub : nbrs S wa ⊆ {u0} := by
        intro x hx
        have hxH := hnbrs_L_sub_H wa hwaL hx
        rw [hHeq] at hxH; simp only [mem_insert, mem_singleton] at hxH ⊢
        rcases hxH with rfl | rfl | rfl | rfl
        · rfl
        · exact absurd (by rw [pair_comm]; exact (mem_nbrs_iff.mp hx).2) (hnot_u1 wa hwaL hab_eq)
        · exact absurd (by rw [pair_comm]; exact (mem_nbrs_iff.mp hx).2) hnone.1
        · exact absurd (by rw [pair_comm]; exact (mem_nbrs_iff.mp hx).2) hnone.2
      have := Finset.card_le_card hsub
      rw [Finset.card_singleton, ← deg_eq_card_nbrs hS2, hall2 wa hwaL] at this; omega
    have hwb_23 : ({u2, wb} : Finset (Fin 13)) ∈ S ∨ ({u3, wb} : Finset (Fin 13)) ∈ S := by
      by_contra hnone; push Not at hnone
      have hsub : nbrs S wb ⊆ {u1} := by
        intro x hx
        have hxH := hnbrs_L_sub_H wb hwbL hx
        rw [hHeq] at hxH; simp only [mem_insert, mem_singleton] at hxH ⊢
        rcases hxH with rfl | rfl | rfl | rfl
        · exact absurd (by rw [pair_comm]; exact (mem_nbrs_iff.mp hx).2) (hnot_u0 wb hwbL (Ne.symm hab_eq))
        · rfl
        · exact absurd (by rw [pair_comm]; exact (mem_nbrs_iff.mp hx).2) hnone.1
        · exact absurd (by rw [pair_comm]; exact (mem_nbrs_iff.mp hx).2) hnone.2
      have := Finset.card_le_card hsub
      rw [Finset.card_singleton, ← deg_eq_card_nbrs hS2, hall2 wb hwbL] at this; omega
    -- Cannot both be u2 (since Lu u2 has card 2 and already contains wc!) nor both u3!
    have hwa_u2_not_wb : ({u2, wa} : Finset (Fin 13)) ∈ S → ({u2, wb} : Finset (Fin 13)) ∉ S := by
      intro h1 h2
      have hsub : ({wa, wb, wc} : Finset (Fin 13)) ⊆ Lu u2 := by
        intro w hw; simp only [mem_insert, mem_singleton] at hw
        rcases hw with rfl | rfl | rfl
        · exact mem_filter.mpr ⟨hwaL, h1⟩
        · exact mem_filter.mpr ⟨hwbL, h2⟩
        · exact mem_filter.mpr ⟨hwcL, hc_23.1⟩
      have hle := Finset.card_le_card hsub
      rw [hLu2_2, Finset.card_insert_of_notMem (by simp [hab_eq, hca.symm]), Finset.card_pair hcb.symm] at hle
      omega
    have hwa_u3_not_wb : ({u3, wa} : Finset (Fin 13)) ∈ S → ({u3, wb} : Finset (Fin 13)) ∉ S := by
      intro h1 h2
      have hsub : ({wa, wb, wc} : Finset (Fin 13)) ⊆ Lu u3 := by
        intro w hw; simp only [mem_insert, mem_singleton] at hw
        rcases hw with rfl | rfl | rfl
        · exact mem_filter.mpr ⟨hwaL, h1⟩
        · exact mem_filter.mpr ⟨hwbL, h2⟩
        · exact mem_filter.mpr ⟨hwcL, hc_23.2⟩
      have hle := Finset.card_le_card hsub
      rw [hLu3_2, Finset.card_insert_of_notMem (by simp [hab_eq, hca.symm]), Finset.card_pair hcb.symm] at hle
      omega
    -- Helper for Graph #7 given (v2, v3) such that {v2, wa}, {v3, wb}, {v2, wc}, {v3, wc} ∈ S!
    have mk7 : ∀ (v2 v3 : Fin 13), v2 ≠ v3 → u0 ≠ v2 → u0 ≠ v3 → u1 ≠ v2 → u1 ≠ v3 →
        v2 ∈ H → v3 ∈ H →
        ({u0, v2} : Finset (Fin 13)) ∈ S → ({u0, v3} : Finset (Fin 13)) ∈ S →
        ({u1, v2} : Finset (Fin 13)) ∈ S → ({u1, v3} : Finset (Fin 13)) ∈ S →
        ({v2, wa} : Finset (Fin 13)) ∈ S → ({v3, wb} : Finset (Fin 13)) ∈ S →
        ({v2, wc} : Finset (Fin 13)) ∈ S → ({v3, wc} : Finset (Fin 13)) ∈ S →
        ∃ E : List (ℕ × ℕ), E ∈ targetList ∧
          ∃ (idx : Fin E.length ≃ ↥S) (v : Fin 13 → ℕ), Function.Injective v ∧
            ∀ i, ∃ x y, v x = (E.get i).1 ∧ v y = (E.get i).2 ∧ (idx i).val = {x, y} := by
      intro v2 v3 hv23 h0v2 h0v3 h1v2 h1v3 hv2H hv3H h02s h03s h12s h13s h2a h3b h2c h3c
      let f : ℕ → Fin 13 := fun k => match k with
        | 0 => u0 | 1 => u1 | 2 => v2 | 3 => v3 | 4 => wa | 5 => wb | _ => wc
      refine match_target S (targetList.get ⟨7, by decide⟩) 7 (List.get_mem _ _) (by decide) (by decide)
        (by simp [targetList]; omega) f ?_ ?_
      · intro a b ha hb heq
        have d0a := hne_HL u0 hu0H wa hwaL; have d0b := hne_HL u0 hu0H wb hwbL; have d0c := hne_HL u0 hu0H wc hwcL
        have d1a := hne_HL u1 hu1H wa hwaL; have d1b := hne_HL u1 hu1H wb hwbL; have d1c := hne_HL u1 hu1H wc hwcL
        have d2a := hne_HL v2 hv2H wa hwaL; have d2b := hne_HL v2 hv2H wb hwbL; have d2c := hne_HL v2 hv2H wc hwcL
        have d3a := hne_HL v3 hv3H wa hwaL; have d3b := hne_HL v3 hv3H wb hwbL; have d3c := hne_HL v3 hv3H wc hwcL
        interval_cases a <;> interval_cases b <;> dsimp only [f] at heq <;>
          first | rfl | exact absurd heq (by assumption) | exact absurd heq.symm (by assumption)
      · intro p hp
        simp only [targetList, List.get_eq_getElem, List.getElem_cons_succ, List.getElem_cons_zero,
          List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [f]
        · exact he01
        · exact h02s
        · exact h03s
        · exact (mem_filter.mp hwa_mem).2
        · exact h12s
        · exact h13s
        · exact (mem_filter.mp hwb_mem).2
        · exact h2a
        · exact h2c
        · exact h3b
        · exact h3c
    rcases hwa_23 with h2a | h3a
    · have h3b := hwb_23.resolve_left (hwa_u2_not_wb h2a)
      exact mk7 u2 u3 hu23 hu02 hu03 hu12 hu13 hu2H hu3H he02 he03 he12 he13 h2a h3b hc_23.1 hc_23.2
    · have h2b := hwb_23.resolve_right (hwa_u3_not_wb h3a)
      exact mk7 u3 u2 hu23.symm hu03 hu02 hu13 hu12 hu3H hu2H he03 he02 he13 he12 h3a h2b hc_23.2 hc_23.1

private lemma case_H4 (S : Finset (Finset (Fin 13))) (ctx : Ctx S) (hH4eq : (H_of S).card = 4) : Goal S := by
  have ⟨_, hScard, hhand, _, hScard_split, hsum_H, hsum_L, _, hEH_le, _, _, _, _⟩ := ctx
  set H := H_of S
  set EH := EH_of S
  have hHsum_ge16 : 16 ≤ ∑ x ∈ H, deg S x := by
    calc 16 = ∑ _x ∈ H, 4 := by rw [Finset.sum_const, hH4eq]; norm_num
      _ ≤ ∑ x ∈ H, deg S x := Finset.sum_le_sum fun x hx => (mem_filter.mp hx).2
  have hEH_le6 : EH.card ≤ 6 := by rw [hH4eq] at hEH_le; exact hEH_le
  have hEH_cases : EH.card = 6 ∨ EH.card = 5 := by omega
  rcases hEH_cases with hEH6 | hEH5
  · exact case_H4_k4 S ctx hH4eq hHsum_ge16 hEH6
  · exact case_H4_k4m S ctx hH4eq hHsum_ge16 hEH5

private lemma case_H5 (S : Finset (Finset (Fin 13))) (ctx : Ctx S) (hH5eq : (H_of S).card = 5) : Goal S := by
  obtain ⟨hS2, hScard, hhand, _, hScard_split, hsum_H, hsum_L, _, hEH_le, _, _, hL_ge2, hdeg_split_H⟩ := ctx
  set H := H_of S
  set L := L_of S
  set EH := EH_of S
  set EL := EL_of S
  have hHsum_ge20 : 20 ≤ ∑ x ∈ H, deg S x := by
    calc 20 = ∑ _x ∈ H, 4 := by rw [Finset.sum_const, hH5eq]; norm_num
      _ ≤ ∑ x ∈ H, deg S x := Finset.sum_le_sum fun x hx => (mem_filter.mp hx).2
  have hEH_le10 : EH.card ≤ 10 := by rw [hH5eq] at hEH_le; exact hEH_le
  have hEL_le2 : EL.card ≤ 2 := by omega
  have hEL_ne1 : EL.card ≠ 1 := by
    intro h1
    have hLne : L.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.sum_empty] at hsum_L; omega
    obtain ⟨w, hw⟩ := hLne
    have := Finset.single_le_sum (f := deg S) (fun _ _ => Nat.zero_le _) hw
    have := hL_ge2 w hw; omega
  have hEL_cases : EL.card = 0 ∨ EL.card = 2 := by omega
  rcases hEL_cases with hEL0 | hEL2
  · -- EH = K5 -> Graph #10!
    have hEH10 : EH.card = 10 := by omega
    have hEH_eq : EH = H.powersetCard 2 :=
      Finset.eq_of_subset_of_card_le
        (fun e he => mem_powersetCard.mpr ⟨(mem_filter.mp he).2, hS2 e (mem_filter.mp he).1⟩)
        (by rw [Finset.card_powersetCard, hH5eq, hEH10]; decide)
    have hall_H : ∀ x ∈ H, ∀ y ∈ H, x ≠ y → ({x, y} : Finset (Fin 13)) ∈ S := by
      intro x hx y hy hxy
      have hmem : ({x, y} : Finset (Fin 13)) ∈ EH := by
        rw [hEH_eq, mem_powersetCard]
        exact ⟨by intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption,
               Finset.card_pair hxy⟩
      exact (mem_filter.mp hmem).1
    obtain ⟨u0, u1, u2, u3, u4, h01, h02, h03, h04, h12, h13, h14, h23, h24, h34, hHeq⟩ :=
      card_eq_five_iff.mp hH5eq
    have hu0H : u0 ∈ H := hHeq ▸ by simp
    have hu1H : u1 ∈ H := hHeq ▸ by simp
    have hu2H : u2 ∈ H := hHeq ▸ by simp
    have hu3H : u3 ∈ H := hHeq ▸ by simp
    have hu4H : u4 ∈ H := hHeq ▸ by simp
    let f : ℕ → Fin 13 := fun k => match k with
      | 0 => u0 | 1 => u1 | 2 => u2 | 3 => u3 | _ => u4
    refine match_target S (targetList.get ⟨10, by decide⟩) 5 (List.get_mem _ _) (by decide) (by decide)
      (by simp [targetList]; omega) f ?_ ?_
    · intro a b ha hb heq
      interval_cases a <;> interval_cases b <;> dsimp only [f] at heq <;>
        first | rfl | exact absurd heq (by assumption) | exact absurd heq.symm (by assumption)
    · intro p hp
      simp only [targetList, List.get_eq_getElem, List.getElem_cons_succ, List.getElem_cons_zero,
        List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [f]
      · exact hall_H u0 hu0H u1 hu1H h01
      · exact hall_H u0 hu0H u2 hu2H h02
      · exact hall_H u0 hu0H u3 hu3H h03
      · exact hall_H u0 hu0H u4 hu4H h04
      · exact hall_H u1 hu1H u2 hu2H h12
      · exact hall_H u1 hu1H u3 hu3H h13
      · exact hall_H u1 hu1H u4 hu4H h14
      · exact hall_H u2 hu2H u3 hu3H h23
      · exact hall_H u2 hu2H u4 hu4H h24
      · exact hall_H u3 hu3H u4 hu4H h34
  · -- EH = K5 - e, EL.card = 2, S.card = 11 -> Graph #9!
    have hEH9 : EH.card = 9 := by omega
    have hS11 : S.card = 11 := by omega
    have hL1 : L.card = 1 := by
      have h1 : 2 * L.card ≤ ∑ w ∈ L, deg S w := by
        calc 2 * L.card = ∑ _w ∈ L, 2 := by simp [mul_comm]
          _ ≤ ∑ w ∈ L, deg S w := Finset.sum_le_sum hL_ge2
      have hne : L.Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.sum_empty] at hsum_L; omega
      have := Finset.card_pos.mpr hne; omega
    obtain ⟨w5, hw5_eq⟩ := Finset.card_eq_one.mp hL1
    have hw5L : w5 ∈ L := hw5_eq ▸ by simp
    have hdw5 : deg S w5 = 2 := by rw [hw5_eq, Finset.sum_singleton] at hsum_L; omega
    have hmiss_card : (H.powersetCard 2 \ EH).card = 1 := by
      have hsub : EH ⊆ H.powersetCard 2 :=
        fun e he => mem_powersetCard.mpr ⟨(mem_filter.mp he).2, hS2 e (mem_filter.mp he).1⟩
      have h := Finset.card_sdiff_add_card_eq_card hsub
      rw [Finset.card_powersetCard, hH5eq, hEH9] at h
      change (H.powersetCard 2 \ EH).card + 9 = 10 at h; omega
    obtain ⟨emiss, hemiss_eq⟩ := Finset.card_eq_one.mp hmiss_card
    have hemiss_mem : emiss ∈ H.powersetCard 2 \ EH := hemiss_eq ▸ by simp
    have hemiss_p : emiss ∈ H.powersetCard 2 := (mem_sdiff.mp hemiss_mem).1
    have hemiss_not : emiss ∉ EH := (mem_sdiff.mp hemiss_mem).2
    obtain ⟨u3, u4, hu34, hemiss_pair⟩ := Finset.card_eq_two.mp (mem_powersetCard.mp hemiss_p).2
    have hu3H : u3 ∈ H := (mem_powersetCard.mp hemiss_p).1 (hemiss_pair ▸ by simp)
    have hu4H : u4 ∈ H := (mem_powersetCard.mp hemiss_p).1 (hemiss_pair ▸ by simp)
    have hrest_card : (H \ {u3, u4}).card = 3 := by
      have hsub : ({u3, u4} : Finset (Fin 13)) ⊆ H := by
        intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption
      have h := Finset.card_sdiff_add_card_eq_card hsub
      rw [Finset.card_pair hu34, hH5eq] at h; omega
    obtain ⟨u0, u1, u2, h01, h02, h12, hrest_eq⟩ := Finset.card_eq_three.mp hrest_card
    have hu0_mem : u0 ∈ H \ {u3, u4} := hrest_eq ▸ by simp
    have hu1_mem : u1 ∈ H \ {u3, u4} := hrest_eq ▸ by simp
    have hu2_mem : u2 ∈ H \ {u3, u4} := hrest_eq ▸ by simp
    have hu0H : u0 ∈ H := (mem_sdiff.mp hu0_mem).1
    have hu1H : u1 ∈ H := (mem_sdiff.mp hu1_mem).1
    have hu2H : u2 ∈ H := (mem_sdiff.mp hu2_mem).1
    have h03 : u0 ≠ u3 := fun h => (mem_sdiff.mp hu0_mem).2 (h ▸ by simp)
    have h04 : u0 ≠ u4 := fun h => (mem_sdiff.mp hu0_mem).2 (h ▸ by simp)
    have h13 : u1 ≠ u3 := fun h => (mem_sdiff.mp hu1_mem).2 (h ▸ by simp)
    have h14 : u1 ≠ u4 := fun h => (mem_sdiff.mp hu1_mem).2 (h ▸ by simp)
    have h23 : u2 ≠ u3 := fun h => (mem_sdiff.mp hu2_mem).2 (h ▸ by simp)
    have h24 : u2 ≠ u4 := fun h => (mem_sdiff.mp hu2_mem).2 (h ▸ by simp)
    have hEdgeH : ∀ x ∈ H, ∀ y ∈ H, x ≠ y → ({x, y} : Finset (Fin 13)) ≠ {u3, u4} →
        ({x, y} : Finset (Fin 13)) ∈ S := by
      intro x hx y hy hxy hne
      have hp : ({x, y} : Finset (Fin 13)) ∈ H.powersetCard 2 :=
        mem_powersetCard.mpr ⟨by intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption,
          Finset.card_pair hxy⟩
      by_contra hnotS
      have hnotEH : ({x, y} : Finset (Fin 13)) ∉ EH := fun h => hnotS (mem_filter.mp h).1
      have hmem : ({x, y} : Finset (Fin 13)) ∈ H.powersetCard 2 \ EH := mem_sdiff.mpr ⟨hp, hnotEH⟩
      rw [hemiss_eq, mem_singleton, hemiss_pair] at hmem
      exact hne hmem
    have h34_notS : ({u3, u4} : Finset (Fin 13)) ∉ S := by
      intro hS
      apply hemiss_not; rw [hemiss_pair]
      exact mem_filter.mpr ⟨hS, by intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption⟩
    -- Both u3 and u4 have only 3 neighbors in H, so they MUST both be adjacent to w5!
    have h35 : ({u3, w5} : Finset (Fin 13)) ∈ S := by
      have h := hdeg_split_H u3 hu3H
      have hH3le : ((H.erase u3).filter (fun y => ({u3, y} : Finset (Fin 13)) ∈ S)).card ≤ 3 := by
        have hsub : (H.erase u3).filter (fun y => ({u3, y} : Finset (Fin 13)) ∈ S) ⊆ (H.erase u3).erase u4 := by
          intro y hy
          refine mem_erase.mpr ⟨fun hEq => ?_, (mem_filter.mp hy).1⟩
          subst hEq; exact h34_notS (mem_filter.mp hy).2
        have hle := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem (mem_erase.mpr ⟨hu34.symm, hu4H⟩),
          Finset.card_erase_of_mem hu3H, hH5eq] at hle; exact hle
      have h4 : 4 ≤ deg S u3 := (mem_filter.mp hu3H).2
      have hpos : 0 < (L.filter (fun w => ({u3, w} : Finset (Fin 13)) ∈ S)).card := by omega
      obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
      have hwL := (mem_filter.mp hw).1
      rw [hw5_eq, mem_singleton] at hwL; subst hwL
      exact (mem_filter.mp hw).2
    have h45 : ({u4, w5} : Finset (Fin 13)) ∈ S := by
      have h := hdeg_split_H u4 hu4H
      have hH4le : ((H.erase u4).filter (fun y => ({u4, y} : Finset (Fin 13)) ∈ S)).card ≤ 3 := by
        have hsub : (H.erase u4).filter (fun y => ({u4, y} : Finset (Fin 13)) ∈ S) ⊆ (H.erase u4).erase u3 := by
          intro y hy
          refine mem_erase.mpr ⟨fun hEq => ?_, (mem_filter.mp hy).1⟩
          subst hEq; exact h34_notS (by rw [pair_comm]; exact (mem_filter.mp hy).2)
        have hle := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem (mem_erase.mpr ⟨hu34, hu3H⟩),
          Finset.card_erase_of_mem hu4H, hH5eq] at hle; exact hle
      have h4 : 4 ≤ deg S u4 := (mem_filter.mp hu4H).2
      have hpos : 0 < (L.filter (fun w => ({u4, w} : Finset (Fin 13)) ∈ S)).card := by omega
      obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
      have hwL := (mem_filter.mp hw).1
      rw [hw5_eq, mem_singleton] at hwL; subst hwL
      exact (mem_filter.mp hw).2
    have hne_HL : ∀ x ∈ H, x ≠ w5 := by
      intro x hx; rintro rfl
      simp only [H, L, H_of, L_of, mem_filter, mem_univ, true_and] at hx hw5L; omega
    let f : ℕ → Fin 13 := fun k => match k with
      | 0 => u0 | 1 => u1 | 2 => u2 | 3 => u3 | 4 => u4 | _ => w5
    refine match_target S (targetList.get ⟨9, by decide⟩) 6 (List.get_mem _ _) (by decide) (by decide)
      (by simp [targetList]; omega) f ?_ ?_
    · intro a b ha hb heq
      have d05 := hne_HL u0 hu0H; have d15 := hne_HL u1 hu1H; have d25 := hne_HL u2 hu2H
      have d35 := hne_HL u3 hu3H; have d45 := hne_HL u4 hu4H
      interval_cases a <;> interval_cases b <;> dsimp only [f] at heq <;>
        first | rfl | exact absurd heq (by assumption) | exact absurd heq.symm (by assumption)
    · intro p hp
      simp only [targetList, List.get_eq_getElem, List.getElem_cons_succ, List.getElem_cons_zero,
        List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [f]
      · exact hEdgeH u0 hu0H u1 hu1H h01 (fun h => by have : u0 ∈ ({u3, u4} : Finset (Fin 13)) := (h ▸ by simp); simp [h03, h04] at this)
      · exact hEdgeH u0 hu0H u2 hu2H h02 (fun h => by have : u0 ∈ ({u3, u4} : Finset (Fin 13)) := (h ▸ by simp); simp [h03, h04] at this)
      · exact hEdgeH u0 hu0H u3 hu3H h03 (fun h => by have : u0 ∈ ({u3, u4} : Finset (Fin 13)) := (h ▸ by simp); simp [h03, h04] at this)
      · exact hEdgeH u0 hu0H u4 hu4H h04 (fun h => by have : u0 ∈ ({u3, u4} : Finset (Fin 13)) := (h ▸ by simp); simp [h03, h04] at this)
      · exact hEdgeH u1 hu1H u2 hu2H h12 (fun h => by have : u1 ∈ ({u3, u4} : Finset (Fin 13)) := (h ▸ by simp); simp [h13, h14] at this)
      · exact hEdgeH u1 hu1H u3 hu3H h13 (fun h => by have : u1 ∈ ({u3, u4} : Finset (Fin 13)) := (h ▸ by simp); simp [h13, h14] at this)
      · exact hEdgeH u1 hu1H u4 hu4H h14 (fun h => by have : u1 ∈ ({u3, u4} : Finset (Fin 13)) := (h ▸ by simp); simp [h13, h14] at this)
      · exact hEdgeH u2 hu2H u3 hu3H h23 (fun h => by have : u2 ∈ ({u3, u4} : Finset (Fin 13)) := (h ▸ by simp); simp [h23, h24] at this)
      · exact hEdgeH u2 hu2H u4 hu4H h24 (fun h => by have : u2 ∈ ({u3, u4} : Finset (Fin 13)) := (h ▸ by simp); simp [h23, h24] at this)
      · exact h35
      · exact h45


private lemma h2_proof : OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R2.H2 := by
  intro P S hP2 hPcard hPeven hSP hdegsum hH3
  have hS2 : ∀ e ∈ S, e.card = 2 := fun e he => hP2 e (hSP he)
  have hScard : S.card ≤ 11 := (Finset.card_le_card hSP).trans hPcard
  have hhand : ∑ x : Fin 13, deg S x = 2 * S.card := handshaking hS2
  let H : Finset (Fin 13) := H_of S
  let L : Finset (Fin 13) := L_of S
  let EH : Finset (Finset (Fin 13)) := EH_of S
  let EL : Finset (Finset (Fin 13)) := EL_of S
  have hH3' : 3 ≤ H.card := hH3
  have hScard_split : S.card = EH.card + EL.card := by
    have h := Finset.card_sdiff_add_card_eq_card (filter_subset (fun e => e ⊆ H_of S) S)
    dsimp only [EL, EH, EL_of, EH_of]; omega
  -- Every edge of S has at least one endpoint in H!
  have hedge_hits_H : ∀ e ∈ S, (e ∩ H).Nonempty := by
    intro e he
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp (hS2 e he)
    have hds := hdegsum x y hxy he
    by_cases hx : 4 ≤ deg S x
    · exact ⟨x, mem_inter.mpr ⟨mem_insert_self _ _, mem_filter.mpr ⟨mem_univ _, hx⟩⟩⟩
    · have hy : 4 ≤ deg S y := by dsimp only [deg] at hx ⊢; omega
      exact ⟨y, mem_inter.mpr ⟨mem_insert_of_mem (mem_singleton_self _), mem_filter.mpr ⟨mem_univ _, hy⟩⟩⟩
  have hEL_inter_H : ∀ e ∈ EL, (e ∩ H).card = 1 := by
    intro e he
    have heS : e ∈ S := (mem_sdiff.mp he).1
    have heNot : ¬ e ⊆ H := by
      intro hsub
      exact (mem_sdiff.mp he).2 (mem_filter.mpr ⟨heS, hsub⟩)
    have hpos : 1 ≤ (e ∩ H).card := Finset.card_pos.mpr (hedge_hits_H e heS)
    have hlt : (e ∩ H).card < 2 := by
      by_contra hge
      have hle : (e ∩ H).card ≤ e.card := Finset.card_le_card inter_subset_left
      have heq : e ∩ H = e := Finset.eq_of_subset_of_card_le inter_subset_left (by rw [hS2 e heS]; omega)
      exact heNot (heq ▸ inter_subset_right)
    omega
  have hEL_inter_L : ∀ e ∈ EL, (e ∩ L).card = 1 := by
    intro e he
    have heS : e ∈ S := (mem_sdiff.mp he).1
    obtain ⟨x, y, hxy, hpair⟩ := Finset.card_eq_two.mp (hS2 e heS)
    have h1 := hEL_inter_H e he
    have hpos_x : 1 ≤ deg S x := Finset.card_pos.mpr ⟨e, mem_filter.mpr ⟨heS, hpair ▸ mem_insert_self _ _⟩⟩
    have hpos_y : 1 ≤ deg S y := Finset.card_pos.mpr ⟨e, mem_filter.mpr ⟨heS, hpair ▸ mem_insert_of_mem (mem_singleton_self _)⟩⟩
    rw [hpair] at h1 ⊢
    by_cases hx : x ∈ H <;> by_cases hy : y ∈ H
    · have : ({x, y} ∩ H : Finset (Fin 13)) = {x, y} := by ext z; simp [hx, hy]
      rw [this, Finset.card_pair hxy] at h1; omega
    · have hyL : y ∈ L := by
        simp only [H, H_of, mem_filter, mem_univ, true_and, not_le] at hy
        exact mem_filter.mpr ⟨mem_univ _, hpos_y, by omega⟩
      have hxL : x ∉ L := by
        simp only [H, H_of, mem_filter, mem_univ, true_and] at hx
        simp only [L, L_of, mem_filter, mem_univ, true_and]; omega
      have : ({x, y} ∩ L : Finset (Fin 13)) = {y} := by
        ext z; simp only [mem_inter, mem_insert, mem_singleton]; constructor
        · rintro ⟨rfl | rfl, hz⟩; exact absurd hz hxL; rfl
        · rintro rfl; exact ⟨Or.inr rfl, hyL⟩
      rw [this, Finset.card_singleton]
    · have hxL : x ∈ L := by
        simp only [H, H_of, mem_filter, mem_univ, true_and, not_le] at hx
        exact mem_filter.mpr ⟨mem_univ _, hpos_x, by omega⟩
      have hyL : y ∉ L := by
        simp only [H, H_of, mem_filter, mem_univ, true_and] at hy
        simp only [L, L_of, mem_filter, mem_univ, true_and]; omega
      have : ({x, y} ∩ L : Finset (Fin 13)) = {x} := by
        ext z; simp only [mem_inter, mem_insert, mem_singleton]; constructor
        · rintro ⟨rfl | rfl, hz⟩; rfl; exact absurd hz hyL
        · rintro rfl; exact ⟨Or.inl rfl, hxL⟩
      rw [this, Finset.card_singleton]
    · have : ({x, y} ∩ H : Finset (Fin 13)) = ∅ := by
        ext z; simp only [mem_inter, mem_insert, mem_singleton, notMem_empty, iff_false]
        rintro ⟨rfl | rfl, hz⟩; exact hx hz; exact hy hz
      rw [this, Finset.card_empty] at h1; omega
  have hsum_H : ∑ x ∈ H, deg S x = 2 * EH.card + EL.card := by
    rw [sum_deg_subset]
    have hdisj : Disjoint EH EL := disjoint_sdiff
    have hunion : EH ∪ EL = S := Finset.union_sdiff_of_subset (filter_subset _ _)
    rw [← hunion, Finset.sum_union hdisj]
    have h1 : ∑ e ∈ EH, (e ∩ H).card = 2 * EH.card := by
      have : ∀ e ∈ EH, (e ∩ H).card = 2 := by
        intro e he
        rw [Finset.inter_eq_left.mpr (mem_filter.mp he).2]
        exact hS2 e (mem_filter.mp he).1
      rw [Finset.sum_congr rfl this]; simp [mul_comm]
    have h2 : ∑ e ∈ EL, (e ∩ H).card = EL.card := by
      rw [Finset.sum_congr rfl hEL_inter_H]; simp
    rw [h1, h2]
  have hsum_L : ∑ w ∈ L, deg S w = EL.card := by
    rw [sum_deg_subset]
    have hdisj : Disjoint EH EL := disjoint_sdiff
    have hunion : EH ∪ EL = S := Finset.union_sdiff_of_subset (filter_subset _ _)
    rw [← hunion, Finset.sum_union hdisj]
    have h1 : ∑ e ∈ EH, (e ∩ L).card = 0 := by
      refine Finset.sum_eq_zero fun e he => ?_
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro z hz
      have hzH : z ∈ H := (mem_filter.mp he).2 (mem_inter.mp hz).1
      have hzL : z ∈ L := (mem_inter.mp hz).2
      simp only [H, L, H_of, L_of, mem_filter, mem_univ, true_and] at hzH hzL
      omega
    have h2 : ∑ e ∈ EL, (e ∩ L).card = EL.card := by
      rw [Finset.sum_congr rfl hEL_inter_L]; simp
    rw [h1, h2, zero_add]
  have hnbrs_L_sub_H : ∀ w ∈ L, nbrs S w ⊆ H := by
    intro w hw y hy
    obtain ⟨hne, heS⟩ := mem_nbrs_iff.mp hy
    have hds := hdegsum w y hne.symm heS
    have hwle : deg S w ≤ 3 := (mem_filter.mp hw).2.2
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    dsimp only [deg] at hds hwle ⊢
    omega
  have hH_le5 : H.card ≤ 5 := by
    have h1 : 4 * H.card ≤ ∑ x ∈ H, deg S x := by
      calc 4 * H.card = ∑ _x ∈ H, 4 := by simp [mul_comm]
        _ ≤ ∑ x ∈ H, deg S x := Finset.sum_le_sum fun x hx => (mem_filter.mp hx).2
    have h2 : ∑ x ∈ H, deg S x ≤ ∑ x : Fin 13, deg S x :=
      Finset.sum_le_sum_of_subset (subset_univ H)
    omega
  have hEH_le : EH.card ≤ H.card.choose 2 := by
    have hsub : EH ⊆ H.powersetCard 2 := by
      intro e he
      exact mem_powersetCard.mpr ⟨(mem_filter.mp he).2, hS2 e (mem_filter.mp he).1⟩
    exact (Finset.card_le_card hsub).trans (by rw [Finset.card_powersetCard])
  -- Parity constraints when S.card = 11 or S.card = 10
  have hpar11 : S.card = 11 → ∀ z : Fin 13, deg S z % 2 = 0 := by
    intro h11 z
    have hSP_eq : S = P := Finset.eq_of_subset_of_card_le hSP (by omega)
    have hPgt : 9 < P.card := by rw [← hSP_eq]; omega
    have hne := hPeven hPgt z
    rw [← hSP_eq] at hne
    change ¬ Odd (deg S z) at hne
    rw [Nat.not_odd_iff_even, even_iff_two_dvd] at hne
    omega
  have hpar10 : S.card = 10 →
      (∀ z : Fin 13, deg S z % 2 = 0) ∨
      (∃ a b : Fin 13, a ≠ b ∧ ({a, b} : Finset (Fin 13)) ∉ S ∧
        ∀ z : Fin 13, deg S z % 2 = 1 ↔ z = a ∨ z = b) := by
    intro h10
    have hPgt : 9 < P.card := by
      have := Finset.card_le_card hSP; omega
    by_cases hSP_eq : S = P
    · left
      intro z
      have hne := hPeven hPgt z
      rw [← hSP_eq] at hne
      change ¬ Odd (deg S z) at hne
      rw [Nat.not_odd_iff_even, even_iff_two_dvd] at hne
      omega
    · right
      have hdiff_card : (P \ S).card = 1 := by
        have h := Finset.card_sdiff_add_card_eq_card hSP
        have hpos : 0 < (P \ S).card := by
          by_contra h0
          have hemp : P \ S = ∅ := Finset.card_eq_zero.mp (by omega)
          exact hSP_eq (Finset.Subset.antisymm hSP (Finset.sdiff_eq_empty_iff_subset.mp hemp))
        omega
      obtain ⟨e₀, he₀_eq⟩ := Finset.card_eq_one.mp hdiff_card
      have he₀_mem : e₀ ∈ P \ S := he₀_eq ▸ mem_singleton_self e₀
      have he₀P : e₀ ∈ P := (mem_sdiff.mp he₀_mem).1
      have he₀S : e₀ ∉ S := (mem_sdiff.mp he₀_mem).2
      have hP_ins : P = insert e₀ S := by
        rw [← Finset.union_sdiff_of_subset hSP, he₀_eq]; ext e; simp
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (hP2 e₀ he₀P)
      refine ⟨a, b, hab, he₀S, fun z => ?_⟩
      have hPz : (P.filter (fun e => z ∈ e)).card = deg S z + (if z = a ∨ z = b then 1 else 0) := by
        rw [hP_ins, Finset.filter_insert]
        by_cases hz : z ∈ ({a, b} : Finset (Fin 13))
        · have hz' : z = a ∨ z = b := by simpa using hz
          rw [if_pos hz, if_pos hz', Finset.card_insert_of_notMem (by simp [he₀S])]; rfl
        · have hz' : ¬ (z = a ∨ z = b) := by simpa using hz
          rw [if_neg hz, if_neg hz']; rfl
      have hne := hPeven hPgt z
      rw [hPz, Nat.not_odd_iff_even, even_iff_two_dvd] at hne
      split_ifs at hne with hz
      · exact ⟨fun _ => hz, fun _ => by omega⟩
      · exact ⟨fun h => by omega, fun h => absurd h hz⟩
  -- No vertex in L has degree 1!
  have hL_ge2 : ∀ w ∈ L, 2 ≤ deg S w := by
    intro w hw
    have hw1 : 1 ≤ deg S w := (mem_filter.mp hw).2.1
    by_contra hlt
    have hw_eq1 : deg S w = 1 := by omega
    have hnw1 : (nbrs S w).card = 1 := by rw [← deg_eq_card_nbrs hS2, hw_eq1]
    obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp hnw1
    have hu_mem : u ∈ nbrs S w := hu_eq ▸ mem_singleton_self u
    have huH : u ∈ H := hnbrs_L_sub_H w hw hu_mem
    obtain ⟨hne, heS⟩ := mem_nbrs_iff.mp hu_mem
    have hds := hdegsum w u hne.symm heS
    have hu6 : 6 ≤ deg S u := by dsimp only [deg] at hds hw_eq1 ⊢; omega
    have hH_sum_ge : 4 * H.card + 2 ≤ ∑ x ∈ H, deg S x := by
      have h1 : 4 * (H.erase u).card ≤ ∑ x ∈ H.erase u, deg S x := by
        calc 4 * (H.erase u).card = ∑ _x ∈ H.erase u, 4 := by simp [mul_comm]
          _ ≤ ∑ x ∈ H.erase u, deg S x :=
              Finset.sum_le_sum fun x hx => (mem_filter.mp (mem_of_mem_erase hx)).2
      have h2 := Finset.add_sum_erase H (deg S) huH
      have h3 := Finset.card_erase_of_mem huH
      omega
    have hHcard_cases : H.card = 3 ∨ H.card = 4 ∨ H.card = 5 := by omega
    rcases hHcard_cases with h3 | h4 | h5
    · rw [h3] at hEH_le hH_sum_ge
      have hEH3 : EH.card ≤ 3 := by norm_num at hEH_le; exact hEH_le
      have hS11 : S.card = 11 := by omega
      have hwev := hpar11 hS11 w
      omega
    · rw [h4] at hEH_le hH_sum_ge
      have hEH6 : EH.card ≤ 6 := hEH_le
      omega
    · rw [h5] at hH_sum_ge
      have hEL0 : EL.card = 0 := by
        have hle : ∑ x ∈ H, deg S x ≤ 2 * S.card := by
          rw [← hhand]; exact Finset.sum_le_sum_of_subset (subset_univ H)
        omega
      have hle_w : deg S w ≤ ∑ z ∈ L, deg S z := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hw
      omega
  -- Helper: degree of h ∈ H inside EH + count of neighbors in L
  have hdeg_split_H : ∀ h ∈ H,
      deg S h = ((H.erase h).filter (fun x => ({h, x} : Finset (Fin 13)) ∈ S)).card +
                (L.filter (fun w => ({h, w} : Finset (Fin 13)) ∈ S)).card := by
    intro h hh
    rw [deg_eq_card_nbrs hS2]
    have hpart : nbrs S h =
        (H.erase h).filter (fun x => ({h, x} : Finset (Fin 13)) ∈ S) ∪
        L.filter (fun w => ({h, w} : Finset (Fin 13)) ∈ S) := by
      ext y
      simp only [mem_nbrs_iff, mem_union, mem_filter, mem_erase]
      constructor
      · rintro ⟨hne, heS⟩
        have hpos : 1 ≤ deg S y := Finset.card_pos.mpr ⟨{h, y}, mem_filter.mpr ⟨heS, mem_insert_of_mem (mem_singleton_self _)⟩⟩
        by_cases hyH : 4 ≤ deg S y
        · left; exact ⟨⟨hne, mem_filter.mpr ⟨mem_univ _, hyH⟩⟩, heS⟩
        · right; exact ⟨mem_filter.mpr ⟨mem_univ _, hpos, by omega⟩, heS⟩
      · rintro (⟨⟨hne, _⟩, heS⟩ | ⟨hyL, heS⟩)
        · exact ⟨hne, heS⟩
        · refine ⟨fun hEq => ?_, heS⟩
          subst hEq
          simp only [H, L, H_of, L_of, mem_filter, mem_univ, true_and] at hh hyL
          omega
    rw [hpart, Finset.card_union_of_disjoint]
    rw [Finset.disjoint_left]
    intro y hy1 hy2
    have hyH := (mem_filter.mp hy1).1
    have hyL := (mem_filter.mp hy2).1
    have hyH' := mem_of_mem_erase hyH
    simp only [H, L, H_of, L_of, mem_filter, mem_univ, true_and] at hyH' hyL
    omega
  -- Split on H.card ∈ {3, 4, 5}!
  have ctx : Ctx S :=
    ⟨hS2, hScard, hhand, hdegsum, hScard_split, hsum_H, hsum_L, hnbrs_L_sub_H,
     hEH_le, hpar11, hpar10, hL_ge2, hdeg_split_H⟩
  have hH_cases : H.card = 3 ∨ H.card = 4 ∨ H.card = 5 := by omega
  rcases hH_cases with hH3eq | hH4eq | hH5eq
  · exact case_H3 S ctx hH3eq
  · exact case_H4 S ctx hH4eq
  · exact case_H5 S ctx hH5eq

end

end OMA.Proof_Erdos19_R2_H2

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R2.H2 :=
  OMA.Proof_Erdos19_R2_H2.h2_proof
