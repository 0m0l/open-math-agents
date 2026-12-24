import OMAReductions.R_wp_1_factorization_conjecture_R1_H2_R1
import Mathlib

-- Reduction wp-1-factorization-conjecture.R1.H2.R1.H2.R1
-- of step wp-1-factorization-conjecture.R1.H2.R1.H2
--
-- Unconditionally eliminates the base case n = 3 (2n = 6 vertices, forced k = 3):
-- every connected non-bipartite 3-regular graph on 6 vertices contains a triangle T
-- (else N(v) and its complement form a K_{3,3} bipartition), its complement S = V \ T
-- is also a triangle, and the cross-edges form a perfect matching (the triangular prism
-- K_3 box K_2), explicitly 3-edge-colored via c(u, v) = -(id u + id v) in ZMod 3.
--
-- Splits the remaining n >= 4 connected non-bipartite regime into:
--   H1: Prism / involution double-covers OR connected Abelian Cayley graphs
--       (including all connected circulant graphs on ZMod (2 * n), Stern-Lenz 1980 / Stong 1985),
--   H2: General connected non-bipartite k-regular graphs with 4 <= n that are neither
--       prism double-covers nor Abelian Cayley graphs.

namespace OMA.R_wp_1_factorization_conjecture_R1_H2_R1_H2_R1

private lemma exists_triangle_of_three_regular_nonbipartite
    (G : SimpleGraph (Fin 6)) [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 3) (hnb : ¬ G.Colorable 2) :
    ∃ a b c : Fin 6, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a := by
  by_contra hno
  push Not at hno
  let v0 : Fin 6 := 0
  let B : Finset (Fin 6) := G.neighborFinset v0
  let A : Finset (Fin 6) := Finset.univ \ B
  have hB_card : B.card = 3 := by
    rw [SimpleGraph.card_neighborFinset_eq_degree, hreg v0]
  have hA_card : A.card = 3 := by
    have hsub : B ⊆ Finset.univ := Finset.subset_univ B
    rw [Finset.card_sdiff_of_subset hsub, Finset.card_univ, Fintype.card_fin, hB_card]
  have hB_nbr : ∀ b ∈ B, G.neighborFinset b = A := by
    intro b hb
    have hv0b : G.Adj v0 b := (G.mem_neighborFinset v0 b).mp hb
    have hsub : G.neighborFinset b ⊆ A := by
      intro u hu
      have hbu : G.Adj b u := (G.mem_neighborFinset b u).mp hu
      rw [Finset.mem_sdiff]
      refine ⟨Finset.mem_univ u, fun huB => ?_⟩
      have hv0u : G.Adj v0 u := (G.mem_neighborFinset v0 u).mp huB
      exact hno v0 b u hv0b hbu hv0u.symm
    exact Finset.eq_of_subset_of_card_le hsub (by
      rw [SimpleGraph.card_neighborFinset_eq_degree, hreg b, hA_card])
  have hA_nbr : ∀ a ∈ A, G.neighborFinset a = B := by
    intro a ha
    have hsub : B ⊆ G.neighborFinset a := by
      intro b hb
      have hba : a ∈ G.neighborFinset b := by rw [hB_nbr b hb]; exact ha
      exact (G.mem_neighborFinset a b).mpr ((G.mem_neighborFinset b a).mp hba).symm
    exact (Finset.eq_of_subset_of_card_le hsub (by
      rw [SimpleGraph.card_neighborFinset_eq_degree, hreg a, hB_card])).symm
  apply hnb
  refine ⟨SimpleGraph.Coloring.mk (fun x => if x ∈ A then (0 : Fin 2) else 1) ?_⟩
  intro x y hxy heq
  by_cases hx : x ∈ A
  · have hyB : y ∈ B := by
      rw [← hA_nbr x hx]
      exact (G.mem_neighborFinset x y).mpr hxy
    have hyA : y ∉ A := fun h => (Finset.mem_sdiff.mp h).2 hyB
    simp [hx, hyA] at heq
  · have hxB : x ∈ B := by
      by_contra hxB
      exact hx (Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxB⟩)
    have hyA : y ∈ A := by
      rw [← hB_nbr x hxB]
      exact (G.mem_neighborFinset x y).mpr hxy
    simp [hx, hyA] at heq

private theorem n3_coloring (G : SimpleGraph (Fin 6)) [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 3) (hnb : ¬ G.Colorable 2) :
    Nonempty (G.lineGraph.Coloring (Fin 3)) := by
  classical
  obtain ⟨a, b, c, hab, hbc, hca⟩ := exists_triangle_of_three_regular_nonbipartite G hreg hnb
  have hne_ab : a ≠ b := hab.ne
  have hne_bc : b ≠ c := hbc.ne
  have hne_ca : c ≠ a := hca.ne
  let T : Finset (Fin 6) := {a, b, c}
  let S : Finset (Fin 6) := Finset.univ \ T
  have hT_card : T.card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hne_bc]
    · simp [hne_ab, hne_ca.symm]
  have hS_card : S.card = 3 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ T), Finset.card_univ, Fintype.card_fin, hT_card]
  have hT_adj : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → G.Adj x y := by
    intro x hx y hy hxy
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · exact (hxy rfl).elim
    · exact hab
    · exact hca.symm
    · exact hab.symm
    · exact (hxy rfl).elim
    · exact hbc
    · exact hca
    · exact hbc.symm
    · exact (hxy rfl).elim
  have hT_in_card : ∀ x ∈ T, (G.neighborFinset x ∩ T).card = 2 := by
    intro x hx
    have heq : G.neighborFinset x ∩ T = T.erase x := by
      ext y
      simp only [Finset.mem_inter, G.mem_neighborFinset, Finset.mem_erase]
      constructor
      · intro ⟨hxy, hyT⟩
        exact ⟨hxy.ne', hyT⟩
      · intro ⟨hyx, hyT⟩
        exact ⟨hT_adj x hx y hyT hyx.symm, hyT⟩
    rw [heq, Finset.card_erase_of_mem hx, hT_card]
  have hT_out_card : ∀ x ∈ T, (G.neighborFinset x ∩ S).card = 1 := by
    intro x hx
    have hunion : (G.neighborFinset x ∩ T) ∪ (G.neighborFinset x ∩ S) = G.neighborFinset x := by
      ext y
      simp only [Finset.mem_union, Finset.mem_inter, S, Finset.mem_sdiff, Finset.mem_univ, true_and]
      tauto
    have hdisj : Disjoint (G.neighborFinset x ∩ T) (G.neighborFinset x ∩ S) := by
      rw [Finset.disjoint_left]
      intro y hy1 hy2
      exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hy2).2).2 (Finset.mem_inter.mp hy1).2
    have hsum := Finset.card_union_of_disjoint hdisj
    rw [hunion, SimpleGraph.card_neighborFinset_eq_degree, hreg x, hT_in_card x hx] at hsum
    omega
  have hS_out_ge : ∀ y ∈ S, 1 ≤ (G.neighborFinset y ∩ T).card := by
    intro y hy
    have hunion : (G.neighborFinset y ∩ T) ∪ (G.neighborFinset y ∩ S) = G.neighborFinset y := by
      ext x
      simp only [Finset.mem_union, Finset.mem_inter, S, Finset.mem_sdiff, Finset.mem_univ, true_and]
      tauto
    have hdisj : Disjoint (G.neighborFinset y ∩ T) (G.neighborFinset y ∩ S) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hx2).2).2 (Finset.mem_inter.mp hx1).2
    have hsum := Finset.card_union_of_disjoint hdisj
    rw [hunion, SimpleGraph.card_neighborFinset_eq_degree, hreg y] at hsum
    have hsub : G.neighborFinset y ∩ S ⊆ S.erase y := by
      intro x hx
      rw [Finset.mem_erase]
      have hx1 := (Finset.mem_inter.mp hx).1
      have hx2 := (Finset.mem_inter.mp hx).2
      exact ⟨((G.mem_neighborFinset y x).mp hx1).ne', hx2⟩
    have hle : (G.neighborFinset y ∩ S).card ≤ 2 := by
      have hcard_er : (S.erase y).card = 2 := by rw [Finset.card_erase_of_mem hy, hS_card]
      exact hcard_er ▸ Finset.card_le_card hsub
    omega
  have hdouble : ∑ x ∈ T, (G.neighborFinset x ∩ S).card =
      ∑ y ∈ S, (G.neighborFinset y ∩ T).card := by
    have h1 : ∀ x ∈ T, (G.neighborFinset x ∩ S).card =
        ∑ y ∈ S, if G.Adj x y then 1 else 0 := by
      intro x _
      rw [Finset.sum_boole, Nat.cast_id]
      congr 1
      ext y
      simp only [Finset.mem_inter, G.mem_neighborFinset, Finset.mem_filter]
      tauto
    have h2 : ∀ y ∈ S, (G.neighborFinset y ∩ T).card =
        ∑ x ∈ T, if G.Adj x y then 1 else 0 := by
      intro y _
      rw [Finset.sum_boole, Nat.cast_id]
      congr 1
      ext x
      simp only [Finset.mem_inter, G.mem_neighborFinset, Finset.mem_filter]
      exact ⟨fun ⟨h, hx⟩ => ⟨hx, h.symm⟩, fun ⟨hx, h⟩ => ⟨h.symm, hx⟩⟩
    rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, Finset.sum_comm]
  have hS_out_card : ∀ y ∈ S, (G.neighborFinset y ∩ T).card = 1 := by
    have hsum_eq : ∑ y ∈ S, (G.neighborFinset y ∩ T).card = ∑ _y ∈ S, 1 := by
      rw [← hdouble, Finset.sum_congr rfl (fun x hx => hT_out_card x hx),
          Finset.sum_const, Finset.sum_const, hT_card, hS_card]
    intro y hy
    by_contra hne1
    have hgt : 1 < (G.neighborFinset y ∩ T).card := by
      have := hS_out_ge y hy
      omega
    have hlt := Finset.sum_lt_sum (fun z hz => hS_out_ge z hz) ⟨y, hy, hgt⟩
    omega
  have huniq_T : ∀ x ∈ T, ∃! y, y ∈ S ∧ G.Adj x y := by
    intro x hx
    obtain ⟨y, hy⟩ := Finset.card_eq_one.mp (hT_out_card x hx)
    refine ⟨y, ?_, ?_⟩
    · have hmem : y ∈ G.neighborFinset x ∩ S := by rw [hy]; exact Finset.mem_singleton_self y
      exact ⟨(Finset.mem_inter.mp hmem).2, (G.mem_neighborFinset x y).mp (Finset.mem_inter.mp hmem).1⟩
    · intro z ⟨hzS, hxz⟩
      have hmem : z ∈ G.neighborFinset x ∩ S :=
        Finset.mem_inter.mpr ⟨(G.mem_neighborFinset x z).mpr hxz, hzS⟩
      rw [hy] at hmem
      exact Finset.mem_singleton.mp hmem
  have huniq_S : ∀ y ∈ S, ∃! x, x ∈ T ∧ G.Adj x y := by
    intro y hy
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp (hS_out_card y hy)
    refine ⟨x, ?_, ?_⟩
    · have hmem : x ∈ G.neighborFinset y ∩ T := by rw [hx]; exact Finset.mem_singleton_self x
      exact ⟨(Finset.mem_inter.mp hmem).2, ((G.mem_neighborFinset y x).mp (Finset.mem_inter.mp hmem).1).symm⟩
    · intro z ⟨hzT, hzy⟩
      have hmem : z ∈ G.neighborFinset y ∩ T :=
        Finset.mem_inter.mpr ⟨(G.mem_neighborFinset y z).mpr hzy.symm, hzT⟩
      rw [hx] at hmem
      exact Finset.mem_singleton.mp hmem
  let lblT : Fin 6 → ZMod 3 := fun x =>
    if x = a then 0 else if x = b then 1 else 2
  have hlblT_inj : ∀ x ∈ T, ∀ y ∈ T, lblT x = lblT y → x = y := by
    intro x hx y hy heq
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · rfl
    · simp only [lblT, ↓reduceIte, hne_ab.symm] at heq; exact absurd heq (by decide)
    · simp only [lblT, ↓reduceIte, hne_ca, hne_bc.symm] at heq; exact absurd heq (by decide)
    · simp only [lblT, ↓reduceIte, hne_ab.symm] at heq; exact absurd heq (by decide)
    · rfl
    · simp only [lblT, ↓reduceIte, hne_ab.symm, hne_ca, hne_bc.symm] at heq; exact absurd heq (by decide)
    · simp only [lblT, ↓reduceIte, hne_ca, hne_bc.symm] at heq; exact absurd heq (by decide)
    · simp only [lblT, ↓reduceIte, hne_ab.symm, hne_ca, hne_bc.symm] at heq; exact absurd heq (by decide)
    · rfl
  let mate : Fin 6 → Fin 6 := fun y =>
    if hy : y ∈ S then (huniq_S y hy).choose else y
  have hmate_spec : ∀ y ∈ S, mate y ∈ T ∧ G.Adj (mate y) y := by
    intro y hy
    simp only [mate, dif_pos hy]
    exact (huniq_S y hy).choose_spec.1
  have hmate_eq : ∀ y ∈ S, ∀ x ∈ T, G.Adj x y → mate y = x := by
    intro y hy x hx hxy
    simp only [mate, dif_pos hy]
    exact ((huniq_S y hy).choose_spec.2 x ⟨hx, hxy⟩).symm
  have hmate_inj : ∀ y1 ∈ S, ∀ y2 ∈ S, mate y1 = mate y2 → y1 = y2 := by
    intro y1 hy1 y2 hy2 heq
    have hm1 := hmate_spec y1 hy1
    have hm2 := hmate_spec y2 hy2
    rw [← heq] at hm2
    have hu := (huniq_T (mate y1) hm1.1)
    have h1 := hu.choose_spec.2 y1 ⟨hy1, hm1.2⟩
    have h2 := hu.choose_spec.2 y2 ⟨hy2, hm2.2⟩
    exact h1.trans h2.symm
  let id3 : Fin 6 → ZMod 3 := fun v => lblT (mate v)
  have hid3_T : ∀ x ∈ T, id3 x = lblT x := by
    intro x hx
    have hxS : x ∉ S := fun h => (Finset.mem_sdiff.mp h).2 hx
    simp only [id3, mate, dif_neg hxS]
  have hid3_nbr_inj : ∀ u v1 v2 : Fin 6, G.Adj u v1 → G.Adj u v2 → id3 v1 = id3 v2 → v1 = v2 := by
    intro u v1 v2 h1 h2 heq
    by_cases hv1 : v1 ∈ T <;> by_cases hv2 : v2 ∈ T
    · rw [hid3_T v1 hv1, hid3_T v2 hv2] at heq
      exact hlblT_inj v1 hv1 v2 hv2 heq
    · have hv2S : v2 ∈ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v2, hv2⟩
      have hm2 := hmate_spec v2 hv2S
      rw [hid3_T v1 hv1] at heq
      have hmv : v1 = mate v2 := hlblT_inj v1 hv1 (mate v2) hm2.1 heq
      by_cases hu : u ∈ T
      · have hmu : mate v2 = u := hmate_eq v2 hv2S u hu h2
        rw [hmu] at hmv
        exact (h1.ne' hmv).elim
      · have huS : u ∈ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hu⟩
        have hmu : mate u = v1 := hmate_eq u huS v1 hv1 h1.symm
        have h_u_eq_v2 : u = v2 := hmate_inj u huS v2 hv2S (hmu.trans hmv)
        exact (h2.ne h_u_eq_v2).elim
    · have hv1S : v1 ∈ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v1, hv1⟩
      have hm1 := hmate_spec v1 hv1S
      rw [hid3_T v2 hv2] at heq
      have hmv : mate v1 = v2 := hlblT_inj (mate v1) hm1.1 v2 hv2 heq
      by_cases hu : u ∈ T
      · have hmu : mate v1 = u := hmate_eq v1 hv1S u hu h1
        rw [hmu] at hmv
        exact (h2.ne hmv).elim
      · have huS : u ∈ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hu⟩
        have hmu : mate u = v2 := hmate_eq u huS v2 hv2 h2.symm
        have h_u_eq_v1 : u = v1 := hmate_inj u huS v1 hv1S (hmu.trans hmv.symm)
        exact (h1.ne h_u_eq_v1).elim
    · have hv1S : v1 ∈ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v1, hv1⟩
      have hv2S : v2 ∈ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v2, hv2⟩
      have hm1 := hmate_spec v1 hv1S
      have hm2 := hmate_spec v2 hv2S
      have hmeq : mate v1 = mate v2 := hlblT_inj (mate v1) hm1.1 (mate v2) hm2.1 heq
      exact hmate_inj v1 hv1S v2 hv2S hmeq
  let col : Fin 6 → Fin 6 → Fin 3 := fun u v =>
    ⟨(-(id3 u + id3 v)).val, ZMod.val_lt _⟩
  refine OMA.R_wp_1_factorization_conjecture_R1.coloring_of_pair G col ?_ ?_
  · intro x y
    exact Fin.ext (congrArg ZMod.val (congrArg Neg.neg (add_comm (id3 x) (id3 y))))
  · intro u v1 v2 h1 h2 heq
    have hz : -(id3 u + id3 v1) = -(id3 u + id3 v2) := by
      have hv : (-(id3 u + id3 v1)).val = (-(id3 u + id3 v2)).val := congrArg Fin.val heq
      exact (ZMod.val_injective 3) hv
    have hid_eq : id3 v1 = id3 v2 := by linear_combination -hz
    exact hid3_nbr_inj u v1 v2 h1 h2 hid_eq

/-- Connected non-bipartite `k`-regular graphs on `2 * n` vertices (`4 ≤ n`) that are either
prism double-covers (admitting an involutive automorphism swapping two `(k - 1)`-regular halves
joined only by the rung matching) or connected Abelian Cayley graphs (including all connected
circulant graphs on `ZMod (2 * n)`). -/
def H1 : Prop :=
  ∀ n k : ℕ, 4 ≤ n → ((Odd n ∧ n ≤ k) ∨ (Even n ∧ n - 1 ≤ k)) →
    7 * k < 12 * n → 2 ≤ k → k + 3 ≤ 2 * n →
    ∀ (G : SimpleGraph (Fin (2 * n))) [DecidableRel G.Adj],
      G.IsRegularOfDegree k → G.Connected → ¬ G.Colorable 2 →
      ((∃ A : Finset (Fin (2 * n)), ∃ σ : Equiv.Perm (Fin (2 * n)),
          (∀ x, σ (σ x) = x) ∧ (∀ x, x ∈ A ↔ σ x ∉ A) ∧
          (∀ x y, G.Adj (σ x) (σ y) ↔ G.Adj x y) ∧
          (∀ x, G.Adj x (σ x)) ∧ (∀ x ∈ A, ∀ y ∉ A, G.Adj x y → y = σ x)) ∨
       (∃ (A : Type) (_ : AddCommGroup A) (e : Fin (2 * n) ≃ A),
          ∀ (a : A) (x y : Fin (2 * n)),
            G.Adj (e.symm (e x + a)) (e.symm (e y + a)) ↔ G.Adj x y)) →
      Nonempty (G.lineGraph.Coloring (Fin k))

/-- Residual connected non-bipartite `k`-regular graphs on `2 * n` vertices (`4 ≤ n`) that are
neither prism double-covers nor Abelian Cayley graphs. -/
def H2 : Prop :=
  ∀ n k : ℕ, 4 ≤ n → ((Odd n ∧ n ≤ k) ∨ (Even n ∧ n - 1 ≤ k)) →
    7 * k < 12 * n → 2 ≤ k → k + 3 ≤ 2 * n →
    ∀ (G : SimpleGraph (Fin (2 * n))) [DecidableRel G.Adj],
      G.IsRegularOfDegree k → G.Connected → ¬ G.Colorable 2 →
      ¬ (∃ A : Finset (Fin (2 * n)), ∃ σ : Equiv.Perm (Fin (2 * n)),
          (∀ x, σ (σ x) = x) ∧ (∀ x, x ∈ A ↔ σ x ∉ A) ∧
          (∀ x y, G.Adj (σ x) (σ y) ↔ G.Adj x y) ∧
          (∀ x, G.Adj x (σ x)) ∧ (∀ x ∈ A, ∀ y ∉ A, G.Adj x y → y = σ x)) →
      ¬ (∃ (A : Type) (_ : AddCommGroup A) (e : Fin (2 * n) ≃ A),
          ∀ (a : A) (x y : Fin (2 * n)),
            G.Adj (e.symm (e x + a)) (e.symm (e y + a)) ↔ G.Adj x y) →
      Nonempty (G.lineGraph.Coloring (Fin k))

theorem main : H1 → H2 → OMA.R_wp_1_factorization_conjecture_R1_H2_R1.H2 := by
  intro h1 h2 n k hn3 hdeg_cond h712 hk2 hk_hi G _ hreg hconn hnb
  by_cases hn4 : 4 ≤ n
  · by_cases hprism :
      ∃ A : Finset (Fin (2 * n)), ∃ σ : Equiv.Perm (Fin (2 * n)),
        (∀ x, σ (σ x) = x) ∧ (∀ x, x ∈ A ↔ σ x ∉ A) ∧
        (∀ x y, G.Adj (σ x) (σ y) ↔ G.Adj x y) ∧
        (∀ x, G.Adj x (σ x)) ∧ (∀ x ∈ A, ∀ y ∉ A, G.Adj x y → y = σ x)
    · exact h1 n k hn4 hdeg_cond h712 hk2 hk_hi G hreg hconn hnb (Or.inl hprism)
    · by_cases hcay :
        ∃ (A : Type) (_ : AddCommGroup A) (e : Fin (2 * n) ≃ A),
          ∀ (a : A) (x y : Fin (2 * n)),
            G.Adj (e.symm (e x + a)) (e.symm (e y + a)) ↔ G.Adj x y
      · exact h1 n k hn4 hdeg_cond h712 hk2 hk_hi G hreg hconn hnb (Or.inr hcay)
      · exact h2 n k hn4 hdeg_cond h712 hk2 hk_hi G hreg hconn hnb hprism hcay
  · have hn_eq : n = 3 := by omega
    subst hn_eq
    have hk_eq : k = 3 := by
      rcases hdeg_cond with ⟨_, hnk⟩ | ⟨he, _⟩
      · omega
      · exfalso; obtain ⟨m, hm⟩ := he; omega
    subst hk_eq
    exact n3_coloring G hreg hnb

end OMA.R_wp_1_factorization_conjecture_R1_H2_R1_H2_R1
