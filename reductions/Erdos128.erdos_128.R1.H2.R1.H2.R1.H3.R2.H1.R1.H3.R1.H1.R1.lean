import OMAReductions.R_Erdos128_erdos_128_R1_H2_R1_H2_R1_H3_R2_H1_R1_H3_R1
import Mathlib

-- Reduction Erdos128.erdos_128.R1.H2.R1.H2.R1.H3.R2.H1.R1.H3.R1.H1.R1 of step Erdos128.erdos_128.R1.H2.R1.H2.R1.H3.R2.H1.R1.H3.R1.H1

namespace OMA.R_Erdos128_erdos_128_R1_H2_R1_H2_R1_H3_R2_H1_R1_H3_R1_H1_R1

open Finset SimpleGraph

private lemma indep_of_colorClass {V : Type} (G : SimpleGraph V) (c : V → Fin 3)
    (hc : ∀ u v : V, G.Adj u v → c u ≠ c v) (i : Fin 3) :
    G.IsIndepSet {v | c v = i} := by
  intro x hx y hy _ hxy
  exact hc x y hxy (hx.trans hy.symm)

private lemma colorClass_half_cut {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj]
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2)
    (hα : ∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V)
    (c : V → Fin 3) (hc : ∀ u v : V, G.Adj u v → c u ≠ c v) (i j : Fin 3) (hij : i ≠ j) :
    let I : Fin 3 → Set V := fun k => {v | c v = k}
    (I j).ncard * Fintype.card V ^ 2 <
      25 * (Fintype.card V - 2 * (I i).ncard) * (G.induce (I i ∪ I j)).edgeSet.ncard := by
  classical
  dsimp only
  set n := Fintype.card V
  let I : Fin 3 → Set V := fun k => {v | c v = k}
  let Fi : Finset V := Finset.univ.filter (fun v => c v = i)
  let Fj : Finset V := Finset.univ.filter (fun v => c v = j)
  have hIi_set : I i = (Fi : Set V) := by ext v; simp [I, Fi]
  have hIj_set : I j = (Fj : Set V) := by ext v; simp [I, Fj]
  have hIij_set : I i ∪ I j = ((Fi ∪ Fj : Finset V) : Set V) := by
    rw [hIi_set, hIj_set]; norm_cast
  have hci : (I i).ncard = Fi.card := by rw [hIi_set, Set.ncard_coe_finset]
  have hcj : (I j).ncard = Fj.card := by rw [hIj_set, Set.ncard_coe_finset]
  have hdisj : Disjoint Fi Fj := by
    rw [Finset.disjoint_left]
    intro v hvi hvj
    exact hij (((Finset.mem_filter.mp hvi).2).symm.trans (Finset.mem_filter.mp hvj).2)
  have h5i : 5 * Fi.card < 2 * n := by
    rw [← hci]; exact hα (I i) (indep_of_colorClass G c hc i)
  have h5j : 5 * Fj.card < 2 * n := by
    rw [← hcj]; exact hα (I j) (indep_of_colorClass G c hc j)
  obtain ⟨k, hki, hkj, hk_cov⟩ : ∃ k : Fin 3, k ≠ i ∧ k ≠ j ∧ ∀ x : Fin 3, x = i ∨ x = j ∨ x = k := by
    fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> decide
  let Fk : Finset V := Finset.univ.filter (fun v => c v = k)
  have hIk_set : I k = (Fk : Set V) := by ext v; simp [I, Fk]
  have hck : (I k).ncard = Fk.card := by rw [hIk_set, Set.ncard_coe_finset]
  have h5k : 5 * Fk.card < 2 * n := by
    rw [← hck]; exact hα (I k) (indep_of_colorClass G c hc k)
  have hpart : Fi.card + Fj.card + Fk.card = n := by
    have hdisj_ik : Disjoint Fi Fk := by
      rw [Finset.disjoint_left]; intro v h1 h2
      exact hki (((Finset.mem_filter.mp h2).2).symm.trans (Finset.mem_filter.mp h1).2)
    have hdisj_jk : Disjoint Fj Fk := by
      rw [Finset.disjoint_left]; intro v h1 h2
      exact hkj (((Finset.mem_filter.mp h2).2).symm.trans (Finset.mem_filter.mp h1).2)
    have huniv : Fi ∪ Fj ∪ Fk = Finset.univ := by
      ext v; rcases hk_cov (c v) with h | h | h <;> simp [Fi, Fj, Fk, h]
    have hc1 := Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisj_ik, hdisj_jk⟩)
    rw [Finset.card_union_of_disjoint hdisj] at hc1
    rw [huniv, Finset.card_univ] at hc1
    omega
  have hFj_pos : 0 < Fj.card := by omega
  have hsum_gt : n < 2 * (Fi.card + Fj.card) := by omega
  by_contra hle; push Not at hle
  let y : ℝ := ((n : ℝ) - 2 * (Fi.card : ℝ)) / (2 * (Fj.card : ℝ))
  have hy0 : 0 ≤ y := by
    dsimp [y]; apply div_nonneg
    · exact_mod_cast (show 0 ≤ (n : ℤ) - 2 * (Fi.card : ℤ) by omega)
    · positivity
  have hy1 : y ≤ 1 := by
    dsimp [y]; rw [div_le_one (by positivity)]
    exact_mod_cast (show (n : ℤ) - 2 * (Fi.card : ℤ) ≤ 2 * (Fj.card : ℤ) by omega)
  let x : V → ℝ := fun v => if v ∈ Fi then 1 else if v ∈ Fj then y else 0
  have hbox : ∀ v, 0 ≤ x v ∧ x v ≤ 1 := by
    intro v; dsimp [x]; split_ifs <;> exact ⟨by linarith, by linarith⟩
  have hsum_x : (n / 2 : ℕ) ≤ ∑ v : V, x v := by
    have hhalf : ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) / 2 := by
      have : (2 : ℝ) * ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 2 * (n / 2) ≤ n by omega)
      linarith
    have hsum_eq : ∑ v : V, x v = (Fi.card : ℝ) + (Fj.card : ℝ) * y := by
      have hx_split : ∀ v : V, x v = (if v ∈ Fi then (1 : ℝ) else 0) + (if v ∈ Fj then y else 0) := by
        intro v; dsimp [x]
        by_cases h1 : v ∈ Fi
        · have h2 : v ∉ Fj := Finset.disjoint_left.mp hdisj h1
          simp [h1, h2]
        · by_cases h2 : v ∈ Fj <;> simp [h1, h2]
      simp_rw [hx_split, Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter]
      simp [nsmul_eq_mul, mul_comm]
    have hcalc : (Fi.card : ℝ) + (Fj.card : ℝ) * y = (n : ℝ) / 2 := by
      dsimp [y]
      have hFj_ne : (Fj.card : ℝ) ≠ 0 := by positivity
      field_simp [hFj_ne]; ring
    linarith
  have hquad : 25 * ∑ u : V, ∑ v : V, (if G.Adj u v then x u * x v else 0) ≤ (n : ℝ) ^ 2 := by
    have hsum_pair : ∑ u : V, ∑ v : V, (if G.Adj u v then x u * x v else 0) =
        2 * y * ((G.induce (I i ∪ I j)).edgeSet.ncard : ℝ) := by
      have hadj_only : ∀ u v : V, (if G.Adj u v then x u * x v else 0) =
          (if u ∈ Fi ∧ v ∈ Fj ∧ G.Adj u v then y else 0) +
          (if v ∈ Fi ∧ u ∈ Fj ∧ G.Adj u v then y else 0) := by
        intro u v
        by_cases huv : G.Adj u v
        · have hne_c : c u ≠ c v := hc u v huv
          by_cases hu1 : u ∈ Fi <;> by_cases hv1 : v ∈ Fi <;>
            by_cases hu2 : u ∈ Fj <;> by_cases hv2 : v ∈ Fj
          all_goals try (exfalso; exact hne_c (((Finset.mem_filter.mp hu1).2).trans ((Finset.mem_filter.mp hv1).2).symm))
          all_goals try (exfalso; exact hne_c (((Finset.mem_filter.mp hu2).2).trans ((Finset.mem_filter.mp hv2).2).symm))
          all_goals try (exfalso; exact Finset.disjoint_left.mp hdisj hu1 hu2)
          all_goals try (exfalso; exact Finset.disjoint_left.mp hdisj hv1 hv2)
          all_goals simp [x, huv, hu1, hv1, hu2, hv2]
        · simp [huv]
      simp_rw [hadj_only, Finset.sum_add_distrib]
      have h1 : ∑ u : V, ∑ v : V, (if u ∈ Fi ∧ v ∈ Fj ∧ G.Adj u v then y else 0) =
          y * ((∑ u ∈ Fi, #(Fj.filter (G.Adj u)) : ℕ) : ℝ) := by
        have hinner : ∀ u : V, ∑ v : V, (if u ∈ Fi ∧ v ∈ Fj ∧ G.Adj u v then y else 0) =
            if u ∈ Fi then y * (#(Fj.filter (G.Adj u)) : ℝ) else 0 := by
          intro u
          by_cases hu : u ∈ Fi
          · simp only [hu, true_and, ↓reduceIte]
            have : ∀ v : V, (if v ∈ Fj ∧ G.Adj u v then y else 0) =
                if v ∈ Fj.filter (G.Adj u) then y else 0 := by
              intro v; simp [Finset.mem_filter]
            simp_rw [this, Finset.sum_ite_mem, Finset.univ_inter]
            simp [mul_comm]
          · simp [hu]
        simp_rw [hinner, Finset.sum_ite_mem, Finset.univ_inter, ← Finset.mul_sum]
        push_cast; rfl
      have h2 : ∑ u : V, ∑ v : V, (if v ∈ Fi ∧ u ∈ Fj ∧ G.Adj u v then y else 0) =
          y * ((∑ v ∈ Fi, #(Fj.filter (G.Adj v)) : ℕ) : ℝ) := by
        rw [Finset.sum_comm]
        have hinner : ∀ v : V, ∑ u : V, (if v ∈ Fi ∧ u ∈ Fj ∧ G.Adj u v then y else 0) =
            if v ∈ Fi then y * (#(Fj.filter (G.Adj v)) : ℝ) else 0 := by
          intro v
          by_cases hv : v ∈ Fi
          · simp only [hv, true_and, ↓reduceIte]
            have : ∀ u : V, (if u ∈ Fj ∧ G.Adj u v then y else 0) =
                if u ∈ Fj.filter (G.Adj v) then y else 0 := by
              intro u; simp [Finset.mem_filter, G.adj_comm]
            simp_rw [this, Finset.sum_ite_mem, Finset.univ_inter]
            simp [mul_comm]
          · simp [hv]
        simp_rw [hinner, Finset.sum_ite_mem, Finset.univ_inter, ← Finset.mul_sum]
        push_cast; rfl
      have hedge : (G.induce (I i ∪ I j)).edgeSet.ncard = ∑ u ∈ Fi, #(Fj.filter (G.Adj u)) := by
        rw [hIij_set]
        have h2mul : 2 * (G.induce ((Fi ∪ Fj : Finset V) : Set V)).edgeSet.ncard =
            ∑ u ∈ Fi ∪ Fj, #((Fi ∪ Fj).filter (G.Adj u)) := by
          have hdeg : (G.induce ((Fi ∪ Fj : Finset V) : Set V)).edgeSet.ncard =
              #((G.induce ((Fi ∪ Fj : Finset V) : Set V)).edgeFinset) := by
            rw [SimpleGraph.edgeFinset, Set.ncard_eq_toFinset_card']
          rw [hdeg, ← SimpleGraph.sum_degrees_eq_twice_card_edges]
          rw [← Finset.sum_coe_sort (Fi ∪ Fj) (fun u => #((Fi ∪ Fj).filter (G.Adj u)))]
          apply Finset.sum_congr rfl
          intro u _
          rw [SimpleGraph.degree, ← Finset.card_map (Function.Embedding.subtype (· ∈ Fi ∪ Fj))]
          congr 1; ext v
          simp only [Finset.mem_map, SimpleGraph.mem_neighborFinset, SimpleGraph.induce_adj,
            Function.Embedding.coe_subtype, Subtype.exists, Finset.mem_filter]
          exact ⟨fun ⟨w, hw, hadj, hweq⟩ => ⟨hweq ▸ hw, hweq ▸ hadj⟩, fun ⟨hv, hadj⟩ => ⟨v, hv, hadj, rfl⟩⟩
        rw [Finset.sum_union hdisj] at h2mul
        have hFi_part : ∑ u ∈ Fi, #((Fi ∪ Fj).filter (G.Adj u)) = ∑ u ∈ Fi, #(Fj.filter (G.Adj u)) := by
          refine Finset.sum_congr rfl fun u hu => ?_
          congr 1; ext v
          simp only [Finset.mem_filter, Finset.mem_union]
          constructor
          · rintro ⟨huv, hadj⟩
            rcases huv with hv | hv
            · exfalso; exact hc u v hadj (((Finset.mem_filter.mp hu).2).trans (Finset.mem_filter.mp hv).2.symm)
            · exact ⟨hv, hadj⟩
          · rintro ⟨hv, hadj⟩; exact ⟨Or.inr hv, hadj⟩
        have hFj_part : ∑ u ∈ Fj, #((Fi ∪ Fj).filter (G.Adj u)) = ∑ u ∈ Fj, #(Fi.filter (G.Adj u)) := by
          refine Finset.sum_congr rfl fun u hu => ?_
          congr 1; ext v
          simp only [Finset.mem_filter, Finset.mem_union]
          constructor
          · rintro ⟨huv, hadj⟩
            rcases huv with hv | hv
            · exact ⟨hv, hadj⟩
            · exfalso; exact hc u v hadj (((Finset.mem_filter.mp hu).2).trans (Finset.mem_filter.mp hv).2.symm)
          · rintro ⟨hv, hadj⟩; exact ⟨Or.inl hv, hadj⟩
        have hsym : ∑ u ∈ Fj, #(Fi.filter (G.Adj u)) = ∑ u ∈ Fi, #(Fj.filter (G.Adj u)) := by
          simp_rw [Finset.card_filter]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => ?_
          simp [G.adj_comm]
        omega
      rw [h1, h2, hedge]
      ring
    rw [hsum_pair]
    have hle' : 25 * ((n : ℝ) - 2 * (Fi.card : ℝ)) * ((G.induce (I i ∪ I j)).edgeSet.ncard : ℝ) ≤
        (Fj.card : ℝ) * (n : ℝ) ^ 2 := by
      have hcast : ((25 * (n - 2 * (I i).ncard) * (G.induce (I i ∪ I j)).edgeSet.ncard : ℕ) : ℝ) ≤
          (((I j).ncard * n ^ 2 : ℕ) : ℝ) := by exact_mod_cast hle
      have h2i_le : 2 * Fi.card ≤ n := by omega
      rw [hci, hcj] at hcast
      push_cast [Nat.cast_sub h2i_le] at hcast
      exact hcast
    dsimp [y]
    have hFj_pos_r : (0 : ℝ) < (Fj.card : ℝ) := by positivity
    rw [show 25 * (2 * (((n : ℝ) - 2 * (Fi.card : ℝ)) / (2 * (Fj.card : ℝ))) *
        ((G.induce (I i ∪ I j)).edgeSet.ncard : ℝ)) =
        (25 * ((n : ℝ) - 2 * (Fi.card : ℝ)) * ((G.induce (I i ∪ I j)).edgeSet.ncard : ℝ)) /
        (Fj.card : ℝ) by ring]
    exact (div_le_iff₀ hFj_pos_r).mpr (by linarith)
  obtain ⟨V', hV1, hV2⟩ :=
    OMA.R_Erdos128_erdos_128_R1_H2_R1_H2_R1_H3_R2_H1_R1.fractional_sparse_half G x
      (fun v => (hbox v).1) (fun v => (hbox v).2) hsum_x hquad
  exact absurd hV2 (not_le.mpr (hH V' hV1))

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    let n := Fintype.card V
    let N := G.neighborSet
    G.CliqueFree 3 → 12 ≤ n → 3 * n ^ 2 < 20 * G.edgeSet.ncard → 5 * G.edgeSet.ncard < n ^ 2 →
    11240 * (∑ v, (N v).ncard ^ 2) + 931 * n ^ 3 < 14163 * n * G.edgeSet.ncard →
    (∀ V' : Set V, 2 * V'.ncard + 1 ≥ n → 50 * (G.induce V').edgeSet.ncard > n ^ 2) →
    (∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * n) →
    (¬ ∃ φ : V → Fin 5, ∀ u v : V, G.Adj u v → φ u + 1 = φ v ∨ φ v + 1 = φ u) →
    (¬ ∃ φ : V → Fin 8, ∀ u v : V, G.Adj u v → φ v - φ u = 3 ∨ φ v - φ u = 4 ∨ φ v - φ u = 5) →
    (∃ v : V, 3 * (N v).ncard ≤ n) →
    (∃ u v : V, G.Adj u v ∧ n < 2 * ((N u).ncard + (N v).ncard)) →
    (∀ c : V → Fin 3, (∀ u v : V, G.Adj u v → c u ≠ c v) →
      let I : Fin 3 → Set V := fun i => {v | c v = i}
      (∀ i : Fin 3, 0 < (I i).ncard ∧ 5 * (I i).ncard < 2 * n) →
      (∀ i j : Fin 3, i ≠ j →
        (I j).ncard * n ^ 2 < 25 * (n - 2 * (I i).ncard) * (G.induce (I i ∪ I j)).edgeSet.ncard) →
      (∃ u w : V, u ≠ w ∧ ¬ G.Adj u w ∧ n ≤ 2 * (N u ∪ N w).ncard ∧ c u = c w) →
      False)

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    let n := Fintype.card V
    let N := G.neighborSet
    G.CliqueFree 3 → 12 ≤ n → 3 * n ^ 2 < 20 * G.edgeSet.ncard → 5 * G.edgeSet.ncard < n ^ 2 →
    11240 * (∑ v, (N v).ncard ^ 2) + 931 * n ^ 3 < 14163 * n * G.edgeSet.ncard →
    (∀ V' : Set V, 2 * V'.ncard + 1 ≥ n → 50 * (G.induce V').edgeSet.ncard > n ^ 2) →
    (∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * n) →
    (¬ ∃ φ : V → Fin 5, ∀ u v : V, G.Adj u v → φ u + 1 = φ v ∨ φ v + 1 = φ u) →
    (¬ ∃ φ : V → Fin 8, ∀ u v : V, G.Adj u v → φ v - φ u = 3 ∨ φ v - φ u = 4 ∨ φ v - φ u = 5) →
    (∃ v : V, 3 * (N v).ncard ≤ n) →
    (∃ u v : V, G.Adj u v ∧ n < 2 * ((N u).ncard + (N v).ncard)) →
    (∀ c : V → Fin 3, (∀ u v : V, G.Adj u v → c u ≠ c v) →
      let I : Fin 3 → Set V := fun i => {v | c v = i}
      (∀ i : Fin 3, 0 < (I i).ncard ∧ 5 * (I i).ncard < 2 * n) →
      (∀ i j : Fin 3, i ≠ j →
        (I j).ncard * n ^ 2 < 25 * (n - 2 * (I i).ncard) * (G.induce (I i ∪ I j)).edgeSet.ncard) →
      (∃ u w : V, u ≠ w ∧ ¬ G.Adj u w ∧ n ≤ 2 * (N u ∪ N w).ncard ∧ c u ≠ c w) →
      False)

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R1_H2_R1_H3_R2_H1_R1_H3_R1.H1 := by
  intro h1 h2 V _ G n N hTF hn12 hlow hhigh hmom hα hcomp hcoup hc3 hnoC5 h13 hHE hC4 hC5 h2K2 hwit _
  classical
  by_contra hno
  push Not at hno
  have hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2 := fun V' hV' => hno V' hV'
  have hnoAnd3 : ¬ ∃ φ : V → Fin 8,
      ∀ u v : V, G.Adj u v → φ v - φ u = 3 ∨ φ v - φ u = 4 ∨ φ v - φ u = 5 := by
    rintro ⟨φ, hφ⟩
    obtain ⟨V', hV1, hV2⟩ :=
      OMA.R_Erdos128_erdos_128_R1_H2_R1_H2_R1_H3_R2_H1_R1.and3_hom_sparse_half G φ hφ
    exact absurd hV2 (not_le.mpr (hH V' hV1))
  obtain ⟨col⟩ := hc3
  have hc' : ∀ u v : V, G.Adj u v → col u ≠ col v := fun u v huv => col.valid huv
  have hpos_all : ∀ i : Fin 3, 0 < ({v | col v = i} : Set V).ncard := by
    intro i
    by_contra h0
    have heq0 : ({v | col v = i} : Set V).ncard = 0 := by omega
    have hsum_c : ({v | col v = 0} : Set V).ncard + ({v | col v = 1} : Set V).ncard +
        ({v | col v = 2} : Set V).ncard = Fintype.card V := by
      have hc_eq : ∀ k : Fin 3, ({v | col v = k} : Set V).ncard =
          (Finset.univ.filter (fun v => col v = k)).card := by
        intro k
        have : ({v | col v = k} : Set V) = ((Finset.univ.filter (fun v => col v = k) : Finset V) : Set V) := by
          ext v; simp
        rw [this, Set.ncard_coe_finset]
      rw [hc_eq 0, hc_eq 1, hc_eq 2]
      have hdisj01 : Disjoint (Finset.univ.filter (fun v => col v = 0))
          (Finset.univ.filter (fun v => col v = 1)) := by
        rw [Finset.disjoint_left]; intro v h1 h2
        simp only [Finset.mem_filter] at h1 h2; omega
      have hdisj012 : Disjoint (Finset.univ.filter (fun v => col v = 0) ∪
          Finset.univ.filter (fun v => col v = 1))
          (Finset.univ.filter (fun v => col v = 2)) := by
        rw [Finset.disjoint_left]; intro v h1 h2
        simp only [Finset.mem_union, Finset.mem_filter] at h1 h2; omega
      have huniv : Finset.univ.filter (fun v => col v = 0) ∪
          Finset.univ.filter (fun v => col v = 1) ∪
          Finset.univ.filter (fun v => col v = 2) = Finset.univ := by
        ext v
        have hcv : col v = 0 ∨ col v = 1 ∨ col v = 2 := by omega
        rcases hcv with h | h | h <;> simp [h]
      have hcard := Finset.card_union_of_disjoint hdisj012
      rw [Finset.card_union_of_disjoint hdisj01, huniv, Finset.card_univ] at hcard
      omega
    have h0_lt : 5 * ({v | col v = 0} : Set V).ncard < 2 * Fintype.card V :=
      hα _ (indep_of_colorClass G col hc' 0)
    have h1_lt : 5 * ({v | col v = 1} : Set V).ncard < 2 * Fintype.card V :=
      hα _ (indep_of_colorClass G col hc' 1)
    have h2_lt : 5 * ({v | col v = 2} : Set V).ncard < 2 * Fintype.card V :=
      hα _ (indep_of_colorClass G col hc' 2)
    rcases i with ⟨iv, hiv⟩
    interval_cases iv
    · have : ({v | col v = (0 : Fin 3)} : Set V).ncard = 0 := heq0
      omega
    · have : ({v | col v = (1 : Fin 3)} : Set V).ncard = 0 := heq0
      omega
    · have : ({v | col v = (2 : Fin 3)} : Set V).ncard = 0 := heq0
      omega
  have hI_bounds : ∀ i : Fin 3, 0 < ({v | col v = i} : Set V).ncard ∧
      5 * ({v | col v = i} : Set V).ncard < 2 * Fintype.card V :=
    fun i => ⟨hpos_all i, hα _ (indep_of_colorClass G col hc' i)⟩
  have hI_cuts : ∀ i j : Fin 3, i ≠ j →
      ({v | col v = j} : Set V).ncard * Fintype.card V ^ 2 <
        25 * (Fintype.card V - 2 * ({v | col v = i} : Set V).ncard) *
          (G.induce ({v | col v = i} ∪ {v | col v = j})).edgeSet.ncard :=
    fun i j hij => colorClass_half_cut G hH hα col hc' i j hij
  obtain ⟨u, w, huw, hnuw, hcov⟩ := hwit
  by_cases hceq : col u = col w
  · exact h1 V G hTF hn12 hlow hhigh hmom hH hα hnoC5 hnoAnd3
      h13 hHE col hc' hI_bounds hI_cuts ⟨u, w, huw, hnuw, hcov, hceq⟩
  · exact h2 V G hTF hn12 hlow hhigh hmom hH hα hnoC5 hnoAnd3
      h13 hHE col hc' hI_bounds hI_cuts ⟨u, w, huw, hnuw, hcov, hceq⟩

end OMA.R_Erdos128_erdos_128_R1_H2_R1_H2_R1_H3_R2_H1_R1_H3_R1_H1_R1
