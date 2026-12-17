import OMAReductions.R_Erdos567_erdos_567_parts_iii_R1_H2_R1
import Mathlib

/-! Take `B = 512`. In a `C₄`-free graph two distinct vertices have at most one common neighbour,
so `∑ deg² ≤ 2 N²`, and fewer than half of the `N` vertices have degree at least
`D = 2 ⌊√N⌋ + 2`. Embed `H` greedily into the low-degree vertices, always removing a vertex of
least degree `δ` inside the current set, so `δ² ≤ 2 e`. When it is added back, at most
`n + δ D ≤ N / 2` host vertices are excluded: the images already used and the host neighbours
of the images of its neighbours. -/

namespace Erdos567H1

open SimpleGraph Finset
open scoped Classical

theorem inj4 {V : Type} {x a y b : V} (h1 : x ≠ a) (h2 : x ≠ y) (h3 : x ≠ b) (h4 : a ≠ y)
    (h5 : a ≠ b) (h6 : y ≠ b) : Function.Injective ![x, a, y, b] := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> simp_all

theorem common_le {V : Type} [Fintype V] (C : SimpleGraph V)
    (hC : ¬ ∃ v : Fin 4 → V, Function.Injective v ∧ C.Adj (v 0) (v 1) ∧
      C.Adj (v 1) (v 2) ∧ C.Adj (v 2) (v 3) ∧ C.Adj (v 3) (v 0))
    {x y : V} (hxy : x ≠ y) : (univ.filter (fun v => C.Adj v x ∧ C.Adj v y)).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro a ha b hb
  by_contra hab
  rw [mem_filter] at ha hb
  apply hC
  refine ⟨![x, a, y, b], inj4 ha.2.1.ne.symm hxy hb.2.1.ne.symm ha.2.2.ne hab hb.2.2.ne.symm,
    ?_, ?_, ?_, ?_⟩
  · show C.Adj x a
    exact ha.2.1.symm
  · show C.Adj a y
    exact ha.2.2
  · show C.Adj y b
    exact hb.2.2.symm
  · show C.Adj b x
    exact hb.2.1

/-- The degree in the host graph. -/
noncomputable def dg {V : Type} [Fintype V] (C : SimpleGraph V) (v : V) : ℕ :=
  (univ.filter (C.Adj v)).card

theorem sum_sq_le {V : Type} [Fintype V] (C : SimpleGraph V)
    (hC : ¬ ∃ v : Fin 4 → V, Function.Injective v ∧ C.Adj (v 0) (v 1) ∧
      C.Adj (v 1) (v 2) ∧ C.Adj (v 2) (v 3) ∧ C.Adj (v 3) (v 0)) :
    ∑ v, dg C v * dg C v ≤ Fintype.card V * Fintype.card V + Fintype.card V * Fintype.card V := by
  have h1 : ∀ v, dg C v * dg C v =
      ∑ x, ∑ y, (if C.Adj v x ∧ C.Adj v y then 1 else 0) := by
    intro v
    unfold dg
    rw [card_filter, Finset.sum_mul_sum]
    apply sum_congr rfl
    intro x _
    apply sum_congr rfl
    intro y _
    by_cases hx : C.Adj v x <;> by_cases hy : C.Adj v y <;> simp [hx, hy]
  have hpair : ∀ x y : V, ∑ v, (if C.Adj v x ∧ C.Adj v y then 1 else 0) ≤
      1 + (if x = y then Fintype.card V else 0) := by
    intro x y
    by_cases hxy : x = y
    · rw [if_pos hxy]
      calc ∑ v, (if C.Adj v x ∧ C.Adj v y then 1 else 0) ≤ ∑ _v : V, 1 :=
            sum_le_sum (fun v _ => by split <;> omega)
        _ = Fintype.card V := by simp
        _ ≤ 1 + Fintype.card V := by omega
    · rw [if_neg hxy, ← card_filter]
      have := common_le C hC hxy
      omega
  calc ∑ v, dg C v * dg C v
        = ∑ v, ∑ x, ∑ y, (if C.Adj v x ∧ C.Adj v y then 1 else 0) :=
          sum_congr rfl (fun v _ => h1 v)
    _ = ∑ x, ∑ y, ∑ v, (if C.Adj v x ∧ C.Adj v y then 1 else 0) := by
          rw [Finset.sum_comm]
          exact sum_congr rfl (fun x _ => Finset.sum_comm)
    _ ≤ ∑ x : V, ∑ y : V, (1 + (if x = y then Fintype.card V else 0)) :=
          sum_le_sum (fun x _ => sum_le_sum (fun y _ => hpair x y))
    _ = ∑ _x : V, (Fintype.card V + Fintype.card V) := by
          apply sum_congr rfl
          intro x _
          rw [sum_add_distrib, sum_const, card_univ, smul_eq_mul, mul_one, sum_ite_eq,
            if_pos (mem_univ x)]
    _ = Fintype.card V * Fintype.card V + Fintype.card V * Fintype.card V := by
          rw [sum_const, card_univ, smul_eq_mul]
          ring

theorem high_card {V : Type} [Fintype V] (C : SimpleGraph V)
    (hC : ¬ ∃ v : Fin 4 → V, Function.Injective v ∧ C.Adj (v 0) (v 1) ∧
      C.Adj (v 1) (v 2) ∧ C.Adj (v 2) (v 3) ∧ C.Adj (v 3) (v 0)) (D : ℕ) :
    (univ.filter (fun v => ¬ dg C v < D)).card * (D * D) ≤
      2 * (Fintype.card V * Fintype.card V) := by
  calc (univ.filter (fun v => ¬ dg C v < D)).card * (D * D)
        = ∑ _v ∈ univ.filter (fun v => ¬ dg C v < D), D * D := by rw [sum_const, smul_eq_mul]
    _ ≤ ∑ v ∈ univ.filter (fun v => ¬ dg C v < D), dg C v * dg C v := by
          apply sum_le_sum
          intro v hv
          have h := (mem_filter.mp hv).2
          push Not at h
          exact Nat.mul_le_mul h h
    _ ≤ ∑ v, dg C v * dg C v := sum_le_sum_of_subset (filter_subset _ _)
    _ ≤ _ := (sum_sq_le C hC).trans (le_of_eq (by ring))

theorem ordered_le {n : ℕ} (H : SimpleGraph (Fin n)) :
    (univ.filter (fun p : Fin n × Fin n => H.Adj p.1 p.2)).card ≤
      2 * (univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ H.Adj p.1 p.2)).card := by
  set E := univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ H.Adj p.1 p.2)
  have hD : univ.filter (fun p : Fin n × Fin n => H.Adj p.1 p.2) ⊆ E ∪ E.image Prod.swap := by
    intro p hp
    have hpa : H.Adj p.1 p.2 := (mem_filter.mp hp).2
    rcases lt_trichotomy p.1 p.2 with hlt | heq | hgt
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hlt, hpa⟩)
    · exact False.elim (H.irrefl (heq ▸ hpa))
    · refine mem_union_right _ (mem_image.mpr ⟨p.swap, ?_, Prod.swap_swap _⟩)
      exact mem_filter.mpr ⟨mem_univ _, hgt, hpa.symm⟩
  calc (univ.filter (fun p : Fin n × Fin n => H.Adj p.1 p.2)).card
        ≤ (E ∪ E.image Prod.swap).card := card_le_card hD
    _ ≤ E.card + (E.image Prod.swap).card := card_union_le _ _
    _ ≤ 2 * E.card := by
          have := card_image_le (s := E) (f := Prod.swap)
          omega

theorem low_vertex {n : ℕ} (H : SimpleGraph (Fin n)) (S : Finset (Fin n)) (hS : S.Nonempty) :
    ∃ u ∈ S, (S.filter (H.Adj u)).card * (S.filter (H.Adj u)).card ≤
      2 * (univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ H.Adj p.1 p.2)).card := by
  obtain ⟨u, hu, hmin⟩ := S.exists_min_image (fun u => (S.filter (H.Adj u)).card) hS
  refine ⟨u, hu, ?_⟩
  have h1 : (S.filter (H.Adj u)).card ≤ S.card := card_le_card (filter_subset _ _)
  have h2 : S.card * (S.filter (H.Adj u)).card ≤ ∑ w ∈ S, (S.filter (H.Adj w)).card := by
    rw [← smul_eq_mul, ← sum_const]
    exact sum_le_sum (fun w hw => hmin w hw)
  have h3 : ∑ w ∈ S, (S.filter (H.Adj w)).card ≤
      (univ.filter (fun p : Fin n × Fin n => H.Adj p.1 p.2)).card := by
    have : ∑ w ∈ S, (S.filter (H.Adj w)).card =
        ((S ×ˢ S).filter (fun p : Fin n × Fin n => H.Adj p.1 p.2)).card := by
      rw [card_filter, sum_product]
      exact sum_congr rfl (fun w _ => card_filter _ _)
    rw [this]
    apply card_le_card
    intro p hp
    rw [mem_filter] at hp ⊢
    exact ⟨mem_univ _, hp.2⟩
  calc (S.filter (H.Adj u)).card * (S.filter (H.Adj u)).card
        ≤ S.card * (S.filter (H.Adj u)).card := Nat.mul_le_mul_right _ h1
    _ ≤ _ := h2.trans (h3.trans (ordered_le H))

end Erdos567H1

open SimpleGraph Finset Erdos567H1 in
open scoped Classical in
theorem OMA.solution : OMA.R_Erdos567_erdos_567_parts_iii_R1_H2_R1.H1 := by
  refine ⟨512, by norm_num, ?_⟩
  intro n H hH V _ C hN hC
  set E := (univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ H.Adj p.1 p.2)).card with hE
  have hn : n ≤ 2 * E := OMA.R_Erdos567_erdos_567_parts_iii_R1_H2_R1.vertices_twice H hH
  by_cases hn0 : n = 0
  · subst hn0
    exact ⟨fun i => i.elim0, fun i => i.elim0, fun u => u.elim0⟩
  set N := Fintype.card V with hNdef
  have hN1 : 512 ≤ N := by omega
  set s := Nat.sqrt N with hs
  have hs1 : 1 ≤ s := Nat.sqrt_pos.mpr (by omega)
  have hsN : s * s ≤ N := Nat.sqrt_le N
  have hNs : N < (s + 1) * (s + 1) := by
    have := Nat.lt_succ_sqrt' N
    rw [Nat.succ_eq_add_one, pow_two] at this
    exact this
  set D := 2 * s + 2 with hD
  set L := univ.filter (fun v => dg C v < D) with hLdef
  have hL : N < 2 * L.card := by
    set c := (univ.filter (fun v => ¬ dg C v < D)).card with hc
    have hsum : L.card + c = N := by
      rw [hLdef, hc, card_filter_add_card_filter_not, card_univ]
    have hhigh := high_card C hC D
    rw [← hc] at hhigh
    have hDD : 4 * N < D * D := by
      rw [hD]
      nlinarith
    have h2c : 2 * c < N := by
      by_cases hc0 : c = 0
      · omega
      · have h4 : c * (4 * N) < c * (D * D) := Nat.mul_lt_mul_of_pos_left hDD (by omega)
        have h5 : 2 * c * (2 * N) < N * (2 * N) := by nlinarith
        exact Nat.lt_of_mul_lt_mul_right h5
    omega
  have key : ∀ δ : ℕ, δ * δ ≤ 2 * E → 2 * (n + δ * D) ≤ N := by
    intro δ hδ
    have hD2 : D * D ≤ 16 * N := by
      rw [hD]
      nlinarith
    have hsq : (4 * (δ * D)) * (4 * (δ * D)) ≤ N * N := by
      have h1 : (δ * δ) * (D * D) ≤ (2 * E) * (16 * N) := Nat.mul_le_mul hδ hD2
      have h2 : 512 * E * N ≤ N * N := Nat.mul_le_mul_right N hN
      nlinarith
    have h4 : 4 * (δ * D) ≤ N := Nat.mul_self_le_mul_self_iff.mp hsq
    generalize δ * D = P at h4 ⊢
    omega
  obtain ⟨v0, -⟩ : L.Nonempty := by
    rw [← card_pos]
    omega
  have claim : ∀ S : Finset (Fin n), ∃ g : Fin n → V, Set.InjOn g S ∧ (∀ u ∈ S, g u ∈ L) ∧
      ∀ u ∈ S, ∀ w ∈ S, H.Adj u w → ¬ C.Adj (g u) (g w) := by
    intro S
    induction S using Finset.strongInduction with
    | H S ih =>
      rcases S.eq_empty_or_nonempty with hS | hS
      · subst hS
        exact ⟨fun _ => v0, by simp, by simp, by simp⟩
      · obtain ⟨u, hu, hδ⟩ := low_vertex H S hS
        obtain ⟨g, hinj, hgL, hgE⟩ := ih (S.erase u) (erase_ssubset hu)
        set nb := (S.erase u).filter (H.Adj u) with hnb
        set F := (S.erase u).image g ∪ nb.biUnion (fun w => univ.filter (C.Adj (g w))) with hF
        have hFc : F.card ≤ n + (S.filter (H.Adj u)).card * D := by
          have h1 : ((S.erase u).image g).card ≤ n := by
            calc ((S.erase u).image g).card ≤ (S.erase u).card := card_image_le
              _ ≤ Fintype.card (Fin n) := card_le_univ _
              _ = n := Fintype.card_fin n
          have h2 : (nb.biUnion (fun w => univ.filter (C.Adj (g w)))).card ≤ nb.card * D := by
            calc (nb.biUnion (fun w => univ.filter (C.Adj (g w)))).card
                  ≤ ∑ w ∈ nb, (univ.filter (C.Adj (g w))).card := card_biUnion_le
              _ ≤ ∑ _w ∈ nb, D := by
                  apply sum_le_sum
                  intro w hw
                  have hw' : w ∈ S.erase u := (mem_filter.mp hw).1
                  have := (mem_filter.mp (hgL w hw')).2
                  exact this.le
              _ = nb.card * D := by rw [sum_const, smul_eq_mul]
          have h3 : nb.card ≤ (S.filter (H.Adj u)).card := by
            apply card_le_card
            intro w hw
            rw [mem_filter] at hw ⊢
            exact ⟨mem_of_mem_erase hw.1, hw.2⟩
          calc F.card ≤ ((S.erase u).image g).card +
                (nb.biUnion (fun w => univ.filter (C.Adj (g w)))).card := card_union_le _ _
            _ ≤ n + nb.card * D := Nat.add_le_add h1 h2
            _ ≤ n + (S.filter (H.Adj u)).card * D := by
                have := Nat.mul_le_mul_right D h3
                omega
        have hlt : F.card < L.card := by
          have := key _ hδ
          omega
        obtain ⟨y, hyL, hyF⟩ := exists_mem_notMem_of_card_lt_card hlt
        have hy1 : ∀ w ∈ S.erase u, g w ≠ y := by
          intro w hw heq
          exact hyF (mem_union_left _ (mem_image.mpr ⟨w, hw, heq⟩))
        have hy2 : ∀ w ∈ S.erase u, H.Adj u w → ¬ C.Adj (g w) y := by
          intro w hw hadj hC'
          apply hyF
          refine mem_union_right _ (mem_biUnion.mpr ⟨w, ?_, ?_⟩)
          · exact mem_filter.mpr ⟨hw, hadj⟩
          · exact mem_filter.mpr ⟨mem_univ _, hC'⟩
        refine ⟨Function.update g u y, ?_, ?_, ?_⟩
        · intro a ha b hb hab
          have ha' : a ∈ S := ha
          have hb' : b ∈ S := hb
          by_cases hau : a = u
          · by_cases hbu : b = u
            · rw [hau, hbu]
            · subst hau
              rw [Function.update_self, Function.update_of_ne hbu] at hab
              exact absurd hab.symm (hy1 b (mem_erase.mpr ⟨hbu, hb'⟩))
          · by_cases hbu : b = u
            · subst hbu
              rw [Function.update_self, Function.update_of_ne hau] at hab
              exact absurd hab (hy1 a (mem_erase.mpr ⟨hau, ha'⟩))
            · rw [Function.update_of_ne hau, Function.update_of_ne hbu] at hab
              exact hinj (mem_erase.mpr ⟨hau, ha'⟩) (mem_erase.mpr ⟨hbu, hb'⟩) hab
        · intro a ha
          by_cases hau : a = u
          · subst hau
            rw [Function.update_self]
            exact hyL
          · rw [Function.update_of_ne hau]
            exact hgL a (mem_erase.mpr ⟨hau, ha⟩)
        · intro a ha b hb hab
          have hne : a ≠ b := hab.ne
          by_cases hau : a = u
          · subst hau
            have hbu : b ≠ a := hne.symm
            rw [Function.update_self, Function.update_of_ne hbu]
            intro hC'
            exact hy2 b (mem_erase.mpr ⟨hbu, hb⟩) hab hC'.symm
          · by_cases hbu : b = u
            · subst hbu
              rw [Function.update_self, Function.update_of_ne hau]
              exact hy2 a (mem_erase.mpr ⟨hau, ha⟩) hab.symm
            · rw [Function.update_of_ne hau, Function.update_of_ne hbu]
              exact hgE a (mem_erase.mpr ⟨hau, ha⟩) b (mem_erase.mpr ⟨hbu, hb⟩) hab
  obtain ⟨g, hinj, -, hgE⟩ := claim univ
  exact ⟨g, fun a b hab => hinj (mem_coe.mpr (mem_univ a)) (mem_coe.mpr (mem_univ b)) hab,
    fun u v huv => hgE u (mem_univ u) v (mem_univ v) huv⟩
