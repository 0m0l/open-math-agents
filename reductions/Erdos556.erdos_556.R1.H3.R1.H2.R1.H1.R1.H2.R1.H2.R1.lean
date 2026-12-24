import OMAReductions.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H1_R1_H2_R1

/-!
# Reduction `Erdos556.erdos_556.R1.H3.R1.H2.R1.H1.R1.H2.R1.H2.R1`

Clean 4-way modular split of `H2.R1.H2` (`r_o = 1, L_1 = 11`) keeping every staged file well under `512 KiB`:
- `H1`: Unified `AsymDFLY` + `Kopylov` bipartite block edge+cross bound against `C_11` (`D5 = ∅` and `D5 ≠ ∅`).
- `H2`: Block-cut DP edge bounds & 4-way structural decomposition (`BlockCut + Kopylov + Bollobas`) for `9 ≤ |S| ≤ 22`.
- `H3`: Odd-Ear Parity Miracle for 2-connected non-bipartite `C_{>=9}`-odd-free induced blocks.
- `H4`: Exact `C_11` intra-edge, degree-5 neighborhood, and cyclic cross-edge bounds (`C_6, C_7, C_8, C_10, C_12, C_{>=14}`).
-/

namespace OMA.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1

open SimpleGraph Finset
open Classical

/-- `H1`: Unified bipartite `AsymDFLY` + `Kopylov` edge+cross bound against `C_11`. -/
def H1 : Prop :=
  ∀ (G : SimpleGraph (Fin 33)),
    ¬ (cycleGraph 9 ⊑ G) →
    (∀ S : Finset (Fin 33), (∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v) → S.card ≤ 13) →
    ∀ f : Copy (cycleGraph 11) G,
    ∀ D5 B0 : Finset (Fin 33),
      (∀ v ∈ D5, v ∉ Set.range f ∧ (Finset.univ.filter (fun i : Fin 11 => G.Adj v (f i))).card = 5) →
      (∀ v ∈ B0, v ∉ Set.range f ∧ (Finset.univ.filter (fun i : Fin 11 => G.Adj v (f i))).card ≤ 4) →
      (∀ w ∈ B0, (D5.filter (G.Adj w)).card ≤ 1) →
      (∀ w ∈ B0, (D5.filter (G.Adj w)).card = 1 → (Finset.univ.filter (fun i : Fin 11 => G.Adj w (f i))).card ≤ 2) →
      (∀ K : ℕ, 8 ≤ K → Even K →
        ∀ g : Copy (cycleGraph K) G, Disjoint (Set.range g) (Set.range f) →
        (∀ a : Fin K, (Finset.univ.filter (fun i : Fin 11 => G.Adj (g a) (f i))).card ≤ 4) →
        ∑ a : Fin K, (Finset.univ.filter (fun i : Fin 11 => G.Adj (g a) (f i))).card ≤ 4 * K - 16) →
      14 ≤ B0.card → B0.card ≤ (if D5 = ∅ then 22 else 21) →
      (3 ≤ B0.card ∧ ∀ v : (B0 : Set (Fin 33)), ((G.induce ↑B0).induce {u | u ≠ v}).Connected) →
      (G.induce ↑B0).IsBipartite →
      (G.induce ↑B0).edgeFinset.card +
        ∑ v ∈ B0, ((Finset.univ.filter (fun i : Fin 11 => G.Adj v (f i))).card + (D5.filter (G.Adj v)).card) ≤
        if D5 = ∅ then (match B0.card with | 14 => 95 | 15 => 100 | 16 => 111 | 17 => 121 | 18 => 130 | 19 => 138 | 20 => 145 | 21 => 151 | 22 => 156 | _ => 200)
        else (match B0.card with | 14 => 103 | 15 => 114 | 16 => 124 | 17 => 133 | 18 => 141 | 19 => 148 | 20 => 154 | 21 => 159 | _ => 200)

/-- `H2`: Block-cut DP edge bounds & 4-way structural decomposition for `9 ≤ |S| ≤ 22`. -/
def H2 : Prop :=
  ∀ (G : SimpleGraph (Fin 33)) (S : Finset (Fin 33)),
    9 ≤ S.card → S.card ≤ 22 →
    ¬ (cycleGraph 9 ⊑ G.induce ↑S) →
    ¬ (cycleGraph 11 ⊑ G.induce ↑S) →
    (∀ B ⊆ S, (3 ≤ B.card ∧ ∀ v : (B : Set (Fin 33)), ((G.induce ↑B).induce {u | u ≠ v}).Connected) →
      ¬ (G.induce ↑B).IsBipartite → ∀ c, 13 ≤ c → ¬ (cycleGraph c ⊑ G.induce ↑B)) →
    (G.induce ↑S).edgeFinset.card ≤ (if 14 ≤ S.card then S.card * S.card / 4 else 43) ∧
    ((∃ B0 ⊆ S, 14 ≤ B0.card ∧
        (3 ≤ B0.card ∧ ∀ v : (B0 : Set (Fin 33)), ((G.induce ↑B0).induce {u | u ≠ v}).Connected) ∧
        (G.induce ↑B0).IsBipartite ∧
        (G.induce ↑S).edgeFinset.card ≤ (G.induce ↑B0).edgeFinset.card +
          (if S.card + 1 - B0.card ≤ 8 then (S.card + 1 - B0.card) * (S.card - B0.card) / 2 else 29)) ∨
     ((∃ B ⊆ S, (3 ≤ B.card ∧ ∀ v : (B : Set (Fin 33)), ((G.induce ↑B).induce {u | u ≠ v}).Connected) ∧
        ¬ (G.induce ↑B).IsBipartite ∧ cycleGraph 12 ⊑ G.induce ↑B) ∧
      (G.induce ↑S).edgeFinset.card ≤ 5 * S.card - 12) ∨
     ((∃ B ⊆ S, (3 ≤ B.card ∧ ∀ v : (B : Set (Fin 33)), ((G.induce ↑B).induce {u | u ≠ v}).Connected) ∧
        ¬ (G.induce ↑B).IsBipartite ∧ cycleGraph 10 ⊑ G.induce ↑B) ∧
      (G.induce ↑S).edgeFinset.card ≤ 4 * S.card) ∨
     ((G.induce ↑S).edgeFinset.card ≤ 4 * S.card - 4 ∧
      (cycleGraph 12 ⊑ G.induce ↑S ∨ cycleGraph 10 ⊑ G.induce ↑S ∨
       cycleGraph 8 ⊑ G.induce ↑S ∨ cycleGraph 7 ⊑ G.induce ↑S ∨
       (cycleGraph 6 ⊑ G.induce ↑S ∧ (G.induce ↑S).edgeFinset.card ≤ 3 * S.card) ∨
       (G.induce ↑S).edgeFinset.card ≤ 5 * S.card / 2)))

/-- `H3`: Odd-Ear Parity Miracle for 2-connected non-bipartite `C_{>=9}`-odd-free induced blocks. -/
def H3 : Prop :=
  ∀ (G : SimpleGraph (Fin 33)) (B : Finset (Fin 33)),
    (3 ≤ B.card ∧ ∀ v : (B : Set (Fin 33)), ((G.induce (B : Set (Fin 33))).induce {u | u ≠ v}).Connected) →
    ¬ (G.induce (B : Set (Fin 33))).IsBipartite →
    (∀ L : ℕ, 9 ≤ L → Odd L → ¬ (cycleGraph L ⊑ G.induce (B : Set (Fin 33)))) →
    (∀ r : ℕ, 7 ≤ r → ¬ (cycleGraph (2 * r) ⊑ G.induce (B : Set (Fin 33)))) ∧
    (cycleGraph 10 ⊑ G.induce (B : Set (Fin 33)) → cycleGraph 7 ⊑ G.induce (B : Set (Fin 33))) ∧
    (∀ f : Copy (cycleGraph 12) (G.induce (B : Set (Fin 33))),
      ∃ i : Fin 12, (G.induce (B : Set (Fin 33))).Adj (f i) (f ⟨(i.val + 6) % 12, by omega⟩))

/-- `H4`: Exact `C_11` intra-edge, degree-5 neighborhood, and cyclic cross-edge bounds. -/
def H4 : Prop :=
  ∀ (G : SimpleGraph (Fin 33)),
    ¬ (cycleGraph 9 ⊑ G) →
    ∀ f : Copy (cycleGraph 11) G,
      (∑ i : Fin 11, (Finset.univ.filter (fun j : Fin 11 => G.Adj (f i) (f j))).card ≤ 38) ∧
      (∀ v : Fin 33, v ∉ Set.range f →
        (Finset.univ.filter (fun i : Fin 11 => G.Adj v (f i))).card ≤ 5) ∧
      (∀ v : Fin 33, v ∉ Set.range f →
        (Finset.univ.filter (fun i : Fin 11 => G.Adj v (f i))).card = 5 →
        (∀ i j : Fin 11, G.Adj (f i) (f j) → (cycleGraph 11).Adj i j) ∧
        (∑ i : Fin 11, (Finset.univ.filter (fun j : Fin 11 => G.Adj (f i) (f j))).card ≤ 22) ∧
        (∀ w : Fin 33, w ∉ Set.range f → G.Adj v w →
          (Finset.univ.filter (fun i : Fin 11 => G.Adj w (f i))).card ≤ 2) ∧
        (∀ u w : Fin 33, u ≠ v → u ∉ Set.range f → w ∉ Set.range f → G.Adj v w → G.Adj w u →
          (Finset.univ.filter (fun i : Fin 11 => G.Adj u (f i))).card ≠ 5)) ∧
      (∀ (K Bnd : ℕ), (K = 6 ∧ Bnd = 15 ∨ K = 7 ∧ Bnd = 7 ∨ K = 8 ∧ Bnd = 16 ∨ K = 10 ∧ Bnd = 20 ∨ K = 12 ∧ Bnd = 31) →
        ∀ g : Copy (cycleGraph K) G, Disjoint (Set.range g) (Set.range f) →
        (∀ a : Fin K, (Finset.univ.filter (fun i : Fin 11 => G.Adj (g a) (f i))).card ≤ 4) →
        ∑ a : Fin K, (Finset.univ.filter (fun i : Fin 11 => G.Adj (g a) (f i))).card ≤ Bnd) ∧
      (∀ K : ℕ, 14 ≤ K →
        ∀ g : Copy (cycleGraph K) G, Disjoint (Set.range g) (Set.range f) →
        (∀ a : Fin K, (Finset.univ.filter (fun i : Fin 11 => G.Adj (g a) (f i))).card ≤ 4) →
        4 * ∑ a : Fin K, (Finset.univ.filter (fun i : Fin 11 => G.Adj (g a) (f i))).card ≤ 11 * K)

section Helpers

private lemma mod_add_cancel {L i u v : ℕ} (hi : i < L) (hu : u < L) (hv : v < L)
    (h : (i + u) % L = (i + v) % L) : u = v := by
  have h1 : (i + u) % L = if i + u < L then i + u else i + u - L := by
    split_ifs with c
    · exact Nat.mod_eq_of_lt c
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  have h2 : (i + v) % L = if i + v < L then i + v else i + v - L := by
    split_ifs with c
    · exact Nat.mod_eq_of_lt c
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [h1, h2] at h
  split_ifs at h <;> omega

private lemma copy_adj_step {V : Type*} {G : SimpleGraph V} {L : ℕ} (hL : 3 ≤ L)
    (f : Copy (cycleGraph L) G) (i : Fin L) :
    G.Adj (f i) (f ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩) := by
  obtain ⟨k, rfl⟩ : ∃ k, L = k + 2 := ⟨L - 2, by omega⟩
  apply f.toHom.map_rel
  rw [cycleGraph_adj]
  right
  have h1 : (⟨(i.val + 1) % (k + 2), Nat.mod_lt _ (by omega)⟩ : Fin (k + 2)) = i + 1 := by
    apply Fin.ext; rw [Fin.val_add, Fin.val_one']
    simp [Nat.mod_eq_of_lt (by omega : 1 < k + 2)]
  rw [h1]; simp

private lemma sum_filter_adj_comm {V : Type*} [Fintype V] (G : SimpleGraph V)
    (A B : Finset V) :
    ∑ u ∈ A, (B.filter (G.Adj u)).card = ∑ v ∈ B, (A.filter (G.Adj v)).card := by
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun v _ => Finset.sum_congr rfl (fun u _ => ?_))
  by_cases h : G.Adj u v
  · rw [if_pos h, if_pos h.symm]
  · rw [if_neg h, if_neg (fun h' => h h'.symm)]

private lemma sum_induce_deg_eq_two_mul_edges {V : Type*} [Fintype V]
    (G : SimpleGraph V) (S : Finset V) :
    ∑ v ∈ S, (S.filter (G.Adj v)).card = 2 * (G.induce (S : Set V)).edgeFinset.card := by
  have hhs := (G.induce (S : Set V)).sum_degrees_eq_twice_card_edges
  rw [← hhs]
  let e : S ≃ (S : Set V) := Equiv.refl _
  rw [← Finset.sum_attach S (fun v => (S.filter (G.Adj v)).card)]
  have h1 : ∑ x ∈ S.attach, (S.filter (G.Adj x.1)).card =
      ∑ x : (S : Set V), (S.filter (G.Adj x.1)).card := by
    refine Finset.sum_bij (fun x _ => (⟨x.1, x.2⟩ : (S : Set V))) (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => Subtype.ext (congrArg Subtype.val h))
      (fun y _ => ⟨⟨y.1, y.2⟩, Finset.mem_attach _ _, rfl⟩) (fun _ _ => rfl)
  rw [h1]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [SimpleGraph.degree, SimpleGraph.neighborFinset_def]
  refine Finset.card_bij (fun y hy => (⟨y, (Finset.mem_filter.mp hy).1⟩ : (S : Set V)))
    (fun y hy => by
      simp only [Set.mem_toFinset, SimpleGraph.mem_neighborSet]
      exact (Finset.mem_filter.mp hy).2)
    (fun _ _ _ _ h => congrArg Subtype.val h)
    (fun y hy => ⟨y.1, Finset.mem_filter.mpr ⟨y.2, by simpa [SimpleGraph.mem_neighborSet] using hy⟩, rfl⟩)

private lemma deg_sum_decomp_3way (G : SimpleGraph (Fin 33))
    (f : Copy (cycleGraph 11) G) (O1 D5 S' : Finset (Fin 33))
    (hO1 : O1 = Finset.univ.image (fun i : Fin 11 => f i))
    (hD5_ind : ∀ u ∈ D5, ∀ v ∈ D5, ¬ G.Adj u v)
    (hD5_deg : ∀ v ∈ D5, (Finset.univ.filter (fun i : Fin 11 => G.Adj v (f i))).card = 5)
    (hdisj_OD : Disjoint O1 D5) (hdisj_OS : Disjoint O1 S') (hdisj_DS : Disjoint D5 S')
    (hcov : O1 ∪ D5 ∪ S' = Finset.univ) :
    ∑ v : Fin 33, (Finset.univ.filter (G.Adj v)).card =
      (∑ i : Fin 11, (Finset.univ.filter (fun j : Fin 11 => G.Adj (f i) (f j))).card) +
      10 * D5.card +
      2 * ∑ w ∈ S', ((Finset.univ.filter (fun i : Fin 11 => G.Adj w (f i))).card + (D5.filter (G.Adj w)).card) +
      2 * (G.induce (S' : Set (Fin 33))).edgeFinset.card := by
  have hfinj : Function.Injective (fun i : Fin 11 => f i) := fun _ _ h => f.injective h
  have hcard_O1 : ∀ v : Fin 33, (O1.filter (G.Adj v)).card =
      (Finset.univ.filter (fun i : Fin 11 => G.Adj v (f i))).card := by
    intro v; rw [hO1]
    refine Finset.card_bij (fun x hx => Classical.choose (Finset.mem_image.mp (Finset.mem_filter.mp hx).1))
      (fun x hx => by
        have hx1 := Finset.mem_image.mp (Finset.mem_filter.mp hx).1
        have hx2 := (Finset.mem_filter.mp hx).2
        have hspec := Classical.choose_spec hx1
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hspec.2.symm ▸ hx2⟩)
      (fun a ha b hb hEq => by
        have hsa := Classical.choose_spec (Finset.mem_image.mp (Finset.mem_filter.mp ha).1)
        have hsb := Classical.choose_spec (Finset.mem_image.mp (Finset.mem_filter.mp hb).1)
        rw [← hsa.2, ← hsb.2, hEq])
      (fun i hi => ⟨f i, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩,
        (Finset.mem_filter.mp hi).2⟩, by
        have hspec := Classical.choose_spec (Finset.mem_image.mp (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩ : f i ∈ Finset.univ.image (fun j : Fin 11 => f j)))
        exact hfinj hspec.2⟩)
  have hsplit_deg : ∀ v : Fin 33, (Finset.univ.filter (G.Adj v)).card =
      (O1.filter (G.Adj v)).card + (D5.filter (G.Adj v)).card + (S'.filter (G.Adj v)).card := by
    intro v
    have hu : Finset.univ.filter (G.Adj v) =
        (O1.filter (G.Adj v)) ∪ (D5.filter (G.Adj v)) ∪ (S'.filter (G.Adj v)) := by
      rw [← Finset.filter_union, ← Finset.filter_union, hcov]
    rw [hu, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint]
    · exact Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hdisj_OD
    · exact Disjoint.mono (Finset.union_subset (Finset.filter_subset _ _ |>.trans Finset.subset_union_left)
        (Finset.filter_subset _ _ |>.trans Finset.subset_union_right))
        (Finset.filter_subset _ _) (Finset.disjoint_union_left.mpr ⟨hdisj_OS, hdisj_DS⟩)
  have hsum_part : ∑ v : Fin 33, (Finset.univ.filter (G.Adj v)).card =
      (∑ v ∈ O1, (Finset.univ.filter (G.Adj v)).card) +
      (∑ v ∈ D5, (Finset.univ.filter (G.Adj v)).card) +
      (∑ v ∈ S', (Finset.univ.filter (G.Adj v)).card) := by
    rw [← hcov, Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hdisj_OS, hdisj_DS⟩),
      Finset.sum_union hdisj_OD]
  rw [hsum_part]
  simp only [hsplit_deg, Finset.sum_add_distrib]
  have hDD : ∑ v ∈ D5, (D5.filter (G.Adj v)).card = 0 := by
    refine Finset.sum_eq_zero (fun v hv => Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr ?_))
    intro u hu; exact hD5_ind v hv u hu
  have hDO : ∑ v ∈ D5, (O1.filter (G.Adj v)).card = 5 * D5.card := by
    calc ∑ v ∈ D5, (O1.filter (G.Adj v)).card
        = ∑ v ∈ D5, 5 := Finset.sum_congr rfl (fun v hv => by rw [hcard_O1, hD5_deg v hv])
      _ = 5 * D5.card := by simp [Nat.mul_comm]
  have hOD : ∑ v ∈ O1, (D5.filter (G.Adj v)).card = 5 * D5.card := by
    rw [sum_filter_adj_comm, hDO]
  have hOS : ∑ v ∈ O1, (S'.filter (G.Adj v)).card = ∑ w ∈ S', (O1.filter (G.Adj w)).card :=
    sum_filter_adj_comm G O1 S'
  have hDS : ∑ v ∈ D5, (S'.filter (G.Adj v)).card = ∑ w ∈ S', (D5.filter (G.Adj w)).card :=
    sum_filter_adj_comm G D5 S'
  have hSO : ∑ w ∈ S', (O1.filter (G.Adj w)).card =
      ∑ w ∈ S', (Finset.univ.filter (fun i : Fin 11 => G.Adj w (f i))).card :=
    Finset.sum_congr rfl (fun w _ => hcard_O1 w)
  have hOO : ∑ v ∈ O1, (O1.filter (G.Adj v)).card =
      ∑ i : Fin 11, (Finset.univ.filter (fun j : Fin 11 => G.Adj (f i) (f j))).card := by
    rw [hO1, Finset.sum_image (fun a _ b _ h => hfinj h)]
    exact Finset.sum_congr rfl (fun i _ => by rw [← hO1, hcard_O1])
  have hSS := sum_induce_deg_eq_two_mul_edges G S'
  rw [hOO, hOD, hOS, hDO, hDD, hDS, hSO, hSS]
  omega

private lemma cross_saving_of_cycle {K : ℕ} (G : SimpleGraph (Fin 33))
    (f : Copy (cycleGraph 11) G) (D5 S' : Finset (Fin 33))
    (hdeg_sum4 : ∀ w ∈ S', (Finset.univ.filter (fun i : Fin 11 => G.Adj w (f i))).card + (D5.filter (G.Adj w)).card ≤ 4)
    (hD5_1 : ∀ w ∈ S', (D5.filter (G.Adj w)).card ≤ 1)
    (g : Copy (cycleGraph K) (G.induce (S' : Set (Fin 33)))) {Bnd : ℕ}
    (hb : ∑ a : Fin K, (Finset.univ.filter (fun i : Fin 11 => G.Adj (g a).1 (f i))).card ≤ Bnd) :
    ∑ w ∈ S', ((Finset.univ.filter (fun i : Fin 11 => G.Adj w (f i))).card + (D5.filter (G.Adj w)).card) ≤
      Bnd + (if D5 = ∅ then 0 else K) + 4 * (S'.card - K) := by
  have hginj : Function.Injective (fun a : Fin K => (g a).1) := fun a b h => g.injective (Subtype.ext h)
  let C : Finset (Fin 33) := Finset.univ.image (fun a : Fin K => (g a).1)
  have hCsub : C ⊆ S' := by
    intro v hv; obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hv; exact (g a).2
  have hCcard : C.card = K := by
    dsimp only [C]; rw [Finset.card_image_of_injective _ hginj, Finset.card_univ, Fintype.card_fin]
  have hsp := Finset.sum_sdiff hCsub (f := fun w =>
    (Finset.univ.filter (fun i : Fin 11 => G.Adj w (f i))).card + (D5.filter (G.Adj w)).card)
  have hC_sum : ∑ w ∈ C, ((Finset.univ.filter (fun i : Fin 11 => G.Adj w (f i))).card + (D5.filter (G.Adj w)).card) ≤
      Bnd + (if D5 = ∅ then 0 else K) := by
    rw [Finset.sum_add_distrib]
    have h1 : ∑ w ∈ C, (Finset.univ.filter (fun i : Fin 11 => G.Adj w (f i))).card ≤ Bnd := by
      dsimp only [C]; rw [Finset.sum_image (fun a _ b _ h => hginj h)]; exact hb
    have h2 : ∑ w ∈ C, (D5.filter (G.Adj w)).card ≤ (if D5 = ∅ then 0 else K) := by
      split_ifs with h0
      · subst h0; simp
      · calc ∑ w ∈ C, (D5.filter (G.Adj w)).card
            ≤ ∑ _w ∈ C, 1 := Finset.sum_le_sum (fun w hw => hD5_1 w (hCsub hw))
          _ = K := by simp [hCcard]
    omega
  have hrest : ∑ w ∈ S' \ C, ((Finset.univ.filter (fun i : Fin 11 => G.Adj w (f i))).card + (D5.filter (G.Adj w)).card) ≤
      4 * (S'.card - K) := by
    calc _ ≤ ∑ _w ∈ S' \ C, 4 := Finset.sum_le_sum (fun w hw => hdeg_sum4 w (Finset.mem_sdiff.mp hw).1)
      _ = 4 * (S' \ C).card := by simp [Nat.mul_comm]
      _ = 4 * (S'.card - K) := by rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hCsub, hCcard]
  omega

private lemma cross_C12_chord_le_14 (G : SimpleGraph (Fin 33))
    (f : Copy (cycleGraph 11) G) (S' : Finset (Fin 33))
    (hSnotO : ∀ v ∈ S', v ∉ Set.range f)
    (hdeg4 : ∀ v ∈ S', (Finset.univ.filter (fun i : Fin 11 => G.Adj v (f i))).card ≤ 4)
    (hC7 : ∀ g : Copy (cycleGraph 7) G, Disjoint (Set.range g) (Set.range f) →
      (∀ a : Fin 7, (Finset.univ.filter (fun i : Fin 11 => G.Adj (g a) (f i))).card ≤ 4) →
      ∑ a : Fin 7, (Finset.univ.filter (fun i : Fin 11 => G.Adj (g a) (f i))).card ≤ 7)
    (g : Copy (cycleGraph 12) (G.induce (S' : Set (Fin 33))))
    (i0 : Fin 12)
    (hchord : (G.induce (S' : Set (Fin 33))).Adj (g i0) (g ⟨(i0.val + 6) % 12, by omega⟩)) :
    ∑ a : Fin 12, (Finset.univ.filter (fun i : Fin 11 => G.Adj (g a).1 (f i))).card ≤ 14 := by
  have hmakeC7 : ∀ j : Fin 12,
      (G.induce (S' : Set (Fin 33))).Adj (g j) (g ⟨(j.val + 6) % 12, by omega⟩) →
      ∃ c : Copy (cycleGraph 7) G, ∀ t : Fin 7, c t = (g ⟨(j.val + t.val) % 12, Nat.mod_lt _ (by omega)⟩).1 := by
    intro j hj
    let xs : Fin 7 → Fin 33 := fun t => (g ⟨(j.val + t.val) % 12, Nat.mod_lt _ (by omega)⟩).1
    have hxin : Function.Injective xs := by
      intro a b hEq
      have h1 := congrArg Fin.val (g.injective (Subtype.ext hEq))
      exact Fin.ext (mod_add_cancel j.isLt (by omega) (by omega) h1)
    have hxadj : ∀ t : Fin 7, G.Adj (xs t) (xs ⟨(t.val + 1) % 7, Nat.mod_lt _ (by omega)⟩) := by
      intro t
      by_cases ht6 : t.val = 6
      · have h0 : (⟨(t.val + 1) % 7, Nat.mod_lt _ (by omega)⟩ : Fin 7) = 0 := Fin.ext (by simp [ht6])
        rw [h0]; dsimp only [xs]
        have heq1 : (⟨(j.val + t.val) % 12, Nat.mod_lt _ (by omega)⟩ : Fin 12) = ⟨(j.val + 6) % 12, by omega⟩ :=
          Fin.ext (by simp [ht6])
        have heq2 : (⟨(j.val + (0 : Fin 7).val) % 12, Nat.mod_lt _ (by omega)⟩ : Fin 12) = j :=
          Fin.ext (by simp [Nat.mod_eq_of_lt j.isLt])
        rw [heq1, heq2]; exact hj.symm
      · have hlt : t.val + 1 < 7 := by have := t.isLt; omega
        have hstep := copy_adj_step (by omega) g ⟨(j.val + t.val) % 12, Nat.mod_lt _ (by omega)⟩
        dsimp only [xs]
        have heq : (⟨((j.val + t.val) % 12 + 1) % 12, Nat.mod_lt _ (by omega)⟩ : Fin 12) =
            ⟨(j.val + (t.val + 1) % 7) % 12, Nat.mod_lt _ (by omega)⟩ := by
          apply Fin.ext; dsimp only; rw [Nat.mod_eq_of_lt hlt, Nat.mod_add_mod, Nat.add_assoc]
        rw [heq] at hstep; exact hstep
    refine ⟨⟨⟨xs, ?_⟩, hxin⟩, fun _ => rfl⟩
    intro a b hab; rw [cycleGraph_adj] at hab
    rcases hab with h | h
    · have ha : a = ⟨(b.val + 1) % 7, Nat.mod_lt _ (by omega)⟩ := by
        have h1 : a = 1 + b := eq_add_of_sub_eq h
        apply Fin.ext; rw [h1, Fin.val_add, Fin.val_one']; simp [Nat.add_comm]
      rw [ha]; exact (hxadj b).symm
    · have hb : b = ⟨(a.val + 1) % 7, Nat.mod_lt _ (by omega)⟩ := by
        have h1 : b = 1 + a := eq_add_of_sub_eq h
        apply Fin.ext; rw [h1, Fin.val_add, Fin.val_one']; simp [Nat.add_comm]
      rw [hb]; exact hxadj a
  let i1 : Fin 12 := ⟨(i0.val + 6) % 12, by omega⟩
  have hchord1 : (G.induce (S' : Set (Fin 33))).Adj (g i1) (g ⟨(i1.val + 6) % 12, by omega⟩) := by
    have heq : (⟨(i1.val + 6) % 12, by omega⟩ : Fin 12) = i0 := by
      apply Fin.ext; dsimp [i1]
      rw [Nat.mod_add_mod, show i0.val + 6 + 6 = i0.val + 12 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt i0.isLt]
    rw [heq]; exact hchord.symm
  obtain ⟨c1, hc1⟩ := hmakeC7 i0 hchord
  obtain ⟨c2, hc2⟩ := hmakeC7 i1 hchord1
  have hb1 : ∑ t : Fin 7, (Finset.univ.filter (fun b : Fin 11 => G.Adj (c1 t) (f b))).card ≤ 7 := by
    apply hC7 c1
    · rw [Set.disjoint_left]; rintro _ ⟨t, rfl⟩ hf; rw [hc1 t] at hf; exact hSnotO _ (g _).2 hf
    · intro t; rw [hc1 t]; exact hdeg4 _ (g _).2
  have hb2 : ∑ t : Fin 7, (Finset.univ.filter (fun b : Fin 11 => G.Adj (c2 t) (f b))).card ≤ 7 := by
    apply hC7 c2
    · rw [Set.disjoint_left]; rintro _ ⟨t, rfl⟩ hf; rw [hc2 t] at hf; exact hSnotO _ (g _).2 hf
    · intro t; rw [hc2 t]; exact hdeg4 _ (g _).2
  let degO : Fin 12 → ℕ := fun a => (Finset.univ.filter (fun b : Fin 11 => G.Adj (g a).1 (f b))).card
  have hsum12 : ∑ a : Fin 12, degO a =
      (∑ t : Fin 6, degO ⟨(i0.val + t.val) % 12, Nat.mod_lt _ (by omega)⟩) +
      (∑ t : Fin 6, degO ⟨(i1.val + t.val) % 12, Nat.mod_lt _ (by omega)⟩) := by
    let shift : Fin 12 → Fin 12 := fun k => ⟨(i0.val + k.val) % 12, Nat.mod_lt _ (by omega)⟩
    have hbij : ∑ a : Fin 12, degO a = ∑ k : Fin 12, degO (shift k) := by
      symm; refine Finset.sum_bij (fun k _ => shift k) (fun _ _ => Finset.mem_univ _)
        (fun a _ b _ h => Fin.ext (mod_add_cancel i0.isLt a.isLt b.isLt (congrArg Fin.val h)))
        (fun y _ => ⟨⟨(y.val + 12 - i0.val) % 12, Nat.mod_lt _ (by omega)⟩, Finset.mem_univ _, by
          apply Fin.ext; dsimp [shift]
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show i0.val + (y.val + 12 - i0.val) = y.val + 12 by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt y.isLt]⟩)
        (fun _ _ => rfl)
    rw [hbij, ← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin 12)) (fun k : Fin 12 => k.val < 6)]
    apply congrArg₂ (· + ·)
    · refine Finset.sum_bij (fun k hk => (⟨k.val, (Finset.mem_filter.mp hk).2⟩ : Fin 6))
        (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
        (fun t _ => ⟨⟨t.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, t.isLt⟩, Fin.ext rfl⟩)
        (fun _ _ => rfl)
    · refine Finset.sum_bij (fun k hk => (⟨k.val - 6, by have := (Finset.mem_filter.mp hk).2; omega⟩ : Fin 6))
        (fun _ _ => Finset.mem_univ _)
        (fun a ha b hb h => by
          have ha' := (Finset.mem_filter.mp ha).2; have hb' := (Finset.mem_filter.mp hb).2
          have hv := Fin.mk.inj h; exact Fin.ext (by omega))
        (fun t _ => ⟨⟨t.val + 6, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
          Fin.ext (by dsimp; omega)⟩)
        (fun k hk => by
          have hk' := (Finset.mem_filter.mp hk).2
          congr 1; apply Fin.ext; dsimp [shift, i1]; rw [Nat.mod_add_mod]; congr 1; omega)
  have hle1 : ∑ t : Fin 6, degO ⟨(i0.val + t.val) % 12, Nat.mod_lt _ (by omega)⟩ ≤ 7 := by
    have hcast : ∑ t : Fin 6, degO ⟨(i0.val + t.val) % 12, Nat.mod_lt _ (by omega)⟩ =
        ∑ t : Fin 6, (Finset.univ.filter (fun b : Fin 11 => G.Adj (c1 t.castSucc) (f b))).card :=
      Finset.sum_congr rfl (fun t _ => by dsimp [degO]; rw [hc1 t.castSucc]; rfl)
    rw [hcast]
    exact le_trans (by
      have hsc := Fin.sum_univ_castSucc (n := 6) (f := fun t : Fin 7 => (Finset.univ.filter (fun b : Fin 11 => G.Adj (c1 t) (f b))).card)
      change ∑ t : Fin 7, _ = _ at hsc; rw [hsc]; exact Nat.le_add_right _ _) hb1
  have hle2 : ∑ t : Fin 6, degO ⟨(i1.val + t.val) % 12, Nat.mod_lt _ (by omega)⟩ ≤ 7 := by
    have hcast : ∑ t : Fin 6, degO ⟨(i1.val + t.val) % 12, Nat.mod_lt _ (by omega)⟩ =
        ∑ t : Fin 6, (Finset.univ.filter (fun b : Fin 11 => G.Adj (c2 t.castSucc) (f b))).card :=
      Finset.sum_congr rfl (fun t _ => by dsimp [degO]; rw [hc2 t.castSucc]; rfl)
    rw [hcast]
    exact le_trans (by
      have hsc := Fin.sum_univ_castSucc (n := 6) (f := fun t : Fin 7 => (Finset.univ.filter (fun b : Fin 11 => G.Adj (c2 t) (f b))).card)
      change ∑ t : Fin 7, _ = _ at hsc; rw [hsc]; exact Nat.le_add_right _ _) hb2
  change ∑ a : Fin 12, degO a ≤ 14; omega

private lemma mono_copy_exists {V : Type*} {G : SimpleGraph V} {A B : Set V} {c : ℕ}
    (hAB : A ⊆ B) (g : Copy (cycleGraph c) (G.induce A)) :
    ∃ g' : Copy (cycleGraph c) (G.induce B), ∀ a, (g' a).1 = (g a).1 := by
  refine ⟨⟨⟨fun a => ⟨(g a).1, hAB (g a).2⟩, fun {_ _} hab => g.toHom.map_rel hab⟩, ?_⟩, fun _ => rfl⟩
  intro a b h
  have hv : (g a).1 = (g b).1 := congrArg (fun x : B => x.1) h
  exact g.injective (Subtype.ext hv)

private lemma arith_opt1_k0 :
    ∀ m : ℕ, 14 ≤ m → m ≤ 22 →
      38 + 2 * ((match m with | 14 => 95 | 15 => 100 | 16 => 111 | 17 => 121 | 18 => 130 | 19 => 138 | 20 => 145 | 21 => 151 | 22 => 156 | _ => 200) +
        (if 23 - m ≤ 8 then (23 - m) * (22 - m) / 2 else 29) + 4 * (22 - m)) ≤ 350 := by
  intro m h1 h2; interval_cases m <;> decide

private lemma arith_opt1_kpos :
    ∀ k m : ℕ, 1 ≤ k → k ≤ 5 → 14 ≤ m → m ≤ 22 - k →
      22 + 10 * k + 2 * ((match m with | 14 => 103 | 15 => 114 | 16 => 124 | 17 => 133 | 18 => 141 | 19 => 148 | 20 => 154 | 21 => 159 | _ => 200) +
        (if 23 - k - m ≤ 8 then (23 - k - m) * (22 - k - m) / 2 else 29) + 4 * (22 - k - m)) ≤ 350 := by
  intro k m hk1 hk5 hm1 hm2; interval_cases k <;> interval_cases m <;> decide

private lemma arith_kge6 :
    ∀ k : ℕ, 6 ≤ k → k ≤ 13 →
      22 + 10 * k + 2 * ((if 14 ≤ 22 - k then (22 - k) * (22 - k) / 4 else 43) + 4 * (22 - k)) ≤ 350 := by
  intro k h1 h2; interval_cases k <;> decide

end Helpers

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4 G hno9 hAlpha f hNoOdd
  obtain ⟨hIntra38, hDeg5, hD5prop, hCrossSmall, hCross14⟩ := h4 G hno9 f
  let O1 : Finset (Fin 33) := Finset.univ.image (fun i : Fin 11 => f i)
  let R : Finset (Fin 33) := Finset.univ \ O1
  let D5 : Finset (Fin 33) := R.filter (fun v => (Finset.univ.filter (fun i : Fin 11 => G.Adj v (f i))).card = 5)
  let S' : Finset (Fin 33) := R \ D5
  have hfinj : Function.Injective (fun i : Fin 11 => f i) := fun _ _ h => f.injective h
  have hO1_card : O1.card = 11 := by
    dsimp only [O1]; rw [Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_fin]
  have hmem_O1 : ∀ v : Fin 33, v ∈ O1 ↔ v ∈ Set.range f := by
    intro v; dsimp only [O1]; simp only [Finset.mem_image, Finset.mem_univ, true_and, Set.mem_range]
  have hD5_sub_R : D5 ⊆ R := Finset.filter_subset _ _
  have hdisj_OD : Disjoint O1 D5 :=
    Disjoint.mono_right hD5_sub_R Finset.disjoint_sdiff
  have hdisj_OS : Disjoint O1 S' :=
    Disjoint.mono_right Finset.sdiff_subset Finset.disjoint_sdiff
  have hdisj_DS : Disjoint D5 S' := Finset.disjoint_sdiff
  have hcov : O1 ∪ D5 ∪ S' = Finset.univ := by
    rw [Finset.union_assoc, Finset.union_sdiff_of_subset hD5_sub_R]
    exact Finset.union_sdiff_of_subset (Finset.subset_univ O1)
  have hD5_spec : ∀ v ∈ D5, v ∉ Set.range f ∧ (Finset.univ.filter (fun i : Fin 11 => G.Adj v (f i))).card = 5 := by
    intro v hv
    have hvR := (Finset.mem_filter.mp hv).1
    have hv5 := (Finset.mem_filter.mp hv).2
    exact ⟨fun h => (Finset.mem_sdiff.mp hvR).2 ((hmem_O1 v).mpr h), hv5⟩
  have hS'_spec : ∀ v ∈ S', v ∉ Set.range f ∧ (Finset.univ.filter (fun i : Fin 11 => G.Adj v (f i))).card ≤ 4 := by
    intro v hv
    have hvR := (Finset.mem_sdiff.mp hv).1
    have hvnD := (Finset.mem_sdiff.mp hv).2
    have hnotO : v ∉ Set.range f := fun h => (Finset.mem_sdiff.mp hvR).2 ((hmem_O1 v).mpr h)
    have hle5 := hDeg5 v hnotO
    have hne5 : (Finset.univ.filter (fun i : Fin 11 => G.Adj v (f i))).card ≠ 5 :=
      fun h5 => hvnD (Finset.mem_filter.mpr ⟨hvR, h5⟩)
    exact ⟨hnotO, by omega⟩
  have hD5_ind : ∀ u ∈ D5, ∀ v ∈ D5, ¬ G.Adj u v := by
    intro u hu v hv huv
    have hu' := hD5_spec u hu; have hv' := hD5_spec v hv
    have hle2 := (hD5prop v hv'.1 hv'.2).2.2.1 u hu'.1 huv.symm
    omega
  have hD5_le13 : D5.card ≤ 13 := hAlpha D5 hD5_ind
  have hcard_sum : D5.card + S'.card = 22 := by
    have htot : (O1 ∪ D5 ∪ S').card = 33 := by rw [hcov]; simp
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisj_OS, hdisj_DS⟩),
        Finset.card_union_of_disjoint hdisj_OD, hO1_card] at htot
    omega
  have hS'_ge9 : 9 ≤ S'.card := by omega
  have hS'_le22 : S'.card ≤ 22 := by omega
  have hD5_1 : ∀ w ∈ S', (D5.filter (G.Adj w)).card ≤ 1 := by
    intro w hw
    by_contra hgt
    have hge2 : 1 < (D5.filter (G.Adj w)).card := by omega
    obtain ⟨v, hv, u, hu, hvu⟩ := Finset.one_lt_card.mp hge2
    have hvD := (Finset.mem_filter.mp hv).1; have hvw := (Finset.mem_filter.mp hv).2
    have huD := (Finset.mem_filter.mp hu).1; have huw := (Finset.mem_filter.mp hu).2
    have hv' := hD5_spec v hvD; have hu' := hD5_spec u huD; have hw' := hS'_spec w hw
    exact (hD5prop v hv'.1 hv'.2).2.2.2 u w hvu.symm hu'.1 hw'.1 hvw.symm huw hu'.2
  have hD5_2 : ∀ w ∈ S', (D5.filter (G.Adj w)).card = 1 →
      (Finset.univ.filter (fun i : Fin 11 => G.Adj w (f i))).card ≤ 2 := by
    intro w hw h1
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < (D5.filter (G.Adj w)).card)
    have hvD := (Finset.mem_filter.mp hv).1; have hvw := (Finset.mem_filter.mp hv).2
    have hv' := hD5_spec v hvD; have hw' := hS'_spec w hw
    exact (hD5prop v hv'.1 hv'.2).2.2.1 w hw'.1 hvw.symm
  have hdeg_sum4 : ∀ w ∈ S',
      (Finset.univ.filter (fun i : Fin 11 => G.Adj w (f i))).card + (D5.filter (G.Adj w)).card ≤ 4 := by
    intro w hw
    have h1 := hD5_1 w hw
    by_cases heq1 : (D5.filter (G.Adj w)).card = 1
    · have h2 := hD5_2 w hw heq1; omega
    · have h4 := (hS'_spec w hw).2; omega
  have hcr4_all : ∑ w ∈ S', ((Finset.univ.filter (fun i : Fin 11 => G.Adj w (f i))).card + (D5.filter (G.Adj w)).card) ≤ 4 * S'.card := by
    calc _ ≤ ∑ _w ∈ S', 4 := Finset.sum_le_sum hdeg_sum4
      _ = 4 * S'.card := by simp [Nat.mul_comm]
  have hdecomp := deg_sum_decomp_3way G f O1 D5 S' rfl hD5_ind (fun v hv => (hD5_spec v hv).2)
    hdisj_OD hdisj_OS hdisj_DS hcov
  have hnoOddS' : ∀ c : ℕ, 9 ≤ c → Odd c → ¬ (cycleGraph c ⊑ G.induce (S' : Set (Fin 33))) := by
    intro c hc9 hcOdd ⟨g⟩
    by_cases hc11 : 11 ≤ c
    · obtain ⟨g', _⟩ := mono_copy_exists (fun v hv => (hS'_spec v hv).1) g
      exact hNoOdd c hc11 hcOdd ⟨g'⟩
    · have hc9eq : c = 9 := by rcases hcOdd with ⟨m, hm⟩; omega
      subst hc9eq
      exact hno9 ⟨⟨⟨fun a => (g a).1, fun {_ _} hab => g.toHom.map_rel hab⟩,
        fun _ _ h => g.injective (Subtype.ext h)⟩⟩
  have hno9S' : ¬ (cycleGraph 9 ⊑ G.induce (S' : Set (Fin 33))) := hnoOddS' 9 (by omega) ⟨4, by omega⟩
  have hno11S' : ¬ (cycleGraph 11 ⊑ G.induce (S' : Set (Fin 33))) := hnoOddS' 11 (by omega) ⟨5, by omega⟩
  have hNonbip13 : ∀ B ⊆ S',
      (3 ≤ B.card ∧ ∀ v : (B : Set (Fin 33)), ((G.induce ↑B).induce {u | u ≠ v}).Connected) →
      ¬ (G.induce ↑B).IsBipartite → ∀ c, 13 ≤ c → ¬ (cycleGraph c ⊑ G.induce ↑B) := by
    intro B hBS hB2c hBnb c hc13 ⟨gc⟩
    have hnoOddB : ∀ L0, 9 ≤ L0 → Odd L0 → ¬ (cycleGraph L0 ⊑ G.induce (B : Set (Fin 33))) :=
      fun L0 h9 hodd ⟨g⟩ => by
        obtain ⟨g', _⟩ := mono_copy_exists (fun v hv => hBS hv) g
        exact hnoOddS' L0 h9 hodd ⟨g'⟩
    rcases Nat.even_or_odd c with ⟨r, hr⟩ | hodd
    · have hc2r : c = 2 * r := by omega
      subst hc2r
      exact (h3 G B hB2c hBnb hnoOddB).1 r (by omega) ⟨gc⟩
    · exact hnoOddB c (by omega) hodd ⟨gc⟩
  obtain ⟨hBoll, hStruct⟩ := h2 G S' hS'_ge9 hS'_le22 hno9S' hno11S' hNonbip13
  have hIntra_d5 : D5 ≠ ∅ → ∑ i : Fin 11, (Finset.univ.filter (fun j : Fin 11 => G.Adj (f i) (f j))).card ≤ 22 := by
    intro hne
    obtain ⟨v0, hv0⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    exact (hD5prop v0 (hD5_spec v0 hv0).1 (hD5_spec v0 hv0).2).2.1
  -- Case 1: k = |D5| >= 6 closed immediately by Bollobas bound!
  by_cases hk6 : 6 ≤ D5.card
  · have hD5ne : D5 ≠ ∅ := Finset.nonempty_iff_ne_empty.mp (Finset.card_pos.mp (by omega))
    have hI22 := hIntra_d5 hD5ne
    have hnum := arith_kge6 D5.card hk6 hD5_le13
    have hSe : S'.card = 22 - D5.card := by omega
    rw [hSe] at hBoll hcr4_all
    omega
  -- Case 2: k <= 5, dispatch 4-way structure from H2!
  · have hCrossEven : ∀ K : ℕ, 8 ≤ K → Even K →
        ∀ g : Copy (cycleGraph K) G, Disjoint (Set.range g) (Set.range f) →
        (∀ a : Fin K, (Finset.univ.filter (fun i : Fin 11 => G.Adj (g a) (f i))).card ≤ 4) →
        ∑ a : Fin K, (Finset.univ.filter (fun i : Fin 11 => G.Adj (g a) (f i))).card ≤ 4 * K - 16 := by
      intro K hK8 ⟨r, hr⟩ g hdisj h4g
      by_cases hK14 : 14 ≤ K
      · have h := hCross14 K hK14 g hdisj h4g; omega
      · have hcases : K = 8 ∨ K = 10 ∨ K = 12 := by omega
        rcases hcases with rfl | rfl | rfl
        · have h := hCrossSmall 8 16 (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))) g hdisj h4g; omega
        · have h := hCrossSmall 10 20 (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))) g hdisj h4g; omega
        · have h := hCrossSmall 12 31 (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))) g hdisj h4g; omega
    have hlift_disj : ∀ {K : ℕ} (g : Copy (cycleGraph K) (G.induce (S' : Set (Fin 33)))),
        ∃ g' : Copy (cycleGraph K) G, (∀ a, g' a = (g a).1) ∧ Disjoint (Set.range g') (Set.range f) ∧
          (∀ a, (Finset.univ.filter (fun i : Fin 11 => G.Adj (g' a) (f i))).card ≤ 4) := by
      intro K g
      refine ⟨⟨⟨fun a => (g a).1, fun {_ _} hab => g.toHom.map_rel hab⟩,
        fun _ _ h => g.injective (Subtype.ext h)⟩, fun _ => rfl, ?_, fun a => (hS'_spec (g a).1 (g a).2).2⟩
      rw [Set.disjoint_left]; rintro _ ⟨a, rfl⟩ hf; exact (hS'_spec (g a).1 (g a).2).1 hf
    rcases hStruct with
      ⟨B0, hB0S, hB014, hB02c, hB0bip, hSeB0⟩ |
      ⟨⟨B, hBS, hB2c, hBnb, ⟨g12⟩⟩, hSe12⟩ |
      ⟨⟨B, hBS, hB2c, hBnb, hC10B⟩, hSe10⟩ |
      ⟨hSe4, hOpt4⟩
    -- Option 1: Bipartite 2-connected block B0 of size >= 14
    · have hB0leS : B0.card ≤ S'.card := Finset.card_le_card hB0S
      have hB0max : B0.card ≤ (if D5 = ∅ then 22 else 21) := by
        split_ifs with h0
        · omega
        · have hpos : 0 < D5.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr h0)
          omega
      have hB0_bound := h1 G hno9 hAlpha f D5 B0 hD5_spec
        (fun v hv => hS'_spec v (hB0S hv))
        (fun w hw => hD5_1 w (hB0S hw))
        (fun w hw => hD5_2 w (hB0S hw))
        hCrossEven hB014 hB0max hB02c hB0bip
      have hcr_split : ∑ w ∈ S', ((Finset.univ.filter (fun i : Fin 11 => G.Adj w (f i))).card + (D5.filter (G.Adj w)).card) ≤
          (∑ w ∈ B0, ((Finset.univ.filter (fun i : Fin 11 => G.Adj w (f i))).card + (D5.filter (G.Adj w)).card)) +
          4 * (S'.card - B0.card) := by
        have hsp := Finset.sum_sdiff hB0S (f := fun w =>
          (Finset.univ.filter (fun i : Fin 11 => G.Adj w (f i))).card + (D5.filter (G.Adj w)).card)
        have hrest : ∑ w ∈ S' \ B0, ((Finset.univ.filter (fun i : Fin 11 => G.Adj w (f i))).card + (D5.filter (G.Adj w)).card) ≤
            4 * (S'.card - B0.card) := by
          calc _ ≤ ∑ _w ∈ S' \ B0, 4 := Finset.sum_le_sum (fun w hw => hdeg_sum4 w (Finset.mem_sdiff.mp hw).1)
            _ = 4 * (S' \ B0).card := by simp [Nat.mul_comm]
            _ = 4 * (S'.card - B0.card) := by rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hB0S]
        omega
      by_cases hD5e : D5 = ∅
      · rw [if_pos hD5e] at hB0_bound
        have hk0 : D5.card = 0 := by rw [hD5e]; rfl
        have hS22 : S'.card = 22 := by omega
        have hnum := arith_opt1_k0 B0.card hB014 (by omega)
        rw [hS22, show 22 + 1 = 23 from rfl] at hSeB0
        rw [hS22] at hcr_split
        omega
      · rw [if_neg hD5e] at hB0_bound
        have hI22 := hIntra_d5 hD5e
        have hk1 : 1 ≤ D5.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hD5e)
        have hS_eq : S'.card = 22 - D5.card := by omega
        have hnum := arith_opt1_kpos D5.card B0.card hk1 (by omega) hB014 (by omega)
        rw [hS_eq] at hSeB0 hcr_split
        have heq1 : 22 - D5.card + 1 - B0.card = 23 - D5.card - B0.card := by omega
        rw [heq1] at hSeB0
        omega
    -- Option 2: Non-bipartite 2-connected block B containing C_12, e(S') <= 5*n' - 12
    · have hnoOddB : ∀ L0, 9 ≤ L0 → Odd L0 → ¬ (cycleGraph L0 ⊑ G.induce (B : Set (Fin 33))) :=
        fun L0 h9 hodd ⟨g⟩ => by
          obtain ⟨g', _⟩ := mono_copy_exists (fun v hv => hBS hv) g
          exact hnoOddS' L0 h9 hodd ⟨g'⟩
      obtain ⟨i0, hchord⟩ := (h3 G B hB2c hBnb hnoOddB).2.2 g12
      obtain ⟨g12S, hg12eq⟩ := mono_copy_exists (fun v hv => hBS hv) g12
      have hchordS : (G.induce (S' : Set (Fin 33))).Adj (g12S i0) (g12S ⟨(i0.val + 6) % 12, by omega⟩) := by
        show G.Adj (g12S i0).1 (g12S ⟨(i0.val + 6) % 12, by omega⟩).1
        rw [hg12eq, hg12eq]; exact hchord
      have hcr12 := cross_C12_chord_le_14 G f S' (fun v hv => (hS'_spec v hv).1) (fun v hv => (hS'_spec v hv).2)
        (hCrossSmall 7 7 (Or.inr (Or.inl ⟨rfl, rfl⟩))) g12S i0 hchordS
      have hsave := cross_saving_of_cycle G f D5 S' hdeg_sum4 hD5_1 g12S hcr12
      by_cases hD5e : D5 = ∅
      · rw [if_pos hD5e] at hsave; have hk0 : D5.card = 0 := by rw [hD5e]; rfl
        omega
      · rw [if_neg hD5e] at hsave; have hI22 := hIntra_d5 hD5e
        have hk1 : 1 ≤ D5.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hD5e)
        omega
    -- Option 3: Non-bipartite 2-connected block B containing C_10 -> C_7, e(S') <= 4*n'
    · have hnoOddB : ∀ L0, 9 ≤ L0 → Odd L0 → ¬ (cycleGraph L0 ⊑ G.induce (B : Set (Fin 33))) :=
        fun L0 h9 hodd ⟨g⟩ => by
          obtain ⟨g', _⟩ := mono_copy_exists (fun v hv => hBS hv) g
          exact hnoOddS' L0 h9 hodd ⟨g'⟩
      obtain ⟨g7B⟩ := (h3 G B hB2c hBnb hnoOddB).2.1 hC10B
      obtain ⟨g7S, _⟩ := mono_copy_exists (fun v hv => hBS hv) g7B
      obtain ⟨g7', hg7eq, hg7disj, hg7deg⟩ := hlift_disj g7S
      have hcr7 := hCrossSmall 7 7 (Or.inr (Or.inl ⟨rfl, rfl⟩)) g7' hg7disj hg7deg
      have hcr7' : ∑ a : Fin 7, (Finset.univ.filter (fun i : Fin 11 => G.Adj (g7S a).1 (f i))).card ≤ 7 := by
        simpa only [← hg7eq] using hcr7
      have hsave := cross_saving_of_cycle G f D5 S' hdeg_sum4 hD5_1 g7S hcr7'
      by_cases hD5e : D5 = ∅
      · rw [if_pos hD5e] at hsave; have hk0 : D5.card = 0 := by rw [hD5e]; rfl
        omega
      · rw [if_neg hD5e] at hsave; have hI22 := hIntra_d5 hD5e
        have hk1 : 1 ≤ D5.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hD5e)
        omega
    -- Option 4: e(S') <= 4*n' - 4 and one of C_12 / C_10 / C_8 / C_7 / (C_6 & 3*n') / (5*n'/2)
    · rcases hOpt4 with h12 | h10 | h8 | h7 | ⟨h6, hSe3⟩ | hSe52
      · obtain ⟨g⟩ := h12
        obtain ⟨g', hgeq, hgdisj, hgdeg⟩ := hlift_disj g
        have hcr := hCrossSmall 12 31 (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))) g' hgdisj hgdeg
        have hsave := cross_saving_of_cycle G f D5 S' hdeg_sum4 hD5_1 g (by simpa only [← hgeq] using hcr)
        by_cases hD5e : D5 = ∅
        · rw [if_pos hD5e] at hsave; have hk0 : D5.card = 0 := by rw [hD5e]; rfl
          omega
        · rw [if_neg hD5e] at hsave; have hI22 := hIntra_d5 hD5e
          have hk1 : 1 ≤ D5.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hD5e)
          omega
      · obtain ⟨g⟩ := h10
        obtain ⟨g', hgeq, hgdisj, hgdeg⟩ := hlift_disj g
        have hcr := hCrossSmall 10 20 (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))) g' hgdisj hgdeg
        have hsave := cross_saving_of_cycle G f D5 S' hdeg_sum4 hD5_1 g (by simpa only [← hgeq] using hcr)
        by_cases hD5e : D5 = ∅
        · rw [if_pos hD5e] at hsave; have hk0 : D5.card = 0 := by rw [hD5e]; rfl
          omega
        · rw [if_neg hD5e] at hsave; have hI22 := hIntra_d5 hD5e; omega
      · obtain ⟨g⟩ := h8
        obtain ⟨g', hgeq, hgdisj, hgdeg⟩ := hlift_disj g
        have hcr := hCrossSmall 8 16 (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))) g' hgdisj hgdeg
        have hsave := cross_saving_of_cycle G f D5 S' hdeg_sum4 hD5_1 g (by simpa only [← hgeq] using hcr)
        by_cases hD5e : D5 = ∅
        · rw [if_pos hD5e] at hsave; have hk0 : D5.card = 0 := by rw [hD5e]; rfl
          omega
        · rw [if_neg hD5e] at hsave; have hI22 := hIntra_d5 hD5e; omega
      · obtain ⟨g⟩ := h7
        obtain ⟨g', hgeq, hgdisj, hgdeg⟩ := hlift_disj g
        have hcr := hCrossSmall 7 7 (Or.inr (Or.inl ⟨rfl, rfl⟩)) g' hgdisj hgdeg
        have hsave := cross_saving_of_cycle G f D5 S' hdeg_sum4 hD5_1 g (by simpa only [← hgeq] using hcr)
        by_cases hD5e : D5 = ∅
        · rw [if_pos hD5e] at hsave; have hk0 : D5.card = 0 := by rw [hD5e]; rfl
          omega
        · rw [if_neg hD5e] at hsave; have hI22 := hIntra_d5 hD5e; omega
      · obtain ⟨g⟩ := h6
        obtain ⟨g', hgeq, hgdisj, hgdeg⟩ := hlift_disj g
        have hcr := hCrossSmall 6 15 (Or.inl ⟨rfl, rfl⟩) g' hgdisj hgdeg
        have hsave := cross_saving_of_cycle G f D5 S' hdeg_sum4 hD5_1 g (by simpa only [← hgeq] using hcr)
        by_cases hD5e : D5 = ∅
        · rw [if_pos hD5e] at hsave; have hk0 : D5.card = 0 := by rw [hD5e]; rfl
          omega
        · rw [if_neg hD5e] at hsave; have hI22 := hIntra_d5 hD5e; omega
      · by_cases hD5e : D5 = ∅
        · have hk0 : D5.card = 0 := by rw [hD5e]; rfl
          omega
        · have hI22 := hIntra_d5 hD5e; omega

end OMA.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1
