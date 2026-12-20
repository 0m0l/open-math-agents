import OMAStatements.S_mo_159968
import Mathlib

open OMA.S_mo_159968

def OMA.Pq : Fin 5 → ℚ × ℚ :=
  ![(-119/169, -120/169), (1519/1681, 720/1681), (-161/289, 240/289), (-1519/1681, 720/1681), (161/289, -240/289)]

noncomputable def OMA.P (i : Fin 5) : Point := (((OMA.Pq i).1 : ℝ), ((OMA.Pq i).2 : ℝ))

def OMA.Q : Fin 5 → Fin 5 → ℚ :=
  ![![0, 1050/533, 342/221, 616/533, 280/221],
    ![1050/533, 0, 1056/697, 3038/1681, 910/697],
    ![342/221, 1056/697, 0, 370/697, 2],
    ![616/533, 3038/1681, 370/697, 0, 1344/697],
    ![280/221, 910/697, 2, 1344/697, 0]]

def OMA.T : Fin 5 → Family 5 :=
  ![(insert ({2, 3} ∪ {0}) (insert ({4} ∪ {0, 2, 3}) (insert ({1} ∪ {0, 2, 3, 4}) ∅)) : Family 5),
    (insert ({0} ∪ {4}) (insert ({2, 3} ∪ {1}) (insert ({0, 4} ∪ {1, 2, 3}) ∅)) : Family 5),
    (insert ({0} ∪ {4}) (insert ({1} ∪ {0, 4}) (insert ({2, 3} ∪ {0, 1, 4}) ∅)) : Family 5),
    (insert ({0} ∪ {4}) (insert ({2, 3} ∪ {0, 4}) (insert ({1} ∪ {0, 2, 3, 4}) ∅)) : Family 5),
    (insert ({2, 3} ∪ {0}) (insert ({1} ∪ {4}) (insert ({0, 2, 3} ∪ {1, 4}) ∅)) : Family 5)]

def OMA.mq (A B : Cluster 5) : ℚ := (∑ i ∈ A, ∑ j ∈ B, OMA.Q i j) / ((A.card : ℚ) * B.card)

def OMA.cq (A : Cluster 5) : ℚ × ℚ :=
  ((∑ i ∈ A, (OMA.Pq i).1) / A.card, (∑ i ∈ A, (OMA.Pq i).2) / A.card)

theorem OMA.e_val (i j : Fin 5) : euclid (OMA.P i) (OMA.P j) = OMA.Q i j := by
  have h : ∀ i j : Fin 5, ((OMA.Pq i).1 - (OMA.Pq j).1) ^ 2 + ((OMA.Pq i).2 - (OMA.Pq j).2) ^ 2 = OMA.Q i j ^ 2 ∧
      0 ≤ OMA.Q i j := by decide +kernel
  obtain ⟨h1, h2⟩ := h i j
  unfold euclid
  rw [← Real.sqrt_sq (show (0 : ℝ) ≤ OMA.Q i j by exact_mod_cast h2)]
  congr 1
  simp only [OMA.P]
  exact_mod_cast h1

theorem OMA.single_lt (A B C D : Cluster 5)
    (h : ∃ i ∈ A, ∃ j ∈ B, ∀ k ∈ C, ∀ l ∈ D, OMA.Q i j < OMA.Q k l) (hC : C.Nonempty) (hD : D.Nonempty) :
    link 0 OMA.P A B < link 0 OMA.P C D := by
  obtain ⟨i, hi, j, hj, h⟩ := h
  have hAB : (distances OMA.P A B).Nonempty :=
    ⟨_, Finset.mem_image_of_mem _ (Finset.mk_mem_product hi hj)⟩
  obtain ⟨k, hk⟩ := hC
  obtain ⟨l, hl⟩ := hD
  have hCD : (distances OMA.P C D).Nonempty :=
    ⟨_, Finset.mem_image_of_mem _ (Finset.mk_mem_product hk hl)⟩
  simp only [link, Matrix.cons_val, dif_pos hAB, dif_pos hCD]
  calc (distances OMA.P A B).min' hAB ≤ euclid (OMA.P i) (OMA.P j) :=
        Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mk_mem_product hi hj))
    _ < (distances OMA.P C D).min' hCD := by
        rw [Finset.lt_min'_iff]
        intro y hy
        obtain ⟨⟨k', l'⟩, hkl, rfl⟩ := Finset.mem_image.mp hy
        have hkl' : (k', l') ∈ C ×ˢ D := hkl
        rw [Finset.mem_product] at hkl'
        rw [OMA.e_val, OMA.e_val]
        exact_mod_cast h k' hkl'.1 l' hkl'.2

theorem OMA.complete_lt (A B C D : Cluster 5)
    (h : ∃ k ∈ C, ∃ l ∈ D, ∀ i ∈ A, ∀ j ∈ B, OMA.Q i j < OMA.Q k l) (hA : A.Nonempty) (hB : B.Nonempty) :
    link 1 OMA.P A B < link 1 OMA.P C D := by
  obtain ⟨k, hk, l, hl, h⟩ := h
  obtain ⟨i, hi⟩ := hA
  obtain ⟨j, hj⟩ := hB
  have hAB : (distances OMA.P A B).Nonempty :=
    ⟨_, Finset.mem_image_of_mem _ (Finset.mk_mem_product hi hj)⟩
  have hCD : (distances OMA.P C D).Nonempty :=
    ⟨_, Finset.mem_image_of_mem _ (Finset.mk_mem_product hk hl)⟩
  simp only [link, Matrix.cons_val, dif_pos hAB, dif_pos hCD]
  calc (distances OMA.P A B).max' hAB < euclid (OMA.P k) (OMA.P l) := by
        rw [Finset.max'_lt_iff]
        intro y hy
        obtain ⟨⟨i', j'⟩, hij, rfl⟩ := Finset.mem_image.mp hy
        have hij' : (i', j') ∈ A ×ˢ B := hij
        rw [Finset.mem_product] at hij'
        rw [OMA.e_val, OMA.e_val]
        exact_mod_cast h i' hij'.1 j' hij'.2
    _ ≤ (distances OMA.P C D).max' hCD :=
        Finset.le_max' (distances OMA.P C D) _ (Finset.mem_image_of_mem _ (Finset.mk_mem_product hk hl))

theorem OMA.mean_eq (A B : Cluster 5) : meanDist OMA.P A B = OMA.mq A B := by
  simp only [meanDist, OMA.e_val, OMA.mq]
  push_cast
  rfl

theorem OMA.mean_lt (A B C D : Cluster 5) (h : OMA.mq A B < OMA.mq C D) :
    link 2 OMA.P A B < link 2 OMA.P C D := by
  simp only [link, Matrix.cons_val, OMA.mean_eq]
  exact_mod_cast h

theorem OMA.me_lt (A B C D : Cluster 5)
    (h : 2 * OMA.mq A B - OMA.mq A A - OMA.mq B B < 2 * OMA.mq C D - OMA.mq C C - OMA.mq D D) :
    link 4 OMA.P A B < link 4 OMA.P C D := by
  simp only [link, Matrix.cons_val, OMA.mean_eq]
  exact_mod_cast h

theorem OMA.cent_lt (A B C D : Cluster 5)
    (h : ((OMA.cq A).1 - (OMA.cq B).1) ^ 2 + ((OMA.cq A).2 - (OMA.cq B).2) ^ 2 <
      ((OMA.cq C).1 - (OMA.cq D).1) ^ 2 + ((OMA.cq C).2 - (OMA.cq D).2) ^ 2) :
    link 3 OMA.P A B < link 3 OMA.P C D := by
  have e : ∀ A : Cluster 5, center OMA.P A = (((OMA.cq A).1 : ℝ), ((OMA.cq A).2 : ℝ)) := by
    intro A
    simp only [center, OMA.cq, OMA.P]
    push_cast
    rfl
  simp only [link, Matrix.cons_val, e]
  unfold euclid
  exact Real.sqrt_lt_sqrt (by positivity) (by dsimp only; exact_mod_cast h)

def OMA.allTrees {n : ℕ} : ℕ → Family n → Finset (Family n)
  | 0, _ => {∅}
  | k + 1, active => if active.card ≤ 1 then {∅} else
      ((active ×ˢ active).filter (fun AB => AB.1 ≠ AB.2)).biUnion
        (fun AB => (OMA.allTrees k (merge active AB.1 AB.2)).image (insert (AB.1 ∪ AB.2)))

theorem OMA.merge_card {n : ℕ} {active : Family n} {A B : Cluster n} (hA : A ∈ active) (hB : B ∈ active)
    (hAB : A ≠ B) : (merge active A B).card + 1 ≤ active.card := by
  unfold merge
  have h1 : (active.erase A).card + 1 = active.card := Finset.card_erase_add_one hA
  have hB' : B ∈ active.erase A := Finset.mem_erase.mpr ⟨fun h => hAB h.symm, hB⟩
  have h2 : ((active.erase A).erase B).card + 1 = (active.erase A).card := Finset.card_erase_add_one hB'
  have h3 := Finset.card_insert_le (A ∪ B) ((active.erase A).erase B)
  omega

theorem OMA.mem_allTrees {n : ℕ} {score : Cluster n → Cluster n → ℝ} {active nodes : Family n}
    (h : Builds score active nodes) : ∀ k, active.card ≤ k + 1 → nodes ∈ OMA.allTrees k active := by
  induction h with
  | stop hc =>
    intro k _
    cases k with
    | zero => simp [OMA.allTrees]
    | succ k => simp [OMA.allTrees, hc]
  | @step active A B nodes hw rest ih =>
    intro k hk
    obtain ⟨hA, hB, hAB, -⟩ := hw
    have hm := OMA.merge_card hA hB hAB
    have h2 : 1 < active.card := Finset.one_lt_card.mpr ⟨A, hA, B, hB, hAB⟩
    cases k with
    | zero => omega
    | succ k =>
      simp only [OMA.allTrees]
      rw [if_neg (by omega)]
      apply Finset.mem_biUnion.mpr
      refine ⟨(A, B), ?_, ?_⟩
      · simp [hA, hB, hAB]
      · exact Finset.mem_image_of_mem _ (ih k (by omega))

theorem OMA.b0 : Builds (link 0 OMA.P) (merge (initial 5) {2} {3}) (OMA.T 0) := by
  show Builds _ _ (insert ({2, 3} ∪ {0}) (insert ({4} ∪ {0, 2, 3}) (insert ({1} ∪ {0, 2, 3, 4}) ∅)))
  have e0 : merge (initial 5) {2} {3} = {{2, 3}, {0}, {1}, {4}} := by decide
  have e1 : merge (merge (initial 5) {2} {3}) {2, 3} {0} = {{1}, {4}, {0, 2, 3}} := by decide
  have e2 : merge (merge (merge (initial 5) {2} {3}) {2, 3} {0}) {4} {0, 2, 3} = {{1}, {0, 2, 3, 4}} := by decide
  refine Builds.step ?_ (Builds.step ?_ (Builds.step ?_ (Builds.stop (by decide))))
  all_goals unfold Wins
  all_goals refine ⟨by decide, by decide, by decide, ?_⟩
  all_goals intro C hC D hD hne hsp
  all_goals first | rw [e2] at hC hD | rw [e1] at hC hD | rw [e0] at hC hD
  all_goals simp only [Finset.mem_insert, Finset.mem_singleton] at hC hD
  all_goals rcases hC with rfl | rfl | rfl | rfl <;> rcases hD with rfl | rfl | rfl | rfl <;>
    first | exact absurd rfl hne | exact absurd (Or.inl ⟨rfl, rfl⟩) hsp | exact absurd (Or.inr ⟨rfl, rfl⟩) hsp | (exact OMA.single_lt _ _ _ _ (by decide +kernel) (by decide ) (by decide ))

theorem OMA.b1 : Builds (link 1 OMA.P) (merge (initial 5) {2} {3}) (OMA.T 1) := by
  show Builds _ _ (insert ({0} ∪ {4}) (insert ({2, 3} ∪ {1}) (insert ({0, 4} ∪ {1, 2, 3}) ∅)))
  have e0 : merge (initial 5) {2} {3} = {{2, 3}, {0}, {1}, {4}} := by decide
  have e1 : merge (merge (initial 5) {2} {3}) {0} {4} = {{2, 3}, {1}, {0, 4}} := by decide
  have e2 : merge (merge (merge (initial 5) {2} {3}) {0} {4}) {2, 3} {1} = {{0, 4}, {1, 2, 3}} := by decide
  refine Builds.step ?_ (Builds.step ?_ (Builds.step ?_ (Builds.stop (by decide))))
  all_goals unfold Wins
  all_goals refine ⟨by decide, by decide, by decide, ?_⟩
  all_goals intro C hC D hD hne hsp
  all_goals first | rw [e2] at hC hD | rw [e1] at hC hD | rw [e0] at hC hD
  all_goals simp only [Finset.mem_insert, Finset.mem_singleton] at hC hD
  all_goals rcases hC with rfl | rfl | rfl | rfl <;> rcases hD with rfl | rfl | rfl | rfl <;>
    first | exact absurd rfl hne | exact absurd (Or.inl ⟨rfl, rfl⟩) hsp | exact absurd (Or.inr ⟨rfl, rfl⟩) hsp | (exact OMA.complete_lt _ _ _ _ (by decide +kernel) (by decide ) (by decide ))

theorem OMA.b2 : Builds (link 2 OMA.P) (merge (initial 5) {2} {3}) (OMA.T 2) := by
  show Builds _ _ (insert ({0} ∪ {4}) (insert ({1} ∪ {0, 4}) (insert ({2, 3} ∪ {0, 1, 4}) ∅)))
  have e0 : merge (initial 5) {2} {3} = {{2, 3}, {0}, {1}, {4}} := by decide
  have e1 : merge (merge (initial 5) {2} {3}) {0} {4} = {{2, 3}, {1}, {0, 4}} := by decide
  have e2 : merge (merge (merge (initial 5) {2} {3}) {0} {4}) {1} {0, 4} = {{2, 3}, {0, 1, 4}} := by decide
  refine Builds.step ?_ (Builds.step ?_ (Builds.step ?_ (Builds.stop (by decide))))
  all_goals unfold Wins
  all_goals refine ⟨by decide, by decide, by decide, ?_⟩
  all_goals intro C hC D hD hne hsp
  all_goals first | rw [e2] at hC hD | rw [e1] at hC hD | rw [e0] at hC hD
  all_goals simp only [Finset.mem_insert, Finset.mem_singleton] at hC hD
  all_goals rcases hC with rfl | rfl | rfl | rfl <;> rcases hD with rfl | rfl | rfl | rfl <;>
    first | exact absurd rfl hne | exact absurd (Or.inl ⟨rfl, rfl⟩) hsp | exact absurd (Or.inr ⟨rfl, rfl⟩) hsp | (apply OMA.mean_lt; decide +kernel)

theorem OMA.b3 : Builds (link 3 OMA.P) (merge (initial 5) {2} {3}) (OMA.T 3) := by
  show Builds _ _ (insert ({0} ∪ {4}) (insert ({2, 3} ∪ {0, 4}) (insert ({1} ∪ {0, 2, 3, 4}) ∅)))
  have e0 : merge (initial 5) {2} {3} = {{2, 3}, {0}, {1}, {4}} := by decide
  have e1 : merge (merge (initial 5) {2} {3}) {0} {4} = {{2, 3}, {1}, {0, 4}} := by decide
  have e2 : merge (merge (merge (initial 5) {2} {3}) {0} {4}) {2, 3} {0, 4} = {{1}, {0, 2, 3, 4}} := by decide
  refine Builds.step ?_ (Builds.step ?_ (Builds.step ?_ (Builds.stop (by decide))))
  all_goals unfold Wins
  all_goals refine ⟨by decide, by decide, by decide, ?_⟩
  all_goals intro C hC D hD hne hsp
  all_goals first | rw [e2] at hC hD | rw [e1] at hC hD | rw [e0] at hC hD
  all_goals simp only [Finset.mem_insert, Finset.mem_singleton] at hC hD
  all_goals rcases hC with rfl | rfl | rfl | rfl <;> rcases hD with rfl | rfl | rfl | rfl <;>
    first | exact absurd rfl hne | exact absurd (Or.inl ⟨rfl, rfl⟩) hsp | exact absurd (Or.inr ⟨rfl, rfl⟩) hsp | (apply OMA.cent_lt; decide +kernel)

theorem OMA.b4 : Builds (link 4 OMA.P) (merge (initial 5) {2} {3}) (OMA.T 4) := by
  show Builds _ _ (insert ({2, 3} ∪ {0}) (insert ({1} ∪ {4}) (insert ({0, 2, 3} ∪ {1, 4}) ∅)))
  have e0 : merge (initial 5) {2} {3} = {{2, 3}, {0}, {1}, {4}} := by decide
  have e1 : merge (merge (initial 5) {2} {3}) {2, 3} {0} = {{1}, {4}, {0, 2, 3}} := by decide
  have e2 : merge (merge (merge (initial 5) {2} {3}) {2, 3} {0}) {1} {4} = {{0, 2, 3}, {1, 4}} := by decide
  refine Builds.step ?_ (Builds.step ?_ (Builds.step ?_ (Builds.stop (by decide))))
  all_goals unfold Wins
  all_goals refine ⟨by decide, by decide, by decide, ?_⟩
  all_goals intro C hC D hD hne hsp
  all_goals first | rw [e2] at hC hD | rw [e1] at hC hD | rw [e0] at hC hD
  all_goals simp only [Finset.mem_insert, Finset.mem_singleton] at hC hD
  all_goals rcases hC with rfl | rfl | rfl | rfl <;> rcases hD with rfl | rfl | rfl | rfl <;>
    first | exact absurd rfl hne | exact absurd (Or.inl ⟨rfl, rfl⟩) hsp | exact absurd (Or.inr ⟨rfl, rfl⟩) hsp | (apply OMA.me_lt; decide +kernel)

theorem OMA.sep : Separates OMA.P := by
  refine ⟨?_, 2, 3, by decide, ?_, OMA.T, by decide, ?_⟩
  · intro i j h
    have : ∀ i j : Fin 5, OMA.Pq i = OMA.Pq j → i = j := by decide +kernel
    exact this i j (by simpa [OMA.P, Prod.ext_iff] using h)
  · intro i j hij hsp
    rw [OMA.e_val, OMA.e_val]
    have : ∀ i j : Fin 5, i ≠ j → ¬SamePair 2 3 i j → OMA.Q 2 3 < OMA.Q i j := by
      unfold SamePair; decide +kernel
    exact_mod_cast this i j hij hsp
  · intro j
    fin_cases j
    · exact OMA.b0
    · exact OMA.b1
    · exact OMA.b2
    · exact OMA.b3
    · exact OMA.b4

theorem OMA.small (n : ℕ) (hn : n < 5) (p : Fin n → Point) : ¬ Separates p := by
  rintro ⟨-, a, b, hab, -, trees, hinj, hb⟩
  have key : ∀ a b : Fin n, a ≠ b → (merge (initial n) {a} {b}).card ≤ 4 ∧
      (OMA.allTrees 3 (merge (initial n) {a} {b})).card ≤ 3 := by
    interval_cases n <;> decide
  obtain ⟨k1, k2⟩ := key a b hab
  have hmem : ∀ j, trees j ∈ OMA.allTrees 3 (merge (initial n) {a} {b}) := fun j =>
    OMA.mem_allTrees (hb j) 3 (by omega)
  have hinj' : Function.Injective trees := fun x y h => hinj (by simp only [h])
  have hc := Finset.card_le_card_of_injOn trees (s := Finset.univ) (fun j _ => hmem j) hinj'.injOn
  simp only [Finset.card_univ, Fintype.card_fin] at hc
  omega

theorem OMA.solution : type_of% @OMA.S_mo_159968.main := by
  constructor
  · show ∃ p : Fin 5 → Point, Separates p
    exact ⟨OMA.P, OMA.sep⟩
  · intro n hn
    obtain ⟨p, hp⟩ := hn
    by_contra h
    exact OMA.small n (by omega) p hp
