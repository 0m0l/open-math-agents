import OMAReductions.R_Erdos713_erdos_713_parts_i_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1

open SimpleGraph Filter Finset
open scoped Topology Classical

namespace E713E

/-- Copies of K(3,3) glued along the edge from inl false to inl true. -/
abbrev Eg (s : ℕ) : SimpleGraph (Bool ⊕ (Fin s × Bool × Fin 2)) :=
  SimpleGraph.fromRel (fun u v =>
    (u = Sum.inl false ∧ v = Sum.inl true) ∨
    (∃ i j, u = Sum.inl false ∧ v = Sum.inr (i, true, j)) ∨
    (∃ i j, u = Sum.inl true ∧ v = Sum.inr (i, false, j)) ∨
    (∃ i j k, u = Sum.inr (i, false, j) ∧ v = Sum.inr (i, true, k)))

variable {V : Type} [Fintype V] (G : SimpleGraph V)

/-- Adjacency indicator. -/
noncomputable def a (u x : V) : ℝ := if G.Adj u x then 1 else 0
/-- Codegree as a real sum. -/
noncomputable def c (u v : V) : ℝ := ∑ x, a G u x * a G v x
/-- Degree as a real sum. -/
noncomputable def d (x : V) : ℝ := ∑ u, a G u x
/-- Codegree. -/
noncomputable def cod (u v : V) : ℕ := (G.neighborFinset u ∩ G.neighborFinset v).card


theorem a_symm (u x : V) : a G u x = a G x u := by
  unfold a; simp [G.adj_comm]

theorem a_nonneg (u x : V) : 0 ≤ a G u x := by
  unfold a; split_ifs <;> norm_num

theorem a_le_one (u x : V) : a G u x ≤ 1 := by
  unfold a; split_ifs <;> norm_num

theorem a_sq (u x : V) : a G u x * a G u x = a G u x := by
  unfold a; split_ifs <;> norm_num

theorem c_eq_cod (u v : V) : c G u v = cod G u v := by
  unfold c cod a
  rw [card_eq_sum_ones, Nat.cast_sum, ← sum_filter_add_sum_filter_not univ (fun x => x ∈ G.neighborFinset u ∩ G.neighborFinset v)]
  have h1 : ∀ x ∈ univ.filter (fun x => x ∈ G.neighborFinset u ∩ G.neighborFinset v),
      (if G.Adj u x then (1:ℝ) else 0) * (if G.Adj v x then 1 else 0) = 1 := by
    intro x hx
    have := (mem_filter.mp hx).2
    simp only [mem_inter, mem_neighborFinset] at this
    simp [this.1, this.2]
  have h2 : ∀ x ∈ univ.filter (fun x => ¬ x ∈ G.neighborFinset u ∩ G.neighborFinset v),
      (if G.Adj u x then (1:ℝ) else 0) * (if G.Adj v x then 1 else 0) = 0 := by
    intro x hx
    have := (mem_filter.mp hx).2
    simp only [mem_inter, mem_neighborFinset, not_and] at this
    by_cases h : G.Adj u x
    · simp [this h]
    · simp [h]
  rw [sum_congr rfl h1, sum_congr rfl h2]
  simp only [sum_const, mul_one, mul_zero, add_zero, nsmul_eq_mul, Nat.cast_one]
  congr 2
  ext x
  simp

theorem c_symm (u v : V) : c G u v = c G v u := by
  unfold c; exact sum_congr rfl (fun x _ => mul_comm _ _)

theorem c_nonneg (u v : V) : 0 ≤ c G u v :=
  sum_nonneg (fun x _ => mul_nonneg (a_nonneg G u x) (a_nonneg G v x))

theorem d_nonneg (x : V) : 0 ≤ d G x := sum_nonneg (fun u _ => a_nonneg G u x)

theorem c_self (u : V) : c G u u = d G u := by
  unfold c d
  exact sum_congr rfl (fun x _ => by rw [a_sq, a_symm])

theorem d_eq_degree (x : V) : d G x = G.degree x := by
  rw [← c_self, c_eq_cod]; unfold cod; rw [inter_self, card_neighborFinset_eq_degree]

theorem cod_comm (u v : V) : cod G u v = cod G v u := by
  unfold cod; rw [inter_comm]

theorem card_nbr_le (δ : ℝ) (hδ : ∀ v, d G v ≤ δ) (x : V) :
    ((G.neighborFinset x).card : ℝ) ≤ δ := by
  have h := hδ x
  rw [d_eq_degree] at h
  rwa [card_neighborFinset_eq_degree]

theorem le_of_sq (x y : ℝ) (hy : 0 ≤ y) (h : x^2 ≤ y^2) : x ≤ y := by
  by_contra hc
  push Not at hc
  nlinarith

theorem d_le_card (x : V) : d G x ≤ Fintype.card V := by
  unfold d
  calc ∑ u, a G u x ≤ ∑ _u : V, (1:ℝ) := sum_le_sum (fun u _ => a_le_one G u x)
    _ = Fintype.card V := by simp

theorem d_eq' (x : V) : d G x = ∑ u, a G x u := by
  unfold d; exact sum_congr rfl (fun u _ => a_symm G u x)

/-- Double counting of codegrees. -/
theorem dc (A B : Finset V) :
    ∑ u ∈ A, ∑ v ∈ B, c G u v = ∑ x, (∑ u ∈ A, a G u x) * (∑ v ∈ B, a G v x) := by
  unfold c
  have h : ∀ u ∈ A, ∑ v ∈ B, ∑ x, a G u x * a G v x = ∑ x, ∑ v ∈ B, a G u x * a G v x :=
    fun u _ => sum_comm
  rw [sum_congr rfl h, sum_comm]
  refine sum_congr rfl (fun x _ => ?_)
  rw [sum_mul_sum]

/-- Sum of degrees over a set, counted from the other side. -/
theorem sum_d (X : Finset V) : ∑ u ∈ X, d G u = ∑ y, ∑ u ∈ X, a G u y := by
  rw [sum_comm]
  refine sum_congr rfl (fun u _ => ?_)
  rw [d_eq']

/-- Sums over a neighbourhood. -/
theorem sum_nb (y : V) (f : V → ℝ) :
    ∑ u ∈ univ.filter (fun u => G.Adj u y), f u = ∑ u, a G u y * f u := by
  rw [sum_filter]
  refine sum_congr rfl (fun u _ => ?_)
  unfold a
  split_ifs <;> simp

theorem card_nb (y : V) : ((univ.filter (fun u => G.Adj u y)).card : ℝ) = d G y := by
  have := sum_nb G y (fun _ => 1)
  simp only [sum_const, nsmul_eq_mul, mul_one] at this
  rw [this]
  rfl

/-- Walks of length three between two vertices. -/
noncomputable def w3 (x y : V) : ℝ := ∑ p, ∑ q, a G x p * a G p q * a G q y

/-- Weighted codegree. -/
noncomputable def hh (g : V → ℝ) (x y : V) : ℝ := ∑ u, a G x u * a G u y * g u

/-- Every edge has a small set meeting all four-cycles between the two neighbourhoods. -/
def CovE (k : ℕ) : Prop := ∀ x y : V, G.Adj x y → ∃ S : Finset V, S.card ≤ k ∧
  ∀ p1 p2 q1 q2 : V, p1 ≠ p2 → q1 ≠ q2 → G.Adj x p1 → G.Adj x p2 → G.Adj y q1 → G.Adj y q2 →
    p1 ≠ y → p2 ≠ y → q1 ≠ x → q2 ≠ x →
    G.Adj p1 q1 → G.Adj p1 q2 → G.Adj p2 q1 → G.Adj p2 q2 →
    p1 ∈ S ∨ p2 ∈ S ∨ q1 ∈ S ∨ q2 ∈ S

/-- A rooted copy at the edge xy: (true, j) are two neighbours of x, (false, j) two neighbours
of y, completely joined, away from x and y. -/
def Copy (x y : V) (c : Bool × Fin 2 → V) : Prop :=
  (∀ j, G.Adj x (c (true, j))) ∧ (∀ j, G.Adj y (c (false, j))) ∧
    (∀ j, c (true, j) ≠ y) ∧ (∀ j, c (false, j) ≠ x) ∧
    (∀ j k, G.Adj (c (true, j)) (c (false, k))) ∧ Function.Injective c

/-- The vertices of a rooted copy. -/
noncomputable def fp (c : Bool × Fin 2 → V) : Finset V := univ.image c

theorem fp_card_le (c : Bool × Fin 2 → V) : (fp c).card ≤ 4 := by
  unfold fp
  exact card_image_le.trans (by simp)

theorem mem_fp (c : Bool × Fin 2 → V) (z : V) : z ∈ fp c ↔ ∃ q, c q = z := by
  unfold fp
  simp

theorem copy_not_x (x y : V) (c : Bool × Fin 2 → V) (hc : Copy G x y c) (q : Bool × Fin 2) :
    c q ≠ x := by
  obtain ⟨b, j⟩ := q
  cases b
  · exact hc.2.2.2.1 j
  · exact (hc.1 j).ne'

theorem copy_not_y (x y : V) (c : Bool × Fin 2 → V) (hc : Copy G x y c) (q : Bool × Fin 2) :
    c q ≠ y := by
  obtain ⟨b, j⟩ := q
  cases b
  · exact (hc.2.1 j).ne'
  · exact hc.2.2.1 j

theorem emb_e (s : ℕ) (x y : V) (hxy : G.Adj x y) (D : Finset (Bool × Fin 2 → V))
    (hD : D.card = s) (hc : ∀ p ∈ D, Copy G x y p)
    (hdis : ∀ p ∈ D, ∀ q ∈ D, p ≠ q → Disjoint (fp p) (fp q)) : Eg s ⊑ G := by
  let e : Fin s ≃ D := (D.equivFinOfCardEq hD).symm
  let P : Fin s → Bool × Fin 2 → V := fun i => (e i : Bool × Fin 2 → V)
  have hPm : ∀ i, P i ∈ D := fun i => (e i).2
  have hP : ∀ i, Copy G x y (P i) := fun i => hc _ (hPm i)
  have Pinj : Function.Injective P := fun i j h => e.injective (Subtype.ext h)
  let r : Bool → V := fun b => if b then y else x
  let g : Bool ⊕ (Fin s × Bool × Fin 2) → V := Sum.elim r (fun q => P q.1 q.2)
  have rf : r false = x := rfl
  have rt : r true = y := rfl
  have edge : ∀ u v : Bool ⊕ (Fin s × Bool × Fin 2),
      ((u = Sum.inl false ∧ v = Sum.inl true) ∨
      (∃ i j, u = Sum.inl false ∧ v = Sum.inr (i, true, j)) ∨
      (∃ i j, u = Sum.inl true ∧ v = Sum.inr (i, false, j)) ∨
      (∃ i j k, u = Sum.inr (i, false, j) ∧ v = Sum.inr (i, true, k))) →
      G.Adj (g u) (g v) := by
    rintro u v (⟨rfl, rfl⟩ | ⟨i, j, rfl, rfl⟩ | ⟨i, j, rfl, rfl⟩ | ⟨i, j, k, rfl, rfl⟩)
    · exact hxy
    · exact (hP i).1 j
    · exact (hP i).2.1 j
    · exact ((hP i).2.2.2.2.1 k j).symm
  refine ⟨⟨⟨g, ?_⟩, ?_⟩⟩
  · intro u v huv
    rw [SimpleGraph.fromRel_adj] at huv
    obtain ⟨_, h | h⟩ := huv
    · exact edge u v h
    · exact (edge v u h).symm
  · rintro (b | ⟨i, q⟩) (b' | ⟨i', q'⟩) h
    · change r b = r b' at h
      cases b <;> cases b'
      · rfl
      · rw [rf, rt] at h
        exact (hxy.ne h).elim
      · rw [rf, rt] at h
        exact (hxy.ne h.symm).elim
      · rfl
    · change r b = P i' q' at h
      cases b
      · rw [rf] at h
        exact (copy_not_x G x y _ (hP i') q' h.symm).elim
      · rw [rt] at h
        exact (copy_not_y G x y _ (hP i') q' h.symm).elim
    · change P i q = r b' at h
      cases b'
      · rw [rf] at h
        exact (copy_not_x G x y _ (hP i) q h).elim
      · rw [rt] at h
        exact (copy_not_y G x y _ (hP i) q h).elim
    · change P i q = P i' q' at h
      by_cases hi : i = i'
      · subst hi
        rw [(hP i).2.2.2.2.2 h]
      · have dj := hdis _ (hPm i) _ (hPm i') (fun e => hi (Pinj e))
        have h1 : P i q ∈ fp (P i) := (mem_fp _ _).mpr ⟨q, rfl⟩
        have h2 : P i q ∈ fp (P i') := (mem_fp _ _).mpr ⟨q', h.symm⟩
        exact (Finset.disjoint_left.mp dj h1 h2).elim

theorem cover_aux (s : ℕ) (x y : V) : ∀ j : ℕ, j ≤ s →
    (∃ D : Finset (Bool × Fin 2 → V), D.card = j ∧ (∀ p ∈ D, Copy G x y p) ∧
      (∀ p ∈ D, ∀ q ∈ D, p ≠ q → Disjoint (fp p) (fp q))) ∨
    (∃ S : Finset V, S.card ≤ j * 4 ∧ ∀ p, Copy G x y p → ¬ Disjoint (fp p) S) := by
  intro j
  induction j with
  | zero =>
    intro _
    exact Or.inl ⟨∅, rfl, fun p hp => by simp at hp, fun p hp => by simp at hp⟩
  | succ j ih =>
    intro hj
    rcases ih (by omega) with ⟨D, hD, hc, hdis⟩ | ⟨S, hS, hcov⟩
    · by_cases hall : ∀ p, Copy G x y p → ¬ Disjoint (fp p) (D.biUnion fp)
      · refine Or.inr ⟨D.biUnion fp, ?_, hall⟩
        have h1 := card_biUnion_le (s := D) (t := fp)
        have h2 : ∑ p ∈ D, (fp p).card ≤ ∑ _p ∈ D, 4 :=
          sum_le_sum (fun p _ => fp_card_le p)
        rw [sum_const, smul_eq_mul, hD] at h2
        omega
      · push Not at hall
        obtain ⟨p, hp, hdj⟩ := hall
        have hpD : p ∉ D := by
          intro h
          have h1 : p (true, 0) ∈ fp p := (mem_fp p _).mpr ⟨_, rfl⟩
          exact Finset.disjoint_left.mp hdj h1 (mem_biUnion.mpr ⟨p, h, h1⟩)
        have dq : ∀ q ∈ D, Disjoint (fp p) (fp q) := by
          intro q hq
          exact Finset.disjoint_of_subset_right (subset_biUnion_of_mem fp hq) hdj
        refine Or.inl ⟨insert p D, ?_, ?_, ?_⟩
        · rw [card_insert_of_notMem hpD, hD]
        · intro q hq
          rcases mem_insert.mp hq with rfl | hq
          · exact hp
          · exact hc q hq
        · intro q hq q' hq' hne
          rcases mem_insert.mp hq with rfl | hq
          · rcases mem_insert.mp hq' with rfl | hq'
            · exact (hne rfl).elim
            · exact dq q' hq'
          · rcases mem_insert.mp hq' with e | hq'
            · rw [e]
              exact (dq q hq).symm
            · exact hdis q hq q' hq' hne
    · exact Or.inr ⟨S, by omega, hcov⟩

/-- EMB: a small cover at every edge of a graph without the glued copies. -/
theorem cove_of_free (s : ℕ) (hfree : (Eg s).Free G) : CovE G (4 * s) := by
  intro x y hxy
  rcases cover_aux G s x y s le_rfl with ⟨D, hD, hc, hdis⟩ | ⟨S, hS, hcov⟩
  · exact (hfree (emb_e G s x y hxy D hD hc hdis)).elim
  refine ⟨S, by omega, ?_⟩
  intro p1 p2 q1 q2 hp hq xp1 xp2 yq1 yq2 p1y p2y q1x q2x a11 a12 a21 a22
  let c : Bool × Fin 2 → V := fun t =>
    if t.1 then (if t.2 = 0 then p1 else p2) else (if t.2 = 0 then q1 else q2)
  have c10 : c (true, 0) = p1 := rfl
  have c11 : c (true, 1) = p2 := rfl
  have c00 : c (false, 0) = q1 := rfl
  have c01 : c (false, 1) = q2 := rfl
  have hcopy : Copy G x y c := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [Fin.forall_fin_two, c10, c11]
      exact ⟨xp1, xp2⟩
    · rw [Fin.forall_fin_two, c00, c01]
      exact ⟨yq1, yq2⟩
    · rw [Fin.forall_fin_two, c10, c11]
      exact ⟨p1y, p2y⟩
    · rw [Fin.forall_fin_two, c00, c01]
      exact ⟨q1x, q2x⟩
    · rw [Fin.forall_fin_two, Fin.forall_fin_two, Fin.forall_fin_two, c10, c11, c00, c01]
      exact ⟨⟨a11, a12⟩, ⟨a21, a22⟩⟩
    · rintro ⟨b, j⟩ ⟨b', j'⟩ h
      cases b <;> cases b' <;> fin_cases j <;> fin_cases j' <;>
        first
        | rfl
        | (exfalso
           simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue] at h
           first
           | (rw [c00, c01] at h; exact hq h)
           | (rw [c01, c00] at h; exact hq h.symm)
           | (rw [c10, c11] at h; exact hp h)
           | (rw [c11, c10] at h; exact hp h.symm)
           | (rw [c00, c10] at h; exact a11.ne h.symm)
           | (rw [c00, c11] at h; exact a21.ne h.symm)
           | (rw [c01, c10] at h; exact a12.ne h.symm)
           | (rw [c01, c11] at h; exact a22.ne h.symm)
           | (rw [c10, c00] at h; exact a11.ne h)
           | (rw [c10, c01] at h; exact a12.ne h)
           | (rw [c11, c00] at h; exact a21.ne h)
           | (rw [c11, c01] at h; exact a22.ne h))
  obtain ⟨z, hz, hzS⟩ := Finset.not_disjoint_iff.mp (hcov _ hcopy)
  obtain ⟨⟨b, j⟩, rfl⟩ := (mem_fp _ z).mp hz
  cases b <;> fin_cases j
  · exact Or.inr (Or.inr (Or.inl hzS))
  · exact Or.inr (Or.inr (Or.inr hzS))
  · exact Or.inl hzS
  · exact Or.inr (Or.inl hzS)

/-- Indicator of a set. -/
noncomputable def l_ind (S : Finset V) (u : V) : ℝ := if u ∈ S then 1 else 0

theorem l_ite_sum (T : Finset V) (f : V → ℝ) :
    ∑ q, (if q ∈ T then (1:ℝ) else 0) * f q = ∑ q ∈ T, f q := by
  have h : ∑ q ∈ T, f q = ∑ q ∈ univ.filter (fun q => q ∈ T), f q := by
    congr 1
    ext q
    simp
  rw [h, sum_filter]
  exact sum_congr rfl (fun q _ => by split_ifs <;> simp)

theorem l_ind_sum (T : Finset V) (f : V → ℝ) : ∑ q, l_ind T q * f q = ∑ q ∈ T, f q :=
  l_ite_sum T f

theorem l_ind_nonneg (T : Finset V) (u : V) : 0 ≤ l_ind T u := by
  unfold l_ind; split_ifs <;> norm_num

theorem l_real (E M K μ : ℝ) (hK : 0 ≤ K) (hμ : 0 ≤ μ) (hM : μ^2 = M)
    (h : E^2 ≤ M * (K^2 + E)) : E ≤ K * μ + μ^2 := by
  by_contra hc
  push Not at hc
  have h0 : 0 ≤ K * μ := mul_nonneg hK hμ
  have h1 : K * μ < E - μ^2 := by linarith
  have h2 : K * μ < E := by nlinarith [sq_nonneg μ]
  have h3 := mul_lt_mul'' h1 h2 h0 h0
  rw [← hM] at h
  nlinarith

/-- Two sets without a completely joined two by two configuration. -/
theorem l_k22 (P Q : Finset V)
    (hfree : ∀ p1 ∈ P, ∀ p2 ∈ P, ∀ q1 ∈ Q, ∀ q2 ∈ Q, p1 ≠ p2 → q1 ≠ q2 →
      G.Adj p1 q1 → G.Adj p1 q2 → G.Adj p2 q1 → G.Adj p2 q2 → False) :
    (∑ p ∈ P, ∑ q ∈ Q, a G p q)^2 ≤
      (Q.card:ℝ) * ((P.card:ℝ)^2 + ∑ p ∈ P, ∑ q ∈ Q, a G p q) := by
  have e0 : ∑ p ∈ P, ∑ q ∈ Q, a G p q = ∑ q ∈ Q, ∑ p ∈ P, a G p q := sum_comm
  have cs := sq_sum_le_card_mul_sum_sq (s := Q) (f := fun q => ∑ p ∈ P, a G p q)
  have pt : ∀ p1 ∈ P, ∀ p2 ∈ P, ∑ q ∈ Q, a G p1 q * a G p2 q ≤
      (if p1 = p2 then ∑ q ∈ Q, a G p1 q else 0) + 1 := by
    intro p1 h1 p2 h2
    by_cases h : p1 = p2
    · subst h
      rw [if_pos rfl]
      have e : ∑ q ∈ Q, a G p1 q * a G p1 q = ∑ q ∈ Q, a G p1 q :=
        sum_congr rfl (fun q _ => a_sq G p1 q)
      rw [e]
      linarith
    · rw [if_neg h, zero_add]
      have e : ∑ q ∈ Q, a G p1 q * a G p2 q =
          ((Q.filter (fun q => G.Adj p1 q ∧ G.Adj p2 q)).card : ℝ) := by
        rw [card_filter]
        push_cast
        refine sum_congr rfl (fun q _ => ?_)
        unfold a
        by_cases u1 : G.Adj p1 q <;> by_cases u2 : G.Adj p2 q <;> simp [u1, u2]
      rw [e]
      have hc : (Q.filter (fun q => G.Adj p1 q ∧ G.Adj p2 q)).card ≤ 1 := by
        apply card_le_one.mpr
        intro q1 hq1 q2 hq2
        by_contra hne
        obtain ⟨m1, a1, b1⟩ := mem_filter.mp hq1
        obtain ⟨m2, a2, b2⟩ := mem_filter.mp hq2
        exact hfree p1 h1 p2 h2 q1 m1 q2 m2 h hne a1 a2 b1 b2
      exact_mod_cast hc
  have e1 : ∑ q ∈ Q, (∑ p ∈ P, a G p q)^2 =
      ∑ p1 ∈ P, ∑ p2 ∈ P, ∑ q ∈ Q, a G p1 q * a G p2 q := by
    have h : ∀ q ∈ Q, (∑ p ∈ P, a G p q)^2 = ∑ p1 ∈ P, ∑ p2 ∈ P, a G p1 q * a G p2 q := by
      intro q _
      rw [sq, sum_mul_sum]
    rw [sum_congr rfl h, sum_comm]
    exact sum_congr rfl (fun p1 _ => sum_comm)
  have e2 : ∑ p1 ∈ P, ∑ p2 ∈ P, ∑ q ∈ Q, a G p1 q * a G p2 q ≤
      ∑ p ∈ P, ∑ q ∈ Q, a G p q + (P.card:ℝ)^2 := by
    have inner : ∀ p1 ∈ P, ∑ p2 ∈ P, ((if p1 = p2 then ∑ q ∈ Q, a G p1 q else 0) + 1) =
        ∑ q ∈ Q, a G p1 q + (P.card:ℝ) := by
      intro p1 h1
      rw [sum_add_distrib, sum_ite_eq P p1 (fun _ => ∑ q ∈ Q, a G p1 q), if_pos h1, sum_const,
        nsmul_eq_mul, mul_one]
    calc _ ≤ ∑ p1 ∈ P, ∑ p2 ∈ P, ((if p1 = p2 then ∑ q ∈ Q, a G p1 q else 0) + 1) :=
          sum_le_sum (fun p1 h1 => sum_le_sum (fun p2 h2 => pt p1 h1 p2 h2))
      _ = _ := by
          rw [sum_congr rfl inner, sum_add_distrib, sum_const, nsmul_eq_mul]
          ring
  have hq : (0:ℝ) ≤ (Q.card:ℝ) := Nat.cast_nonneg _
  calc (∑ p ∈ P, ∑ q ∈ Q, a G p q)^2 = (∑ q ∈ Q, ∑ p ∈ P, a G p q)^2 := by rw [e0]
    _ ≤ (Q.card:ℝ) * ∑ q ∈ Q, (∑ p ∈ P, a G p q)^2 := cs
    _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ hq
        rw [e1]
        linarith

/-- LOCAL: walks of length three between the ends of an edge. -/
theorem local3 (k : ℕ) (hcov : CovE G k) (x y : V) (hxy : G.Adj x y) (mx my : ℝ)
    (hmx : 0 ≤ mx) (hmx2 : mx^2 = d G x) (hmy : 0 ≤ my) (hmy2 : my^2 = d G y) :
    w3 G x y ≤ d G x * my + ((k:ℝ) + 2) * (d G x + d G y) ∧
    w3 G x y ≤ d G y * mx + ((k:ℝ) + 2) * (d G x + d G y) := by
  obtain ⟨S, hSc, hS⟩ := hcov x y hxy
  obtain ⟨P, hP⟩ : ∃ P : Finset V, P = univ.filter (fun p => G.Adj p x ∧ p ∉ insert y S) :=
    ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : Finset V, Q = univ.filter (fun q => G.Adj q y ∧ q ∉ insert x S) :=
    ⟨_, rfl⟩
  have mP : ∀ p, p ∈ P ↔ G.Adj p x ∧ p ∉ insert y S := by
    intro p
    rw [hP, mem_filter]
    simp
  have mQ : ∀ q, q ∈ Q ↔ G.Adj q y ∧ q ∉ insert x S := by
    intro q
    rw [hQ, mem_filter]
    simp
  have hfree : ∀ p1 ∈ P, ∀ p2 ∈ P, ∀ q1 ∈ Q, ∀ q2 ∈ Q, p1 ≠ p2 → q1 ≠ q2 →
      G.Adj p1 q1 → G.Adj p1 q2 → G.Adj p2 q1 → G.Adj p2 q2 → False := by
    intro p1 h1 p2 h2 q1 g1 q2 g2 hp hq a1 a2 a3 a4
    obtain ⟨b1, c1⟩ := (mP p1).mp h1
    obtain ⟨b2, c2⟩ := (mP p2).mp h2
    obtain ⟨e1, f1⟩ := (mQ q1).mp g1
    obtain ⟨e2, f2⟩ := (mQ q2).mp g2
    rw [mem_insert, not_or] at c1 c2 f1 f2
    rcases hS p1 p2 q1 q2 hp hq b1.symm b2.symm e1.symm e2.symm c1.1 c2.1 f1.1 f2.1
      a1 a2 a3 a4 with h | h | h | h
    exacts [c1.2 h, c2.2 h, f1.2 h, f2.2 h]
  have hfree' : ∀ q1 ∈ Q, ∀ q2 ∈ Q, ∀ p1 ∈ P, ∀ p2 ∈ P, q1 ≠ q2 → p1 ≠ p2 →
      G.Adj q1 p1 → G.Adj q1 p2 → G.Adj q2 p1 → G.Adj q2 p2 → False := by
    intro q1 g1 q2 g2 p1 h1 p2 h2 hq hp a1 a2 a3 a4
    exact hfree p1 h1 p2 h2 q1 g1 q2 g2 hp hq a1.symm a3.symm a2.symm a4.symm
  have hdx := d_nonneg G x
  have hdy := d_nonneg G y
  have hk0 : (0:ℝ) ≤ (k:ℝ) := Nat.cast_nonneg _
  have cP : (P.card:ℝ) ≤ d G x := by
    rw [← card_nb G x]
    have hsub : P ⊆ univ.filter (fun u => G.Adj u x) := by
      intro p hp
      exact mem_filter.mpr ⟨mem_univ _, ((mP p).mp hp).1⟩
    exact_mod_cast card_le_card hsub
  have cQ : (Q.card:ℝ) ≤ d G y := by
    rw [← card_nb G y]
    have hsub : Q ⊆ univ.filter (fun u => G.Adj u y) := by
      intro q hq
      exact mem_filter.mpr ⟨mem_univ _, ((mQ q).mp hq).1⟩
    exact_mod_cast card_le_card hsub
  have cP0 : (0:ℝ) ≤ (P.card:ℝ) := Nat.cast_nonneg _
  have cQ0 : (0:ℝ) ≤ (Q.card:ℝ) := Nat.cast_nonneg _
  obtain ⟨E0, hE0⟩ : ∃ E0 : ℝ, E0 = ∑ p ∈ P, ∑ q ∈ Q, a G p q := ⟨_, rfl⟩
  have hE00 : 0 ≤ E0 := by
    rw [hE0]
    exact sum_nonneg (fun p _ => sum_nonneg (fun q _ => a_nonneg G p q))
  have k1 := l_k22 G P Q hfree
  have k2 := l_k22 G Q P hfree'
  have esym : ∑ q ∈ Q, ∑ p ∈ P, a G q p = E0 := by
    rw [hE0, sum_comm]
    exact sum_congr rfl (fun p _ => sum_congr rfl (fun q _ => a_symm G q p))
  rw [← hE0] at k1
  rw [esym] at k2
  have b1 : E0 ≤ d G x * my + d G y := by
    have h : E0^2 ≤ d G y * ((d G x)^2 + E0) := by
      have i1 : (P.card:ℝ)^2 ≤ (d G x)^2 := pow_le_pow_left₀ cP0 cP 2
      have i2 : (Q.card:ℝ) * ((P.card:ℝ)^2 + E0) ≤ d G y * ((d G x)^2 + E0) :=
        mul_le_mul cQ (by linarith) (by positivity) hdy
      linarith
    have r := l_real E0 (d G y) (d G x) my hdx hmy hmy2 h
    rw [hmy2] at r
    exact r
  have b2 : E0 ≤ d G y * mx + d G x := by
    have h : E0^2 ≤ d G x * ((d G y)^2 + E0) := by
      have i1 : (Q.card:ℝ)^2 ≤ (d G y)^2 := pow_le_pow_left₀ cQ0 cQ 2
      have i2 : (P.card:ℝ) * ((Q.card:ℝ)^2 + E0) ≤ d G x * ((d G y)^2 + E0) :=
        mul_le_mul cP (by linarith) (by positivity) hdx
      linarith
    have r := l_real E0 (d G x) (d G y) mx hdy hmx hmx2 h
    rw [hmx2] at r
    exact r
  have a1 : ∀ u v : V, G.Adj u v → a G u v = 1 := fun u v h => by unfold a; rw [if_pos h]
  have pt : ∀ p q : V, a G x p * a G p q * a G q y ≤
      l_ind (insert y S) p * a G q y + l_ind (insert x S) q * a G x p +
        (if p ∈ P then (1:ℝ) else 0) * ((if q ∈ Q then (1:ℝ) else 0) * a G p q) := by
    intro p q
    have n1 : 0 ≤ l_ind (insert y S) p * a G q y :=
      mul_nonneg (l_ind_nonneg _ _) (a_nonneg G q y)
    have n2 : 0 ≤ l_ind (insert x S) q * a G x p :=
      mul_nonneg (l_ind_nonneg _ _) (a_nonneg G x p)
    have n3 : 0 ≤ (if p ∈ P then (1:ℝ) else 0) * ((if q ∈ Q then (1:ℝ) else 0) * a G p q) := by
      have := a_nonneg G p q
      split_ifs <;> simp [this]
    by_cases u1 : G.Adj x p
    swap
    · have z : a G x p = 0 := by unfold a; rw [if_neg u1]
      rw [z, zero_mul, zero_mul]
      linarith
    by_cases u2 : G.Adj p q
    swap
    · have z : a G p q = 0 := by unfold a; rw [if_neg u2]
      rw [z, mul_zero, zero_mul]
      linarith
    by_cases u3 : G.Adj q y
    swap
    · have z : a G q y = 0 := by unfold a; rw [if_neg u3]
      rw [z, mul_zero]
      linarith
    rw [a1 _ _ u1, a1 _ _ u2, a1 _ _ u3] at *
    by_cases hp : p ∈ insert y S
    · have z : l_ind (insert y S) p = 1 := by unfold l_ind; rw [if_pos hp]
      rw [z] at n1 ⊢
      linarith
    by_cases hq : q ∈ insert x S
    · have z : l_ind (insert x S) q = 1 := by unfold l_ind; rw [if_pos hq]
      rw [z] at n2 ⊢
      linarith
    have pP : p ∈ P := (mP p).mpr ⟨u1.symm, hp⟩
    have qQ : q ∈ Q := (mQ q).mpr ⟨u3, hq⟩
    rw [if_pos pP, if_pos qQ]
    linarith
  have s1 : ∑ p, ∑ q, l_ind (insert y S) p * a G q y = ((insert y S).card : ℝ) * d G y := by
    have h : ∀ p : V, ∑ q, l_ind (insert y S) p * a G q y = l_ind (insert y S) p * d G y := by
      intro p
      rw [← mul_sum]
      rfl
    rw [sum_congr rfl (fun p _ => h p), l_ind_sum, sum_const, nsmul_eq_mul]
  have s2 : ∑ p, ∑ q, l_ind (insert x S) q * a G x p = ((insert x S).card : ℝ) * d G x := by
    rw [sum_comm]
    have h : ∀ q : V, ∑ p, l_ind (insert x S) q * a G x p = l_ind (insert x S) q * d G x := by
      intro q
      rw [← mul_sum, d_eq']
    rw [sum_congr rfl (fun q _ => h q), l_ind_sum, sum_const, nsmul_eq_mul]
  have s3 : ∑ p, ∑ q, (if p ∈ P then (1:ℝ) else 0) * ((if q ∈ Q then (1:ℝ) else 0) * a G p q)
      = E0 := by
    have h : ∀ p : V, ∑ q, (if p ∈ P then (1:ℝ) else 0) *
        ((if q ∈ Q then (1:ℝ) else 0) * a G p q) =
        (if p ∈ P then (1:ℝ) else 0) * ∑ q ∈ Q, a G p q := by
      intro p
      rw [← mul_sum, l_ite_sum]
    rw [sum_congr rfl (fun p _ => h p), l_ite_sum, hE0]
  have c1 : ((insert y S).card : ℝ) ≤ (k:ℝ) + 1 := by
    have h := (card_insert_le y S).trans (Nat.add_le_add_right hSc 1)
    exact_mod_cast h
  have c2 : ((insert x S).card : ℝ) ≤ (k:ℝ) + 1 := by
    have h := (card_insert_le x S).trans (Nat.add_le_add_right hSc 1)
    exact_mod_cast h
  have tot : w3 G x y ≤ ((k:ℝ) + 1) * d G y + ((k:ℝ) + 1) * d G x + E0 := by
    unfold w3
    calc ∑ p, ∑ q, a G x p * a G p q * a G q y
        ≤ ∑ p, ∑ q, (l_ind (insert y S) p * a G q y + l_ind (insert x S) q * a G x p +
          (if p ∈ P then (1:ℝ) else 0) * ((if q ∈ Q then (1:ℝ) else 0) * a G p q)) :=
          sum_le_sum (fun p _ => sum_le_sum (fun q _ => pt p q))
      _ = ((insert y S).card : ℝ) * d G y + ((insert x S).card : ℝ) * d G x + E0 := by
          simp_rw [sum_add_distrib]
          rw [s1, s2, s3]
      _ ≤ _ := by
          have i1 := mul_le_mul_of_nonneg_right c1 hdy
          have i2 := mul_le_mul_of_nonneg_right c2 hdx
          linarith
  constructor
  · nlinarith
  · nlinarith

/-- The graph without the edges at a vertex. -/
def p_del (v : V) : SimpleGraph V where
  Adj u w := G.Adj u w ∧ u ≠ v ∧ w ≠ v
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => G.irrefl h.1⟩

theorem p_del_le (v : V) : p_del G v ≤ G := fun _ _ h => h.1

theorem p_a_le (v u w : V) : a (p_del G v) u w ≤ a G u w := by
  by_cases h : (p_del G v).Adj u w
  · unfold a
    rw [if_pos h, if_pos h.1]
  · have e : a (p_del G v) u w = 0 := by unfold a; rw [if_neg h]
    rw [e]
    exact a_nonneg G u w

theorem p_d_le (v x : V) : d (p_del G v) x ≤ d G x := by
  unfold d
  exact sum_le_sum (fun u _ => p_a_le G v u x)

theorem p_d_self (v : V) : d (p_del G v) v = 0 := by
  unfold d
  apply sum_eq_zero
  intro u _
  unfold a
  rw [if_neg]
  exact fun h => h.2.2 rfl

theorem p_sum (v : V) : ∑ x, d G x ≤ ∑ x, d (p_del G v) x + 2 * d G v := by
  have pt : ∀ u w : V, a G u w ≤ a (p_del G v) u w + (if u = v then a G u w else 0) +
      (if w = v then a G u w else 0) := by
    intro u w
    have h1 := a_nonneg G u w
    have h2 := a_nonneg (p_del G v) u w
    by_cases hu : u = v
    · rw [if_pos hu]
      split_ifs <;> linarith
    · by_cases hw : w = v
      · rw [if_pos hw, if_neg hu]
        linarith
      · rw [if_neg hu, if_neg hw]
        by_cases h : G.Adj u w
        · have h3 : (p_del G v).Adj u w := ⟨h, hu, hw⟩
          unfold a
          rw [if_pos h3, if_pos h]
          norm_num
        · have e : a G u w = 0 := by unfold a; rw [if_neg h]
          linarith
  have e0 : ∑ w, ∑ u, a (p_del G v) u w = ∑ x, d (p_del G v) x := rfl
  have e1 : ∑ w, ∑ u, (if u = v then a G u w else 0) = d G v := by
    rw [d_eq']
    refine sum_congr rfl (fun w _ => ?_)
    rw [sum_ite_eq' univ v (fun u => a G u w), if_pos (mem_univ _)]
  have e2 : ∑ w, ∑ u, (if w = v then a G u w else 0) = d G v := by
    have h : ∀ w, ∑ u, (if w = v then a G u w else 0) = if w = v then d G w else 0 := by
      intro w
      split_ifs
      · rfl
      · simp
    simp_rw [h]
    rw [sum_ite_eq' univ v (fun w => d G w), if_pos (mem_univ _)]
  calc ∑ x, d G x = ∑ w, ∑ u, a G u w := rfl
    _ ≤ ∑ w, ∑ u, (a (p_del G v) u w + (if u = v then a G u w else 0) +
          (if w = v then a G u w else 0)) :=
        sum_le_sum (fun w _ => sum_le_sum (fun u _ => pt u w))
    _ = ∑ x, d (p_del G v) x + 2 * d G v := by
        simp_rw [sum_add_distrib]
        rw [e0, e1, e2]
        ring

theorem p_aux (m0 : ℝ) (h0 : 0 ≤ m0) : ∀ N : ℕ, ∀ H : SimpleGraph V,
    (univ.filter (fun v => 0 < d H v)).card ≤ N →
    ∃ G' : SimpleGraph V, G' ≤ H ∧ (∀ v, d G' v = 0 ∨ m0 ≤ d G' v) ∧
      ∑ x, d H x ≤ ∑ x, d G' x + 2 * m0 * (N : ℝ) := by
  intro N
  induction N with
  | zero =>
    intro H hN
    refine ⟨H, le_rfl, ?_, by simp⟩
    intro v
    left
    by_contra hv
    have hp : 0 < d H v := lt_of_le_of_ne (d_nonneg H v) (Ne.symm hv)
    have hm : v ∈ univ.filter (fun v => 0 < d H v) := mem_filter.mpr ⟨mem_univ _, hp⟩
    have := card_pos.mpr ⟨v, hm⟩
    omega
  | succ N ih =>
    intro H hN
    by_cases hall : ∀ v, d H v = 0 ∨ m0 ≤ d H v
    · refine ⟨H, le_rfl, hall, ?_⟩
      have : 0 ≤ 2 * m0 * ((N + 1 : ℕ) : ℝ) := by positivity
      linarith
    · push Not at hall
      obtain ⟨v, hv0, hvm⟩ := hall
      have hp : 0 < d H v := lt_of_le_of_ne (d_nonneg H v) (Ne.symm hv0)
      have hsub : univ.filter (fun u => 0 < d (p_del H v) u) ⊆
          (univ.filter (fun u => 0 < d H u)).erase v := by
        intro u hu
        have h1 := (mem_filter.mp hu).2
        rw [mem_erase]
        refine ⟨?_, mem_filter.mpr ⟨mem_univ _, lt_of_lt_of_le h1 (p_d_le H v u)⟩⟩
        intro e
        rw [e, p_d_self] at h1
        exact lt_irrefl _ h1
      have hm : v ∈ univ.filter (fun u => 0 < d H u) := mem_filter.mpr ⟨mem_univ _, hp⟩
      have hc := card_le_card hsub
      rw [card_erase_of_mem hm] at hc
      have hpos := card_pos.mpr ⟨v, hm⟩
      obtain ⟨G', hle, hdeg, hsum⟩ := ih (p_del H v) (by omega)
      refine ⟨G', hle.trans (p_del_le H v), hdeg, ?_⟩
      have h1 := p_sum H v
      push_cast
      linarith

/-- PEEL: delete edges until every vertex is isolated or has degree at least m0. -/
theorem peel (m0 : ℝ) (h0 : 0 ≤ m0) :
    ∃ G' : SimpleGraph V, G' ≤ G ∧ (∀ v, d G' v = 0 ∨ m0 ≤ d G' v) ∧
      ∑ x, d G x ≤ ∑ x, d G' x + 2 * m0 * (Fintype.card V : ℝ) :=
  p_aux m0 h0 (Fintype.card V) G (card_le_univ _)

/-- Codegree weighted by squares. -/
noncomputable def w_cw (g : V → ℝ) (p y : V) : ℝ := ∑ x, a G p x * a G x y * (g x)^2

/-- Codegree as a sum of products. -/
noncomputable def w_cc (p y : V) : ℝ := ∑ q, a G p q * a G q y

theorem w_cw_symm (g : V → ℝ) (p y : V) : w_cw G g p y = w_cw G g y p := by
  unfold w_cw
  refine sum_congr rfl (fun x _ => ?_)
  rw [a_symm G p x, a_symm G x y]
  ring

theorem w_cc_symm (p y : V) : w_cc G p y = w_cc G y p := by
  unfold w_cc
  refine sum_congr rfl (fun x _ => ?_)
  rw [a_symm G p x, a_symm G x y]
  ring

theorem w_cw_nonneg (g : V → ℝ) (p y : V) : 0 ≤ w_cw G g p y :=
  sum_nonneg (fun x _ => mul_nonneg (mul_nonneg (a_nonneg G p x) (a_nonneg G x y)) (sq_nonneg _))

theorem w_cc_nonneg (p y : V) : 0 ≤ w_cc G p y :=
  sum_nonneg (fun x _ => mul_nonneg (a_nonneg G p x) (a_nonneg G x y))

theorem w_hh_sq (g : V → ℝ) (p y : V) : (hh G g p y)^2 ≤ w_cw G g p y * w_cc G p y := by
  have h := sum_mul_sq_le_sq_mul_sq (univ : Finset V)
    (fun u => a G p u * a G u y * g u) (fun u => a G p u * a G u y)
  have idem : ∀ u, (a G p u * a G u y) * (a G p u * a G u y) = a G p u * a G u y := by
    intro u
    calc (a G p u * a G u y) * (a G p u * a G u y)
        = (a G p u * a G p u) * (a G u y * a G u y) := by ring
      _ = a G p u * a G u y := by rw [a_sq, a_sq]
  have e1 : ∑ u, (a G p u * a G u y * g u) * (a G p u * a G u y) = hh G g p y := by
    unfold hh
    refine sum_congr rfl (fun u _ => ?_)
    calc (a G p u * a G u y * g u) * (a G p u * a G u y)
        = ((a G p u * a G u y) * (a G p u * a G u y)) * g u := by ring
      _ = a G p u * a G u y * g u := by rw [idem]
  have e2 : ∑ u, (a G p u * a G u y * g u)^2 = w_cw G g p y := by
    unfold w_cw
    refine sum_congr rfl (fun u _ => ?_)
    calc (a G p u * a G u y * g u)^2
        = ((a G p u * a G u y) * (a G p u * a G u y)) * (g u)^2 := by ring
      _ = a G p u * a G u y * (g u)^2 := by rw [idem]
  have e3 : ∑ u, (a G p u * a G u y)^2 = w_cc G p y := by
    unfold w_cc
    refine sum_congr rfl (fun u _ => ?_)
    rw [sq, idem]
  rw [e1, e2, e3] at h
  exact h

theorem w_rhs (g : V → ℝ) :
    ∑ x, ∑ y, a G x y * (g x)^2 * (g y)^2 * w3 G x y =
      ∑ p, ∑ y, (g y)^2 * (w_cw G g p y * w_cc G p y) := by
  have s1 : ∑ x, ∑ y, a G x y * (g x)^2 * (g y)^2 * w3 G x y =
      ∑ x, ∑ y, ∑ p, ∑ q, (g y)^2 * ((a G p x * a G x y * (g x)^2) * (a G p q * a G q y)) := by
    refine sum_congr rfl (fun x _ => sum_congr rfl (fun y _ => ?_))
    unfold w3
    rw [mul_sum]
    refine sum_congr rfl (fun p _ => ?_)
    rw [mul_sum]
    refine sum_congr rfl (fun q _ => ?_)
    rw [a_symm G p x]
    ring
  have s2 : ∑ x, ∑ y, ∑ p, ∑ q, (g y)^2 * ((a G p x * a G x y * (g x)^2) * (a G p q * a G q y)) =
      ∑ p, ∑ y, ∑ x, ∑ q, (g y)^2 * ((a G p x * a G x y * (g x)^2) * (a G p q * a G q y)) := by
    rw [sum_congr rfl (fun x _ => sum_comm), sum_comm]
    exact sum_congr rfl (fun p _ => sum_comm)
  rw [s1, s2]
  refine sum_congr rfl (fun p _ => sum_congr rfl (fun y _ => ?_))
  unfold w_cw w_cc
  rw [sum_mul_sum, mul_sum]
  refine sum_congr rfl (fun x _ => ?_)
  rw [mul_sum]

/-- WALK: closed walks of length four with two adjacent weights dominate the squared weighted codegrees. -/
theorem walk_cs (g : V → ℝ) (hg : ∀ x, 0 ≤ g x) :
    ∑ x, ∑ y, g x * g y * (hh G g x y)^2 ≤
      ∑ x, ∑ y, a G x y * (g x)^2 * (g y)^2 * w3 G x y := by
  have e1 := w_rhs G g
  have e2 : ∑ p, ∑ y, (g y)^2 * (w_cw G g p y * w_cc G p y) =
      ∑ p, ∑ y, (g p)^2 * (w_cw G g p y * w_cc G p y) := by
    rw [sum_comm]
    refine sum_congr rfl (fun p _ => sum_congr rfl (fun y _ => ?_))
    rw [w_cw_symm G g y p, w_cc_symm G y p]
  have pt : ∀ p y : V, g p * g y * (hh G g p y)^2 ≤
      ((g y)^2 * (w_cw G g p y * w_cc G p y) + (g p)^2 * (w_cw G g p y * w_cc G p y)) / 2 := by
    intro p y
    have h1 := w_hh_sq G g p y
    have h2 : 0 ≤ w_cw G g p y * w_cc G p y := mul_nonneg (w_cw_nonneg G g p y) (w_cc_nonneg G p y)
    have h3 : g p * g y * (hh G g p y)^2 ≤ g p * g y * (w_cw G g p y * w_cc G p y) :=
      mul_le_mul_of_nonneg_left h1 (mul_nonneg (hg p) (hg y))
    have h4 : 0 ≤ (g p - g y)^2 * (w_cw G g p y * w_cc G p y) := mul_nonneg (sq_nonneg _) h2
    nlinarith
  have h5 : ∑ p, ∑ y, g p * g y * (hh G g p y)^2 ≤
      ∑ p, ∑ y, ((g y)^2 * (w_cw G g p y * w_cc G p y) +
        (g p)^2 * (w_cw G g p y * w_cc G p y)) / 2 :=
    sum_le_sum (fun p _ => sum_le_sum (fun y _ => pt p y))
  have h6 : ∑ p, ∑ y, ((g y)^2 * (w_cw G g p y * w_cc G p y) +
        (g p)^2 * (w_cw G g p y * w_cc G p y)) / 2 =
      (∑ p, ∑ y, (g y)^2 * (w_cw G g p y * w_cc G p y) +
        ∑ p, ∑ y, (g p)^2 * (w_cw G g p y * w_cc G p y)) / 2 := by
    rw [← sum_add_distrib, sum_div]
    refine sum_congr rfl (fun p _ => ?_)
    rw [← sum_add_distrib, sum_div]
  rw [h6, ← e2, ← e1] at h5
  linarith

/-- HSUM: the sum of the weighted codegrees. -/
theorem hh_sum (g : V → ℝ) : ∑ x, ∑ y, hh G g x y = ∑ u, g u * (d G u)^2 := by
  unfold hh
  rw [sum_congr rfl (fun x _ => sum_comm), sum_comm]
  refine sum_congr rfl (fun u _ => ?_)
  have h1 : ∀ x : V, ∑ y, a G x u * a G u y * g u = a G x u * (d G u * g u) := by
    intro x
    rw [← sum_mul, ← mul_sum, ← d_eq']
    ring
  rw [sum_congr rfl (fun x _ => h1 x), ← sum_mul]
  have h2 : ∑ x, a G x u = d G u := rfl
  rw [h2]
  ring

/-- CSP: Cauchy and Schwarz over pairs. -/
theorem cs_pairs (U : Finset V) (g : V → ℝ) (hg : ∀ x ∈ U, 0 < g x) (h : V → V → ℝ) :
    (∑ x ∈ U, ∑ y ∈ U, h x y)^2 ≤
      (∑ x ∈ U, ∑ y ∈ U, g x * g y * (h x y)^2) * (∑ x ∈ U, (g x)⁻¹)^2 := by
  have key := sum_sq_le_sum_mul_sum_of_sq_eq_mul (U ×ˢ U)
    (r := fun p : V × V => h p.1 p.2)
    (f := fun p : V × V => g p.1 * g p.2 * (h p.1 p.2)^2)
    (g := fun p : V × V => (g p.1)⁻¹ * (g p.2)⁻¹)
    (fun p hp => by
      obtain ⟨h1, h2⟩ := mem_product.mp hp
      have := hg _ h1
      have := hg _ h2
      positivity)
    (fun p hp => by
      obtain ⟨h1, h2⟩ := mem_product.mp hp
      have := hg _ h1
      have := hg _ h2
      positivity)
    (fun p hp => by
      obtain ⟨h1, h2⟩ := mem_product.mp hp
      have e1 := (hg _ h1).ne'
      have e2 := (hg _ h2).ne'
      field_simp)
  rw [sum_product, sum_product, sum_product] at key
  have e : ∑ x ∈ U, ∑ y ∈ U, (g x)⁻¹ * (g y)⁻¹ = (∑ x ∈ U, (g x)⁻¹)^2 := by
    rw [sq, sum_mul_sum]
  rw [e] at key
  exact key

theorem c_pt (r t : ℝ) (hr : 0 ≤ r) (ht : 0 ≤ t) :
    r^3 * t^10 + r^10 * t^3 ≤ r^13 + t^13 := by
  have key : 0 ≤ (r^3 - t^3) * (r^10 - t^10) := by
    rcases le_total r t with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (pow_le_pow_left₀ hr h 3))
        (sub_nonpos.mpr (pow_le_pow_left₀ hr h 10))
    · exact mul_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ ht h 3))
        (sub_nonneg.mpr (pow_le_pow_left₀ ht h 10))
  have e : (r^3 - t^3) * (r^10 - t^10) = r^13 + t^13 - (r^3 * t^10 + r^10 * t^3) := by ring
  linarith

theorem c_cheb (U : Finset V) (ρ : V → ℝ) (hρ : ∀ x ∈ U, 0 < ρ x) :
    (∑ x ∈ U, ρ x^3) * (∑ x ∈ U, ρ x^10) ≤ (U.card:ℝ) * ∑ x ∈ U, ρ x^13 := by
  have h : ∑ x ∈ U, ∑ y ∈ U, (ρ x^3 * ρ y^10 + ρ x^10 * ρ y^3) ≤
      ∑ x ∈ U, ∑ y ∈ U, (ρ x^13 + ρ y^13) :=
    sum_le_sum (fun x hx => sum_le_sum (fun y hy =>
      c_pt (ρ x) (ρ y) (hρ x hx).le (hρ y hy).le))
  have e1 : ∑ x ∈ U, ∑ y ∈ U, (ρ x^3 * ρ y^10 + ρ x^10 * ρ y^3) =
      2 * ((∑ x ∈ U, ρ x^3) * (∑ x ∈ U, ρ x^10)) := by
    simp_rw [sum_add_distrib]
    rw [← sum_mul_sum, ← sum_mul_sum]
    ring
  have e2 : ∑ x ∈ U, ∑ y ∈ U, (ρ x^13 + ρ y^13) = 2 * ((U.card:ℝ) * ∑ x ∈ U, ρ x^13) := by
    simp_rw [sum_add_distrib]
    simp only [sum_const, nsmul_eq_mul]
    rw [← mul_sum]
    ring
  rw [e1, e2] at h
  linarith

theorem c_tang (r t : ℝ) (hr : 0 ≤ r) (ht : 0 ≤ t) : 5 * t^2 * r^8 ≤ 4 * r^10 + t^10 := by
  have e : 4 * r^10 + t^10 - 5 * t^2 * r^8 =
      (r^2 - t^2)^2 * (4 * r^6 + 3 * t^2 * r^4 + 2 * t^4 * r^2 + t^6) := by ring
  have h : 0 ≤ (r^2 - t^2)^2 * (4 * r^6 + 3 * t^2 * r^4 + 2 * t^4 * r^2 + t^6) := by positivity
  linarith

theorem c_mean (U : Finset V) (ρ : V → ℝ) (hρ : ∀ x ∈ U, 0 < ρ x) (t : ℝ) (ht : 0 < t)
    (hD : t^8 * (U.card:ℝ) = ∑ x ∈ U, ρ x^8) :
    (U.card:ℝ) * t^10 ≤ ∑ x ∈ U, ρ x^10 := by
  have h : ∑ x ∈ U, 5 * t^2 * ρ x^8 ≤ ∑ x ∈ U, (4 * ρ x^10 + t^10) :=
    sum_le_sum (fun x hx => c_tang (ρ x) t (hρ x hx).le ht.le)
  rw [← mul_sum, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, ← hD] at h
  have e : 5 * t^2 * (t^8 * (U.card:ℝ)) = 5 * ((U.card:ℝ) * t^10) := by ring
  linarith

theorem c_div (A B C N S : ℝ) (hA : 0 < A) (hB : 0 ≤ B) (hN : 0 ≤ N)
    (hc : A * B ≤ N * C) (h1 : C^2 ≤ S * A^2) : B^2 ≤ N^2 * S := by
  have h2 : (A * B)^2 ≤ (N * C)^2 := pow_le_pow_left₀ (mul_nonneg hA.le hB) hc 2
  have h3 : N^2 * C^2 ≤ N^2 * (S * A^2) := mul_le_mul_of_nonneg_left h1 (sq_nonneg N)
  have h4 : B^2 * A^2 ≤ (N^2 * S) * A^2 := by
    calc B^2 * A^2 = (A * B)^2 := by ring
      _ ≤ (N * C)^2 := h2
      _ = N^2 * C^2 := by ring
      _ ≤ N^2 * (S * A^2) := h3
      _ = (N^2 * S) * A^2 := by ring
  exact le_of_mul_le_mul_right h4 (by positivity)

theorem c_fin (N D t P δ : ℝ) (hN : 0 < N) (ht : 0 < t) (hδ : 0 ≤ δ) (hD : t^8 * N = D)
    (hP : N * t^10 ≤ P) (hP2 : P^2 ≤ N^2 * ((1+δ) * D)) : D^3 ≤ (1+δ)^2 * N^5 := by
  have h1 : (N * t^10)^2 ≤ P^2 := pow_le_pow_left₀ (by positivity) hP 2
  have h2 : t^12 * (N^2 * t^8) ≤ ((1+δ) * N) * (N^2 * t^8) := by
    calc t^12 * (N^2 * t^8) = (N * t^10)^2 := by ring
      _ ≤ P^2 := h1
      _ ≤ N^2 * ((1+δ) * D) := hP2
      _ = ((1+δ) * N) * (N^2 * t^8) := by rw [← hD]; ring
  have h3 : t^12 ≤ (1+δ) * N := le_of_mul_le_mul_right h2 (by positivity)
  have h4 : (t^12)^2 ≤ ((1+δ) * N)^2 := pow_le_pow_left₀ (by positivity) h3 2
  have h5 : N^3 * (t^12)^2 ≤ N^3 * ((1+δ) * N)^2 := mul_le_mul_of_nonneg_left h4 (by positivity)
  calc D^3 = N^3 * (t^12)^2 := by rw [← hD]; ring
    _ ≤ N^3 * ((1+δ) * N)^2 := h5
    _ = (1+δ)^2 * N^5 := by ring

/-- CHAIN: Chebyshev and the power mean inequality. -/
theorem chain (U : Finset V) (ρ : V → ℝ) (hρ : ∀ x ∈ U, 0 < ρ x) (S δ : ℝ) (hδ : 0 ≤ δ)
    (h1 : (∑ x ∈ U, ρ x^13)^2 ≤ S * (∑ x ∈ U, ρ x^3)^2)
    (h2 : S ≤ (1+δ) * ∑ x ∈ U, ρ x^8) :
    (∑ x ∈ U, ρ x^8)^3 ≤ (1+δ)^2 * (U.card:ℝ)^5 := by
  rcases U.eq_empty_or_nonempty with rfl | hne
  · simp
  have hN : (0:ℝ) < (U.card:ℝ) := by exact_mod_cast hne.card_pos
  have hA : 0 < ∑ x ∈ U, ρ x^3 := sum_pos (fun x hx => pow_pos (hρ x hx) 3) hne
  have hB : 0 ≤ ∑ x ∈ U, ρ x^10 := sum_nonneg (fun x hx => (pow_pos (hρ x hx) 10).le)
  have hDp : 0 < ∑ x ∈ U, ρ x^8 := sum_pos (fun x hx => pow_pos (hρ x hx) 8) hne
  obtain ⟨D, hDe⟩ : ∃ D : ℝ, D = ∑ x ∈ U, ρ x^8 := ⟨_, rfl⟩
  rw [← hDe] at h2 hDp ⊢
  have hq : 0 < D / (U.card:ℝ) := div_pos hDp hN
  obtain ⟨t, ht, ht8⟩ : ∃ t : ℝ, 0 < t ∧ t^8 = D / (U.card:ℝ) := by
    refine ⟨Real.sqrt (Real.sqrt (Real.sqrt (D / (U.card:ℝ)))), ?_, ?_⟩
    · exact Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hq))
    · have e : ∀ z : ℝ, z^8 = ((z^2)^2)^2 := fun z => by ring
      rw [e, Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt (Real.sqrt_nonneg _),
        Real.sq_sqrt hq.le]
  have hD : t^8 * (U.card:ℝ) = D := by
    rw [ht8]
    field_simp
  have hmean := c_mean U ρ hρ t ht (by rw [hD, hDe])
  have hch := c_cheb U ρ hρ
  have hdiv := c_div _ _ _ (U.card:ℝ) S hA hB hN.le hch h1
  have hP2 : (∑ x ∈ U, ρ x^10)^2 ≤ (U.card:ℝ)^2 * ((1+δ) * D) :=
    hdiv.trans (mul_le_mul_of_nonneg_left h2 (sq_nonneg _))
  exact c_fin (U.card:ℝ) D t _ δ hN ht hδ hD hmean hP2

theorem g_iso (x : V) (hx : d G x = 0) (u : V) : a G x u = 0 := by
  have h := (sum_eq_zero_iff_of_nonneg (fun u _ => a_nonneg G u x)).mp
    (by unfold d at hx; exact hx) u (mem_univ _)
  rw [a_symm]
  exact h

theorem g_adj_pos (x y : V) (hxy : G.Adj x y) : 0 < d G x := by
  have h1 : a G y x = 1 := by unfold a; rw [if_pos hxy.symm]
  have h2 : a G y x ≤ d G x := by
    unfold d
    exact single_le_sum (fun u _ => a_nonneg G u x) (mem_univ y)
  linarith

/-- GLOBAL: the weighted count of closed walks of length four. -/
theorem global (ρ : V → ℝ) (δ : ℝ) (hδ : 0 ≤ δ)
    (hρ : ∀ x, 0 < d G x → 0 < ρ x ∧ ρ x ^ 8 = d G x)
    (hloc : ∀ x y, G.Adj x y → w3 G x y ≤ (1+δ) * (ρ x * ρ y)^6) :
    (∑ x, d G x)^3 ≤ (1+δ)^2 * (Fintype.card V : ℝ)^5 := by
  obtain ⟨U, hU⟩ : ∃ U : Finset V, U = univ.filter (fun x => 0 < d G x) := ⟨_, rfl⟩
  have memU : ∀ x, x ∈ U ↔ 0 < d G x := by
    intro x
    rw [hU, mem_filter]
    simp
  have notU : ∀ x, x ∉ U → d G x = 0 := by
    intro x hx
    have h := d_nonneg G x
    by_contra hne
    exact hx ((memU x).mpr (lt_of_le_of_ne h (Ne.symm hne)))
  obtain ⟨g, hg⟩ : ∃ g : V → ℝ, ∀ x, g x = if 0 < d G x then (ρ x^3)⁻¹ else 0 :=
    ⟨fun x => if 0 < d G x then (ρ x^3)⁻¹ else 0, fun _ => rfl⟩
  have gU : ∀ x ∈ U, g x = (ρ x^3)⁻¹ := by
    intro x hx
    rw [hg, if_pos ((memU x).mp hx)]
  have gpos : ∀ x ∈ U, 0 < g x := by
    intro x hx
    rw [gU x hx]
    exact inv_pos.mpr (pow_pos (hρ x ((memU x).mp hx)).1 3)
  have gnn : ∀ x, 0 ≤ g x := by
    intro x
    by_cases hx : x ∈ U
    · exact (gpos x hx).le
    · rw [hg, if_neg (fun h => hx ((memU x).mpr h))]
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = ∑ x, ∑ y, a G x y * (g x)^2 * (g y)^2 * w3 G x y := ⟨_, rfl⟩
  have hwalk := walk_cs G g gnn
  rw [← hS] at hwalk
  have hh0 : ∀ x y, x ∉ U → hh G g x y = 0 := by
    intro x y hx
    unfold hh
    apply sum_eq_zero
    intro u _
    rw [g_iso G x (notU x hx) u]
    ring
  have hh0' : ∀ x y, y ∉ U → hh G g x y = 0 := by
    intro x y hy
    unfold hh
    apply sum_eq_zero
    intro u _
    have h : a G u y = 0 := by
      rw [a_symm]
      exact g_iso G y (notU y hy) u
    rw [h]
    ring
  have e1 : ∑ x ∈ U, ∑ y ∈ U, hh G g x y = ∑ u ∈ U, ρ u^13 := by
    have s1 : ∑ x ∈ U, ∑ y ∈ U, hh G g x y = ∑ x, ∑ y, hh G g x y :=
      (sum_congr rfl (fun x _ => sum_subset (subset_univ U) (fun y _ hy => hh0' x y hy))).trans
        (sum_subset (subset_univ U) (fun x _ hx => sum_eq_zero (fun y _ => hh0 x y hx)))
    have s2 : ∑ u ∈ U, g u * (d G u)^2 = ∑ u, g u * (d G u)^2 :=
      sum_subset (subset_univ U) (fun u _ hu => by rw [notU u hu]; ring)
    rw [s1, hh_sum, ← s2]
    refine sum_congr rfl (fun u hu => ?_)
    obtain ⟨hp, h8⟩ := hρ u ((memU u).mp hu)
    rw [gU u hu, ← h8]
    field_simp
  have e2 : ∑ x ∈ U, ∑ y ∈ U, g x * g y * (hh G g x y)^2 ≤ S := by
    have t0 : ∀ x y, 0 ≤ g x * g y * (hh G g x y)^2 := fun x y =>
      mul_nonneg (mul_nonneg (gnn x) (gnn y)) (sq_nonneg _)
    have s1 : ∑ x ∈ U, ∑ y ∈ U, g x * g y * (hh G g x y)^2 ≤
        ∑ x ∈ U, ∑ y, g x * g y * (hh G g x y)^2 :=
      sum_le_sum (fun x _ => sum_le_sum_of_subset_of_nonneg (subset_univ U) (fun y _ _ => t0 x y))
    have s2 : ∑ x ∈ U, ∑ y, g x * g y * (hh G g x y)^2 ≤
        ∑ x, ∑ y, g x * g y * (hh G g x y)^2 :=
      sum_le_sum_of_subset_of_nonneg (subset_univ U)
        (fun x _ _ => sum_nonneg (fun y _ => t0 x y))
    linarith
  have e3 : ∑ x ∈ U, (g x)⁻¹ = ∑ x ∈ U, ρ x^3 :=
    sum_congr rfl (fun x hx => by rw [gU x hx, inv_inv])
  have hcs := cs_pairs U g gpos (hh G g)
  rw [e1, e3] at hcs
  have h1 : (∑ x ∈ U, ρ x^13)^2 ≤ S * (∑ x ∈ U, ρ x^3)^2 :=
    hcs.trans (mul_le_mul_of_nonneg_right e2 (sq_nonneg _))
  have hD : ∑ x, d G x = ∑ x ∈ U, ρ x^8 := by
    have s2 : ∑ u ∈ U, d G u = ∑ u, d G u :=
      sum_subset (subset_univ U) (fun u _ hu => notU u hu)
    rw [← s2]
    exact sum_congr rfl (fun u hu => (hρ u ((memU u).mp hu)).2.symm)
  have h2 : S ≤ (1+δ) * ∑ x ∈ U, ρ x^8 := by
    rw [← hD, hS]
    have pt : ∀ x y, a G x y * (g x)^2 * (g y)^2 * w3 G x y ≤ (1+δ) * a G x y := by
      intro x y
      by_cases hxy : G.Adj x y
      · have hx := g_adj_pos G x y hxy
        have hy := g_adj_pos G y x hxy.symm
        obtain ⟨px, _⟩ := hρ x hx
        obtain ⟨py, _⟩ := hρ y hy
        have ha : a G x y = 1 := by unfold a; rw [if_pos hxy]
        rw [ha, gU x ((memU x).mpr hx), gU y ((memU y).mpr hy)]
        have hl := hloc x y hxy
        have hc : (0:ℝ) ≤ ((ρ x^3)⁻¹)^2 * ((ρ y^3)⁻¹)^2 := by positivity
        have h3 := mul_le_mul_of_nonneg_left hl hc
        have h4 : ((ρ x^3)⁻¹)^2 * ((ρ y^3)⁻¹)^2 * ((1+δ) * (ρ x * ρ y)^6) = 1+δ := by
          field_simp
        nlinarith
      · have ha : a G x y = 0 := by unfold a; rw [if_neg hxy]
        rw [ha]
        simp
    calc ∑ x, ∑ y, a G x y * (g x)^2 * (g y)^2 * w3 G x y
        ≤ ∑ x, ∑ y, (1+δ) * a G x y := sum_le_sum (fun x _ => sum_le_sum (fun y _ => pt x y))
      _ = (1+δ) * ∑ x, d G x := by
          rw [mul_sum]
          refine sum_congr rfl (fun x _ => ?_)
          rw [← mul_sum, d_eq']
  have hch := chain U ρ (fun x hx => (hρ x ((memU x).mp hx)).1) S δ hδ h1 h2
  rw [hD]
  refine hch.trans ?_
  have hc : (U.card:ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast card_le_univ U
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hc 5) (by positivity)

/-- The eighth root. -/
noncomputable def rt8 (t : ℝ) : ℝ := Real.sqrt (Real.sqrt (Real.sqrt t))

theorem rt8_pos (t : ℝ) (ht : 0 < t) : 0 < rt8 t :=
  Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr ht))

theorem rt8_pow (t : ℝ) (ht : 0 ≤ t) : rt8 t ^ 8 = t := by
  unfold rt8
  have h1 : Real.sqrt (Real.sqrt (Real.sqrt t)) ^ 2 = Real.sqrt (Real.sqrt t) :=
    Real.sq_sqrt (Real.sqrt_nonneg _)
  have h2 : Real.sqrt (Real.sqrt t) ^ 2 = Real.sqrt t := Real.sq_sqrt (Real.sqrt_nonneg _)
  have h3 : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht
  calc Real.sqrt (Real.sqrt (Real.sqrt t)) ^ 8
      = ((Real.sqrt (Real.sqrt (Real.sqrt t)) ^ 2) ^ 2) ^ 2 := by ring
    _ = t := by rw [h1, h2, h3]

theorem f_root (n : ℕ) (hn : 1 ≤ n) :
    ∃ z : ℝ, 0 < z ∧ z^24 = (n:ℝ) ∧ z^40 = (n:ℝ)^(5/3:ℝ) := by
  have npos : (0:ℝ) < n := by exact_mod_cast hn
  refine ⟨(n:ℝ)^(1/24:ℝ), Real.rpow_pos_of_pos npos _, ?_, ?_⟩
  · rw [← Real.rpow_natCast, ← Real.rpow_mul npos.le]
    norm_num
  · rw [← Real.rpow_natCast, ← Real.rpow_mul npos.le]
    congr 1
    norm_num

theorem f_loc (rx ry z C W : ℝ) (hz : 0 < z) (hrx : 0 < rx) (hry : 0 < ry) (hC : 0 ≤ C)
    (hx1 : z^12 ≤ rx^8) (hx2 : rx^8 ≤ z^24) (hy1 : z^12 ≤ ry^8) (hy2 : ry^8 ≤ z^24)
    (h1 : W ≤ rx^8 * ry^4 + C * (rx^8 + ry^8)) (h2 : W ≤ ry^8 * rx^4 + C * (rx^8 + ry^8)) :
    W ≤ (1 + 2*C/z^3) * (rx*ry)^6 := by
  have ax : rx ≤ z^3 :=
    (pow_le_pow_iff_left₀ hrx.le (by positivity) (by norm_num : (8:ℕ) ≠ 0)).mp
      (by rw [← pow_mul]; exact hx2)
  have ay : ry ≤ z^3 :=
    (pow_le_pow_iff_left₀ hry.le (by positivity) (by norm_num : (8:ℕ) ≠ 0)).mp
      (by rw [← pow_mul]; exact hy2)
  have bx : z^3 ≤ rx^2 :=
    (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num : (4:ℕ) ≠ 0)).mp
      (by rw [← pow_mul, ← pow_mul]; exact hx1)
  have by' : z^3 ≤ ry^2 :=
    (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num : (4:ℕ) ≠ 0)).mp
      (by rw [← pow_mul, ← pow_mul]; exact hy1)
  have z3 : 0 < z^3 := by positivity
  have x2 : rx^2 ≤ (z^3)^2 := pow_le_pow_left₀ hrx.le ax 2
  have y2 : ry^2 ≤ (z^3)^2 := pow_le_pow_left₀ hry.le ay 2
  have x6 : (z^3)^3 ≤ (rx^2)^3 := pow_le_pow_left₀ z3.le bx 3
  have y6 : (z^3)^3 ≤ (ry^2)^3 := pow_le_pow_left₀ z3.le by' 3
  -- rx^8 * z^3 ≤ (rx*ry)^6
  have kx : rx^8 * z^3 ≤ (rx*ry)^6 := by
    have h : rx^2 * z^3 ≤ (ry^2)^3 := by
      calc rx^2 * z^3 ≤ (z^3)^2 * z^3 := mul_le_mul_of_nonneg_right x2 z3.le
        _ = (z^3)^3 := by ring
        _ ≤ (ry^2)^3 := y6
    calc rx^8 * z^3 = rx^6 * (rx^2 * z^3) := by ring
      _ ≤ rx^6 * (ry^2)^3 := mul_le_mul_of_nonneg_left h (by positivity)
      _ = (rx*ry)^6 := by ring
  have ky : ry^8 * z^3 ≤ (rx*ry)^6 := by
    have h : ry^2 * z^3 ≤ (rx^2)^3 := by
      calc ry^2 * z^3 ≤ (z^3)^2 * z^3 := mul_le_mul_of_nonneg_right y2 z3.le
        _ = (z^3)^3 := by ring
        _ ≤ (rx^2)^3 := x6
    calc ry^8 * z^3 = ry^6 * (ry^2 * z^3) := by ring
      _ ≤ ry^6 * (rx^2)^3 := mul_le_mul_of_nonneg_left h (by positivity)
      _ = (rx*ry)^6 := by ring
  have kx' : rx^8 ≤ (rx*ry)^6 / z^3 := by rw [le_div_iff₀ z3]; exact kx
  have ky' : ry^8 ≤ (rx*ry)^6 / z^3 := by rw [le_div_iff₀ z3]; exact ky
  have hsum : C * (rx^8 + ry^8) ≤ 2*C/z^3 * (rx*ry)^6 := by
    have h := mul_le_mul_of_nonneg_left (add_le_add kx' ky') hC
    have e : C * ((rx*ry)^6 / z^3 + (rx*ry)^6 / z^3) = 2*C/z^3 * (rx*ry)^6 := by ring
    linarith
  have main : min (rx^8 * ry^4) (ry^8 * rx^4) ≤ (rx*ry)^6 := by
    rcases le_total rx ry with h | h
    · have h2' : rx^2 ≤ ry^2 := pow_le_pow_left₀ hrx.le h 2
      refine (min_le_left _ _).trans ?_
      calc rx^8 * ry^4 = rx^6 * ry^4 * rx^2 := by ring
        _ ≤ rx^6 * ry^4 * ry^2 := mul_le_mul_of_nonneg_left h2' (by positivity)
        _ = (rx*ry)^6 := by ring
    · have h2' : ry^2 ≤ rx^2 := pow_le_pow_left₀ hry.le h 2
      refine (min_le_right _ _).trans ?_
      calc ry^8 * rx^4 = ry^6 * rx^4 * ry^2 := by ring
        _ ≤ ry^6 * rx^4 * rx^2 := mul_le_mul_of_nonneg_left h2' (by positivity)
        _ = (rx*ry)^6 := by ring
  have hW : W ≤ min (rx^8 * ry^4) (ry^8 * rx^4) + C * (rx^8 + ry^8) := by
    rcases min_choice (rx^8 * ry^4) (ry^8 * rx^4) with h | h <;> rw [h] <;> assumption
  have e : (1 + 2*C/z^3) * (rx*ry)^6 = (rx*ry)^6 + 2*C/z^3 * (rx*ry)^6 := by ring
  linarith

theorem f_fin (D D' z C ε δ : ℝ) (hz : 0 < z) (hδ : δ = 2*C/z^3) (hC : 0 ≤ C)
    (h1 : D'^3 ≤ (1+δ)^2 * (z^24)^5) (hD' : 0 ≤ D') (h2 : D ≤ D' + 2 * z^12 * z^24)
    (hzbig : (2*C + 2)/ε ≤ z) (hz1 : 1 ≤ z) (hε : 0 < ε) : D ≤ (1+ε) * z^40 := by
  have hδ0 : 0 ≤ δ := by rw [hδ]; positivity
  have a1 : D'^3 ≤ ((1+δ) * z^40)^3 := by
    have e : ((1+δ) * z^40)^3 = (1+δ) * ((1+δ)^2 * (z^24)^5) := by ring
    rw [e]
    have h0 : 0 ≤ (1+δ)^2 * (z^24)^5 := by positivity
    nlinarith
  have a2 : D' ≤ (1+δ) * z^40 :=
    (pow_le_pow_iff_left₀ hD' (by positivity) (by norm_num : (3:ℕ) ≠ 0)).mp a1
  have a3 : δ * z^40 = 2*C*z^37 := by
    rw [hδ]
    field_simp
  have a4 : (2*C+2) ≤ ε * z := by
    rw [div_le_iff₀ hε] at hzbig
    linarith
  have z37 : 0 < z^37 := by positivity
  have a5 : (2*C+2) * z^37 ≤ ε * z * z^37 := mul_le_mul_of_nonneg_right a4 z37.le
  have a6 : z^36 ≤ z^37 := pow_le_pow_right₀ hz1 (by norm_num)
  have a7 : z^38 ≤ z^40 := pow_le_pow_right₀ hz1 (by norm_num)
  have a8 : ε * z^38 ≤ ε * z^40 := mul_le_mul_of_nonneg_left a7 hε.le
  have e1 : 2 * z^12 * z^24 = 2 * z^36 := by ring
  have e2 : ε * z * z^37 = ε * z^38 := by ring
  nlinarith

set_option maxHeartbeats 1000000 in
/-- FINAL. -/
theorem final (s : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (extremalNumber n (Eg s) : ℝ) ≤ (1+ε)*(1/2)*(n:ℝ)^(5/3:ℝ) := by
  obtain ⟨C, hCe⟩ : ∃ C : ℝ, C = ((4*s : ℕ):ℝ) + 2 := ⟨_, rfl⟩
  have hC0 : 0 ≤ C := by rw [hCe]; positivity
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop ⌈((2*C+2)/ε)^24⌉₊] with n hn1 hn2
  obtain ⟨z, hz, hz24, hz40⟩ := f_root n hn1
  have npos : (0:ℝ) < n := by exact_mod_cast hn1
  have hz1 : 1 ≤ z := by
    by_contra h
    push Not at h
    have h3 : z^24 < 1 := pow_lt_one₀ hz.le h (by norm_num)
    have h4 : (1:ℝ) ≤ n := by exact_mod_cast hn1
    linarith
  have hzbig : (2*C+2)/ε ≤ z := by
    have h1 : ((2*C+2)/ε)^24 ≤ (n:ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hn2)
    rw [← hz24] at h1
    exact (pow_le_pow_iff_left₀ (by positivity) hz.le (by norm_num : (24:ℕ) ≠ 0)).mp h1
  rw [← hz40]
  have key : ∀ G : SimpleGraph (Fin n), (Eg s).Free G → (∑ x, d G x) ≤ (1+ε) * z^40 := by
    intro G hfree
    have cardn : (Fintype.card (Fin n) : ℝ) = n := by simp
    obtain ⟨G', hle, hdeg, hloss⟩ := peel G (z^12) (by positivity)
    rw [cardn, ← hz24] at hloss
    have hfree' : (Eg s).Free G' := fun hc => hfree (hc.trans (IsContained.of_le hle))
    have hcov := cove_of_free G' s hfree'
    have hdn : ∀ x, d G' x ≤ z^24 := by
      intro x
      have h := d_le_card G' x
      rw [cardn, ← hz24] at h
      exact h
    have hρ : ∀ x, 0 < d G' x → 0 < rt8 (d G' x) ∧ rt8 (d G' x)^8 = d G' x :=
      fun x hx => ⟨rt8_pos _ hx, rt8_pow _ hx.le⟩
    have hmin : ∀ x, 0 < d G' x → z^12 ≤ d G' x := by
      intro x hx
      rcases hdeg x with h | h
      · linarith
      · exact h
    have hloc : ∀ x y, G'.Adj x y →
        w3 G' x y ≤ (1 + 2*C/z^3) * (rt8 (d G' x) * rt8 (d G' y))^6 := by
      intro x y hxy
      have dx := g_adj_pos G' x y hxy
      have dy := g_adj_pos G' y x hxy.symm
      obtain ⟨px, ex⟩ := hρ x dx
      obtain ⟨py, ey⟩ := hρ y dy
      obtain ⟨l1, l2⟩ := local3 G' (4*s) hcov x y hxy (rt8 (d G' x)^4) (rt8 (d G' y)^4)
        (by positivity) (by rw [← pow_mul]; exact ex) (by positivity) (by rw [← pow_mul]; exact ey)
      rw [← hCe] at l1 l2
      refine f_loc (rt8 (d G' x)) (rt8 (d G' y)) z C _ hz px py hC0 ?_ ?_ ?_ ?_ ?_ ?_
      · rw [ex]; exact hmin x dx
      · rw [ex]; exact hdn x
      · rw [ey]; exact hmin y dy
      · rw [ey]; exact hdn y
      · rw [ex, ey]; exact l1
      · rw [ex, ey]; exact l2
    have hδ0 : 0 ≤ 2*C/z^3 := by positivity
    have hg := global G' (fun x => rt8 (d G' x)) (2*C/z^3) hδ0 hρ hloc
    rw [cardn, ← hz24] at hg
    exact f_fin (∑ x, d G x) (∑ x, d G' x) z C ε (2*C/z^3) hz rfl hC0 hg
      (sum_nonneg (fun x _ => d_nonneg G' x)) hloss hzbig hz1 hε
  have hnn : (0:ℝ) ≤ (1+ε)*(1/2)*z^40 := by positivity
  have main := (extremalNumber_le_iff_of_nonneg (V := Fin n) (Eg s) hnn).mpr (by
    intro G _ hG
    have h1 := key G hG
    have h2 : (∑ x, d G x) = 2 * (G.edgeFinset.card : ℝ) := by
      have h3 := G.sum_degrees_eq_twice_card_edges
      have h4 : ∑ x, d G x = ((∑ x, G.degree x : ℕ) : ℝ) := by
        push_cast
        refine sum_congr rfl (fun x _ => ?_)
        rw [d_eq_degree]
        congr!
      rw [h4, h3]
      push_cast
      rfl
    linarith)
  simpa using main

end E713E

theorem OMA.solution : OMA.R_Erdos713_erdos_713_parts_i_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1.H1 :=
  fun s _ ε hε => E713E.final s ε hε
