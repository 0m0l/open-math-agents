import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1

/-! Count each edge between parts once and compute the cost of four constant weights. -/

open scoped BigOperators Classical
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro V _ G p n s B hp4 hp hcut
  classical
  have partMass {V : Type} [Fintype V] (p : V → ℕ) (w : ℕ → ℚ)
      (h : ∀ x, p x < 4) :
      (∑ x, w (p x)) = ∑ i : Fin 4, (({x | p x = i} : Set V).ncard : ℚ) * w i := by
    classical
    have hterm (x : V) : w (p x) = ∑ i : Fin 4, if p x = i.val then w i else 0 := by
      rw [Finset.sum_eq_single (⟨p x, h x⟩ : Fin 4)]
      · simp
      · intro i _ hi
        have hne : p x ≠ i.val := fun he => hi (Fin.ext he.symm)
        simp [hne]
      · simp
    simp_rw [hterm]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_filter]
    have heq : ({x | p x = i.val} : Set V).toFinset = Finset.univ.filter (fun x => p x = i.val) := by
      ext x
      simp
    simp [Set.ncard_eq_toFinset_card', heq, nsmul_eq_mul]

  have partCost {V : Type} [Fintype V] (G : SimpleGraph V) (p : V → ℕ)
      (w : ℕ → ℚ) (h : ∀ x, p x < 4) :
      (∑ x, ∑ y, if G.Adj x y then w (p x)*w (p y) else 0) =
        ∑ i : Fin 4, ∑ j : Fin 4,
          (∑ x, ∑ y, if p x = i ∧ p y = j ∧ G.Adj x y then (1:ℚ) else 0) * (w i*w j) := by
    classical
    have hterm (x y : V) : (if G.Adj x y then w (p x)*w (p y) else 0) =
        ∑ i : Fin 4, ∑ j : Fin 4,
          (if p x = i.val ∧ p y = j.val ∧ G.Adj x y then (1:ℚ) else 0)*(w i*w j) := by
      rw [Finset.sum_eq_single (⟨p x, h x⟩ : Fin 4)]
      · rw [Finset.sum_eq_single (⟨p y, h y⟩ : Fin 4)]
        · by_cases ha : G.Adj x y <;> simp [ha]
        · intro j _ hj
          have hn : p y ≠ j.val := fun he => hj (Fin.ext he.symm)
          simp [hn]
        · simp
      · intro i _ hi
        have hn : p x ≠ i.val := fun he => hi (Fin.ext he.symm)
        simp [hn]
      · simp
    simp_rw [hterm]
    simp_rw [Finset.sum_comm (s := (Finset.univ : Finset V))
      (t := (Finset.univ : Finset (Fin 4)))]
    simp_rw [← Finset.sum_mul]

  have pairSymm {V : Type} [Fintype V] (G : SimpleGraph V) (p : V → ℕ) (i j : ℕ) :
      (∑ x, ∑ y, if p x = i ∧ p y = j ∧ G.Adj x y then (1:ℚ) else 0) =
        (∑ x, ∑ y, if p x = j ∧ p y = i ∧ G.Adj x y then (1:ℚ) else 0) := by
    rw [Finset.sum_comm]
    simp only [G.adj_comm, and_left_comm]

  have pairZero {V : Type} [Fintype V] (G : SimpleGraph V) (p : V → ℕ)
      (hp : ∀ x y, G.Adj x y → p x ≠ p y) (i : ℕ) :
      (∑ x, ∑ y, if p x = i ∧ p y = i ∧ G.Adj x y then (1:ℚ) else 0) = 0 := by
    classical
    apply Finset.sum_eq_zero
    intro x _
    apply Finset.sum_eq_zero
    intro y _
    split
    · rename_i h
      exact (hp x y h.2.2 (h.1.trans h.2.1.symm)).elim
    · rfl
  have hdiag (i : ℕ) : B i i = 0 := pairZero G p hp i
  have hsym (i j : ℕ) : B i j = B j i := pairSymm G p i j
  have hcost (w : ℕ → ℚ) :
      (∑ x, ∑ y, if G.Adj x y then w (p x)*w (p y) else 0) =
      2*(B 0 1*w 0*w 1+B 0 2*w 0*w 2+B 0 3*w 0*w 3+
        B 1 2*w 1*w 2+B 1 3*w 1*w 3+B 2 3*w 2*w 3) := by
    have h := partCost G p w hp4
    change _ = (∑ i : Fin 4, ∑ j : Fin 4, B i.val j.val * (w i.val*w j.val)) at h
    rw [h]
    simp [Fin.sum_univ_four, hdiag]
    rw [hsym 1 0, hsym 2 0, hsym 2 1, hsym 3 0, hsym 3 1, hsym 3 2]
    ring
  have hadj : (∑ x : V, ∑ y : V, if G.Adj x y then (1:ℚ) else 0) = 2 * (G.edgeSet.ncard:ℚ) := by
    have hnats : (∑ x : V, ∑ y : V, if G.Adj x y then (1:ℕ) else 0) = 2 * G.edgeSet.ncard := by
      rw [two_mul_edgeSet_ncard G]
      apply Finset.sum_congr rfl
      intro x _
      rw [ncard_neighborSet_eq_card_filter G x, ← Finset.sum_filter]
      simp
    exact_mod_cast hnats
  constructor
  · have h := hcost (fun _ => 1)
    simp only [mul_one] at h
    rw [hadj] at h
    linarith only [h]
  · intro a b c d ha hb hc hd hm
    let w : ℕ → ℚ := fun i => if i = 0 then a else if i = 1 then b else if i = 2 then c else d
    have hw (i : ℕ) : 0 ≤ w i ∧ w i ≤ 1 := by
      by_cases h0 : i = 0
      · simpa [w, h0] using ha
      by_cases h1 : i = 1
      · simpa [w, h0, h1] using hb
      by_cases h2 : i = 2
      · simpa [w, h0, h1, h2] using hc
      · simpa [w, h0, h1, h2] using hd
    have hmass := partMass p w hp4
    change _ = (∑ i : Fin 4, (s i.val:ℚ)*w i.val) at hmass
    have h := hcut w hw (by rw [hmass]; simpa [Fin.sum_univ_four, w] using hm)
    rw [hcost] at h
    simp [w] at h
    linarith only [h]
