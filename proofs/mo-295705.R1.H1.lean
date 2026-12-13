import OMAReductions.R_mo_295705_R1

/-!
Proof of `mo-295705.R1.H1`:
for any balanced bipartite graph `E ⊆ V₁ × V₂` with `|V₁| = |V₂| = k` and `|E| = m ≤ k^2 / 2`,
the sum-of-squares identity
  `0 ≤ ∑ i, ∑ j, (k^2 * A i j - k * d₁ i - k * d₂ j + m)^2`
yields `∑ e ∈ E, (d₁ e.1 + d₂ e.2) ≤ k * m + m^2 / k ≤ (3 / 2) * k * m = (1 - 1/4) * (2k) * m`.
-/

open OMA.S_mo_295705

theorem OMA.solution : OMA.R_mo_295705_R1.H1 := by
  refine ⟨by norm_num, ?_⟩
  intro V₁ V₂ _ _ _ _ E hcard hE
  set k : ℝ := (Fintype.card V₁ : ℝ)
  have hk2 : (Fintype.card V₂ : ℝ) = k := by dsimp only [k]; exact_mod_cast hcard.symm
  set m : ℝ := (E.card : ℝ)
  let d₁ : V₁ → ℝ := fun i => ((E.filter fun f => f.1 = i).card : ℝ)
  let d₂ : V₂ → ℝ := fun j => ((E.filter fun f => f.2 = j).card : ℝ)
  let A : V₁ → V₂ → ℝ := fun i j => if (i, j) ∈ E then 1 else 0
  have hd₁_eq : ∀ i : V₁, d₁ i = ∑ j : V₂, A i j := by
    intro i
    dsimp only [d₁, A]
    have hcard_eq : (E.filter fun f => f.1 = i).card =
        ((Finset.univ : Finset V₂).filter fun j => (i, j) ∈ E).card := by
      refine Finset.card_bij (fun f _ => f.2) ?_ ?_ ?_
      · intro f hf
        obtain ⟨hfE, hf1⟩ := Finset.mem_filter.mp hf
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [← hf1]⟩
      · intro f₁ hf₁ f₂ hf₂ heq
        have h1 := (Finset.mem_filter.mp hf₁).2
        have h2 := (Finset.mem_filter.mp hf₂).2
        exact Prod.ext (h1.trans h2.symm) heq
      · intro j hj
        exact ⟨(i, j), Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hj).2, rfl⟩, rfl⟩
    rw [hcard_eq, Finset.card_filter]
    push_cast
    rfl
  have hd₂_eq : ∀ j : V₂, d₂ j = ∑ i : V₁, A i j := by
    intro j
    dsimp only [d₂, A]
    have hcard_eq : (E.filter fun f => f.2 = j).card =
        ((Finset.univ : Finset V₁).filter fun i => (i, j) ∈ E).card := by
      refine Finset.card_bij (fun f _ => f.1) ?_ ?_ ?_
      · intro f hf
        obtain ⟨hfE, hf2⟩ := Finset.mem_filter.mp hf
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [← hf2]⟩
      · intro f₁ hf₁ f₂ hf₂ heq
        have h1 := (Finset.mem_filter.mp hf₁).2
        have h2 := (Finset.mem_filter.mp hf₂).2
        exact Prod.ext heq (h1.trans h2.symm)
      · intro i hi
        exact ⟨(i, j), Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).2, rfl⟩, rfl⟩
    rw [hcard_eq, Finset.card_filter]
    push_cast
    rfl
  have hsum_d₁ : ∑ i : V₁, d₁ i = m := by
    have h := Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (s := E) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)
    have h' : (E.card : ℝ) = ∑ i : V₁, ((E.filter fun f => f.1 = i).card : ℝ) := by
      exact_mod_cast h
    exact h'.symm
  have hsum_d₂ : ∑ j : V₂, d₂ j = m := by
    have h := Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (s := E) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)
    have h' : (E.card : ℝ) = ∑ j : V₂, ((E.filter fun f => f.2 = j).card : ℝ) := by
      exact_mod_cast h
    exact h'.symm
  have hsum_A : ∑ i : V₁, ∑ j : V₂, A i j = m := by
    simp_rw [← hd₁_eq]
    exact hsum_d₁
  have hsum_Asq : ∑ i : V₁, ∑ j : V₂, (A i j) ^ 2 = m := by
    have hsq : ∀ i j, (A i j) ^ 2 = A i j := by
      intro i j; dsimp only [A]; split_ifs <;> norm_num
    simp_rw [hsq]
    exact hsum_A
  have hsum_Ad₁ : ∑ i : V₁, ∑ j : V₂, A i j * d₁ i = ∑ i : V₁, (d₁ i) ^ 2 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_mul, ← hd₁_eq i, sq]
  have hsum_Ad₂ : ∑ i : V₁, ∑ j : V₂, A i j * d₂ j = ∑ j : V₂, (d₂ j) ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_mul, ← hd₂_eq j, sq]
  have hsum_d₁sq : ∑ i : V₁, ∑ _j : V₂, (d₁ i) ^ 2 = k * ∑ i : V₁, (d₁ i) ^ 2 := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hk2, ← Finset.mul_sum]
  have hsum_d₂sq : ∑ _i : V₁, ∑ j : V₂, (d₂ j) ^ 2 = k * ∑ j : V₂, (d₂ j) ^ 2 := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; rfl
  have hsum_d₁' : ∑ i : V₁, ∑ _j : V₂, d₁ i = k * m := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hk2, ← Finset.mul_sum, hsum_d₁]
  have hsum_d₂' : ∑ _i : V₁, ∑ j : V₂, d₂ j = k * m := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hsum_d₂]; rfl
  have hsum_one : ∑ _i : V₁, ∑ _j : V₂, (1 : ℝ) = k ^ 2 := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hk2, sq]; rfl
  have hsos : 0 ≤ ∑ i : V₁, ∑ j : V₂, (k ^ 2 * A i j - k * d₁ i - k * d₂ j + m) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hexpand : ∑ i : V₁, ∑ j : V₂, (k ^ 2 * A i j - k * d₁ i - k * d₂ j + m) ^ 2 =
      k ^ 4 * m - k ^ 3 * (∑ i : V₁, (d₁ i) ^ 2 + ∑ j : V₂, (d₂ j) ^ 2) + k ^ 2 * m ^ 2 := by
    have hterm : ∀ i j, (k ^ 2 * A i j - k * d₁ i - k * d₂ j + m) ^ 2 =
        k ^ 4 * (A i j) ^ 2 + k ^ 2 * (d₁ i) ^ 2 + k ^ 2 * (d₂ j) ^ 2 + m ^ 2 * 1
        - 2 * k ^ 3 * (A i j * d₁ i) - 2 * k ^ 3 * (A i j * d₂ j)
        + 2 * k ^ 2 * m * A i j + 2 * k ^ 2 * (d₁ i * d₂ j)
        - 2 * k * m * d₁ i - 2 * k * m * d₂ j := fun i j => by ring
    simp_rw [hterm]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hsum_Asq, hsum_d₁sq, hsum_d₂sq, hsum_one, hsum_Ad₁, hsum_Ad₂, hsum_A,
      hsum_d₁', hsum_d₂', hsum_d₂, ← Finset.sum_mul, hsum_d₁]
    ring
  have hkey : k ^ 3 * (∑ i : V₁, (d₁ i) ^ 2 + ∑ j : V₂, (d₂ j) ^ 2) ≤ k ^ 4 * m + k ^ 2 * m ^ 2 := by
    linarith
  have hlhs_eq :
      (∑ e ∈ E, (((E.filter fun f => f.1 = e.1).card + (E.filter fun f => f.2 = e.2).card : ℕ) : ℝ)) =
        ∑ i : V₁, (d₁ i) ^ 2 + ∑ j : V₂, (d₂ j) ^ 2 := by
    have hsplit :
        (∑ e ∈ E, (((E.filter fun f => f.1 = e.1).card + (E.filter fun f => f.2 = e.2).card : ℕ) : ℝ)) =
          (∑ e ∈ E, d₁ e.1) + (∑ e ∈ E, d₂ e.2) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun e _ => ?_
      push_cast
      rfl
    rw [hsplit]
    have h1 : ∑ e ∈ E, d₁ e.1 = ∑ i : V₁, (d₁ i) ^ 2 := by
      have hf := Finset.sum_fiberwise_of_maps_to (s := E) (t := Finset.univ) (g := Prod.fst)
        (f := fun e => d₁ e.1) (fun _ _ => Finset.mem_univ _)
      rw [← hf]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hcon : ∑ e ∈ E.filter (fun x => x.1 = i), d₁ e.1 =
          ∑ _e ∈ E.filter (fun x => x.1 = i), d₁ i :=
        Finset.sum_congr rfl fun e he => by rw [(Finset.mem_filter.mp he).2]
      rw [hcon, Finset.sum_const, nsmul_eq_mul, sq]
    have h2 : ∑ e ∈ E, d₂ e.2 = ∑ j : V₂, (d₂ j) ^ 2 := by
      have hf := Finset.sum_fiberwise_of_maps_to (s := E) (t := Finset.univ) (g := Prod.snd)
        (f := fun e => d₂ e.2) (fun _ _ => Finset.mem_univ _)
      rw [← hf]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hcon : ∑ e ∈ E.filter (fun x => x.2 = j), d₂ e.2 =
          ∑ _e ∈ E.filter (fun x => x.2 = j), d₂ j :=
        Finset.sum_congr rfl fun e he => by rw [(Finset.mem_filter.mp he).2]
      rw [hcon, Finset.sum_const, nsmul_eq_mul, sq]
    rw [h1, h2]
  rw [hlhs_eq, hk2]
  by_cases hk0 : Fintype.card V₁ = 0
  · have hE0 : E = ∅ := by
      have : IsEmpty V₁ := Fintype.card_eq_zero_iff.mp hk0
      exact Finset.eq_empty_of_isEmpty E
    subst hE0
    have hk_zero : k = 0 := by simp [k, hk0]
    simp [d₁, d₂, hk_zero]
  · have hk_pos : (0 : ℝ) < k := by dsimp only [k]; exact_mod_cast Nat.pos_of_ne_zero hk0
    have hE' : m ≤ k ^ 2 / 2 := by
      simpa [k, hk2, m, sq] using hE
    have hm_nn : 0 ≤ m := Nat.cast_nonneg _
    have hbound : k ^ 4 * m + k ^ 2 * m ^ 2 ≤ k ^ 3 * ((1 - 1 / 4) * (k + k) * m) := by
      nlinarith [mul_nonneg (sq_nonneg k) hm_nn]
    have hcomb : k ^ 3 * (∑ i : V₁, (d₁ i) ^ 2 + ∑ j : V₂, (d₂ j) ^ 2) ≤
        k ^ 3 * ((1 - 1 / 4) * (k + k) * m) := hkey.trans hbound
    exact le_of_mul_le_mul_left hcomb (pow_pos hk_pos 3)
