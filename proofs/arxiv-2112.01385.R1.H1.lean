import OMAReductions.R_arxiv_2112_01385_R1

-- Credit: @dynamicwebpaige
-- Proof of H1 (upper bound 0 for tight 3-uniform cycles of length divisible by 3)
-- via two applications of a bipartite Kovari-Sos-Turan common-neighborhood lemma
-- (Erdos 1964) and an explicit embedding of C_{3m}^{(3)} into K_{m,m,m}^{(3)}.

open OMA.S_arxiv_2112_01385

namespace OMA.H1_arxiv_2112_01385

private lemma pow_sum_le_card_pow_mul_sum_pow {α : Type*} (s : Finset α) (f : α → ℝ)
    (hf : ∀ x ∈ s, 0 ≤ f x) {r : ℕ} (hr : 1 ≤ r) :
    (∑ x ∈ s, f x) ^ r ≤ (s.card : ℝ) ^ (r - 1) * ∑ x ∈ s, (f x) ^ r := by
  by_cases hs : s.Nonempty
  · have hc_pos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hs.card_pos
    have hconv := (convexOn_pow r).map_sum_le (t := s)
      (w := fun _ => (s.card : ℝ)⁻¹) (p := f)
      (fun _ _ => inv_nonneg.mpr hc_pos.le)
      (by simp [hc_pos.ne'])
      (fun x hx => hf x hx)
    simp only [smul_eq_mul, ← Finset.mul_sum] at hconv
    rw [mul_pow] at hconv
    have hmul := mul_le_mul_of_nonneg_left hconv (pow_nonneg hc_pos.le r)
    have hlhs : (s.card : ℝ) ^ r * ((s.card : ℝ)⁻¹ ^ r * (∑ x ∈ s, f x) ^ r) =
        (∑ x ∈ s, f x) ^ r := by
      rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hc_pos.ne', one_pow, one_mul]
    have hrhs : (s.card : ℝ) ^ r * ((s.card : ℝ)⁻¹ * ∑ x ∈ s, (f x) ^ r) =
        (s.card : ℝ) ^ (r - 1) * ∑ x ∈ s, (f x) ^ r := by
      rw [← mul_assoc]
      congr 1
      cases r with
      | zero => omega
      | succ r' =>
        simp only [Nat.add_sub_cancel, pow_succ]
        rw [mul_assoc, mul_inv_cancel₀ hc_pos.ne', mul_one]
    linarith [hmul, hlhs, hrhs]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
    have hr0 : r ≠ 0 := by omega
    simp [zero_pow hr0]

private lemma pow_sub_le_descFactorial (d r : ℕ) : (d - r) ^ r ≤ d.descFactorial r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.descFactorial_succ, pow_succ']
    have hle1 : d - (r + 1) ≤ d - r := Nat.sub_le_sub_left (Nat.le_succ r) d
    have hle2 : (d - (r + 1)) ^ r ≤ (d - r) ^ r := Nat.pow_le_pow_left hle1 r
    exact Nat.mul_le_mul hle1 (hle2.trans ih)

private lemma pow_max_sub_le_factorial_mul_choose (d r : ℕ) :
    (max (0 : ℝ) ((d : ℝ) - (r : ℝ))) ^ r ≤ (r.factorial : ℝ) * (d.choose r : ℝ) := by
  by_cases hlt : d < r
  · have hsub : (d : ℝ) - (r : ℝ) ≤ 0 := by
      have : (d : ℝ) < (r : ℝ) := Nat.cast_lt.mpr hlt
      linarith
    rw [max_eq_left hsub]
    have hr0 : r ≠ 0 := by omega
    rw [zero_pow hr0]
    positivity
  · have hle : r ≤ d := Nat.le_of_not_lt hlt
    have hsub_eq : max (0 : ℝ) ((d : ℝ) - (r : ℝ)) = ((d - r : ℕ) : ℝ) := by
      have hcast : ((d - r : ℕ) : ℝ) = (d : ℝ) - (r : ℝ) := Nat.cast_sub hle
      rw [hcast, max_eq_right (by linarith [Nat.cast_le (α := ℝ).mpr hle])]
    rw [hsub_eq]
    have hnat : (d - r) ^ r ≤ r.factorial * d.choose r := by
      rw [← Nat.descFactorial_eq_factorial_mul_choose]
      exact pow_sub_le_descFactorial d r
    exact_mod_cast hnat

private lemma factorial_mul_choose_le_pow_real (n r : ℕ) :
    (r.factorial : ℝ) * (n.choose r : ℝ) ≤ (n : ℝ) ^ r := by
  have hnat : r.factorial * n.choose r ≤ n ^ r := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow n r
  exact_mod_cast hnat

private lemma exists_subset_large_common_neighbors {α β : Type*} [DecidableEq α] [DecidableEq β]
    (X : Finset α) (Y : Finset β) (adj : α → β → Prop) [DecidableRel adj]
    (r : ℕ) (hr : 1 ≤ r) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hX_big : 2 * (r : ℝ) ≤ δ * (X.card : ℝ))
    (hedges : δ * (X.card : ℝ) * (Y.card : ℝ) ≤
      ∑ y ∈ Y, ((X.filter (fun x => adj x y)).card : ℝ)) :
    ∃ R ∈ X.powersetCard r,
      (δ / 2) ^ r * (Y.card : ℝ) ≤ ((Y.filter (fun y => ∀ x ∈ R, adj x y)).card : ℝ) := by
  have hr_le_X : r ≤ X.card := by
    have hX_ge : (r : ℝ) ≤ (X.card : ℝ) := by nlinarith [Nat.cast_nonneg (α := ℝ) X.card]
    exact Nat.cast_le.mp hX_ge
  have hpow_ne : (X.powersetCard r).Nonempty := by
    obtain ⟨R, hRX, hRcard⟩ := Finset.exists_subset_card_eq hr_le_X
    exact ⟨R, Finset.mem_powersetCard.mpr ⟨hRX, hRcard⟩⟩
  by_cases hY : Y.Nonempty
  · let deg : β → ℕ := fun y => (X.filter (fun x => adj x y)).card
    let f : β → ℝ := fun y => max (0 : ℝ) ((deg y : ℝ) - (r : ℝ))
    have hf_nn : ∀ y ∈ Y, 0 ≤ f y := fun _ _ => le_max_left _ _
    have hsum_f : (δ / 2) * (X.card : ℝ) * (Y.card : ℝ) ≤ ∑ y ∈ Y, f y := by
      have h1 : ∑ y ∈ Y, ((deg y : ℝ) - (r : ℝ)) ≤ ∑ y ∈ Y, f y :=
        Finset.sum_le_sum (fun y _ => le_max_right _ _)
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at h1
      have h2 : (Y.card : ℝ) * (r : ℝ) ≤ (δ / 2) * (X.card : ℝ) * (Y.card : ℝ) := by
        nlinarith [Nat.cast_nonneg (α := ℝ) Y.card]
      linarith
    have hjensen := pow_sum_le_card_pow_mul_sum_pow Y f hf_nn hr
    have hpow_low : ((δ / 2) * (X.card : ℝ) * (Y.card : ℝ)) ^ r ≤
        (Y.card : ℝ) ^ (r - 1) * ((r.factorial : ℝ) * ∑ y ∈ Y, ((deg y).choose r : ℝ)) := by
      have hnn : 0 ≤ (δ / 2) * (X.card : ℝ) * (Y.card : ℝ) := by positivity
      have h3 : ∑ y ∈ Y, (f y) ^ r ≤ (r.factorial : ℝ) * ∑ y ∈ Y, ((deg y).choose r : ℝ) := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum (fun y _ => pow_max_sub_le_factorial_mul_choose (deg y) r)
      calc
        ((δ / 2) * (X.card : ℝ) * (Y.card : ℝ)) ^ r
          ≤ (∑ y ∈ Y, f y) ^ r := pow_le_pow_left₀ hnn hsum_f r
        _ ≤ (Y.card : ℝ) ^ (r - 1) * ∑ y ∈ Y, (f y) ^ r := hjensen
        _ ≤ (Y.card : ℝ) ^ (r - 1) * ((r.factorial : ℝ) * ∑ y ∈ Y, ((deg y).choose r : ℝ)) :=
            mul_le_mul_of_nonneg_left h3 (pow_nonneg (Nat.cast_nonneg _) _)
    have hdc_nat : ∑ y ∈ Y, (deg y).choose r =
        ∑ R ∈ X.powersetCard r, (Y.filter (fun y => ∀ x ∈ R, adj x y)).card := by
      have hlhs : ∑ y ∈ Y, (deg y).choose r =
          ∑ y ∈ Y, ∑ R ∈ X.powersetCard r,
            if R ⊆ X.filter (fun x => adj x y) then 1 else 0 := by
        apply Finset.sum_congr rfl
        intro y _
        rw [← Finset.card_powersetCard, ← Finset.card_filter]
        congr 1
        ext R
        simp only [Finset.mem_powersetCard, Finset.mem_filter]
        constructor
        · rintro ⟨hsub, hcard⟩
          exact ⟨⟨hsub.trans (Finset.filter_subset _ X), hcard⟩, hsub⟩
        · rintro ⟨⟨_, hcard⟩, hsub⟩
          exact ⟨hsub, hcard⟩
      rw [hlhs, Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro R hR
      rw [Finset.card_filter]
      apply Finset.sum_congr rfl
      intro y _
      have hRX : R ⊆ X := (Finset.mem_powersetCard.mp hR).1
      have hiff : R ⊆ X.filter (fun x => adj x y) ↔ ∀ x ∈ R, adj x y := by
        constructor
        · intro hsub x hx
          exact (Finset.mem_filter.mp (hsub hx)).2
        · intro hall x hx
          exact Finset.mem_filter.mpr ⟨hRX hx, hall x hx⟩
      simp only [hiff]
    have hdc : ∑ y ∈ Y, ((deg y).choose r : ℝ) =
        ∑ R ∈ X.powersetCard r, ((Y.filter (fun y => ∀ x ∈ R, adj x y)).card : ℝ) := by
      exact_mod_cast hdc_nat
    by_contra hnone
    push Not at hnone
    have hsum_lt : ∑ R ∈ X.powersetCard r, ((Y.filter (fun y => ∀ x ∈ R, adj x y)).card : ℝ) <
        ((X.powersetCard r).card : ℝ) * ((δ / 2) ^ r * (Y.card : ℝ)) := by
      have hlt := Finset.sum_lt_sum_of_nonempty hpow_ne hnone
      simpa [Finset.sum_const, nsmul_eq_mul] using hlt
    have hfac_pos : (0 : ℝ) < (r.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos r)
    have hY_pos : (0 : ℝ) < (Y.card : ℝ) := Nat.cast_pos.mpr hY.card_pos
    have hYpow_pos : (0 : ℝ) < (Y.card : ℝ) ^ (r - 1) := pow_pos hY_pos _
    have hstrict :
        (Y.card : ℝ) ^ (r - 1) * ((r.factorial : ℝ) * ∑ y ∈ Y, ((deg y).choose r : ℝ)) <
        ((δ / 2) * (X.card : ℝ) * (Y.card : ℝ)) ^ r := by
      rw [hdc]
      have h1 : (Y.card : ℝ) ^ (r - 1) *
            ((r.factorial : ℝ) * ∑ R ∈ X.powersetCard r,
              ((Y.filter (fun y => ∀ x ∈ R, adj x y)).card : ℝ)) <
          (Y.card : ℝ) ^ (r - 1) *
            ((r.factorial : ℝ) * (((X.powersetCard r).card : ℝ) * ((δ / 2) ^ r * (Y.card : ℝ)))) :=
        mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hsum_lt hfac_pos) hYpow_pos
      have hcard_pow : ((X.powersetCard r).card : ℝ) = (X.card.choose r : ℝ) := by
        exact_mod_cast Finset.card_powersetCard r X
      have h2 : (Y.card : ℝ) ^ (r - 1) *
            ((r.factorial : ℝ) * (((X.powersetCard r).card : ℝ) * ((δ / 2) ^ r * (Y.card : ℝ)))) ≤
          ((δ / 2) * (X.card : ℝ) * (Y.card : ℝ)) ^ r := by
        rw [hcard_pow]
        have hch := factorial_mul_choose_le_pow_real X.card r
        have hYpow : (Y.card : ℝ) ^ (r - 1) * (Y.card : ℝ) = (Y.card : ℝ) ^ r := by
          cases r with
          | zero => omega
          | succ r' => simp [pow_succ]
        have hrhs : ((δ / 2) * (X.card : ℝ) * (Y.card : ℝ)) ^ r =
            (X.card : ℝ) ^ r * ((δ / 2) ^ r * ((Y.card : ℝ) ^ (r - 1) * (Y.card : ℝ))) := by
          rw [hYpow, mul_pow, mul_pow]
          ring
        have hlhs : (Y.card : ℝ) ^ (r - 1) *
              ((r.factorial : ℝ) * ((X.card.choose r : ℝ) * ((δ / 2) ^ r * (Y.card : ℝ)))) =
            ((r.factorial : ℝ) * (X.card.choose r : ℝ)) *
              ((δ / 2) ^ r * ((Y.card : ℝ) ^ (r - 1) * (Y.card : ℝ))) := by ring
        rw [hlhs, hrhs]
        exact mul_le_mul_of_nonneg_right hch (by positivity)
      exact lt_of_lt_of_le h1 h2
    linarith
  · obtain ⟨R, hR⟩ := hpow_ne
    rw [Finset.not_nonempty_iff_eq_empty.mp hY]
    exact ⟨R, hR, by simp⟩

private lemma containsTightCycle_of_complete_tripartite {n m : ℕ} {E : Edges n}
    (A B C : Finset (Fin n))
    (hA : A.card = m) (hB : B.card = m) (hC : C.card = m)
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (hE : ∀ a ∈ A, ∀ b ∈ B, ∀ c ∈ C, ({a, b, c} : Finset (Fin n)) ∈ E) :
    ContainsTightCycle E (3 * m) := by
  let eA : Fin m ≃o A := A.orderIsoOfFin hA
  let eB : Fin m ≃o B := B.orderIsoOfFin hB
  let eC : Fin m ≃o C := C.orderIsoOfFin hC
  let f : Fin (3 * m) → Fin n := fun i =>
    if i.val % 3 = 0 then (eA ⟨i.val / 3, by omega⟩).val
    else if i.val % 3 = 1 then (eB ⟨i.val / 3, by omega⟩).val
    else (eC ⟨i.val / 3, by omega⟩).val
  have hfA : ∀ i : Fin (3 * m), i.val % 3 = 0 → f i ∈ A := by
    intro i hi
    simp only [f, hi, if_true]
    exact (eA _).2
  have hfB : ∀ i : Fin (3 * m), i.val % 3 = 1 → f i ∈ B := by
    intro i hi
    simp only [f, hi, show (1 : ℕ) ≠ 0 by decide, if_false, if_true]
    exact (eB _).2
  have hfC : ∀ i : Fin (3 * m), i.val % 3 = 2 → f i ∈ C := by
    intro i hi
    simp only [f, hi, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, if_false]
    exact (eC _).2
  have hf_inj : Function.Injective f := by
    intro i j hij
    have hi_mod : i.val % 3 < 3 := Nat.mod_lt _ (by decide)
    have hj_mod : j.val % 3 < 3 := Nat.mod_lt _ (by decide)
    interval_cases hi : i.val % 3 <;> interval_cases hj : j.val % 3
    · simp only [f, hi, hj, if_true] at hij
      have hdiv := congrArg Fin.val (eA.injective (Subtype.ext hij))
      dsimp only at hdiv
      exact Fin.ext (by omega)
    · exact False.elim (Finset.disjoint_left.mp hAB (hfA i hi) (hij ▸ hfB j hj))
    · exact False.elim (Finset.disjoint_left.mp hAC (hfA i hi) (hij ▸ hfC j hj))
    · exact False.elim (Finset.disjoint_left.mp hAB (hij ▸ hfA j hj) (hfB i hi))
    · simp only [f, hi, hj, show (1 : ℕ) ≠ 0 by decide, if_false, if_true] at hij
      have hdiv := congrArg Fin.val (eB.injective (Subtype.ext hij))
      dsimp only at hdiv
      exact Fin.ext (by omega)
    · exact False.elim (Finset.disjoint_left.mp hBC (hfB i hi) (hij ▸ hfC j hj))
    · exact False.elim (Finset.disjoint_left.mp hAC (hij ▸ hfA j hj) (hfC i hi))
    · exact False.elim (Finset.disjoint_left.mp hBC (hij ▸ hfB j hj) (hfC i hi))
    · simp only [f, hi, hj, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, if_false] at hij
      have hdiv := congrArg Fin.val (eC.injective (Subtype.ext hij))
      dsimp only at hdiv
      exact Fin.ext (by omega)
  refine ⟨⟨f, hf_inj⟩, ?_⟩
  intro i
  change ({f i, f (cyclicShift i 1), f (cyclicShift i 2)} : Finset (Fin n)) ∈ E
  have hmod_shift : ∀ t : ℕ, (cyclicShift i t).val % 3 = (i.val + t) % 3 := by
    intro t
    exact Nat.mod_mod_of_dvd (i.val + t) (dvd_mul_right 3 m)
  have hi_mod : i.val % 3 < 3 := Nat.mod_lt _ (by decide)
  interval_cases hi : i.val % 3
  · have h1 : (cyclicShift i 1).val % 3 = 1 := by rw [hmod_shift]; omega
    have h2 : (cyclicShift i 2).val % 3 = 2 := by rw [hmod_shift]; omega
    exact hE (f i) (hfA i hi) (f (cyclicShift i 1)) (hfB _ h1) (f (cyclicShift i 2)) (hfC _ h2)
  · have h1 : (cyclicShift i 1).val % 3 = 2 := by rw [hmod_shift]; omega
    have h2 : (cyclicShift i 2).val % 3 = 0 := by rw [hmod_shift]; omega
    have hset : ({f i, f (cyclicShift i 1), f (cyclicShift i 2)} : Finset (Fin n)) =
        {f (cyclicShift i 2), f i, f (cyclicShift i 1)} := by
      ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    rw [hset]
    exact hE _ (hfA _ h2) _ (hfB i hi) _ (hfC _ h1)
  · have h1 : (cyclicShift i 1).val % 3 = 0 := by rw [hmod_shift]; omega
    have h2 : (cyclicShift i 2).val % 3 = 1 := by rw [hmod_shift]; omega
    have hset : ({f i, f (cyclicShift i 1), f (cyclicShift i 2)} : Finset (Fin n)) =
        {f (cyclicShift i 1), f (cyclicShift i 2), f i} := by
      ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    rw [hset]
    exact hE _ (hfA _ h1) _ (hfB _ h2) _ (hfC i hi)

private lemma incidence_sum_edges_eq_three_mul {n : ℕ} (E : Edges n)
    (hE3 : ∀ e ∈ E, e.card = 3) :
    ∑ e ∈ Finset.powersetCard 2 (Finset.univ : Finset (Fin n)),
      ((Finset.univ : Finset (Fin n)).filter (fun x => x ∉ e ∧ insert x e ∈ E)).card =
      3 * E.card := by
  let Y : Finset (Finset (Fin n)) := Finset.powersetCard 2 Finset.univ
  have h1 : ∑ e ∈ Y, ((Finset.univ : Finset (Fin n)).filter (fun x => x ∉ e ∧ insert x e ∈ E)).card =
      ∑ s ∈ E, ∑ e ∈ Y, ∑ x : Fin n, if x ∉ e ∧ insert x e = s then 1 else 0 := by
    trans (∑ e ∈ Y, ∑ x : Fin n, ∑ s ∈ E, if x ∉ e ∧ insert x e = s then 1 else 0)
    · apply Finset.sum_congr rfl
      intro e _
      rw [Finset.card_filter]
      apply Finset.sum_congr rfl
      intro x _
      by_cases hx : x ∉ e ∧ insert x e ∈ E
      · rw [if_pos hx]
        have hEq : ∑ s ∈ E, (if x ∉ e ∧ insert x e = s then 1 else 0) =
            ∑ s ∈ E, if insert x e = s then 1 else 0 := by
          apply Finset.sum_congr rfl; intro s _; simp [hx.1]
        rw [hEq, Finset.sum_ite_eq, if_pos hx.2]
      · rw [if_neg hx]
        symm
        apply Finset.sum_eq_zero
        intro s hs
        rw [if_neg]
        rintro ⟨hn, rfl⟩
        exact hx ⟨hn, hs⟩
    · rw [Finset.sum_comm]
      trans (∑ x : Fin n, ∑ s ∈ E, ∑ e ∈ Y, if x ∉ e ∧ insert x e = s then 1 else 0)
      · apply Finset.sum_congr rfl; intro x _; exact Finset.sum_comm
      · rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro s _; exact Finset.sum_comm
  rw [h1]
  have hfiber : ∀ s ∈ E,
      ∑ e ∈ Y, ∑ x : Fin n, (if x ∉ e ∧ insert x e = s then 1 else 0) = 3 := by
    intro s hs
    rw [Finset.sum_comm]
    have hinner : ∀ x : Fin n,
        ∑ e ∈ Y, (if x ∉ e ∧ insert x e = s then 1 else 0) = if x ∈ s then 1 else 0 := by
      intro x
      by_cases hxs : x ∈ s
      · rw [if_pos hxs]
        have herase_mem : s.erase x ∈ Y := by
          simp only [Y, Finset.mem_powersetCard, Finset.subset_univ, true_and]
          rw [Finset.card_erase_of_mem hxs, hE3 s hs]
        have huniq : ∀ e ∈ Y, (x ∉ e ∧ insert x e = s) ↔ e = s.erase x := by
          intro e _
          constructor
          · rintro ⟨hn, rfl⟩
            exact (Finset.erase_insert hn).symm
          · rintro rfl
            exact ⟨Finset.notMem_erase x s, Finset.insert_erase hxs⟩
        have hsum_eq : ∑ e ∈ Y, (if x ∉ e ∧ insert x e = s then 1 else 0) =
            ∑ e ∈ Y, if e = s.erase x then 1 else 0 :=
          Finset.sum_congr rfl (fun e he => by simp only [huniq e he])
        rw [hsum_eq, Finset.sum_ite_eq', if_pos herase_mem]
      · rw [if_neg hxs]
        apply Finset.sum_eq_zero
        intro e _
        rw [if_neg]
        rintro ⟨_, rfl⟩
        exact hxs (Finset.mem_insert_self x e)
    simp_rw [hinner, ← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    exact hE3 s hs
  rw [Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul, mul_comm]

private lemma incidence_sum_pairs_eq_two_mul {n : ℕ} (V' : Finset (Fin n))
    (H : Finset (Finset (Fin n))) (hH : ∀ e ∈ H, e.card = 2 ∧ e ⊆ V') :
    ∑ z ∈ V', (V'.filter (fun y => y ≠ z ∧ ({y, z} : Finset (Fin n)) ∈ H)).card =
      2 * H.card := by
  have h1 : ∑ z ∈ V', (V'.filter (fun y => y ≠ z ∧ ({y, z} : Finset (Fin n)) ∈ H)).card =
      ∑ e ∈ H, ∑ z ∈ V', ∑ y ∈ V', if y ≠ z ∧ ({y, z} : Finset (Fin n)) = e then 1 else 0 := by
    trans (∑ z ∈ V', ∑ y ∈ V', ∑ e ∈ H, if y ≠ z ∧ ({y, z} : Finset (Fin n)) = e then 1 else 0)
    · apply Finset.sum_congr rfl
      intro z _
      rw [Finset.card_filter]
      apply Finset.sum_congr rfl
      intro y _
      by_cases hy : y ≠ z ∧ ({y, z} : Finset (Fin n)) ∈ H
      · rw [if_pos hy]
        have hEq : ∑ e ∈ H, (if y ≠ z ∧ ({y, z} : Finset (Fin n)) = e then 1 else 0) =
            ∑ e ∈ H, if ({y, z} : Finset (Fin n)) = e then 1 else 0 := by
          apply Finset.sum_congr rfl; intro e _; simp [hy.1]
        rw [hEq, Finset.sum_ite_eq, if_pos hy.2]
      · rw [if_neg hy]
        symm
        apply Finset.sum_eq_zero
        intro e he
        rw [if_neg]
        rintro ⟨hne, rfl⟩
        exact hy ⟨hne, he⟩
    · rw [Finset.sum_comm]
      trans (∑ y ∈ V', ∑ e ∈ H, ∑ z ∈ V', if y ≠ z ∧ ({y, z} : Finset (Fin n)) = e then 1 else 0)
      · apply Finset.sum_congr rfl; intro y _; exact Finset.sum_comm
      · rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro e _; exact Finset.sum_comm
  rw [h1]
  have hfiber : ∀ e ∈ H,
      ∑ z ∈ V', ∑ y ∈ V', (if y ≠ z ∧ ({y, z} : Finset (Fin n)) = e then 1 else 0) = 2 := by
    intro e he
    rcases Finset.card_eq_two.mp (hH e he).1 with ⟨u, v, huv, rfl⟩
    have huV : u ∈ V' := (hH {u, v} he).2 (by simp)
    have hvV : v ∈ V' := (hH {u, v} he).2 (by simp)
    have hinner : ∀ z ∈ V',
        ∑ y ∈ V', (if y ≠ z ∧ ({y, z} : Finset (Fin n)) = {u, v} then 1 else 0) =
          if z = u ∨ z = v then 1 else 0 := by
      intro z _
      by_cases hzu : z = u
      · subst hzu
        rw [if_pos (Or.inl rfl)]
        have huniq : ∀ y ∈ V', (y ≠ z ∧ ({y, z} : Finset (Fin n)) = {z, v}) ↔ y = v := by
          intro y _
          constructor
          · rintro ⟨hyz, heq⟩
            have hy_mem : y ∈ ({z, v} : Finset (Fin n)) := heq ▸ by simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at hy_mem
            exact hy_mem.resolve_left hyz
          · rintro rfl
            exact ⟨huv.symm, by ext w; simp [or_comm]⟩
        have hsum_eq : ∑ y ∈ V', (if y ≠ z ∧ ({y, z} : Finset (Fin n)) = {z, v} then 1 else 0) =
            ∑ y ∈ V', if y = v then 1 else 0 :=
          Finset.sum_congr rfl (fun y hy => by simp only [huniq y hy])
        rw [hsum_eq, Finset.sum_ite_eq', if_pos hvV]
      · by_cases hzv : z = v
        · subst hzv
          rw [if_pos (Or.inr rfl)]
          have huniq : ∀ y ∈ V', (y ≠ z ∧ ({y, z} : Finset (Fin n)) = {u, z}) ↔ y = u := by
            intro y _
            constructor
            · rintro ⟨hyz, heq⟩
              have hy_mem : y ∈ ({u, z} : Finset (Fin n)) := heq ▸ by simp
              simp only [Finset.mem_insert, Finset.mem_singleton] at hy_mem
              exact hy_mem.resolve_right hyz
            · rintro rfl
              exact ⟨huv, rfl⟩
          have hsum_eq : ∑ y ∈ V', (if y ≠ z ∧ ({y, z} : Finset (Fin n)) = {u, z} then 1 else 0) =
              ∑ y ∈ V', if y = u then 1 else 0 :=
            Finset.sum_congr rfl (fun y hy => by simp only [huniq y hy])
          rw [hsum_eq, Finset.sum_ite_eq', if_pos huV]
        · rw [if_neg (by tauto)]
          apply Finset.sum_eq_zero
          intro y _
          rw [if_neg]
          rintro ⟨_, heq⟩
          have hz_mem : z ∈ ({u, v} : Finset (Fin n)) := heq ▸ by simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz_mem
          rcases hz_mem with rfl | rfl
          · exact hzu rfl
          · exact hzv rfl
    rw [Finset.sum_congr rfl hinner, ← Finset.card_filter]
    have hfilt : V'.filter (fun z => z = u ∨ z = v) = {u, v} := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · exact fun h => h.2
      · rintro (rfl | rfl)
        · exact ⟨huV, Or.inl rfl⟩
        · exact ⟨hvV, Or.inr rfl⟩
    rw [hfilt, Finset.card_pair huv]
  rw [Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul, mul_comm]

end OMA.H1_arxiv_2112_01385

theorem OMA.solution : OMA.R_arxiv_2112_01385_R1.H1 := by
  intro length hlen hdiv p hp
  by_contra hpos
  push Not at hpos
  rcases hdiv with ⟨m, rfl⟩
  have hm2 : 2 ≤ m := by omega
  have hm1 : 1 ≤ m := by omega
  rcases hp with ⟨_, hp1, hdens⟩
  let δ₁ : ℝ := p / 2
  have hδ₁_pos : 0 < δ₁ := by dsimp only [δ₁]; linarith
  have hδ₁_le : δ₁ ≤ 1 := by dsimp only [δ₁]; linarith
  let δ₂ : ℝ := (δ₁ / 2) ^ m / 2
  have hδ₂_pos : 0 < δ₂ := by
    dsimp only [δ₂]
    positivity
  have hδ₂_le : δ₂ ≤ 1 := by
    dsimp only [δ₂]
    have h1 : (δ₁ / 2) ^ m ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    linarith
  let c₃ : ℝ := (δ₂ / 2) ^ m
  have hc₃_pos : 0 < c₃ := by dsimp only [c₃]; positivity
  let N : ℕ :=
    max (max 4 (Nat.ceil (2 * (m : ℝ) / δ₁) + 1))
      (max (m + Nat.ceil (2 * (m : ℝ) / δ₂) + 1) (m + Nat.ceil ((m : ℝ) / c₃) + 1))
  obtain ⟨n, E, hnN, hE3, hNoCyc, hUnif⟩ := hdens 1 zero_lt_one N
  have hn4 : 4 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hnN
  have hE_card_ge : p * (n.choose 3 : ℝ) ≤ (E.card : ℝ) := by
    have hU := hUnif Finset.univ (by simp)
    have hind_eq : inducedEdgeCount E (Finset.univ : Finset (Fin n)) = E.card := by
      unfold inducedEdgeCount
      simp
    rw [hind_eq] at hU
    simpa using hU
  -- Step 1: KST on (Fin n, pairs of Fin n)
  let X : Finset (Fin n) := Finset.univ
  let Y : Finset (Finset (Fin n)) := Finset.powersetCard 2 X
  have hXcard : X.card = n := by simp [X]
  have hYcard : Y.card = n.choose 2 := by
    simp [Y, X, Finset.card_powersetCard]
  have h3choose : 3 * n.choose 3 = (n - 2) * n.choose 2 := by
    have h6 := OMA.R_arxiv_2112_01385_R1.six_mul_choose_three n
    have h2 := OMA.R_arxiv_2112_01385_R1.two_mul_choose_two n
    nlinarith
  have hinc1_eq : (∑ e ∈ Y, (X.filter (fun x => x ∉ e ∧ insert x e ∈ E)).card : ℕ) = 3 * E.card :=
    OMA.H1_arxiv_2112_01385.incidence_sum_edges_eq_three_mul E hE3
  have hedges1 : δ₁ * (X.card : ℝ) * (Y.card : ℝ) ≤
      ∑ e ∈ Y, ((X.filter (fun x => x ∉ e ∧ insert x e ∈ E)).card : ℝ) := by
    have hsum_cast : ∑ e ∈ Y, ((X.filter (fun x => x ∉ e ∧ insert x e ∈ E)).card : ℝ) =
        3 * (E.card : ℝ) := by
      rw [← Nat.cast_sum, hinc1_eq]
      push_cast
      rfl
    rw [hsum_cast, hXcard, hYcard]
    have h3ch_real : (3 : ℝ) * (n.choose 3 : ℝ) = ((n - 2 : ℕ) : ℝ) * (n.choose 2 : ℝ) := by
      exact_mod_cast h3choose
    have hn2_ge : (n : ℝ) / 2 ≤ ((n - 2 : ℕ) : ℝ) := by
      have hcast : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := Nat.cast_sub (by omega : 2 ≤ n)
      have hn4r : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
      linarith
    have hch2_nn : (0 : ℝ) ≤ (n.choose 2 : ℝ) := Nat.cast_nonneg _
    have hstep1 : δ₁ * (n : ℝ) * (n.choose 2 : ℝ) ≤ p * (3 * (n.choose 3 : ℝ)) := by
      rw [h3ch_real]
      have hmul := mul_le_mul_of_nonneg_right hn2_ge hch2_nn
      dsimp only [δ₁]
      nlinarith
    linarith
  have hX_big1 : 2 * (m : ℝ) ≤ δ₁ * (X.card : ℝ) := by
    rw [hXcard]
    have hceil : 2 * (m : ℝ) / δ₁ ≤ (n : ℝ) := by
      have h1 : 2 * (m : ℝ) / δ₁ ≤ (Nat.ceil (2 * (m : ℝ) / δ₁) : ℝ) := Nat.le_ceil _
      have h2 : Nat.ceil (2 * (m : ℝ) / δ₁) ≤ n :=
        le_trans (Nat.le_succ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hnN))
      exact h1.trans (Nat.cast_le.mpr h2)
    have hmul := (div_le_iff₀ hδ₁_pos).mp hceil
    linarith
  obtain ⟨A, hA_mem, hH_ge⟩ :=
    OMA.H1_arxiv_2112_01385.exists_subset_large_common_neighbors
      X Y (fun x e => x ∉ e ∧ insert x e ∈ E) m hm1 δ₁ hδ₁_pos hδ₁_le hX_big1 hedges1
  have hA_card : A.card = m := (Finset.mem_powersetCard.mp hA_mem).2
  let H : Finset (Finset (Fin n)) := Y.filter (fun e => ∀ a ∈ A, a ∉ e ∧ insert a e ∈ E)
  -- Step 2: KST on (V', V') where V' = univ \ A
  let V' : Finset (Fin n) := Finset.univ \ A
  have hV'_card : V'.card = n - m := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hA_card]
  have hm_le_n : m ≤ n := by
    have h1 : m ≤ m + Nat.ceil (2 * (m : ℝ) / δ₂) + 1 := by omega
    exact le_trans h1 (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hnN))
  have hH_props : ∀ e ∈ H, e.card = 2 ∧ e ⊆ V' := by
    intro e he
    simp only [H, Y, Finset.mem_filter, Finset.mem_powersetCard] at he
    refine ⟨he.1.2, ?_⟩
    intro x hx
    simp only [V', Finset.mem_sdiff, Finset.mem_univ, true_and]
    intro hxA
    exact (he.2 x hxA).1 hx
  have hinc2_eq : ∑ z ∈ V', (V'.filter (fun y => y ≠ z ∧ ({y, z} : Finset (Fin n)) ∈ H)).card =
      2 * H.card :=
    OMA.H1_arxiv_2112_01385.incidence_sum_pairs_eq_two_mul V' H hH_props
  have hedges2 : δ₂ * (V'.card : ℝ) * (V'.card : ℝ) ≤
      ∑ z ∈ V', ((V'.filter (fun y => y ≠ z ∧ ({y, z} : Finset (Fin n)) ∈ H)).card : ℝ) := by
    have hsum_cast : ∑ z ∈ V', ((V'.filter (fun y => y ≠ z ∧ ({y, z} : Finset (Fin n)) ∈ H)).card : ℝ) =
        2 * (H.card : ℝ) := by
      rw [← Nat.cast_sum, hinc2_eq]
      push_cast
      rfl
    rw [hsum_cast]
    have h2ch : (2 : ℝ) * (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
      have h2 := OMA.R_arxiv_2112_01385_R1.two_mul_choose_two n
      have hcast : (2 : ℝ) * (n.choose 2 : ℝ) = (n : ℝ) * ((n - 1 : ℕ) : ℝ) := by exact_mod_cast h2
      rw [hcast, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    have hn_ge_half : (n : ℝ) ^ 2 / 2 ≤ (2 : ℝ) * (n.choose 2 : ℝ) := by
      rw [h2ch]
      have hn4r : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
      nlinarith
    have hV'_le : (V'.card : ℝ) ≤ (n : ℝ) := by
      rw [hV'_card]
      exact Nat.cast_le.mpr (Nat.sub_le n m)
    have hV'_sq : (V'.card : ℝ) * (V'.card : ℝ) ≤ (n : ℝ) ^ 2 := by
      rw [sq]
      exact mul_le_mul hV'_le hV'_le (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hH_ge' : (δ₁ / 2) ^ m * (n.choose 2 : ℝ) ≤ (H.card : ℝ) := by
      rw [← hYcard]
      refine hH_ge.trans (le_of_eq ?_)
      congr 2
      ext e
      simp [H]
    have hpow_nn : 0 ≤ (δ₁ / 2) ^ m := by positivity
    dsimp only [δ₂]
    nlinarith
  have hX_big2 : 2 * (m : ℝ) ≤ δ₂ * (V'.card : ℝ) := by
    rw [hV'_card, Nat.cast_sub hm_le_n]
    have hceil : 2 * (m : ℝ) / δ₂ ≤ (n : ℝ) - (m : ℝ) := by
      have h1 : 2 * (m : ℝ) / δ₂ ≤ (Nat.ceil (2 * (m : ℝ) / δ₂) : ℝ) := Nat.le_ceil _
      have h2 : m + Nat.ceil (2 * (m : ℝ) / δ₂) ≤ n :=
        le_trans (Nat.le_succ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hnN))
      have h2r : (m : ℝ) + (Nat.ceil (2 * (m : ℝ) / δ₂) : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2
      linarith
    have hmul := (div_le_iff₀ hδ₂_pos).mp hceil
    linarith
  obtain ⟨B, hB_mem, hC'_ge⟩ :=
    OMA.H1_arxiv_2112_01385.exists_subset_large_common_neighbors
      V' V' (fun y z => y ≠ z ∧ ({y, z} : Finset (Fin n)) ∈ H) m hm1 δ₂ hδ₂_pos hδ₂_le hX_big2 hedges2
  have hB_sub : B ⊆ V' := (Finset.mem_powersetCard.mp hB_mem).1
  have hB_card : B.card = m := (Finset.mem_powersetCard.mp hB_mem).2
  let C' : Finset (Fin n) := V'.filter (fun z => ∀ b ∈ B, b ≠ z ∧ ({b, z} : Finset (Fin n)) ∈ H)
  have hC'_ge_m : m ≤ C'.card := by
    have hceil : (m : ℝ) / c₃ ≤ (V'.card : ℝ) := by
      rw [hV'_card, Nat.cast_sub hm_le_n]
      have h1 : (m : ℝ) / c₃ ≤ (Nat.ceil ((m : ℝ) / c₃) : ℝ) := Nat.le_ceil _
      have h2 : m + Nat.ceil ((m : ℝ) / c₃) ≤ n :=
        le_trans (Nat.le_succ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hnN))
      have h2r : (m : ℝ) + (Nat.ceil ((m : ℝ) / c₃) : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2
      linarith
    have hmul := (div_le_iff₀ hc₃_pos).mp hceil
    have hmr : (m : ℝ) ≤ (C'.card : ℝ) := by
      have hC'_ge' : c₃ * (V'.card : ℝ) ≤ (C'.card : ℝ) := by
        dsimp only [c₃]
        refine hC'_ge.trans (le_of_eq ?_)
        congr 2
        ext z
        simp [C']
      linarith
    exact Nat.cast_le.mp hmr
  obtain ⟨C, hC_sub, hC_card⟩ := Finset.exists_subset_card_eq hC'_ge_m
  have hAB : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro x hxA hxB
    exact (Finset.mem_sdiff.mp (hB_sub hxB)).2 hxA
  have hAC : Disjoint A C := by
    rw [Finset.disjoint_left]
    intro x hxA hxC
    have hxV' : x ∈ V' := (Finset.mem_filter.mp (hC_sub hxC)).1
    exact (Finset.mem_sdiff.mp hxV').2 hxA
  have hBC : Disjoint B C := by
    rw [Finset.disjoint_left]
    intro x hxB hxC
    exact ((Finset.mem_filter.mp (hC_sub hxC)).2 x hxB).1 rfl
  have htri : ∀ a ∈ A, ∀ b ∈ B, ∀ c ∈ C, ({a, b, c} : Finset (Fin n)) ∈ E := by
    intro a ha b hb c hc
    have hbcH : ({b, c} : Finset (Fin n)) ∈ H :=
      ((Finset.mem_filter.mp (hC_sub hc)).2 b hb).2
    exact ((Finset.mem_filter.mp hbcH).2 a ha).2
  exact hNoCyc (OMA.H1_arxiv_2112_01385.containsTightCycle_of_complete_tripartite
    A B C hA_card hB_card hC_card hAB hAC hBC htri)
