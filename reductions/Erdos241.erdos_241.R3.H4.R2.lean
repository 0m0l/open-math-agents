import OMAReductions.R_Erdos241_erdos_241_R3

/-!
We count collisions a + i = b + j for a,b in B and i,j in a short set T
of shifts. Cauchy-Schwarz gives a lower bound. Since B is Sidon, each
ordered pair of distinct shifts produces at most one collision. This leaves
a question about the graph on the shifts in which i and j are adjacent
when i - j belongs to B - B.
-/

namespace OMA.R_Erdos241_erdos_241_R3_H4_R2

open Filter Finset
open scoped Asymptotics

/-- A support bound for the additive energy of B and T. -/
def H1 : Prop :=
  ∀ (M L : ℕ) (B T : Finset ℕ), B ⊆ Icc 0 M → T ⊆ range L →
    (B.card * T.card) ^ 2 ≤ (M + L) *
      (((B ×ˢ T) ×ˢ (B ×ˢ T)).filter
        (fun q ↦ q.1.1 + q.1.2 = q.2.1 + q.2.2)).card

/-- For a Sidon set, the energy is bounded by the diagonal contribution
plus the number of ordered adjacent pairs of shifts. -/
def H2 : Prop :=
  ∀ (B T : Finset ℕ),
    (∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ B, ∀ d ∈ B, a + d = c + b → a = c ∨ a = b) →
    (((B ×ˢ T) ×ˢ (B ×ˢ T)).filter
      (fun q ↦ q.1.1 + q.1.2 = q.2.1 + q.2.2)).card ≤
    B.card * T.card +
      ((T ×ˢ T).filter (fun t ↦ t.1 ≠ t.2 ∧ ∃ a ∈ B, ∃ b ∈ B,
        a + t.1 = b + t.2)).card

/-- Open graph estimate for sets with more than p elements. Find shifts
in a sublinear interval with edge density at most (1 + o(1)) / p.
The size condition on T makes the diagonal term negligible. -/
def H3 : Prop :=
  ∃ ε : ℕ → ℝ, ε =o[atTop] (fun _ ↦ (1 : ℝ)) ∧ (∀ p : ℕ, 0 ≤ ε p) ∧
    ∀ᶠ p : ℕ in atTop, p.Prime →
      ∀ B : Finset ℕ, 0 ∈ B → B ⊆ Icc 0 (p ^ 3) →
        (∃ d ∈ B, p ^ 3 / 24 < d) →
        2 * (∑ x ∈ B, x) ≤ B.card * p ^ 3 →
        (∀ a₁ b₁ c₁ a₂ b₂ c₂ : ℕ,
          a₁ ∈ B → b₁ ∈ B → c₁ ∈ B → a₂ ∈ B → b₂ ∈ B → c₂ ∈ B →
          a₁ ≤ b₁ → b₁ ≤ c₁ → a₂ ≤ b₂ → b₂ ≤ c₂ →
          a₁ + b₁ + c₁ = a₂ + b₂ + c₂ → a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂) →
        (∀ u : ℤ, (∀ x ∈ B, u ≠ (x : ℤ)) →
          ((B ×ˢ B ×ˢ B).filter (fun t ↦ (t.1 : ℤ) + (t.2.1 : ℤ) - (t.2.2 : ℤ) = u)).card ≤ 2) →
        p < B.card →
        ∃ (L : ℕ) (T : Finset ℕ), T ⊆ range L ∧ (L : ℝ) ≤ ε p * (p : ℝ)^3 ∧
          (p : ℝ)^2 ≤ ε p * T.card ∧
          (p : ℝ) * ((T ×ˢ T).filter (fun t ↦ t.1 ≠ t.2 ∧ ∃ a ∈ B, ∃ b ∈ B,
            a + t.1 = b + t.2)).card ≤ (1 + ε p) * (T.card : ℝ)^2

lemma energy_lower : H1 := by
  intro M L B T hB hT
  let S := B ×ˢ T
  let f : ℕ × ℕ → ℕ := fun x ↦ x.1 + x.2
  let C := (S ×ˢ S).filter fun q ↦ f q.1 = f q.2
  let F := fun j : ℕ ↦ S.filter fun x ↦ f x = j
  have total : ∑ j ∈ range (M + L), (F j).card = B.card * T.card := by
    unfold F
    rw [sum_card_fiberwise_eq_card_filter, filter_true_of_mem (by
      intro t ht
      obtain ⟨ha, hi⟩ := mem_product.mp ht
      exact mem_range.mpr (Nat.add_lt_add_of_le_of_lt (mem_Icc.mp (hB ha)).2
        (mem_range.mp (hT hi))))]
    exact card_product B T
  have fibers (j : ℕ) : F j ×ˢ F j = C.filter (fun q ↦ f q.1 = j) := by
    ext q
    simp only [F, C, mem_product, mem_filter]
    exact ⟨fun ⟨⟨ha, h⟩, hb, k⟩ ↦ ⟨⟨⟨ha, hb⟩, h.trans k.symm⟩, h⟩,
      fun ⟨⟨⟨ha, hb⟩, h⟩, k⟩ ↦ ⟨⟨ha, k⟩, hb, h.symm.trans k⟩⟩
  have count : ∑ j ∈ range (M + L), (F j).card ^ 2 ≤ C.card := by
    calc
      _ = ∑ j ∈ range (M + L), (C.filter (fun q ↦ f q.1 = j)).card := by
        apply sum_congr rfl
        intro j _
        rw [← fibers, card_product, sq]
      _ ≤ C.card := by
        rw [sum_card_fiberwise_eq_card_filter C (range (M + L)) (fun q ↦ f q.1)]
        exact card_filter_le _ _
  have cs := sq_sum_le_card_mul_sum_sq (s := range (M + L)) (f := fun j ↦ (F j).card)
  rw [total, card_range, Nat.cast_id] at cs
  exact cs.trans (Nat.mul_le_mul_left _ count)

set_option maxHeartbeats 600000 in
lemma energy_upper : H2 := by
  intro B T sidon
  let C := ((B ×ˢ T) ×ˢ (B ×ˢ T)).filter
    (fun q ↦ q.1.1 + q.1.2 = q.2.1 + q.2.2)
  let D := (T ×ˢ T).filter (fun t ↦ t.1 ≠ t.2 ∧ ∃ a ∈ B, ∃ b ∈ B,
    a + t.1 = b + t.2)
  let same := fun q : (ℕ × ℕ) × (ℕ × ℕ) ↦ q.1.2 = q.2.2
  have diag : (C.filter same).card ≤ (B ×ˢ T).card := by
    apply card_le_card_of_injOn Prod.fst
    · intro q h
      exact (mem_product.mp (mem_filter.mp (mem_filter.mp h).1).1).1
    · rintro ⟨⟨a,i⟩,b,j⟩ h ⟨⟨c,k⟩,d,l⟩ g e
      simp only [mem_coe, C, mem_filter, same, Prod.mk.injEq] at h g e ⊢
      omega
  have off : (C.filter (fun q ↦ ¬ same q)).card ≤ D.card := by
    apply card_le_card_of_injOn (fun q ↦ (q.1.2, q.2.2))
    · rintro ⟨⟨a,i⟩,b,j⟩ h
      simp only [mem_coe, C, mem_filter, mem_product, same] at h
      obtain ⟨⟨⟨⟨ha,hi⟩,hb,hj⟩,he⟩,hne⟩ := h
      exact mem_filter.mpr ⟨mem_product.mpr ⟨hi,hj⟩, hne, a, ha, b, hb, he⟩
    · rintro ⟨⟨a,i⟩,b,j⟩ h ⟨⟨c,k⟩,d,l⟩ g e
      simp only [mem_coe, C, mem_filter, mem_product, same, Prod.mk.injEq] at h g e ⊢
      have hd := sidon a h.1.1.1.1 b h.1.1.2.1 c g.1.1.1.1 d g.1.1.2.1 (by omega)
      omega
  rw [card_product] at diag
  change C.card ≤ B.card * T.card + D.card
  rw [← card_filter_add_card_filter_not (s := C) same]
  exact Nat.add_le_add diag off

/-- Zero pads a pair to a triple. Sorting the pair recovers the Sidon property. -/
lemma sidon_of_triples (B : Finset ℕ) (hz : 0 ∈ B)
    (hu : ∀ a₁ b₁ c₁ a₂ b₂ c₂ : ℕ,
      a₁ ∈ B → b₁ ∈ B → c₁ ∈ B → a₂ ∈ B → b₂ ∈ B → c₂ ∈ B →
      a₁ ≤ b₁ → b₁ ≤ c₁ → a₂ ≤ b₂ → b₂ ≤ c₂ →
      a₁ + b₁ + c₁ = a₂ + b₂ + c₂ → a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂) :
    ∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ B, ∀ d ∈ B, a + d = c + b → a = c ∨ a = b := by
  intro a ha b hb c hc d hd he
  have sorted (x y : ℕ) (hx : x ∈ B) (hy : y ∈ B) : min x y ∈ B ∧ max x y ∈ B := by
    rcases le_total x y with h | h
    · rw [min_eq_left h, max_eq_right h]
      exact ⟨hx,hy⟩
    · rw [min_eq_right h, max_eq_left h]
      exact ⟨hy,hx⟩
  obtain ⟨h₁,h₂⟩ := sorted a d ha hd
  obtain ⟨h₃,h₄⟩ := sorted c b hc hb
  have eq := hu 0 _ _ 0 _ _ hz h₁ h₂ hz h₃ h₄ (Nat.zero_le _) min_le_max
    (Nat.zero_le _) min_le_max (by simpa only [zero_add, min_add_max] using he)
  omega

set_option maxHeartbeats 600000 in
/-- The arithmetic is independent of the sets. Here n = |B|, t = |T|,
and r counts the ordered adjacent pairs. -/
lemma size_bound (p n t L r : ℕ) (e : ℝ)
    (hp : 0 < p) (hn : p < n) (he : 0 ≤ e) (he' : e ≤ 1)
    (hL : (L : ℝ) ≤ e * (p : ℝ)^3) (ht : (p : ℝ)^2 ≤ e * t)
    (hr : (p : ℝ) * r ≤ (1 + e) * (t : ℝ)^2)
    (hc : (n * t)^2 ≤ (p^3 + L) * (n * t + r)) :
    (n : ℝ) ≤ (1 + 5 * e) * p := by
  have hp' : 0 < (p : ℝ) := by exact_mod_cast hp
  have hn' : (p : ℝ) < n := by exact_mod_cast hn
  have nt : 0 < (t : ℝ) := by
    by_contra! h
    exact (pow_pos hp' 2).not_ge (ht.trans (mul_nonpos_of_nonneg_of_nonpos he h))
  have low : ((n : ℝ) * t)^2 ≤ ((p : ℝ)^3 + L) * ((n : ℝ) * t + r) := by
    exact_mod_cast hc
  have span : (p : ℝ)^3 + L ≤ (1 + e) * (p : ℝ)^3 := by
    rw [add_mul, one_mul]
    exact add_le_add le_rfl hL
  have upper : (p : ℝ)^2 * ((n : ℝ) * t + r) ≤ (1 + 2*e) * n * (t : ℝ)^2 := by
    have diag := mul_le_mul_of_nonneg_right ht (show 0 ≤ (n : ℝ) * t by positivity)
    have off := mul_le_mul hr hn'.le hp'.le (by positivity)
    linarith only [diag, off]
  have nn := hp'.trans hn'
  apply le_of_mul_le_mul_right _ (show 0 < (n : ℝ) * (t : ℝ)^2 by positivity)
  calc
    _ = ((n : ℝ) * t)^2 := by ring
    _ ≤ (1 + e) * (p : ℝ)^3 * ((n : ℝ) * t + r) :=
      low.trans (mul_le_mul_of_nonneg_right span (by positivity))
    _ = ((1 + e) * p) * ((p : ℝ)^2 * ((n : ℝ) * t + r)) := by ring
    _ ≤ ((1 + e) * p) * ((1 + 2*e) * n * (t : ℝ)^2) :=
      mul_le_mul_of_nonneg_left upper (by positivity)
    _ = (1 + e) * (1 + 2*e) * ((p : ℝ) * (n * (t : ℝ)^2)) := by ring
    _ ≤ (1 + 5*e) * ((p : ℝ) * (n * (t : ℝ)^2)) :=
      mul_le_mul_of_nonneg_right (by nlinarith [mul_le_mul_of_nonneg_left he' he]) (by positivity)
    _ = _ := by ring

theorem main : H1 → H2 → H3 → OMA.R_Erdos241_erdos_241_R3.H4 := by
  rintro lower upper ⟨ε, ho, hn, he⟩
  refine ⟨fun p ↦ 5 * ε p, ho.const_mul_left 5, fun p ↦ mul_nonneg (by norm_num) (hn p), ?_⟩
  filter_upwards [he, Asymptotics.isLittleO_iff.mp ho (show (0 : ℝ) < 1 by norm_num)]
    with p hp small
  rw [norm_one, one_mul, Real.norm_of_nonneg (hn p)] at small
  intro prime B hz hs hw hb hu hd
  rcases le_or_gt B.card p with h | h
  · have h' : (B.card : ℝ) ≤ p := by exact_mod_cast h
    have en := hn p
    exact h'.trans (le_mul_of_one_le_left (by positivity) (by linarith only [en]))
  obtain ⟨L, T, hT, hL, ht, hr⟩ := hp prime B hz hs hw hb hu hd h
  have count := (lower (p^3) L B T hs hT).trans
    (Nat.mul_le_mul_left _ (upper B T (sidon_of_triples B hz hu)))
  exact size_bound p B.card T.card L _ (ε p) prime.pos h (hn p) small hL ht hr count

end OMA.R_Erdos241_erdos_241_R3_H4_R2
