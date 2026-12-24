import OMAStatements.S_kagey_080_greedy_squares

open OMA.S_kagey_080_greedy_squares

namespace GreedySq

lemma shareEdge_iff (x y a b : ℤ) : ShareEdge (x, y) (a, b) ↔
    (a = x + 1 ∧ b = y) ∨ (a = x - 1 ∧ b = y) ∨ (a = x ∧ b = y + 1) ∨ (a = x ∧ b = y - 1) := by
  unfold ShareEdge
  rcases abs_cases (x - a) with h | h <;> rcases abs_cases (y - b) with h' | h' <;>
    simp only [h.1, h'.1] <;> omega

lemma contacts_eq (S : Finset (ℤ × ℤ)) (x y : ℤ) : contacts S (x, y) =
    (if (x + 1, y) ∈ S then 1 else 0) + (if (x - 1, y) ∈ S then 1 else 0) +
    (if (x, y + 1) ∈ S then 1 else 0) + (if (x, y - 1) ∈ S then 1 else 0) := by
  have h : {p : ℤ × ℤ | p ∈ S ∧ ShareEdge (x, y) p} =
      ↑((({(x + 1, y), (x - 1, y), (x, y + 1), (x, y - 1)} : Finset (ℤ × ℤ))).filter (· ∈ S)) := by
    ext ⟨a, b⟩
    simp only [Set.mem_ofPred_eq, shareEdge_iff, Finset.coe_filter, Finset.mem_insert,
      Finset.mem_singleton, Prod.mk.injEq]
    tauto
  unfold contacts
  rw [h, Set.ncard_coe_finset, Finset.card_filter, Finset.sum_insert, Finset.sum_insert,
    Finset.sum_insert, Finset.sum_singleton]
  · ring
  all_goals
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    omega

/-- Membership form of a congruence. -/
def Rel (S T : Finset (ℤ × ℤ)) : Prop :=
  ∃ σ τ u v : ℤ, (σ = 1 ∨ σ = -1) ∧ (τ = 1 ∨ τ = -1) ∧
    ((∀ x y, (x, y) ∈ S ↔ (σ * x + u, τ * y + v) ∈ T) ∨
     (∀ x y, (x, y) ∈ S ↔ (σ * y + u, τ * x + v) ∈ T))

lemma sq1 {σ : ℤ} (h : σ = 1 ∨ σ = -1) : σ * σ = 1 := by rcases h with rfl | rfl <;> norm_num

lemma congr_iff (S T : Finset (ℤ × ℤ)) : OMA.S_kagey_080_greedy_squares.Congruent S T ↔ Rel S T := by
  unfold OMA.S_kagey_080_greedy_squares.Congruent Rel
  refine exists_congr fun σ => exists_congr fun τ => exists_congr fun u => exists_congr fun v =>
    and_congr_right fun hσ => and_congr_right fun hτ => or_congr ?_ ?_
  · constructor
    · rintro rfl x y
      simp only [Finset.mem_image, Prod.mk.injEq, Prod.exists]
      constructor
      · intro h; exact ⟨x, y, h, rfl, rfl⟩
      · rintro ⟨a, b, h, h1, h2⟩
        have : a = x := by rcases hσ with rfl | rfl <;> linarith
        have : b = y := by rcases hτ with rfl | rfl <;> linarith
        subst_vars; exact h
    · intro h
      ext ⟨a, b⟩
      simp only [Finset.mem_image, Prod.mk.injEq, Prod.exists]
      constructor
      · intro hh
        have e1 : σ * (σ * (a - u)) + u = a := by rw [← mul_assoc, sq1 hσ]; ring
        have e2 : τ * (τ * (b - v)) + v = b := by rw [← mul_assoc, sq1 hτ]; ring
        refine ⟨σ * (a - u), τ * (b - v), ?_, e1, e2⟩
        rw [h, e1, e2]; exact hh
      · rintro ⟨x, y, hh, rfl, rfl⟩
        exact (h x y).1 hh
  · constructor
    · rintro rfl x y
      simp only [Finset.mem_image, Prod.mk.injEq, Prod.exists]
      constructor
      · intro h; exact ⟨x, y, h, rfl, rfl⟩
      · rintro ⟨a, b, h, h1, h2⟩
        have : b = y := by rcases hσ with rfl | rfl <;> linarith
        have : a = x := by rcases hτ with rfl | rfl <;> linarith
        subst_vars; exact h
    · intro h
      ext ⟨a, b⟩
      simp only [Finset.mem_image, Prod.mk.injEq, Prod.exists]
      constructor
      · intro hh
        have e1 : σ * (σ * (a - u)) + u = a := by rw [← mul_assoc, sq1 hσ]; ring
        have e2 : τ * (τ * (b - v)) + v = b := by rw [← mul_assoc, sq1 hτ]; ring
        refine ⟨τ * (b - v), σ * (a - u), ?_, e1, e2⟩
        rw [h, e1, e2]; exact hh
      · rintro ⟨x, y, hh, rfl, rfl⟩
        exact (h x y).1 hh

lemma congr_card {S T : Finset (ℤ × ℤ)} (h : OMA.S_kagey_080_greedy_squares.Congruent S T) : T.card = S.card := by
  obtain ⟨σ, τ, u, v, hσ, hτ, h | h⟩ := h <;> rw [h] <;> apply Finset.card_image_of_injective <;>
    rintro ⟨a, b⟩ ⟨c, d⟩ h <;> simp only [Prod.mk.injEq] at h ⊢ <;>
    rcases hσ with rfl | rfl <;> rcases hτ with rfl | rfl <;> omega

lemma rel_refl (S : Finset (ℤ × ℤ)) : Rel S S :=
  ⟨1, 1, 0, 0, Or.inl rfl, Or.inl rfl, Or.inl fun x y => by simp⟩

lemma rel_symm {S T : Finset (ℤ × ℤ)} (h : Rel S T) : Rel T S := by
  obtain ⟨σ, τ, u, v, hσ, hτ, h | h⟩ := h
  · refine ⟨σ, τ, -σ * u, -τ * v, hσ, hτ, Or.inl fun x y => ?_⟩
    rw [h]
    have e1 : σ * (σ * x + -σ * u) + u = x := by linear_combination (x - u) * sq1 hσ
    have e2 : τ * (τ * y + -τ * v) + v = y := by linear_combination (y - v) * sq1 hτ
    rw [e1, e2]
  · refine ⟨τ, σ, -τ * v, -σ * u, hτ, hσ, Or.inr fun x y => ?_⟩
    rw [h]
    have e1 : σ * (σ * x + -σ * u) + u = x := by linear_combination (x - u) * sq1 hσ
    have e2 : τ * (τ * y + -τ * v) + v = y := by linear_combination (y - v) * sq1 hτ
    rw [e1, e2]

lemma mul1 {σ τ : ℤ} (h : σ = 1 ∨ σ = -1) (h' : τ = 1 ∨ τ = -1) : σ * τ = 1 ∨ σ * τ = -1 := by
  rcases h with rfl | rfl <;> rcases h' with rfl | rfl <;> norm_num

lemma rel_trans {S T U : Finset (ℤ × ℤ)} (h : Rel S T) (h' : Rel T U) : Rel S U := by
  obtain ⟨σ, τ, u, v, hσ, hτ, h | h⟩ := h <;>
  obtain ⟨σ', τ', u', v', hσ', hτ', h' | h'⟩ := h'
  · refine ⟨σ' * σ, τ' * τ, σ' * u + u', τ' * v + v', mul1 hσ' hσ, mul1 hτ' hτ,
      Or.inl fun x y => ?_⟩
    rw [h, h']; ring_nf
  · refine ⟨σ' * τ, τ' * σ, σ' * v + u', τ' * u + v', mul1 hσ' hτ, mul1 hτ' hσ,
      Or.inr fun x y => ?_⟩
    rw [h, h']; ring_nf
  · refine ⟨σ' * σ, τ' * τ, σ' * u + u', τ' * v + v', mul1 hσ' hσ, mul1 hτ' hτ,
      Or.inr fun x y => ?_⟩
    rw [h, h']; ring_nf
  · refine ⟨σ' * τ, τ' * σ, σ' * v + u', τ' * u + v', mul1 hσ' hτ, mul1 hτ' hσ,
      Or.inl fun x y => ?_⟩
    rw [h, h']; ring_nf

/-- A greedy step can be transported along a congruence. -/
lemma step_transport {S S' T : Finset (ℤ × ℤ)} (h : Rel S S') (hs : GreedyStep S T) :
    ∃ T', GreedyStep S' T' ∧ Rel T T' := by
  obtain ⟨σ, τ, u, v, hσ, hτ, h | h⟩ := h
  · have hc : ∀ x y, contacts S' (σ * x + u, τ * y + v) = contacts S (x, y) := by
      intro x y
      simp only [contacts_eq, h]
      rcases hσ with rfl | rfl <;> rcases hτ with rfl | rfl <;> ring_nf
    obtain ⟨⟨a, b⟩, hcS, hmax, rfl⟩ := hs
    refine ⟨insert (σ * a + u, τ * b + v) S', ⟨_, ?_, ?_, rfl⟩, σ, τ, u, v, hσ, hτ,
      Or.inl fun x y => ?_⟩
    · rwa [← h]
    · rintro ⟨x, y⟩ hd
      have e1 : σ * (σ * (x - u)) + u = x := by linear_combination (x - u) * sq1 hσ
      have e2 : τ * (τ * (y - v)) + v = y := by linear_combination (y - v) * sq1 hτ
      rw [hc, ← e1, ← e2, hc]
      apply hmax
      rw [h, e1, e2]; exact hd
    · simp only [Finset.mem_insert, Prod.mk.injEq, h]
      rcases hσ with rfl | rfl <;> rcases hτ with rfl | rfl <;>
        exact or_congr_left (by omega)
  · have hc : ∀ x y, contacts S' (σ * y + u, τ * x + v) = contacts S (x, y) := by
      intro x y
      simp only [contacts_eq, h]
      rcases hσ with rfl | rfl <;> rcases hτ with rfl | rfl <;> ring_nf
    obtain ⟨⟨a, b⟩, hcS, hmax, rfl⟩ := hs
    refine ⟨insert (σ * b + u, τ * a + v) S', ⟨_, ?_, ?_, rfl⟩, σ, τ, u, v, hσ, hτ,
      Or.inr fun x y => ?_⟩
    · rwa [← h]
    · rintro ⟨x, y⟩ hd
      have e1 : σ * (σ * (x - u)) + u = x := by linear_combination (x - u) * sq1 hσ
      have e2 : τ * (τ * (y - v)) + v = y := by linear_combination (y - v) * sq1 hτ
      rw [hc, ← e1, ← e2, hc]
      apply hmax
      rw [h, e1, e2]; exact hd
    · simp only [Finset.mem_insert, Prod.mk.injEq, h]
      rcases hσ with rfl | rfl <;> rcases hτ with rfl | rfl <;>
        exact or_congr_left (by omega)

/-- An `a` by `b` rectangle together with `k` consecutive cells of the next row, from `i` on. -/
noncomputable def F (a b i k : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Ico (0 : ℤ) a ×ˢ Finset.Ico (0 : ℤ) b) ∪ ({(a : ℤ)} ×ˢ Finset.Ico (i : ℤ) (i + k))

lemma mem_F (a b i k : ℕ) (x y : ℤ) : (x, y) ∈ F a b i k ↔
    (0 ≤ x ∧ x < a ∧ 0 ≤ y ∧ y < b) ∨ (x = a ∧ i ≤ y ∧ y < i + k) := by
  simp only [F, Finset.mem_union, Finset.mem_product, Finset.mem_Ico, Finset.mem_singleton]
  tauto

lemma F_card (a b i k : ℕ) : (F a b i k).card = a * b + k := by
  unfold F
  rw [Finset.card_union_of_disjoint]
  · simp
  · rw [Finset.disjoint_left]
    rintro ⟨x, y⟩ h h'
    simp only [Finset.mem_product, Finset.mem_Ico, Finset.mem_singleton] at h h'
    omega

lemma F_full (a b : ℕ) : F a b 0 b = F (a + 1) b 0 0 := by
  ext ⟨x, y⟩
  simp only [mem_F]
  push_cast
  omega

lemma contacts_rect (a b : ℕ) (x y : ℤ) (h : (x, y) ∉ F a b 0 0) :
    contacts (F a b 0 0) (x, y) ≤ 1 := by
  rw [contacts_eq]
  simp only [mem_F] at h ⊢
  split_ifs <;> omega

lemma contacts_part (a b i k : ℕ) (hk : i + k ≤ b) (x y : ℤ) (h : (x, y) ∉ F a b i k) :
    contacts (F a b i k) (x, y) ≤ 2 ∧ (2 ≤ contacts (F a b i k) (x, y) →
      x = a ∧ ((y + 1 = i ∧ 0 ≤ y) ∨ (y = i + k ∧ y < b))) := by
  rw [contacts_eq]
  simp only [mem_F] at h ⊢
  split_ifs <;> omega

lemma one_le_contacts (a b i : ℕ) (ha : 1 ≤ a) (hi : i < b) :
    1 ≤ contacts (F a b 0 0) ((a : ℤ), (i : ℤ)) := by
  rw [contacts_eq]
  simp only [mem_F]
  split_ifs <;> omega

lemma two_le_right (a b i k : ℕ) (ha : 1 ≤ a) (hk : 1 ≤ k) (hi : i + k < b) :
    2 ≤ contacts (F a b i k) ((a : ℤ), (i : ℤ) + k) := by
  have h1 : ((a : ℤ) - 1, (i : ℤ) + k) ∈ F a b i k := by rw [mem_F]; omega
  have h2 : ((a : ℤ), (i : ℤ) + k - 1) ∈ F a b i k := by rw [mem_F]; omega
  rw [contacts_eq, if_pos h1, if_pos h2]
  omega

lemma two_le_left (a b i k : ℕ) (ha : 1 ≤ a) (hk : 1 ≤ k) (hi : 1 ≤ i) (hb : i + k ≤ b) :
    2 ≤ contacts (F a b i k) ((a : ℤ), (i : ℤ) - 1) := by
  have h1 : ((a : ℤ) - 1, (i : ℤ) - 1) ∈ F a b i k := by rw [mem_F]; omega
  have h2 : ((a : ℤ), (i : ℤ) - 1 + 1) ∈ F a b i k := by rw [mem_F]; omega
  rw [contacts_eq, if_pos h1, if_pos h2]
  omega

lemma exists_neighbor {S : Finset (ℤ × ℤ)} {x y : ℤ} (h : 1 ≤ contacts S (x, y)) :
    (x + 1, y) ∈ S ∨ (x - 1, y) ∈ S ∨ (x, y + 1) ∈ S ∨ (x, y - 1) ∈ S := by
  by_contra hc
  simp only [not_or] at hc
  rw [contacts_eq, if_neg hc.1, if_neg hc.2.1, if_neg hc.2.2.1, if_neg hc.2.2.2] at h
  omega

lemma grow0 (a b i : ℕ) (ha : 1 ≤ a) (hi : i < b) : GreedyStep (F a b 0 0) (F a b i 1) := by
  refine ⟨((a : ℤ), (i : ℤ)), ?_, ?_, ?_⟩
  · rw [mem_F]; omega
  · rintro ⟨x, y⟩ h
    exact (contacts_rect a b x y h).trans (one_le_contacts a b i ha hi)
  · ext ⟨x, y⟩
    simp only [Finset.mem_insert, Prod.mk.injEq, mem_F]
    push_cast
    omega

lemma grow1 (a b i k : ℕ) (ha : 1 ≤ a) (hk : 1 ≤ k) (hi : i + k < b) :
    GreedyStep (F a b i k) (F a b i (k + 1)) := by
  refine ⟨((a : ℤ), (i : ℤ) + k), ?_, ?_, ?_⟩
  · rw [mem_F]; omega
  · rintro ⟨x, y⟩ h
    exact (contacts_part a b i k hi.le x y h).1.trans (two_le_right a b i k ha hk hi)
  · ext ⟨x, y⟩
    simp only [Finset.mem_insert, Prod.mk.injEq, mem_F]
    push_cast
    omega

lemma rect_swap (a b : ℕ) : Rel (F a b 0 0) (F b a 0 0) := by
  refine ⟨1, 1, 0, 0, Or.inl rfl, Or.inl rfl, Or.inr fun x y => ?_⟩
  simp only [mem_F]
  push_cast
  omega

/-- Reachable up to congruence. -/
def RC (S : Finset (ℤ × ℤ)) : Prop := ∃ T, Reachable T ∧ Rel T S

lemma RC_step {S S' : Finset (ℤ × ℤ)} (h : RC S) (hs : GreedyStep S S') : RC S' := by
  obtain ⟨T, hT, hr⟩ := h
  obtain ⟨T', hs', hr'⟩ := step_transport (rel_symm hr) hs
  exact ⟨T', hT.step hs', rel_symm hr'⟩

lemma RC_congr {S S' : Finset (ℤ × ℤ)} (h : RC S) (hs : Rel S S') : RC S' := by
  obtain ⟨T, hT, hr⟩ := h
  exact ⟨T, hT, rel_trans hr hs⟩

lemma RC_part (a b i : ℕ) (ha : 1 ≤ a) (h : RC (F a b 0 0)) (k : ℕ) (hk : 1 ≤ k)
    (hi : i + k ≤ b) : RC (F a b i k) := by
  induction k, hk using Nat.le_induction with
  | base => exact RC_step h (grow0 a b i ha (by omega))
  | succ k hk ih => exact RC_step (ih (by omega)) (grow1 a b i k ha hk (by omega))

lemma RC_succ (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (h : RC (F a b 0 0)) :
    RC (F (a + 1) b 0 0) := by
  rw [← F_full]
  exact RC_part a b 0 ha h b hb (by omega)

lemma RC_one (b : ℕ) (hb : 1 ≤ b) : RC (F b 1 0 0) := by
  induction b, hb using Nat.le_induction with
  | base =>
    refine ⟨_, Reachable.start, 1, 1, 0, 0, Or.inl rfl, Or.inl rfl, Or.inl fun x y => ?_⟩
    simp only [mem_F, Finset.mem_singleton, Prod.mk.injEq]
    push_cast
    omega
  | succ b hb ih => exact RC_succ b 1 hb le_rfl ih

lemma RC_rect (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) : RC (F a b 0 0) := by
  induction a, ha using Nat.le_induction with
  | base => exact RC_congr (RC_one b hb) (rect_swap b 1)
  | succ a ha ih => exact RC_succ a b ha hb ih

/-- Normal form up to congruence. -/
def Inv (S : Finset (ℤ × ℤ)) : Prop :=
  ∃ a b i k : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ k < b ∧ i + k ≤ b ∧ (k = 0 → i = 0) ∧ Rel (F a b i k) S

lemma inv_of (a b i k : ℕ) (ha : 1 ≤ a) (hk : 1 ≤ k) (hi : i + k ≤ b) {S : Finset (ℤ × ℤ)}
    (h : Rel (F a b i k) S) : Inv S := by
  rcases Nat.lt_or_ge k b with hkb | hkb
  · exact ⟨a, b, i, k, ha, by omega, hkb, hi, by omega, h⟩
  · obtain rfl : i = 0 := by omega
    obtain rfl : k = b := by omega
    rw [F_full] at h
    exact ⟨a + 1, k, 0, 0, by omega, hk, by omega, by omega, fun _ => rfl, h⟩

lemma inv_step {S T : Finset (ℤ × ℤ)} (h : Inv S) (hs : GreedyStep S T) : Inv T := by
  obtain ⟨a, b, i, k, ha, hb, hkb, hi, h0, hr⟩ := h
  obtain ⟨T', ⟨⟨x, y⟩, hc, hmax, rfl⟩, hr'⟩ := step_transport (rel_symm hr) hs
  suffices H : Inv (insert (x, y) (F a b i k)) by
    obtain ⟨a', b', i', k', h1, h2, h3, h4, h5, h6⟩ := H
    exact ⟨a', b', i', k', h1, h2, h3, h4, h5, rel_trans h6 (rel_symm hr')⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · obtain rfl := h0 rfl
    have h1 := exists_neighbor
      ((one_le_contacts a b 0 ha hb).trans (hmax _ (by rw [mem_F]; omega)))
    have h2 : (x = a ∧ 0 ≤ y ∧ y < b) ∨ (x = -1 ∧ 0 ≤ y ∧ y < b) ∨
        (y = b ∧ 0 ≤ x ∧ x < a) ∨ (y = -1 ∧ 0 ≤ x ∧ x < a) := by
      simp only [mem_F] at hc h1
      omega
    rcases h2 with ⟨rfl, h3, h4⟩ | ⟨rfl, h3, h4⟩ | ⟨rfl, h3, h4⟩ | ⟨rfl, h3, h4⟩
    · lift y to ℕ using h3
      refine inv_of a b y 1 ha le_rfl (by omega)
        ⟨1, 1, 0, 0, Or.inl rfl, Or.inl rfl, Or.inl fun p q => ?_⟩
      simp only [mem_F, Finset.mem_insert, Prod.mk.injEq]
      push_cast
      omega
    · lift y to ℕ using h3
      refine inv_of a b y 1 ha le_rfl (by omega)
        ⟨-1, 1, a - 1, 0, Or.inr rfl, Or.inl rfl, Or.inl fun p q => ?_⟩
      simp only [mem_F, Finset.mem_insert, Prod.mk.injEq]
      push_cast
      omega
    · lift x to ℕ using h3
      refine inv_of b a x 1 hb le_rfl (by omega)
        ⟨1, 1, 0, 0, Or.inl rfl, Or.inl rfl, Or.inr fun p q => ?_⟩
      simp only [mem_F, Finset.mem_insert, Prod.mk.injEq]
      push_cast
      omega
    · lift x to ℕ using h3
      refine inv_of b a x 1 hb le_rfl (by omega)
        ⟨1, -1, 0, b - 1, Or.inl rfl, Or.inr rfl, Or.inr fun p q => ?_⟩
      simp only [mem_F, Finset.mem_insert, Prod.mk.injEq]
      push_cast
      omega
  · have h2 : 2 ≤ contacts (F a b i k) (x, y) := by
      rcases Nat.lt_or_ge (i + k) b with h | h
      · exact (two_le_right a b i k ha hk h).trans (hmax _ (by rw [mem_F]; omega))
      · exact (two_le_left a b i k ha hk (by omega) hi).trans (hmax _ (by rw [mem_F]; omega))
    obtain ⟨rfl, ⟨h3, h4⟩ | ⟨rfl, h4⟩⟩ := (contacts_part a b i k hi x y hc).2 h2
    · lift y to ℕ using h4
      refine inv_of a b y (k + 1) ha (by omega) (by omega)
        ⟨1, 1, 0, 0, Or.inl rfl, Or.inl rfl, Or.inl fun p q => ?_⟩
      simp only [mem_F, Finset.mem_insert, Prod.mk.injEq]
      push_cast
      omega
    · refine inv_of a b i (k + 1) ha (by omega) (by omega)
        ⟨1, 1, 0, 0, Or.inl rfl, Or.inl rfl, Or.inl fun p q => ?_⟩
      simp only [mem_F, Finset.mem_insert, Prod.mk.injEq]
      push_cast
      omega

lemma inv_reachable {S : Finset (ℤ × ℤ)} (h : Reachable S) : Inv S := by
  induction h with
  | start =>
    refine ⟨1, 1, 0, 0, le_rfl, le_rfl, by omega, by omega, fun _ => rfl,
      1, 1, 0, 0, Or.inl rfl, Or.inl rfl, Or.inl fun x y => ?_⟩
    simp only [mem_F, Finset.mem_singleton, Prod.mk.injEq]
    push_cast
    omega
  | step _ hs ih => exact inv_step ih hs

/-- Canonical parameters: rectangles, rectangles minus a corner, and the remaining ones. -/
def Canon (a b i k : ℕ) : Prop :=
  1 ≤ a ∧ 1 ≤ b ∧ ((k = 0 ∧ i = 0 ∧ a ≤ b) ∨ (1 ≤ k ∧ k + 1 = b ∧ i = 0 ∧ a + 1 ≤ b) ∨
    (1 ≤ k ∧ k + 2 ≤ b ∧ 2 * i + k ≤ b))

lemma part_reflect (a b i j k : ℕ) (h : i + k + j = b) : Rel (F a b i k) (F a b j k) := by
  refine ⟨1, -1, 0, b - 1, Or.inl rfl, Or.inr rfl, Or.inl fun x y => ?_⟩
  simp only [mem_F]
  omega

lemma corner_swap (a b : ℕ) : Rel (F a (b + 1) 0 b) (F b (a + 1) 0 a) := by
  refine ⟨1, 1, 0, 0, Or.inl rfl, Or.inl rfl, Or.inr fun x y => ?_⟩
  simp only [mem_F]
  push_cast
  omega

lemma canon_exists {S : Finset (ℤ × ℤ)} (h : Inv S) :
    ∃ a b i k, Canon a b i k ∧ Rel (F a b i k) S := by
  obtain ⟨a, b, i, k, ha, hb, hkb, hi, h0, hr⟩ := h
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · obtain rfl := h0 rfl
    rcases le_total a b with hab | hab
    · exact ⟨a, b, 0, 0, ⟨ha, hb, Or.inl ⟨rfl, rfl, hab⟩⟩, hr⟩
    · exact ⟨b, a, 0, 0, ⟨hb, ha, Or.inl ⟨rfl, rfl, hab⟩⟩, rel_trans (rect_swap b a) hr⟩
  · rcases Nat.lt_or_ge (k + 1) b with hk2 | hk2
    · rcases Nat.lt_or_ge b (2 * i + k) with h2 | h2
      · exact ⟨a, b, b - k - i, k, ⟨ha, hb, Or.inr (Or.inr ⟨hk, hk2, by omega⟩)⟩,
          rel_trans (part_reflect a b _ i k (by omega)) hr⟩
      · exact ⟨a, b, i, k, ⟨ha, hb, Or.inr (Or.inr ⟨hk, hk2, h2⟩)⟩, hr⟩
    · obtain rfl : b = k + 1 := by omega
      have hr0 : Rel (F a (k + 1) 0 k) S := by
        rcases Nat.eq_zero_or_pos i with rfl | hi0
        · exact hr
        · exact rel_trans (part_reflect a (k + 1) 0 i k (by omega)) hr
      rcases Nat.lt_or_ge k a with hka | hka
      · exact ⟨k, a + 1, 0, a, ⟨hk, by omega, Or.inr (Or.inl ⟨ha, rfl, rfl, by omega⟩)⟩,
          rel_trans (corner_swap k a) hr0⟩
      · exact ⟨a, k + 1, 0, k, ⟨ha, hb, Or.inr (Or.inl ⟨hk, rfl, rfl, by omega⟩)⟩, hr0⟩

/-- `A` is the height of the bounding box. -/
def Ht (A a k : ℕ) : Prop := (k = 0 ∧ A = a) ∨ (1 ≤ k ∧ A = a + 1)

lemma F_box {A a b i k : ℕ} (hA : Ht A a k) (hi : i + k ≤ b) {x y : ℤ} (h : (x, y) ∈ F a b i k) :
    0 ≤ x ∧ x < A ∧ 0 ≤ y ∧ y < b := by
  rw [mem_F] at h
  unfold Ht at hA
  omega

lemma F_top {A a b i k : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hA : Ht A a k) :
    ∃ y : ℤ, ((A : ℤ) - 1, y) ∈ F a b i k := by
  rcases hA with ⟨rfl, rfl⟩ | ⟨h, rfl⟩
  · exact ⟨0, by rw [mem_F]; omega⟩
  · exact ⟨i, by rw [mem_F]; push_cast; omega⟩

lemma F_low {a b i k : ℕ} (ha : 1 ≤ a) {y : ℤ} (h0 : 0 ≤ y) (h1 : y < b) :
    ((0 : ℤ), y) ∈ F a b i k := by
  rw [mem_F]; omega

lemma dims {A a b i k A' a' b' i' k' : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hi : i + k ≤ b)
    (hA : Ht A a k) (ha' : 1 ≤ a') (hb' : 1 ≤ b') (hi' : i' + k' ≤ b') (hA' : Ht A' a' k')
    {σ τ u v : ℤ} (hσ : σ = 1 ∨ σ = -1) (hτ : τ = 1 ∨ τ = -1)
    (h : ∀ x y, (x, y) ∈ F a b i k ↔ (σ * x + u, τ * y + v) ∈ F a' b' i' k') :
    A = A' ∧ b = b' ∧ ((σ = 1 ∧ u = 0) ∨ (σ = -1 ∧ u = A - 1)) ∧
      ((τ = 1 ∧ v = 0) ∨ (τ = -1 ∧ v = b - 1)) := by
  obtain ⟨p, hp⟩ := F_top (b := b) (i := i) ha hb hA
  obtain ⟨q, hq⟩ := F_top (b := b') (i := i') ha' hb' hA'
  have f1 := F_box hA' hi' ((h _ _).1 (F_low ha (y := 0) le_rfl (by omega)))
  have f2 := F_box hA' hi' ((h _ _).1 (F_low ha (y := b - 1) (by omega) (by omega)))
  have f3 := F_box hA' hi' ((h _ _).1 hp)
  have key : ∀ x y, (x, y) ∈ F a' b' i' k' → (σ * (x - u), τ * (y - v)) ∈ F a b i k := by
    intro x y hxy
    rw [h]
    rcases hσ with rfl | rfl <;> rcases hτ with rfl | rfl <;> ring_nf <;> exact hxy
  have g1 := F_box hA hi (key _ _ (F_low ha' (y := 0) le_rfl (by omega)))
  have g2 := F_box hA hi (key _ _ (F_low ha' (y := b' - 1) (by omega) (by omega)))
  have g3 := F_box hA hi (key _ _ hq)
  rcases hσ with rfl | rfl <;> rcases hτ with rfl | rfl <;> omega

lemma dims_swap {A a b i k A' a' b' i' k' : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hi : i + k ≤ b)
    (hA : Ht A a k) (ha' : 1 ≤ a') (hb' : 1 ≤ b') (hi' : i' + k' ≤ b') (hA' : Ht A' a' k')
    {σ τ u v : ℤ} (hσ : σ = 1 ∨ σ = -1) (hτ : τ = 1 ∨ τ = -1)
    (h : ∀ x y, (x, y) ∈ F a b i k ↔ (σ * y + u, τ * x + v) ∈ F a' b' i' k') :
    A = b' ∧ b = A' ∧ ((σ = 1 ∧ u = 0) ∨ (σ = -1 ∧ u = b - 1)) ∧
      ((τ = 1 ∧ v = 0) ∨ (τ = -1 ∧ v = A - 1)) := by
  obtain ⟨p, hp⟩ := F_top (b := b) (i := i) ha hb hA
  obtain ⟨q, hq⟩ := F_top (b := b') (i := i') ha' hb' hA'
  have f1 := F_box hA' hi' ((h _ _).1 (F_low ha (y := 0) le_rfl (by omega)))
  have f2 := F_box hA' hi' ((h _ _).1 (F_low ha (y := b - 1) (by omega) (by omega)))
  have f3 := F_box hA' hi' ((h _ _).1 hp)
  have key : ∀ x y, (x, y) ∈ F a' b' i' k' → (τ * (y - v), σ * (x - u)) ∈ F a b i k := by
    intro x y hxy
    rw [h]
    rcases hσ with rfl | rfl <;> rcases hτ with rfl | rfl <;> ring_nf <;> exact hxy
  have g1 := F_box hA hi (key _ _ (F_low ha' (y := 0) le_rfl (by omega)))
  have g2 := F_box hA hi (key _ _ (F_low ha' (y := b' - 1) (by omega) (by omega)))
  have g3 := F_box hA hi (key _ _ hq)
  rcases hσ with rfl | rfl <;> rcases hτ with rfl | rfl <;> omega

lemma ht_exists (a k : ℕ) : ∃ A, Ht A a k := by
  rcases Nat.eq_zero_or_pos k with h | h
  · exact ⟨a, Or.inl ⟨h, rfl⟩⟩
  · exact ⟨a + 1, Or.inr ⟨h, rfl⟩⟩

lemma canon_unique {a b i k a' b' i' k' : ℕ} (hc : Canon a b i k) (hc' : Canon a' b' i' k')
    (hn : a * b + k = a' * b' + k') (hr : Rel (F a b i k) (F a' b' i' k')) :
    a = a' ∧ b = b' ∧ i = i' ∧ k = k' := by
  obtain ⟨A, hA⟩ := ht_exists a k
  obtain ⟨A', hA'⟩ := ht_exists a' k'
  obtain ⟨ha, hb, hc⟩ := hc
  obtain ⟨ha', hb', hc'⟩ := hc'
  obtain ⟨σ, τ, u, v, hσ, hτ, h | h⟩ := hr
  · obtain ⟨h1, h2, h3, h4⟩ := dims ha hb (by omega) hA ha' hb' (by omega) hA' hσ hτ h
    subst h1 h2
    have hak : a = a' ∧ k = k' := by
      rcases hA with ⟨rfl, rfl⟩ | ⟨hk, rfl⟩ <;> rcases hA' with ⟨rfl, e⟩ | ⟨hk', e⟩
      · exact ⟨e, rfl⟩
      · subst e
        have : (a' + 1) * b = a' * b + b := by ring
        omega
      · subst e
        have : (a + 1) * b = a * b + b := by ring
        omega
      · obtain rfl : a = a' := by omega
        exact ⟨rfl, by omega⟩
    obtain ⟨rfl, rfl⟩ := hak
    refine ⟨rfl, rfl, ?_, rfl⟩
    rcases hc with hc | hc | hc
    · omega
    · omega
    · obtain ⟨hk, hk2, hi⟩ := hc
      have hi' : 2 * i' + k ≤ b := by omega
      clear hc'
      have hAa : A = a + 1 := by unfold Ht at hA; omega
      subst hAa
      have e1 := h a 0
      have e2 := h a (b - 1)
      have e3 := h a i
      have e4 := h a (i + k - 1)
      have e5 := h a i'
      have e6 := h a (b - 1 - i')
      have e7 := h a (b - i' - k)
      rw [mem_F, mem_F] at e1 e2 e3 e4 e5 e6 e7
      clear h hn
      push_cast at h3
      rcases h3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h4 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  · obtain ⟨h1, h2, h3, h4⟩ := dims_swap ha hb (by omega) hA ha' hb' (by omega) hA' hσ hτ h
    subst h1 h2
    rcases hA with ⟨rfl, rfl⟩ | ⟨hk, rfl⟩ <;> rcases hA' with ⟨rfl, e⟩ | ⟨hk', rfl⟩
    · omega
    · have : A * (a' + 1) = a' * A + A := by ring
      omega
    · subst e
      have : b * (a + 1) = a * b + b := by ring
      omega
    · have hd : a' + 1 + k' = a + 1 + k := by
        have e1 : a * (a' + 1) = a * a' + a := by ring
        have e2 : a' * (a + 1) = a * a' + a' := by ring
        omega
      rcases hc with hc | hc | hc
      · omega
      · omega
      · exfalso
        have e1 := h a 0
        have e2 := h a ((a' : ℤ) + 1 - 1)
        have e3 := h a ((a' : ℤ) + 1 - 2)
        simp only [mem_F] at e1 e2 e3
        clear h hn
        push_cast at *
        rcases h3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h4 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega

/-- The rectangles with `n` cells. -/
def I1 (n : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  (n.divisors.filter (fun d => d ^ 2 ≤ n)).image (fun d => (d, n / d, 0, 0))

/-- The rectangles minus a corner with `n` cells. -/
def I2 (n : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  ((n + 1).divisors.filter (fun d => 2 ≤ d ∧ d ^ 2 ≤ n + 1)).image
    (fun d => (d - 1, (n + 1) / d, 0, (n + 1) / d - 1))

/-- The remaining figures with `n` cells. -/
def I3 (n : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  (((Finset.Ico 3 n).filter (fun b => 1 ≤ n % b ∧ n % b + 2 ≤ b)).sigma
    (fun b => Finset.range ((b - n % b) / 2 + 1))).image (fun p => (n / p.1, p.1, p.2, n % p.1))

lemma mem_I1 {n : ℕ} (hn : 0 < n) (a b i k : ℕ) : (a, b, i, k) ∈ I1 n ↔
    1 ≤ a ∧ a ≤ b ∧ i = 0 ∧ k = 0 ∧ a * b = n := by
  simp only [I1, Finset.mem_image, Finset.mem_filter, Nat.mem_divisors, Prod.mk.injEq]
  constructor
  · rintro ⟨d, ⟨⟨⟨c, rfl⟩, h0⟩, h1⟩, rfl, rfl, rfl, rfl⟩
    have hd : 0 < d := Nat.pos_of_mul_pos_right hn
    rw [Nat.mul_div_cancel_left _ hd]
    exact ⟨hd, le_of_mul_le_mul_left (by rwa [pow_two] at h1) hd, rfl, rfl, rfl⟩
  · rintro ⟨ha, hab, rfl, rfl, rfl⟩
    refine ⟨a, ⟨⟨dvd_mul_right _ _, hn.ne'⟩, ?_⟩, rfl, Nat.mul_div_cancel_left _ ha, rfl, rfl⟩
    rw [pow_two]; exact Nat.mul_le_mul_left a hab

lemma mem_I2 {n : ℕ} (a b i k : ℕ) : (a, b, i, k) ∈ I2 n ↔
    1 ≤ a ∧ a + 1 ≤ b ∧ i = 0 ∧ k + 1 = b ∧ a * b + k = n := by
  simp only [I2, Finset.mem_image, Finset.mem_filter, Nat.mem_divisors, Prod.mk.injEq]
  constructor
  · rintro ⟨d, ⟨⟨⟨c, hc⟩, h0⟩, h2, h1⟩, rfl, rfl, rfl, rfl⟩
    have hd : 0 < d := by omega
    rw [hc, Nat.mul_div_cancel_left _ hd]
    have hdc : d ≤ c := le_of_mul_le_mul_left (by rwa [pow_two, hc] at h1) hd
    obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
    have : (e + 1) * c = e * c + c := by ring
    refine ⟨by omega, by omega, rfl, by omega, ?_⟩
    rw [Nat.add_sub_cancel]
    omega
  · rintro ⟨ha, hab, rfl, rfl, rfl⟩
    have e : a * (k + 1) + k + 1 = (a + 1) * (k + 1) := by ring
    rw [e]
    refine ⟨a + 1, ⟨⟨dvd_mul_right _ _, by positivity⟩, by omega, ?_⟩, ?_⟩
    · rw [pow_two]; exact Nat.mul_le_mul_left _ hab
    · rw [Nat.mul_div_cancel_left _ (Nat.succ_pos a)]
      simp

lemma mem_I3 {n : ℕ} (a b i k : ℕ) : (a, b, i, k) ∈ I3 n ↔
    1 ≤ a ∧ 1 ≤ k ∧ k + 2 ≤ b ∧ 2 * i + k ≤ b ∧ a * b + k = n := by
  simp only [I3, Finset.mem_image, Finset.mem_sigma, Finset.mem_filter, Finset.mem_Ico,
    Finset.mem_range, Prod.mk.injEq, Sigma.exists]
  constructor
  · rintro ⟨b, i, ⟨⟨⟨h3, hbn⟩, h1, h2⟩, hi⟩, rfl, rfl, rfl, rfl⟩
    exact ⟨Nat.div_pos hbn.le (by omega), h1, h2, by omega, Nat.div_add_mod' n b⟩
  · rintro ⟨ha, hk, hkb, hi, rfl⟩
    have h1 : (a * b + k) % b = k := by
      rw [Nat.mul_add_mod', Nat.mod_eq_of_lt (by omega)]
    have h2 : (a * b + k) / b = a := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega)]
      omega
    have h3 : 1 * b ≤ a * b := Nat.mul_le_mul_right b ha
    refine ⟨b, i, ?_⟩
    rw [h1, h2]
    omega

/-- All canonical parameters for `n` cells. -/
def Idx (n : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) := I1 n ∪ I2 n ∪ I3 n

lemma mem_Idx {n : ℕ} (hn : 0 < n) (a b i k : ℕ) : (a, b, i, k) ∈ Idx n ↔
    Canon a b i k ∧ a * b + k = n := by
  simp only [Idx, Finset.mem_union, mem_I1 hn, mem_I2, mem_I3, Canon]
  omega

lemma card_Idx {n : ℕ} (hn : 0 < n) : (Idx n).card = formula n := by
  unfold Idx formula
  rw [Finset.card_union_of_disjoint, Finset.card_union_of_disjoint]
  · congr 1
    · congr 1
      · refine Finset.card_image_of_injective _ fun x y h => ?_
        simp only [Prod.mk.injEq] at h
        exact h.1
      · refine Finset.card_image_of_injOn fun x hx y hy h => ?_
        simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hx hy
        simp only [Prod.mk.injEq] at h
        omega
    · unfold I3
      rw [Finset.card_image_of_injective, Finset.card_sigma]
      · simp
      · rintro ⟨x, y⟩ ⟨z, w⟩ h
        simp only [Prod.mk.injEq] at h
        obtain ⟨-, rfl, rfl, -⟩ := h
        rfl
  · rw [Finset.disjoint_left]
    rintro ⟨a, b, i, k⟩ h h'
    rw [mem_I1 hn] at h
    rw [mem_I2] at h'
    omega
  · rw [Finset.disjoint_left]
    rintro ⟨a, b, i, k⟩ h h'
    rw [Finset.mem_union, mem_I1 hn, mem_I2] at h
    rw [mem_I3] at h'
    omega

/-- The congruence class of the figure with given parameters. -/
def cls (q : ℕ × ℕ × ℕ × ℕ) : Set (Finset (ℤ × ℤ)) :=
  {T | OMA.S_kagey_080_greedy_squares.Congruent (F q.1 q.2.1 q.2.2.1 q.2.2.2) T}

lemma class_eq {S T : Finset (ℤ × ℤ)} (h : Rel S T) :
    {U | OMA.S_kagey_080_greedy_squares.Congruent S U} =
      {U | OMA.S_kagey_080_greedy_squares.Congruent T U} := by
  ext U
  simp only [Set.mem_ofPred_eq, congr_iff]
  exact ⟨rel_trans (rel_symm h), rel_trans h⟩

lemma rel_card {S T : Finset (ℤ × ℤ)} (h : Rel S T) : T.card = S.card :=
  congr_card ((congr_iff S T).2 h)

lemma classes_eq {n : ℕ} (hn : 0 < n) : figureClasses n = cls '' (Idx n : Set _) := by
  ext C
  constructor
  · rintro ⟨S, hS, hc, rfl⟩
    obtain ⟨a, b, i, k, hcan, hr⟩ := canon_exists (inv_reachable hS)
    refine ⟨(a, b, i, k), ?_, class_eq hr⟩
    rw [Finset.mem_coe, mem_Idx hn]
    exact ⟨hcan, by rw [← F_card a b i k, ← rel_card hr, hc]⟩
  · rintro ⟨⟨a, b, i, k⟩, hq, rfl⟩
    rw [Finset.mem_coe, mem_Idx hn] at hq
    obtain ⟨⟨ha, hb, hc⟩, hcard⟩ := hq
    have hrc : RC (F a b i k) := by
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · obtain rfl : i = 0 := by omega
        exact RC_rect a b ha hb
      · exact RC_part a b i ha (RC_rect a b ha hb) k hk (by omega)
    obtain ⟨T, hT, hr⟩ := hrc
    exact ⟨T, hT, by rw [← rel_card hr, F_card, hcard], (class_eq hr).symm⟩

lemma cls_injOn {n : ℕ} (hn : 0 < n) : Set.InjOn cls (Idx n : Set _) := by
  rintro ⟨a, b, i, k⟩ h ⟨a', b', i', k'⟩ h' he
  rw [Finset.mem_coe, mem_Idx hn] at h h'
  have hm : F a' b' i' k' ∈ cls (a', b', i', k') := (congr_iff _ _).2 (rel_refl _)
  rw [← he] at hm
  obtain ⟨rfl, rfl, rfl, rfl⟩ :=
    canon_unique h.1 h'.1 (h.2.trans h'.2.symm) ((congr_iff _ _).1 hm)
  rfl

theorem count (n : ℕ) (hn : 0 < n) : (figureClasses n).encard = (formula n : ℕ∞) := by
  rw [classes_eq hn, (cls_injOn hn).encard_image, Set.encard_coe_eq_coe_finsetCard, card_Idx hn]

end GreedySq

theorem OMA.solution : type_of% @OMA.S_kagey_080_greedy_squares.main := by
  exact GreedySq.count
