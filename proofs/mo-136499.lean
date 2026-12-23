import OMAStatements.S_mo_136499

namespace OMA.S_mo_136499

open Equiv Finset

lemma ms_split {s t m : Multiset ℕ} (h : m ≤ s + t) :
    ∃ m1 m2, m1 ≤ s ∧ m2 ≤ t ∧ m = m1 + m2 := by
  refine ⟨m ∩ s, m - m ∩ s, Multiset.inter_le_right, ?_, ?_⟩
  · rw [Multiset.le_iff_count] at h ⊢
    intro x
    have := h x
    simp only [Multiset.count_add, Multiset.count_sub, Multiset.count_inter] at this ⊢
    omega
  · ext x
    simp only [Multiset.count_add, Multiset.count_sub, Multiset.count_inter]
    omega

variable {α : Type*} [Fintype α] [DecidableEq α]

omit [Fintype α] in
lemma inv_of_maps (σ : Perm α) (a : Finset α) (h : ∀ x ∈ a, σ x ∈ a) : a.image σ = a := by
  apply Finset.eq_of_subset_of_card_le
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
    exact h x hx
  · rw [Finset.card_image_of_injective _ σ.injective]

lemma bwd_cyc (σ : Perm α) : ∀ m ≤ σ.cycleType, ∃ a ⊆ σ.support,
    (∀ x ∈ a, σ x ∈ a) ∧ a.card = m.sum := by
  induction σ using Equiv.Perm.cycle_induction_on with
  | base_one =>
    intro m hm
    rw [Perm.cycleType_one, Multiset.le_zero] at hm
    subst hm
    exact ⟨∅, by simp, by simp, by simp⟩
  | base_cycles c hc =>
    intro m hm
    rw [hc.cycleType, Multiset.le_singleton] at hm
    rcases hm with rfl | rfl
    · exact ⟨∅, by simp, by simp, by simp⟩
    · exact ⟨c.support, subset_refl _, fun x hx => Perm.apply_mem_support.2 hx, by simp⟩
  | induction_disjoint σ τ hd _ ihσ ihτ =>
    intro m hm
    rw [hd.cycleType_mul] at hm
    obtain ⟨m1, m2, h1, h2, rfl⟩ := ms_split hm
    obtain ⟨a1, s1, i1, c1⟩ := ihσ m1 h1
    obtain ⟨a2, s2, i2, c2⟩ := ihτ m2 h2
    have hdisj := hd.disjoint_support
    refine ⟨a1 ∪ a2, ?_, ?_, ?_⟩
    · rw [hd.support_mul]; exact Finset.union_subset_union s1 s2
    · intro x hx
      rcases Finset.mem_union.1 hx with hx | hx
      · have : τ x = x := by
          rw [← Perm.notMem_support]
          exact Finset.disjoint_left.1 hdisj (s1 hx)
        simp only [Perm.mul_apply, this]
        exact Finset.mem_union_left _ (i1 x hx)
      · have hτ := i2 x hx
        have : σ (τ x) = τ x := by
          rw [← Perm.notMem_support]
          exact Finset.disjoint_right.1 hdisj (s2 hτ)
        simp only [Perm.mul_apply, this]
        exact Finset.mem_union_right _ hτ
    · rw [Finset.card_union_of_disjoint (Finset.disjoint_of_subset_left s1
        (Finset.disjoint_of_subset_right s2 hdisj)), c1, c2, Multiset.sum_add]

lemma sizes_bwd (σ : Perm α) (m : Multiset ℕ) (hm : m ≤ σ.partition.parts) :
    ∃ a : Finset α, a.image σ = a ∧ a.card = m.sum := by
  rw [Perm.parts_partition] at hm
  obtain ⟨m1, m2, h1, h2, rfl⟩ := ms_split hm
  obtain ⟨j, hj, rfl⟩ := Multiset.le_replicate_iff.1 h2
  obtain ⟨a1, s1, i1, c1⟩ := bwd_cyc σ m1 h1
  have hc : j ≤ (Finset.univ \ σ.support).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]; exact hj
  obtain ⟨b, hb, cb⟩ := Finset.exists_subset_card_eq hc
  have hdis : Disjoint a1 b := by
    rw [Finset.disjoint_left]
    intro x hx hxb
    exact (Finset.mem_sdiff.1 (hb hxb)).2 (s1 hx)
  refine ⟨a1 ∪ b, inv_of_maps _ _ ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_union.1 hx with hx | hx
    · exact Finset.mem_union_left _ (i1 x hx)
    · have : σ x = x := Perm.notMem_support.1 (Finset.mem_sdiff.1 (hb hx)).2
      rw [this]; exact Finset.mem_union_right _ hx
  · rw [Finset.card_union_of_disjoint hdis, c1, cb, Multiset.sum_add, Multiset.sum_replicate,
      smul_eq_mul, mul_one]

lemma sizes_fwd (σ : Perm α) (a : Finset α) (ha : a.image σ = a) :
    ∃ m ≤ σ.partition.parts, m.sum = a.card := by
  have h1 : ∀ x, σ x ∈ a ↔ x ∈ a := by
    intro x
    constructor
    · intro hx
      rw [← ha] at hx
      obtain ⟨y, hy, hxy⟩ := Finset.mem_image.1 hx
      rw [← σ.injective hxy]; exact hy
    · intro hx
      rw [← ha]; exact Finset.mem_image_of_mem _ hx
  have h2 : ∀ x, σ x ∉ a ↔ x ∉ a := fun x => not_congr (h1 x)
  set g1 := Perm.ofSubtype (σ.subtypePerm (p := fun x => x ∈ a) h1) with hg1
  set g2 := Perm.ofSubtype (σ.subtypePerm (p := fun x => x ∉ a) h2) with hg2
  have e1 : ∀ x ∈ a, g1 x = σ x := fun x hx => by
    rw [hg1, Perm.ofSubtype_apply_of_mem _ hx]; rfl
  have e1' : ∀ x ∉ a, g1 x = x := fun x hx => by
    rw [hg1, Perm.ofSubtype_apply_of_not_mem _ hx]
  have e2 : ∀ x ∉ a, g2 x = σ x := fun x hx => by
    rw [hg2, Perm.ofSubtype_apply_of_mem (p := fun x => x ∉ a) _ hx]; rfl
  have e2' : ∀ x ∈ a, g2 x = x := fun x hx => by
    rw [hg2, Perm.ofSubtype_apply_of_not_mem (p := fun x => x ∉ a) _ (not_not.2 hx)]
  have hd : Perm.Disjoint g1 g2 := by
    intro x
    by_cases hx : x ∈ a
    · exact Or.inr (e2' x hx)
    · exact Or.inl (e1' x hx)
  have hσ : σ = g1 * g2 := by
    ext x
    by_cases hx : x ∈ a
    · simp only [Perm.mul_apply, e2' x hx, e1 x hx]
    · have : σ x ∉ a := (h2 x).2 hx
      simp only [Perm.mul_apply, e2 x hx, e1' _ this]
  have s1 : g1.support ⊆ a := by
    intro x hx
    by_contra h
    exact Perm.mem_support.1 hx (e1' x h)
  have s2 : g2.support ⊆ aᶜ := by
    intro x hx
    rw [Finset.mem_compl]
    intro h
    exact Perm.mem_support.1 hx (e2' x h)
  have k1 := Finset.card_le_card s1
  have k2 := Finset.card_le_card s2
  rw [Finset.card_compl] at k2
  have hs : σ.support.card = g1.support.card + g2.support.card := by
    rw [hσ, hd.card_support_mul]
  refine ⟨g1.cycleType + Multiset.replicate (a.card - g1.support.card) 1, ?_, ?_⟩
  · rw [Perm.parts_partition, hσ, hd.cycleType_mul, add_assoc]
    refine add_le_add le_rfl ?_
    refine le_trans ?_ (Multiset.le_add_left _ _)
    rw [← hσ, hs]
    have := Finset.card_le_univ a
    exact (Multiset.replicate_le_replicate _).2 (by omega)
  · rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one, Perm.sum_cycleType]
    omega


def P {n : ℕ} (σ : Perm (Fin n)) : n.Partition :=
  ⟨σ.partition.parts, fun h => σ.partition.parts_pos h, by
    rw [σ.partition.parts_sum, Fintype.card_fin]⟩

lemma share_iff {n : ℕ} (σ τ : Perm (Fin n)) :
    ShareFixedSize σ τ ↔ ShareSubsum (P σ) (P τ) := by
  constructor
  · rintro ⟨a, b, ha, hb, h0, hn, hab⟩
    obtain ⟨m1, hm1, e1⟩ := sizes_fwd σ a ha
    obtain ⟨m2, hm2, e2⟩ := sizes_fwd τ b hb
    exact ⟨m1, m2, hm1, hm2, by omega, by omega, by omega⟩
  · rintro ⟨m1, m2, hm1, hm2, h0, hn, hab⟩
    obtain ⟨a, ha, e1⟩ := sizes_bwd σ m1 hm1
    obtain ⟨b, hb, e2⟩ := sizes_bwd τ m2 hm2
    exact ⟨a, b, ha, hb, by omega, by omega, by omega⟩

lemma parts_decomp {n : ℕ} (q : n.Partition) :
    q.parts = q.parts.filter (2 ≤ ·) +
      Multiset.replicate (n - (q.parts.filter (2 ≤ ·)).sum) 1 := by
  have h := Multiset.filter_add_not (2 ≤ ·) q.parts
  have hr : q.parts.filter (fun x => ¬ 2 ≤ x) =
      Multiset.replicate (Multiset.card (q.parts.filter (fun x => ¬ 2 ≤ x))) 1 := by
    apply Multiset.eq_replicate.2 ⟨rfl, ?_⟩
    intro b hb
    obtain ⟨hb1, hb2⟩ := Multiset.mem_filter.1 hb
    have := q.parts_pos hb1
    omega
  have hs := q.parts_sum
  rw [← h, hr, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one] at hs
  conv_lhs => rw [← h, hr]
  congr 2
  omega

lemma P_eq_iff {n : ℕ} (σ : Perm (Fin n)) (p : n.Partition) :
    P σ = p ↔ σ.cycleType = p.parts.filter (2 ≤ ·) := by
  constructor
  · rintro rfl
    exact Perm.filter_parts_partition_eq_cycleType.symm
  · intro h
    have h1 : (P σ).parts.filter (2 ≤ ·) = σ.cycleType :=
      Perm.filter_parts_partition_eq_cycleType
    apply Nat.Partition.ext
    rw [parts_decomp (P σ), parts_decomp p, h1, h]

def z {n : ℕ} (p : n.Partition) : ℕ :=
  ∏ k ∈ p.parts.toFinset, k ^ p.parts.count k * (p.parts.count k).factorial

lemma D_eq {n : ℕ} (p : n.Partition) :
    (n - (p.parts.filter (2 ≤ ·)).sum).factorial * (p.parts.filter (2 ≤ ·)).prod *
      ∏ k ∈ (p.parts.filter (2 ≤ ·)).toFinset, ((p.parts.filter (2 ≤ ·)).count k).factorial
      = z p := by
  set m := p.parts.filter (2 ≤ ·) with hm
  set r := n - m.sum with hr
  have hc1 : p.parts.count 1 = r := by
    have := congrArg (Multiset.count 1) (parts_decomp p)
    rw [Multiset.count_add, Multiset.count_replicate_self, ← hm,
      Multiset.count_filter_of_neg (by norm_num)] at this
    omega
  unfold z
  rw [← Finset.prod_filter_mul_prod_filter_not p.parts.toFinset (2 ≤ ·)]
  have hf : p.parts.toFinset.filter (2 ≤ ·) = m.toFinset := by
    rw [hm, Multiset.toFinset_filter]
  rw [hf]
  have hcm : ∀ k ∈ m.toFinset, p.parts.count k = m.count k := by
    intro k hk
    rw [hm, Multiset.count_filter_of_pos]
    exact (Multiset.mem_filter.1 (Multiset.mem_toFinset.1 hk)).2
  have e : ∏ k ∈ m.toFinset, k ^ p.parts.count k * (p.parts.count k).factorial =
      (∏ k ∈ m.toFinset, k ^ m.count k) * ∏ k ∈ m.toFinset, (m.count k).factorial := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun k hk => by rw [hcm k hk])
  rw [e, Finset.prod_multiset_count m]
  have hnot : ∏ k ∈ p.parts.toFinset.filter (fun x => ¬ 2 ≤ x),
      k ^ p.parts.count k * (p.parts.count k).factorial = r.factorial := by
    rw [Finset.prod_subset (s₂ := {1})]
    · simp [hc1]
    · intro x hx
      rw [Finset.mem_filter, Multiset.mem_toFinset] at hx
      have := p.parts_pos hx.1
      rw [Finset.mem_singleton]; omega
    · intro x hx hx'
      rw [Finset.mem_singleton] at hx
      subst hx
      have : p.parts.count 1 = 0 := by
        rw [Multiset.count_eq_zero]
        intro h1
        exact hx' (by rw [Finset.mem_filter, Multiset.mem_toFinset]; exact ⟨h1, by norm_num⟩)
      rw [this]; simp
  rw [hnot]
  ring

lemma card_P {n : ℕ} (p : n.Partition) :
    (#({σ | P σ = p} : Finset (Perm (Fin n))) : ℚ) * (z p : ℚ) = (n.factorial : ℚ) := by
  have h1 : ({σ | P σ = p} : Finset (Perm (Fin n))) =
      ({σ | σ.cycleType = p.parts.filter (2 ≤ ·)} : Finset (Perm (Fin n))) := by
    ext σ; simp [P_eq_iff]
  have h2 := Perm.card_of_cycleType_mul_eq (α := Fin n) (p.parts.filter (2 ≤ ·))
  rw [Fintype.card_fin] at h2
  rw [if_pos] at h2
  · rw [h1, ← D_eq p]
    exact_mod_cast h2
  · constructor
    · have := parts_decomp p
      have hs := p.parts_sum
      rw [this, Multiset.sum_add] at hs
      omega
    · intro a ha
      exact (Multiset.mem_filter.1 ha).2

lemma fiber {n : ℕ} (G : n.Partition → ℚ) :
    ∑ σ : Perm (Fin n), G (P σ) =
      ∑ p, (#({σ | P σ = p} : Finset (Perm (Fin n))) : ℚ) * G p := by
  rw [← Finset.sum_fiberwise Finset.univ P (fun σ => G (P σ))]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_congr rfl (fun σ hσ => by rw [(Finset.mem_filter.1 hσ).2]),
    Finset.sum_const, nsmul_eq_mul]


lemma solution_aux : ∀ n : ℕ, 0 < n →
    (Nat.card { pair : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) //
      ¬ ShareFixedSize pair.1 pair.2 } : ℚ) / (n.factorial : ℚ) ^ 2 =
      partitionProbability n := by
  classical
  intro n _
  let F : n.Partition → n.Partition → ℚ := fun p q => if ShareSubsum p q then 0 else 1
  let c : n.Partition → ℚ := fun p => (#({σ | P σ = p} : Finset (Perm (Fin n))) : ℚ)
  have hnf : (n.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have hc : ∀ p, c p = n.factorial * cycleTypeWeight p := by
    intro p
    have h := card_P p
    have hz : (z p : ℚ) ≠ 0 := by
      intro h0; rw [h0, mul_zero] at h; exact hnf h.symm
    show c p = n.factorial * (1 / (z p : ℚ))
    rw [← h]; field_simp; rfl
  have hcard : (Nat.card { pair : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) //
      ¬ ShareFixedSize pair.1 pair.2 } : ℚ) = ∑ σ : Perm (Fin n), ∑ τ : Perm (Fin n),
        F (P σ) (P τ) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
    push_cast
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => ?_
    simp only [F, share_iff]
    split_ifs <;> simp_all
  have hsum : ∑ σ : Perm (Fin n), ∑ τ : Perm (Fin n), F (P σ) (P τ) =
      ∑ p, c p * ∑ q, c q * F p q := by
    rw [Finset.sum_congr rfl (fun σ _ => fiber (F (P σ)))]
    exact fiber (fun p => ∑ q, c q * F p q)
  rw [hcard, hsum]
  unfold partitionProbability
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [hc p, hc q]
  simp only [F]
  split_ifs <;> field_simp <;> simp

end OMA.S_mo_136499

theorem OMA.solution : type_of% @OMA.S_mo_136499.main :=
  OMA.S_mo_136499.solution_aux
