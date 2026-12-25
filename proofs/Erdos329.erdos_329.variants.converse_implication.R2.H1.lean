import OMAReductions.R_Erdos329_erdos_329_variants_converse_implication_R2

/-! A finite completion argument modulo thirteen, followed by a lift to naturals. -/

-- Credit: @bigdegenenergy.

namespace OMA.ModThirteenCompletion

local instance : Fact (Nat.Prime 13) := ⟨by decide⟩

private def blocks (i : Fin 4) : Finset (ZMod 13) :=
  ![({0, 1, 3, 9} : Finset (ZMod 13)), {0, 1, 4, 6}, {0, 1, 5, 11}, {0, 1, 8, 10}] i

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
private theorem block_table :
    ∀ x : ZMod 13, x ≠ 0 → x ≠ 1 → ∃ i : Fin 4, ∀ y : ZMod 13,
      IsSidon (↑({0, 1, x, y} : Finset (ZMod 13)) : Set (ZMod 13)) → y ∈ blocks i := by
  decide

private theorem blocks_properties :
    ∀ i : Fin 4, 0 ∈ blocks i ∧ 1 ∈ blocks i ∧ IsSidon (blocks i : Set (ZMod 13)) ∧
      ∀ d : ZMod 13, d ≠ 0 → d ∈ (blocks i).offDiag.image (fun p => p.1 - p.2) := by
  decide

-- The table only needs two extra residues: one fixes the block, and the other
-- tests whether an arbitrary member of the Sidon set belongs to that block.
private theorem choose_block {S : Set (ZMod 13)} (hS : IsSidon S)
    (h : S ⊆ {0, 1} ∨ 0 ∈ S ∧ 1 ∈ S) :
    ∃ i : Fin 4, S ⊆ (blocks i : Set (ZMod 13)) := by
  classical
  by_cases hsmall : S ⊆ {0, 1}
  · refine ⟨0, fun y hy => ?_⟩
    rcases (show y = 0 ∨ y = 1 by simpa using hsmall hy) with rfl | rfl
    · exact (blocks_properties 0).1
    · exact (blocks_properties 0).2.1
  · obtain ⟨x, hx, hx'⟩ : ∃ x ∈ S, x ∉ ({0, 1} : Set (ZMod 13)) := by
      simpa [Set.subset_def] using hsmall
    have h0 : x ≠ 0 := fun e => hx' (by simp [e])
    have h1 : x ≠ 1 := fun e => hx' (by simp [e])
    obtain ⟨hzero, hone⟩ := h.resolve_left hsmall
    obtain ⟨i, hi⟩ := block_table x h0 h1
    refine ⟨i, fun y hy => hi y (Set.IsSidon.subset hS ?_)⟩
    intro z hz
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · exact hzero
    · exact hone
    · exact hx
    · exact hy

private theorem affine_sidon {S : Set (ZMod 13)} (hS : IsSidon S)
    (a c : ZMod 13) (hc : c ≠ 0) : IsSidon ((fun x => x * c + a) '' S) := by
  intro _ hx _ hy _ hz _ hw heq
  obtain ⟨x, hx, rfl⟩ := hx
  obtain ⟨y, hy, rfl⟩ := hy
  obtain ⟨z, hz, rfl⟩ := hz
  obtain ⟨w, hw, rfl⟩ := hw
  have hmul : (x + z) * c = (y + w) * c := by
    apply add_right_cancel (b := a + a)
    simpa only [add_mul, add_assoc, add_left_comm, add_comm] using heq
  have hadd : x + z = y + w := (mul_right_cancel₀ hc hmul)
  rcases hS x hx y hy z hz w hw hadd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩

private theorem residue_completion {S : Set (ZMod 13)} (hS : IsSidon S) :
    ∃ T : Set (ZMod 13), S ⊆ T ∧ IsSidon T ∧
      ∀ d : ZMod 13, d ≠ 0 → ∃ u ∈ T, ∃ v ∈ T, u - v = d := by
  classical
  have hp : ∃ a b : ZMod 13, b ≠ a ∧ (S ⊆ {a, b} ∨ a ∈ S ∧ b ∈ S) := by
    by_cases h : ∃ a ∈ S, ∃ b ∈ S, b ≠ a
    · obtain ⟨a, ha, b, hb, hab⟩ := h
      exact ⟨a, b, hab, Or.inr ⟨ha, hb⟩⟩
    · by_cases hs : S.Nonempty
      · obtain ⟨a, ha⟩ := hs
        refine ⟨a, a + 1, by simp, Or.inl ?_⟩
        intro x hx
        have : x = a := by
          by_contra hn
          exact h ⟨a, ha, x, hx, hn⟩
        simp [this]
      · exact ⟨0, 1, by decide, Or.inl fun x hx => (hs ⟨x, hx⟩).elim⟩
  obtain ⟨a, b, hab, hp⟩ := hp
  let c := b - a
  have hc : c ≠ 0 := sub_ne_zero.mpr hab
  let f : ZMod 13 → ZMod 13 := fun x => (x - a) * c⁻¹
  let g : ZMod 13 → ZMod 13 := fun x => x * c + a
  have hf : ∀ x, g (f x) = x := by
    intro x
    simp [g, f, hc]
  have hfa : f a = 0 := by simp [f]
  have hfb : f b = 1 := by simp [f, ← show c = b - a from rfl, hc]
  have hfs : IsSidon (f '' S) := by
    have hfun : f = fun x => x * c⁻¹ + (-a) * c⁻¹ := by
      funext x
      change (x - a) * c⁻¹ = x * c⁻¹ + (-a) * c⁻¹
      rw [sub_mul, sub_eq_add_neg, neg_mul]
    rw [hfun]
    exact affine_sidon hS _ _ (inv_ne_zero hc)
  have hnorm : f '' S ⊆ {0, 1} ∨ 0 ∈ f '' S ∧ 1 ∈ f '' S := by
    rcases hp with hp | ⟨ha, hb⟩
    · left
      rintro _ ⟨x, hx, rfl⟩
      rcases (show x = a ∨ x = b by simpa using hp hx) with rfl | rfl
      · simp [hfa]
      · simp [hfb]
    · exact Or.inr ⟨⟨a, ha, hfa⟩, ⟨b, hb, hfb⟩⟩
  obtain ⟨i, hi⟩ := choose_block hfs hnorm
  refine ⟨g '' (blocks i : Set (ZMod 13)), ?_, affine_sidon (blocks_properties i).2.2.1 _ _ hc, ?_⟩
  · exact fun x hx => ⟨f x, hi ⟨x, hx, rfl⟩, hf x⟩
  · intro d hd
    have hmem := (blocks_properties i).2.2.2 (d * c⁻¹) (mul_ne_zero hd (inv_ne_zero hc))
    obtain ⟨⟨u, v⟩, huv, heq⟩ := Finset.mem_image.mp hmem
    obtain ⟨hu, hv, _⟩ := Finset.mem_offDiag.mp huv
    refine ⟨g u, ⟨u, hu, rfl⟩, g v, ⟨v, hv, rfl⟩, ?_⟩
    change u - v = d * c⁻¹ at heq
    change (u * c + a) - (v * c + a) = d
    rw [add_sub_add_right_eq_sub, ← sub_mul, heq]
    simp [hc]

private theorem lift_completion {A : Set ℕ} {T : Set (ZMod 13)}
    (hA : Set.InjOn (fun a : ℕ => (a : ZMod 13)) A)
    (hAT : (fun a : ℕ => (a : ZMod 13)) '' A ⊆ T) (hT : IsSidon T)
    (hcov : ∀ d : ZMod 13, d ≠ 0 → ∃ u ∈ T, ∃ v ∈ T, u - v = d) :
    ∃ D : Set ℕ, A ⊆ D ∧ IsPerfectDifferenceSet D 13 := by
  let r : ℕ → ZMod 13 := fun a => a
  let D := A ∪ ZMod.val '' (T \ r '' A)
  have hr (x : ZMod 13) : r x.val = x := ZMod.natCast_zmod_val x
  have hmaps : Set.MapsTo r D T := by
    intro a ha
    rcases ha with ha | ⟨x, hx, rfl⟩
    · exact hAT ⟨a, ha, rfl⟩
    · simpa only [hr] using hx.1
  have hinj : Set.InjOn r D := by
    intro a ha b hb e
    rcases ha with ha | ⟨x, hx, rfl⟩ <;> rcases hb with hb | ⟨y, hy, rfl⟩
    · exact hA ha hb e
    · exact (hy.2 ⟨a, ha, e.trans (hr y)⟩).elim
    · exact (hx.2 ⟨b, hb, e.symm.trans (hr x)⟩).elim
    · rw [hr, hr] at e
      exact congrArg ZMod.val e
  have hsurj : Set.SurjOn r D T := by
    intro x hx
    by_cases h : x ∈ r '' A
    · obtain ⟨a, ha, heq⟩ := h
      exact ⟨a, Or.inl ha, heq⟩
    · exact ⟨x.val, Or.inr ⟨x, ⟨hx, h⟩, rfl⟩, hr x⟩
  refine ⟨D, Set.subset_union_left, ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨a, b⟩ ⟨ha, hb, hab⟩
    exact sub_ne_zero.mpr (fun h => hab (hinj ha hb h))
  · rintro ⟨a, b⟩ ⟨ha, hb, hab⟩ ⟨c, d⟩ ⟨hc, hd, _⟩ h
    change r a - r b = r c - r d at h
    have eqsum : r a + r d = r c + r b := (sub_eq_sub_iff_add_eq_add).mp h
    rcases hT _ (hmaps ha) _ (hmaps hc) _ (hmaps hd) _ (hmaps hb) eqsum with h' | h'
    · exact Prod.ext (hinj ha hc h'.1) (hinj hb hd h'.2.symm)
    · exact (hab (hinj ha hb h'.1)).elim
  · intro d hd
    obtain ⟨u, hu, v, hv, huv⟩ := hcov d hd
    obtain ⟨a, ha, hura⟩ := hsurj hu
    obtain ⟨b, hb, hurb⟩ := hsurj hv
    have heq : r a - r b = d := by rw [hura, hurb, huv]
    refine ⟨(a, b), ⟨ha, hb, ?_⟩, heq⟩
    intro h
    change a = b at h
    exact hd (heq.symm.trans (by rw [h, sub_self]))

end OMA.ModThirteenCompletion

open OMA.ModThirteenCompletion in
theorem OMA.solution : OMA.R_Erdos329_erdos_329_variants_converse_implication_R2.H1 := by
  intro A hA hS
  obtain ⟨T, hAT, hT, hcov⟩ := residue_completion hS
  exact lift_completion hA hAT hT hcov
