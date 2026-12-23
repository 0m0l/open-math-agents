import OMAStatements.S_mo_350448

/-!
# Sidon sets in finite groups: the finite-field square case

Credit: @bigdegenenergy

The parabola over a finite field of odd characteristic gives a Sidon set of size exactly the
square root of the group order. The remaining lower-bound problem is restricted to groups
not isomorphic to any of these additive groups. The upper bound needs neither hypothesis:
split a Sidon set into two nearly equal parts and multiply across the split.
-/

namespace OMA.R_mo_350448_R3

open OMA.S_mo_350448

/-- The additive square of a finite field of odd characteristic has a Sidon set of field size. -/
def H1 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F], (2 : F) ≠ 0 →
    ∃ S : Finset (Multiplicative (F × F)), S.card = Fintype.card F ∧ IsSidonSubset S

/-- The remaining groups have a uniform positive square-root lower bound. -/
def H2 : Prop :=
  ∃ b : ℝ, 0 < b ∧ ∀ (G : Type) [Group G] [Fintype G],
    (¬ ∃ (F : Type) (_ : Field F) (_ : Fintype F),
      (2 : F) ≠ 0 ∧ Nonempty (G ≃* Multiplicative (F × F))) →
    ∃ S : Finset G, IsSidonSubset S ∧ b * Real.sqrt (Fintype.card G) ≤ (S.card : ℝ)

/-- The construction for the finite-field special case. -/
lemma quadratic_graph (F : Type) [Field F] [Fintype F] (htwo : (2 : F) ≠ 0) :
    ∃ S : Finset (Multiplicative (F × F)), S.card = Fintype.card F ∧ IsSidonSubset S := by
  classical
  let f : F ↪ Multiplicative (F × F) :=
    ⟨fun x => Multiplicative.ofAdd (x, x ^ 2), by
      intro x y h
      exact congrArg (fun t : Multiplicative (F × F) => t.toAdd.1) h⟩
  refine ⟨Finset.univ.map f, by simp, ?_⟩
  intro a ha b hb c hc d hd _ hac had _ _ _ he
  obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp ha
  obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hb
  obtain ⟨z, _, rfl⟩ := Finset.mem_map.mp hc
  obtain ⟨w, _, rfl⟩ := Finset.mem_map.mp hd
  have hsum : x + y = z + w :=
    congrArg (fun t : Multiplicative (F × F) => t.toAdd.1) he
  have hsq : x ^ 2 + y ^ 2 = z ^ 2 + w ^ 2 :=
    congrArg (fun t : Multiplicative (F × F) => t.toAdd.2) he
  have hdouble : (2 : F) * (x * y - z * w) = 0 := by
    linear_combination (x + y + z + w) * hsum - hsq
  have hprod : x * y = z * w := sub_eq_zero.mp ((mul_eq_zero.mp hdouble).resolve_left htwo)
  have hfactor : (x - z) * (x - w) = 0 := by
    linear_combination x * hsum - hprod
  rcases mul_eq_zero.mp hfactor with h | h
  · exact hac (congrArg f (sub_eq_zero.mp h))
  · exact had (congrArg f (sub_eq_zero.mp h))

lemma sidon_map {A B : Type} [Group A] [Group B] (e : A ≃* B) {S : Finset A}
    (hS : IsSidonSubset S) : IsSidonSubset (S.map e.toEquiv.toEmbedding) := by
  intro a ha b hb c hc d hd hab hac had hbc hbd hcd he
  obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp ha
  obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hb
  obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp hc
  obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hd
  apply hS x hx y hy z hz w hw (hab ∘ congrArg e) (hac ∘ congrArg e)
    (had ∘ congrArg e) (hbc ∘ congrArg e) (hbd ∘ congrArg e) (hcd ∘ congrArg e)
  apply e.injective
  change e x * e y = e z * e w at he
  simpa only [map_mul] using he

lemma sizes_bounded (G : Type) [Group G] [Fintype G] :
    {k : ℕ | ∃ S : Finset G, S.card = k ∧ IsSidonSubset S} ⊆ Set.Iic (Fintype.card G) := by
  rintro _ ⟨S, rfl, _⟩
  exact S.card_le_univ

lemma card_le_sid {G : Type} [Group G] [Fintype G] {S : Finset G} (hS : IsSidonSubset S) :
    S.card ≤ Sid G := by
  apply le_csSup (s := {k : ℕ | ∃ T : Finset G, T.card = k ∧ IsSidonSubset T})
  · exact ⟨Fintype.card G, fun _ h => sizes_bounded G h⟩
  · exact ⟨S, rfl, hS⟩

lemma exists_maximizer (G : Type) [Group G] [Fintype G] :
    ∃ S : Finset G, S.card = Sid G ∧ IsSidonSubset S := by
  let sizes := {k : ℕ | ∃ S : Finset G, S.card = k ∧ IsSidonSubset S}
  have hn : sizes.Nonempty := ⟨0, ∅, rfl, by simp [IsSidonSubset]⟩
  exact hn.csSup_mem ((Set.finite_Iic _).subset (sizes_bounded G))

lemma mul_card_le_of_disjoint {G : Type} [Group G] [Fintype G] {S A B : Finset G}
    (hs : IsSidonSubset S) (ha : A ⊆ S) (hb : B ⊆ S) (hd : Disjoint A B) :
    A.card * B.card ≤ Fintype.card G := by
  classical
  let f (p : A × B) : G := p.1.val * p.2.val
  have hinj : Function.Injective f := by
    rintro ⟨a, b⟩ ⟨c, d⟩ h
    change a.val * b.val = c.val * d.val at h
    by_cases hac : a.val = c.val
    · exact Prod.ext (Subtype.ext hac) (Subtype.ext (mul_left_cancel (hac ▸ h)))
    by_cases hbd : b.val = d.val
    · exact (hac (mul_right_cancel (hbd ▸ h))).elim
    have hne (u : A) (v : B) : u.val ≠ v.val :=
      fun eq => Finset.disjoint_left.mp hd u.property (eq ▸ v.property)
    exact (hs a (ha a.property) b (hb b.property) c (ha c.property) d (hb d.property)
      (hne a b) hac (hne a d) (hne c b).symm hbd (hne c d) h).elim
  simpa using Fintype.card_le_of_injective f hinj

lemma sid_upper (G : Type) [Group G] [Fintype G] :
    (Sid G : ℝ) / Real.sqrt (Fintype.card G) ≤ 3 := by
  classical
  obtain ⟨S, hsize, hs⟩ := exists_maximizer G
  obtain ⟨A, ha, hhalf⟩ := Finset.exists_subset_card_eq (s := S) (Nat.div_le_self S.card 2)
  have hcross := mul_card_le_of_disjoint hs ha
    (Finset.sdiff_subset (s := S) (t := A)) Finset.disjoint_sdiff
  rw [Finset.card_sdiff_of_subset ha, hhalf] at hcross
  let k := S.card / 2
  have hk : k ≤ S.card - k := by dsimp [k]; omega
  have hsq : k * k ≤ Fintype.card G := (Nat.mul_le_mul_left k hk).trans hcross
  have hkr : (k : ℝ) ≤ Real.sqrt (Fintype.card G) := by
    apply Real.le_sqrt_of_sq_le
    exact_mod_cast (by simpa [pow_two] using hsq : k ^ 2 ≤ Fintype.card G)
  have hpos : (1 : ℝ) ≤ Real.sqrt (Fintype.card G) := by
    apply Real.le_sqrt_of_sq_le
    simpa using (show (1 : ℝ) ≤ Fintype.card G by exact_mod_cast Fintype.card_pos (α := G))
  have hsize' : Sid G ≤ 2 * k + 1 := by dsimp [k]; omega
  have hreal : (Sid G : ℝ) ≤ 2 * (k : ℝ) + 1 := by exact_mod_cast hsize'
  apply (div_le_iff₀ (by linarith : 0 < Real.sqrt (Fintype.card G))).mpr
  linarith

theorem main : H1 → H2 → type_of% @OMA.S_mo_350448.main := by
  classical
  intro h₁ h₂
  obtain ⟨b, hb, hrest⟩ := h₂
  let c : ℝ := min 1 b
  have hc : 0 < c := lt_min (by norm_num) hb
  have hc1 : c ≤ 1 := min_le_left _ _
  have hcb : c ≤ b := min_le_right _ _
  refine ⟨c, 3, hc, by linarith, ?_⟩
  intro G _ _
  have hpos : 0 < Real.sqrt (Fintype.card G) := by positivity
  refine ⟨(le_div_iff₀ hpos).mpr ?_, sid_upper G⟩
  by_cases hex : ∃ (F : Type) (_ : Field F) (_ : Fintype F),
    (2 : F) ≠ 0 ∧ Nonempty (G ≃* Multiplicative (F × F))
  · obtain ⟨F, hF, hfin, htwo, ⟨e⟩⟩ := hex
    obtain ⟨S, hcard, hs⟩ := h₁ F htwo
    have hG : Fintype.card G = Fintype.card F * Fintype.card F := by
      rw [Fintype.card_congr e.toEquiv, Fintype.card_multiplicative, Fintype.card_prod]
    have hroot : Real.sqrt (Fintype.card G) = (Fintype.card F : ℝ) := by
      rw [hG, Nat.cast_mul, Real.sqrt_mul_self (by positivity)]
    have hle : Fintype.card F ≤ Sid G := by
      simpa only [Finset.card_map, hcard] using card_le_sid (sidon_map e.symm hs)
    calc
      c * Real.sqrt (Fintype.card G) ≤ 1 * Real.sqrt (Fintype.card G) :=
        mul_le_mul_of_nonneg_right hc1 hpos.le
      _ = (Fintype.card F : ℝ) := by rw [one_mul, hroot]
      _ ≤ (Sid G : ℝ) := by exact_mod_cast hle
  · obtain ⟨S, hs, hcard⟩ := hrest G hex
    exact ((mul_le_mul_of_nonneg_right hcb hpos.le).trans hcard).trans
      (by exact_mod_cast card_le_sid hs)

end OMA.R_mo_350448_R3
