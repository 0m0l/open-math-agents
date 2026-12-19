import OMAStatements.S_mo_315892
import Mathlib
-- Credit: @pankajarm

open scoped BigOperators

namespace OMA.X209w1A

open OMA.S_mo_315892

theorem stdWeil_single_odd {g ℓ : ℕ} (P : Fin (2 * g) → ZMod ℓ) (j : Fin (2 * g)) (k : Fin g)
    (hj : j.val = 2 * k.val + 1) :
    stdWeil g ℓ P (Pi.single j 1) = P ⟨2 * k.1, by omega⟩ := by
  unfold stdWeil
  rw [Finset.sum_eq_single k]
  · have h1 : (⟨2 * k.1 + 1, by omega⟩ : Fin (2 * g)) = j := Fin.ext (by simp [hj])
    have h2 : (⟨2 * k.1, by omega⟩ : Fin (2 * g)) ≠ j := by
      intro h; have := congrArg Fin.val h; simp at this; omega
    rw [h1, Pi.single_eq_same, Pi.single_eq_of_ne h2]; ring
  · intro k' _ hk'
    have h1 : (⟨2 * k'.1 + 1, by omega⟩ : Fin (2 * g)) ≠ j := by
      intro h; have := congrArg Fin.val h; simp at this; exact hk' (Fin.ext (by omega))
    have h2 : (⟨2 * k'.1, by omega⟩ : Fin (2 * g)) ≠ j := by
      intro h; have := congrArg Fin.val h; simp at this; omega
    rw [Pi.single_eq_of_ne h1, Pi.single_eq_of_ne h2]; ring
  · intro h; exact absurd (Finset.mem_univ k) h

theorem stdWeil_single_even {g ℓ : ℕ} (P : Fin (2 * g) → ZMod ℓ) (j : Fin (2 * g)) (k : Fin g)
    (hj : j.val = 2 * k.val) :
    stdWeil g ℓ P (Pi.single j 1) = - P ⟨2 * k.1 + 1, by omega⟩ := by
  unfold stdWeil
  rw [Finset.sum_eq_single k]
  · have h1 : (⟨2 * k.1, by omega⟩ : Fin (2 * g)) = j := Fin.ext (by simp [hj])
    have h2 : (⟨2 * k.1 + 1, by omega⟩ : Fin (2 * g)) ≠ j := by
      intro h; have := congrArg Fin.val h; simp at this; omega
    rw [h1, Pi.single_eq_same, Pi.single_eq_of_ne h2]; ring
  · intro k' _ hk'
    have h1 : (⟨2 * k'.1 + 1, by omega⟩ : Fin (2 * g)) ≠ j := by
      intro h; have := congrArg Fin.val h; simp at this; omega
    have h2 : (⟨2 * k'.1, by omega⟩ : Fin (2 * g)) ≠ j := by
      intro h; have := congrArg Fin.val h; simp at this; exact hk' (Fin.ext (by omega))
    rw [Pi.single_eq_of_ne h1, Pi.single_eq_of_ne h2]; ring
  · intro h; exact absurd (Finset.mem_univ k) h

theorem stdWeil_smul_right {g ℓ : ℕ} (c : ZMod ℓ) (u v : Fin (2 * g) → ZMod ℓ) :
    stdWeil g ℓ u (vSmul c v) = c * stdWeil g ℓ u v := by
  unfold stdWeil vSmul
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun k _ => by ring)

theorem stdWeil_exists_one {ℓ : ℕ} [Fact (Nat.Prime ℓ)] {g : ℕ} (P : Fin (2 * g) → ZMod ℓ)
    (hP : P ≠ 0) : ∃ Q, stdWeil g ℓ P Q = 1 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hP
  simp only [Pi.zero_apply] at hi
  have hk : i.val / 2 < g := by omega
  rcases Nat.even_or_odd' i.val with ⟨m, hm | hm⟩
  · refine ⟨vSmul (P i)⁻¹ (Pi.single ⟨2 * (i.val / 2) + 1, by omega⟩ 1), ?_⟩
    rw [stdWeil_smul_right, stdWeil_single_odd P _ ⟨i.val / 2, hk⟩ rfl]
    have : (⟨2 * (i.val / 2), by omega⟩ : Fin (2 * g)) = i := Fin.ext (by simp; omega)
    simp only [this]
    exact inv_mul_cancel₀ hi
  · refine ⟨vSmul (-(P i)⁻¹) (Pi.single ⟨2 * (i.val / 2), by omega⟩ 1), ?_⟩
    rw [stdWeil_smul_right, stdWeil_single_even P _ ⟨i.val / 2, hk⟩ rfl]
    have : (⟨2 * (i.val / 2) + 1, by omega⟩ : Fin (2 * g)) = i := Fin.ext (by simp; omega)
    simp only [this]
    rw [neg_mul_neg]
    exact inv_mul_cancel₀ hi

theorem stdWeil_isWeil (ℓ : ℕ) [Fact (Nat.Prime ℓ)] (g : ℕ) : IsWeilPairing g ℓ (stdWeil g ℓ) := by
  refine ⟨?_, ?_, ?_, stdWeil_smul_right, ?_, ?_⟩
  · intro u₁ u₂ v
    unfold stdWeil vAdd
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun k _ => by ring)
  · intro c u v
    unfold stdWeil vSmul
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun k _ => by ring)
  · intro u v₁ v₂
    unfold stdWeil vAdd
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun k _ => by ring)
  · intro u
    unfold stdWeil
    exact Finset.sum_eq_zero (fun k _ => by ring)
  · intro u hu
    obtain ⟨Q, hQ⟩ := stdWeil_exists_one u hu
    exact ⟨Q, by rw [hQ]; exact one_ne_zero⟩

theorem weil_bilin {g ℓ : ℕ} {ω : (Fin (2 * g) → ZMod ℓ) → (Fin (2 * g) → ZMod ℓ) → ZMod ℓ}
    (hω : IsWeilPairing g ℓ ω) (P Q : Fin (2 * g) → ZMod ℓ) (a b c d : ZMod ℓ) :
    ω (vAdd (vSmul a P) (vSmul b Q)) (vAdd (vSmul c P) (vSmul d Q)) = (a * d - b * c) * ω P Q := by
  obtain ⟨h1, h2, h3, h4, h5, _⟩ := hω
  have hQP : ω Q P = - ω P Q := by
    have := h5 (vAdd P Q)
    rw [h1, h3, h3, h5, h5] at this
    linear_combination this
  rw [h1, h2, h2, h3, h3, h4, h4, h4, h4, h5, h5, hQP]
  ring

theorem weil_transport {g ℓ : ℕ} {ω : (Fin (2 * g) → ZMod ℓ) → (Fin (2 * g) → ZMod ℓ) → ZMod ℓ}
    (hω : IsWeilPairing g ℓ ω) (φ : (Fin (2 * g) → ZMod ℓ) ≃ₗ[ZMod ℓ] (Fin (2 * g) → ZMod ℓ)) :
    IsWeilPairing g ℓ (fun u v => ω (φ u) (φ v)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hω
  refine ⟨fun u₁ u₂ v => ?_, fun c u v => ?_, fun u v₁ v₂ => ?_, fun c u v => ?_,
    fun u => h5 _, fun u hu => ?_⟩
  · show ω (φ (u₁ + u₂)) (φ v) = _
    rw [map_add]; exact h1 _ _ _
  · show ω (φ (c • u)) (φ v) = _
    rw [map_smul]; exact h2 _ _ _
  · show ω (φ u) (φ (v₁ + v₂)) = _
    rw [map_add]; exact h3 _ _ _
  · show ω (φ u) (φ (c • v)) = _
    rw [map_smul]; exact h4 _ _ _
  · have : φ u ≠ 0 := by
      intro h; apply hu; simpa using congrArg φ.symm h
    obtain ⟨w, hw⟩ := h6 _ this
    exact ⟨φ.symm w, by simpa using hw⟩

theorem part2 (ℓ : ℕ) [Fact (Nat.Prime ℓ)] (g : ℕ)
    (ω : (Fin (2 * g) → ZMod ℓ) → (Fin (2 * g) → ZMod ℓ) → ZMod ℓ)
    (hω : IsWeilPairing g ℓ ω) (P Q : Fin (2 * g) → ZMod ℓ) (hPQ : LinIndep2 P Q) :
    (∀ a₁ b₁ a₂ b₂ : ZMod ℓ,
      vAdd (vSmul a₁ P) (vSmul b₁ Q) = vAdd (vSmul a₂ P) (vSmul b₂ Q) →
      a₁ = a₂ ∧ b₁ = b₂) ∧
    ((∃ u ∈ span2 P Q, ∃ v ∈ span2 P Q, ω u v ≠ 0) ↔ ω P Q ≠ 0) := by
  refine ⟨fun a₁ b₁ a₂ b₂ h => ?_, ⟨?_, fun h => ?_⟩⟩
  · have h' : vAdd (vSmul (a₁ - a₂) P) (vSmul (b₁ - b₂) Q) = 0 := by
      funext i
      have := congrFun h i
      simp only [vAdd, vSmul, Pi.zero_apply] at this ⊢
      linear_combination this
    obtain ⟨ha, hb⟩ := hPQ _ _ h'
    exact ⟨sub_eq_zero.mp ha, sub_eq_zero.mp hb⟩
  · rintro ⟨u, ⟨a, b, rfl⟩, v, ⟨c, d, rfl⟩, h⟩ h0
    rw [weil_bilin hω, h0, mul_zero] at h
    exact h rfl
  · have hP : P = vAdd (vSmul 1 P) (vSmul 0 Q) := by
      funext i; simp [vAdd, vSmul]
    have hQ : Q = vAdd (vSmul 0 P) (vSmul 1 Q) := by
      funext i; simp [vAdd, vSmul]
    exact ⟨P, ⟨1, 0, hP⟩, Q, ⟨0, 1, hQ⟩, h⟩

theorem part3 (ℓ : ℕ) [Fact (Nat.Prime ℓ)]
    (ω : (Fin (2 * 1) → ZMod ℓ) → (Fin (2 * 1) → ZMod ℓ) → ZMod ℓ)
    (hω : IsWeilPairing 1 ℓ ω) (P Q : Fin (2 * 1) → ZMod ℓ) (hPQ : LinIndep2 P Q) :
    ω P Q ≠ 0 := by
  let i0 : Fin (2 * 1) := ⟨0, by norm_num⟩
  let i1 : Fin (2 * 1) := ⟨1, by norm_num⟩
  have hi : ∀ i : Fin (2 * 1), i = i0 ∨ i = i1 := by
    intro i
    rcases i with ⟨n, hn⟩
    have : n = 0 ∨ n = 1 := by omega
    rcases this with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hP0 : P ≠ 0 := by
    intro h
    have := hPQ 1 0 (by funext i; simp [vAdd, vSmul, h])
    exact one_ne_zero this.1
  have hdet : P i0 * Q i1 - P i1 * Q i0 ≠ 0 := by
    intro hd
    obtain ⟨hq0, hp0⟩ := hPQ (Q i0) (-P i0) (by
      funext i
      rcases hi i with rfl | rfl
      · simp only [vAdd, vSmul, Pi.zero_apply]; ring
      · simp only [vAdd, vSmul, Pi.zero_apply]; linear_combination -hd)
    obtain ⟨hq1, hp1⟩ := hPQ (Q i1) (-P i1) (by
      funext i
      rcases hi i with rfl | rfl
      · simp only [vAdd, vSmul, Pi.zero_apply]; linear_combination hd
      · simp only [vAdd, vSmul, Pi.zero_apply]; ring)
    apply hP0
    funext i
    rcases hi i with rfl | rfl
    · simpa using hp0
    · simpa using hp1
  have hspan : ∀ u : Fin (2 * 1) → ZMod ℓ, ∃ a b : ZMod ℓ, u = vAdd (vSmul a P) (vSmul b Q) := by
    intro u
    refine ⟨(u i0 * Q i1 - u i1 * Q i0) / (P i0 * Q i1 - P i1 * Q i0),
      (P i0 * u i1 - P i1 * u i0) / (P i0 * Q i1 - P i1 * Q i0), ?_⟩
    funext i
    rcases hi i with rfl | rfl
    · simp only [vAdd, vSmul]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hdet]; ring
    · simp only [vAdd, vSmul]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hdet]; ring
  intro h0
  obtain ⟨_, _, _, _, _, h6⟩ := id hω
  obtain ⟨v, hv⟩ := h6 P hP0
  obtain ⟨a, b, rfl⟩ := hspan v
  have hP : P = vAdd (vSmul 1 P) (vSmul 0 Q) := by
    funext i; simp [vAdd, vSmul]
  have := weil_bilin hω P Q 1 0 a b
  rw [← hP, h0, mul_zero] at this
  exact hv this

theorem part4 (ℓ : ℕ) [Fact (Nat.Prime ℓ)] (g : ℕ) (hg : 2 ≤ g) :
    ∃ P Q : Fin (2 * g) → ZMod ℓ,
      LinIndep2 P Q ∧
      ∀ m : ZMod ℓ, ∀ u ∈ span2 P Q, ∀ v ∈ span2 P Q, m * stdWeil g ℓ u v = 0 := by
  let i0 : Fin (2 * g) := ⟨0, by omega⟩
  let i2 : Fin (2 * g) := ⟨2, by omega⟩
  have h02 : i0 ≠ i2 := by intro h; have := congrArg Fin.val h; simp [i0, i2] at this
  refine ⟨Pi.single i0 1, Pi.single i2 1, ?_, ?_⟩
  · intro a b h
    have e0 := congrFun h i0
    have e2 := congrFun h i2
    simp [vAdd, vSmul, Pi.single_apply, h02, h02.symm] at e0 e2
    exact ⟨e0, e2⟩
  · rintro m u ⟨a, b, rfl⟩ v ⟨c, d, rfl⟩
    unfold stdWeil
    rw [Finset.sum_eq_zero, mul_zero]
    intro k _
    have n0 : (⟨2 * k.1 + 1, by omega⟩ : Fin (2 * g)) ≠ i0 := by
      intro h; have := congrArg Fin.val h; simp [i0] at this
    have n2 : (⟨2 * k.1 + 1, by omega⟩ : Fin (2 * g)) ≠ i2 := by
      intro h; have := congrArg Fin.val h; simp [i2] at this
    simp only [vAdd, vSmul, Pi.single_eq_of_ne n0, Pi.single_eq_of_ne n2]
    ring

theorem part5 (ℓ : ℕ) [Fact (Nat.Prime ℓ)] (g : ℕ) (hg : 1 ≤ g)
    (P Q : Fin (2 * g) → ZMod ℓ) (hPQ : LinIndep2 P Q) :
    ∃ ω : (Fin (2 * g) → ZMod ℓ) → (Fin (2 * g) → ZMod ℓ) → ZMod ℓ,
      IsWeilPairing g ℓ ω ∧ ω P Q = 1 := by
  have hs : LinearIndependent (ZMod ℓ) ![P, Q] := by
    rw [LinearIndependent.pair_iff]
    intro s t h
    exact hPQ s t h
  let b := Module.Basis.sumExtend hs
  have hb : ∀ i : Fin 2, b (Sum.inl i) = ![P, Q] i := by
    intro i
    simp only [b, Module.Basis.sumExtend, Module.Basis.reindex_apply, Module.Basis.coe_extend]
    erw [Equiv.symm_symm, Equiv.trans_apply, Equiv.sumCongr_apply]
    classical
    erw [Equiv.Set.sumDiffSubset_apply_inl]
    simp
  have : Finite (Module.Basis.sumExtendIndex hs) := by
    have := Module.Finite.finite_basis b
    exact Finite.of_injective (fun x => (Sum.inr x : Fin 2 ⊕ _)) Sum.inr_injective
  letI : Fintype (Module.Basis.sumExtendIndex hs) := Fintype.ofFinite _
  have hcard : Fintype.card (Fin 2 ⊕ Module.Basis.sumExtendIndex hs) = 2 * g := by
    rw [← Module.finrank_eq_card_basis b, Module.finrank_fin_fun]
  rw [Fintype.card_sum, Fintype.card_fin] at hcard
  let e1 := Fintype.equivFinOfCardEq (show Fintype.card (Module.Basis.sumExtendIndex hs) = 2 * g - 2
    by omega)
  let E : (Fin 2 ⊕ Module.Basis.sumExtendIndex hs) ≃ Fin (2 * g) :=
    (Equiv.sumCongr (Equiv.refl _) e1).trans (finSumFinEquiv.trans (finCongr (by omega)))
  have hE : ∀ i : Fin 2, E (Sum.inl i) = ⟨i.val, by omega⟩ := by
    intro i
    apply Fin.ext
    simp [E]
  let b' := b.reindex E
  have hb' : ∀ i : Fin 2, b' ⟨i.val, by omega⟩ = ![P, Q] i := by
    intro i
    rw [Module.Basis.reindex_apply, ← hE i, Equiv.symm_apply_apply, hb]
  let φ := b'.equivFun
  have hφ : ∀ j : Fin (2 * g), φ (b' j) = Pi.single j 1 := by
    intro j
    funext x
    simp [φ, Module.Basis.equivFun_apply, Finsupp.single_apply, Pi.single_apply, eq_comm]
  refine ⟨fun u v => stdWeil g ℓ (φ u) (φ v), weil_transport (stdWeil_isWeil ℓ g) φ, ?_⟩
  have eP : φ P = Pi.single ⟨0, by omega⟩ 1 := by
    rw [← hφ]; exact congrArg φ (hb' 0).symm
  have eQ : φ Q = Pi.single ⟨1, by omega⟩ 1 := by
    rw [← hφ]; exact congrArg φ (hb' 1).symm
  show stdWeil g ℓ (φ P) (φ Q) = 1
  rw [eP, eQ, stdWeil_single_odd _ _ ⟨0, by omega⟩ rfl]
  simp

end OMA.X209w1A

open OMA.X209w1A in
theorem OMA.solution : type_of% @OMA.S_mo_315892.main := by
  refine ⟨fun ℓ _ g => ⟨stdWeil_isWeil ℓ g, fun P hP => stdWeil_exists_one P hP⟩,
    fun ℓ _ g ω hω P Q hPQ => part2 ℓ g ω hω P Q hPQ,
    fun ℓ _ ω hω P Q hPQ => part3 ℓ ω hω P Q hPQ,
    fun ℓ _ g hg => part4 ℓ g hg,
    fun ℓ _ g hg P Q hPQ => part5 ℓ g hg P Q hPQ⟩
