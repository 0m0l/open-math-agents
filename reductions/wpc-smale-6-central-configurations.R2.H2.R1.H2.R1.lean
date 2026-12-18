import OMAReductions.R_wpc_smale_6_central_configurations_R2_H2_R1

/-!
# Reduction of `wpc-smale-6-central-configurations.R2.H2.R1.H2`

Eliminates all four vertex-index quantifiers (`x, y, i, j`) and normalizes total mass to
`∑ k, m k = 1` in the gauge-fixed Albouy-Chenciner exclusion hypothesis:
1. Proves mass-homogeneity invariance (`m ↦ m / ∑ m`) and reflection invariance (`q ↦ 1 - q`,
   swapping the gauge vertices `0` and `1` while preserving all pairwise distances and `V`).
2. Proves permutation invariance under `Equiv.Perm (Fin n)` and constructs explicit transpositions
   mapping `(0, 1, 2)` or `(0, 1, 2, 3)` onto any 3 or 4 pairwise distinct indices.
3. Splits the normalized exclusion into the two canonical edge-incidence classes:
   - `H1`: adjacent target edge `(0, 2)` relative to gauge `(0, 1)` for `3 ≤ n`, `∑ m = 1`;
   - `H2`: disjoint target edge `(2, 3)` relative to gauge `(0, 1)` for `4 ≤ n`, `∑ m = 1`.
-/

namespace OMA.R_wpc_smale_6_central_configurations_R2_H2_R1_H2_R1

private lemma perm_three {n : ℕ} (hn : 3 ≤ n) (a b c : Fin n)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ σ : Equiv.Perm (Fin n),
      σ ⟨0, by omega⟩ = a ∧ σ ⟨1, by omega⟩ = b ∧ σ ⟨2, by omega⟩ = c := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let i2 : Fin n := ⟨2, by omega⟩
  have h01 : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; simp [i0, i1] at this
  have h02 : i0 ≠ i2 := by intro h; have := congrArg Fin.val h; simp [i0, i2] at this
  have h12 : i1 ≠ i2 := by intro h; have := congrArg Fin.val h; simp [i1, i2] at this
  let σ₁ : Equiv.Perm (Fin n) := Equiv.swap i0 a
  have hσ₁0 : σ₁ i0 = a := Equiv.swap_apply_left i0 a
  let b₁ : Fin n := σ₁.symm b
  have hb₁0 : b₁ ≠ i0 := by
    intro h
    apply hab
    calc
      a = σ₁ i0 := hσ₁0.symm
      _ = σ₁ b₁ := by rw [h]
      _ = b := σ₁.apply_symm_apply b
  let σ₂ : Equiv.Perm (Fin n) := σ₁ * Equiv.swap i1 b₁
  have hσ₂0 : σ₂ i0 = a := by
    change σ₁ (Equiv.swap i1 b₁ i0) = a
    rw [Equiv.swap_apply_of_ne_of_ne h01 hb₁0.symm, hσ₁0]
  have hσ₂1 : σ₂ i1 = b := by
    change σ₁ (Equiv.swap i1 b₁ i1) = b
    rw [Equiv.swap_apply_left]
    exact σ₁.apply_symm_apply b
  let c₂ : Fin n := σ₂.symm c
  have hc₂0 : c₂ ≠ i0 := by
    intro h
    apply hac
    calc
      a = σ₂ i0 := hσ₂0.symm
      _ = σ₂ c₂ := by rw [h]
      _ = c := σ₂.apply_symm_apply c
  have hc₂1 : c₂ ≠ i1 := by
    intro h
    apply hbc
    calc
      b = σ₂ i1 := hσ₂1.symm
      _ = σ₂ c₂ := by rw [h]
      _ = c := σ₂.apply_symm_apply c
  let σ₃ : Equiv.Perm (Fin n) := σ₂ * Equiv.swap i2 c₂
  refine ⟨σ₃, ?_, ?_, ?_⟩
  · change σ₂ (Equiv.swap i2 c₂ i0) = a
    rw [Equiv.swap_apply_of_ne_of_ne h02 hc₂0.symm, hσ₂0]
  · change σ₂ (Equiv.swap i2 c₂ i1) = b
    rw [Equiv.swap_apply_of_ne_of_ne h12 hc₂1.symm, hσ₂1]
  · change σ₂ (Equiv.swap i2 c₂ i2) = c
    rw [Equiv.swap_apply_left]
    exact σ₂.apply_symm_apply c

private lemma perm_four {n : ℕ} (hn : 4 ≤ n) (a b c d : Fin n)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    ∃ σ : Equiv.Perm (Fin n),
      σ ⟨0, by omega⟩ = a ∧ σ ⟨1, by omega⟩ = b ∧
      σ ⟨2, by omega⟩ = c ∧ σ ⟨3, by omega⟩ = d := by
  obtain ⟨σ₃, h0, h1, h2⟩ := perm_three (by omega) a b c hab hac hbc
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let i2 : Fin n := ⟨2, by omega⟩
  let i3 : Fin n := ⟨3, by omega⟩
  have h03 : i0 ≠ i3 := by intro h; have := congrArg Fin.val h; simp [i0, i3] at this
  have h13 : i1 ≠ i3 := by intro h; have := congrArg Fin.val h; simp [i1, i3] at this
  have h23 : i2 ≠ i3 := by intro h; have := congrArg Fin.val h; simp [i2, i3] at this
  let d₃ : Fin n := σ₃.symm d
  have hd₃0 : d₃ ≠ i0 := by
    intro h; apply had
    calc a = σ₃ i0 := h0.symm
      _ = σ₃ d₃ := by rw [h]
      _ = d := σ₃.apply_symm_apply d
  have hd₃1 : d₃ ≠ i1 := by
    intro h; apply hbd
    calc b = σ₃ i1 := h1.symm
      _ = σ₃ d₃ := by rw [h]
      _ = d := σ₃.apply_symm_apply d
  have hd₃2 : d₃ ≠ i2 := by
    intro h; apply hcd
    calc c = σ₃ i2 := h2.symm
      _ = σ₃ d₃ := by rw [h]
      _ = d := σ₃.apply_symm_apply d
  let σ₄ : Equiv.Perm (Fin n) := σ₃ * Equiv.swap i3 d₃
  refine ⟨σ₄, ?_, ?_, ?_, ?_⟩
  · change σ₃ (Equiv.swap i3 d₃ i0) = a
    rw [Equiv.swap_apply_of_ne_of_ne h03 hd₃0.symm, h0]
  · change σ₃ (Equiv.swap i3 d₃ i1) = b
    rw [Equiv.swap_apply_of_ne_of_ne h13 hd₃1.symm, h1]
  · change σ₃ (Equiv.swap i3 d₃ i2) = c
    rw [Equiv.swap_apply_of_ne_of_ne h23 hd₃2.symm, h2]
  · change σ₃ (Equiv.swap i3 d₃ i3) = d
    rw [Equiv.swap_apply_left]
    exact σ₃.apply_symm_apply d

private lemma V_perm_scale {n : ℕ} (m : Fin n → ℝ) (q : Fin n → ℂ) (S : ℝ)
    (σ : Equiv.Perm (Fin n)) (u v : Fin n) :
    (∑ k ∈ Finset.univ.erase u,
      (m (σ k) / S) / ‖q (σ k) - q (σ u)‖ ^ 3 *
        (‖q (σ k) - q (σ v)‖ ^ 2 - ‖q (σ k) - q (σ u)‖ ^ 2 - ‖q (σ u) - q (σ v)‖ ^ 2)) =
    S⁻¹ * (∑ k ∈ Finset.univ.erase (σ u),
      m k / ‖q k - q (σ u)‖ ^ 3 *
        (‖q k - q (σ v)‖ ^ 2 - ‖q k - q (σ u)‖ ^ 2 - ‖q (σ u) - q (σ v)‖ ^ 2)) := by
  rw [Finset.mul_sum]
  refine Finset.sum_bij (fun k _ => σ k) ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_erase] at hk ⊢
    exact ⟨fun h => hk.1 (σ.injective h), Finset.mem_univ _⟩
  · intro k₁ _ k₂ _ h
    exact σ.injective h
  · intro k hk
    rw [Finset.mem_erase] at hk
    refine ⟨σ.symm k, ?_, σ.apply_symm_apply k⟩
    rw [Finset.mem_erase]
    refine ⟨?_, Finset.mem_univ _⟩
    intro h
    apply hk.1
    rw [← σ.apply_symm_apply k, h]
  · intro k _
    ring

private lemma ac_perm_scale {n : ℕ} (hn : 2 ≤ n) {m : Fin n → ℝ} {q : Fin n → ℂ} {S : ℝ}
    {x y : Fin n} (σ : Equiv.Perm (Fin n)) (h0 : σ ⟨0, by omega⟩ = x)
    (h1 : σ ⟨1, by omega⟩ = y)
    (hac : ∀ u v,
      (∑ k ∈ Finset.univ.erase u,
        m k / ‖q k - q u‖ ^ 3 * (‖q k - q v‖ ^ 2 - ‖q k - q u‖ ^ 2 - ‖q u - q v‖ ^ 2)) +
      (∑ k ∈ Finset.univ.erase v,
        m k / ‖q k - q v‖ ^ 3 * (‖q k - q u‖ ^ 2 - ‖q k - q v‖ ^ 2 - ‖q v - q u‖ ^ 2)) =
      ((∑ k ∈ Finset.univ.erase x,
        m k / ‖q k - q x‖ ^ 3 * (‖q k - q y‖ ^ 2 - ‖q k - q x‖ ^ 2 - ‖q x - q y‖ ^ 2)) +
       (∑ k ∈ Finset.univ.erase y,
        m k / ‖q k - q y‖ ^ 3 * (‖q k - q x‖ ^ 2 - ‖q k - q y‖ ^ 2 - ‖q y - q x‖ ^ 2))) *
        ‖q u - q v‖ ^ 2) :
    let m' : Fin n → ℝ := fun k => m (σ k) / S
    let q' : Fin n → ℂ := fun k => q (σ k)
    let V' := fun u v => ∑ k ∈ Finset.univ.erase u,
      m' k / ‖q' k - q' u‖ ^ 3 * (‖q' k - q' v‖ ^ 2 - ‖q' k - q' u‖ ^ 2 - ‖q' u - q' v‖ ^ 2)
    ∀ u v, V' u v + V' v u = (V' ⟨0, by omega⟩ ⟨1, by omega⟩ + V' ⟨1, by omega⟩ ⟨0, by omega⟩) *
      ‖q' u - q' v‖ ^ 2 := by
  intro m' q' V' u v
  dsimp only [V', m', q']
  rw [V_perm_scale m q S σ u v, V_perm_scale m q S σ v u,
    V_perm_scale m q S σ ⟨0, by omega⟩ ⟨1, by omega⟩,
    V_perm_scale m q S σ ⟨1, by omega⟩ ⟨0, by omega⟩, h0, h1]
  rw [← mul_add, ← mul_add, mul_assoc, hac (σ u) (σ v)]

private lemma ac_reflect {n : ℕ} {m : Fin n → ℝ} {q : Fin n → ℂ} {x y : Fin n}
    (hac : ∀ u v,
      (∑ k ∈ Finset.univ.erase u,
        m k / ‖q k - q u‖ ^ 3 * (‖q k - q v‖ ^ 2 - ‖q k - q u‖ ^ 2 - ‖q u - q v‖ ^ 2)) +
      (∑ k ∈ Finset.univ.erase v,
        m k / ‖q k - q v‖ ^ 3 * (‖q k - q u‖ ^ 2 - ‖q k - q v‖ ^ 2 - ‖q v - q u‖ ^ 2)) =
      ((∑ k ∈ Finset.univ.erase x,
        m k / ‖q k - q x‖ ^ 3 * (‖q k - q y‖ ^ 2 - ‖q k - q x‖ ^ 2 - ‖q x - q y‖ ^ 2)) +
       (∑ k ∈ Finset.univ.erase y,
        m k / ‖q k - q y‖ ^ 3 * (‖q k - q x‖ ^ 2 - ‖q k - q y‖ ^ 2 - ‖q y - q x‖ ^ 2))) *
        ‖q u - q v‖ ^ 2) :
    let q₁ : Fin n → ℂ := fun k => 1 - q k
    let V₁ := fun u v => ∑ k ∈ Finset.univ.erase u,
      m k / ‖q₁ k - q₁ u‖ ^ 3 * (‖q₁ k - q₁ v‖ ^ 2 - ‖q₁ k - q₁ u‖ ^ 2 - ‖q₁ u - q₁ v‖ ^ 2)
    ∀ u v, V₁ u v + V₁ v u = (V₁ y x + V₁ x y) * ‖q₁ u - q₁ v‖ ^ 2 := by
  intro q₁ V₁ u v
  have hnorm : ∀ a b : Fin n, ‖q₁ a - q₁ b‖ = ‖q a - q b‖ := by
    intro a b
    have hsub : q₁ a - q₁ b = -(q a - q b) := by simp [q₁]
    rw [hsub, norm_neg]
  have hV : ∀ a b : Fin n, V₁ a b = ∑ k ∈ Finset.univ.erase a,
      m k / ‖q k - q a‖ ^ 3 * (‖q k - q b‖ ^ 2 - ‖q k - q a‖ ^ 2 - ‖q a - q b‖ ^ 2) := by
    intro a b
    dsimp only [V₁]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hnorm k a, hnorm k b, hnorm a b]
  rw [hV u v, hV v u, hV y x, hV x y, hnorm u v, add_comm (∑ k ∈ Finset.univ.erase y, _)]
  exact hac u v

/-- Normalized Albouy-Chenciner exclusion for an adjacent target edge `(0, 2)` relative to gauge
`(0, 1)` with `3 ≤ n` and unit total mass `∑ m = 1`. -/
def H1 : Prop :=
  ∀ (n : ℕ) (hn : 3 ≤ n) (m : Fin n → ℝ), (∀ i, 0 < m i) → (∑ i, m i = 1) →
    ∀ l r : ℝ, 0 < l → l < r →
      ∃ t ∈ Set.Ioo l r, ∀ q : Fin n → ℂ, Function.Injective q →
        q ⟨0, by omega⟩ = 0 → q ⟨1, by omega⟩ = 1 →
        let V := fun u v => ∑ k ∈ Finset.univ.erase u,
          m k / ‖q k - q u‖ ^ 3 * (‖q k - q v‖ ^ 2 - ‖q k - q u‖ ^ 2 - ‖q u - q v‖ ^ 2)
        ‖q ⟨0, by omega⟩ - q ⟨2, by omega⟩‖ = t →
        ¬ ∀ u v, V u v + V v u =
          (V ⟨0, by omega⟩ ⟨1, by omega⟩ + V ⟨1, by omega⟩ ⟨0, by omega⟩) * ‖q u - q v‖ ^ 2

/-- Normalized Albouy-Chenciner exclusion for a disjoint target edge `(2, 3)` relative to gauge
`(0, 1)` with `4 ≤ n` and unit total mass `∑ m = 1`. -/
def H2 : Prop :=
  ∀ (n : ℕ) (hn : 4 ≤ n) (m : Fin n → ℝ), (∀ i, 0 < m i) → (∑ i, m i = 1) →
    ∀ l r : ℝ, 0 < l → l < r →
      ∃ t ∈ Set.Ioo l r, ∀ q : Fin n → ℂ, Function.Injective q →
        q ⟨0, by omega⟩ = 0 → q ⟨1, by omega⟩ = 1 →
        let V := fun u v => ∑ k ∈ Finset.univ.erase u,
          m k / ‖q k - q u‖ ^ 3 * (‖q k - q v‖ ^ 2 - ‖q k - q u‖ ^ 2 - ‖q u - q v‖ ^ 2)
        ‖q ⟨2, by omega⟩ - q ⟨3, by omega⟩‖ = t →
        ¬ ∀ u v, V u v + V v u =
          (V ⟨0, by omega⟩ ⟨1, by omega⟩ + V ⟨1, by omega⟩ ⟨0, by omega⟩) * ‖q u - q v‖ ^ 2

theorem main : H1 → H2 → OMA.R_wpc_smale_6_central_configurations_R2_H2_R1.H2 := by
  intro hAdj hDisj n hn m hm x y hxy i j hij hnot1 hnot2 l r hl hlr
  have adj_at_first : ∀ {a b c : Fin n}, a ≠ b → a ≠ c → b ≠ c →
      ∃ t ∈ Set.Ioo l r, ∀ q : Fin n → ℂ, Function.Injective q → q a = 0 → q b = 1 →
        let V := fun u v => ∑ k ∈ Finset.univ.erase u,
          m k / ‖q k - q u‖ ^ 3 * (‖q k - q v‖ ^ 2 - ‖q k - q u‖ ^ 2 - ‖q u - q v‖ ^ 2)
        ‖q a - q c‖ = t → ¬ ∀ u v, V u v + V v u = (V a b + V b a) * ‖q u - q v‖ ^ 2 := by
    intro a b c hab hac hbc
    let S : ℝ := ∑ k, m k
    have hSpos : 0 < S :=
      Finset.sum_pos (fun k _ => hm k) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    obtain ⟨σ, h0, h1, h2⟩ := perm_three hn a b c hab hac hbc
    have hm' : ∀ k, 0 < m (σ k) / S := fun k => div_pos (hm (σ k)) hSpos
    have hsum' : ∑ k, m (σ k) / S = 1 := by
      rw [← Finset.sum_div, Equiv.sum_comp σ m]
      exact div_self hSpos.ne'
    obtain ⟨t, ht, hbad⟩ := hAdj n hn (fun k => m (σ k) / S) hm' hsum' l r hl hlr
    refine ⟨t, ht, fun q hq hqa hqb hdist hac => ?_⟩
    have hq0 : q (σ ⟨0, by omega⟩) = 0 := by rw [h0, hqa]
    have hq1 : q (σ ⟨1, by omega⟩) = 1 := by rw [h1, hqb]
    have hd' : ‖q (σ ⟨0, by omega⟩) - q (σ ⟨2, by omega⟩)‖ = t := by rw [h0, h2]; exact hdist
    have hac' := ac_perm_scale (by omega) (S := S) σ h0 h1 hac
    exact hbad (fun k => q (σ k)) (hq.comp σ.injective) hq0 hq1 hd' hac'
  by_cases hshare : i = x ∨ j = x ∨ i = y ∨ j = y
  · rcases hshare with hix | hjx | hiy | hjy
    · have hjx' : x ≠ j := by rwa [← hix]
      have hjy' : y ≠ j := fun h => hnot1 ⟨hix, h.symm⟩
      obtain ⟨t, ht, hbad⟩ := adj_at_first hxy hjx' hjy'
      refine ⟨t, ht, fun q hq hqx hqy hdist hac => ?_⟩
      exact hbad q hq hqx hqy (by rwa [← hix]) hac
    · have hix' : x ≠ i := by rw [← hjx]; exact hij.symm
      have hiy' : y ≠ i := fun h => hnot2 ⟨h.symm, hjx⟩
      obtain ⟨t, ht, hbad⟩ := adj_at_first hxy hix' hiy'
      refine ⟨t, ht, fun q hq hqx hqy hdist hac => ?_⟩
      refine hbad q hq hqx hqy ?_ hac
      rw [← hjx, norm_sub_rev]
      exact hdist
    · have hjy' : y ≠ j := by rwa [← hiy]
      have hjx' : x ≠ j := fun h => hnot2 ⟨hiy, h.symm⟩
      obtain ⟨t, ht, hbad⟩ := adj_at_first hxy.symm hjy' hjx'
      refine ⟨t, ht, fun q hq hqx hqy hdist hac => ?_⟩
      let q₁ : Fin n → ℂ := fun k => 1 - q k
      have hq₁ : Function.Injective q₁ := fun a b h => hq (by dsimp [q₁] at h; linear_combination -h)
      have hd₁ : ‖q₁ y - q₁ j‖ = t := by
        have hsub : q₁ y - q₁ j = -(q y - q j) := by simp [q₁]
        rw [hsub, norm_neg, ← hiy]
        exact hdist
      exact hbad q₁ hq₁ (by simp [q₁, hqy]) (by simp [q₁, hqx]) hd₁ (ac_reflect hac)
    · have hiy' : y ≠ i := by rw [← hjy]; exact hij.symm
      have hix' : x ≠ i := fun h => hnot1 ⟨h.symm, hjy⟩
      obtain ⟨t, ht, hbad⟩ := adj_at_first hxy.symm hiy' hix'
      refine ⟨t, ht, fun q hq hqx hqy hdist hac => ?_⟩
      let q₁ : Fin n → ℂ := fun k => 1 - q k
      have hq₁ : Function.Injective q₁ := fun a b h => hq (by dsimp [q₁] at h; linear_combination -h)
      have hd₁ : ‖q₁ y - q₁ i‖ = t := by
        have hsub : q₁ y - q₁ i = q i - q y := by simp [q₁]
        rw [hsub, ← hjy]
        exact hdist
      exact hbad q₁ hq₁ (by simp [q₁, hqy]) (by simp [q₁, hqx]) hd₁ (ac_reflect hac)
  · push Not at hshare
    rcases hshare with ⟨hix, hjx, hiy, hjy⟩
    let S : ℝ := ∑ k, m k
    have hSpos : 0 < S :=
      Finset.sum_pos (fun k _ => hm k) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    have hn4 : 4 ≤ n := by
      have hcard : ({x, y, i, j} : Finset (Fin n)).card = 4 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [hij]
        · simp [hiy.symm, hjy.symm]
        · simp [hxy, hix.symm, hjx.symm]
      have hle := Finset.card_le_univ ({x, y, i, j} : Finset (Fin n))
      rw [hcard, Fintype.card_fin] at hle
      exact hle
    obtain ⟨σ, h0, h1, h2, h3⟩ := perm_four hn4 x y i j hxy hix.symm hjx.symm hiy.symm hjy.symm hij
    have hm' : ∀ k, 0 < m (σ k) / S := fun k => div_pos (hm (σ k)) hSpos
    have hsum' : ∑ k, m (σ k) / S = 1 := by
      rw [← Finset.sum_div, Equiv.sum_comp σ m]
      exact div_self hSpos.ne'
    obtain ⟨t, ht, hbad⟩ := hDisj n hn4 (fun k => m (σ k) / S) hm' hsum' l r hl hlr
    refine ⟨t, ht, fun q hq hqx hqy hdist hac => ?_⟩
    have hq0 : q (σ ⟨0, by omega⟩) = 0 := by rw [h0, hqx]
    have hq1 : q (σ ⟨1, by omega⟩) = 1 := by rw [h1, hqy]
    have hd' : ‖q (σ ⟨2, by omega⟩) - q (σ ⟨3, by omega⟩)‖ = t := by rw [h2, h3]; exact hdist
    have hac' := ac_perm_scale (by omega) (S := S) σ h0 h1 hac
    exact hbad (fun k => q (σ k)) (hq.comp σ.injective) hq0 hq1 hd' hac'

end OMA.R_wpc_smale_6_central_configurations_R2_H2_R1_H2_R1
