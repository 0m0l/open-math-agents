import OMAReductions.R_erdos_796_R1
import Mathlib

/-!
# Proof of `erdos-796.R1.H2`: Cofactor Variational Limit `Γ`

Following R. Gajjala (2026), *On Erdős's Multiplicative Representation Problem*, Section 5
(initial proofs by OpenAI GPT 5.6 Sol), we prove that conditional on the Prime Number Theorem,
the normalized excess `(G(n) - B(n)) / (n / log n)` converges to the finite variational constant
`Γ = sup_U ∑_{j ≥ 1} (1 / (j (j + 1))) (|U_j| - 1 - π(j))` over compatible cofactor families `U`.
-/

namespace Erdos796H2

open Filter Finset
open scoped Topology Classical

abbrev compatible (U : ℕ → Finset ℕ) : Prop :=
  (∀ j, U j ⊆ Finset.Icc 1 j) ∧
    ∀ i j m, ((U i ×ˢ U j).filter fun p => p.1 * p.2 = m).card ≤ 2

def N_j (n j : ℕ) : ℕ :=
  ((Finset.Icc 1 n).filter fun q => q.Prime ∧ n < q * q ∧ n / q = j).card

noncomputable def G (n : ℕ) : ℕ :=
  sSup {s : ℕ | ∃ U : ℕ → Finset ℕ, compatible U ∧
    s = ∑ j ∈ Finset.Icc 1 n, N_j n j * (U j).card}

def B (n : ℕ) : ℕ :=
  ∑ j ∈ Finset.Icc 1 n, N_j n j * (1 + Nat.primeCounting j)

noncomputable def w (j : ℕ) : ℝ :=
  if j = 0 then 0 else 1 / ((j : ℝ) * ((j : ℝ) + 1))

noncomputable def exc (U : ℕ → Finset ℕ) (j : ℕ) : ℝ :=
  ((U j).card : ℝ) - (1 + (Nat.primeCounting j : ℝ))

/-! ### Part 1: Multiplicative Sidon Bound via `C_4`-free Kővári–Sós–Turán -/

/-- If `U` has at most 2 ordered factorizations of every integer, then no four distinct pairs
`(u₁, v₁), (u₁, v₂), (u₂, v₁), (u₂, v₂)` with `u₁ ≠ u₂, v₁ ≠ v₂` can all have their products in `U`
unless a contradiction arises. Specifically, for injective `u * v` on a bipartite graph `E`, `E` is `C_4`-free. -/
lemma mul_sidon_no_c4 {U : Finset ℕ}
    (hU : ∀ m, ((U ×ˢ U).filter fun p => p.1 * p.2 = m).card ≤ 2)
    {u₁ u₂ v₁ v₂ : ℕ} (hu : u₁ ≠ u₂) (hv : v₁ ≠ v₂)
    (hpos : 0 < u₁ ∧ 0 < u₂ ∧ 0 < v₁ ∧ 0 < v₂)
    (h11 : u₁ * v₁ ∈ U) (h12 : u₁ * v₂ ∈ U) (h21 : u₂ * v₁ ∈ U) (h22 : u₂ * v₂ ∈ U) : False := by
  let a := u₁ * v₁
  let b := u₂ * v₂
  let c := u₁ * v₂
  let d := u₂ * v₁
  let m := u₁ * u₂ * v₁ * v₂
  have hab : a * b = m := by dsimp [a, b, m]; ring
  have hcd : c * d = m := by dsimp [c, d, m]; ring
  have hba : b * a = m := by rw [mul_comm]; exact hab
  have hdc : d * c = m := by rw [mul_comm]; exact hcd
  have hac : a ≠ c := fun h => hv (Nat.eq_of_mul_eq_mul_left hpos.1 h)
  have had : a ≠ d := fun h => hu (Nat.eq_of_mul_eq_mul_right hpos.2.2.1 h)
  have hbc : b ≠ c := fun h => hu (Nat.eq_of_mul_eq_mul_right hpos.2.2.2 h).symm
  have hbd : b ≠ d := fun h => hv (Nat.eq_of_mul_eq_mul_left hpos.2.1 h).symm
  let S := (U ×ˢ U).filter fun p => p.1 * p.2 = m
  have hmem_ab : (a, b) ∈ S := mem_filter.mpr ⟨mem_product.mpr ⟨h11, h22⟩, hab⟩
  have hmem_ba : (b, a) ∈ S := mem_filter.mpr ⟨mem_product.mpr ⟨h22, h11⟩, hba⟩
  have hmem_cd : (c, d) ∈ S := mem_filter.mpr ⟨mem_product.mpr ⟨h12, h21⟩, hcd⟩
  have hmem_dc : (d, c) ∈ S := mem_filter.mpr ⟨mem_product.mpr ⟨h21, h12⟩, hdc⟩
  have hcard := hU m
  by_cases h1 : a = b
  · have h2 : c ≠ d := by
      intro hcd_eq
      have hsq : u₁ * u₁ * (v₁ * v₂) = u₂ * u₂ * (v₁ * v₂) := by
        dsimp [a, b, c, d] at h1 hcd_eq
        calc u₁ * u₁ * (v₁ * v₂) = (u₁ * v₁) * (u₁ * v₂) := by ring
          _ = (u₂ * v₂) * (u₂ * v₁) := by rw [h1, hcd_eq]
          _ = u₂ * u₂ * (v₁ * v₂) := by ring
      have hu2 : u₁ * u₁ = u₂ * u₂ :=
        Nat.eq_of_mul_eq_mul_right (Nat.mul_pos hpos.2.2.1 hpos.2.2.2) hsq
      have : u₁ = u₂ := by nlinarith
      exact hu this
    have hsub : ({(a, b), (c, d), (d, c)} : Finset (ℕ × ℕ)) ⊆ S := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    have h3 : ({(a, b), (c, d), (d, c)} : Finset (ℕ × ℕ)).card = 3 := by
      rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton]
      · simp [h2]
      · simp [hac, had]
    have hle3 : 3 ≤ S.card := h3 ▸ card_le_card hsub
    have hcard' : S.card ≤ 2 := hcard
    omega
  · have hsub : ({(a, b), (b, a), (c, d)} : Finset (ℕ × ℕ)) ⊆ S := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    have h3 : ({(a, b), (b, a), (c, d)} : Finset (ℕ × ℕ)).card = 3 := by
      rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton]
      · simp [hbc]
      · simp [h1, hac]
    have hle3 : 3 ≤ S.card := h3 ▸ card_le_card hsub
    have hcard' : S.card ≤ 2 := hcard
    omega

/-- Double-counting `C_4`-free bipartite graph bound:
if `E ⊆ A ×ˢ B` has no 4-cycle, then `∑_{u ∈ A} deg(u) * (deg(u) - 1) ≤ |B| * (|B| - 1)`. -/
lemma kst_pair_sum {A B : Finset ℕ} {E : Finset (ℕ × ℕ)} (hE : E ⊆ A ×ˢ B)
    (hc4 : ∀ u₁ u₂ v₁ v₂, u₁ ≠ u₂ → v₁ ≠ v₂ →
      (u₁, v₁) ∈ E → (u₁, v₂) ∈ E → (u₂, v₁) ∈ E → (u₂, v₂) ∈ E → False) :
    ∑ u ∈ A, (E.filter fun p => p.1 = u).card * ((E.filter fun p => p.1 = u).card - 1) ≤
      B.card * (B.card - 1) := by
  let N (u : ℕ) : Finset ℕ := (E.filter fun p => p.1 = u).image Prod.snd
  have hN_card : ∀ u, (N u).card = (E.filter fun p => p.1 = u).card := fun u => by
    apply card_image_of_injOn
    intro p hp q hq hpq
    simp only [mem_coe, mem_filter] at hp hq
    exact Prod.ext (hp.2.trans hq.2.symm) hpq
  have hN_sub : ∀ u, N u ⊆ B := fun u v hv => by
    rcases mem_image.mp hv with ⟨p, hp, rfl⟩
    exact (mem_product.mp (hE (mem_filter.mp hp).1)).2
  let P (u : ℕ) : Finset (ℕ × ℕ) := (N u ×ˢ N u).filter fun q => q.1 ≠ q.2
  have hP_card : ∀ u, (P u).card = (N u).card * ((N u).card - 1) := fun u => by
    have hPe : P u = (N u).offDiag := by
      ext ⟨a, b⟩
      simp [P, mem_offDiag, and_assoc]
    rw [hPe, Finset.offDiag_card, Nat.mul_sub_one]
  have hdisj : Set.PairwiseDisjoint (A : Set ℕ) P := by
    intro u₁ _ u₂ _ hne
    change Disjoint (P u₁) (P u₂)
    rw [Finset.disjoint_left]
    intro q hq₁ hq₂
    simp only [P, mem_filter, mem_product, N, mem_image] at hq₁ hq₂
    rcases hq₁.1.1 with ⟨⟨a₁, b₁⟩, ⟨h₁₁E, ha₁⟩, hb₁⟩
    rcases hq₁.1.2 with ⟨⟨a₂, b₂⟩, ⟨h₁₂E, ha₂⟩, hb₂⟩
    rcases hq₂.1.1 with ⟨⟨a₃, b₃⟩, ⟨h₂₁E, ha₃⟩, hb₃⟩
    rcases hq₂.1.2 with ⟨⟨a₄, b₄⟩, ⟨h₂₂E, ha₄⟩, hb₄⟩
    dsimp at ha₁ ha₂ ha₃ ha₄ hb₁ hb₂ hb₃ hb₄
    rw [ha₁, hb₁] at h₁₁E; rw [ha₂, hb₂] at h₁₂E; rw [ha₃, hb₃] at h₂₁E; rw [ha₄, hb₄] at h₂₂E
    exact hc4 u₁ u₂ q.1 q.2 hne hq₁.2 h₁₁E h₁₂E h₂₁E h₂₂E
  have hsub : A.biUnion P ⊆ B.offDiag := by
    intro q hq
    rcases mem_biUnion.mp hq with ⟨u, _, hqu⟩
    simp only [P, mem_filter, mem_product] at hqu
    exact mem_offDiag.mpr ⟨hN_sub u hqu.1.1, hN_sub u hqu.1.2, hqu.2⟩
  calc ∑ u ∈ A, (E.filter fun p => p.1 = u).card * ((E.filter fun p => p.1 = u).card - 1)
      = ∑ u ∈ A, (P u).card := Finset.sum_congr rfl fun u _ => by rw [hP_card, hN_card]
    _ = (A.biUnion P).card := (card_biUnion hdisj).symm
    _ ≤ B.offDiag.card := card_le_card hsub
    _ = B.card * (B.card - 1) := by rw [Finset.offDiag_card, Nat.mul_sub_one]

/-- Kővári–Sós–Turán edge bound in `ℝ`: `|E| ≤ |A| + |B| * √|A|`. -/
lemma kst_edge_bound {A B : Finset ℕ} {E : Finset (ℕ × ℕ)} (hE : E ⊆ A ×ˢ B)
    (hc4 : ∀ u₁ u₂ v₁ v₂, u₁ ≠ u₂ → v₁ ≠ v₂ →
      (u₁, v₁) ∈ E → (u₁, v₂) ∈ E → (u₂, v₁) ∈ E → (u₂, v₂) ∈ E → False) :
    (E.card : ℝ) ≤ (A.card : ℝ) + (B.card : ℝ) * Real.sqrt (A.card : ℝ) := by
  have hsum_deg : ∑ u ∈ A, (E.filter fun p => p.1 = u).card = E.card := by
    rw [← card_biUnion]
    · congr 1; ext p; simp only [mem_biUnion, mem_filter]
      exact ⟨fun ⟨_, _, hp, _⟩ => hp, fun hp => ⟨p.1, (mem_product.mp (hE hp)).1, hp, rfl⟩⟩
    · intro u₁ _ u₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro p hp₁ hp₂
      exact hne ((mem_filter.mp hp₁).2.symm.trans (mem_filter.mp hp₂).2)
  have hpair := kst_pair_sum hE hc4
  have hsq_nat : ∑ u ∈ A, ((E.filter fun p => p.1 = u).card) ^ 2 ≤
      E.card + B.card * (B.card - 1) := by
    have hsplit : ∑ u ∈ A, ((E.filter fun p => p.1 = u).card) ^ 2 =
        ∑ u ∈ A, ((E.filter fun p => p.1 = u).card +
          (E.filter fun p => p.1 = u).card * ((E.filter fun p => p.1 = u).card - 1)) := by
      refine Finset.sum_congr rfl fun u _ => ?_
      cases (E.filter fun p => p.1 = u).card with
      | zero => simp
      | succ k => simp; ring
    rw [hsplit, Finset.sum_add_distrib, hsum_deg]
    exact Nat.add_le_add_left hpair _
  have hcs : ((E.card : ℝ)) ^ 2 ≤ (A.card : ℝ) * ((E.card : ℝ) + (B.card : ℝ) ^ 2) := by
    have h1 : (E.card : ℝ) ^ 2 ≤
        (A.card : ℝ) * ∑ u ∈ A, ((E.filter fun p => p.1 = u).card : ℝ) ^ 2 := by
      rw [← hsum_deg, Nat.cast_sum]
      exact sq_sum_le_card_mul_sum_sq
    have h2 : ∑ u ∈ A, ((E.filter fun p => p.1 = u).card : ℝ) ^ 2 ≤
        (E.card : ℝ) + (B.card : ℝ) ^ 2 := by
      have hcast : (∑ u ∈ A, ((E.filter fun p => p.1 = u).card) ^ 2 : ℝ) ≤
          (E.card : ℝ) + (B.card : ℝ) * ((B.card - 1 : ℕ) : ℝ) := by
        exact_mod_cast hsq_nat
      have hb : ((B.card - 1 : ℕ) : ℝ) ≤ (B.card : ℝ) := by exact_mod_cast Nat.sub_le B.card 1
      have hbm : (B.card : ℝ) * ((B.card - 1 : ℕ) : ℝ) ≤ (B.card : ℝ) ^ 2 := by
        rw [sq]; exact mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _)
      linarith
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _))
  set eR : ℝ := (E.card : ℝ)
  set aR : ℝ := (A.card : ℝ)
  set bR : ℝ := (B.card : ℝ)
  have ha0 : 0 ≤ aR := Nat.cast_nonneg _
  have hb0 : 0 ≤ bR := Nat.cast_nonneg _
  by_contra hlt
  push Not at hlt
  have hsqa : Real.sqrt aR * Real.sqrt aR = aR := Real.mul_self_sqrt ha0
  have hdiff : bR * Real.sqrt aR < eR - aR := by linarith
  have he_pos : 0 < eR := lt_of_le_of_lt (by positivity) hlt
  have hmul_lt : (aR + bR * Real.sqrt aR) * (bR * Real.sqrt aR) ≤ eR * (eR - aR) :=
    mul_le_mul hlt.le hdiff.le (by positivity) he_pos.le
  by_cases ha : aR = 0
  · simp [ha] at hcs hlt
    linarith
  · have ha_pos : 0 < aR := lt_of_le_of_ne ha0 (Ne.symm ha)
    have hstrict : (aR + bR * Real.sqrt aR) * (bR * Real.sqrt aR) < eR * (eR - aR) := by
      have h1 : (aR + bR * Real.sqrt aR) * (bR * Real.sqrt aR) ≤ eR * (bR * Real.sqrt aR) :=
        mul_le_mul_of_nonneg_right hlt.le (by positivity)
      have h2 : eR * (bR * Real.sqrt aR) < eR * (eR - aR) :=
        mul_lt_mul_of_pos_left hdiff he_pos
      linarith
    nlinarith [mul_nonneg ha0 hb0, Real.sqrt_nonneg aR, hsqa]

/-- Factorization lemma: any `a ∈ [1, N]` whose prime factors are all `≤ M2 = ⌊N^(2/3)⌋`
factors as `a = u * v` with `1 ≤ v ≤ u ≤ M2` and `v ≤ √N`. -/
lemma smooth_factorization {N a : ℕ} (hN : 1 ≤ N) (ha1 : 1 ≤ a) (haN : a ≤ N)
    (hsmooth : ∀ p, p.Prime → p ∣ a → p ≤ Nat.floor ((N : ℝ) ^ (2 / 3 : ℝ))) :
    ∃ u v : ℕ, 1 ≤ u ∧ 1 ≤ v ∧ u ≤ Nat.floor ((N : ℝ) ^ (2 / 3 : ℝ)) ∧
      v ≤ Nat.sqrt N ∧ u * v = a := by
  set M1 : ℕ := Nat.floor ((N : ℝ) ^ (1 / 3 : ℝ))
  set M2 : ℕ := Nat.floor ((N : ℝ) ^ (2 / 3 : ℝ))
  have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hM2_ge1 : 1 ≤ M2 := by
    have h1 : ((1 : ℕ) : ℝ) ≤ (N : ℝ) ^ (2 / 3 : ℝ) := by
      simpa using Real.one_le_rpow (by exact_mod_cast hN : (1 : ℝ) ≤ N) (by norm_num : (0 : ℝ) ≤ 2 / 3)
    exact Nat.le_floor h1
  have swap_ok : ∀ x y : ℕ, 1 ≤ x → 1 ≤ y → x ≤ M2 → y ≤ M2 → x * y = a →
      ∃ u v : ℕ, 1 ≤ u ∧ 1 ≤ v ∧ u ≤ M2 ∧ v ≤ Nat.sqrt N ∧ u * v = a := by
    intro x y hx hy hxM hyM hxy
    by_cases hle : y ≤ x
    · refine ⟨x, y, hx, hy, hxM, ?_, hxy⟩
      rw [Nat.le_sqrt]
      calc y * y ≤ x * y := Nat.mul_le_mul_right y hle
        _ = a := hxy
        _ ≤ N := haN
    · refine ⟨y, x, hy, hx, hyM, ?_, by rw [mul_comm]; exact hxy⟩
      rw [Nat.le_sqrt]
      calc x * x ≤ y * x := Nat.mul_le_mul_right x (by omega)
        _ = a := by rw [mul_comm]; exact hxy
        _ ≤ N := haN
  by_cases haM2 : a ≤ M2
  · exact swap_ok a 1 ha1 le_rfl haM2 hM2_ge1 (mul_one a)
  · have hM1_mul : M1 * M1 ≤ M2 := by
      have h1 : (M1 : ℝ) ≤ (N : ℝ) ^ (1 / 3 : ℝ) := Nat.floor_le (by positivity)
      have h2 : ((M1 * M1 : ℕ) : ℝ) ≤ (N : ℝ) ^ (2 / 3 : ℝ) := by
        push_cast
        calc (M1 : ℝ) * (M1 : ℝ) ≤ (N : ℝ) ^ (1 / 3 : ℝ) * (N : ℝ) ^ (1 / 3 : ℝ) :=
              mul_le_mul h1 h1 (Nat.cast_nonneg _) (by positivity)
          _ = (N : ℝ) ^ (2 / 3 : ℝ) := by
              rw [← Real.rpow_add (by exact_mod_cast (show 0 < N by omega))]; norm_num
      exact Nat.le_floor h2
    have hdiv_M2 : ∀ d : ℕ, M1 < d → d ∣ a → a / d ≤ M2 := by
      intro d hd hda
      have hd_gt : (N : ℝ) ^ (1 / 3 : ℝ) < (d : ℝ) := (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast hd)
      have hd_pos : (0 : ℝ) < (d : ℝ) := lt_trans (by positivity) hd_gt
      have hq : ((a / d : ℕ) : ℝ) ≤ (N : ℝ) ^ (2 / 3 : ℝ) := by
        have hmul : ((a / d : ℕ) : ℝ) * (d : ℝ) ≤ (N : ℝ) := by
          have : (a / d) * d = a := Nat.div_mul_cancel hda
          exact_mod_cast this.le.trans haN
        have hN_eq : (N : ℝ) = (N : ℝ) ^ (2 / 3 : ℝ) * (N : ℝ) ^ (1 / 3 : ℝ) := by
          rw [← Real.rpow_add (by exact_mod_cast (show 0 < N by omega))]; norm_num
        nlinarith [Real.rpow_nonneg hN0 (2 / 3 : ℝ)]
      exact Nat.le_floor hq
    by_cases hbig : ∃ p, p.Prime ∧ M1 < p ∧ p ∣ a
    · rcases hbig with ⟨p, hp, hpM1, hpa⟩
      have hq_pos : 1 ≤ a / p := Nat.div_pos (Nat.le_of_dvd (by omega) hpa) hp.pos
      exact swap_ok p (a / p) hp.one_lt.le hq_pos (hsmooth p hp hpa) (hdiv_M2 p hpM1 hpa)
        (Nat.mul_div_cancel' hpa)
    · push Not at hbig
      have hM1_le_M2 : M1 ≤ M2 := Nat.floor_mono
        (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) (by norm_num))
      have hex : ∃ d, d ∣ a ∧ M1 < d ∧ d ≤ M1 * M1 := by
        suffices ∀ m, m ∣ a → M1 < m → ∃ d, d ∣ m ∧ M1 < d ∧ d ≤ M1 * M1 by
          obtain ⟨d, hdm, h1, h2⟩ := this a dvd_rfl (by omega)
          exact ⟨d, hdm, h1, h2⟩
        intro m
        induction m using Nat.strong_induction_on with
        | h m ih =>
          intro hma hmM1
          by_cases hle : m ≤ M1 * M1
          · exact ⟨m, dvd_rfl, hmM1, hle⟩
          · have hm_gt1 : 1 < m := by
              have hM1_ge1 : 1 ≤ M1 := by
                have h1 : ((1 : ℕ) : ℝ) ≤ (N : ℝ) ^ (1 / 3 : ℝ) := by
                  simpa using Real.one_le_rpow (by exact_mod_cast hN : (1 : ℝ) ≤ N) (by norm_num : (0 : ℝ) ≤ 1 / 3)
                exact Nat.le_floor h1
              omega
            obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd hm_gt1.ne'
            have hpM1 : p ≤ M1 := le_of_not_gt fun hgt => hbig p hp hgt (hpm.trans hma)
            set m' := m / p
            have hm'_lt : m' < m := Nat.div_lt_self (by omega) hp.one_lt
            have hm'_dvd : m' ∣ m := Nat.div_dvd_of_dvd hpm
            have hm'_gt : M1 < m' := by
              by_contra hle'
              push Not at hle'
              have : m = m' * p := (Nat.div_mul_cancel hpm).symm
              have : m ≤ M1 * M1 := by rw [this]; exact Nat.mul_le_mul hle' hpM1
              exact hle this
            obtain ⟨d, hdm', hd1, hd2⟩ := ih m' hm'_lt (hm'_dvd.trans hma) hm'_gt
            exact ⟨d, hdm'.trans hm'_dvd, hd1, hd2⟩
      obtain ⟨d, hda, hd1, hd2⟩ := hex
      have hq_pos : 1 ≤ a / d := Nat.div_pos (Nat.le_of_dvd (by omega) hda) (by omega)
      exact swap_ok d (a / d) (by omega) hq_pos (hd2.trans hM1_mul) (hdiv_M2 d hd1 hda)
        (Nat.mul_div_cancel' hda)

/-- Multiplicative Sidon upper bound: for `N ≥ 1` and `U ⊆ [1, N]` with `r_{U,U}(m) ≤ 2`,
`|U| - 1 - π(N) ≤ 3 * N^(5/6)`. -/
lemma sidon_card_bound {N : ℕ} (hN : 1 ≤ N) {U : Finset ℕ} (hU_sub : U ⊆ Finset.Icc 1 N)
    (hU_sid : ∀ m, ((U ×ˢ U).filter fun p => p.1 * p.2 = m).card ≤ 2) :
    (U.card : ℝ) - (1 + (Nat.primeCounting N : ℝ)) ≤ 3 * (N : ℝ) ^ (5 / 6 : ℝ) := by
  set M1 : ℕ := Nat.floor ((N : ℝ) ^ (1 / 3 : ℝ))
  set M2 : ℕ := Nat.floor ((N : ℝ) ^ (2 / 3 : ℝ))
  set M3 : ℕ := Nat.sqrt N
  have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  -- Split U into U_hi (has prime factor > M2) and U_lo (all prime factors ≤ M2)
  let U_hi := U.filter fun a => ∃ p, p.Prime ∧ M2 < p ∧ p ∣ a
  let U_lo := U.filter fun a => ¬ ∃ p, p.Prime ∧ M2 < p ∧ p ∣ a
  have hU_split : U.card = U_hi.card + U_lo.card := (card_filter_add_card_filter_not _).symm
  -- Bound U_hi via C4-free bipartite graph on P_hi × Icc 1 M1
  let P_hi := (Finset.Icc 1 N).filter fun p => p.Prime ∧ M2 < p
  let B1 := Finset.Icc 1 M1
  let E_hi := (P_hi ×ˢ B1).filter fun q => q.1 * q.2 ∈ U_hi
  have hU_hi_le : U_hi.card ≤ E_hi.card := by
    -- Each a ∈ U_hi has a prime p > M2 dividing a, and b = a / p ∈ [1, M1]
    have hmap : ∀ a ∈ U_hi, ∃ q ∈ E_hi, q.1 * q.2 = a := by
      intro a ha
      obtain ⟨haU, p, hp, hpM2, hpa⟩ := mem_filter.mp ha
      have ha_pos : 1 ≤ a := (mem_Icc.mp (hU_sub haU)).1
      have ha_le : a ≤ N := (mem_Icc.mp (hU_sub haU)).2
      have hp_le : p ≤ N := (Nat.le_of_dvd (by omega) hpa).trans ha_le
      set b := a / p
      have hb_pos : 1 ≤ b := Nat.div_pos (Nat.le_of_dvd (by omega) hpa) hp.pos
      have hp_gt : (N : ℝ) ^ (2 / 3 : ℝ) < (p : ℝ) :=
        (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast hpM2)
      have hb_le : b ≤ M1 := by
        have hmul : (b : ℝ) * (p : ℝ) ≤ (N : ℝ) := by
          have : b * p = a := Nat.div_mul_cancel hpa
          exact_mod_cast this.le.trans ha_le
        have hN_eq : (N : ℝ) = (N : ℝ) ^ (1 / 3 : ℝ) * (N : ℝ) ^ (2 / 3 : ℝ) := by
          rw [← Real.rpow_add (by positivity : (0 : ℝ) < N)]; norm_num
        have hbR : (b : ℝ) ≤ (N : ℝ) ^ (1 / 3 : ℝ) := by
          nlinarith [Real.rpow_nonneg hN0 (1 / 3 : ℝ), Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < N) (2 / 3 : ℝ)]
        exact Nat.le_floor hbR
      refine ⟨(p, b), mem_filter.mpr ⟨mem_product.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.one_lt.le, hp_le⟩, hp, hpM2⟩,
        mem_Icc.mpr ⟨hb_pos, hb_le⟩⟩, by rw [Nat.mul_div_cancel' hpa]; exact ha⟩, Nat.mul_div_cancel' hpa⟩
    have hsub : U_hi ⊆ E_hi.image (fun q => q.1 * q.2) := fun a ha => by
      obtain ⟨q, hq, hqa⟩ := hmap a ha
      exact mem_image.mpr ⟨q, hq, hqa⟩
    exact (card_le_card hsub).trans card_image_le
  have hE_hi_c4 : ∀ u₁ u₂ v₁ v₂, u₁ ≠ u₂ → v₁ ≠ v₂ →
      (u₁, v₁) ∈ E_hi → (u₁, v₂) ∈ E_hi → (u₂, v₁) ∈ E_hi → (u₂, v₂) ∈ E_hi → False := by
    intro u₁ u₂ v₁ v₂ hu hv h11 h12 h21 h22
    have hm := fun {x y} (h : (x, y) ∈ E_hi) => (mem_filter.mp h)
    have hp1 : 0 < u₁ := (mem_Icc.mp (mem_filter.mp (mem_product.mp (hm h11).1).1).1).1
    have hp2 : 0 < u₂ := (mem_Icc.mp (mem_filter.mp (mem_product.mp (hm h21).1).1).1).1
    have hv1 : 0 < v₁ := (mem_Icc.mp (mem_product.mp (hm h11).1).2).1
    have hv2 : 0 < v₂ := (mem_Icc.mp (mem_product.mp (hm h12).1).2).1
    exact mul_sidon_no_c4 hU_sid hu hv ⟨hp1, hp2, hv1, hv2⟩
      (mem_filter.mp (hm h11).2).1 (mem_filter.mp (hm h12).2).1
      (mem_filter.mp (hm h21).2).1 (mem_filter.mp (hm h22).2).1
  have hE_hi_pair := kst_pair_sum (filter_subset _ _) hE_hi_c4
  have hE_hi_card : (E_hi.card : ℝ) ≤ (Nat.primeCounting N : ℝ) + (N : ℝ) ^ (2 / 3 : ℝ) / 2 := by
    have hsum_deg : ∑ p ∈ P_hi, (E_hi.filter fun q => q.1 = p).card = E_hi.card := by
      rw [← card_biUnion]
      · congr 1; ext q; simp only [mem_biUnion, mem_filter]
        exact ⟨fun ⟨_, _, hq, _⟩ => hq, fun hq => ⟨q.1, (mem_product.mp (mem_filter.mp hq).1).1, hq, rfl⟩⟩
      · intro u₁ _ u₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro q hq₁ hq₂
        exact hne ((mem_filter.mp hq₁).2.symm.trans (mem_filter.mp hq₂).2)
    have h2 : 2 * E_hi.card ≤ 2 * P_hi.card + B1.card * (B1.card - 1) := by
      have hstep : ∀ p ∈ P_hi, 2 * (E_hi.filter fun q => q.1 = p).card ≤
          2 + (E_hi.filter fun q => q.1 = p).card * ((E_hi.filter fun q => q.1 = p).card - 1) := by
        intro p _
        set d := (E_hi.filter fun q => q.1 = p).card
        cases d with
        | zero => simp
        | succ k => cases k with
          | zero => simp
          | succ m =>
            change 2 * (m + 2) ≤ 2 + (m + 2) * (m + 1)
            nlinarith
      have hsum := Finset.sum_le_sum hstep
      rw [← Finset.mul_sum, hsum_deg, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_comm P_hi.card 2] at hsum
      exact hsum.trans (Nat.add_le_add_left hE_hi_pair _)
    have hP_le : P_hi.card ≤ Nat.primeCounting N := by
      rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
      refine card_le_card fun p hp => ?_
      have hp' := mem_filter.mp hp
      exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp hp'.1).2), hp'.2.1⟩
    have hB1 : B1.card = M1 := by simp [B1]
    have hB1_sq : ((B1.card * (B1.card - 1) : ℕ) : ℝ) ≤ (N : ℝ) ^ (2 / 3 : ℝ) := by
      rw [hB1]
      have hle : M1 * (M1 - 1) ≤ M1 * M1 := Nat.mul_le_mul_left M1 (Nat.sub_le M1 1)
      have h1 : (M1 : ℝ) ≤ (N : ℝ) ^ (1 / 3 : ℝ) := Nat.floor_le (by positivity)
      calc ((M1 * (M1 - 1) : ℕ) : ℝ) ≤ ((M1 * M1 : ℕ) : ℝ) := by exact_mod_cast hle
        _ = (M1 : ℝ) * (M1 : ℝ) := by push_cast; rfl
        _ ≤ (N : ℝ) ^ (1 / 3 : ℝ) * (N : ℝ) ^ (1 / 3 : ℝ) :=
            mul_le_mul h1 h1 (Nat.cast_nonneg _) (by positivity)
        _ = (N : ℝ) ^ (2 / 3 : ℝ) := by
            rw [← Real.rpow_add (by positivity : (0 : ℝ) < N)]; norm_num
    have h2R : 2 * (E_hi.card : ℝ) ≤ 2 * (P_hi.card : ℝ) + ((B1.card * (B1.card - 1) : ℕ) : ℝ) := by
      exact_mod_cast h2
    have hPR : (P_hi.card : ℝ) ≤ (Nat.primeCounting N : ℝ) := by exact_mod_cast hP_le
    linarith
  -- Bound U_lo via C4-free bipartite graph on Icc 1 M2 × Icc 1 M3
  let A2 := Finset.Icc 1 M2
  let B3 := Finset.Icc 1 M3
  let E_lo := (A2 ×ˢ B3).filter fun q => q.1 * q.2 ∈ U_lo
  have hU_lo_le : U_lo.card ≤ E_lo.card := by
    have hsub : U_lo ⊆ E_lo.image (fun q => q.1 * q.2) := fun a ha => by
      obtain ⟨haU, hsm⟩ := mem_filter.mp ha
      push Not at hsm
      obtain ⟨u, v, hu1, hv1, huM2, hvM3, huv⟩ :=
        smooth_factorization hN (mem_Icc.mp (hU_sub haU)).1 (mem_Icc.mp (hU_sub haU)).2
          (fun p hp hpa => le_of_not_gt fun hgt => hsm p hp hgt hpa)
      exact mem_image.mpr ⟨(u, v), mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨hu1, huM2⟩,
        mem_Icc.mpr ⟨hv1, hvM3⟩⟩, by rw [huv]; exact ha⟩, huv⟩
    exact (card_le_card hsub).trans card_image_le
  have hE_lo_c4 : ∀ u₁ u₂ v₁ v₂, u₁ ≠ u₂ → v₁ ≠ v₂ →
      (u₁, v₁) ∈ E_lo → (u₁, v₂) ∈ E_lo → (u₂, v₁) ∈ E_lo → (u₂, v₂) ∈ E_lo → False := by
    intro u₁ u₂ v₁ v₂ hu hv h11 h12 h21 h22
    have hm := fun {x y} (h : (x, y) ∈ E_lo) => (mem_filter.mp h)
    exact mul_sidon_no_c4 hU_sid hu hv
      ⟨(mem_Icc.mp (mem_product.mp (hm h11).1).1).1,
       (mem_Icc.mp (mem_product.mp (hm h21).1).1).1,
       (mem_Icc.mp (mem_product.mp (hm h11).1).2).1,
       (mem_Icc.mp (mem_product.mp (hm h12).1).2).1⟩
      (mem_filter.mp (hm h11).2).1 (mem_filter.mp (hm h12).2).1
      (mem_filter.mp (hm h21).2).1 (mem_filter.mp (hm h22).2).1
  have hE_lo_card : (E_lo.card : ℝ) ≤ (N : ℝ) ^ (2 / 3 : ℝ) + (N : ℝ) ^ (5 / 6 : ℝ) := by
    have hkst := kst_edge_bound (filter_subset _ _) hE_lo_c4
    have hA2 : (A2.card : ℝ) ≤ (N : ℝ) ^ (2 / 3 : ℝ) := by
      simp only [A2, Nat.card_Icc, Nat.add_sub_cancel]
      exact Nat.floor_le (by positivity)
    have hB3 : (B3.card : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) := by
      simp only [B3, Nat.card_Icc, Nat.add_sub_cancel]
      rw [← Real.sqrt_eq_rpow]
      exact Real.le_sqrt_of_sq_le (by rw [sq]; exact_mod_cast Nat.sqrt_le N)
    have hsqrtA2 : Real.sqrt (A2.card : ℝ) ≤ (N : ℝ) ^ (1 / 3 : ℝ) := by
      calc Real.sqrt (A2.card : ℝ) ≤ Real.sqrt ((N : ℝ) ^ (2 / 3 : ℝ)) := Real.sqrt_le_sqrt hA2
        _ = ((N : ℝ) ^ (2 / 3 : ℝ)) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow _
        _ = (N : ℝ) ^ (1 / 3 : ℝ) := by rw [← Real.rpow_mul hN0]; norm_num
    have hprod : (B3.card : ℝ) * Real.sqrt (A2.card : ℝ) ≤ (N : ℝ) ^ (5 / 6 : ℝ) := by
      calc (B3.card : ℝ) * Real.sqrt (A2.card : ℝ)
          ≤ (N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 3 : ℝ) :=
            mul_le_mul hB3 hsqrtA2 (Real.sqrt_nonneg _) (by positivity)
        _ = (N : ℝ) ^ (5 / 6 : ℝ) := by
            rw [← Real.rpow_add (by positivity : (0 : ℝ) < N)]; norm_num
    linarith
  have h23_le_56 : (N : ℝ) ^ (2 / 3 : ℝ) ≤ (N : ℝ) ^ (5 / 6 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
  have hU_hi_R : (U_hi.card : ℝ) ≤ (E_hi.card : ℝ) := by exact_mod_cast hU_hi_le
  have hU_lo_R : (U_lo.card : ℝ) ≤ (E_lo.card : ℝ) := by exact_mod_cast hU_lo_le
  have hU_R : (U.card : ℝ) = (U_hi.card : ℝ) + (U_lo.card : ℝ) := by exact_mod_cast hU_split
  linarith

/-! ### Part 2: Bucket Identities and PNT Limit Transfer -/

lemma primeCounting_eq_card_Icc (m : ℕ) :
    Nat.primeCounting m = ((Finset.Icc 1 m).filter Nat.Prime).card := by
  rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
  congr 1; ext p; simp only [mem_filter, mem_range, mem_Icc]
  exact ⟨fun ⟨h1, hp⟩ => ⟨⟨hp.one_lt.le, by omega⟩, hp⟩, fun ⟨⟨_, h2⟩, hp⟩ => ⟨by omega, hp⟩⟩

lemma N_j_eq_zero_of_sq_ge {n j : ℕ} (hj : n ≤ j * j) : N_j n j = 0 := by
  rw [N_j, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro q hq ⟨_, hqq, hdiv⟩
  have hqn := (mem_Icc.mp hq).2
  have hq1 := (mem_Icc.mp hq).1
  by_cases hj0 : j = 0
  · subst hj0; simp at hj; omega
  · have hqj : q * j ≤ n := by rw [← hdiv]; exact Nat.mul_div_le n q
    have : j < q := by nlinarith
    have : j * j < q * j := Nat.mul_lt_mul_of_pos_right this (by omega)
    omega

lemma N_j_eq_sub {n j : ℕ} (hj : 1 ≤ j) (hn : (j + 1) ^ 2 < n) :
    N_j n j = Nat.primeCounting (n / j) - Nat.primeCounting (n / (j + 1)) := by
  apply Nat.eq_sub_of_add_eq
  rw [primeCounting_eq_card_Icc, primeCounting_eq_card_Icc, N_j]
  have hdisj : Disjoint ((Finset.Icc 1 n).filter fun q => q.Prime ∧ n < q * q ∧ n / q = j)
      ((Finset.Icc 1 (n / (j + 1))).filter Nat.Prime) := by
    rw [Finset.disjoint_left]
    intro q hq₁ hq₂
    simp only [mem_filter, mem_Icc] at hq₁ hq₂
    have : n < q * (j + 1) := by
      have := Nat.lt_div_mul_add hq₁.2.1.pos (a := n)
      rw [hq₁.2.2.2] at this
      linarith
    have : n / (j + 1) < q := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by linarith)
    omega
  rw [← Finset.card_union_of_disjoint hdisj]
  apply congrArg Finset.card
  ext q
  simp only [mem_union, mem_filter, mem_Icc]
  constructor
  · rintro (⟨⟨hq1, _⟩, hp, _, hdiv⟩ | ⟨⟨hq1, hqle⟩, hp⟩)
    · have hq_le : q ≤ n / j := (Nat.le_div_iff_mul_le hj).mpr (by rw [← hdiv]; exact Nat.mul_div_le n q)
      exact ⟨⟨hq1, hq_le⟩, hp⟩
    · exact ⟨⟨hq1, hqle.trans (Nat.div_le_div_left (Nat.le_succ j) hj)⟩, hp⟩
  · rintro ⟨⟨hq1, hq_le⟩, hp⟩
    by_cases hle : q ≤ n / (j + 1)
    · exact Or.inr ⟨⟨hq1, hle⟩, hp⟩
    · left
      have hq_gt : n / (j + 1) < q := by omega
      have hqn : q ≤ n := hq_le.trans (Nat.div_le_self n j)
      have hmul_le : j * q ≤ n := (Nat.le_div_iff_mul_le hj).mp hq_le |> fun h => by linarith
      have hmul_gt : n < (j + 1) * q := by
        have := (Nat.div_lt_iff_lt_mul (by omega : 0 < j + 1)).mp hq_gt
        linarith
      have hdiv : n / q = j := by
        apply le_antisymm
        · exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hp.pos).mpr (by linarith))
        · exact (Nat.le_div_iff_mul_le hp.pos).mpr (by linarith)
      have hqq : n < q * q := by
        have h1 : j + 1 ≤ q := by
          by_contra hlt; push Not at hlt
          have : (j + 1) * q ≤ (j + 1) ^ 2 := by nlinarith
          omega
        nlinarith
      exact ⟨⟨hq1, hqn⟩, hp, hqq, hdiv⟩

lemma sum_N_j_Ioc {n J : ℕ} (hJ : 1 ≤ J) (hn : (J + 1) ^ 2 < n) :
    ∑ j ∈ Finset.Ioc J n, N_j n j =
      Nat.primeCounting (n / (J + 1)) - Nat.primeCounting (Nat.sqrt n) := by
  apply Nat.eq_sub_of_add_eq
  rw [primeCounting_eq_card_Icc, primeCounting_eq_card_Icc]
  have hsqrt_le : Nat.sqrt n ≤ n / (J + 1) := by
    rw [Nat.le_div_iff_mul_le (by omega : 0 < J + 1)]
    have h1 : Nat.sqrt n * Nat.sqrt n ≤ n := Nat.sqrt_le n
    have h2 : J + 1 ≤ Nat.sqrt n := Nat.le_sqrt.mpr (by nlinarith)
    nlinarith
  simp only [N_j]
  have hpw : Set.PairwiseDisjoint (Finset.Ioc J n : Set ℕ)
      (fun j => (Finset.Icc 1 n).filter fun q => q.Prime ∧ n < q * q ∧ n / q = j) := by
    intro j₁ _ j₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro q h1 h2
    exact hne ((mem_filter.mp h1).2.2.2.symm.trans (mem_filter.mp h2).2.2.2)
  rw [← Finset.card_biUnion hpw]
  have hdisj : Disjoint ((Finset.Ioc J n).biUnion fun j =>
      (Finset.Icc 1 n).filter fun q => q.Prime ∧ n < q * q ∧ n / q = j)
      ((Finset.Icc 1 (Nat.sqrt n)).filter Nat.Prime) := by
    rw [Finset.disjoint_left]
    intro q hq₁ hq₂
    simp only [mem_biUnion, mem_Ioc, mem_filter, mem_Icc] at hq₁ hq₂
    rcases hq₁ with ⟨_, _, _, _, hqq, _⟩
    have : q * q ≤ n := Nat.le_sqrt.mp hq₂.1.2
    omega
  rw [← Finset.card_union_of_disjoint hdisj]
  apply congrArg Finset.card
  ext q
  simp only [mem_union, mem_biUnion, mem_Ioc, mem_filter, mem_Icc]
  constructor
  · rintro (⟨j, ⟨hjJ, _⟩, ⟨hq1, _⟩, hp, _, hdiv⟩ | ⟨⟨hq1, hqle⟩, hp⟩)
    · have hq_le : q ≤ n / (J + 1) :=
        (Nat.le_div_iff_mul_le (by omega)).mpr (by
          have : q * j ≤ n := by rw [← hdiv]; exact Nat.mul_div_le n q
          have : J + 1 ≤ j := by omega
          nlinarith)
      exact ⟨⟨hq1, hq_le⟩, hp⟩
    · exact ⟨⟨hq1, hqle.trans hsqrt_le⟩, hp⟩
  · rintro ⟨⟨hq1, hq_le⟩, hp⟩
    by_cases hle : q ≤ Nat.sqrt n
    · exact Or.inr ⟨⟨hq1, hle⟩, hp⟩
    · left
      have hqq : n < q * q := by
        by_contra h; push Not at h
        exact hle (Nat.le_sqrt.mpr h)
      refine ⟨n / q, ⟨?_, Nat.div_le_self n q⟩, ⟨hq1, hq_le.trans (Nat.div_le_self n (J + 1))⟩,
        hp, hqq, rfl⟩
      have : (J + 1) * q ≤ n := by
        have := (Nat.le_div_iff_mul_le (by omega : 0 < J + 1)).mp hq_le
        linarith
      have : J + 1 ≤ n / q := (Nat.le_div_iff_mul_le hp.pos).mpr (by linarith)
      omega

/-- From PNT, `π(n / k) / (n / log n) → 1 / k` for every fixed `k ≥ 1`. -/
lemma pnt_div_limit
    (hPNT : Tendsto (fun n : ℕ => (Nat.primeCounting n : ℝ) / ((n : ℝ) / Real.log (n : ℝ))) atTop (𝓝 1))
    {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (fun n : ℕ => (Nat.primeCounting (n / k) : ℝ) / ((n : ℝ) / Real.log (n : ℝ)))
      atTop (𝓝 (1 / (k : ℝ))) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hdiv_top : Tendsto (fun n : ℕ => n / k) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b => ⟨b * k, fun n hn => (Nat.le_div_iff_mul_le hk).mpr hn⟩
  have h1 := hPNT.comp hdiv_top
  -- Ratio `((n / k : ℕ) / log (n / k)) / (n / log n) → 1 / k`
  have hratio : Tendsto (fun n : ℕ =>
      (((n / k : ℕ) : ℝ) / Real.log ((n / k : ℕ) : ℝ)) / ((n : ℝ) / Real.log (n : ℝ)))
      atTop (𝓝 (1 / (k : ℝ))) := by
    have hA : Tendsto (fun n : ℕ => ((n / k : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 (1 / (k : ℝ))) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
        (g := fun n : ℕ => ((n : ℝ) / (k : ℝ) - 1) / (n : ℝ))
        (h := fun _ => 1 / (k : ℝ)) ?_ tendsto_const_nhds ?_ ?_
      · have hsub : Tendsto (fun n : ℕ => (1 : ℝ) / (k : ℝ) - 1 / (n : ℝ)) atTop (𝓝 (1 / (k : ℝ) - 0)) :=
          tendsto_const_nhds.sub (tendsto_one_div_atTop_nhds_zero_nat)
        rw [sub_zero] at hsub
        refine hsub.congr' ?_
        filter_upwards [eventually_ge_atTop 1] with n hn
        have hn0 : (n : ℝ) ≠ 0 := by positivity
        field_simp [hn0, hk_pos.ne']
      · filter_upwards [eventually_ge_atTop 1] with n hn
        have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
        refine div_le_div_of_nonneg_right ?_ hn_pos.le
        have hlt : n < (n / k) * k + k := by
          have := Nat.lt_div_mul_add hk (a := n); linarith
        have hltR : (n : ℝ) < ((n / k : ℕ) : ℝ) * (k : ℝ) + (k : ℝ) := by exact_mod_cast hlt
        rw [sub_le_iff_le_add, div_le_iff₀ hk_pos]; linarith
      · filter_upwards [eventually_ge_atTop 1] with n hn
        have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
        rw [div_le_div_iff₀ hn_pos hk_pos, one_mul]
        exact_mod_cast Nat.div_mul_le_self n k
    have hB : Tendsto (fun n : ℕ => Real.log (n : ℝ) / Real.log ((n / k : ℕ) : ℝ)) atTop (𝓝 1) := by
      have hlog_inv : Tendsto (fun n : ℕ => Real.log ((n / k : ℕ) : ℝ) / Real.log (n : ℝ)) atTop (𝓝 1) := by
        have hlog_div : Tendsto (fun n : ℕ => Real.log (((n / k : ℕ) : ℝ) / (n : ℝ)) / Real.log (n : ℝ))
            atTop (𝓝 0) := by
          have hlogA : Tendsto (fun n : ℕ => Real.log (((n / k : ℕ) : ℝ) / (n : ℝ)))
              atTop (𝓝 (Real.log (1 / (k : ℝ)))) :=
            (Real.continuousAt_log (by positivity)).tendsto.comp hA
          have hlog_top : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
            Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
          simpa using hlogA.div_atTop hlog_top
        have hadd := tendsto_const_nhds (x := (1 : ℝ)).add hlog_div
        rw [add_zero] at hadd
        refine hadd.congr' ?_
        filter_upwards [eventually_ge_atTop (2 * k)] with n hn
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
        have hq_pos : (0 : ℝ) < ((n / k : ℕ) : ℝ) := by
          exact_mod_cast Nat.div_pos (by omega) hk
        have hlogn : Real.log (n : ℝ) ≠ 0 :=
          (Real.log_pos (by exact_mod_cast (show 1 < n by omega))).ne'
        rw [Real.log_div hq_pos.ne' hn_pos.ne']
        field_simp [hlogn]
        ring
      have := hlog_inv.inv₀ one_ne_zero
      simpa using this
    have hmul := hA.mul hB
    rw [mul_one] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop (2 * k)] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hlogn : Real.log (n : ℝ) ≠ 0 :=
      (Real.log_pos (by exact_mod_cast (show 1 < n by omega))).ne'
    have hq_gt1 : 1 < n / k := by
      have : 2 ≤ n / k := (Nat.le_div_iff_mul_le hk).mpr (by omega)
      omega
    have hlogq : Real.log ((n / k : ℕ) : ℝ) ≠ 0 :=
      (Real.log_pos (by exact_mod_cast hq_gt1)).ne'
    field_simp [hn_pos.ne', hlogn, hlogq]
  have hprod := h1.mul hratio
  rw [one_mul] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop (2 * k)] with n hn
  have hq_gt1 : 1 < n / k := by
    have : 2 ≤ n / k := (Nat.le_div_iff_mul_le hk).mpr (by omega)
    omega
  have hq_pos : (0 : ℝ) < ((n / k : ℕ) : ℝ) := by positivity
  have hlogq : Real.log ((n / k : ℕ) : ℝ) ≠ 0 :=
    (Real.log_pos (by exact_mod_cast hq_gt1)).ne'
  have hden : (((n / k : ℕ) : ℝ) / Real.log ((n / k : ℕ) : ℝ)) ≠ 0 :=
    div_ne_zero hq_pos.ne' hlogq
  dsimp [Function.comp]
  field_simp [hden]

lemma N_j_limit
    (hPNT : Tendsto (fun n : ℕ => (Nat.primeCounting n : ℝ) / ((n : ℝ) / Real.log (n : ℝ))) atTop (𝓝 1))
    {j : ℕ} (hj : 1 ≤ j) :
    Tendsto (fun n : ℕ => (N_j n j : ℝ) / ((n : ℝ) / Real.log (n : ℝ))) atTop (𝓝 (w j)) := by
  have h1 := pnt_div_limit hPNT hj
  have h2 := pnt_div_limit hPNT (show 1 ≤ j + 1 by omega)
  have hsub := h1.sub h2
  have hw : 1 / (j : ℝ) - 1 / ((j + 1 : ℕ) : ℝ) = w j := by
    have hj0 : (j : ℝ) ≠ 0 := by positivity
    have hj1 : (j : ℝ) + 1 ≠ 0 := by positivity
    simp only [w, show j ≠ 0 by omega, ↓reduceIte, Nat.cast_add, Nat.cast_one]
    field_simp [hj0, hj1]
    ring
  rw [hw] at hsub
  refine hsub.congr' ?_
  filter_upwards [eventually_ge_atTop ((j + 1) ^ 2 + 1)] with n hn
  rw [N_j_eq_sub hj (by omega)]
  have hle : Nat.primeCounting (n / (j + 1)) ≤ Nat.primeCounting (n / j) :=
    Nat.monotone_primeCounting (Nat.div_le_div_left (Nat.le_succ j) hj)
  rw [Nat.cast_sub hle, sub_div]

lemma sqrt_primeCounting_o
    (_hPNT : Tendsto (fun n : ℕ => (Nat.primeCounting n : ℝ) / ((n : ℝ) / Real.log (n : ℝ))) atTop (𝓝 1)) :
    Tendsto (fun n : ℕ => (Nat.primeCounting (Nat.sqrt n) : ℝ) / ((n : ℝ) / Real.log (n : ℝ)))
      atTop (𝓝 0) := by
  -- Trivial bound: π(√n) ≤ √n, and √n / (n / log n) = log n / √n → 0!
  have hupper : Tendsto (fun n : ℕ => Real.log (n : ℝ) / Real.sqrt (n : ℝ)) atTop (𝓝 0) := by
    have h := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    -- Better: `log x / x^(1/2) → 0` via `isLittleO_log_rpow_atTop`
    have hlo := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero
    have hcomp := hlo.comp tendsto_natCast_atTop_atTop
    refine hcomp.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n _
    simp [Real.sqrt_eq_rpow]
  refine squeeze_zero' ?_ ?_ hupper
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
    positivity
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
    have hpi : (Nat.primeCounting (Nat.sqrt n) : ℝ) ≤ Real.sqrt (n : ℝ) := by
      calc (Nat.primeCounting (Nat.sqrt n) : ℝ) ≤ (Nat.sqrt n : ℝ) := by
            exact_mod_cast (by
              rw [primeCounting_eq_card_Icc]
              exact (card_filter_le _ _).trans (by simp))
        _ ≤ Real.sqrt (n : ℝ) := Real.le_sqrt_of_sq_le (by rw [sq]; exact_mod_cast Nat.sqrt_le n)
    rw [div_div_eq_mul_div, div_le_div_iff₀ hn_pos (Real.sqrt_pos.mpr hn_pos)]
    have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
    calc (Nat.primeCounting (Nat.sqrt n) : ℝ) * Real.log (n : ℝ) * Real.sqrt (n : ℝ)
        ≤ Real.sqrt (n : ℝ) * Real.log (n : ℝ) * Real.sqrt (n : ℝ) := by
          gcongr
      _ = Real.log (n : ℝ) * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) := by ring
      _ = Real.log (n : ℝ) * (n : ℝ) := by rw [hsq]

lemma tail_N_j_limit
    (hPNT : Tendsto (fun n : ℕ => (Nat.primeCounting n : ℝ) / ((n : ℝ) / Real.log (n : ℝ))) atTop (𝓝 1))
    {J : ℕ} (hJ : 1 ≤ J) :
    Tendsto (fun n : ℕ => ((∑ j ∈ Finset.Ioc J n, N_j n j : ℕ) : ℝ) / ((n : ℝ) / Real.log (n : ℝ)))
      atTop (𝓝 (1 / ((J : ℝ) + 1))) := by
  have h1 := pnt_div_limit hPNT (show 1 ≤ J + 1 by omega)
  have h2 := sqrt_primeCounting_o hPNT
  have hsub := h1.sub h2
  rw [sub_zero, Nat.cast_add, Nat.cast_one] at hsub
  refine hsub.congr' ?_
  filter_upwards [eventually_ge_atTop ((J + 1) ^ 2 + 1)] with n hn
  rw [sum_N_j_Ioc hJ (by omega)]
  have hle : Nat.primeCounting (Nat.sqrt n) ≤ Nat.primeCounting (n / (J + 1)) := by
    apply Nat.monotone_primeCounting
    rw [Nat.le_div_iff_mul_le (by omega : 0 < J + 1)]
    have h1 : Nat.sqrt n * Nat.sqrt n ≤ n := Nat.sqrt_le n
    have h2 : J + 1 ≤ Nat.sqrt n := Nat.le_sqrt.mpr (by nlinarith)
    nlinarith
  rw [Nat.cast_sub hle, sub_div]

/-! ### Part 3: Uniform Positive Tail Bound and Canonical Extension -/

lemma pnt_upper_bound
    (hPNT : Tendsto (fun n : ℕ => (Nat.primeCounting n : ℝ) / ((n : ℝ) / Real.log (n : ℝ))) atTop (𝓝 1)) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 2 ≤ m → (Nat.primeCounting m : ℝ) ≤ C * ((m : ℝ) / Real.log (m : ℝ)) := by
  have hev := (tendsto_order.mp hPNT).2 2 (by norm_num)
  rw [eventually_atTop] at hev
  obtain ⟨M, hM⟩ := hev
  -- For m < M, bound by max over Finset.Icc 2 M
  let S := (Finset.Icc 2 M).image fun m => (Nat.primeCounting m : ℝ) / ((m : ℝ) / Real.log (m : ℝ))
  let C := max 2 (if h : S.Nonempty then S.max' h else 2)
  refine ⟨C, by positivity, fun m hm => ?_⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hlog_pos : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < m by omega))
  have hden : 0 < (m : ℝ) / Real.log (m : ℝ) := div_pos hm_pos hlog_pos
  rw [← div_le_iff₀ hden]
  by_cases hle : M ≤ m
  · exact (hM m hle).le.trans (le_max_left _ _)
  · have hm_mem : m ∈ Finset.Icc 2 M := mem_Icc.mpr ⟨hm, by omega⟩
    have hSne : S.Nonempty := ⟨_, mem_image_of_mem _ hm_mem⟩
    have hleS : (Nat.primeCounting m : ℝ) / ((m : ℝ) / Real.log (m : ℝ)) ≤ S.max' hSne :=
      le_max' S _ (mem_image_of_mem _ hm_mem)
    exact hleS.trans (by simp [C, hSne])

/-- Uniform dyadic positive tail bound: for any compatible `U`, `J ≥ 1`, and `n ≥ 4`,
`(∑_{j ∈ Ioc J n} N_j(n) * max 0 (e_j(U))) / (n / log n) ≤ C_tail * J^(-1/6)`. -/
lemma positive_tail_bound
    (hPNT : Tendsto (fun n : ℕ => (Nat.primeCounting n : ℝ) / ((n : ℝ) / Real.log (n : ℝ))) atTop (𝓝 1)) :
    ∃ C_tail : ℝ, 0 < C_tail ∧ ∀ (J : ℕ), 1 ≤ J → ∀ (n : ℕ), 4 ≤ n →
      ∀ (U : ℕ → Finset ℕ), compatible U →
        (∑ j ∈ Finset.Ioc J n, (N_j n j : ℝ) * max 0 (exc U j)) / ((n : ℝ) / Real.log (n : ℝ)) ≤
          C_tail * (J : ℝ) ^ (-(1 / 6 : ℝ)) := by
  obtain ⟨C, hCpos, hC⟩ := pnt_upper_bound hPNT
  -- Dyadic blocks: for each m : ℕ, block B_m = Icc (J * 2^m) (J * 2^(m+1) - 1)
  -- Each j in Ioc J n with N_j n j > 0 has j^2 < n, so j < √n and n / j ≥ √n ≥ 2.
  -- In block m (K = J * 2^m ≤ j < 2 K):
  --   max 0 (exc U j) ≤ 3 * (2 K)^(5/6)
  --   ∑_{j ∈ block m} N_j n j ≤ π(n / K) ≤ C * (n / K) / log(n / K) ≤ 2 C * (n / K) / log n
  --   Product ≤ 6 C * 2^(5/6) * K^(-1/6) * (n / log n) = 6 C * 2^(5/6) * J^(-1/6) * (2^(-1/6))^m * (n / log n)
  let r : ℝ := (2 : ℝ) ^ (-(1 / 6 : ℝ))
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  let C_tail : ℝ := 12 * C * (2 : ℝ) ^ (5 / 6 : ℝ) / (1 - r)
  refine ⟨C_tail, div_pos (by positivity) (sub_pos.mpr hr1), fun J hJ n hn U hU => ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hden : 0 < (n : ℝ) / Real.log (n : ℝ) := div_pos hn_pos hlog_pos
  rw [div_le_iff₀ hden]
  -- Filter to active j with j * j < n
  have hactive : ∑ j ∈ Finset.Ioc J n, (N_j n j : ℝ) * max 0 (exc U j) =
      ∑ j ∈ (Finset.Ioc J n).filter (fun j => j * j < n), (N_j n j : ℝ) * max 0 (exc U j) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with h
    · rfl
    · rw [N_j_eq_zero_of_sq_ge (by omega)]; simp
  rw [hactive]
  -- Cover active j by M = n + 1 dyadic blocks Ico (J * 2^m) (J * 2^(m+1))
  let blk (m : ℕ) := Finset.Ico (J * 2 ^ m) (J * 2 ^ (m + 1))
  have hcover : (Finset.Ioc J n).filter (fun j => j * j < n) ⊆
      (Finset.range (n + 1)).biUnion (fun m => (blk m).filter (fun j => j * j < n)) := by
    intro j hj
    have hj1 := mem_Ioc.mp (mem_filter.mp hj).1
    have hj2 := (mem_filter.mp hj).2
    let m := Nat.log 2 (j / J)
    have hq_pos : 1 ≤ j / J := Nat.div_pos (by omega) hJ
    have hm_le : m < n + 1 := by
      have : m ≤ j / J := Nat.log_le_self 2 (j / J)
      have : j / J ≤ n := (Nat.div_le_self j J).trans hj1.2
      omega
    refine mem_biUnion.mpr ⟨m, mem_range.mpr hm_le, mem_filter.mpr ⟨mem_Ico.mpr ⟨?_, ?_⟩, hj2⟩⟩
    · have hpow : 2 ^ m ≤ j / J := Nat.pow_log_le_self 2 (by omega)
      calc J * 2 ^ m ≤ J * (j / J) := Nat.mul_le_mul_left J hpow
        _ ≤ j := Nat.mul_div_le j J
    · have hlt : j / J < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by decide) (j / J)
      have := Nat.lt_mul_div_succ j (show 0 < J by omega)
      have : J * (j / J + 1) ≤ J * 2 ^ (m + 1) := Nat.mul_le_mul_left J hlt
      omega
  have hsum_le : ∑ j ∈ (Finset.Ioc J n).filter (fun j => j * j < n), (N_j n j : ℝ) * max 0 (exc U j) ≤
      ∑ m ∈ Finset.range (n + 1),
        ∑ j ∈ (blk m).filter (fun j => j * j < n), (N_j n j : ℝ) * max 0 (exc U j) := by
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun j => (N_j n j : ℝ) * max 0 (exc U j)) hcover (fun _ _ _ => by positivity)
    have h2 : ∀ s : Finset ℕ,
        ∑ j ∈ s.biUnion (fun m => (blk m).filter (fun j => j * j < n)), (N_j n j : ℝ) * max 0 (exc U j) ≤
          ∑ m ∈ s, ∑ j ∈ (blk m).filter (fun j => j * j < n), (N_j n j : ℝ) * max 0 (exc U j) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.biUnion_insert, Finset.sum_insert ha]
        have hu := Finset.sum_union_inter (s₁ := (blk a).filter (fun j => j * j < n))
          (s₂ := s.biUnion (fun m => (blk m).filter (fun j => j * j < n)))
          (f := fun j => (N_j n j : ℝ) * max 0 (exc U j))
        have hnn : 0 ≤ ∑ j ∈ ((blk a).filter (fun j => j * j < n)) ∩
            (s.biUnion (fun m => (blk m).filter (fun j => j * j < n))),
            (N_j n j : ℝ) * max 0 (exc U j) :=
          Finset.sum_nonneg fun _ _ => by positivity
        linarith
    exact h1.trans (h2 (Finset.range (n + 1)))
  -- Bound each dyadic block m
  have hblk_bound : ∀ m ∈ Finset.range (n + 1),
      ∑ j ∈ (blk m).filter (fun j => j * j < n), (N_j n j : ℝ) * max 0 (exc U j) ≤
        12 * C * (2 : ℝ) ^ (5 / 6 : ℝ) * ((J : ℝ) ^ (-(1 / 6 : ℝ)) * r ^ m) *
          ((n : ℝ) / Real.log (n : ℝ)) := by
    intro m _
    set K := J * 2 ^ m
    have hK_pos : 1 ≤ K := Nat.mul_pos hJ (Nat.one_le_two_pow)
    by_cases hne : ((blk m).filter (fun j => j * j < n)).Nonempty
    · obtain ⟨j0, hj0⟩ := hne
      have hK_sq : K * K < n := by
        have hjK : K ≤ j0 := (mem_Ico.mp (mem_filter.mp hj0).1).1
        have hj2 : j0 * j0 < n := (mem_filter.mp hj0).2
        nlinarith
      -- Bound each max 0 (exc U j) ≤ 3 * (2 * K)^(5/6)
      have hexc_le : ∀ j ∈ (blk m).filter (fun j => j * j < n),
          max 0 (exc U j) ≤ 3 * ((2 * K : ℕ) : ℝ) ^ (5 / 6 : ℝ) := by
        intro j hj
        have hj1 : 1 ≤ j := hK_pos.trans (mem_Ico.mp (mem_filter.mp hj).1).1
        have hj_lt : j < 2 * K := by
          have := (mem_Ico.mp (mem_filter.mp hj).1).2
          have : J * 2 ^ (m + 1) = 2 * K := by dsimp [K]; ring
          omega
        refine max_le (by positivity) ?_
        have hsid := sidon_card_bound hj1 (hU.1 j) (hU.2 j j)
        have hmono : (j : ℝ) ^ (5 / 6 : ℝ) ≤ ((2 * K : ℕ) : ℝ) ^ (5 / 6 : ℝ) :=
          Real.rpow_le_rpow (Nat.cast_nonneg j) (by exact_mod_cast hj_lt.le) (by norm_num)
        exact hsid.trans (by linarith)
      have h1 : ∑ j ∈ (blk m).filter (fun j => j * j < n), (N_j n j : ℝ) * max 0 (exc U j) ≤
          (∑ j ∈ (blk m).filter (fun j => j * j < n), (N_j n j : ℝ)) *
            (3 * ((2 * K : ℕ) : ℝ) ^ (5 / 6 : ℝ)) := by
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hexc_le j hj) (Nat.cast_nonneg _)
      -- Sum of N_j over j ∈ block m with j^2 < n is ≤ π(n / K)
      have hsumN : ∑ j ∈ (blk m).filter (fun j => j * j < n), N_j n j ≤ Nat.primeCounting (n / K) := by
        rw [primeCounting_eq_card_Icc]
        simp only [N_j]
        rw [← Finset.card_biUnion]
        · refine card_le_card fun q hq => ?_
          rcases mem_biUnion.mp hq with ⟨j, hj, hqj⟩
          have hjK : K ≤ j := (mem_Ico.mp (mem_filter.mp hj).1).1
          have hq' := mem_filter.mp hqj
          have hq_le : q ≤ n / K := by
            rw [Nat.le_div_iff_mul_le hK_pos]
            have : q * j ≤ n := by rw [← hq'.2.2.2]; exact Nat.mul_div_le n q
            nlinarith
          exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hq'.2.1.one_lt.le, hq_le⟩, hq'.2.1⟩
        · intro j₁ _ j₂ _ hneq
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro q hq₁ hq₂
          exact hneq ((mem_filter.mp hq₁).2.2.2.symm.trans (mem_filter.mp hq₂).2.2.2)
      -- Since K^2 < n and n ≥ 4, n / K ≥ 2 and (n / K)^2 ≥ n / 4? Better: n / K ≥ √n ≥ n^(1/2) / 2
      have hdiv_ge2 : 2 ≤ n / K := by
        rw [Nat.le_div_iff_mul_le hK_pos]
        by_cases hK1 : K = 1
        · omega
        · nlinarith
      have hpi_le := hC (n / K) hdiv_ge2
      -- Compare log(n / K) with (1/4) * log n: since K^2 < n, n / K ≥ (n / 2) / √n? Actually (n / K) ≥ K + 1, and (n/K)^2 ≥ (n / 2) when n ≥ 4!
      -- Even simpler: (n / K + 1) > n / K implies (n / K) ≥ n / (2 * K), and K < √n, so (n / K) ≥ √n / 2?
      -- Wait: if K = 1, n / 1 = n ≥ n^(1/4). If K ≥ 2, K * K < n → K < √n → n / K ≥ (n / K) and 2 * (n / K) ≥ n / K + 1 > n / K ≥ √n!
      -- Check: (n / K) ^ 4 ≥ n for all n ≥ 4 and K * K < n!
      -- Proof: if K = 1: n^4 ≥ n. If K ≥ 2: n / K ≥ K (since K * K < n), so (n / K)^2 ≥ (n / K) * K = n - (n % K) > n - K ≥ n - n/2 = n/2,
      -- and since n/K ≥ 2, (n/K)^4 ≥ 4 * (n/K)^2 > 2 * n > n!!
      have hpow4 : n ≤ (n / K) ^ 4 := by
        by_cases hK1 : K = 1
        · rw [hK1]; simp; exact le_self_pow₀ (by omega) (by decide)
        · have hgeK : K ≤ n / K := (Nat.le_div_iff_mul_le hK_pos).mpr hK_sq.le
          have hrem : n % K < K := Nat.mod_lt n hK_pos
          have hmul : K * (n / K) + n % K = n := Nat.div_add_mod n K
          have hsq2 : n < 2 * ((n / K) * (n / K)) := by nlinarith
          have h4 : (n / K) ^ 4 = ((n / K) * (n / K)) * ((n / K) * (n / K)) := by ring
          nlinarith
      have hlog_ge : Real.log (n : ℝ) / 4 ≤ Real.log ((n / K : ℕ) : ℝ) := by
        have h1 : Real.log (n : ℝ) ≤ Real.log (((n / K : ℕ) : ℝ) ^ 4) :=
          Real.log_le_log hn_pos (by exact_mod_cast hpow4)
        rw [Real.log_pow] at h1
        linarith
      have hpi_bound : (Nat.primeCounting (n / K) : ℝ) ≤ 4 * C * ((n : ℝ) / (K : ℝ)) / Real.log (n : ℝ) := by
        have hdivR : ((n / K : ℕ) : ℝ) ≤ (n : ℝ) / (K : ℝ) := by
          rw [le_div_iff₀ (by positivity : (0 : ℝ) < K)]
          exact_mod_cast Nat.div_mul_le_self n K
        have hlogq_pos : 0 < Real.log ((n / K : ℕ) : ℝ) := by linarith
        calc (Nat.primeCounting (n / K) : ℝ)
            ≤ C * (((n / K : ℕ) : ℝ) / Real.log ((n / K : ℕ) : ℝ)) := hpi_le
          _ ≤ C * (((n : ℝ) / (K : ℝ)) / (Real.log (n : ℝ) / 4)) := by
              refine mul_le_mul_of_nonneg_left ?_ hCpos.le
              exact div_le_div₀ (by positivity) hdivR (by positivity) hlog_ge
          _ = 4 * C * ((n : ℝ) / (K : ℝ)) / Real.log (n : ℝ) := by ring
      have hsumN_R : (∑ j ∈ (blk m).filter (fun j => j * j < n), (N_j n j : ℝ)) ≤
          4 * C * ((n : ℝ) / (K : ℝ)) / Real.log (n : ℝ) := by
        have : (∑ j ∈ (blk m).filter (fun j => j * j < n), (N_j n j : ℝ)) =
            ((∑ j ∈ (blk m).filter (fun j => j * j < n), N_j n j : ℕ) : ℝ) := by push_cast; rfl
        rw [this]
        exact (Nat.cast_le.mpr hsumN).trans hpi_bound
      have hK_rpow : ((2 * K : ℕ) : ℝ) ^ (5 / 6 : ℝ) / (K : ℝ) =
          (2 : ℝ) ^ (5 / 6 : ℝ) * ((J : ℝ) ^ (-(1 / 6 : ℝ)) * r ^ m) := by
        have hK0 : (0 : ℝ) < (K : ℝ) := by positivity
        have hJ0 : (0 : ℝ) < (J : ℝ) := by positivity
        have h2m0 : (0 : ℝ) < ((2 : ℝ) ^ m) := by positivity
        push_cast
        rw [Real.mul_rpow (by norm_num) hK0.le, mul_div_assoc]
        congr 1
        have h1 : (K : ℝ) ^ (5 / 6 : ℝ) / (K : ℝ) = (K : ℝ) ^ (-(1 / 6 : ℝ)) := by
          rw [← Real.rpow_sub_one hK0.ne']; norm_num
        rw [h1]
        have hK_eq : (K : ℝ) = (J : ℝ) * (2 : ℝ) ^ m := by dsimp [K]; push_cast; rfl
        rw [hK_eq, Real.mul_rpow hJ0.le h2m0.le]
        congr 1
        dsimp [r]
        rw [← Real.rpow_natCast (2 : ℝ) m, ← Real.rpow_mul (by norm_num),
            ← Real.rpow_natCast ((2 : ℝ) ^ (-(1 / 6 : ℝ))) m, ← Real.rpow_mul (by norm_num), mul_comm]
      calc ∑ j ∈ (blk m).filter (fun j => j * j < n), (N_j n j : ℝ) * max 0 (exc U j)
          ≤ (4 * C * ((n : ℝ) / (K : ℝ)) / Real.log (n : ℝ)) * (3 * ((2 * K : ℕ) : ℝ) ^ (5 / 6 : ℝ)) :=
            h1.trans (mul_le_mul_of_nonneg_right hsumN_R (by positivity))
        _ = 12 * C * (((2 * K : ℕ) : ℝ) ^ (5 / 6 : ℝ) / (K : ℝ)) * ((n : ℝ) / Real.log (n : ℝ)) := by ring
        _ = 12 * C * (2 : ℝ) ^ (5 / 6 : ℝ) * ((J : ℝ) ^ (-(1 / 6 : ℝ)) * r ^ m) *
              ((n : ℝ) / Real.log (n : ℝ)) := by rw [hK_rpow]; ring
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
      positivity
  have hgeom : ∑ m ∈ Finset.range (n + 1), r ^ m ≤ 1 / (1 - r) := by
    rw [geom_sum_eq hr1.ne]
    have h1 : 1 - r ^ (n + 1) ≤ 1 := by linarith [pow_nonneg hr0 (n + 1)]
    have h2 : (r ^ (n + 1) - 1) / (r - 1) = (1 - r ^ (n + 1)) / (1 - r) := by
      have : r - 1 ≠ 0 := by linarith
      have : 1 - r ≠ 0 := by linarith
      field_simp; ring
    rw [h2]
    exact div_le_div_of_nonneg_right h1 (by linarith)
  calc ∑ j ∈ (Finset.Ioc J n).filter (fun j => j * j < n), (N_j n j : ℝ) * max 0 (exc U j)
      ≤ ∑ m ∈ Finset.range (n + 1),
          12 * C * (2 : ℝ) ^ (5 / 6 : ℝ) * ((J : ℝ) ^ (-(1 / 6 : ℝ)) * r ^ m) *
            ((n : ℝ) / Real.log (n : ℝ)) := hsum_le.trans (Finset.sum_le_sum hblk_bound)
    _ = 12 * C * (2 : ℝ) ^ (5 / 6 : ℝ) * (J : ℝ) ^ (-(1 / 6 : ℝ)) * ((n : ℝ) / Real.log (n : ℝ)) *
          ∑ m ∈ Finset.range (n + 1), r ^ m := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by ring
    _ ≤ 12 * C * (2 : ℝ) ^ (5 / 6 : ℝ) * (J : ℝ) ^ (-(1 / 6 : ℝ)) * ((n : ℝ) / Real.log (n : ℝ)) *
          (1 / (1 - r)) := mul_le_mul_of_nonneg_left hgeom (by positivity)
    _ = C_tail * (J : ℝ) ^ (-(1 / 6 : ℝ)) * ((n : ℝ) / Real.log (n : ℝ)) := by dsimp [C_tail]; ring

/-- Canonical extension of a compatible family from cutoff `J ≥ 1`. -/
def canonExt (U : ℕ → Finset ℕ) (J : ℕ) (j : ℕ) : Finset ℕ :=
  if j ≤ J then U j else U J ∪ (Finset.Ioc J j).filter Nat.Prime

lemma canonExt_compatible {U : ℕ → Finset ℕ} (hU : compatible U) (J : ℕ) :
    compatible (canonExt U J) := by
  constructor
  · intro j
    dsimp [canonExt]
    split_ifs with h
    · exact hU.1 j
    · intro x hx
      rcases mem_union.mp hx with hx1 | hx2
      · have hxI := mem_Icc.mp (hU.1 J hx1)
        exact mem_Icc.mpr ⟨hxI.1, hxI.2.trans (by omega)⟩
      · have hxI := mem_Ioc.mp (mem_filter.mp hx2).1
        exact mem_Icc.mpr ⟨by omega, hxI.2⟩
  · intro i j m
    -- Helper: any element of `canonExt U J k` is either `≤ J` (in `U (min k J)`) or a prime `> J`.
    let old (k : ℕ) : Finset ℕ := U (min k J)
    have hsplit : ∀ k x, x ∈ canonExt U J k →
        (x ∈ old k ∧ x ≤ J) ∨ (x.Prime ∧ J < x) := by
      intro k x hx
      dsimp [canonExt] at hx
      split_ifs at hx with hk
      · left
        have hmin : min k J = k := min_eq_left hk
        exact ⟨by simpa [old, hmin] using hx, (mem_Icc.mp (hU.1 k hx)).2.trans hk⟩
      · rcases mem_union.mp hx with hx1 | hx2
        · left
          have hmin : min k J = J := min_eq_right (by omega)
          exact ⟨by simpa [old, hmin] using hx1, (mem_Icc.mp (hU.1 J hx1)).2⟩
        · right
          exact ⟨(mem_filter.mp hx2).2, (mem_Ioc.mp (mem_filter.mp hx2).1).1⟩
    -- Count by how many prime factors `> J` divide `m` (with multiplicity):
    -- Actually even simpler: every pair `(a, b) ∈ S` has `a * b = m`.
    -- Case 1: `m` has NO prime factor `> J`. Then both `a, b ≤ J`, so `(a, b) ∈ old i ×ˢ old j`, card ≤ 2.
    -- Case 2: `m` has a prime factor `p > J`, and `m / p` has NO prime factor `> J`.
    --   Then either `a = p, b = m / p` or `a = m / p, b = p` (at most 2 pairs!).
    -- Case 3: `m` has two (not necessarily distinct) prime factors `p, q > J` with `p * q = m`.
    --   Then `(a, b) ∈ {(p, q), (q, p)}` (at most 2 pairs!).
    --   (And if `m` is not of any of these 3 forms, `S = ∅`!)
    let S := (canonExt U J i ×ˢ canonExt U J j).filter fun p => p.1 * p.2 = m
    by_cases hbig : ∃ p, p.Prime ∧ J < p ∧ p ∣ m
    · obtain ⟨p, hp, hpJ, hpm⟩ := hbig
      by_cases hbig2 : ∃ q, q.Prime ∧ J < q ∧ q ∣ (m / p)
      · obtain ⟨q, hq, hqJ, hqm⟩ := hbig2
        -- Every `(a, b) ∈ S` must satisfy `(a, b) = (p, q)` or `(a, b) = (q, p)`!
        have hsub : S ⊆ {(p, q), (q, p)} := by
          intro ⟨a, b⟩ hab
          have hab' := mem_filter.mp hab
          have ha := hsplit i a (mem_product.mp hab'.1).1
          have hb := hsplit j b (mem_product.mp hab'.1).2
          have hpm_ab : p ∣ a * b := hab'.2.symm ▸ hpm
          have hpa_or_pb : p ∣ a ∨ p ∣ b := hp.dvd_mul.mp hpm_ab
          have hnot_le : ∀ x, x ≤ J → ¬ p ∣ x → True := fun _ _ _ => trivial
          have hp_ndvd_le : ∀ x, 1 ≤ x → x ≤ J → ¬ p ∣ x := fun x hx1 hxJ hpx => by
            have := Nat.le_of_dvd (by omega) hpx; omega
          have hq_ndvd_le : ∀ x, 1 ≤ x → x ≤ J → ¬ q ∣ x := fun x hx1 hxJ hqx => by
            have := Nat.le_of_dvd (by omega) hqx; omega
          have ha_pos : 1 ≤ a := by
            rcases ha with ⟨ha1, _⟩ | ⟨ha1, _⟩
            · exact (mem_Icc.mp (hU.1 _ ha1)).1
            · exact ha1.one_lt.le
          have hb_pos : 1 ≤ b := by
            rcases hb with ⟨hb1, _⟩ | ⟨hb1, _⟩
            · exact (mem_Icc.mp (hU.1 _ hb1)).1
            · exact hb1.one_lt.le
          rcases hpa_or_pb with hpa | hpb
          · have ha_eq_p : a = p := by
              rcases ha with ⟨_, haJ⟩ | ⟨haP, _⟩
              · exact absurd hpa (hp_ndvd_le a ha_pos haJ)
              · exact ((Nat.prime_dvd_prime_iff_eq hp haP).mp hpa).symm
            have hbm : b = m / p := by
              rw [← hab'.2, ha_eq_p, Nat.mul_div_cancel_left b hp.pos]
            have hqb : q ∣ b := hbm ▸ hqm
            have hb_eq_q : b = q := by
              rcases hb with ⟨_, hbJ⟩ | ⟨hbP, _⟩
              · exact absurd hqb (hq_ndvd_le b hb_pos hbJ)
              · exact ((Nat.prime_dvd_prime_iff_eq hq hbP).mp hqb).symm
            simp [ha_eq_p, hb_eq_q]
          · have hb_eq_p : b = p := by
              rcases hb with ⟨_, hbJ⟩ | ⟨hbP, _⟩
              · exact absurd hpb (hp_ndvd_le b hb_pos hbJ)
              · exact ((Nat.prime_dvd_prime_iff_eq hp hbP).mp hpb).symm
            have ham : a = m / p := by
              rw [← hab'.2, hb_eq_p, Nat.mul_div_cancel a hp.pos]
            have hqa : q ∣ a := ham ▸ hqm
            have ha_eq_q : a = q := by
              rcases ha with ⟨_, haJ⟩ | ⟨haP, _⟩
              · exact absurd hqa (hq_ndvd_le a ha_pos haJ)
              · exact ((Nat.prime_dvd_prime_iff_eq hq haP).mp hqa).symm
            simp [ha_eq_q, hb_eq_p]
        exact (card_le_card hsub).trans (card_le_two)
      · -- Only one prime `p > J` divides `m`
        have hsub : S ⊆ {(p, m / p), (m / p, p)} := by
          intro ⟨a, b⟩ hab
          have hab' := mem_filter.mp hab
          have ha := hsplit i a (mem_product.mp hab'.1).1
          have hb := hsplit j b (mem_product.mp hab'.1).2
          have ha_pos : 1 ≤ a := by
            rcases ha with ⟨ha1, _⟩ | ⟨ha1, _⟩
            · exact (mem_Icc.mp (hU.1 _ ha1)).1
            · exact ha1.one_lt.le
          have hb_pos : 1 ≤ b := by
            rcases hb with ⟨hb1, _⟩ | ⟨hb1, _⟩
            · exact (mem_Icc.mp (hU.1 _ hb1)).1
            · exact hb1.one_lt.le
          have hp_ndvd_le : ∀ x, 1 ≤ x → x ≤ J → ¬ p ∣ x := fun x hx1 hxJ hpx => by
            have := Nat.le_of_dvd (by omega) hpx; omega
          rcases hp.dvd_mul.mp (hab'.2.symm ▸ hpm) with hpa | hpb
          · have ha_eq_p : a = p := by
              rcases ha with ⟨_, haJ⟩ | ⟨haP, _⟩
              · exact absurd hpa (hp_ndvd_le a ha_pos haJ)
              · exact ((Nat.prime_dvd_prime_iff_eq hp haP).mp hpa).symm
            have hbm : b = m / p := by rw [← hab'.2, ha_eq_p, Nat.mul_div_cancel_left b hp.pos]
            simp [ha_eq_p, hbm]
          · have hb_eq_p : b = p := by
              rcases hb with ⟨_, hbJ⟩ | ⟨hbP, _⟩
              · exact absurd hpb (hp_ndvd_le b hb_pos hbJ)
              · exact ((Nat.prime_dvd_prime_iff_eq hp hbP).mp hpb).symm
            have ham : a = m / p := by rw [← hab'.2, hb_eq_p, Nat.mul_div_cancel a hp.pos]
            simp [ham, hb_eq_p]
        exact (card_le_card hsub).trans card_le_two
    · -- No prime `> J` divides `m`, so every `(a, b) ∈ S` lies in `old i ×ˢ old j`!
      push Not at hbig
      have hsub : S ⊆ (old i ×ˢ old j).filter fun p => p.1 * p.2 = m := by
        intro ⟨a, b⟩ hab
        have hab' := mem_filter.mp hab
        have ha := hsplit i a (mem_product.mp hab'.1).1
        have hb := hsplit j b (mem_product.mp hab'.1).2
        have ha_old : a ∈ old i := by
          rcases ha with ⟨h1, _⟩ | ⟨haP, haJ⟩
          · exact h1
          · exact absurd (hab'.2 ▸ dvd_mul_right a b) (hbig a haP haJ)
        have hb_old : b ∈ old j := by
          rcases hb with ⟨h1, _⟩ | ⟨hbP, hbJ⟩
          · exact h1
          · exact absurd (hab'.2 ▸ dvd_mul_left b a) (hbig b hbP hbJ)
        exact mem_filter.mpr ⟨mem_product.mpr ⟨ha_old, hb_old⟩, hab'.2⟩
      exact (card_le_card hsub).trans (hU.2 (min i J) (min j J) m)

lemma canonExt_exc {U : ℕ → Finset ℕ} (hU : compatible U) {J j : ℕ} (hj : J < j) :
    exc (canonExt U J) j = exc U J := by
  dsimp [exc, canonExt]
  rw [if_neg (by omega)]
  have hdisj : Disjoint (U J) ((Finset.Ioc J j).filter Nat.Prime) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have h1 := (mem_Icc.mp (hU.1 J hx1)).2
    have h2 := (mem_Ioc.mp (mem_filter.mp hx2).1).1
    omega
  rw [card_union_of_disjoint hdisj]
  have hpi : ((Finset.Ioc J j).filter Nat.Prime).card =
      Nat.primeCounting j - Nat.primeCounting J := by
    apply Nat.eq_sub_of_add_eq
    rw [primeCounting_eq_card_Icc, primeCounting_eq_card_Icc]
    have hdisj' : Disjoint ((Finset.Ioc J j).filter Nat.Prime) ((Finset.Icc 1 J).filter Nat.Prime) := by
      rw [Finset.disjoint_left]
      intro p hp₁ hp₂
      simp only [mem_filter, mem_Ioc, mem_Icc] at hp₁ hp₂
      omega
    rw [← Finset.card_union_of_disjoint hdisj']
    apply congrArg Finset.card
    ext p
    simp only [mem_union, mem_filter, mem_Ioc, mem_Icc]
    constructor
    · rintro (⟨⟨_, h2⟩, hp⟩ | ⟨⟨h1, h2⟩, hp⟩)
      · exact ⟨⟨hp.one_lt.le, h2⟩, hp⟩
      · exact ⟨⟨h1, h2.trans hj.le⟩, hp⟩
    · rintro ⟨⟨h1, h2⟩, hp⟩
      by_cases hle : p ≤ J
      · exact Or.inr ⟨⟨h1, hle⟩, hp⟩
      · exact Or.inl ⟨⟨by omega, h2⟩, hp⟩
  rw [hpi]
  have hle : Nat.primeCounting J ≤ Nat.primeCounting j := Nat.monotone_primeCounting hj.le
  have : ((Nat.primeCounting j - Nat.primeCounting J : ℕ) : ℝ) =
      (Nat.primeCounting j : ℝ) - (Nat.primeCounting J : ℝ) := Nat.cast_sub hle
  push_cast
  linarith

/-! ### Part 4: Summability, Telescoping of `w`, and Main Variational Limit `Γ` -/

lemma sum_w_tail (J : ℕ) (hJ : 1 ≤ J) :
    HasSum (fun k : ℕ => w (J + 1 + k)) (1 / ((J : ℝ) + 1)) := by
  have hteles : ∀ m : ℕ, ∑ k ∈ Finset.range m, w (J + 1 + k) =
      1 / ((J : ℝ) + 1) - 1 / ((J : ℝ) + 1 + (m : ℝ)) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      have hne : J + 1 + m ≠ 0 := by omega
      simp only [w, hne, ↓reduceIte, Nat.cast_add, Nat.cast_one]
      have h1 : (J : ℝ) + 1 + (m : ℝ) ≠ 0 := by positivity
      have h2 : (J : ℝ) + 1 + (m : ℝ) + 1 ≠ 0 := by positivity
      field_simp [h1, h2]
      ring
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun k => by
    dsimp [w]; split_ifs <;> positivity)]
  have hlim : Tendsto (fun m : ℕ => 1 / ((J : ℝ) + 1) - 1 / ((J : ℝ) + 1 + (m : ℝ)))
      atTop (𝓝 (1 / ((J : ℝ) + 1) - 0)) := by
    refine tendsto_const_nhds.sub ?_
    exact tendsto_const_nhds.div_atTop
      (tendsto_atTop_add_const_left atTop ((J : ℝ) + 1) tendsto_natCast_atTop_atTop)
  rw [sub_zero] at hlim
  exact hlim.congr (fun m => (hteles m).symm)

lemma summable_w_pos_bound :
    Summable (fun j : ℕ => w j * (3 * (j : ℝ) ^ (5 / 6 : ℝ))) := by
  have h76 : Summable (fun j : ℕ => (3 : ℝ) * ((j : ℝ) ^ (7 / 6 : ℝ))⁻¹) :=
    (Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 7 / 6)).mul_left 3
  refine Summable.of_nonneg_of_le (fun j => by dsimp [w]; split_ifs <;> positivity) (fun j => ?_) h76
  by_cases hj : j = 0
  · simp [w, hj]
  · simp only [w, hj, ↓reduceIte]
    have hj_pos : (0 : ℝ) < (j : ℝ) := by positivity
    have h1 : 1 / ((j : ℝ) * ((j : ℝ) + 1)) ≤ 1 / ((j : ℝ) ^ 2) := by
      refine one_div_le_one_div_of_le (by positivity) ?_
      nlinarith
    calc 1 / ((j : ℝ) * ((j : ℝ) + 1)) * (3 * (j : ℝ) ^ (5 / 6 : ℝ))
        ≤ 1 / ((j : ℝ) ^ 2) * (3 * (j : ℝ) ^ (5 / 6 : ℝ)) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = 3 * ((j : ℝ) ^ (7 / 6 : ℝ))⁻¹ := by
          rw [one_div, ← Real.rpow_natCast (j : ℝ) 2, ← Real.rpow_neg hj_pos.le,
              ← Real.rpow_neg hj_pos.le]
          have : (j : ℝ) ^ (-(2 : ℝ)) * (j : ℝ) ^ (5 / 6 : ℝ) = (j : ℝ) ^ (-(7 / 6 : ℝ)) := by
            rw [← Real.rpow_add hj_pos]; norm_num
          linarith

lemma summable_canonExt {U : ℕ → Finset ℕ} (hU : compatible U) (J : ℕ) (hJ : 1 ≤ J) :
    Summable (fun j : ℕ => w j * exc (canonExt U J) j) ∧
      ∑' j, w j * exc (canonExt U J) j =
        (∑ j ∈ Finset.Icc 1 J, w j * exc U j) + exc U J / ((J : ℝ) + 1) := by
  have htail_has : HasSum (fun k => w (J + 1 + k) * exc (canonExt U J) (J + 1 + k))
      (exc U J / ((J : ℝ) + 1)) := by
    have h1 := (sum_w_tail J hJ).mul_right (exc U J)
    have heq : 1 / ((J : ℝ) + 1) * exc U J = exc U J / ((J : ℝ) + 1) := by ring
    rw [heq] at h1
    refine h1.congr_fun fun k => ?_
    rw [canonExt_exc hU (by omega)]
  have hsum : Summable (fun j => w j * exc (canonExt U J) j) := by
    rw [← summable_nat_add_iff (J + 1)]
    simpa [add_comm] using htail_has.summable
  refine ⟨hsum, ?_⟩
  rw [← hsum.sum_add_tsum_nat_add (J + 1)]
  have hpref : ∑ j ∈ Finset.range (J + 1), w j * exc (canonExt U J) j =
      ∑ j ∈ Finset.Icc 1 J, w j * exc U j := by
    rw [Finset.sum_range_succ', show w 0 * exc (canonExt U J) 0 = 0 by simp [w], add_zero]
    refine Finset.sum_nbij (fun k => k + 1) ?_ ?_ ?_ ?_
    · intro k hk; rw [mem_range] at hk; exact mem_Icc.mpr ⟨by omega, by omega⟩
    · intro a _ b _ h; dsimp at h; omega
    · intro j hj
      simp only [Finset.mem_coe, mem_Icc] at hj
      exact ⟨j - 1, by simp only [Finset.mem_coe, mem_range]; omega, by dsimp; omega⟩
    · intro k hk; rw [mem_range] at hk; simp [exc, canonExt, show k + 1 ≤ J by omega]
  rw [hpref]
  congr 1
  simpa [add_comm] using htail_has.tsum_eq

/-- The compatible family `U_base j = canonExt (fun k => if k = 0 then ∅ else {1}) 1 j` has `exc = 0` for all `j ≥ 1`. -/
def U_base : ℕ → Finset ℕ :=
  canonExt (fun k => if k = 0 then ∅ else {1}) 1

lemma U_base_compatible : compatible U_base := by
  apply canonExt_compatible
  constructor
  · intro j; dsimp; split_ifs with h
    · exact empty_subset _
    · intro x hx; rw [mem_singleton.mp hx]; exact mem_Icc.mpr ⟨le_rfl, by omega⟩
  · intro i j m
    have hsub : (((if i = 0 then ∅ else ({1} : Finset ℕ)) ×ˢ
        (if j = 0 then ∅ else ({1} : Finset ℕ))).filter fun p => p.1 * p.2 = m) ⊆ {(1, 1)} := by
      intro p hp
      have hp' := mem_product.mp (mem_filter.mp hp).1
      split_ifs at hp' <;> simp_all
    exact (card_le_card hsub).trans (by simp)

lemma U_base_exc {j : ℕ} (hj : 1 ≤ j) : exc U_base j = 0 := by
  have hpi1 : Nat.primeCounting 1 = 0 := by decide
  by_cases hj1 : j = 1
  · subst hj1
    simp [exc, U_base, canonExt, hpi1]
  · rw [U_base, canonExt_exc _ (by omega)]
    · simp [exc, hpi1]
    · constructor
      · intro k; dsimp; split_ifs with h
        · exact empty_subset _
        · intro x hx; rw [mem_singleton.mp hx]; exact mem_Icc.mpr ⟨le_rfl, by omega⟩
      · intro a b m
        have hsub : (((if a = 0 then ∅ else ({1} : Finset ℕ)) ×ˢ
            (if b = 0 then ∅ else ({1} : Finset ℕ))).filter fun p => p.1 * p.2 = m) ⊆ {(1, 1)} := by
          intro p hp
          have hp' := mem_product.mp (mem_filter.mp hp).1
          split_ifs at hp' <;> simp_all
        exact (card_le_card hsub).trans (by simp)

/-- Attainment of `G n`: the set of achievable objective values is finite and nonempty. -/
lemma G_attained (n : ℕ) :
    ∃ U : ℕ → Finset ℕ, compatible U ∧
      G n = ∑ j ∈ Finset.Icc 1 n, N_j n j * (U j).card := by
  let S := {s : ℕ | ∃ U : ℕ → Finset ℕ, compatible U ∧
    s = ∑ j ∈ Finset.Icc 1 n, N_j n j * (U j).card}
  have hne : S.Nonempty := ⟨_, U_base, U_base_compatible, rfl⟩
  have hbdd : BddAbove S := by
    refine ⟨∑ j ∈ Finset.Icc 1 n, N_j n j * j, ?_⟩
    rintro s ⟨U, hU, rfl⟩
    refine Finset.sum_le_sum fun j _ => Nat.mul_le_mul_left _ ?_
    exact (card_le_card (hU.1 j)).trans (by simp)
  exact Nat.sSup_mem hne hbdd

lemma G_ge_of_compatible {n : ℕ} {U : ℕ → Finset ℕ} (hU : compatible U) :
    ∑ j ∈ Finset.Icc 1 n, N_j n j * (U j).card ≤ G n := by
  let S := {s : ℕ | ∃ U : ℕ → Finset ℕ, compatible U ∧
    s = ∑ j ∈ Finset.Icc 1 n, N_j n j * (U j).card}
  have hbdd : BddAbove S := by
    refine ⟨∑ j ∈ Finset.Icc 1 n, N_j n j * j, ?_⟩
    rintro s ⟨V, hV, rfl⟩
    refine Finset.sum_le_sum fun j _ => Nat.mul_le_mul_left _ ?_
    exact (card_le_card (hV.1 j)).trans (by simp)
  exact le_csSup hbdd ⟨U, hU, rfl⟩

/-- Main theorem of `H2`: conditional on PNT, `(G(n) - B(n)) / (n / log n) → Γ`. -/
theorem h2_main
    (hPNT : Tendsto (fun n : ℕ => (Nat.primeCounting n : ℝ) / ((n : ℝ) / Real.log (n : ℝ))) atTop (𝓝 1)) :
    ∃ Γ : ℝ, Tendsto (fun n : ℕ => ((G n : ℝ) - (B n : ℝ)) / ((n : ℝ) / Real.log (n : ℝ)))
      atTop (𝓝 Γ) := by
  let V : Set ℝ := {x : ℝ | ∃ U : ℕ → Finset ℕ, compatible U ∧
    Summable (fun j => w j * exc U j) ∧ x = ∑' j, w j * exc U j}
  have hV_ne : V.Nonempty := by
    refine ⟨0, U_base, U_base_compatible, ?_, ?_⟩
    · have h0 : (fun j => w j * exc U_base j) = fun _ => 0 := by
        funext j; by_cases hj : j = 0
        · simp [w, hj]
        · rw [U_base_exc (by omega), mul_zero]
      rw [h0]; exact summable_zero
    · have h0 : (fun j => w j * exc U_base j) = fun _ => 0 := by
        funext j; by_cases hj : j = 0
        · simp [w, hj]
        · rw [U_base_exc (by omega), mul_zero]
      rw [h0, tsum_zero]
  have hV_bdd : BddAbove V := by
    refine ⟨∑' j, w j * (3 * (j : ℝ) ^ (5 / 6 : ℝ)), ?_⟩
    rintro x ⟨U, hU, hsum, rfl⟩
    refine Summable.tsum_le_tsum (fun j => ?_) hsum summable_w_pos_bound
    by_cases hj : j = 0
    · simp [w, hj]
    · refine mul_le_mul_of_nonneg_left (sidon_card_bound (by omega) (hU.1 j) (hU.2 j j)) ?_
      simp only [w, hj, ↓reduceIte]; positivity
  let Γ : ℝ := sSup V
  refine ⟨Γ, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- Step 1 (Upper bound): pick J₁ large so (1 + π(J₁))/(J₁ + 1) < ε/4 and C_tail * J₁^(-1/6) < ε/4
  obtain ⟨C_tail, hCt_pos, htail⟩ := positive_tail_bound hPNT
  have hpi_over_J : Tendsto (fun J : ℕ => (1 + (Nat.primeCounting J : ℝ)) / ((J : ℝ) + 1)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun J : ℕ => (1 : ℝ) / ((J : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
    have h2 : Tendsto (fun J : ℕ => (Nat.primeCounting J : ℝ) / ((J : ℝ) + 1)) atTop (𝓝 0) := by
      have hlog_inv : Tendsto (fun J : ℕ => (1 : ℝ) / Real.log (J : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
      have hprod := hPNT.mul hlog_inv
      rw [mul_zero] at hprod
      refine squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_ hprod
      filter_upwards [eventually_ge_atTop 2] with J hJ
      have hJ0 : (0 : ℝ) < (J : ℝ) := by positivity
      have hlog0 : 0 < Real.log (J : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < J by omega))
      have heq : (Nat.primeCounting J : ℝ) / ((J : ℝ) / Real.log (J : ℝ)) * (1 / Real.log (J : ℝ)) =
          (Nat.primeCounting J : ℝ) / (J : ℝ) := by field_simp [hJ0.ne', hlog0.ne']
      rw [heq]
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hJ0 (by linarith)
    have hadd := h1.add h2
    rw [add_zero] at hadd
    exact hadd.congr fun J => (add_div _ _ _).symm
  have hJ_rpow : Tendsto (fun J : ℕ => C_tail * (J : ℝ) ^ (-(1 / 6 : ℝ))) atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 6)).comp tendsto_natCast_atTop_atTop
    simpa using h.const_mul C_tail
  have hJ1_ev : ∀ᶠ J : ℕ in atTop,
      1 ≤ J ∧ (1 + (Nat.primeCounting J : ℝ)) / ((J : ℝ) + 1) < ε / 4 ∧
        C_tail * (J : ℝ) ^ (-(1 / 6 : ℝ)) < ε / 4 :=
    (eventually_ge_atTop 1).and (((tendsto_order.mp hpi_over_J).2 (ε / 4) (by linarith)).and
      ((tendsto_order.mp hJ_rpow).2 (ε / 4) (by linarith)))
  obtain ⟨J₁, hJ₁_ge1, hJ₁_pi, hJ₁_tail⟩ := hJ1_ev.exists
  -- For fixed J₁, `|N_j n j / (n / log n) - w j| < δ₁` for all j ∈ Icc 1 J₁ eventually
  let M_pref : ℝ := ∑ j ∈ Finset.Icc 1 J₁, (2 * (j : ℝ) + 1)
  have hM_pos : 0 < M_pref := by
    have h1 : (1 : ℕ) ∈ Finset.Icc 1 J₁ := mem_Icc.mpr ⟨le_rfl, hJ₁_ge1⟩
    calc (0 : ℝ) < 2 * ((1 : ℕ) : ℝ) + 1 := by norm_num
      _ ≤ ∑ j ∈ Finset.Icc 1 J₁, (2 * (j : ℝ) + 1) :=
          Finset.single_le_sum (f := fun j : ℕ => 2 * (j : ℝ) + 1) (fun j _ => by positivity) h1
  have hpref_ev : ∀ᶠ n : ℕ in atTop,
      J₁ ≤ n ∧ 4 ≤ n ∧
        ∀ j ∈ Finset.Icc 1 J₁,
          |(N_j n j : ℝ) / ((n : ℝ) / Real.log (n : ℝ)) - w j| < ε / (4 * M_pref) := by
    refine (eventually_ge_atTop J₁).and ((eventually_ge_atTop 4).and ?_)
    rw [eventually_all_finset]
    intro j hj
    have hlim := N_j_limit hPNT (mem_Icc.mp hj).1
    rw [eventually_atTop]
    simpa [Real.dist_eq] using Metric.tendsto_atTop.mp hlim (ε / (4 * M_pref)) (by positivity)
  -- Step 2 (Lower bound): pick U* ∈ V with tsum > Γ - ε / 4
  have hex_U : ∃ U : ℕ → Finset ℕ, compatible U ∧
      Summable (fun j => w j * exc U j) ∧ Γ - ε / 4 < ∑' j, w j * exc U j := by
    have hlt : Γ - ε / 4 < sSup V := by linarith
    obtain ⟨x, hxV, hxgt⟩ := exists_lt_of_lt_csSup hV_ne hlt
    obtain ⟨U, hU, hsum, rfl⟩ := hxV
    exact ⟨U, hU, hsum, hxgt⟩
  obtain ⟨Ustar, hUstar, hUstar_sum, hUstar_gt⟩ := hex_U
  -- Pick J₂ large so partial sum up to J₂ is > Γ - ε/2 and |exc Ustar J₂| / (J₂ + 1) < ε/4
  have hpart_lim : Tendsto (fun J : ℕ => ∑ j ∈ Finset.Icc 1 J, w j * exc Ustar j)
      atTop (𝓝 (∑' j, w j * exc Ustar j)) := by
    have h1 := hUstar_sum.hasSum.tendsto_sum_nat
    have hshift : Tendsto (fun J : ℕ => ∑ j ∈ Finset.range (J + 1), w j * exc Ustar j)
        atTop (𝓝 (∑' j, w j * exc Ustar j)) :=
      h1.comp (tendsto_add_atTop_nat 1)
    refine hshift.congr fun J => ?_
    rw [Finset.sum_range_succ', show w 0 * exc Ustar 0 = 0 by simp [w], add_zero]
    refine Finset.sum_nbij (fun k => k + 1) ?_ ?_ ?_ ?_
    · intro k hk; rw [mem_range] at hk; exact mem_Icc.mpr ⟨by omega, by omega⟩
    · intro a _ b _ h; dsimp at h; omega
    · intro j hj
      simp only [Finset.mem_coe, mem_Icc] at hj
      exact ⟨j - 1, by simp only [Finset.mem_coe, mem_range]; omega, by dsimp; omega⟩
    · intro _ _; rfl
  have hexc_over_J : Tendsto (fun J : ℕ => |exc Ustar J| / ((J : ℝ) + 1)) atTop (𝓝 0) := by
    have hup : Tendsto (fun J : ℕ => (3 * (J : ℝ) ^ (5 / 6 : ℝ) + (1 + (Nat.primeCounting J : ℝ))) / ((J : ℝ) + 1))
        atTop (𝓝 0) := by
      have h56 : Tendsto (fun J : ℕ => 3 * (J : ℝ) ^ (5 / 6 : ℝ) / ((J : ℝ) + 1)) atTop (𝓝 0) := by
        refine squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_
          (by simpa using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 6)).comp tendsto_natCast_atTop_atTop).const_mul 3)
        filter_upwards [eventually_ge_atTop 1] with J hJ
        have hJ0 : (0 : ℝ) < (J : ℝ) := by positivity
        calc 3 * (J : ℝ) ^ (5 / 6 : ℝ) / ((J : ℝ) + 1)
            ≤ 3 * (J : ℝ) ^ (5 / 6 : ℝ) / (J : ℝ) :=
              div_le_div_of_nonneg_left (by positivity) hJ0 (by linarith)
          _ = 3 * (J : ℝ) ^ (-(1 / 6 : ℝ)) := by
              rw [mul_div_assoc]; congr 1
              rw [← Real.rpow_sub_one hJ0.ne']; norm_num
          _ = 3 * (J : ℝ) ^ (-6⁻¹ : ℝ) := by norm_num
      simpa [add_div] using h56.add hpi_over_J
    refine squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_ hup
    filter_upwards [eventually_ge_atTop 1] with J hJ
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    rw [abs_le]
    have hhi : exc Ustar J ≤ 3 * (J : ℝ) ^ (5 / 6 : ℝ) := sidon_card_bound hJ (hUstar.1 J) (hUstar.2 J J)
    have hlo : -(1 + (Nat.primeCounting J : ℝ)) ≤ exc Ustar J := by
      dsimp [exc]; linarith [Nat.cast_nonneg (α := ℝ) (Ustar J).card]
    constructor <;> linarith [Real.rpow_nonneg (Nat.cast_nonneg J) (5 / 6 : ℝ),
      Nat.cast_nonneg (α := ℝ) (Nat.primeCounting J)]
  have hJ2_ev : ∀ᶠ J : ℕ in atTop,
      1 ≤ J ∧ Γ - ε / 2 < ∑ j ∈ Finset.Icc 1 J, w j * exc Ustar j ∧
        |exc Ustar J| / ((J : ℝ) + 1) < ε / 4 :=
    (eventually_ge_atTop 1).and (((tendsto_order.mp hpart_lim).1 (Γ - ε / 2) (by linarith)).and
      ((tendsto_order.mp hexc_over_J).2 (ε / 4) (by linarith)))
  obtain ⟨J₂, hJ₂_ge1, hJ₂_sum, hJ₂_err⟩ := hJ2_ev.exists
  -- Limit of `canonExt Ustar J₂`
  let Uext := canonExt Ustar J₂
  have hUext_lim : Tendsto (fun n : ℕ =>
      (∑ j ∈ Finset.Icc 1 n, (N_j n j : ℝ) * exc Uext j) / ((n : ℝ) / Real.log (n : ℝ)))
      atTop (𝓝 ((∑ j ∈ Finset.Icc 1 J₂, w j * exc Ustar j) + exc Ustar J₂ / ((J₂ : ℝ) + 1))) := by
    have hpref : Tendsto (fun n : ℕ =>
        ∑ j ∈ Finset.Icc 1 J₂, ((N_j n j : ℝ) / ((n : ℝ) / Real.log (n : ℝ))) * exc Ustar j)
        atTop (𝓝 (∑ j ∈ Finset.Icc 1 J₂, w j * exc Ustar j)) :=
      tendsto_finsetSum _ fun j hj => (N_j_limit hPNT (mem_Icc.mp hj).1).mul_const _
    have htail_lim : Tendsto (fun n : ℕ =>
        (((∑ j ∈ Finset.Ioc J₂ n, N_j n j : ℕ) : ℝ) / ((n : ℝ) / Real.log (n : ℝ))) * exc Ustar J₂)
        atTop (𝓝 (1 / ((J₂ : ℝ) + 1) * exc Ustar J₂)) :=
      (tail_N_j_limit hPNT hJ₂_ge1).mul_const _
    have htot := hpref.add htail_lim
    have heq : 1 / ((J₂ : ℝ) + 1) * exc Ustar J₂ = exc Ustar J₂ / ((J₂ : ℝ) + 1) := by ring
    rw [heq] at htot
    refine htot.congr' ?_
    filter_upwards [eventually_ge_atTop J₂] with n hn
    have hsplit_Icc : Finset.Icc 1 n = Finset.Icc 1 J₂ ∪ Finset.Ioc J₂ n := by
      ext j; simp only [mem_Icc, mem_union, mem_Ioc]; omega
    have hdisj_Icc : Disjoint (Finset.Icc 1 J₂) (Finset.Ioc J₂ n) := by
      rw [Finset.disjoint_left]; intro j h1 h2; simp only [mem_Icc, mem_Ioc] at h1 h2; omega
    rw [hsplit_Icc, Finset.sum_union hdisj_Icc, add_div, Finset.sum_div]
    congr 1
    · refine Finset.sum_congr rfl fun j hj => ?_
      have hjJ₂ := (mem_Icc.mp hj).2
      rw [mul_div_right_comm]
      simp [Uext, exc, canonExt, hjJ₂]
    · have h2 : ∑ j ∈ Finset.Ioc J₂ n, (N_j n j : ℝ) * exc Uext j =
          ((∑ j ∈ Finset.Ioc J₂ n, N_j n j : ℕ) : ℝ) * exc Ustar J₂ := by
        rw [Nat.cast_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [canonExt_exc hUstar (mem_Ioc.mp hj).1]
      rw [h2, mul_div_right_comm]
  have hlo_ev : ∀ᶠ n : ℕ in atTop,
      Γ - ε < (∑ j ∈ Finset.Icc 1 n, (N_j n j : ℝ) * exc Uext j) / ((n : ℝ) / Real.log (n : ℝ)) := by
    have hgt : Γ - ε < (∑ j ∈ Finset.Icc 1 J₂, w j * exc Ustar j) + exc Ustar J₂ / ((J₂ : ℝ) + 1) := by
      have hneg : -(ε / 4) < exc Ustar J₂ / ((J₂ : ℝ) + 1) := by
        have h1 : |exc Ustar J₂ / ((J₂ : ℝ) + 1)| < ε / 4 := by
          rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (J₂ : ℝ) + 1)]
          exact hJ₂_err
        exact (abs_lt.mp h1).1
      linarith
    exact (tendsto_order.mp hUext_lim).1 (Γ - ε) hgt
  -- Combine upper and lower eventual bounds
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hpref_ev.and hlo_ev)
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨⟨hJ₁n, hn4, hpref_n⟩, hlo_n⟩ := hN n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hden : 0 < (n : ℝ) / Real.log (n : ℝ) := div_pos hn_pos hlog_pos
  rw [Real.dist_eq, abs_lt]
  constructor
  · -- Lower bound: Γ - ε < (G n - B n) / (n / log n)
    have hGB : (∑ j ∈ Finset.Icc 1 n, (N_j n j : ℝ) * exc Uext j) ≤ (G n : ℝ) - (B n : ℝ) := by
      have hGge : ((∑ j ∈ Finset.Icc 1 n, N_j n j * (Uext j).card : ℕ) : ℝ) ≤ (G n : ℝ) :=
        Nat.cast_le.mpr (G_ge_of_compatible (canonExt_compatible hUstar J₂))
      have hsum_eq : ∑ j ∈ Finset.Icc 1 n, (N_j n j : ℝ) * exc Uext j =
          ((∑ j ∈ Finset.Icc 1 n, N_j n j * (Uext j).card : ℕ) : ℝ) - (B n : ℝ) := by
        simp only [exc, B, Nat.cast_sum, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      linarith
    have hdiv_le := div_le_div_of_nonneg_right hGB hden.le
    linarith
  · -- Upper bound: (G n - B n) / (n / log n) < Γ + ε
    obtain ⟨U, hU, hGn⟩ := G_attained n
    have hsum_eq : ((G n : ℝ) - (B n : ℝ)) / ((n : ℝ) / Real.log (n : ℝ)) =
        (∑ j ∈ Finset.Icc 1 n, (N_j n j : ℝ) * exc U j) / ((n : ℝ) / Real.log (n : ℝ)) := by
      congr 1
      rw [hGn]
      simp only [exc, B, Nat.cast_sum, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hsum_eq]
    have hsplit_Icc : Finset.Icc 1 n = Finset.Icc 1 J₁ ∪ Finset.Ioc J₁ n := by
      ext j; simp only [mem_Icc, mem_union, mem_Ioc]; omega
    have hdisj_Icc : Disjoint (Finset.Icc 1 J₁) (Finset.Ioc J₁ n) := by
      rw [Finset.disjoint_left]; intro j h1 h2; simp only [mem_Icc, mem_Ioc] at h1 h2; omega
    rw [hsplit_Icc, Finset.sum_union hdisj_Icc, add_div]
    -- Prefix bound
    have hpref_diff :
        (∑ j ∈ Finset.Icc 1 J₁, (N_j n j : ℝ) * exc U j) / ((n : ℝ) / Real.log (n : ℝ)) -
          ∑ j ∈ Finset.Icc 1 J₁, w j * exc U j ≤ ε / 4 := by
      rw [Finset.sum_div, ← Finset.sum_sub_distrib]
      calc ∑ j ∈ Finset.Icc 1 J₁, ((N_j n j : ℝ) * exc U j / ((n : ℝ) / Real.log (n : ℝ)) - w j * exc U j)
          ≤ ∑ j ∈ Finset.Icc 1 J₁, |(N_j n j : ℝ) / ((n : ℝ) / Real.log (n : ℝ)) - w j| * |exc U j| := by
            refine Finset.sum_le_sum fun j _ => ?_
            have : (N_j n j : ℝ) * exc U j / ((n : ℝ) / Real.log (n : ℝ)) - w j * exc U j =
                ((N_j n j : ℝ) / ((n : ℝ) / Real.log (n : ℝ)) - w j) * exc U j := by ring
            rw [this, ← abs_mul]
            exact le_abs_self _
        _ ≤ ∑ j ∈ Finset.Icc 1 J₁, (ε / (4 * M_pref)) * (2 * (j : ℝ) + 1) := by
            refine Finset.sum_le_sum fun j hj => ?_
            have hexc_abs : |exc U j| ≤ 2 * (j : ℝ) + 1 := by
              have hUcard : ((U j).card : ℝ) ≤ (j : ℝ) := by
                exact_mod_cast (card_le_card (hU.1 j)).trans (by simp)
              have hpicard : (Nat.primeCounting j : ℝ) ≤ (j : ℝ) := by
                exact_mod_cast (by rw [primeCounting_eq_card_Icc]; exact (card_filter_le _ _).trans (by simp))
              rw [abs_le]; dsimp [exc]
              constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (U j).card, Nat.cast_nonneg (α := ℝ) (Nat.primeCounting j)]
            exact mul_le_mul (hpref_n j hj).le hexc_abs (abs_nonneg _) (by positivity)
        _ = (ε / (4 * M_pref)) * M_pref := by rw [← Finset.mul_sum]
        _ = ε / 4 := by field_simp [hM_pos.ne']
    -- Prefix ≤ Γ + (1 + π(J₁)) / (J₁ + 1) via canonExt U J₁
    have hpref_le_Γ : ∑ j ∈ Finset.Icc 1 J₁, w j * exc U j ≤
        Γ + (1 + (Nat.primeCounting J₁ : ℝ)) / ((J₁ : ℝ) + 1) := by
      obtain ⟨hsum_e, htsum_e⟩ := summable_canonExt hU J₁ hJ₁_ge1
      have hle_Γ : ∑' j, w j * exc (canonExt U J₁) j ≤ Γ :=
        le_csSup hV_bdd ⟨canonExt U J₁, canonExt_compatible hU J₁, hsum_e, rfl⟩
      rw [htsum_e] at hle_Γ
      have hexc_ge : -(1 + (Nat.primeCounting J₁ : ℝ)) ≤ exc U J₁ := by
        dsimp [exc]; linarith [Nat.cast_nonneg (α := ℝ) (U J₁).card]
      have hdiv_ge : -((1 + (Nat.primeCounting J₁ : ℝ)) / ((J₁ : ℝ) + 1)) ≤ exc U J₁ / ((J₁ : ℝ) + 1) := by
        rw [← neg_div]
        exact div_le_div_of_nonneg_right hexc_ge (by positivity)
      linarith
    -- Tail bound
    have htail_le : (∑ j ∈ Finset.Ioc J₁ n, (N_j n j : ℝ) * exc U j) / ((n : ℝ) / Real.log (n : ℝ)) ≤
        C_tail * (J₁ : ℝ) ^ (-(1 / 6 : ℝ)) := by
      have h1 : ∑ j ∈ Finset.Ioc J₁ n, (N_j n j : ℝ) * exc U j ≤
          ∑ j ∈ Finset.Ioc J₁ n, (N_j n j : ℝ) * max 0 (exc U j) :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (le_max_right _ _) (Nat.cast_nonneg _)
      exact (div_le_div_of_nonneg_right h1 hden.le).trans (htail J₁ hJ₁_ge1 n hn4 U hU)
    linarith

end Erdos796H2

theorem OMA.solution : OMA.R_erdos_796_R1.H2 :=
  Erdos796H2.h2_main
