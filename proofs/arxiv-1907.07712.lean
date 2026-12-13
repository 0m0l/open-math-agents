import OMAStatements.S_arxiv_1907_07712

/-!
# Proof of `arxiv-1907.07712`: Nontrivial complex supersolvable line arrangements have a double point

Credits:
- Conjecture 11 of Krishna Hanumanthu and Brian Harbourne,
  *Real and complex supersolvable line arrangements in the projective plane* (arXiv:1907.07712, 2019).
- Proved over any field of characteristic zero by Takuro Abe,
  *Double points of free projective line arrangements* (arXiv:1911.10754, 2019),
  who established the stronger Anzis–Tohăneanu conjecture `t₂ ≥ s / 2`.

Proof outline (completely elementary polynomial algebra in `(ℂ[x])[z]`):
1. Fix a modular point `p` of `A` (`m := mult A p ≥ 2`, `k := (A \ A_p).card ≥ 2` since `A` is
   neither a pencil nor a near pencil) and a line `H ∈ A \ A_p`.
2. Using 3D cross products / Cramer's rule over `ℂ`, normalize coordinates so that `p = [0 : 0 : 1]`,
   `H = {z = 0}`, the `m` lines of `A_p` are `{x - c_j y = 0}` for distinct `c_j ∈ ℂ` with `c_0 = 0`,
   and the `k` lines of `A \ A_p` are `{z - (α_i x + β_i y) = 0}` with `(α_0, β_0) = (0, 0)`.
   Modularity of `p` says `g_{i₁} - g_{i₂} = (α_{i₁} - α_{i₂})(x - c_j)` for a unique `j` and nonzero
   `α_{i₁} - α_{i₂}`.
3. Dehomogenizing `y = 1` into `Poly2 := (ℂ[x])[z]`, construct by induction on `r ≤ k` a triple
   `(A, B, C)` of total degree `≤ m - 1` satisfying `x B - A = P(x) := ∏_j (x - c_j)` and
   `(C - α_i A - β_i B)(x, g_i(x)) = 0` for all `i < r`. At step `r`, shifting by `g_r` and `c_j`
   and counting roots of a univariate polynomial of degree `≤ n < μ_j` shows `(x - c_j)^{μ_j}` divides
   the error `E(x)` for each `j`, hence `D_r(x) = ∏_{i < r} (g_r - g_i)` divides `E(x)`, allowing us
   to adjust `C` by a multiple of `∏_{i < r} (z - g_i)` (or force `E = 0` when `r ≥ m`).
4. At `r = k`, `H = {z = 0}` forces `C = z C₀` with `TotalDegLe (m - 2) C₀`. Subtracting `C₀` times
   the Euler derivation yields `(A', B')` of total degree `≤ m - 1` with `x B' - A' = P(x)` and
   `(α_i A' + β_i B')(x, g_i(x)) = 0` for all `i`. Assuming `A` has no double points, every `q_j`
   on `H` meets some `g_i = α_i(x - c_j)` (`α_i ≠ 0`), forcing `v(c_j) = P'(c_j)` for `v := B'(x, 0)`.
   Since `deg v ≤ m - 1 = deg P'`, `v = P'`, whence `u := A'(x, 0) = x P' - P` has `x^m`-coefficient
   `m - 1 ≠ 0`, contradicting `deg u ≤ m - 1`.
-/

namespace Arxiv190707712Proof

open Classical
open Polynomial
open OMA.S_arxiv_1907_07712

/-! ### Part 1: Explicit 3D vector algebra and coordinate normalization -/

private abbrev V3 := Fin 3 → ℂ

private def dot (v w : V3) : ℂ :=
  ∑ i : Fin 3, v i * w i

private def cross (v w : V3) : V3 :=
  ![v 1 * w 2 - v 2 * w 1, v 2 * w 0 - v 0 * w 2, v 0 * w 1 - v 1 * w 0]

private lemma dot_comm (v w : V3) : dot v w = dot w v := by
  simp only [dot, Fin.sum_univ_three]
  ring

private lemma dot_add_left (u v w : V3) : dot (u + v) w = dot u w + dot v w := by
  simp only [dot, Fin.sum_univ_three, Pi.add_apply]
  ring

private lemma dot_add_right (u v w : V3) : dot u (v + w) = dot u v + dot u w := by
  simp only [dot, Fin.sum_univ_three, Pi.add_apply]
  ring

private lemma dot_sub_left (u v w : V3) : dot (u - v) w = dot u w - dot v w := by
  simp only [dot, Fin.sum_univ_three, Pi.sub_apply]
  ring

private lemma dot_smul_left (a : ℂ) (v w : V3) : dot (a • v) w = a * dot v w := by
  simp only [dot, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul]
  ring

private lemma dot_smul_right (a : ℂ) (v w : V3) : dot v (a • w) = a * dot v w := by
  simp only [dot, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul]
  ring

private lemma cross_add_left (u v w : V3) : cross (u + v) w = cross u w + cross v w := by
  ext i
  fin_cases i <;> simp [cross] <;> ring

private lemma cross_add_right (u v w : V3) : cross u (v + w) = cross u v + cross u w := by
  ext i
  fin_cases i <;> simp [cross] <;> ring

private lemma cross_smul_left (a : ℂ) (v w : V3) : cross (a • v) w = a • cross v w := by
  ext i
  fin_cases i <;> simp [cross] <;> ring

private lemma cross_smul_right (a : ℂ) (v w : V3) : cross v (a • w) = a • cross v w := by
  ext i
  fin_cases i <;> simp [cross] <;> ring

private lemma cross_self (v : V3) : cross v v = 0 := by
  ext i
  fin_cases i <;> simp [cross] <;> ring

private lemma cross_anticomm (v w : V3) : cross v w = -(cross w v) := by
  ext i
  fin_cases i <;> simp [cross] <;> ring

private lemma dot_cross_self_left (v w : V3) : dot v (cross v w) = 0 := by
  simp only [dot, cross, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

private lemma dot_cross_self_right (v w : V3) : dot w (cross v w) = 0 := by
  simp only [dot, cross, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

private lemma dot_cross_cycle1 (u v w : V3) : dot u (cross v w) = dot v (cross w u) := by
  simp only [dot, cross, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

private lemma dot_cross_cycle2 (u v w : V3) : dot u (cross v w) = dot w (cross u v) := by
  simp only [dot, cross, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

private lemma cross_cross_single (u p : V3) (a : Fin 3) (hup : dot u p = 0) :
    cross u (cross p (Pi.single a 1)) = u a • p := by
  simp only [dot, Fin.sum_univ_three] at hup
  fin_cases a <;> ext i <;> fin_cases i <;>
    simp [cross] <;>
    first | (ring; done) | linear_combination -hup

private lemma cramer_expand (u₀ u₁ u₂ v : V3) :
    dot u₀ (cross u₁ u₂) • v =
      dot v (cross u₁ u₂) • u₀ + dot v (cross u₂ u₀) • u₁ + dot v (cross u₀ u₁) • u₂ := by
  ext i
  fin_cases i <;> simp [dot, cross, Fin.sum_univ_three] <;> ring

private lemma onLine_iff_dot_eq_zero (ℓ q : P2) : OnLine ℓ q ↔ dot ℓ.rep q.rep = 0 :=
  Iff.rfl

private lemma onLine_left_mk (ℓ : P2) (w : V3) (hw : w ≠ 0) :
    OnLine ℓ (Projectivization.mk ℂ w hw) ↔ dot ℓ.rep w = 0 := by
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep ℂ w hw
  rw [onLine_iff_dot_eq_zero, ← ha, Units.smul_def, dot_smul_right, mul_eq_zero]
  exact or_iff_right a.ne_zero

private lemma projectivization_eq_of_smul_eq (ℓ₁ ℓ₂ : P2) {a₁ a₂ : ℂ} {v : V3}
    (_ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) (h₁ : ℓ₁.rep = a₁ • v) (h₂ : ℓ₂.rep = a₂ • v) :
    ℓ₁ = ℓ₂ := by
  rw [← Projectivization.mk_rep ℓ₁, ← Projectivization.mk_rep ℓ₂,
    Projectivization.mk_eq_mk_iff' ℂ]
  refine ⟨a₁ * a₂⁻¹, ?_⟩
  rw [h₁, h₂, smul_smul, mul_assoc, inv_mul_cancel₀ ha₂, mul_one]

/-- Extract normalized coordinates `(c, α, β)` from a nontrivial supersolvable arrangement
assuming for contradiction that it has no double points. -/
private lemma extract_coords (A : Finset P2) (_hAcard : 1 < A.card)
    (hnp : ¬ IsPencil A) (hnnp : ¬ IsNearPencil A) (hss : IsSupersolvable A)
    (hno2 : ∀ q, mult A q ≠ 2) :
    ∃ (m k : ℕ) (c : Fin m → ℂ) (α β : Fin k → ℂ),
      2 ≤ m ∧ 2 ≤ k ∧
      Function.Injective c ∧
      (∀ hm0 : 0 < m, c ⟨0, hm0⟩ = 0) ∧
      Function.Injective (fun i => (α i, β i)) ∧
      (∀ hk0 : 0 < k, α ⟨0, hk0⟩ = 0 ∧ β ⟨0, hk0⟩ = 0) ∧
      (∀ i₁ i₂ : Fin k, i₁ ≠ i₂ →
        ∃ j : Fin m, α i₁ - α i₂ ≠ 0 ∧ β i₁ - β i₂ = -(α i₁ - α i₂) * c j) ∧
      (∀ j : Fin m, ∃ i : Fin k, i.val ≠ 0 ∧ α i ≠ 0 ∧ β i = -α i * c j) := by
  obtain ⟨p, hp_cross, hp_mod⟩ := hss
  set Ap : Finset P2 := A.filter (fun ℓ => OnLine ℓ p) with hAp_def
  set B : Finset P2 := A \ Ap with hB_def
  have hAp_sub : Ap ⊆ A := Finset.filter_subset _ _
  have hm_ge : 2 ≤ Ap.card := hp_cross
  have hcard_split : B.card + Ap.card = A.card := Finset.card_sdiff_add_card_eq_card hAp_sub
  have hk_ge : 2 ≤ B.card := by
    by_contra hlt
    push Not at hlt
    interval_cases hBk : B.card
    · have hBempty : B = ∅ := Finset.card_eq_zero.mp hBk
      apply hnp
      refine ⟨p, fun ℓ hℓ => ?_⟩
      by_contra hnot
      have : ℓ ∈ B := Finset.mem_sdiff.mpr ⟨hℓ, by simp [hAp_def, hnot]⟩
      rw [hBempty] at this
      exact Finset.notMem_empty ℓ this
    · apply hnnp
      refine ⟨p, ?_⟩
      change Ap.card = A.card - 1
      omega
  obtain ⟨ℓ₀, hℓ₀⟩ := Finset.card_pos.mp (by omega : 0 < Ap.card)
  obtain ⟨H, hH⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
  have hℓ₀_on : OnLine ℓ₀ p := (Finset.mem_filter.mp hℓ₀).2
  have hH_mem : H ∈ A := (Finset.mem_sdiff.mp hH).1
  have hH_not : ¬ OnLine H p := by
    intro hon
    exact (Finset.mem_sdiff.mp hH).2 (Finset.mem_filter.mpr ⟨hH_mem, hon⟩)
  set u₀ : V3 := ℓ₀.rep
  set u₂ : V3 := H.rep
  have h0p : dot u₀ p.rep = 0 := hℓ₀_on
  have h2p : dot u₂ p.rep ≠ 0 := hH_not
  have hu₀_ne : u₀ ≠ 0 := ℓ₀.rep_nonzero
  obtain ⟨a, ha⟩ : ∃ a : Fin 3, u₀ a ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hu₀_ne (funext hall)
  set w : V3 := cross p.rep (Pi.single a 1)
  have hwp : dot w p.rep = 0 := by
    rw [dot_comm]
    exact dot_cross_self_left p.rep (Pi.single a 1)
  have hcross_u0w : cross u₀ w = u₀ a • p.rep := cross_cross_single u₀ p.rep a h0p
  have hd0 : dot u₀ (cross w u₂) ≠ 0 := by
    rw [dot_cross_cycle2, hcross_u0w, dot_smul_right]
    exact mul_ne_zero ha h2p
  set bad : Finset ℂ :=
    Ap.image (fun ℓ => -(dot ℓ.rep (cross w u₂)) / (dot ℓ.rep (cross u₀ u₂)))
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset bad
  set u₁ : V3 := w + t • u₀
  have h1p : dot u₁ p.rep = 0 := by
    rw [dot_add_left, dot_smul_left, hwp, h0p, mul_zero, add_zero]
  have hcross_u01 : cross u₀ u₁ = u₀ a • p.rep := by
    rw [cross_add_right, cross_smul_right, cross_self, smul_zero, add_zero, hcross_u0w]
  set d : ℂ := dot u₀ (cross u₁ u₂)
  have hd : d ≠ 0 := by
    change dot u₀ (cross u₁ u₂) ≠ 0
    rw [dot_cross_cycle2, hcross_u01, dot_smul_right]
    exact mul_ne_zero ha h2p
  set e₀ : V3 := d⁻¹ • cross u₁ u₂
  set e₁ : V3 := d⁻¹ • cross u₂ u₀
  set e₂ : V3 := d⁻¹ • cross u₀ u₁
  have h_u0_e0 : dot u₀ e₀ = 1 := by
    simp only [e₀, dot_smul_right]; exact inv_mul_cancel₀ hd
  have h_u1_e0 : dot u₁ e₀ = 0 := by
    simp only [e₀, dot_smul_right, dot_cross_self_left, mul_zero]
  have h_u2_e0 : dot u₂ e₀ = 0 := by
    simp only [e₀, dot_smul_right, dot_cross_self_right, mul_zero]
  have h_u0_e1 : dot u₀ e₁ = 0 := by
    simp only [e₁, dot_smul_right, dot_cross_self_right, mul_zero]
  have h_u1_e1 : dot u₁ e₁ = 1 := by
    simp only [e₁, dot_smul_right, ← dot_cross_cycle1]; exact inv_mul_cancel₀ hd
  have h_u2_e1 : dot u₂ e₁ = 0 := by
    simp only [e₁, dot_smul_right, dot_cross_self_left, mul_zero]
  have h_u0_e2 : dot u₀ e₂ = 0 := by
    simp only [e₂, dot_smul_right, dot_cross_self_left, mul_zero]
  have h_u1_e2 : dot u₁ e₂ = 0 := by
    simp only [e₂, dot_smul_right, dot_cross_self_right, mul_zero]
  have h_u2_e2 : dot u₂ e₂ = 1 := by
    simp only [e₂, dot_smul_right, ← dot_cross_cycle2]; exact inv_mul_cancel₀ hd
  have hexpand : ∀ v : V3, v = dot v e₀ • u₀ + dot v e₁ • u₁ + dot v e₂ • u₂ := by
    intro v
    have hcr := cramer_expand u₀ u₁ u₂ v
    have h1 := congrArg (fun x : V3 => d⁻¹ • x) hcr
    simp only [d, smul_smul, inv_mul_cancel₀ hd, one_smul, smul_add] at h1
    simpa only [e₀, e₁, e₂, dot_smul_right] using h1
  have he2_eq : e₂ = (d⁻¹ * u₀ a) • p.rep := by
    simp only [e₂, hcross_u01, smul_smul]
  have he2_iff : ∀ v : V3, dot v e₂ = 0 ↔ dot v p.rep = 0 := by
    intro v
    rw [he2_eq, dot_smul_right, mul_eq_zero]
    exact or_iff_right (mul_ne_zero (inv_ne_zero hd) ha)
  have hAp_e0_ne : ∀ ℓ ∈ Ap, dot ℓ.rep e₀ ≠ 0 := by
    intro ℓ hℓ hzero
    have hℓ_p : dot ℓ.rep p.rep = 0 := (Finset.mem_filter.mp hℓ).2
    have h1 : dot ℓ.rep (cross u₁ u₂) = 0 := by
      simp only [e₀, dot_smul_right, mul_eq_zero] at hzero
      exact hzero.resolve_left (inv_ne_zero hd)
    have h2 : dot ℓ.rep (cross w u₂) + t * dot ℓ.rep (cross u₀ u₂) = 0 := by
      simpa only [u₁, cross_add_left, cross_smul_left, dot_add_right, dot_smul_right] using h1
    by_cases hden : dot ℓ.rep (cross u₀ u₂) = 0
    · have hw0 : dot ℓ.rep (cross w u₂) = 0 := by
        rw [hden, mul_zero, add_zero] at h2
        exact h2
      have hu20 : dot ℓ.rep (cross u₂ u₀) = 0 := by
        rw [cross_anticomm u₂ u₀]
        have : dot ℓ.rep (-(cross u₀ u₂)) = -(dot ℓ.rep (cross u₀ u₂)) := by
          simp only [dot, Fin.sum_univ_three, Pi.neg_apply]; ring
        rw [this, hden, neg_zero]
      have hu0w : dot ℓ.rep (cross u₀ w) = 0 := by
        rw [hcross_u0w, dot_smul_right, hℓ_p, mul_zero]
      have hcr := cramer_expand u₀ w u₂ ℓ.rep
      rw [hw0, hu20, hu0w, zero_smul, zero_smul, zero_smul, add_zero, add_zero] at hcr
      have : ℓ.rep = 0 := (smul_eq_zero.mp hcr).resolve_left hd0
      exact ℓ.rep_nonzero this
    · have ht_eq : t = -(dot ℓ.rep (cross w u₂)) / (dot ℓ.rep (cross u₀ u₂)) := by
        rw [eq_div_iff hden]
        linear_combination h2
      apply ht
      rw [ht_eq]
      exact Finset.mem_image.mpr ⟨ℓ, hℓ, rfl⟩
  set m := Ap.card
  set k := B.card
  have hm0 : 0 < m := by omega
  have hk0 : 0 < k := by omega
  let eAp0 : Ap ≃ Fin m := Ap.equivFin
  let fAp : Fin m ≃ Ap := (eAp0.trans (Equiv.swap (eAp0 ⟨ℓ₀, hℓ₀⟩) ⟨0, hm0⟩)).symm
  have hfAp0 : (fAp ⟨0, hm0⟩).1 = ℓ₀ := by
    have : fAp ⟨0, hm0⟩ = ⟨ℓ₀, hℓ₀⟩ := by
      simp [fAp]
    exact congrArg Subtype.val this
  let eB0 : B ≃ Fin k := B.equivFin
  let fB : Fin k ≃ B := (eB0.trans (Equiv.swap (eB0 ⟨H, hH⟩) ⟨0, hk0⟩)).symm
  have hfB0 : (fB ⟨0, hk0⟩).1 = H := by
    have : fB ⟨0, hk0⟩ = ⟨H, hH⟩ := by
      simp [fB]
    exact congrArg Subtype.val this
  let c : Fin m → ℂ := fun j => -(dot (fAp j).1.rep e₁) / (dot (fAp j).1.rep e₀)
  let α : Fin k → ℂ := fun i => -(dot (fB i).1.rep e₀) / (dot (fB i).1.rep e₂)
  let β : Fin k → ℂ := fun i => -(dot (fB i).1.rep e₁) / (dot (fB i).1.rep e₂)
  have hAp_rep : ∀ j : Fin m,
      dot (fAp j).1.rep e₀ ≠ 0 ∧
      (fAp j).1.rep = dot (fAp j).1.rep e₀ • (u₀ - c j • u₁) := by
    intro j
    have hj_mem : (fAp j).1 ∈ Ap := (fAp j).2
    have hne : dot (fAp j).1.rep e₀ ≠ 0 := hAp_e0_ne _ hj_mem
    have he2z : dot (fAp j).1.rep e₂ = 0 := (he2_iff _).mpr (Finset.mem_filter.mp hj_mem).2
    refine ⟨hne, ?_⟩
    have hex := hexpand (fAp j).1.rep
    rw [he2z, zero_smul, add_zero] at hex
    conv_lhs => rw [hex]
    rw [smul_sub, smul_smul]
    have hmul : dot (fAp j).1.rep e₀ * c j = -dot (fAp j).1.rep e₁ := by
      simp only [c]; exact mul_div_cancel₀ _ hne
    rw [hmul, neg_smul, sub_neg_eq_add]
  have hB_rep : ∀ i : Fin k,
      dot (fB i).1.rep e₂ ≠ 0 ∧
      (fB i).1.rep = dot (fB i).1.rep e₂ • (u₂ - α i • u₀ - β i • u₁) := by
    intro i
    have hi_mem : (fB i).1 ∈ B := (fB i).2
    have hi_not : ¬ OnLine (fB i).1 p := by
      intro hon
      exact (Finset.mem_sdiff.mp hi_mem).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hi_mem).1, hon⟩)
    have hne : dot (fB i).1.rep e₂ ≠ 0 := by
      intro hz; exact hi_not ((he2_iff _).mp hz)
    refine ⟨hne, ?_⟩
    have hex := hexpand (fB i).1.rep
    conv_lhs => rw [hex]
    rw [smul_sub, smul_sub, smul_smul, smul_smul]
    have hα : dot (fB i).1.rep e₂ * α i = -dot (fB i).1.rep e₀ := by
      simp only [α]; exact mul_div_cancel₀ _ hne
    have hβ : dot (fB i).1.rep e₂ * β i = -dot (fB i).1.rep e₁ := by
      simp only [β]; exact mul_div_cancel₀ _ hne
    rw [hα, hβ, neg_smul, neg_smul]
    abel
  have hdot_combo : ∀ (x y z : ℂ),
      dot u₀ (x • e₀ + y • e₁ + z • e₂) = x ∧
      dot u₁ (x • e₀ + y • e₁ + z • e₂) = y ∧
      dot u₂ (x • e₀ + y • e₁ + z • e₂) = z := by
    intro x y z
    refine ⟨?_, ?_, ?_⟩
    · simp only [dot_add_right, dot_smul_right, h_u0_e0, h_u0_e1, h_u0_e2]; ring
    · simp only [dot_add_right, dot_smul_right, h_u1_e0, h_u1_e1, h_u1_e2]; ring
    · simp only [dot_add_right, dot_smul_right, h_u2_e0, h_u2_e1, h_u2_e2]; ring
  have hAp_on : ∀ (j : Fin m) (x y z : ℂ) (hv : x • e₀ + y • e₁ + z • e₂ ≠ 0),
      OnLine (fAp j).1 (Projectivization.mk ℂ (x • e₀ + y • e₁ + z • e₂) hv) ↔
        x - c j * y = 0 := by
    intro j x y z hv
    rw [onLine_left_mk]
    obtain ⟨hne, hrep⟩ := hAp_rep j
    rw [hrep, dot_smul_left, mul_eq_zero, or_iff_right hne, dot_sub_left, dot_smul_left]
    obtain ⟨h0, h1, _⟩ := hdot_combo x y z
    rw [h0, h1]
  have hB_on : ∀ (i : Fin k) (x y z : ℂ) (hv : x • e₀ + y • e₁ + z • e₂ ≠ 0),
      OnLine (fB i).1 (Projectivization.mk ℂ (x • e₀ + y • e₁ + z • e₂) hv) ↔
        z - α i * x - β i * y = 0 := by
    intro i x y z hv
    rw [onLine_left_mk]
    obtain ⟨hne, hrep⟩ := hB_rep i
    rw [hrep, dot_smul_left, mul_eq_zero, or_iff_right hne, dot_sub_left, dot_sub_left,
      dot_smul_left, dot_smul_left]
    obtain ⟨h0, h1, h2⟩ := hdot_combo x y z
    rw [h0, h1, h2]
  have hc_inj : Function.Injective c := by
    intro j₁ j₂ hceq
    obtain ⟨h1ne, h1rep⟩ := hAp_rep j₁
    obtain ⟨h2ne, h2rep⟩ := hAp_rep j₂
    rw [hceq] at h1rep
    have hline : (fAp j₁).1 = (fAp j₂).1 :=
      projectivization_eq_of_smul_eq _ _ h1ne h2ne h1rep h2rep
    exact fAp.injective (Subtype.ext hline)
  have hαβ_inj : Function.Injective (fun i => (α i, β i)) := by
    intro i₁ i₂ hpair
    have hαeq : α i₁ = α i₂ := congrArg Prod.fst hpair
    have hβeq : β i₁ = β i₂ := congrArg Prod.snd hpair
    obtain ⟨h1ne, h1rep⟩ := hB_rep i₁
    obtain ⟨h2ne, h2rep⟩ := hB_rep i₂
    rw [hαeq, hβeq] at h1rep
    have hline : (fB i₁).1 = (fB i₂).1 :=
      projectivization_eq_of_smul_eq _ _ h1ne h2ne h1rep h2rep
    exact fB.injective (Subtype.ext hline)
  refine ⟨m, k, c, α, β, hm_ge, hk_ge, hc_inj, ?_, hαβ_inj, ?_, ?_, ?_⟩
  · intro hm0'
    have h0eq : (⟨0, hm0'⟩ : Fin m) = ⟨0, hm0⟩ := rfl
    rw [h0eq]
    simp only [c, hfAp0]
    change -(dot u₀ e₁) / (dot u₀ e₀) = 0
    rw [h_u0_e1, neg_zero, zero_div]
  · intro hk0'
    have h0eq : (⟨0, hk0'⟩ : Fin k) = ⟨0, hk0⟩ := rfl
    rw [h0eq]
    simp only [α, β, hfB0]
    change -(dot u₂ e₀) / (dot u₂ e₂) = 0 ∧ -(dot u₂ e₁) / (dot u₂ e₂) = 0
    rw [h_u2_e0, h_u2_e1, neg_zero, zero_div]
    exact ⟨rfl, rfl⟩
  · intro i₁ i₂ hne
    set x₀ : ℂ := β i₁ - β i₂
    set y₀ : ℂ := α i₂ - α i₁
    set z₀ : ℂ := α i₂ * β i₁ - α i₁ * β i₂
    have hxy : x₀ ≠ 0 ∨ y₀ ≠ 0 := by
      by_contra hboth
      push Not at hboth
      have hαeq : α i₁ = α i₂ := by linear_combination -hboth.2
      have hβeq : β i₁ = β i₂ := by linear_combination hboth.1
      exact hne (hαβ_inj (Prod.ext hαeq hβeq))
    set v : V3 := x₀ • e₀ + y₀ • e₁ + z₀ • e₂
    have hv : v ≠ 0 := by
      intro hv0
      obtain ⟨h0, h1, _⟩ := hdot_combo x₀ y₀ z₀
      rcases hxy with hx | hy
      · apply hx; rw [← h0]; change dot u₀ v = 0; rw [hv0]; simp [dot]
      · apply hy; rw [← h1]; change dot u₁ v = 0; rw [hv0]; simp [dot]
    set q : P2 := Projectivization.mk ℂ v hv
    have hqp : q ≠ p := by
      intro hqeq
      obtain ⟨s, hs⟩ := Projectivization.exists_smul_eq_mk_rep ℂ v hv
      change s • v = q.rep at hs
      rw [hqeq] at hs
      obtain ⟨h0, h1, _⟩ := hdot_combo x₀ y₀ z₀
      rcases hxy with hx | hy
      · apply hx
        have hdot0 : dot u₀ (s • v) = 0 := by rw [hs]; exact h0p
        rw [Units.smul_def, dot_smul_right, mul_eq_zero] at hdot0
        rw [← h0]; exact hdot0.resolve_left s.ne_zero
      · apply hy
        have hdot1 : dot u₁ (s • v) = 0 := by rw [hs]; exact h1p
        rw [Units.smul_def, dot_smul_right, mul_eq_zero] at hdot1
        rw [← h1]; exact hdot1.resolve_left s.ne_zero
    have hq_i1 : OnLine (fB i₁).1 q := by
      rw [hB_on i₁ x₀ y₀ z₀ hv]; simp only [x₀, y₀, z₀]; ring
    have hq_i2 : OnLine (fB i₂).1 q := by
      rw [hB_on i₂ x₀ y₀ z₀ hv]; simp only [x₀, y₀, z₀]; ring
    have hq_cross : IsCrossing A q := by
      have hsub : ({(fB i₁).1, (fB i₂).1} : Finset P2) ⊆ A.filter (fun ℓ => OnLine ℓ q) := by
        intro ℓ hℓ
        simp only [Finset.mem_insert, Finset.mem_singleton] at hℓ
        rcases hℓ with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp (fB i₁).2).1, hq_i1⟩
        · exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp (fB i₂).2).1, hq_i2⟩
      have hne_l : (fB i₁).1 ≠ (fB i₂).1 := fun h => hne (fB.injective (Subtype.ext h))
      have hcard2 : ({(fB i₁).1, (fB i₂).1} : Finset P2).card = 2 := Finset.card_pair hne_l
      calc
        2 = ({(fB i₁).1, (fB i₂).1} : Finset P2).card := hcard2.symm
        _ ≤ (A.filter (fun ℓ => OnLine ℓ q)).card := Finset.card_le_card hsub
    obtain ⟨ℓ, hℓA, hℓp, hℓq⟩ := hp_mod q hq_cross hqp
    have hℓAp : ℓ ∈ Ap := Finset.mem_filter.mpr ⟨hℓA, hℓp⟩
    set j : Fin m := fAp.symm ⟨ℓ, hℓAp⟩
    have hj_eq : (fAp j).1 = ℓ := by
      have : fAp j = ⟨ℓ, hℓAp⟩ := fAp.apply_symm_apply ⟨ℓ, hℓAp⟩
      exact congrArg Subtype.val this
    have hqj : OnLine (fAp j).1 q := by rw [hj_eq]; exact hℓq
    have hrel : x₀ - c j * y₀ = 0 := (hAp_on j x₀ y₀ z₀ hv).mp hqj
    have hβ_rel : β i₁ - β i₂ = -(α i₁ - α i₂) * c j := by
      simp only [x₀, y₀] at hrel
      linear_combination hrel
    have hα_ne : α i₁ - α i₂ ≠ 0 := by
      intro hα0
      have hβ0 : β i₁ - β i₂ = 0 := by rw [hβ_rel, hα0, neg_zero, zero_mul]
      rcases hxy with hx | hy
      · exact hx hβ0
      · exact hy (by linear_combination -hα0)
    exact ⟨j, hα_ne, hβ_rel⟩
  · intro j
    set v : V3 := c j • e₀ + (1 : ℂ) • e₁ + (0 : ℂ) • e₂
    have hv : v ≠ 0 := by
      intro hv0
      obtain ⟨_, h1, _⟩ := hdot_combo (c j) 1 0
      have : dot u₁ v = 0 := by rw [hv0]; simp [dot]
      rw [h1] at this
      exact one_ne_zero this
    set q : P2 := Projectivization.mk ℂ v hv
    have hq_j : OnLine (fAp j).1 q := by
      rw [hAp_on j (c j) 1 0 hv]; ring
    have hq_0 : OnLine (fB ⟨0, hk0⟩).1 q := by
      rw [hB_on ⟨0, hk0⟩ (c j) 1 0 hv]
      have hα0 : α ⟨0, hk0⟩ = 0 := by
        simp only [α, hfB0]; change -(dot u₂ e₀) / (dot u₂ e₂) = 0
        rw [h_u2_e0, neg_zero, zero_div]
      have hβ0 : β ⟨0, hk0⟩ = 0 := by
        simp only [β, hfB0]; change -(dot u₂ e₁) / (dot u₂ e₂) = 0
        rw [h_u2_e1, neg_zero, zero_div]
      rw [hα0, hβ0]; ring
    have hne_j0 : (fAp j).1 ≠ (fB ⟨0, hk0⟩).1 := by
      intro heq
      have h1 : (fAp j).1 ∈ Ap := (fAp j).2
      have h2 : (fB ⟨0, hk0⟩).1 ∉ Ap := (Finset.mem_sdiff.mp (fB ⟨0, hk0⟩).2).2
      exact h2 (heq ▸ h1)
    have hsub : ({(fAp j).1, (fB ⟨0, hk0⟩).1} : Finset P2) ⊆ A.filter (fun ℓ => OnLine ℓ q) := by
      intro ℓ hℓ
      simp only [Finset.mem_insert, Finset.mem_singleton] at hℓ
      rcases hℓ with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨hAp_sub (fAp j).2, hq_j⟩
      · exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp (fB ⟨0, hk0⟩).2).1, hq_0⟩
    have hcard_ge2 : 2 ≤ mult A q := by
      calc
        2 = ({(fAp j).1, (fB ⟨0, hk0⟩).1} : Finset P2).card := (Finset.card_pair hne_j0).symm
        _ ≤ (A.filter (fun ℓ => OnLine ℓ q)).card := Finset.card_le_card hsub
    have hcard_ge3 : 3 ≤ mult A q := by
      have hne2 := hno2 q
      omega
    have hex_third : ∃ ℓ ∈ A.filter (fun ℓ => OnLine ℓ q),
        ℓ ≠ (fAp j).1 ∧ ℓ ≠ (fB ⟨0, hk0⟩).1 := by
      by_contra hnone
      push Not at hnone
      have hle : A.filter (fun ℓ => OnLine ℓ q) ⊆ {(fAp j).1, (fB ⟨0, hk0⟩).1} := by
        intro ℓ hℓ
        simp only [Finset.mem_insert, Finset.mem_singleton]
        by_cases h1 : ℓ = (fAp j).1
        · exact Or.inl h1
        · exact Or.inr (hnone ℓ hℓ h1)
      have hcard_le : mult A q ≤ 2 := by
        calc
          mult A q ≤ ({(fAp j).1, (fB ⟨0, hk0⟩).1} : Finset P2).card := Finset.card_le_card hle
          _ = 2 := Finset.card_pair hne_j0
      omega
    obtain ⟨ℓ, hℓf, hℓ_nej, hℓ_ne0⟩ := hex_third
    obtain ⟨hℓA, hℓq⟩ := Finset.mem_filter.mp hℓf
    have hℓ_notAp : ℓ ∉ Ap := by
      intro hℓAp
      set j' : Fin m := fAp.symm ⟨ℓ, hℓAp⟩
      have hj'_eq : (fAp j').1 = ℓ := by
        have : fAp j' = ⟨ℓ, hℓAp⟩ := fAp.apply_symm_apply ⟨ℓ, hℓAp⟩
        exact congrArg Subtype.val this
      have hqj' : OnLine (fAp j').1 q := by rw [hj'_eq]; exact hℓq
      have hce : c j - c j' * 1 = 0 := (hAp_on j' (c j) 1 0 hv).mp hqj'
      have hj_eq : j = j' := hc_inj (by linear_combination hce)
      apply hℓ_nej
      rw [← hj'_eq, ← hj_eq]
    have hℓB : ℓ ∈ B := Finset.mem_sdiff.mpr ⟨hℓA, hℓ_notAp⟩
    set i : Fin k := fB.symm ⟨ℓ, hℓB⟩
    have hi_eq : (fB i).1 = ℓ := by
      have : fB i = ⟨ℓ, hℓB⟩ := fB.apply_symm_apply ⟨ℓ, hℓB⟩
      exact congrArg Subtype.val this
    have hi_ne0 : i.val ≠ 0 := by
      intro hiz
      have : i = ⟨0, hk0⟩ := Fin.ext hiz
      apply hℓ_ne0
      rw [← hi_eq, this]
    have hqi : OnLine (fB i).1 q := by rw [hi_eq]; exact hℓq
    have hrel : (0 : ℂ) - α i * c j - β i * 1 = 0 := (hB_on i (c j) 1 0 hv).mp hqi
    have hβ_eq : β i = -α i * c j := by linear_combination -hrel
    have hα_ne : α i ≠ 0 := by
      intro hαz
      have hβz : β i = 0 := by rw [hβ_eq, hαz, neg_zero, zero_mul]
      have hα0 : α ⟨0, hk0⟩ = 0 := by
        simp only [α, hfB0]; change -(dot u₂ e₀) / (dot u₂ e₂) = 0
        rw [h_u2_e0, neg_zero, zero_div]
      have hβ0 : β ⟨0, hk0⟩ = 0 := by
        simp only [β, hfB0]; change -(dot u₂ e₁) / (dot u₂ e₂) = 0
        rw [h_u2_e1, neg_zero, zero_div]
      have : i = ⟨0, hk0⟩ := hαβ_inj (Prod.ext (hαz.trans hα0.symm) (hβz.trans hβ0.symm))
      exact hi_ne0 (congrArg Fin.val this)
    exact ⟨i, hi_ne0, hα_ne, hβ_eq⟩

/-! ### Part 2: Total degree bounds on `Poly2 := (ℂ[x])[z]` -/

private abbrev Poly2 := Polynomial (Polynomial ℂ)

private def TotalDegLe (d : ℕ) (F : Poly2) : Prop :=
  ∀ t s : ℕ, d < s + t → (F.coeff t).coeff s = 0

private lemma totalDegLe_zero (d : ℕ) : TotalDegLe d 0 := by
  intro t s _; simp

private lemma totalDegLe_mono {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) {F : Poly2}
    (hF : TotalDegLe d₁ F) : TotalDegLe d₂ F :=
  fun t s hlt => hF t s (lt_of_le_of_lt h hlt)

private lemma totalDegLe_add {d : ℕ} {F G : Poly2}
    (hF : TotalDegLe d F) (hG : TotalDegLe d G) : TotalDegLe d (F + G) := by
  intro t s hlt
  simp only [coeff_add, hF t s hlt, hG t s hlt, add_zero]

private lemma totalDegLe_sub {d : ℕ} {F G : Poly2}
    (hF : TotalDegLe d F) (hG : TotalDegLe d G) : TotalDegLe d (F - G) := by
  intro t s hlt
  simp only [coeff_sub, hF t s hlt, hG t s hlt, sub_zero]

private lemma totalDegLe_C {d : ℕ} {p : Polynomial ℂ} (hp : p.natDegree ≤ d) :
    TotalDegLe d (Polynomial.C p) := by
  intro t s hlt
  cases t with
  | zero =>
    simp only [coeff_C_zero]
    exact coeff_eq_zero_of_natDegree_lt (by omega)
  | succ t =>
    simp only [coeff_C_succ, coeff_zero]

private lemma totalDegLe_X : TotalDegLe 1 (Polynomial.X : Poly2) := by
  intro t s hlt
  rw [coeff_X]
  split_ifs with ht
  · subst ht
    cases s with
    | zero => omega
    | succ s => simp [coeff_one]
  · simp

private lemma totalDegLe_mul {d₁ d₂ : ℕ} {F G : Poly2}
    (hF : TotalDegLe d₁ F) (hG : TotalDegLe d₂ G) : TotalDegLe (d₁ + d₂) (F * G) := by
  intro t s hlt
  rw [coeff_mul, finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro x hx
  have hx' : x.1 + x.2 = t := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  rw [coeff_mul]
  apply Finset.sum_eq_zero
  intro y hy
  have hy' : y.1 + y.2 = s := Finset.HasAntidiagonal.mem_antidiagonal.mp hy
  by_cases h1 : d₁ < y.1 + x.1
  · rw [hF x.1 y.1 h1, zero_mul]
  · have h2 : d₂ < y.2 + x.2 := by omega
    rw [hG x.2 y.2 h2, mul_zero]

private lemma totalDegLe_prod {ι : Type*} (S : Finset ι) (f : ι → Poly2)
    (hf : ∀ i ∈ S, TotalDegLe 1 (f i)) : TotalDegLe S.card (∏ i ∈ S, f i) := by
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.card_empty, Finset.prod_empty, ← C_1]
    exact totalDegLe_C (d := 0) (p := (1 : Polynomial ℂ)) (by simp)
  | insert a s has ih =>
    rw [Finset.card_insert_of_notMem has, Finset.prod_insert has, add_comm]
    exact totalDegLe_mul (hf a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

private lemma totalDegLe_divX {d : ℕ} {F : Poly2} (hF : TotalDegLe (d + 1) F) :
    TotalDegLe d F.divX := by
  intro t s hlt
  rw [coeff_divX]
  exact hF (t + 1) s (by omega)

private lemma totalDegLe_coeff_zero {d : ℕ} {F : Poly2} (hF : TotalDegLe d F) :
    (F.coeff 0).natDegree ≤ d :=
  natDegree_le_iff_coeff_eq_zero.mpr fun s hs => hF 0 s (by omega)

private lemma totalDegLe_eval_linear {d : ℕ} {F : Poly2} (hF : TotalDegLe d F)
    {g : Polynomial ℂ} (hg : g.natDegree ≤ 1) : (F.eval g).natDegree ≤ d := by
  rw [eval_eq_sum_range]
  apply natDegree_sum_le_of_forall_le
  intro t _
  by_cases ht : d < t
  · have hFt : F.coeff t = 0 := by
      ext s
      exact hF t s (by omega)
    rw [hFt, zero_mul, natDegree_zero]
    exact Nat.zero_le d
  · have hdeg_t : (F.coeff t).natDegree ≤ d - t :=
      natDegree_le_iff_coeff_eq_zero.mpr fun s hs => hF t s (by omega)
    have hdeg_g : (g ^ t).natDegree ≤ t :=
      le_trans natDegree_pow_le (by simpa using Nat.mul_le_mul_left t hg)
    exact le_trans natDegree_mul_le (by omega)

private lemma natDegree_linear_le_one (a b : ℂ) :
    (Polynomial.C a * Polynomial.X + Polynomial.C b).natDegree ≤ 1 := by
  refine le_trans (natDegree_add_le _ _) (max_le ?_ ?_)
  · exact le_trans (natDegree_C_mul_le a Polynomial.X) (by simp)
  · simp

private lemma totalDegLe_linear_X_sub (a b : ℂ) :
    TotalDegLe 1 (Polynomial.X - Polynomial.C (Polynomial.C a * Polynomial.X + Polynomial.C b)) :=
  totalDegLe_sub totalDegLe_X (totalDegLe_C (natDegree_linear_le_one a b))

/-! ### Part 3: Multiplicity divisibility lemma and inductive construction of `(A, B, C)` -/

private lemma poly_eq_zero_of_roots_gt_deg {p : Polynomial ℂ} {S : Finset ℂ}
    (hdeg : p.natDegree < S.card) (hroots : ∀ a ∈ S, p.eval a = 0) : p = 0 := by
  by_contra hp
  have hsub : S ⊆ p.roots.toFinset := by
    intro a ha
    rw [Multiset.mem_toFinset, mem_roots hp]
    exact hroots a ha
  have hle : S.card ≤ p.natDegree := by
    calc
      S.card ≤ p.roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ p.roots.card := Multiset.toFinset_card_le p.roots
      _ ≤ p.natDegree := card_roots' p
  omega

private lemma X_sub_C_pow_dvd_of_shift_coeff_zero (c₀ : ℂ) (μ : ℕ) (E : Polynomial ℂ)
    (h : ∀ n < μ, (E.comp (Polynomial.X + Polynomial.C c₀)).coeff n = 0) :
    (Polynomial.X - Polynomial.C c₀) ^ μ ∣ E := by
  obtain ⟨q, hq⟩ := X_pow_dvd_iff.mpr h
  refine ⟨q.comp (Polynomial.X - Polynomial.C c₀), ?_⟩
  have hcomp := congrArg (fun p : Polynomial ℂ => p.comp (Polynomial.X - Polynomial.C c₀)) hq
  simp only [comp_assoc, add_comp, X_comp, C_comp, sub_add_cancel, comp_X, mul_comp,
    pow_comp] at hcomp
  exact hcomp

private lemma pow_dvd_error {k : ℕ} (c₀ : ℂ) (g_r : Polynomial ℂ)
    (F H : Poly2) (I : Finset (Fin k)) (lam : Fin k → ℂ)
    (hlam_inj : Set.InjOn lam I)
    (hvan : ∀ i ∈ I,
      (F + Polynomial.C (Polynomial.C (lam i) * (Polynomial.X - Polynomial.C c₀)) * H).eval
        (g_r - Polynomial.C (lam i) * (Polynomial.X - Polynomial.C c₀)) = 0) :
    (Polynomial.X - Polynomial.C c₀) ^ I.card ∣ F.eval g_r := by
  set F1 : Poly2 := F.comp (Polynomial.X + Polynomial.C g_r)
  set H1 : Poly2 := H.comp (Polynomial.X + Polynomial.C g_r)
  have hF1_zero : F1.coeff 0 = F.eval g_r := by
    rw [coeff_zero_eq_eval_zero]
    simp [F1, eval_comp]
  apply X_sub_C_pow_dvd_of_shift_coeff_zero c₀ I.card (F.eval g_r)
  intro n hn
  set sh : Polynomial ℂ →+* Polynomial ℂ := compRingHom (Polynomial.X + Polynomial.C c₀)
  have hsh_Xsub : sh (Polynomial.X - Polynomial.C c₀) = Polynomial.X := by
    change (Polynomial.X - Polynomial.C c₀).comp (Polynomial.X + Polynomial.C c₀) = Polynomial.X
    simp [sub_comp]
  have hsh_C : ∀ a : ℂ, sh (Polynomial.C a) = Polynomial.C a := fun a => by
    change (Polynomial.C a).comp (Polynomial.X + Polynomial.C c₀) = Polynomial.C a
    simp
  set M : ℕ := max (max F1.natDegree (H1.natDegree + 1)) n + 1
  have hF1_lt : F1.natDegree < M := by omega
  have hH1_lt : H1.natDegree < M := by omega
  let Q : Polynomial ℂ :=
    Polynomial.C ((sh (F1.coeff 0)).coeff n) +
      ∑ t ∈ Finset.range n,
        Polynomial.C
          ((sh (F1.coeff (t + 1))).coeff (n - (t + 1)) -
            (sh (H1.coeff t)).coeff (n - (t + 1))) *
          Polynomial.X ^ (t + 1)
  have hQ_deg : Q.natDegree ≤ n := by
    refine le_trans (natDegree_add_le _ _) (max_le ?_ ?_)
    · simp
    · apply natDegree_sum_le_of_forall_le
      intro t ht
      rw [Finset.mem_range] at ht
      refine le_trans (natDegree_C_mul_le _ _) ?_
      simp only [natDegree_X_pow]
      omega
  have hQ_eval : ∀ i ∈ I, Q.eval (-lam i) = 0 := by
    intro i hi
    set w : Polynomial ℂ := -(Polynomial.C (lam i) * (Polynomial.X - Polynomial.C c₀))
    have hgi : w + g_r = g_r - Polynomial.C (lam i) * (Polynomial.X - Polynomial.C c₀) := by
      simp only [w]; ring
    have hev : F1.eval w + Polynomial.C (lam i) * (Polynomial.X - Polynomial.C c₀) * H1.eval w = 0 := by
      have h0 := hvan i hi
      simp only [eval_add, eval_mul, eval_C] at h0
      have hF1w : F1.eval w = F.eval (g_r - Polynomial.C (lam i) * (Polynomial.X - Polynomial.C c₀)) := by
        simp [F1, eval_comp, hgi]
      have hH1w : H1.eval w = H.eval (g_r - Polynomial.C (lam i) * (Polynomial.X - Polynomial.C c₀)) := by
        simp [H1, eval_comp, hgi]
      rw [hF1w, hH1w]
      exact h0
    rw [eval_eq_sum_range' hF1_lt w, eval_eq_sum_range' hH1_lt w] at hev
    have hsh_ev := congrArg sh hev
    rw [map_zero, map_add, map_mul, map_mul, map_sum, map_sum, hsh_C, hsh_Xsub] at hsh_ev
    have hsh_w : sh w = Polynomial.C (-lam i) * Polynomial.X := by
      simp only [w, map_neg, map_mul, hsh_C, hsh_Xsub]
      ring
    have hterm1 : ∀ t, sh (F1.coeff t * w ^ t) =
        sh (F1.coeff t) * Polynomial.C ((-lam i) ^ t) * Polynomial.X ^ t := by
      intro t
      rw [map_mul, map_pow, hsh_w, mul_pow, ← C_pow, ← mul_assoc]
    have hterm2 :
        Polynomial.C (lam i) * Polynomial.X *
          (∑ t ∈ Finset.range M, sh (H1.coeff t * w ^ t)) =
        -(∑ t ∈ Finset.range M,
            sh (H1.coeff t) * Polynomial.C ((-lam i) ^ (t + 1)) * Polynomial.X ^ (t + 1)) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [map_mul, map_pow, hsh_w, mul_pow, ← C_pow]
      have hpow : Polynomial.C (lam i) * Polynomial.C ((-lam i) ^ t) =
          -Polynomial.C ((-lam i) ^ (t + 1)) := by
        rw [← C_mul, ← C_neg]
        congr 1
        ring
      calc
        Polynomial.C (lam i) * Polynomial.X *
            (sh (H1.coeff t) * (Polynomial.C ((-lam i) ^ t) * Polynomial.X ^ t))
            = sh (H1.coeff t) * (Polynomial.C (lam i) * Polynomial.C ((-lam i) ^ t)) *
                (Polynomial.X ^ t * Polynomial.X) := by ring
        _ = sh (H1.coeff t) * (-Polynomial.C ((-lam i) ^ (t + 1))) *
              Polynomial.X ^ (t + 1) := by rw [hpow]; ring
        _ = -(sh (H1.coeff t) * Polynomial.C ((-lam i) ^ (t + 1)) *
              Polynomial.X ^ (t + 1)) := by ring
    simp_rw [hterm1] at hsh_ev
    rw [hterm2, ← sub_eq_add_neg] at hsh_ev
    have hcoeff := congrArg (fun p : Polynomial ℂ => p.coeff n) hsh_ev
    rw [coeff_zero, coeff_sub, finsetSum_coeff, finsetSum_coeff] at hcoeff
    have hsum1 :
        (∑ t ∈ Finset.range M,
          (sh (F1.coeff t) * Polynomial.C ((-lam i) ^ t) * Polynomial.X ^ t).coeff n) =
        ∑ t ∈ Finset.range (n + 1), (sh (F1.coeff t)).coeff (n - t) * (-lam i) ^ t := by
      have hsub : Finset.range (n + 1) ⊆ Finset.range M := Finset.range_mono (by omega)
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun t ht => ?_
        rw [Finset.mem_range] at ht
        rw [coeff_mul_X_pow', if_pos (by omega), coeff_mul_C]
      · intro t _ ht_not
        rw [Finset.mem_range] at ht_not
        rw [coeff_mul_X_pow', if_neg (by omega)]
    have hsum2 :
        (∑ t ∈ Finset.range M,
          (sh (H1.coeff t) * Polynomial.C ((-lam i) ^ (t + 1)) * Polynomial.X ^ (t + 1)).coeff n) =
        ∑ t ∈ Finset.range n,
          (sh (H1.coeff t)).coeff (n - (t + 1)) * (-lam i) ^ (t + 1) := by
      have hsub : Finset.range n ⊆ Finset.range M := Finset.range_mono (by omega)
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun t ht => ?_
        rw [Finset.mem_range] at ht
        rw [coeff_mul_X_pow', if_pos (by omega), coeff_mul_C]
      · intro t _ ht_not
        rw [Finset.mem_range] at ht_not
        rw [coeff_mul_X_pow', if_neg (by omega)]
    rw [hsum1, hsum2, Finset.sum_range_succ'] at hcoeff
    simp only [Nat.sub_zero, pow_zero, mul_one] at hcoeff
    have hQval : Q.eval (-lam i) =
        (sh (F1.coeff 0)).coeff n +
          ∑ t ∈ Finset.range n,
            ((sh (F1.coeff (t + 1))).coeff (n - (t + 1)) -
              (sh (H1.coeff t)).coeff (n - (t + 1))) * (-lam i) ^ (t + 1) := by
      simp only [Q, eval_add, eval_C, eval_finsetSum, eval_mul, eval_pow, eval_X]
    rw [hQval]
    have hcomb :
        (sh (F1.coeff 0)).coeff n +
          ∑ t ∈ Finset.range n,
            ((sh (F1.coeff (t + 1))).coeff (n - (t + 1)) -
              (sh (H1.coeff t)).coeff (n - (t + 1))) * (-lam i) ^ (t + 1) =
        (∑ t ∈ Finset.range n,
            (sh (F1.coeff (t + 1))).coeff (n - (t + 1)) * (-lam i) ^ (t + 1)) +
          (sh (F1.coeff 0)).coeff n -
          (∑ t ∈ Finset.range n,
            (sh (H1.coeff t)).coeff (n - (t + 1)) * (-lam i) ^ (t + 1)) := by
      simp_rw [sub_mul]
      rw [Finset.sum_sub_distrib]
      ring
    rw [hcomb, hcoeff]
  set S : Finset ℂ := I.image (fun i => -lam i)
  have hS_card : S.card = I.card := by
    apply Finset.card_image_of_injOn
    intro i₁ hi₁ i₂ hi₂ heq
    exact hlam_inj hi₁ hi₂ (neg_inj.mp heq)
  have hQ_zero : Q = 0 := by
    apply poly_eq_zero_of_roots_gt_deg (S := S) (by omega)
    intro a ha
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
    exact hQ_eval i hi
  have hQ0 : Q.coeff 0 = (sh (F1.coeff 0)).coeff n := by
    simp only [Q, coeff_add, coeff_C_zero, finsetSum_coeff]
    have hsum0 :
        ∑ t ∈ Finset.range n,
          (Polynomial.C
            ((sh (F1.coeff (t + 1))).coeff (n - (t + 1)) -
              (sh (H1.coeff t)).coeff (n - (t + 1))) *
            Polynomial.X ^ (t + 1)).coeff 0 = 0 := by
      apply Finset.sum_eq_zero
      intro t _
      rw [coeff_mul_X_pow', if_neg (by omega)]
    rw [hsum0, add_zero]
  rw [← hF1_zero]
  change (sh (F1.coeff 0)).coeff n = 0
  rw [← hQ0, hQ_zero, coeff_zero]

private lemma exists_derivation (m k : ℕ) (hm : 2 ≤ m)
    (c : Fin m → ℂ) (hc_inj : Function.Injective c)
    (hc0 : ∀ hm0 : 0 < m, c ⟨0, hm0⟩ = 0)
    (α β : Fin k → ℂ) (hαβ_inj : Function.Injective (fun i => (α i, β i)))
    (h_mod : ∀ i₁ i₂ : Fin k, i₁ ≠ i₂ →
      ∃ j : Fin m, α i₁ - α i₂ ≠ 0 ∧ β i₁ - β i₂ = -(α i₁ - α i₂) * c j) :
    let P : Polynomial ℂ := ∏ j : Fin m, (Polynomial.X - Polynomial.C (c j))
    let g : Fin k → Polynomial ℂ := fun i => Polynomial.C (α i) * Polynomial.X + Polynomial.C (β i)
    ∀ r : ℕ, r ≤ k →
      ∃ A B C : Poly2,
        TotalDegLe (m - 1) A ∧
        TotalDegLe (m - 1) B ∧
        TotalDegLe (m - 1) C ∧
        Polynomial.C Polynomial.X * B - A = Polynomial.C P ∧
        ∀ i : Fin k, i.val < r →
          (C - Polynomial.C (Polynomial.C (α i)) * A -
            Polynomial.C (Polynomial.C (β i)) * B).eval (g i) = 0 := by
  intro P g r
  induction r with
  | zero =>
    intro _
    have hm0 : 0 < m := by omega
    let j0 : Fin m := ⟨0, hm0⟩
    let P0 : Polynomial ℂ := ∏ j ∈ Finset.univ.erase j0, (Polynomial.X - Polynomial.C (c j))
    have hP_split : Polynomial.X * P0 = P := by
      have hmul := Finset.mul_prod_erase Finset.univ
        (fun j : Fin m => Polynomial.X - Polynomial.C (c j)) (Finset.mem_univ j0)
      simpa [P0, P, j0, hc0 hm0] using hmul
    have hP0_deg : P0.natDegree ≤ m - 1 := by
      calc
        P0.natDegree ≤ ∑ j ∈ Finset.univ.erase j0, (Polynomial.X - Polynomial.C (c j)).natDegree :=
          natDegree_prod_le _ _
        _ = (Finset.univ.erase j0).card := by simp
        _ = m - 1 := by simp [Finset.card_erase_of_mem]
    refine ⟨0, Polynomial.C P0, 0, totalDegLe_zero _, totalDegLe_C hP0_deg,
      totalDegLe_zero _, ?_, ?_⟩
    · rw [sub_zero, ← map_mul, hP_split]
    · intro i hi; omega
  | succ r ih =>
    intro hr
    obtain ⟨A, B, C, hA, hB, hC, hdet, htan⟩ := ih (by omega)
    let ir : Fin k := ⟨r, hr⟩
    set F : Poly2 :=
      C - Polynomial.C (Polynomial.C (α ir)) * A - Polynomial.C (Polynomial.C (β ir)) * B
    set E : Polynomial ℂ := F.eval (g ir)
    have hF_deg : TotalDegLe (m - 1) F := by
      refine totalDegLe_sub (totalDegLe_sub hC ?_) ?_
      · simpa using totalDegLe_mul (totalDegLe_C (d := 0) (p := Polynomial.C (α ir)) (by simp)) hA
      · simpa using totalDegLe_mul (totalDegLe_C (d := 0) (p := Polynomial.C (β ir)) (by simp)) hB
    have hE_deg : E.natDegree ≤ m - 1 :=
      totalDegLe_eval_linear hF_deg (natDegree_linear_le_one (α ir) (β ir))
    set Sr : Finset (Fin k) := Finset.univ.filter (fun i => i.val < r)
    have hSr_card : Sr.card = r := by
      have hbij : Sr.card = (Finset.range r).card := by
        refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
        · intro i hi; exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
        · intro i₁ _ i₂ _ h; exact Fin.ext h
        · intro a ha
          rw [Finset.mem_range] at ha
          exact ⟨⟨a, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩, rfl⟩
      rw [hbij, Finset.card_range]
    have hmod_Sr : ∀ i ∈ Sr,
        ∃ j : Fin m, α ir - α i ≠ 0 ∧ β ir - β i = -(α ir - α i) * c j := by
      intro i hi
      have hne : ir ≠ i := by
        intro heq
        have : r < r := by
          have := (Finset.mem_filter.mp hi).2
          rw [← heq] at this
          exact this
        omega
      exact h_mod ir i hne
    let jOf : Fin k → Fin m := fun i =>
      if h : i ∈ Sr then Classical.choose (hmod_Sr i h) else ⟨0, by omega⟩
    have hjOf_spec : ∀ i ∈ Sr,
        α ir - α i ≠ 0 ∧ β ir - β i = -(α ir - α i) * c (jOf i) := by
      intro i hi
      simp only [jOf, dif_pos hi]
      exact Classical.choose_spec (hmod_Sr i hi)
    have hg_diff : ∀ i ∈ Sr,
        g ir - g i = Polynomial.C (α ir - α i) * (Polynomial.X - Polynomial.C (c (jOf i))) := by
      intro i hi
      obtain ⟨_, hβ⟩ := hjOf_spec i hi
      have h1 : g ir - g i = Polynomial.C (α ir - α i) * Polynomial.X + Polynomial.C (β ir - β i) := by
        simp only [g, map_sub]
        ring
      rw [h1, hβ]
      simp only [map_neg, map_mul]
      ring
    have hdvd_j : ∀ j : Fin m,
        (Polynomial.X - Polynomial.C (c j)) ^ (Sr.filter (fun i => jOf i = j)).card ∣ E := by
      intro j
      let Pj : Polynomial ℂ := ∏ j' ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (c j'))
      have hP_j : (Polynomial.X - Polynomial.C (c j)) * Pj = P :=
        Finset.mul_prod_erase Finset.univ
          (fun j' : Fin m => Polynomial.X - Polynomial.C (c j')) (Finset.mem_univ j)
      let H : Poly2 := B - Polynomial.C Pj
      have hH_eq : A - Polynomial.C (Polynomial.C (c j)) * B =
          Polynomial.C (Polynomial.X - Polynomial.C (c j)) * H := by
        have h1 : A = Polynomial.C Polynomial.X * B - Polynomial.C P := by
          linear_combination -hdet
        rw [h1, ← hP_j, map_mul]
        simp only [H, map_sub]
        ring
      apply pow_dvd_error (c j) (g ir) F H (Sr.filter (fun i => jOf i = j)) (fun i => α ir - α i)
      · intro i₁ hi₁ i₂ hi₂ hαeq
        obtain ⟨hi₁S, hj₁⟩ := Finset.mem_filter.mp hi₁
        obtain ⟨hi₂S, hj₂⟩ := Finset.mem_filter.mp hi₂
        have hα12 : α i₁ = α i₂ := by linear_combination -hαeq
        have hβ1 := (hjOf_spec i₁ hi₁S).2
        have hβ2 := (hjOf_spec i₂ hi₂S).2
        rw [hj₁] at hβ1
        rw [hj₂] at hβ2
        have hβ12 : β i₁ = β i₂ := by
          have : β ir - β i₁ = β ir - β i₂ := by rw [hβ1, hβ2, hα12]
          linear_combination -this
        exact hαβ_inj (Prod.ext hα12 hβ12)
      · intro i hi
        obtain ⟨hiS, hji⟩ := Finset.mem_filter.mp hi
        obtain ⟨_, hβ⟩ := hjOf_spec i hiS
        rw [hji] at hβ
        have hgi_eq :
            g ir - Polynomial.C (α ir - α i) * (Polynomial.X - Polynomial.C (c j)) = g i := by
          have := hg_diff i hiS
          rw [hji] at this
          linear_combination this
        rw [hgi_eq]
        have hFH :
            F + Polynomial.C (Polynomial.C (α ir - α i) * (Polynomial.X - Polynomial.C (c j))) * H =
              C - Polynomial.C (Polynomial.C (α i)) * A - Polynomial.C (Polynomial.C (β i)) * B := by
          rw [map_mul, mul_assoc, ← hH_eq]
          simp only [F]
          have hα_split : Polynomial.C (Polynomial.C (α ir - α i)) =
              Polynomial.C (Polynomial.C (α ir)) - Polynomial.C (Polynomial.C (α i)) := by
            simp only [map_sub]
          have hβ_split :
              Polynomial.C (Polynomial.C (β ir)) +
                Polynomial.C (Polynomial.C (α ir - α i)) * Polynomial.C (Polynomial.C (c j)) =
              Polynomial.C (Polynomial.C (β i)) := by
            rw [← map_mul, ← map_mul, ← map_add, ← map_add]
            congr 2
            linear_combination hβ
          calc
            C - Polynomial.C (Polynomial.C (α ir)) * A - Polynomial.C (Polynomial.C (β ir)) * B +
                Polynomial.C (Polynomial.C (α ir - α i)) * (A - Polynomial.C (Polynomial.C (c j)) * B)
                = C - (Polynomial.C (Polynomial.C (α ir)) -
                    Polynomial.C (Polynomial.C (α ir - α i))) * A -
                  (Polynomial.C (Polynomial.C (β ir)) +
                    Polynomial.C (Polynomial.C (α ir - α i)) * Polynomial.C (Polynomial.C (c j))) * B := by
                  ring
            _ = C - Polynomial.C (Polynomial.C (α i)) * A -
                  Polynomial.C (Polynomial.C (β i)) * B := by
                  rw [hβ_split, hα_split]; ring
        rw [hFH]
        exact htan i (Finset.mem_filter.mp hiS).2
    have hprod_dvd :
        (∏ j : Fin m,
          (Polynomial.X - Polynomial.C (c j)) ^ (Sr.filter (fun i => jOf i = j)).card) ∣ E := by
      refine Finset.prod_dvd_of_coprime ?_ (fun j _ => hdvd_j j)
      intro j₁ _ j₂ _ hne
      have hc_ne : c j₁ - c j₂ ≠ 0 := sub_ne_zero.mpr (fun h => hne (hc_inj h))
      exact (isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr hc_ne)).pow
    set D : Polynomial ℂ := ∏ i ∈ Sr, (g ir - g i)
    set L : ℂ := ∏ i ∈ Sr, (α ir - α i)
    have hL_ne : L ≠ 0 := by
      simp only [L]
      rw [Finset.prod_ne_zero_iff]
      intro i hi
      exact (hjOf_spec i hi).1
    have hD_eq : D = Polynomial.C L *
        ∏ j : Fin m, (Polynomial.X - Polynomial.C (c j)) ^ (Sr.filter (fun i => jOf i = j)).card := by
      calc
        D = ∏ i ∈ Sr, (Polynomial.C (α ir - α i) * (Polynomial.X - Polynomial.C (c (jOf i)))) :=
          Finset.prod_congr rfl fun i hi => hg_diff i hi
        _ = (∏ i ∈ Sr, Polynomial.C (α ir - α i)) *
              (∏ i ∈ Sr, (Polynomial.X - Polynomial.C (c (jOf i)))) := Finset.prod_mul_distrib
        _ = Polynomial.C L *
              ∏ j : Fin m, ∏ _i ∈ Sr.filter (fun i => jOf i = j),
                (Polynomial.X - Polynomial.C (c j)) := by
            rw [← map_prod, ← Finset.prod_fiberwise' Sr jOf (fun j => Polynomial.X - Polynomial.C (c j))]
        _ = Polynomial.C L *
              ∏ j : Fin m,
                (Polynomial.X - Polynomial.C (c j)) ^ (Sr.filter (fun i => jOf i = j)).card := by
            congr 1
            refine Finset.prod_congr rfl fun j _ => Finset.prod_const _
    have hD_dvd : D ∣ E := by
      obtain ⟨u, hu⟩ := hprod_dvd
      refine ⟨Polynomial.C L⁻¹ * u, ?_⟩
      rw [hD_eq]
      calc
        E = (∏ j : Fin m,
              (Polynomial.X - Polynomial.C (c j)) ^ (Sr.filter (fun i => jOf i = j)).card) * u := hu
        _ = Polynomial.C L *
              (∏ j : Fin m,
                (Polynomial.X - Polynomial.C (c j)) ^ (Sr.filter (fun i => jOf i = j)).card) *
              (Polynomial.C L⁻¹ * u) := by
            have hLL : Polynomial.C L * Polynomial.C L⁻¹ = (1 : Polynomial ℂ) := by
              rw [← C_mul, mul_inv_cancel₀ hL_ne, C_1]
            calc
              (∏ j : Fin m,
                  (Polynomial.X - Polynomial.C (c j)) ^ (Sr.filter (fun i => jOf i = j)).card) * u
                  = (Polynomial.C L * Polynomial.C L⁻¹) *
                      ((∏ j : Fin m,
                        (Polynomial.X - Polynomial.C (c j)) ^ (Sr.filter (fun i => jOf i = j)).card) * u) := by
                      rw [hLL, one_mul]
              _ = _ := by ring
    have hD_deg : D.natDegree = r := by
      have hne_each : ∀ i ∈ Sr, g ir - g i ≠ 0 := by
        intro i hi
        rw [hg_diff i hi]
        exact mul_ne_zero (C_ne_zero.mpr (hjOf_spec i hi).1) (X_sub_C_ne_zero _)
      simp only [D]
      rw [natDegree_prod _ _ hne_each]
      calc
        ∑ i ∈ Sr, (g ir - g i).natDegree
            = ∑ i ∈ Sr, 1 := by
              refine Finset.sum_congr rfl fun i hi => ?_
              rw [hg_diff i hi, natDegree_C_mul (hjOf_spec i hi).1, natDegree_X_sub_C]
        _ = Sr.card := by simp
        _ = r := hSr_card
    have hD_ne : D ≠ 0 := by
      simp only [D]
      rw [Finset.prod_ne_zero_iff]
      intro i hi
      rw [hg_diff i hi]
      exact mul_ne_zero (C_ne_zero.mpr (hjOf_spec i hi).1) (X_sub_C_ne_zero _)
    obtain ⟨q, hq⟩ := hD_dvd
    by_cases hqz : q = 0
    · have hE0 : E = 0 := by rw [hq, hqz, mul_zero]
      refine ⟨A, B, C, hA, hB, hC, hdet, ?_⟩
      intro i hi
      by_cases hlt : i.val < r
      · exact htan i hlt
      · have hieq : i = ir := Fin.ext (by change i.val = r; omega)
        rw [hieq]
        exact hE0
    · have hq_deg : q.natDegree + r ≤ m - 1 := by
        have hmul_deg : E.natDegree = r + q.natDegree := by
          rw [hq, natDegree_mul hD_ne hqz, hD_deg]
        omega
      let C' : Poly2 := C - Polynomial.C q * ∏ i ∈ Sr, (Polynomial.X - Polynomial.C (g i))
      have hC'_deg : TotalDegLe (m - 1) C' := by
        apply totalDegLe_sub hC
        have hprod_deg : TotalDegLe r (∏ i ∈ Sr, (Polynomial.X - Polynomial.C (g i))) := by
          rw [← hSr_card]
          exact totalDegLe_prod Sr _ (fun i _ => totalDegLe_linear_X_sub (α i) (β i))
        have hmul := totalDegLe_mul (totalDegLe_C (d := q.natDegree) le_rfl) hprod_deg
        exact totalDegLe_mono hq_deg hmul
      refine ⟨A, B, C', hA, hB, hC'_deg, hdet, ?_⟩
      intro i hi
      have hrew :
          C' - Polynomial.C (Polynomial.C (α i)) * A - Polynomial.C (Polynomial.C (β i)) * B =
            (C - Polynomial.C (Polynomial.C (α i)) * A - Polynomial.C (Polynomial.C (β i)) * B) -
              Polynomial.C q * ∏ i' ∈ Sr, (Polynomial.X - Polynomial.C (g i')) := by
        simp only [C']; ring
      rw [hrew, eval_sub, eval_mul, eval_C, eval_prod]
      by_cases hlt : i.val < r
      · have hiS : i ∈ Sr := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩
        have hprod0 :
            ∏ i' ∈ Sr, (Polynomial.X - Polynomial.C (g i')).eval (g i) = 0 := by
          apply Finset.prod_eq_zero hiS
          simp
        rw [htan i hlt, hprod0, mul_zero, sub_zero]
      · have hieq : i = ir := Fin.ext (by change i.val = r; omega)
        rw [hieq]
        have hprodD :
            ∏ i' ∈ Sr, (Polynomial.X - Polynomial.C (g i')).eval (g ir) = D := by
          refine Finset.prod_congr rfl fun i' _ => by simp
        rw [hprodD]
        change E - q * D = 0
        rw [hq]
        ring

/-! ### Part 4: Final contradiction on `H = {z = 0}` -/

private lemma eval_eval_of_eval_eq_zero (W : Poly2) (h : Polynomial ℂ) (c₀ : ℂ)
    (hh : h.eval c₀ = 0) : (W.eval h).eval c₀ = (W.coeff 0).eval c₀ := by
  conv_lhs => arg 2; rw [eval_eq_sum_range]
  rw [eval_finsetSum, Finset.sum_range_succ']
  simp only [pow_zero, mul_one]
  have hsum0 :
      ∑ t ∈ Finset.range W.natDegree, (W.coeff (t + 1) * h ^ (t + 1)).eval c₀ = 0 := by
    apply Finset.sum_eq_zero
    intro t _
    simp [eval_mul, eval_pow, hh]
  rw [hsum0, zero_add]

private lemma main_proof :
    ∀ A : Finset P2, 1 < A.card → ¬ IsPencil A → ¬ IsNearPencil A → IsSupersolvable A →
      ∃ p, mult A p = 2 := by
  intro A hAcard hnp hnnp hss
  by_contra hno2
  push Not at hno2
  obtain ⟨m, k, c, α, β, hm, hk, hc_inj, hc0, hαβ_inj, hαβ0, h_mod, h_nodbl⟩ :=
    extract_coords A hAcard hnp hnnp hss hno2
  have hm0 : 0 < m := by omega
  have hk0 : 0 < k := by omega
  set P : Polynomial ℂ := ∏ j : Fin m, (Polynomial.X - Polynomial.C (c j))
  let g : Fin k → Polynomial ℂ := fun i => Polynomial.C (α i) * Polynomial.X + Polynomial.C (β i)
  obtain ⟨A₀, B₀, C₀, hA₀, hB₀, hC₀, hdet, htan⟩ :=
    exists_derivation m k hm c hc_inj hc0 α β hαβ_inj h_mod k le_rfl
  have hC₀_zero : C₀.coeff 0 = 0 := by
    have h0 : (C₀ - Polynomial.C (Polynomial.C (α ⟨0, hk0⟩)) * A₀ -
        Polynomial.C (Polynomial.C (β ⟨0, hk0⟩)) * B₀).eval (g ⟨0, hk0⟩) = 0 :=
      htan ⟨0, hk0⟩ hk0
    obtain ⟨hαz, hβz⟩ := hαβ0 hk0
    have hg0 : g ⟨0, hk0⟩ = 0 := by simp [g, hαz, hβz]
    rw [hαz, hβz, hg0] at h0
    simpa [coeff_zero_eq_eval_zero] using h0
  set Q₀ : Poly2 := C₀.divX
  have hXQ₀ : Polynomial.X * Q₀ = C₀ := by
    have := X_mul_divX_add C₀
    rw [hC₀_zero, map_zero, add_zero] at this
    exact this
  have hQ₀_deg : TotalDegLe (m - 2) Q₀ := by
    have hm_eq : m - 2 + 1 = m - 1 := by omega
    exact totalDegLe_divX (hm_eq.symm ▸ hC₀)
  set A' : Poly2 := A₀ - Polynomial.C Polynomial.X * Q₀
  set B' : Poly2 := B₀ - Q₀
  have hA'_deg : TotalDegLe (m - 1) A' := by
    apply totalDegLe_sub hA₀
    have hmul := totalDegLe_mul (totalDegLe_C (d := 1) (p := Polynomial.X) (by simp)) hQ₀_deg
    exact totalDegLe_mono (by omega) hmul
  have hB'_deg : TotalDegLe (m - 1) B' :=
    totalDegLe_sub hB₀ (totalDegLe_mono (by omega) hQ₀_deg)
  have hdet' : Polynomial.C Polynomial.X * B' - A' = Polynomial.C P := by
    simp only [A', B']
    linear_combination hdet
  have htan' : ∀ i : Fin k,
      (Polynomial.C (Polynomial.C (α i)) * A' + Polynomial.C (Polynomial.C (β i)) * B').eval
        (g i) = 0 := by
    intro i
    have hid :
        -(Polynomial.C (Polynomial.C (α i)) * A' + Polynomial.C (Polynomial.C (β i)) * B') =
          (C₀ - Polynomial.C (Polynomial.C (α i)) * A₀ - Polynomial.C (Polynomial.C (β i)) * B₀) -
            (Polynomial.X - Polynomial.C (g i)) * Q₀ := by
      simp only [A', B', g, map_add, map_mul]
      rw [← hXQ₀]
      ring
    have hev := congrArg (fun W : Poly2 => W.eval (g i)) hid
    have hgi_eval : ((Polynomial.X - Polynomial.C (g i)) * Q₀).eval (g i) = 0 := by
      simp [eval_mul, eval_sub, eval_X, eval_C]
    rw [eval_neg, eval_sub, hgi_eval, sub_zero] at hev
    have htan_i : (C₀ - Polynomial.C (Polynomial.C (α i)) * A₀ -
        Polynomial.C (Polynomial.C (β i)) * B₀).eval (g i) = 0 := htan i i.isLt
    rw [htan_i] at hev
    exact neg_eq_zero.mp hev
  set u : Polynomial ℂ := A'.coeff 0
  set v : Polynomial ℂ := B'.coeff 0
  have hu_deg : u.natDegree ≤ m - 1 := totalDegLe_coeff_zero hA'_deg
  have hv_deg : v.natDegree ≤ m - 1 := totalDegLe_coeff_zero hB'_deg
  have huv : Polynomial.X * v - u = P := by
    have h0 := congrArg (fun W : Poly2 => W.coeff 0) hdet'
    simpa only [coeff_sub, coeff_C_mul, coeff_C_zero, u, v] using h0
  have hv_eq_deriv : ∀ j : Fin m, v.eval (c j) = P.derivative.eval (c j) := by
    intro j
    obtain ⟨i, _, hαi, hβi⟩ := h_nodbl j
    have hgi : g i = Polynomial.C (α i) * (Polynomial.X - Polynomial.C (c j)) := by
      simp only [g, hβi, map_neg, map_mul]
      ring
    have hlin :
        Polynomial.C (Polynomial.C (α i)) * A' + Polynomial.C (Polynomial.C (β i)) * B' =
          Polynomial.C (Polynomial.C (α i)) * (A' - Polynomial.C (Polynomial.C (c j)) * B') := by
      rw [hβi]
      simp only [map_neg, map_mul]
      ring
    have htan_i := htan' i
    rw [hlin, eval_mul, eval_C, mul_eq_zero] at htan_i
    have hAB0 : (A' - Polynomial.C (Polynomial.C (c j)) * B').eval (g i) = 0 :=
      htan_i.resolve_left (C_ne_zero.mpr hαi)
    let Pj : Polynomial ℂ := ∏ j' ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (c j'))
    have hP_j : (Polynomial.X - Polynomial.C (c j)) * Pj = P :=
      Finset.mul_prod_erase Finset.univ
        (fun j' : Fin m => Polynomial.X - Polynomial.C (c j')) (Finset.mem_univ j)
    have hfac : A' - Polynomial.C (Polynomial.C (c j)) * B' =
        Polynomial.C (Polynomial.X - Polynomial.C (c j)) * (B' - Polynomial.C Pj) := by
      have h1 : A' = Polynomial.C Polynomial.X * B' - Polynomial.C P := by
        linear_combination -hdet'
      rw [h1, ← hP_j, map_mul, map_sub]
      ring
    rw [hfac, eval_mul, eval_C, mul_eq_zero] at hAB0
    have hBPj0 : (B' - Polynomial.C Pj).eval (g i) = 0 :=
      hAB0.resolve_left (X_sub_C_ne_zero (c j))
    have hgi_root : (g i).eval (c j) = 0 := by
      rw [hgi]; simp
    have hev_c : ((B' - Polynomial.C Pj).coeff 0).eval (c j) = 0 := by
      rw [← eval_eval_of_eval_eq_zero (B' - Polynomial.C Pj) (g i) (c j) hgi_root, hBPj0, eval_zero]
    simp only [coeff_sub, coeff_C_zero, eval_sub] at hev_c
    have hP_deriv : P.derivative.eval (c j) = Pj.eval (c j) := by
      have hd := congrArg Polynomial.derivative hP_j
      rw [derivative_mul, derivative_X_sub_C, one_mul] at hd
      rw [← hd]
      simp
    rw [hP_deriv]
    exact sub_eq_zero.mp hev_c
  have hP_monic : P.Monic :=
    monic_prod_of_monic Finset.univ _ fun j _ => monic_X_sub_C (c j)
  have hP_deg : P.natDegree = m := by
    rw [natDegree_prod_of_monic _ _ (fun j _ => monic_X_sub_C (c j))]
    simp
  have hw_zero : v - P.derivative = 0 := by
    have hw_deg : (v - P.derivative).natDegree ≤ m - 1 := by
      refine le_trans (natDegree_sub_le _ _) (max_le hv_deg ?_)
      exact le_trans (natDegree_derivative_le P) (by rw [hP_deg])
    set Sc : Finset ℂ := Finset.univ.image c
    have hSc_card : Sc.card = m := by
      rw [Finset.card_image_of_injective _ hc_inj]
      simp
    apply poly_eq_zero_of_roots_gt_deg (S := Sc) (by omega)
    intro a ha
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ha
    rw [eval_sub, hv_eq_deriv j, sub_self]
  have hv_eq : v = P.derivative := sub_eq_zero.mp hw_zero
  have hu_eq : u = Polynomial.X * P.derivative - P := by
    rw [hv_eq] at huv
    linear_combination -huv
  have hu_m : u.coeff m = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have hm_succ : m - 1 + 1 = m := by omega
  have hrhs_m : (Polynomial.X * P.derivative - P).coeff m = (m : ℂ) - 1 := by
    rw [coeff_sub, ← hm_succ, coeff_X_mul, coeff_derivative, hm_succ]
    have hPm : P.coeff m = 1 := by
      rw [← hP_deg]
      exact hP_monic.coeff_natDegree
    have hcast_m : ((m - 1 : ℕ) : ℂ) + 1 = (m : ℂ) := by exact_mod_cast hm_succ
    rw [hPm, one_mul, hcast_m]
  have hcast : (m : ℂ) - 1 = 0 := by
    rw [← hrhs_m, ← hu_eq, hu_m]
  have hm1 : (m : ℂ) = 1 := sub_eq_zero.mp hcast
  have hm_eq_1 : m = 1 := by exact_mod_cast hm1
  omega

end Arxiv190707712Proof

theorem OMA.solution : type_of% @OMA.S_arxiv_1907_07712.main :=
  Arxiv190707712Proof.main_proof
