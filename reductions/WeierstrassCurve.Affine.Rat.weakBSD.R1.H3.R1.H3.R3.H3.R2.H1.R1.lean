import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R3_H3_R2

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H3.R3.H3.R2.H1.R1 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H3.R3.H3.R2.H1
-- Credit: @ApolloLaboratory
-- uses note #668876

/-!
# Mordell-Weil/Sha 2-Power Stabilization, Selmer Parity, and Rank-Stratified Window Bound

For the upper-window half `R2.H1` of weak BSD over `ℚ`, we prove in `main`:
1. From weak Mordell-Weil finiteness `Finite (E(ℚ) / 2E(ℚ))` and a rational `2`-power torsion
   plateau `E(ℚ)[2^(b+1)] = E(ℚ)[2^b]` (`H1`), `0 < T` and `D = 2^r * T` where `2^r` is the index
   of `2^(b+1) E(ℚ)` inside `2^b E(ℚ)` (certified to be a power of `2` via `IsPGroup.iff_card`).
2. From `Finite Sha(E/ℚ)[2]` (`H1`), `torsion_growth` and `IsPGroup.iff_card` on the `2`-divisible
   socle `Sha[2] ∩ ⋂_j 2^j Sha` yield `c, m : ℕ` with `0 < s(n)` and `s(n+1) = 2^c * s(n)` for all
   `n ≥ m`, whence `s(n) ≤ s(m) * (2^c)^n` for all `n ≥ m`.
3. From non-vanishing of `L = ModularForm.L 2 f` (`E.LFunction 1 = 1`), `a = analyticOrderNatAt L 1`
   satisfies `(2 : ℝ)^(a * n) * ‖L(1 + 2^(-n))‖ → k > 0`.
4. Combining Dokchitser-Dokchitser `2`-Selmer parity `(r + c) % 2 = a % 2` (`H2`) with the one-rank
   allowance `r + c ≤ a + 1` split between `a ≤ 1` (`H3`, Kolyvagin / Gross-Zagier) and `2 ≤ a`
   (`H4`) upgrades the exponent inequality to `r + c ≤ a`, yielding `D^n * s(n) ≤ s(m) * 2^(a*n) * T^n`
   for `n ≥ m` and closing the eventual upper window with `U = s(m) * (k + 1)`.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R3_H3_R2_H1_R1

open Filter UpperHalfPlane ModularForm
open scoped Topology
open OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R3
  (positive_index plateau_balance torsion_growth)
open OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R3_H3_R2
  (cuspL_nonzero_of_first LFunction_apply_one)

theorem card_two_torsion_eq_pow (M : Type*) [AddCommGroup M] [Finite M]
    (h2 : ∀ x : M, (2 : ℕ) • x = 0) : ∃ k : ℕ, Nat.card M = 2 ^ k := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hpg : IsPGroup 2 (Multiplicative M) := fun g => ⟨1, by
    rw [pow_one]
    apply Multiplicative.toAdd.injective
    rw [toAdd_pow, toAdd_one]
    exact h2 (Multiplicative.toAdd g)⟩
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hpg
  rw [Nat.card_congr Multiplicative.toAdd] at hk
  exact ⟨k, hk⟩

theorem point_index_factorization (A : Type*) [AddCommGroup A]
    (hDfin : Finite (A ⧸ (nsmulAddMonoidHom (α := A) 2).range))
    {b : ℕ} (hplat : ∀ x : A, (2 ^ (b + 1) : ℕ) • x = 0 → (2 ^ b : ℕ) • x = 0) :
    let D := Nat.card (A ⧸ (nsmulAddMonoidHom (α := A) 2).range)
    let T := Nat.card (nsmulAddMonoidHom (α := A) 2).ker
    0 < T ∧ ∃ r : ℕ, D = 2 ^ r * T := by
  intro D T
  let R (k : ℕ) := (nsmulAddMonoidHom (α := A) (2 ^ k)).range
  let B := (R (b + 1)).comap (nsmulAddMonoidHom (α := A) (2 ^ b))
  have hDpos : 0 < D := @Nat.card_pos _ _ hDfin
  have hR1 : (nsmulAddMonoidHom (α := A) 2).range.index ≠ 0 := hDpos.ne'
  have hdb_pos : 0 < (R b).index := Nat.pos_of_ne_zero (positive_index A hR1 b)
  have hsub : (nsmulAddMonoidHom (α := A) 2).range ≤ B := by
    rintro _ ⟨y, rfl⟩
    exact ⟨y, by change (2 ^ (b + 1) : ℕ) • y = (2 ^ b : ℕ) • ((2 : ℕ) • y); rw [pow_succ, mul_smul]⟩
  have hBne : B.index ≠ 0 := ne_zero_of_dvd_ne_zero hR1 (AddSubgroup.index_dvd_of_le hsub)
  have hle := OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1.range_nsmul_pow_succ_le (A := A) 2 b
  have hstep : B.index * (R b).index = (R (b + 1)).index := by
    dsimp only [B]
    rw [AddSubgroup.index_comap]
    exact AddSubgroup.relIndex_mul_index hle
  have hbal : (R (b + 1)).index * T = (R b).index * D :=
    plateau_balance A 2 b b le_rfl hplat
  have hDT : B.index * T = D := by
    apply Nat.eq_of_mul_eq_mul_left hdb_pos
    calc (R b).index * (B.index * T) = (B.index * (R b).index) * T := by ring
      _ = (R (b + 1)).index * T := by rw [hstep]
      _ = (R b).index * D := hbal
  have hTpos : 0 < T := by
    apply Nat.pos_of_ne_zero
    intro hT0
    rw [hT0, Nat.mul_zero] at hDT
    exact hDpos.ne' hDT.symm
  have hQfin : Finite (A ⧸ B) := Nat.finite_of_card_ne_zero hBne
  have hQ2 : ∀ q : A ⧸ B, (2 : ℕ) • q = 0 := by
    intro q
    induction q using QuotientAddGroup.induction_on with
    | H x =>
      change QuotientAddGroup.mk ((2 : ℕ) • x) = 0
      rw [QuotientAddGroup.eq_zero_iff]
      exact hsub ⟨x, rfl⟩
  obtain ⟨r, hr⟩ := @card_two_torsion_eq_pow (A ⧸ B) _ hQfin hQ2
  exact ⟨hTpos, r, by rw [← hDT, ← hr]; rfl⟩

theorem sha_corank_growth (A : Type*) [AddCommGroup A]
    (hSfin : Finite {x : A // (2 : ℕ) • x = 0}) :
    let s (n : ℕ) := Nat.card {x : A // (2 ^ n : ℕ) • x = 0}
    ∃ c m : ℕ, ∀ n ≥ m, 0 < s n ∧ s (n + 1) = 2 ^ c * s n := by
  intro s
  obtain ⟨hpos, m, hm⟩ := torsion_growth A 2 hSfin
  let V := (nsmulAddMonoidHom (α := A) 2).ker ⊓
    ⨅ j : ℕ, (nsmulAddMonoidHom (α := A) (2 ^ j)).range
  have hKfin : Finite (nsmulAddMonoidHom (α := A) 2).ker := hSfin
  have hVfin : Finite V :=
    @Finite.of_injective _ _ hKfin _ (AddSubgroup.inclusion_injective inf_le_left)
  have hV2 : ∀ v : V, (2 : ℕ) • v = 0 := fun v => Subtype.ext v.2.1
  obtain ⟨c, hc⟩ := @card_two_torsion_eq_pow V _ hVfin hV2
  refine ⟨c, m, fun n hn => ⟨hpos n, ?_⟩⟩
  have hstep := hm n hn
  change s (n + 1) = Nat.card V * s n at hstep
  rw [hc] at hstep
  exact hstep

theorem dyadic_leading_value {L : ℂ → ℂ} (hdiff : Differentiable ℂ L) (hnonzero : L ≠ 0) :
    ∃ k : ℝ, 0 < k ∧ Tendsto (fun n : ℕ =>
      (2 : ℝ) ^ (analyticOrderNatAt L 1 * n) * ‖L (1 + (((1 / 2 : ℝ) ^ n : ℝ) : ℂ))‖)
      atTop (𝓝 k) := by
  have hfin : analyticOrderAt L 1 ≠ ⊤ := fun h =>
    hnonzero ((AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero 1 hdiff.analyticAt).mp h)
  obtain ⟨g, hg, hg0, hfac⟩ :=
    (hdiff.analyticAt 1).analyticOrderAt_eq_natCast.mp (Nat.cast_analyticOrderNatAt hfin).symm
  refine ⟨‖g 1‖, norm_pos_iff.mpr hg0, ?_⟩
  have ht : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hz : Tendsto (fun n : ℕ => 1 + (((1 / 2 : ℝ) ^ n : ℝ) : ℂ)) atTop (𝓝 1) := by
    simpa using (Complex.continuous_ofReal.tendsto 0 |>.comp ht).const_add (1 : ℂ)
  apply (hg.continuousAt.tendsto.comp hz).norm.congr'
  filter_upwards [hz.eventually hfac] with n hn
  change ‖g _‖ = _
  rw [hn]
  simp only [add_sub_cancel_left, smul_eq_mul, norm_mul, norm_pow, Complex.norm_real,
    Real.norm_eq_abs]
  rw [← mul_assoc, ← pow_mul, Nat.mul_comm n (analyticOrderNatAt L 1), ← mul_pow]
  norm_num

theorem parity_upgrade {r c a : ℕ} (hpar : (r + c) % 2 = a % 2) (hle : r + c ≤ a + 1) :
    r + c ≤ a := by omega

theorem le_one_or_two_le (a : ℕ) : a ≤ 1 ∨ 2 ≤ a := by omega

theorem tail_pow_bound {s : ℕ → ℕ} {D T r c m a : ℕ}
    (hD : D = 2 ^ r * T) (hrc : r + c ≤ a)
    (htail : ∀ n ≥ m, 0 < s n ∧ s (n + 1) = 2 ^ c * s n) :
    ∀ n ≥ m, D ^ n * s n ≤ s m * 2 ^ (a * n) * T ^ n := by
  have hclosed : ∀ j : ℕ, s (m + j) = s m * (2 ^ c) ^ j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.add_succ, (htail (m + j) (Nat.le_add_right m j)).2, ih, pow_succ]
      ring
  intro n hn
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
  have hsn : s (m + j) ≤ s m * (2 ^ c) ^ (m + j) := by
    rw [hclosed j]
    exact Nat.mul_le_mul_left (s m)
      (Nat.pow_le_pow_right (Nat.two_pow_pos c) (Nat.le_add_left j m))
  have hpow : (2 ^ (r + c)) ^ (m + j) ≤ 2 ^ (a * (m + j)) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide : 0 < 2) hrc) (m + j)
  calc D ^ (m + j) * s (m + j)
      ≤ D ^ (m + j) * (s m * (2 ^ c) ^ (m + j)) := Nat.mul_le_mul_left _ hsn
    _ = s m * ((2 ^ r * 2 ^ c) ^ (m + j) * T ^ (m + j)) := by rw [hD]; ring
    _ = s m * ((2 ^ (r + c)) ^ (m + j) * T ^ (m + j)) := by rw [← pow_add 2 r c]
    _ ≤ s m * (2 ^ (a * (m + j)) * T ^ (m + j)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hpow)
    _ = s m * 2 ^ (a * (m + j)) * T ^ (m + j) := by ring

theorem assemble_upper_window {D T r c m a : ℕ} {s : ℕ → ℕ} {v : ℕ → ℝ} {k : ℝ}
    (hD : D = 2 ^ r * T) (hrc : r + c ≤ a)
    (htail : ∀ n ≥ m, 0 < s n ∧ s (n + 1) = 2 ^ c * s n)
    (hv : Tendsto (fun n : ℕ => (2 : ℝ) ^ (a * n) * v n) atTop (𝓝 k))
    (hnonneg : ∀ n, 0 ≤ v n) :
    ∃ U : ℝ, ∀ᶠ n in atTop, ((D ^ n * s n : ℕ) : ℝ) * v n ≤ U * ((T ^ n : ℕ) : ℝ) := by
  refine ⟨(s m : ℝ) * (k + 1), ?_⟩
  have hhi := hv.eventually (eventually_lt_nhds (by linarith : k < k + 1))
  filter_upwards [eventually_ge_atTop m, hhi] with n hn hvn
  have hnat : ((D ^ n * s n : ℕ) : ℝ) ≤
      (s m : ℝ) * (2 : ℝ) ^ (a * n) * ((T ^ n : ℕ) : ℝ) := by
    exact_mod_cast tail_pow_bound hD hrc htail n hn
  calc ((D ^ n * s n : ℕ) : ℝ) * v n
      ≤ ((s m : ℝ) * (2 : ℝ) ^ (a * n) * ((T ^ n : ℕ) : ℝ)) * v n :=
        mul_le_mul_of_nonneg_right hnat (hnonneg n)
    _ = (s m : ℝ) * ((2 : ℝ) ^ (a * n) * v n) * ((T ^ n : ℕ) : ℝ) := by ring
    _ ≤ (s m : ℝ) * (k + 1) * ((T ^ n : ℕ) : ℝ) := by
        apply mul_le_mul_of_nonneg_right
        · exact mul_le_mul_of_nonneg_left hvn.le (Nat.cast_nonneg _)
        · exact Nat.cast_nonneg _

def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    Finite (E.Point ⧸ (nsmulAddMonoidHom (α := E.Point) 2).range) ∧
    Finite {x : E.tateShafarevich // (2 : ℕ) • x = 0} ∧
    ∃ b : ℕ, ∀ x : E.Point, (2 ^ (b + 1) : ℕ) • x = 0 → (2 ^ b : ℕ) • x = 0

def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2),
    (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
    let D := Nat.card (E.Point ⧸ (nsmulAddMonoidHom (α := E.Point) 2).range)
    let T := Nat.card (nsmulAddMonoidHom (α := E.Point) 2).ker
    let s (n : ℕ) := Nat.card {x : E.tateShafarevich // (2 ^ n : ℕ) • x = 0}
    let L := ModularForm.L (two_pos : (0 : ℤ) < 2) f
    ∀ r c m : ℕ, 0 < T → D = 2 ^ r * T →
    (∀ n ≥ m, 0 < s n ∧ s (n + 1) = 2 ^ c * s n) →
    (r + c) % 2 = analyticOrderNatAt L 1 % 2

def H3 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2),
    (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
    let D := Nat.card (E.Point ⧸ (nsmulAddMonoidHom (α := E.Point) 2).range)
    let T := Nat.card (nsmulAddMonoidHom (α := E.Point) 2).ker
    let s (n : ℕ) := Nat.card {x : E.tateShafarevich // (2 ^ n : ℕ) • x = 0}
    let L := ModularForm.L (two_pos : (0 : ℤ) < 2) f
    ∀ r c m : ℕ, 0 < T → D = 2 ^ r * T →
    (∀ n ≥ m, 0 < s n ∧ s (n + 1) = 2 ^ c * s n) →
    analyticOrderNatAt L 1 ≤ 1 →
    r + c ≤ analyticOrderNatAt L 1 + 1

def H4 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2),
    (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
    let D := Nat.card (E.Point ⧸ (nsmulAddMonoidHom (α := E.Point) 2).range)
    let T := Nat.card (nsmulAddMonoidHom (α := E.Point) 2).ker
    let s (n : ℕ) := Nat.card {x : E.tateShafarevich // (2 ^ n : ℕ) • x = 0}
    let L := ModularForm.L (two_pos : (0 : ℤ) < 2) f
    ∀ r c m : ℕ, 0 < T → D = 2 ^ r * T →
    (∀ n ≥ m, 0 < s n ∧ s (n + 1) = 2 ^ c * s n) →
    2 ≤ analyticOrderNatAt L 1 →
    r + c ≤ analyticOrderNatAt L 1 + 1

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R3_H3_R2.H1 := by
  intro h1 h2 h3 h4 E _ N _ f hf
  obtain ⟨hDfin, hSfin, b, hplat⟩ := h1 E
  obtain ⟨hTpos, r, hD⟩ := point_index_factorization E.Point hDfin hplat
  obtain ⟨c, m, htail⟩ := sha_corank_growth E.tateShafarevich hSfin
  let L := ModularForm.L (two_pos : (0 : ℤ) < 2) f
  have hdiff : Differentiable ℂ L := CuspForm.differentiable_L _ f
  have hnonzero : L ≠ 0 := by
    apply cuspL_nonzero_of_first N f
    rw [hf 1 (by decide), LFunction_apply_one]
    norm_num
  obtain ⟨k, _, hv⟩ := dyadic_leading_value hdiff hnonzero
  have hpar := h2 E N f hf r c m hTpos hD htail
  have hle1 : r + c ≤ analyticOrderNatAt (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 + 1 := by
    rcases le_one_or_two_le (analyticOrderNatAt (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1) with
      ha1 | ha2
    · exact h3 E N f hf r c m hTpos hD htail ha1
    · exact h4 E N f hf r c m hTpos hD htail ha2
  exact assemble_upper_window hD (parity_upgrade hpar hle1) htail hv (fun _ => norm_nonneg _)

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R3_H3_R2_H1_R1
