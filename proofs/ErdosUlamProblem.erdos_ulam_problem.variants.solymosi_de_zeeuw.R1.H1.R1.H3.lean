import OMAReductions.R_ErdosUlamProblem_erdos_ulam_problem_variants_solymosi_de_zeeuw_R1_H1_R1
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic

/-!
Proof of hypothesis H3 of reduction
`ErdosUlamProblem.erdos_ulam_problem.variants.solymosi_de_zeeuw.R1.H1.R1`.

For each smooth rational affine point `(t, y)` with `y ^ 2 = p.eval t` and `y ≠ 0`,
we explicitly construct the valuation subring `V_{t, y}` of `FractionRing A`
consisting of fractions `a / b` with `φ_{t, y} b ≠ 0`, prove it is a nontrivial
valuation subring containing `ℚ` with residue field isomorphic to `ℚ`, and show
that the map `t ↦ V_{t, y}` is injective.
-/

namespace OMA.UlamTransferH3

open Polynomial

private noncomputable abbrev PolyP (p : ℚ[X]) : Polynomial (ℚ[X]) :=
  (X : Polynomial (ℚ[X])) ^ 2 - C p

private lemma polyP_monic (p : ℚ[X]) : (PolyP p).Monic :=
  Polynomial.monic_X_pow_sub_C p (by decide : 2 ≠ 0)

private lemma polyP_natDegree (p : ℚ[X]) : (PolyP p).natDegree = 2 :=
  Polynomial.natDegree_X_pow_sub_C

private lemma root_sq (p : ℚ[X]) :
    (AdjoinRoot.root (PolyP p)) ^ 2 = AdjoinRoot.of (PolyP p) p := by
  have h := AdjoinRoot.eval₂_root (PolyP p)
  simp only [PolyP, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C,
    sub_eq_zero] at h
  exact h

private lemma of_ne_zero (p : ℚ[X]) {q : ℚ[X]} (hq : q ≠ 0) :
    AdjoinRoot.of (PolyP p) q ≠ 0 := by
  intro h0
  have hmk : AdjoinRoot.mk (PolyP p) (C q) = 0 := h0
  rw [AdjoinRoot.mk_eq_zero] at hmk
  have hle := Polynomial.natDegree_le_of_dvd hmk (Polynomial.C_ne_zero.mpr hq)
  rw [polyP_natDegree, Polynomial.natDegree_C] at hle
  omega

private lemma adjoin_repr (p : ℚ[X]) (a : AdjoinRoot (PolyP p)) :
    ∃ f g : ℚ[X], a = AdjoinRoot.of (PolyP p) f + AdjoinRoot.of (PolyP p) g * AdjoinRoot.root (PolyP p) := by
  refine AdjoinRoot.induction_on (f := PolyP p) a fun Q => ?_
  have hPm : (PolyP p).Monic := polyP_monic p
  let r := Q %ₘ PolyP p
  have hQ : Q = r + PolyP p * (Q /ₘ PolyP p) := (Polynomial.modByMonic_add_div Q (PolyP p)).symm
  have hmk : AdjoinRoot.mk (PolyP p) Q = AdjoinRoot.mk (PolyP p) r := by
    conv_lhs => rw [hQ]
    rw [map_add, map_mul, AdjoinRoot.mk_self, zero_mul, add_zero]
  have hdeg : r.degree < (PolyP p).degree := Polynomial.degree_modByMonic_lt Q hPm
  have hPdeg : (PolyP p).degree = ((2 : ℕ) : WithBot ℕ) := by
    rw [Polynomial.degree_eq_natDegree hPm.ne_zero, polyP_natDegree]
  have hr : r = C (r.coeff 0) + C (r.coeff 1) * X := by
    ext n
    match n with
    | 0 => simp
    | 1 => simp
    | n + 2 =>
      have hlt : r.degree < ((n + 2 : ℕ) : WithBot ℕ) := by
        rw [hPdeg] at hdeg
        exact lt_of_lt_of_le hdeg (by exact_mod_cast Nat.le_add_left 2 n)
      simp [Polynomial.coeff_eq_zero_of_degree_lt hlt]
  refine ⟨r.coeff 0, r.coeff 1, ?_⟩
  conv_lhs => rw [hmk, hr, map_add, map_mul]
  rfl

private lemma poly_factor_root (t : ℚ) : ∀ (n : ℕ) (h : ℚ[X]), h.natDegree ≤ n → h ≠ 0 →
    ∃ (k : ℕ) (r : ℚ[X]), h = (X - C t) ^ k * r ∧ r.eval t ≠ 0 := by
  intro n
  induction n with
  | zero =>
    intro h hdeg hh
    refine ⟨0, h, by simp, ?_⟩
    have hC : h = C (h.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero (Nat.le_zero.mp hdeg)
    rw [hC] at hh ⊢
    simpa using hh
  | succ n ih =>
    intro h hdeg hh
    by_cases hrt : h.eval t = 0
    · obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hrt
      have hq0 : q ≠ 0 := by
        rintro rfl
        exact hh (by simpa using hq)
      have hqdeg : q.natDegree ≤ n := by
        have h1 : h.natDegree = (X - C t).natDegree + q.natDegree := by
          rw [hq, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero t) hq0]
        rw [Polynomial.natDegree_X_sub_C] at h1
        omega
      obtain ⟨k, r, hr, hrt'⟩ := ih q hqdeg hq0
      refine ⟨k + 1, r, ?_, hrt'⟩
      rw [hq, hr, pow_succ', mul_assoc]
    · exact ⟨0, h, by simp, hrt⟩

private lemma poly_factor_common (t : ℚ) : ∀ (n : ℕ) (f g : ℚ[X]),
    f.natDegree + g.natDegree ≤ n → (f ≠ 0 ∨ g ≠ 0) →
    ∃ (m : ℕ) (f₀ g₀ : ℚ[X]), f = (X - C t) ^ m * f₀ ∧ g = (X - C t) ^ m * g₀ ∧
      (f₀.eval t ≠ 0 ∨ g₀.eval t ≠ 0) := by
  intro n
  induction n with
  | zero =>
    intro f g hdeg hne
    refine ⟨0, f, g, by simp, by simp, ?_⟩
    rcases hne with hf | hg
    · left
      have hfC : f = C (f.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero (by omega)
      rw [hfC] at hf ⊢
      simpa using hf
    · right
      have hgC : g = C (g.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero (by omega)
      rw [hgC] at hg ⊢
      simpa using hg
  | succ n ih =>
    intro f g hdeg hne
    by_cases hboth : f.eval t = 0 ∧ g.eval t = 0
    · obtain ⟨f₁, hf₁⟩ := Polynomial.dvd_iff_isRoot.mpr hboth.1
      obtain ⟨g₁, hg₁⟩ := Polynomial.dvd_iff_isRoot.mpr hboth.2
      have hne1 : f₁ ≠ 0 ∨ g₁ ≠ 0 := by
        rcases hne with hf | hg
        · left; rintro rfl; exact hf (by simpa using hf₁)
        · right; rintro rfl; exact hg (by simpa using hg₁)
      have hdeg1 : f₁.natDegree + g₁.natDegree ≤ n := by
        have hf_le : f₁.natDegree ≤ f.natDegree := by
          by_cases hf₁0 : f₁ = 0
          · simp [hf₁0]
          · rw [hf₁, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero t) hf₁0,
                Polynomial.natDegree_X_sub_C]
            omega
        have hg_le : g₁.natDegree ≤ g.natDegree := by
          by_cases hg₁0 : g₁ = 0
          · simp [hg₁0]
          · rw [hg₁, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero t) hg₁0,
                Polynomial.natDegree_X_sub_C]
            omega
        rcases hne1 with hf₁0 | hg₁0
        · have hlt : f₁.natDegree < f.natDegree := by
            rw [hf₁, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero t) hf₁0,
                Polynomial.natDegree_X_sub_C]
            omega
          omega
        · have hlt : g₁.natDegree < g.natDegree := by
            rw [hg₁, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero t) hg₁0,
                Polynomial.natDegree_X_sub_C]
            omega
          omega
      obtain ⟨m, f₀, g₀, hf₀, hg₀, hok⟩ := ih f₁ g₁ hdeg1 hne1
      refine ⟨m + 1, f₀, g₀, ?_, ?_, hok⟩
      · rw [hf₁, hf₀, pow_succ', mul_assoc]
      · rw [hg₁, hg₀, pow_succ', mul_assoc]
    · refine ⟨0, f, g, by simp, by simp, ?_⟩
      by_contra h
      push Not at h
      exact hboth h

private noncomputable def evalHom (p : ℚ[X]) (t y : ℚ) (hy : y ^ 2 = p.eval t) :
    AdjoinRoot (PolyP p) →+* ℚ :=
  AdjoinRoot.lift (Polynomial.evalRingHom t) y (by
    simp [PolyP, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, hy])

private lemma evalHom_of (p : ℚ[X]) (t y : ℚ) (hy : y ^ 2 = p.eval t) (f : ℚ[X]) :
    evalHom p t y hy (AdjoinRoot.of (PolyP p) f) = f.eval t := by
  simp [evalHom]

private lemma evalHom_root (p : ℚ[X]) (t y : ℚ) (hy : y ^ 2 = p.eval t) :
    evalHom p t y hy (AdjoinRoot.root (PolyP p)) = y := by
  simp [evalHom]

private lemma map_ne_zero_of_ne_zero {A : Type*} [CommRing A] [IsDomain A] {a : A} (ha : a ≠ 0) :
    algebraMap A (FractionRing A) a ≠ 0 := by
  intro h
  rw [← map_zero (algebraMap A (FractionRing A))] at h
  exact ha (IsFractionRing.injective A (FractionRing A) h)

private lemma map_ne_zero_of_eval {p : ℚ[X]} (dom : IsDomain (AdjoinRoot (PolyP p)))
    {t y : ℚ} {hy : y ^ 2 = p.eval t} {u : AdjoinRoot (PolyP p)}
    (hu : evalHom p t y hy u ≠ 0) :
    let _ := dom
    algebraMap (AdjoinRoot (PolyP p)) (FractionRing (AdjoinRoot (PolyP p))) u ≠ 0 := by
  let _ := dom
  apply map_ne_zero_of_ne_zero
  intro h0
  exact hu (by rw [h0, map_zero])

private lemma factor_elem (p : ℚ[X]) (dom : IsDomain (AdjoinRoot (PolyP p)))
    (t y : ℚ) (hy : y ^ 2 = p.eval t) (hy0 : y ≠ 0)
    (a : AdjoinRoot (PolyP p)) (ha : a ≠ 0) :
    ∃ (k : ℕ) (c d : AdjoinRoot (PolyP p)),
      evalHom p t y hy c ≠ 0 ∧ evalHom p t y hy d ≠ 0 ∧
      d * a = (AdjoinRoot.of (PolyP p) (X - C t)) ^ k * c := by
  let _ := dom
  obtain ⟨f, g, rfl⟩ := adjoin_repr p a
  have hfg : f ≠ 0 ∨ g ≠ 0 := by
    by_contra h
    push Not at h
    exact ha (by simp [h.1, h.2])
  obtain ⟨m, f₀, g₀, hf, hg, hnz⟩ := poly_factor_common t (f.natDegree + g.natDegree) f g le_rfl hfg
  let π := AdjoinRoot.of (PolyP p) (X - C t)
  let a₀ := AdjoinRoot.of (PolyP p) f₀ + AdjoinRoot.of (PolyP p) g₀ * AdjoinRoot.root (PolyP p)
  have ha_eq : AdjoinRoot.of (PolyP p) f + AdjoinRoot.of (PolyP p) g * AdjoinRoot.root (PolyP p) =
      π ^ m * a₀ := by
    rw [hf, hg]
    simp only [map_mul, map_pow, π, a₀]
    ring
  have ha₀ : a₀ ≠ 0 := by
    intro h0
    exact ha (by rw [ha_eq, h0, mul_zero])
  by_cases hφ : evalHom p t y hy a₀ ≠ 0
  · refine ⟨m, a₀, 1, hφ, by simp, ?_⟩
    rw [one_mul, ha_eq]
  · push Not at hφ
    have hsum : f₀.eval t + g₀.eval t * y = 0 := by
      simpa [a₀, evalHom_of, evalHom_root] using hφ
    have hg₀t : g₀.eval t ≠ 0 := by
      intro hg0
      have hf0 : f₀.eval t = 0 := by
        rw [hg0, zero_mul, add_zero] at hsum
        exact hsum
      rcases hnz with h | h
      · exact h hf0
      · exact h hg0
    let d := AdjoinRoot.of (PolyP p) f₀ - AdjoinRoot.of (PolyP p) g₀ * AdjoinRoot.root (PolyP p)
    have hdφ : evalHom p t y hy d ≠ 0 := by
      have hd_val : evalHom p t y hy d = f₀.eval t - g₀.eval t * y := by
        simp [d, evalHom_of, evalHom_root]
      rw [hd_val]
      have h2 : f₀.eval t - g₀.eval t * y = -(2 * g₀.eval t * y) := by linarith
      rw [h2]
      exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (by norm_num) hg₀t) hy0)
    have hd0 : d ≠ 0 := by
      intro h0
      exact hdφ (by simp [h0])
    have hprod : d * a₀ = AdjoinRoot.of (PolyP p) (f₀ ^ 2 - g₀ ^ 2 * p) := by
      have hsq := root_sq p
      simp only [d, a₀, map_sub, map_mul, map_pow]
      linear_combination -(AdjoinRoot.of (PolyP p) g₀) ^ 2 * hsq
    have hnorm0 : f₀ ^ 2 - g₀ ^ 2 * p ≠ 0 := by
      intro h0
      have hda : d * a₀ = 0 := by rw [hprod, h0, map_zero]
      exact mul_ne_zero hd0 ha₀ hda
    obtain ⟨k', r, hr, hrt⟩ := poly_factor_root t (f₀ ^ 2 - g₀ ^ 2 * p).natDegree
      (f₀ ^ 2 - g₀ ^ 2 * p) le_rfl hnorm0
    refine ⟨m + k', AdjoinRoot.of (PolyP p) r, d, ?_, hdφ, ?_⟩
    · simpa [evalHom_of] using hrt
    · rw [ha_eq, mul_left_comm, hprod, hr, map_mul, map_pow, pow_add, mul_assoc]

private noncomputable def affineValSubring (p : ℚ[X]) (dom : IsDomain (AdjoinRoot (PolyP p)))
    (t y : ℚ) (hy : y ^ 2 = p.eval t) (hy0 : y ≠ 0) :
    letI := dom
    ValuationSubring (FractionRing (AdjoinRoot (PolyP p))) := by
  letI := dom
  let A := AdjoinRoot (PolyP p)
  let K := FractionRing A
  let S : Subring K :=
    { carrier := { z : K | ∃ a b : A, evalHom p t y hy b ≠ 0 ∧ z = algebraMap A K a / algebraMap A K b }
      mul_mem' := by
        rintro _ _ ⟨a₁, b₁, hb₁, rfl⟩ ⟨a₂, b₂, hb₂, rfl⟩
        refine ⟨a₁ * a₂, b₁ * b₂, by rw [map_mul]; exact mul_ne_zero hb₁ hb₂, ?_⟩
        simp only [map_mul]
        ring
      one_mem' := ⟨1, 1, by simp, by simp⟩
      add_mem' := by
        rintro _ _ ⟨a₁, b₁, hb₁, rfl⟩ ⟨a₂, b₂, hb₂, rfl⟩
        have hb₁0 : algebraMap A K b₁ ≠ 0 := map_ne_zero_of_eval dom hb₁
        have hb₂0 : algebraMap A K b₂ ≠ 0 := map_ne_zero_of_eval dom hb₂
        refine ⟨a₁ * b₂ + a₂ * b₁, b₁ * b₂, by rw [map_mul]; exact mul_ne_zero hb₁ hb₂, ?_⟩
        rw [div_add_div _ _ hb₁0 hb₂0]
        simp only [map_add, map_mul]
        ring
      zero_mem' := ⟨0, 1, by simp, by simp⟩
      neg_mem' := by
        rintro _ ⟨a, b, hb, rfl⟩
        refine ⟨-a, b, hb, ?_⟩
        simp [neg_div] }
  refine { toSubring := S, mem_or_inv_mem' := ?_ }
  intro z
  obtain ⟨⟨a, b⟩, hz⟩ := IsLocalization.mk'_surjective (nonZeroDivisors A) z
  dsimp only at hz
  have hb0 : (b : A) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp b.2
  have hz_eq : z = algebraMap A K a / algebraMap A K (b : A) := by
    rw [← hz, IsFractionRing.mk'_eq_div]
  by_cases ha0 : a = 0
  · left
    exact ⟨0, 1, by simp, by simp [hz_eq, ha0]⟩
  · obtain ⟨k₁, c₁, d₁, hc₁, hd₁, hfac₁⟩ := factor_elem p dom t y hy hy0 a ha0
    obtain ⟨k₂, c₂, d₂, hc₂, hd₂, hfac₂⟩ := factor_elem p dom t y hy hy0 (b : A) hb0
    let π := AdjoinRoot.of (PolyP p) (X - C t)
    have hc₁0 : algebraMap A K c₁ ≠ 0 := map_ne_zero_of_eval dom hc₁
    have hd₁0 : algebraMap A K d₁ ≠ 0 := map_ne_zero_of_eval dom hd₁
    have hc₂0 : algebraMap A K c₂ ≠ 0 := map_ne_zero_of_eval dom hc₂
    have hd₂0 : algebraMap A K d₂ ≠ 0 := map_ne_zero_of_eval dom hd₂
    have hιb0 : algebraMap A K (b : A) ≠ 0 := map_ne_zero_of_ne_zero hb0
    have hιa0 : algebraMap A K a ≠ 0 := map_ne_zero_of_ne_zero ha0
    have h1 : algebraMap A K d₁ * algebraMap A K a = algebraMap A K π ^ k₁ * algebraMap A K c₁ := by
      simpa only [map_mul, map_pow] using congrArg (algebraMap A K) hfac₁
    have h2 : algebraMap A K d₂ * algebraMap A K (b : A) = algebraMap A K π ^ k₂ * algebraMap A K c₂ := by
      simpa only [map_mul, map_pow] using congrArg (algebraMap A K) hfac₂
    rcases le_total k₂ k₁ with hle | hle
    · left
      refine ⟨π ^ (k₁ - k₂) * c₁ * d₂, c₂ * d₁, by rw [map_mul]; exact mul_ne_zero hc₂ hd₁, ?_⟩
      rw [hz_eq]
      simp only [map_mul, map_pow]
      have hpow : algebraMap A K π ^ k₁ = algebraMap A K π ^ (k₁ - k₂) * algebraMap A K π ^ k₂ := by
        rw [← pow_add, Nat.sub_add_cancel hle]
      rw [div_eq_div_iff hιb0 (mul_ne_zero hc₂0 hd₁0)]
      apply mul_right_cancel₀ hd₂0
      calc
        algebraMap A K a * (algebraMap A K c₂ * algebraMap A K d₁) * algebraMap A K d₂
            = (algebraMap A K d₁ * algebraMap A K a) * algebraMap A K c₂ * algebraMap A K d₂ := by ring
        _ = (algebraMap A K π ^ k₁ * algebraMap A K c₁) * algebraMap A K c₂ * algebraMap A K d₂ := by rw [h1]
        _ = algebraMap A K π ^ (k₁ - k₂) * algebraMap A K c₁ * (algebraMap A K π ^ k₂ * algebraMap A K c₂) * algebraMap A K d₂ := by rw [hpow]; ring
        _ = algebraMap A K π ^ (k₁ - k₂) * algebraMap A K c₁ * (algebraMap A K d₂ * algebraMap A K (b : A)) * algebraMap A K d₂ := by rw [← h2]
        _ = algebraMap A K π ^ (k₁ - k₂) * algebraMap A K c₁ * algebraMap A K d₂ * algebraMap A K (b : A) * algebraMap A K d₂ := by ring
    · right
      refine ⟨π ^ (k₂ - k₁) * c₂ * d₁, c₁ * d₂, by rw [map_mul]; exact mul_ne_zero hc₁ hd₂, ?_⟩
      rw [hz_eq, inv_div]
      simp only [map_mul, map_pow]
      have hpow : algebraMap A K π ^ k₂ = algebraMap A K π ^ (k₂ - k₁) * algebraMap A K π ^ k₁ := by
        rw [← pow_add, Nat.sub_add_cancel hle]
      rw [div_eq_div_iff hιa0 (mul_ne_zero hc₁0 hd₂0)]
      apply mul_right_cancel₀ hd₁0
      calc
        algebraMap A K (b : A) * (algebraMap A K c₁ * algebraMap A K d₂) * algebraMap A K d₁
            = (algebraMap A K d₂ * algebraMap A K (b : A)) * algebraMap A K c₁ * algebraMap A K d₁ := by ring
        _ = (algebraMap A K π ^ k₂ * algebraMap A K c₂) * algebraMap A K c₁ * algebraMap A K d₁ := by rw [h2]
        _ = algebraMap A K π ^ (k₂ - k₁) * algebraMap A K c₂ * (algebraMap A K π ^ k₁ * algebraMap A K c₁) * algebraMap A K d₁ := by rw [hpow]; ring
        _ = algebraMap A K π ^ (k₂ - k₁) * algebraMap A K c₂ * (algebraMap A K d₁ * algebraMap A K a) * algebraMap A K d₁ := by rw [← h1]
        _ = algebraMap A K π ^ (k₂ - k₁) * algebraMap A K c₂ * algebraMap A K d₁ * algebraMap A K a * algebraMap A K d₁ := by ring

private lemma rat_algebraMap_eq (p : ℚ[X]) (dom : IsDomain (AdjoinRoot (PolyP p))) (c : ℚ) :
    let _ := dom
    algebraMap ℚ (FractionRing (AdjoinRoot (PolyP p))) c =
      algebraMap (AdjoinRoot (PolyP p)) (FractionRing (AdjoinRoot (PolyP p)))
        (AdjoinRoot.of (PolyP p) (C c)) := by
  let _ := dom
  let f₁ : ℚ →+* FractionRing (AdjoinRoot (PolyP p)) := algebraMap ℚ _
  let f₂ : ℚ →+* FractionRing (AdjoinRoot (PolyP p)) :=
    (algebraMap (AdjoinRoot (PolyP p)) _).comp ((AdjoinRoot.of (PolyP p)).comp Polynomial.C)
  have h : f₁ = f₂ := Subsingleton.elim f₁ f₂
  exact RingHom.congr_fun h c

private lemma affineValSubring_props (p : ℚ[X]) (dom : IsDomain (AdjoinRoot (PolyP p)))
    (t y : ℚ) (hy : y ^ 2 = p.eval t) (hy0 : y ≠ 0) :
    let _ := dom
    let v := affineValSubring p dom t y hy hy0
    v ≠ ⊤ ∧ (∀ c : ℚ, algebraMap ℚ (FractionRing (AdjoinRoot (PolyP p))) c ∈ v) ∧
      Nonempty (IsLocalRing.ResidueField v ≃+* ℚ) := by
  let _ := dom
  let A := AdjoinRoot (PolyP p)
  let K := FractionRing A
  let v := affineValSubring p dom t y hy hy0
  have hwd : ∀ (a₁ b₁ a₂ b₂ : A), evalHom p t y hy b₁ ≠ 0 → evalHom p t y hy b₂ ≠ 0 →
      algebraMap A K a₁ / algebraMap A K b₁ = algebraMap A K a₂ / algebraMap A K b₂ →
      evalHom p t y hy a₁ / evalHom p t y hy b₁ = evalHom p t y hy a₂ / evalHom p t y hy b₂ := by
    intro a₁ b₁ a₂ b₂ hb₁ hb₂ heq
    have h1 : algebraMap A K b₁ ≠ 0 := map_ne_zero_of_eval dom hb₁
    have h2 : algebraMap A K b₂ ≠ 0 := map_ne_zero_of_eval dom hb₂
    have hmul : algebraMap A K (a₁ * b₂) = algebraMap A K (a₂ * b₁) := by
      simp only [map_mul]
      exact (div_eq_div_iff h1 h2).mp heq
    have haeq : a₁ * b₂ = a₂ * b₁ := IsFractionRing.injective A K hmul
    have hφeq : evalHom p t y hy a₁ * evalHom p t y hy b₂ =
        evalHom p t y hy a₂ * evalHom p t y hy b₁ := by
      simpa only [map_mul] using congrArg (evalHom p t y hy) haeq
    exact (div_eq_div_iff hb₁ hb₂).mpr hφeq
  let ψfun : v → ℚ := fun x =>
    evalHom p t y hy x.2.choose / evalHom p t y hy x.2.choose_spec.choose
  have hψ_spec : ∀ (x : v) (a b : A), evalHom p t y hy b ≠ 0 →
      (x : K) = algebraMap A K a / algebraMap A K b →
      ψfun x = evalHom p t y hy a / evalHom p t y hy b := by
    intro x a b hb hx
    have h0 := x.2.choose_spec.choose_spec
    exact hwd _ _ a b h0.1 hb (h0.2.symm.trans hx)
  let ψ : v →+* ℚ :=
    { toFun := ψfun
      map_one' := by
        rw [hψ_spec 1 1 1 (by simp) (by simp)]
        simp
      map_zero' := by
        rw [hψ_spec 0 0 1 (by simp) (by simp)]
        simp
      map_mul' := by
        intro x z
        obtain ⟨a₁, b₁, hb₁, hx⟩ := x.2
        obtain ⟨a₂, b₂, hb₂, hz⟩ := z.2
        have hxz : ((x * z : v) : K) = algebraMap A K (a₁ * a₂) / algebraMap A K (b₁ * b₂) := by
          change (x : K) * (z : K) = _
          rw [hx, hz, map_mul, map_mul]
          ring
        rw [hψ_spec (x * z) (a₁ * a₂) (b₁ * b₂) (by rw [map_mul]; exact mul_ne_zero hb₁ hb₂) hxz,
            hψ_spec x a₁ b₁ hb₁ hx, hψ_spec z a₂ b₂ hb₂ hz]
        simp only [map_mul]
        ring
      map_add' := by
        intro x z
        obtain ⟨a₁, b₁, hb₁, hx⟩ := x.2
        obtain ⟨a₂, b₂, hb₂, hz⟩ := z.2
        have h1 : algebraMap A K b₁ ≠ 0 := map_ne_zero_of_eval dom hb₁
        have h2 : algebraMap A K b₂ ≠ 0 := map_ne_zero_of_eval dom hb₂
        have hxz : ((x + z : v) : K) = algebraMap A K (a₁ * b₂ + a₂ * b₁) / algebraMap A K (b₁ * b₂) := by
          change (x : K) + (z : K) = _
          rw [hx, hz, div_add_div _ _ h1 h2]
          simp only [map_add, map_mul]
          ring
        rw [hψ_spec (x + z) (a₁ * b₂ + a₂ * b₁) (b₁ * b₂) (by rw [map_mul]; exact mul_ne_zero hb₁ hb₂) hxz,
            hψ_spec x a₁ b₁ hb₁ hx, hψ_spec z a₂ b₂ hb₂ hz]
        rw [div_add_div _ _ hb₁ hb₂]
        simp only [map_add, map_mul]
        ring }
  have hψ_surj : Function.Surjective ψ := by
    intro q
    let a : A := AdjoinRoot.of (PolyP p) (C q)
    let x : v := ⟨algebraMap A K a, ⟨a, 1, by simp, by simp; rfl⟩⟩
    refine ⟨x, ?_⟩
    change ψfun x = q
    rw [hψ_spec x a 1 (by simp) (by simp [x])]
    simp [a, evalHom_of]
  have hv_ne_top : v ≠ ⊤ := by
    intro htop
    let π : A := AdjoinRoot.of (PolyP p) (X - C t)
    have hπ0 : algebraMap A K π ≠ 0 :=
      map_ne_zero_of_ne_zero (of_ne_zero p (Polynomial.X_sub_C_ne_zero t))
    have hmem1 : algebraMap A K π ∈ v := ⟨π, 1, by simp, by simp; rfl⟩
    have hmem2 : (algebraMap A K π)⁻¹ ∈ v := by rw [htop]; trivial
    let x₁ : v := ⟨algebraMap A K π, hmem1⟩
    let x₂ : v := ⟨(algebraMap A K π)⁻¹, hmem2⟩
    have hmul1 : x₁ * x₂ = 1 := by
      apply Subtype.ext
      change algebraMap A K π * (algebraMap A K π)⁻¹ = 1
      exact mul_inv_cancel₀ hπ0
    have hψ1 : ψ x₁ = 0 := by
      change ψfun x₁ = 0
      rw [hψ_spec x₁ π 1 (by simp) (by simp [x₁])]
      simp [π, evalHom_of]
    have h01 : (0 : ℚ) = 1 := by
      have := congrArg ψ hmul1
      rw [map_mul, map_one, hψ1, zero_mul] at this
      exact this
    norm_num at h01
  have hrat_mem : ∀ c : ℚ, algebraMap ℚ K c ∈ v := by
    intro c
    rw [rat_algebraMap_eq p dom c]
    exact ⟨AdjoinRoot.of (PolyP p) (C c), 1, by simp, by simp⟩
  have hres : Nonempty (IsLocalRing.ResidueField v ≃+* ℚ) := by
    have hmax : (RingHom.ker ψ).IsMaximal := RingHom.ker_isMaximal_of_surjective ψ hψ_surj
    have hker : RingHom.ker ψ = IsLocalRing.maximalIdeal v := IsLocalRing.eq_maximalIdeal hmax
    let e₁ : IsLocalRing.ResidueField v ≃+* (v ⧸ RingHom.ker ψ) :=
      Ideal.quotEquivOfEq hker.symm
    let e₂ : (v ⧸ RingHom.ker ψ) ≃+* ℚ := RingHom.quotientKerEquivOfSurjective hψ_surj
    exact ⟨e₁.trans e₂⟩
  exact ⟨hv_ne_top, hrat_mem, hres⟩

private lemma affineValSubring_inj_t (p : ℚ[X]) (dom : IsDomain (AdjoinRoot (PolyP p)))
    (t₁ y₁ : ℚ) (hy₁ : y₁ ^ 2 = p.eval t₁) (hy₁0 : y₁ ≠ 0)
    (t₂ y₂ : ℚ) (hy₂ : y₂ ^ 2 = p.eval t₂) (hy₂0 : y₂ ≠ 0)
    (heq : affineValSubring p dom t₁ y₁ hy₁ hy₁0 = affineValSubring p dom t₂ y₂ hy₂ hy₂0) :
    t₁ = t₂ := by
  let _ := dom
  let A := AdjoinRoot (PolyP p)
  let K := FractionRing A
  let π₁ : A := AdjoinRoot.of (PolyP p) (X - C t₁)
  by_contra hne
  have hφ₂ : evalHom p t₂ y₂ hy₂ π₁ ≠ 0 := by
    rw [evalHom_of]
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_ne_zero]
    exact Ne.symm hne
  have hinv_mem₂ : (algebraMap A K π₁)⁻¹ ∈ affineValSubring p dom t₂ y₂ hy₂ hy₂0 :=
    ⟨1, π₁, hφ₂, by simp [one_div]; rfl⟩
  have hinv_mem₁ : (algebraMap A K π₁)⁻¹ ∈ affineValSubring p dom t₁ y₁ hy₁ hy₁0 := by
    rw [heq]
    exact hinv_mem₂
  obtain ⟨a, b, hb, hfrac⟩ := hinv_mem₁
  have hπ₁0 : algebraMap A K π₁ ≠ 0 :=
    map_ne_zero_of_ne_zero (of_ne_zero p (Polynomial.X_sub_C_ne_zero t₁))
  have hιb0 : algebraMap A K b ≠ 0 := map_ne_zero_of_eval dom hb
  have hmulK : algebraMap A K b = algebraMap A K (π₁ * a) := by
    rw [map_mul]
    have h1 : algebraMap A K π₁ * (algebraMap A K π₁)⁻¹ = 1 := mul_inv_cancel₀ hπ₁0
    have h2 : algebraMap A K π₁ * (algebraMap A K a / algebraMap A K b) = 1 := by
      rw [← hfrac, h1]
    have h3 : (algebraMap A K π₁ * algebraMap A K a) / algebraMap A K b = 1 := by
      simpa only [mul_div_assoc] using h2
    exact ((div_eq_one_iff_eq hιb0).mp h3).symm
  have hmulA : b = π₁ * a := IsFractionRing.injective A K hmulK
  have hφ₁ : evalHom p t₁ y₁ hy₁ b = 0 := by
    rw [hmulA, map_mul, evalHom_of]
    simp
  exact hb hφ₁

end OMA.UlamTransferH3

theorem OMA.solution : OMA.R_ErdosUlamProblem_erdos_ulam_problem_variants_solymosi_de_zeeuw_R1_H1_R1.H3 := by
  dsimp only [OMA.R_ErdosUlamProblem_erdos_ulam_problem_variants_solymosi_de_zeeuw_R1_H1_R1.H3]
  intro p dom hfin
  let _ := dom
  let S := {t : ℚ | ∃ y : ℚ, y ^ 2 = p.eval t ∧ y ≠ 0}
  let V := {v : ValuationSubring (FractionRing (AdjoinRoot (OMA.UlamTransferH3.PolyP p))) |
    v ≠ ⊤ ∧ (∀ c : ℚ, algebraMap ℚ _ c ∈ v) ∧ Nonempty (IsLocalRing.ResidueField v ≃+* ℚ)}
  have hV : V.Finite := hfin
  let f : S → V := fun x =>
    ⟨OMA.UlamTransferH3.affineValSubring p dom x.1 x.2.choose x.2.choose_spec.1 x.2.choose_spec.2,
     OMA.UlamTransferH3.affineValSubring_props p dom x.1 x.2.choose x.2.choose_spec.1 x.2.choose_spec.2⟩
  have hf_inj : Function.Injective f := by
    intro x₁ x₂ h
    apply Subtype.ext
    exact OMA.UlamTransferH3.affineValSubring_inj_t p dom
      x₁.1 x₁.2.choose x₁.2.choose_spec.1 x₁.2.choose_spec.2
      x₂.1 x₂.2.choose x₂.2.choose_spec.1 x₂.2.choose_spec.2
      (congrArg Subtype.val h)
  have : Finite V := hV.to_subtype
  have : Finite S := Finite.of_injective f hf_inj
  exact Set.toFinite S
