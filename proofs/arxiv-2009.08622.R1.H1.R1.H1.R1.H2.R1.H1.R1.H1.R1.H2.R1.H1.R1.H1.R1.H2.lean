import OMAReductions.R_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Localization step for the cubic field case: finite `Pic(O)[2]` gives finite `Pic(O[1/d])[2]`.
`O` is a Dedekind domain (integral closure of `ℚ[T]` in the cubic field `L`).
If `a² ~ (z)` up to powers of `J = (d)`, then `a² J^m = (z) c` with `c ∣ J^(2m)`;
write `c = e₀ f²` with `e₀ ∣ J` (finitely many choices), so `(a f')² = (z d^(3m)) e₀` where
`f f' = J^(2m)`.  For each `e₀` fix one `y` with `y² = (w) e₀`; then `a f' y' (w)` has a
principal square, so it is equivalent to some `b₀ ∈ S₀`, and `a` is equivalent to `b₀ y`.
-/

namespace OMA.P_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2
open Polynomial
theorem sqfree_split {R : Type*} [CommRing R] [IsDedekindDomain R] (J : Ideal R) (hJ : J ≠ 0) :
    ∀ e : Ideal R, ∀ k : ℕ, e ∣ J ^ k → ∃ e₀ f : Ideal R, e₀ ∣ J ∧ e = e₀ * f ^ 2 := by
  intro e
  induction e using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ =>
    intro k hk
    exact absurd (zero_dvd_iff.mp hk) (pow_ne_zero _ hJ)
  | h₂ x hx =>
    intro k _
    refine ⟨1, 1, one_dvd _, ?_⟩
    rw [Ideal.isUnit_iff.mp hx, ← Ideal.one_eq_top]
    ring
  | h₃ a p ha hp ih =>
    intro k hk
    obtain ⟨e₀, f, he₀, rfl⟩ := ih k (dvd_of_mul_left_dvd hk)
    have hpJ : p ∣ J := hp.dvd_of_dvd_pow (dvd_of_mul_right_dvd hk)
    by_cases hpe : p ∣ e₀
    · obtain ⟨e₁, rfl⟩ := hpe
      exact ⟨e₁, p * f, dvd_of_mul_left_dvd he₀, by ring⟩
    · refine ⟨p * e₀, f, ?_, by ring⟩
      obtain ⟨r, hr⟩ := he₀
      have hpr : p ∣ r := by
        rw [hr] at hpJ
        rcases hp.dvd_or_dvd hpJ with h | h
        · exact absurd h hpe
        · exact h
      obtain ⟨s, rfl⟩ := hpr
      exact ⟨s, by rw [hr]; ring⟩

theorem loc_fin {R : Type*} [CommRing R] [IsDedekindDomain R] (δ : R) (hδ : δ ≠ 0)
    (S₀ : Finset (Ideal R))
    (hS₀ : ∀ (z : R) (a : Ideal R), z ≠ 0 → a ^ 2 = Ideal.span {z} →
      ∃ b ∈ S₀, ∃ f h : R, f ≠ 0 ∧ h ≠ 0 ∧ Ideal.span {f} * a = Ideal.span {h} * b) :
    ∃ S : Finset (Ideal R), ∀ (z : R) (a : Ideal R), z ≠ 0 →
      (∃ m : ℕ, Ideal.span {δ ^ m} * Ideal.span {z} ≤ a ^ 2 ∧
        Ideal.span {δ ^ m} * a ^ 2 ≤ Ideal.span {z}) →
      ∃ b ∈ S, ∃ f h : R, f ≠ 0 ∧ h ≠ 0 ∧ ∃ m : ℕ,
        Ideal.span {δ ^ m} * (Ideal.span {f} * a) ≤ Ideal.span {h} * b ∧
        Ideal.span {δ ^ m} * (Ideal.span {h} * b) ≤ Ideal.span {f} * a := by
  classical
  set J : Ideal R := Ideal.span {δ} with hJdef
  have hsp : ∀ x : R, x ≠ 0 → Ideal.span {x} ≠ (0 : Ideal R) := fun x hx => by
    rw [Ideal.zero_eq_bot, Ne, Ideal.span_singleton_eq_bot]; exact hx
  have hJ : J ≠ 0 := hsp δ hδ
  have hJpow : ∀ m : ℕ, Ideal.span {δ ^ m} = J ^ m := fun m => by
    rw [hJdef, Ideal.span_singleton_pow]
  have hmulsp : ∀ x y : R, Ideal.span {x * y} = Ideal.span {x} * Ideal.span {y} := fun x y =>
    (Ideal.span_singleton_mul_span_singleton x y).symm
  letI : Fintype {x // x ∣ J} := UniqueFactorizationMonoid.fintypeSubtypeDvd J hJ
  let good : Ideal R → Prop := fun e₀ =>
    ∃ y : Ideal R, ∃ w : R, w ≠ 0 ∧ y ^ 2 = Ideal.span {w} * e₀
  let Y : Ideal R → Ideal R := fun e₀ => if hg : good e₀ then Classical.choose hg else ⊤
  let E : Finset (Ideal R) := (Finset.univ : Finset {x // x ∣ J}).image Subtype.val
  refine ⟨(S₀ ×ˢ E).image (fun p => p.1 * Y p.2), ?_⟩
  rintro z a hz ⟨m, h1, h2⟩
  rw [hJpow] at h1 h2
  have hz' := hsp z hz
  have ha : a ≠ 0 := by
    rintro rfl
    have h0 : J ^ m * Ideal.span {z} = 0 := by
      rw [Ideal.zero_eq_bot, eq_bot_iff]; simpa using h1
    rcases mul_eq_zero.mp h0 with h | h
    · exact pow_ne_zero m hJ h
    · exact hz' h
  obtain ⟨c, hc⟩ := Ideal.dvd_iff_le.mpr h1
  obtain ⟨c₂, hc₂⟩ := Ideal.dvd_iff_le.mpr h2
  have ha2 : a ^ 2 ≠ 0 := pow_ne_zero 2 ha
  have hcc : J ^ (2 * m) = c * c₂ := by
    apply mul_left_cancel₀ ha2
    calc a ^ 2 * J ^ (2 * m) = J ^ m * (J ^ m * a ^ 2) := by ring
      _ = J ^ m * (Ideal.span {z} * c₂) := by rw [hc₂]
      _ = (J ^ m * Ideal.span {z}) * c₂ := by ring
      _ = a ^ 2 * (c * c₂) := by rw [hc]; ring
  have hc₂d : c₂ ∣ J ^ (2 * m) := ⟨c, by rw [hcc]; ring⟩
  obtain ⟨e₀, f, he₀, hef⟩ := sqfree_split J hJ c₂ (2 * m) hc₂d
  have hfd : f ∣ J ^ (2 * m) := dvd_trans ⟨e₀ * f, by rw [hef]; ring⟩ hc₂d
  obtain ⟨f', hf'⟩ := hfd
  have he₀0 : e₀ ≠ 0 := by
    rintro rfl
    exact hJ (zero_dvd_iff.mp he₀)
  have hJm : J ^ m ≠ 0 := pow_ne_zero m hJ
  -- (a f')² = span{z δ^{3m}} e₀
  have hx : (a * f') ^ 2 = Ideal.span {z * δ ^ (3 * m)} * e₀ := by
    apply mul_left_cancel₀ hJm
    calc J ^ m * (a * f') ^ 2 = (J ^ m * a ^ 2) * f' ^ 2 := by ring
      _ = Ideal.span {z} * e₀ * (f * f') ^ 2 := by rw [hc₂, hef]; ring
      _ = Ideal.span {z} * e₀ * (J ^ (2 * m)) ^ 2 := by rw [← hf']
      _ = J ^ m * (Ideal.span {z * δ ^ (3 * m)} * e₀) := by
        rw [hmulsp, hJpow]; ring
  have hzd : z * δ ^ (3 * m) ≠ 0 := mul_ne_zero hz (pow_ne_zero _ hδ)
  have hgood : good e₀ := ⟨a * f', z * δ ^ (3 * m), hzd, hx⟩
  have hYdef : Y e₀ = Classical.choose hgood := dif_pos hgood
  obtain ⟨w, hw0, hyw⟩ := Classical.choose_spec hgood
  set y := Classical.choose hgood with hydef
  have hy0 : y ≠ 0 := by
    intro hy
    rw [hy, zero_pow two_ne_zero] at hyw
    exact mul_ne_zero (hsp w hw0) he₀0 hyw.symm
  obtain ⟨t, ht, ht0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (by simpa using hy0)
  obtain ⟨y', hy'⟩ := Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem y).mpr ht)
  -- (a f' y' span{w})² = span{z δ^{3m} t² w}
  have hu : (a * f' * y' * Ideal.span {w}) ^ 2 =
      Ideal.span {z * δ ^ (3 * m) * t ^ 2 * w} := by
    apply mul_left_cancel₀ he₀0
    calc e₀ * (a * f' * y' * Ideal.span {w}) ^ 2
        = (a * f') ^ 2 * (Ideal.span {w} * e₀) * y' ^ 2 * Ideal.span {w} := by ring
      _ = (a * f') ^ 2 * (y * y') ^ 2 * Ideal.span {w} := by rw [← hyw]; ring
      _ = Ideal.span {z * δ ^ (3 * m)} * e₀ * Ideal.span {t} ^ 2 * Ideal.span {w} := by
        rw [hx, ← hy']
      _ = e₀ * Ideal.span {z * δ ^ (3 * m) * t ^ 2 * w} := by
        simp only [hmulsp, ← Ideal.span_singleton_pow]; ring
  have hz3 : z * δ ^ (3 * m) * t ^ 2 * w ≠ 0 :=
    mul_ne_zero (mul_ne_zero hzd (pow_ne_zero _ ht0)) hw0
  obtain ⟨b₀, hb₀, f₁, h₁, hf₁, hh₁, hfh⟩ := hS₀ _ _ hz3 hu
  have hmain : Ideal.span {f₁ * δ ^ (2 * m) * t * w} * a = Ideal.span {h₁} * (b₀ * y) * f := by
    calc Ideal.span {f₁ * δ ^ (2 * m) * t * w} * a
        = Ideal.span {f₁} * (a * f' * y' * Ideal.span {w}) * (f * y) := by
          rw [hmulsp, hmulsp, hmulsp, hJpow, hf', hy']; ring
      _ = Ideal.span {h₁} * (b₀ * y) * f := by rw [hfh]; ring
  refine ⟨b₀ * Y e₀, ?_, f₁ * δ ^ (2 * m) * t * w, h₁, ?_, hh₁, 2 * m, ?_, ?_⟩
  · apply Finset.mem_image.mpr
    refine ⟨(b₀, e₀), Finset.mem_product.mpr ⟨hb₀, ?_⟩, rfl⟩
    exact Finset.mem_image.mpr ⟨⟨e₀, he₀⟩, Finset.mem_univ _, rfl⟩
  · exact mul_ne_zero (mul_ne_zero (mul_ne_zero hf₁ (pow_ne_zero _ hδ)) ht0) hw0
  · rw [hYdef, hmain]
    calc Ideal.span {δ ^ (2 * m)} * (Ideal.span {h₁} * (b₀ * y) * f)
        ≤ Ideal.span {h₁} * (b₀ * y) * f := Ideal.le_of_dvd (dvd_mul_left _ _)
      _ ≤ Ideal.span {h₁} * (b₀ * y) := Ideal.le_of_dvd (dvd_mul_right _ _)
  · rw [hYdef, hmain, hJpow]
    have hle : J ^ (2 * m) ≤ f := Ideal.dvd_iff_le.mp ⟨f', hf'⟩
    calc J ^ (2 * m) * (Ideal.span {h₁} * (b₀ * y))
        = Ideal.span {h₁} * (b₀ * y) * J ^ (2 * m) := by ring
      _ ≤ Ideal.span {h₁} * (b₀ * y) * f := Ideal.mul_mono_right hle


theorem gen (A B : RatFunc ℚ) :
    let g : (RatFunc ℚ)[X] := X ^ 3 + C A * X + C B
    g.roots = 0 →
    ∀ S₀ : Finset (Ideal (integralClosure ℚ[X] (AdjoinRoot g))),
      (∀ (z : integralClosure ℚ[X] (AdjoinRoot g)) (a : Ideal (integralClosure ℚ[X] (AdjoinRoot g))),
        IsUnit (z : AdjoinRoot g) → a ^ 2 = Ideal.span {z} →
        ∃ b ∈ S₀, ∃ f h : integralClosure ℚ[X] (AdjoinRoot g),
          IsUnit (f : AdjoinRoot g) ∧ IsUnit (h : AdjoinRoot g) ∧
          Ideal.span {f} * a = Ideal.span {h} * b) →
    ∀ d : ℚ[X], d ≠ 0 → ∃ S : Finset (Ideal (integralClosure ℚ[X] (AdjoinRoot g))),
      ∀ (z : integralClosure ℚ[X] (AdjoinRoot g)) (a : Ideal (integralClosure ℚ[X] (AdjoinRoot g))),
        IsUnit (z : AdjoinRoot g) →
        (∃ m : ℕ, Ideal.span {algebraMap ℚ[X] (integralClosure ℚ[X] (AdjoinRoot g)) d ^ m} * Ideal.span {z} ≤ a ^ 2 ∧
          Ideal.span {algebraMap ℚ[X] (integralClosure ℚ[X] (AdjoinRoot g)) d ^ m} * a ^ 2 ≤ Ideal.span {z}) →
        ∃ b ∈ S, ∃ f h : integralClosure ℚ[X] (AdjoinRoot g),
          IsUnit (f : AdjoinRoot g) ∧ IsUnit (h : AdjoinRoot g) ∧
          ∃ m : ℕ, Ideal.span {algebraMap ℚ[X] (integralClosure ℚ[X] (AdjoinRoot g)) d ^ m} * (Ideal.span {f} * a) ≤
              Ideal.span {h} * b ∧
            Ideal.span {algebraMap ℚ[X] (integralClosure ℚ[X] (AdjoinRoot g)) d ^ m} * (Ideal.span {h} * b) ≤
              Ideal.span {f} * a := by
  intro g h0 S₀ hS₀ d hd
  have hg : g = X ^ 3 + C A * X + C B := rfl
  have hdeg : g.natDegree = 3 := by rw [hg]; compute_degree!
  have hmon : g.Monic := by rw [hg]; monicity!
  have hirr : Irreducible g := by
    rw [hmon.irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega)]
    exact h0
  haveI : Fact (Irreducible g) := ⟨hirr⟩
  letI : Field (AdjoinRoot g) := AdjoinRoot.instField
  haveI : FiniteDimensional (RatFunc ℚ) (AdjoinRoot g) :=
    (AdjoinRoot.powerBasis hmon.ne_zero).finite
  haveI : IsDedekindDomain (integralClosure ℚ[X] (AdjoinRoot g)) :=
    integralClosure.isDedekindDomain ℚ[X] (RatFunc ℚ) (AdjoinRoot g)
  have hu : ∀ z : integralClosure ℚ[X] (AdjoinRoot g), IsUnit (z : AdjoinRoot g) ↔ z ≠ 0 := by
    intro z
    rw [isUnit_iff_ne_zero]
    simp
  have hδ : algebraMap ℚ[X] (integralClosure ℚ[X] (AdjoinRoot g)) d ≠ 0 := by
    intro h
    apply hd
    have h' : algebraMap ℚ[X] (AdjoinRoot g) d = 0 := by
      have := congrArg (fun x : integralClosure ℚ[X] (AdjoinRoot g) => (x : AdjoinRoot g)) h
      simpa using this
    rw [IsScalarTower.algebraMap_apply ℚ[X] (RatFunc ℚ) (AdjoinRoot g)] at h'
    have h'' : algebraMap ℚ[X] (RatFunc ℚ) d = 0 :=
      (map_eq_zero_iff (algebraMap (RatFunc ℚ) (AdjoinRoot g))
        (algebraMap (RatFunc ℚ) (AdjoinRoot g)).injective).mp h'
    exact (map_eq_zero_iff _ (IsFractionRing.injective ℚ[X] (RatFunc ℚ))).mp h''
  obtain ⟨S, hS⟩ := loc_fin _ hδ S₀ (fun z a hz ha2 => by
    obtain ⟨b, hb, f, h, hf, hh, hfh⟩ := hS₀ z a ((hu z).mpr hz) ha2
    exact ⟨b, hb, f, h, (hu f).mp hf, (hu h).mp hh, hfh⟩)
  refine ⟨S, fun z a hz hm => ?_⟩
  obtain ⟨b, hb, f, h, hf, hh, m, h1, h2⟩ := hS z a ((hu z).mp hz) hm
  exact ⟨b, hb, f, h, (hu f).mpr hf, (hu h).mpr hh, m, h1, h2⟩

end OMA.P_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2

theorem OMA.solution :
    OMA.R_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 :=
  fun P _ => OMA.P_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2.gen (OMA.S_arxiv_2009_08622.genericCurve P).a₄
    (OMA.S_arxiv_2009_08622.genericCurve P).a₆
