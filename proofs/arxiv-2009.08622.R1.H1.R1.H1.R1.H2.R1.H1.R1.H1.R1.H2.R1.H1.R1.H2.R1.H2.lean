import OMAReductions.R_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Localization for the one root case: finite `Pic(O)[2]` gives finite `Pic(O[1/d])[2]`.
Here `g = (X - e) q` with `q` an irreducible quadratic, and `O` is not a domain.
Two ring maps `α'` (to `ℚ[T]`) and `β` (to `O₂`, the integral closure of `ℚ[T]` in
`K[X]/(q)`) are jointly injective and jointly surjective, so `O = ℚ[T] × O₂`.
The hypothesis on `O` gives the `d = 1` statement on the Dedekind domain `O₂`; the
cubic-case lemma `loc_fin` then localizes it on `O₂`.  The factor `ℚ[T]` is a principal
ideal ring, so ideals there are principal and the two factors glue back by the idempotent.
-/

open Polynomial
open scoped Classical nonZeroDivisors

namespace OMA.P_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2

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


theorem ideal_le_of_maps {O B₁ B₂ : Type*} [CommRing O] [CommRing B₁] [CommRing B₂]
    (α : O →+* B₁) (β : O →+* B₂) (hinj : ∀ x, α x = 0 → β x = 0 → x = 0)
    (hα : Function.Surjective α) (hβ : Function.Surjective β) (ε : O)
    (h1 : α ε = 1) (h0 : β ε = 0) (I J : Ideal O)
    (hA : I.map α ≤ J.map α) (hB : I.map β ≤ J.map β) : I ≤ J := by
  intro x hx
  obtain ⟨j, hj, hjx⟩ := (Ideal.mem_map_iff_of_surjective α hα).1 (hA (Ideal.mem_map_of_mem α hx))
  obtain ⟨k, hk, hkx⟩ := (Ideal.mem_map_iff_of_surjective β hβ).1 (hB (Ideal.mem_map_of_mem β hx))
  have hx' : x = ε * j + (1 - ε) * k := by
    rw [← sub_eq_zero]
    apply hinj
    · simp only [map_sub, map_add, map_mul, map_one, h1, hjx, one_mul, sub_self, zero_mul,
        add_zero]
    · simp only [map_sub, map_add, map_mul, map_one, h0, hkx, zero_mul, sub_zero, one_mul,
        zero_add, sub_self]
  rw [hx']
  exact J.add_mem (J.mul_mem_left _ hj) (J.mul_mem_left _ hk)

theorem ideal_eq_of_maps {O B₁ B₂ : Type*} [CommRing O] [CommRing B₁] [CommRing B₂]
    (α : O →+* B₁) (β : O →+* B₂) (hinj : ∀ x, α x = 0 → β x = 0 → x = 0)
    (hα : Function.Surjective α) (hβ : Function.Surjective β) (ε : O)
    (h1 : α ε = 1) (h0 : β ε = 0) (I J : Ideal O)
    (hA : I.map α = J.map α) (hB : I.map β = J.map β) : I = J :=
  le_antisymm (ideal_le_of_maps α β hinj hα hβ ε h1 h0 I J hA.le hB.le)
    (ideal_le_of_maps α β hinj hα hβ ε h1 h0 J I hA.ge hB.ge)

theorem map_span_mul {O B : Type*} [CommRing O] [CommRing B] (σ : O →+* B) (x : O)
    (I : Ideal O) : (Ideal.span {x} * I).map σ = Ideal.span {σ x} * I.map σ := by
  rw [Ideal.map_mul, Ideal.map_span, Set.image_singleton]

theorem map_comap_top {O B₁ B₂ : Type*} [CommRing O] [CommRing B₁] [CommRing B₂]
    (α : O →+* B₁) (β : O →+* B₂) (ε : O) (h1 : α ε = 1) (h0 : β ε = 0) (J : Ideal B₂) :
    (J.comap β).map α = ⊤ := by
  rw [Ideal.eq_top_iff_one, ← h1]
  apply Ideal.mem_map_of_mem
  rw [Ideal.mem_comap, h0]
  exact J.zero_mem

theorem map_spanpow_mul {O B : Type*} [CommRing O] [CommRing B] (σ : O →+* B) (x : O) (m : ℕ)
    (I : Ideal O) : (Ideal.span {x ^ m} * I).map σ = Ideal.span {σ x ^ m} * I.map σ := by
  rw [Ideal.map_mul, Ideal.map_span, Set.image_singleton, map_pow]

theorem gen_loc {O B₁ B₂ : Type*} [CommRing O] [CommRing B₁] [IsDomain B₁]
    [IsPrincipalIdealRing B₁] [CommRing B₂] [IsDedekindDomain B₂]
    (α : O →+* B₁) (β : O →+* B₂) (hinj : ∀ x, α x = 0 → β x = 0 → x = 0)
    (hlift : ∀ r s, ∃ x, α x = r ∧ β x = s)
    (U : O → Prop) (hU : ∀ x, U x ↔ (α x ≠ 0 ∧ β x ≠ 0))
    (δ : O) (hδ1 : α δ ≠ 0) (hδ2 : β δ ≠ 0) (S₀ : Finset (Ideal O))
    (hS₀ : ∀ (z : O) (a : Ideal O), U z → a ^ 2 = Ideal.span {z} →
      ∃ b ∈ S₀, ∃ f h : O, U f ∧ U h ∧ Ideal.span {f} * a = Ideal.span {h} * b) :
    ∃ S : Finset (Ideal O), ∀ (z : O) (a : Ideal O), U z →
      (∃ m : ℕ, Ideal.span {δ ^ m} * Ideal.span {z} ≤ a ^ 2 ∧
        Ideal.span {δ ^ m} * a ^ 2 ≤ Ideal.span {z}) →
      ∃ b ∈ S, ∃ f h : O, U f ∧ U h ∧ ∃ m : ℕ,
        Ideal.span {δ ^ m} * (Ideal.span {f} * a) ≤ Ideal.span {h} * b ∧
        Ideal.span {δ ^ m} * (Ideal.span {h} * b) ≤ Ideal.span {f} * a := by
  classical
  have hα : Function.Surjective α := fun r => (hlift r 0).imp fun _ h => h.1
  have hβ : Function.Surjective β := fun s => (hlift 0 s).imp fun _ h => h.2
  obtain ⟨ε, h1, h0⟩ := hlift 1 0
  have hS₀' : ∀ (z : B₂) (a : Ideal B₂), z ≠ 0 → a ^ 2 = Ideal.span {z} →
      ∃ b ∈ S₀.image (Ideal.map β), ∃ f h : B₂, f ≠ 0 ∧ h ≠ 0 ∧
        Ideal.span {f} * a = Ideal.span {h} * b := by
    intro z₂ a₂ hz₂ ha₂
    obtain ⟨z, hz1, hz2⟩ := hlift 1 z₂
    have hsq : (a₂.comap β) ^ 2 = Ideal.span {z} := by
      apply ideal_eq_of_maps α β hinj hα hβ ε h1 h0
      · rw [Ideal.map_pow, map_comap_top α β ε h1 h0, Ideal.map_span, Set.image_singleton, hz1,
          Ideal.span_singleton_one, Ideal.top_pow]
      · rw [Ideal.map_pow, Ideal.map_comap_of_surjective _ hβ, Ideal.map_span,
          Set.image_singleton, hz2, ha₂]
    have hUz : U z := (hU z).2 ⟨by rw [hz1]; exact one_ne_zero, by rw [hz2]; exact hz₂⟩
    obtain ⟨b, hb, f, h, hf, hh, hfh⟩ := hS₀ z _ hUz hsq
    refine ⟨b.map β, Finset.mem_image_of_mem _ hb, β f, β h, ((hU f).1 hf).2,
      ((hU h).1 hh).2, ?_⟩
    have := congrArg (Ideal.map β) hfh
    rwa [map_span_mul, map_span_mul, Ideal.map_comap_of_surjective _ hβ] at this
  obtain ⟨S₂, hS₂⟩ := loc_fin (β δ) hδ2 _ hS₀'
  refine ⟨S₂.image (Ideal.comap β), ?_⟩
  rintro z a hz ⟨m, hm1, hm2⟩
  have hz' := (hU z).1 hz
  have hb1 : Ideal.span {β δ ^ m} * Ideal.span {β z} ≤ (a.map β) ^ 2 := by
    have := Ideal.map_mono (f := β) hm1
    rwa [map_spanpow_mul, Ideal.map_pow, Ideal.map_span, Set.image_singleton] at this
  have hb2 : Ideal.span {β δ ^ m} * (a.map β) ^ 2 ≤ Ideal.span {β z} := by
    have := Ideal.map_mono (f := β) hm2
    rwa [map_spanpow_mul, Ideal.map_pow, Ideal.map_span, Set.image_singleton] at this
  obtain ⟨b₂, hb₂, f₂, h₂, hf₂, hh₂, m', hl1, hl2⟩ :=
    hS₂ (β z) (a.map β) hz'.2 ⟨m, hb1, hb2⟩
  set c₁ := Submodule.IsPrincipal.generator (a.map α) with hc₁
  have hspan₁ : Ideal.span {c₁} = a.map α := Ideal.span_singleton_generator _
  have hc₁0 : c₁ ≠ 0 := by
    intro hc0
    have hmap := Ideal.map_mono (f := α) hm1
    rw [map_spanpow_mul, Ideal.map_pow, ← hspan₁, hc0, Ideal.map_span,
      Set.image_singleton] at hmap
    have hmem : α δ ^ m * α z ∈ Ideal.span {α δ ^ m} * Ideal.span {α z} :=
      Ideal.mul_mem_mul (Ideal.subset_span rfl) (Ideal.subset_span rfl)
    have h2 := hmap hmem
    rw [Ideal.span_singleton_eq_bot.2 rfl] at h2
    have h3 := Ideal.pow_le_self two_ne_zero h2
    rw [Ideal.mem_bot] at h3
    exact mul_ne_zero (pow_ne_zero _ hδ1) hz'.1 h3
  obtain ⟨f, hf1, hf2⟩ := hlift 1 f₂
  obtain ⟨h, hh1, hh2⟩ := hlift c₁ h₂
  refine ⟨b₂.comap β, Finset.mem_image_of_mem _ hb₂, f, h,
    (hU f).2 ⟨by rw [hf1]; exact one_ne_zero, by rw [hf2]; exact hf₂⟩,
    (hU h).2 ⟨by rw [hh1]; exact hc₁0, by rw [hh2]; exact hh₂⟩, m', ?_, ?_⟩
  · apply ideal_le_of_maps α β hinj hα hβ ε h1 h0
    · rw [map_spanpow_mul, map_span_mul, map_span_mul, map_comap_top α β ε h1 h0, Ideal.mul_top,
        hf1, hh1, Ideal.span_singleton_one, Ideal.top_mul, hspan₁]
      exact Ideal.mul_le_right
    · rw [map_spanpow_mul, map_span_mul, map_span_mul, Ideal.map_comap_of_surjective _ hβ, hf2,
        hh2]
      exact hl1
  · apply ideal_le_of_maps α β hinj hα hβ ε h1 h0
    · rw [map_spanpow_mul, map_span_mul, map_span_mul, map_comap_top α β ε h1 h0, Ideal.mul_top,
        hf1, hh1, Ideal.span_singleton_one, Ideal.top_mul, hspan₁]
      exact Ideal.mul_le_right
    · rw [map_spanpow_mul, map_span_mul, map_span_mul, Ideal.map_comap_of_surjective _ hβ, hf2,
        hh2]
      exact hl2

theorem core2
    (g : (RatFunc ℚ)[X]) (e : RatFunc ℚ) (q : (RatFunc ℚ)[X]) (hgq : g = (X - C e) * q)
    (hqm : q.Monic) (hq2 : q.natDegree = 2) (hqr : q.roots = 0)
    (S₀ : Finset (Ideal (integralClosure ℚ[X] (AdjoinRoot g))))
    (hS₀ : ∀ (z : integralClosure ℚ[X] (AdjoinRoot g)) (a : Ideal (integralClosure ℚ[X] (AdjoinRoot g))),
        IsUnit (z : AdjoinRoot g) → a ^ 2 = Ideal.span {z} →
        ∃ b ∈ S₀, ∃ f h : integralClosure ℚ[X] (AdjoinRoot g),
          IsUnit (f : AdjoinRoot g) ∧ IsUnit (h : AdjoinRoot g) ∧
          Ideal.span {f} * a = Ideal.span {h} * b)
    (d : ℚ[X]) (hd : d ≠ 0) :
    ∃ S : Finset (Ideal (integralClosure ℚ[X] (AdjoinRoot g))),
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
  have hirr : Irreducible q :=
    (hqm.irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega)).2 hqr
  have : Fact (Irreducible q) := ⟨hirr⟩
  let : Field (AdjoinRoot q) := AdjoinRoot.instField
  have : FiniteDimensional (RatFunc ℚ) (AdjoinRoot q) :=
    (AdjoinRoot.powerBasis hqm.ne_zero).finite
  have : IsDedekindDomain (integralClosure ℚ[X] (AdjoinRoot q)) :=
    integralClosure.isDedekindDomain ℚ[X] (RatFunc ℚ) (AdjoinRoot q)
  have hcop : IsCoprime (X - C e) q := by
    have : IsCoprime q (X - C e) := (Irreducible.coprime_iff_not_dvd hirr).2 (fun hd => by
      have := Polynomial.natDegree_le_of_dvd hd (X_sub_C_ne_zero e)
      rw [natDegree_X_sub_C, hq2] at this
      omega)
    exact this.symm
  obtain ⟨u, v, huv⟩ := hcop
  have hgψ : g.eval₂ ((IsScalarTower.toAlgHom ℚ[X] (RatFunc ℚ) (RatFunc ℚ) :
      RatFunc ℚ →+* RatFunc ℚ)) e = 0 := by
    rw [hgq, eval₂_mul]
    simp
  have hgφ : g.eval₂ ((IsScalarTower.toAlgHom ℚ[X] (RatFunc ℚ) (AdjoinRoot q) :
      RatFunc ℚ →+* AdjoinRoot q)) (AdjoinRoot.root q) = 0 := by
    rw [hgq, eval₂_mul]
    have : q.eval₂ ((IsScalarTower.toAlgHom ℚ[X] (RatFunc ℚ) (AdjoinRoot q) :
      RatFunc ℚ →+* AdjoinRoot q)) (AdjoinRoot.root q) = 0 := AdjoinRoot.eval₂_root q
    rw [this, mul_zero]
  let ψ : AdjoinRoot g →ₐ[ℚ[X]] RatFunc ℚ := AdjoinRoot.liftAlgHom g _ e hgψ
  let φ : AdjoinRoot g →ₐ[ℚ[X]] AdjoinRoot q := AdjoinRoot.liftAlgHom g _ _ hgφ
  have hψmk : ∀ p, ψ (AdjoinRoot.mk g p) = p.eval e := by
    intro p
    simp only [ψ, AdjoinRoot.liftAlgHom_mk]
    rfl
  have hφmk : ∀ p, φ (AdjoinRoot.mk g p) = AdjoinRoot.mk q p := by
    intro p
    simp only [φ, AdjoinRoot.liftAlgHom_mk]
    rw [← AdjoinRoot.aeval_eq, aeval_def]
    rfl
  have hψof : ∀ r, ψ (AdjoinRoot.of g r) = r := by
    intro r
    simp only [ψ, AdjoinRoot.liftAlgHom_of]
    rfl
  have hφof : ∀ r, φ (AdjoinRoot.of g r) = AdjoinRoot.of q r := by
    intro r
    simp only [φ, AdjoinRoot.liftAlgHom_of]
    rfl
  have hinjA : ∀ w : AdjoinRoot g, ψ w = 0 → φ w = 0 → w = 0 := by
    intro w
    induction w using AdjoinRoot.induction_on with
    | ih p =>
      intro h1 h2
      rw [hψmk] at h1
      rw [hφmk, AdjoinRoot.mk_eq_zero] at h2
      have h1' : (X - C e) ∣ p := dvd_iff_isRoot.2 h1
      rw [AdjoinRoot.mk_eq_zero, hgq]
      exact (IsCoprime.mul_dvd ⟨u, v, huv⟩ h1' h2)
  let ε : AdjoinRoot g := AdjoinRoot.mk g (v * q)
  have hε1 : ψ ε = 1 := by
    have h := congrArg (fun p => p.eval e) huv
    simp only [eval_add, eval_mul, eval_sub, eval_X, eval_C, sub_self, mul_zero, zero_add,
      eval_one] at h
    simp only [ε, hψmk, eval_mul, h]
  have hε0 : φ ε = 0 := by
    simp only [ε, hφmk, AdjoinRoot.mk_eq_zero]
    exact dvd_mul_left q v
  have hint : ∀ x : AdjoinRoot g, ∀ p₁ p₂ : ℚ[X][X], p₁.Monic → p₂.Monic →
      aeval (ψ x) p₁ = 0 → aeval (φ x) p₂ = 0 → IsIntegral ℚ[X] x := by
    intro x p₁ p₂ hp₁ hp₂ h1 h2
    refine ⟨p₁ * p₂, hp₁.mul hp₂, ?_⟩
    rw [← aeval_def]
    apply hinjA
    · rw [← Polynomial.aeval_algHom_apply, map_mul, h1, zero_mul]
    · rw [← Polynomial.aeval_algHom_apply, map_mul, h2, mul_zero]
  have hint0 : ∀ x : AdjoinRoot g, ψ x = 0 → IsIntegral ℚ[X] (φ x) → IsIntegral ℚ[X] x := by
    intro x h1 h2
    obtain ⟨p₂, hm, hp⟩ := h2
    exact hint x X p₂ (monic_X) hm (by rw [h1, aeval_X]) (by rw [aeval_def]; exact hp)
  have hint1 : ∀ x : AdjoinRoot g, φ x = 0 → IsIntegral ℚ[X] (ψ x) → IsIntegral ℚ[X] x := by
    intro x h2 h1
    obtain ⟨p₁, hm, hp⟩ := h1
    exact hint x p₁ X hm (monic_X) (by rw [aeval_def]; exact hp) (by rw [h2, aeval_X])
  have hεint : IsIntegral ℚ[X] ε :=
    hint ε (X - 1) X (monic_X_sub_C 1) monic_X
      (by rw [hε1]; simp) (by rw [hε0, aeval_X])
  -- the rings
  let α := ψ.mapIntegralClosure
  let β := φ.mapIntegralClosure
  have hαc : ∀ x, (α x : RatFunc ℚ) = ψ (x : AdjoinRoot g) := fun x => rfl
  have hβc : ∀ x, (β x : AdjoinRoot q) = φ (x : AdjoinRoot g) := fun x => rfl
  have hinjO : ∀ x : integralClosure ℚ[X] (AdjoinRoot g),
      α.toRingHom x = 0 → β.toRingHom x = 0 → x = 0 := by
    intro x h1 h2
    apply Subtype.ext
    apply hinjA
    · exact congrArg Subtype.val h1
    · exact congrArg Subtype.val h2
  let εO : integralClosure ℚ[X] (AdjoinRoot g) := ⟨ε, hεint⟩
  have hεO1 : α εO = 1 := Subtype.ext hε1
  have hεO0 : β εO = 0 := Subtype.ext hε0
  have hlift2 : ∀ s : integralClosure ℚ[X] (AdjoinRoot q),
      ∃ x : integralClosure ℚ[X] (AdjoinRoot g), α x = 0 ∧ β x = s := by
    intro s
    obtain ⟨p, hp⟩ := AdjoinRoot.mk_surjective (s : AdjoinRoot q)
    have h1 : ψ ((1 - ε) * AdjoinRoot.mk g p) = 0 := by
      rw [map_mul, map_sub, map_one, hε1, sub_self, zero_mul]
    have h2 : φ ((1 - ε) * AdjoinRoot.mk g p) = s := by
      rw [map_mul, map_sub, map_one, hε0, sub_zero, one_mul, hφmk, hp]
    refine ⟨⟨_, hint0 _ h1 (by rw [h2]; exact s.2)⟩, Subtype.ext h1, Subtype.ext h2⟩
  have hlift1 : ∀ r : integralClosure ℚ[X] (RatFunc ℚ),
      ∃ x : integralClosure ℚ[X] (AdjoinRoot g), α x = r ∧ β x = 0 := by
    intro r
    have h1 : ψ (ε * AdjoinRoot.of g (r : RatFunc ℚ)) = r := by
      rw [map_mul, hε1, one_mul, hψof]
    have h2 : φ (ε * AdjoinRoot.of g (r : RatFunc ℚ)) = 0 := by
      rw [map_mul, hε0, zero_mul]
    refine ⟨⟨_, hint1 _ h2 (by rw [h1]; exact r.2)⟩, Subtype.ext h1, Subtype.ext h2⟩
  have hlift : ∀ r s, ∃ x : integralClosure ℚ[X] (AdjoinRoot g), α x = r ∧ β x = s := by
    intro r s
    obtain ⟨x₁, h11, h12⟩ := hlift1 r
    obtain ⟨x₂, h21, h22⟩ := hlift2 s
    exact ⟨x₁ + x₂, by rw [map_add, h11, h21, add_zero], by rw [map_add, h12, h22, zero_add]⟩
  have hαs : Function.Surjective α.toRingHom := fun r => by
    obtain ⟨x, hx, -⟩ := hlift r 0
    exact ⟨x, hx⟩
  have hβs : Function.Surjective β.toRingHom := fun s => by
    obtain ⟨x, -, hx⟩ := hlift 0 s
    exact ⟨x, hx⟩
  have hunit : ∀ w : AdjoinRoot g, ψ w ≠ 0 → φ w ≠ 0 → IsUnit w := by
    intro w h1 h2
    obtain ⟨p, hp⟩ := AdjoinRoot.mk_surjective (φ w)⁻¹
    refine isUnit_iff_exists_inv.2 ⟨ε * AdjoinRoot.of g (ψ w)⁻¹ + (1 - ε) * AdjoinRoot.mk g p, ?_⟩
    rw [← sub_eq_zero]
    apply hinjA
    · rw [map_sub, map_mul, map_add, map_mul, map_mul, map_sub, map_one, hε1, hψof, sub_self,
        zero_mul, add_zero, one_mul, mul_inv_cancel₀ h1, sub_self]
    · rw [map_sub, map_mul, map_add, map_mul, map_mul, map_sub, map_one, hε0, hφmk, hp,
        zero_mul, zero_add, sub_zero, one_mul, mul_inv_cancel₀ h2, sub_self]
  -- the first factor is a principal ideal ring
  have hsurj1 : Function.Surjective (algebraMap ℚ[X] (integralClosure ℚ[X] (RatFunc ℚ))) := by
    intro x
    obtain ⟨y, hy⟩ := (IsIntegrallyClosed.isIntegral_iff (R := ℚ[X]) (K := RatFunc ℚ)).1 x.2
    exact ⟨y, Subtype.ext hy⟩
  have : IsPrincipalIdealRing (integralClosure ℚ[X] (RatFunc ℚ)) :=
    IsPrincipalIdealRing.of_surjective _ hsurj1
  have hinj1 : Function.Injective (algebraMap ℚ[X] (integralClosure ℚ[X] (RatFunc ℚ))) :=
    fun r s hrs => IsFractionRing.injective ℚ[X] (RatFunc ℚ) (congrArg Subtype.val hrs)
  let e₁ := RingEquiv.ofBijective (algebraMap ℚ[X] (integralClosure ℚ[X] (RatFunc ℚ)))
    ⟨hinj1, hsurj1⟩
  let α' : integralClosure ℚ[X] (AdjoinRoot g) →+* ℚ[X] := e₁.symm.toRingHom.comp α.toRingHom
  have hαe : ∀ w, α.toRingHom w = e₁ (α' w) := fun w => (e₁.apply_symm_apply _).symm
  have hα' : ∀ w : integralClosure ℚ[X] (AdjoinRoot g),
      ψ (w : AdjoinRoot g) = algebraMap ℚ[X] (RatFunc ℚ) (α' w) := by
    intro w
    have h := congrArg Subtype.val (hαe w)
    exact h
  have hinj' : ∀ w, α' w = 0 → β.toRingHom w = 0 → w = 0 := by
    intro w h1 h2
    apply hinjO w _ h2
    rw [hαe, h1, map_zero]
  have hlift' : ∀ r s, ∃ w, α' w = r ∧ β.toRingHom w = s := by
    intro r s
    obtain ⟨w, h1, h2⟩ := hlift (e₁ r) s
    refine ⟨w, ?_, h2⟩
    change e₁.symm (α.toRingHom w) = r
    have h1' : α.toRingHom w = e₁ r := h1
    rw [h1', e₁.symm_apply_apply]
  have hU : ∀ w : integralClosure ℚ[X] (AdjoinRoot g),
      IsUnit (w : AdjoinRoot g) ↔ (α' w ≠ 0 ∧ β.toRingHom w ≠ 0) := by
    intro w
    constructor
    · intro hw
      refine ⟨fun h0 => ?_, fun h0 => ?_⟩
      · apply (hw.map ψ).ne_zero
        rw [hα', h0, map_zero]
      · apply (hw.map φ).ne_zero
        rw [← hβc]
        exact congrArg Subtype.val h0
    · rintro ⟨h1, h2⟩
      apply hunit
      · rw [hα']
        intro h0
        apply h1
        apply IsFractionRing.injective ℚ[X] (RatFunc ℚ)
        rw [h0, map_zero]
      · rw [← hβc]
        intro h0
        apply h2
        exact Subtype.ext h0
  have hd1 : α' (algebraMap ℚ[X] (integralClosure ℚ[X] (AdjoinRoot g)) d) = d := by
    change e₁.symm (α.toRingHom (algebraMap ℚ[X] (integralClosure ℚ[X] (AdjoinRoot g)) d)) = d
    have hc : α.toRingHom (algebraMap ℚ[X] (integralClosure ℚ[X] (AdjoinRoot g)) d) = e₁ d :=
      α.commutes d
    rw [hc, e₁.symm_apply_apply]
  have hδ1 : α' (algebraMap ℚ[X] (integralClosure ℚ[X] (AdjoinRoot g)) d) ≠ 0 := by
    rw [hd1]; exact hd
  have hδ2 : β.toRingHom (algebraMap ℚ[X] (integralClosure ℚ[X] (AdjoinRoot g)) d) ≠ 0 := by
    intro h
    apply hd
    have hc : β.toRingHom (algebraMap ℚ[X] (integralClosure ℚ[X] (AdjoinRoot g)) d) =
        algebraMap ℚ[X] (integralClosure ℚ[X] (AdjoinRoot q)) d := β.commutes d
    rw [hc] at h
    have h' : algebraMap ℚ[X] (AdjoinRoot q) d = 0 := by
      have := congrArg (fun x : integralClosure ℚ[X] (AdjoinRoot q) => (x : AdjoinRoot q)) h
      simpa using this
    rw [IsScalarTower.algebraMap_apply ℚ[X] (RatFunc ℚ) (AdjoinRoot q)] at h'
    have h'' : algebraMap ℚ[X] (RatFunc ℚ) d = 0 :=
      (map_eq_zero_iff (algebraMap (RatFunc ℚ) (AdjoinRoot q))
        (algebraMap (RatFunc ℚ) (AdjoinRoot q)).injective).mp h'
    exact (map_eq_zero_iff _ (IsFractionRing.injective ℚ[X] (RatFunc ℚ))).mp h''
  exact gen_loc α' β.toRingHom hinj' hlift' (fun w => IsUnit (w : AdjoinRoot g)) hU _ hδ1 hδ2
    S₀ hS₀

end OMA.P_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2

open OMA.P_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2 in
theorem OMA.solution :
    OMA.R_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro P hP g hcard S₀ hS₀ d hd
  have hg : g = X ^ 3 + C (OMA.S_arxiv_2009_08622.genericCurve P).a₄ * X +
      C (OMA.S_arxiv_2009_08622.genericCurve P).a₆ := rfl
  have hmon : g.Monic := by rw [hg]; monicity!
  have hdeg : g.natDegree = 3 := by rw [hg]; compute_degree!
  obtain ⟨e, he⟩ := Multiset.card_eq_one.1 hcard
  have hroot : g.IsRoot e :=
    (mem_roots hmon.ne_zero).1 (by rw [he]; exact Multiset.mem_singleton_self e)
  have hgq : g = (X - C e) * (g /ₘ (X - C e)) :=
    ((mul_divByMonic_eq_iff_isRoot).2 hroot).symm
  have hqm : (g /ₘ (X - C e)).Monic :=
    (monic_X_sub_C e).of_mul_monic_left (by rw [← hgq]; exact hmon)
  have hq2 : (g /ₘ (X - C e)).natDegree = 2 := by
    have h := (monic_X_sub_C e).natDegree_mul hqm
    rw [← hgq, hdeg, natDegree_X_sub_C] at h
    omega
  have hqr : (g /ₘ (X - C e)).roots = 0 := by
    have h := roots_mul (p := X - C e) (q := g /ₘ (X - C e)) (by rw [← hgq]; exact hmon.ne_zero)
    rw [← hgq, he, roots_X_sub_C] at h
    have hc := congrArg Multiset.card h
    rw [Multiset.card_add, Multiset.card_singleton] at hc
    exact Multiset.card_eq_zero.1 (by omega)
  exact core2 g e _ hgq hqm hq2 hqr S₀ hS₀ d hd
