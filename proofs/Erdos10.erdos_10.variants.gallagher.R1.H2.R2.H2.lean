import OMAReductions.R_Erdos10_erdos_10_variants_gallagher_R1_H2_R2
import Mathlib

/- Step Erdos10.erdos_10.variants.gallagher.R1.H2.R2.H2 (Erdős 10, Gallagher variant), Lean 4 / Mathlib.
H2: explicit formula ⇒ short-interval estimate over primitive characters (log-free zero density by the Selberg-sieve zero detector and a Bessel-Schur duality, Landau zero-free region, dyadic assembly).
The modules of the Gallagher development are concatenated below in dependency order, restricted to
the declarations this step uses; each sits in its own section.

Ported code (Apache-2.0), kept with its provenance notes:
  UpLBlock: # Block-series continuation of `L(s, χ)` (ported)
  
  Ported verbatim (namespace renamed) from the merged Apache-2.0 Bombieri–Vinogradov proof
  `ElliottHalberstamConjecture.elliott_halberstam.variants.bombieri_vinogradov.R1.H1.R1.H2.R1.H1`
  (section `BVHeight`, adapted there from kimihiro64/bombieri-vinogradov and PrimeNumberTheoremAnd,
  Apache-2.0).
  
  For a nonprincipal `χ` mod `N`, on `ball (2 + i t) (7/4)`:
  `L(s, χ) = ∑_k ∑_{j mod N} χ(j) (kN + j)^{-s}` with block majorant `(4 + |t|) N² (k+1)^{-5/4}`.
  UpZetaEM: # Euler–Maclaurin series for `(s - 1) ζ(s)` (ported)
  
  Ported verbatim (namespace renamed) from the merged Apache-2.0 proof
  `Erdos32.erdos_32.variants.log_squared` (namespace `OMAHoheisel`, section
  (Polynomial growth of `Z` on `Re s ≥ 1/20`)).
  `En n s = (s-1) n^{-s} + (n+1)^{1-s} - n^{1-s}`, `‖En n s‖ ≤ ‖s-1‖ ‖s‖ n^{-σ-1}`,
  `Sser s = ∑ En (n+1) s = (s - 1) ζ(s) - 1` for `Re s > 1`.
-/

section
open Finset
open scoped BigOperators
namespace Gallagher
lemma log_two_ge_half : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2)) := by
    have := Real.add_one_le_exp (-(1 / 2) : ℝ); linarith only [this]
  have h2 : Real.log (1 / 2) ≤ -(1 / 2) := (Real.log_le_iff_le_exp (by norm_num)).mpr h1
  have h3 : Real.log (1 / 2) = -Real.log 2 := by rw [one_div, Real.log_inv]
  linarith only [h2, h3]
end Gallagher
end
section
open scoped BigOperators Classical
open Finset Real Complex MeasureTheory Filter
namespace Gallagher
lemma natLog_le_two_log {x : ℕ} (hx : 1 ≤ x) : (Nat.log 2 x : ℝ) ≤ 2 * Real.log (x : ℝ) := by
  have hpow : 2 ^ Nat.log 2 x ≤ x := Nat.pow_log_le_self 2 (by omega)
  have hpowR : (2 : ℝ) ^ Nat.log 2 x ≤ (x : ℝ) := by exact_mod_cast hpow
  have hlog : (Nat.log 2 x : ℝ) * Real.log 2 ≤ Real.log (x : ℝ) := by
    have := Real.log_le_log (by positivity) hpowR
    rwa [Real.log_pow] at this
  have h2 := log_two_ge_half
  have hk0 : (0 : ℝ) ≤ Nat.log 2 x := Nat.cast_nonneg _
  nlinarith only [hlog, h2, hk0]
end Gallagher
end
section
open scoped BigOperators Classical
open Finset Real Complex
namespace Gallagher
lemma card_chars (q : ℕ) [NeZero q] :
    ((Finset.univ : Finset (DirichletCharacter ℂ q)).card : ℝ) = (q.totient : ℝ) := by
  rw [Finset.card_univ, ← Nat.card_eq_fintype_card,
    DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q]
end Gallagher
end
section
open scoped BigOperators Classical
open Finset Real Complex MeasureTheory intervalIntegral
namespace Gallagher
noncomputable def shortSum (a : ℕ → ℂ) (x H m : ℕ) : ℂ :=
  ∑ n ∈ Finset.Ico 1 x, if m < n + H ∧ n ≤ m then a n else 0
end Gallagher
end
section
open scoped BigOperators Classical
open Finset Real Complex Filter
namespace Gallagher
noncomputable def shortErr (x H r : ℕ) (χ : DirichletCharacter ℂ r) : ℝ :=
  (1 / (H : ℝ)) * (Finset.range (x + H + 1)).sup' (by simp)
    (fun m => ‖shortSum (fun n => (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod r) -
      (if r = 1 then 1 else 0)) x H m‖)
noncomputable def shortLen (x P r : ℕ) : ℕ := ⌊((r : ℝ) * (x : ℝ)) / (2 * (P : ℝ))⌋₊
end Gallagher
end
section
open scoped BigOperators Classical
open Finset Real
namespace Gallagher
noncomputable def Keta : ℝ := 8 * Real.exp 40 * 66 ^ 16 * (16 * Real.exp 8 + 30 * (Real.exp 22 * 2 ^ 80))
end Gallagher
end
section
open scoped BigOperators Classical
open Finset Real Complex MeasureTheory Filter
namespace Gallagher
lemma poly_aux {u : ℝ} (hu : 4 ≤ u) : (u ^ 2 + 1) * (2 * u) ≤ u ^ 4 := by
  have hu0 : 0 ≤ u := by linarith
  have a : 4 * u ^ 3 ≤ u ^ 4 := by
    have := mul_le_mul_of_nonneg_right hu (pow_nonneg hu0 3)
    calc 4 * u ^ 3 ≤ u * u ^ 3 := this
      _ = u ^ 4 := by ring
  have b : u ≤ u ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
  calc (u ^ 2 + 1) * (2 * u) = 2 * u ^ 3 + 2 * u := by ring
    _ ≤ 2 * u ^ 3 + 2 * u ^ 3 := by linarith only [b]
    _ = 4 * u ^ 3 := by ring
    _ ≤ u ^ 4 := a
lemma eta_threshold {lx θ : ℝ} (hθ : 0 < θ) (hT2 : (Keta / θ ^ 2) ^ 4 ≤ lx) :
    Keta * lx ^ (-(1 / 4 : ℝ)) ≤ θ ^ 2 := by
  have hθ2 : 0 < θ ^ 2 := by positivity
  have hK0 : 0 < Keta := by unfold Keta; positivity
  have ha : 0 < Keta / θ ^ 2 := by positivity
  have hlx0 : 0 < lx := lt_of_lt_of_le (by positivity) hT2
  have h := Real.rpow_le_rpow (by positivity) hT2 (show (0 : ℝ) ≤ 1 / 4 by norm_num)
  have e : ((Keta / θ ^ 2) ^ 4) ^ (1 / 4 : ℝ) = Keta / θ ^ 2 := by
    rw [← Real.rpow_natCast (Keta / θ ^ 2) 4, ← Real.rpow_mul ha.le]
    norm_num
  rw [e] at h
  have hl4 : 0 < lx ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hlx0 _
  rw [Real.rpow_neg hlx0.le, ← div_eq_mul_inv, div_le_iff₀ hl4]
  rw [div_le_iff₀ hθ2] at h
  linarith only [h]
lemma small_threshold {u lx θ P N : ℝ} (hu : 0 ≤ u) (hP0 : 0 ≤ P) (hPu : P ≤ u)
    (hN0 : 0 ≤ N) (hN : N ≤ 2 * lx) (hlP0 : 0 ≤ Real.log P) (hlPu : Real.log P ≤ lx)
    (hlx4 : lx ≤ 4 * u) (hθu : 16384 ≤ θ ^ 2 * u) :
    16 * P ^ 3 * N ^ 2 * Real.log P ^ 2 ≤ θ ^ 2 * (u ^ 4) ^ 2 := by
  have hlx0 : 0 ≤ lx := le_trans hlP0 hlPu
  calc 16 * P ^ 3 * N ^ 2 * Real.log P ^ 2
      ≤ 16 * u ^ 3 * (2 * lx) ^ 2 * lx ^ 2 := by gcongr
    _ = 64 * u ^ 3 * lx ^ 4 := by ring
    _ ≤ 64 * u ^ 3 * (4 * u) ^ 4 := by gcongr
    _ = 16384 * u ^ 7 := by ring
    _ ≤ (θ ^ 2 * u) * u ^ 7 := mul_le_mul_of_nonneg_right hθu (by positivity)
    _ = θ ^ 2 * (u ^ 4) ^ 2 := by ring
lemma err_sizes {x P : ℕ} {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1 / 100) (hPdef : P = ⌊(x : ℝ) ^ θ⌋₊)
    (hT : max (max 6 ((Keta / θ ^ 2) ^ 4)) (65536 / θ ^ 2) ≤ Real.log (x : ℝ)) :
    3 ≤ x ∧ 1 ≤ P ∧ P ≤ x ∧ 2 * (P : ℝ) < (x : ℝ) / (P : ℝ) ∧
    (∀ r ∈ Finset.Icc 1 P, (x : ℝ) ^ (1 / 2 : ℝ) ≤ (shortLen x P r : ℝ)) ∧
    Keta * Real.log x ^ (-(1 / 4 : ℝ)) ≤ θ ^ 2 ∧
    16 * (P : ℝ) ^ 3 * (Nat.log 2 x : ℝ) ^ 2 * Real.log (P : ℝ) ^ 2 ≤ θ ^ 2 * (x : ℝ) ^ 2 := by
  set lx := Real.log (x : ℝ) with hlx
  have hT1 : 6 ≤ lx := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hT
  have hT2 : (Keta / θ ^ 2) ^ 4 ≤ lx := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hT
  have hT3 : 65536 / θ ^ 2 ≤ lx := le_trans (le_max_right _ _) hT
  have hθ2 : 0 < θ ^ 2 := by positivity
  have hθ21 : θ ^ 2 ≤ 1 := by nlinarith
  have hX0 : (0 : ℝ) < x := by
    rcases Nat.eq_zero_or_pos x with h | h
    · exfalso
      have : lx = 0 := by rw [hlx, h]; simp
      linarith
    · exact_mod_cast h
  have hx1 : 1 ≤ x := by
    have : 0 < x := by exact_mod_cast hX0
    omega
  have hXexp : (x : ℝ) = Real.exp lx := (Real.exp_log hX0).symm
  set u : ℝ := Real.exp (lx / 4) with hu
  have hu4 : (x : ℝ) = u ^ 4 := by
    rw [hXexp, hu, ← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hsqrt : (x : ℝ) ^ (1 / 2 : ℝ) = u ^ 2 := by
    rw [Real.rpow_def_of_pos hX0, hu, ← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hlu : lx / 4 + 1 ≤ u := Real.add_one_le_exp _
  have hT3' : 65536 ≤ lx := by
    have : (65536 : ℝ) ≤ 65536 / θ ^ 2 := by rw [le_div_iff₀ hθ2]; linarith only [hθ21]
    linarith only [this, hT3]
  have hu4' : 4 ≤ u := by linarith only [hlu, hT3']
  have hu0 : 0 < u := by linarith only [hu4']
  have huu : 16 ≤ u * u := by
    have := mul_le_mul hu4' hu4' (by norm_num) hu0.le
    linarith only [this]
  have hu4e : u ^ 4 = (u * u) * (u * u) := by ring
  have hu4u : u ≤ u ^ 4 := le_self_pow₀ (by linarith only [hu4']) (by norm_num)
  have hXθ1 : 1 ≤ (x : ℝ) ^ θ := Real.one_le_rpow (by exact_mod_cast hx1) hθ.le
  have hP1 : 1 ≤ P := by rw [hPdef]; exact Nat.le_floor (by rw [Nat.cast_one]; exact hXθ1)
  have hPR : (1 : ℝ) ≤ P := by exact_mod_cast hP1
  have hPu : (P : ℝ) ≤ u := by
    have h1 : (P : ℝ) ≤ (x : ℝ) ^ θ := by rw [hPdef]; exact Nat.floor_le (by positivity)
    refine h1.trans ?_
    rw [Real.rpow_def_of_pos hX0, hu]
    apply Real.exp_le_exp.mpr
    rw [← hlx]
    have := mul_le_mul_of_nonneg_left (show θ ≤ 1 / 4 by linarith only [hθ1])
      (show 0 ≤ lx by linarith only [hT1])
    linarith only [this]
  have hx3 : 3 ≤ x := by
    have : (3 : ℝ) ≤ x := by rw [hu4]; linarith only [hu4u, hu4']
    exact_mod_cast this
  have hPx : P ≤ x := by
    have : (P : ℝ) ≤ x := by rw [hu4]; linarith only [hu4u, hPu]
    exact_mod_cast this
  have hQ : 2 * (P : ℝ) < (x : ℝ) / (P : ℝ) := by
    rw [lt_div_iff₀ (by linarith only [hPR]), hu4, hu4e]
    have hPP : (P : ℝ) * P ≤ u * u := mul_le_mul hPu hPu (by linarith only [hPR]) hu0.le
    have h3 : 2 * (u * u) < (u * u) * (u * u) :=
      mul_lt_mul_of_pos_right (by linarith only [huu]) (by linarith only [huu])
    linarith only [hPP, h3]
  have hH : ∀ r ∈ Finset.Icc 1 P, (x : ℝ) ^ (1 / 2 : ℝ) ≤ (shortLen x P r : ℝ) := by
    intro r hr
    obtain ⟨hr1, -⟩ := Finset.mem_Icc.mp hr
    have hrR : (1 : ℝ) ≤ r := by exact_mod_cast hr1
    have hfl := Nat.lt_floor_add_one (((r : ℝ) * (x : ℝ)) / (2 * (P : ℝ)))
    have hbig : u ^ 2 + 1 ≤ ((r : ℝ) * (x : ℝ)) / (2 * (P : ℝ)) := by
      rw [le_div_iff₀ (by linarith only [hPR])]
      have h1 : (u ^ 2 + 1) * (2 * (P : ℝ)) ≤ (u ^ 2 + 1) * (2 * u) :=
        mul_le_mul_of_nonneg_left (by linarith only [hPu]) (by positivity)
      have h2 := poly_aux hu4'
      have h3 : u ^ 4 ≤ (r : ℝ) * (x : ℝ) := by
        rw [hu4]; exact le_mul_of_one_le_left (by positivity) hrR
      linarith only [h1, h2, h3]
    rw [hsqrt]; unfold shortLen; linarith only [hfl, hbig]
  have heta := eta_threshold hθ hT2
  have hsmall : 16 * (P : ℝ) ^ 3 * (Nat.log 2 x : ℝ) ^ 2 * Real.log (P : ℝ) ^ 2 ≤
      θ ^ 2 * (x : ℝ) ^ 2 := by
    have hlPu : Real.log (P : ℝ) ≤ lx := by
      have h1 : Real.log (P : ℝ) ≤ Real.log u := Real.log_le_log (by linarith only [hPR]) hPu
      rw [hu, Real.log_exp] at h1
      linarith only [h1, hT1]
    have hθu : 16384 ≤ θ ^ 2 * u := by
      have h1 : 16384 / θ ^ 2 ≤ u := by
        have : 16384 / θ ^ 2 = (65536 / θ ^ 2) / 4 := by ring
        linarith only [this, hT3, hlu]
      rw [div_le_iff₀ hθ2] at h1; linarith only [h1]
    rw [hu4]
    exact small_threshold hu0.le (by linarith only [hPR]) hPu (Nat.cast_nonneg _)
      (natLog_le_two_log hx1) (Real.log_nonneg hPR) hlPu (by linarith only [hlu]) hθu
  exact ⟨hx3, hP1, hPx, hQ, hH, heta, hsmall⟩
def ShortIntervalCharStmtK : Prop :=
  ∃ (C c θ₀ : ℝ) (K : ℕ), 0 < C ∧ 0 < c ∧ 0 < θ₀ ∧ θ₀ ≤ 1 / 100 ∧
    ∀ θ : ℝ, 0 < θ → θ ≤ θ₀ →
      ∀ᶠ x : ℕ in atTop,
        let P : ℕ := ⌊(x : ℝ) ^ θ⌋₊
        ∃ E : Finset (Σ r : ℕ, DirichletCharacter ℂ r), E.card ≤ K ∧
          (∀ e ∈ E, 1 < e.1 ∧ e.1 ≤ P ∧ e.2.IsPrimitive ∧ e.2 ^ 2 = 1 ∧
            (1 / θ) ^ 8 ≤ Real.log (e.1 : ℝ)) ∧
          ∑ r ∈ Finset.Icc 1 P,
            ∑ χ ∈ (Finset.univ.filter (fun χ : DirichletCharacter ℂ r =>
                χ.IsPrimitive ∧ (⟨r, χ⟩ : Σ r : ℕ, DirichletCharacter ℂ r) ∉ E)),
              shortErr x (shortLen x P r) r χ ≤ C * Real.exp (-c / θ)
end Gallagher
end
section
open scoped BigOperators Classical
open Finset Real Complex Filter Topology
namespace Gallagher
noncomputable def Lfun {r : ℕ} (χ : DirichletCharacter ℂ r) (s : ℂ) : ℂ :=
  if h : r = 0 then 0 else haveI : NeZero r := ⟨h⟩; DirichletCharacter.LFunction χ s
lemma Lfun_eq {r : ℕ} [NeZero r] (χ : DirichletCharacter ℂ r) : Lfun χ = χ.LFunction := by
  funext s; unfold Lfun; rw [dif_neg (NeZero.ne r)]
noncomputable def zmult {r : ℕ} (χ : DirichletCharacter ℂ r) (ρ : ℂ) : ℕ :=
  max 1 (analyticOrderAt (Lfun χ) ρ).toNat
lemma one_le_zmult {r : ℕ} (χ : DirichletCharacter ℂ r) (ρ : ℂ) : 1 ≤ zmult χ ρ := le_max_left _ _
def ExplicitShortStmt : Prop :=
  ∃ (C A : ℝ), 0 < C ∧ 0 < A ∧ ∀ᶠ x : ℕ in atTop,
    ∀ (r : ℕ) (χ : DirichletCharacter ℂ r) (T H : ℕ), χ.IsPrimitive → 1 ≤ r → r ≤ x →
      2 ≤ T → T ≤ x → (x : ℝ) ^ (1 / 2 : ℝ) ≤ H → H ≤ x →
      ∃ Z : Finset ℂ, (∀ ρ ∈ Z, Lfun χ ρ = 0 ∧ ρ ≠ 1 ∧ 97 / 100 ≤ ρ.re ∧ |ρ.im| ≤ T + 1) ∧
        shortErr x H r χ ≤ 2 * ∑ ρ ∈ Z, (zmult χ ρ : ℝ) * (x : ℝ) ^ (-(1 - ρ.re) / 2) +
          C * (Real.log x ^ 2 * x / ((T : ℝ) * H) + (x : ℝ) ^ (99 / 100 : ℝ) * (T : ℝ) ^ A / H)
def LogFreeDensityStmt : Prop :=
  ∃ (C c : ℝ), 0 < C ∧ 0 < c ∧ ∀ (Q T : ℕ), 2 ≤ Q → 2 ≤ T → ∀ α : ℝ, 24 / 25 ≤ α →
    ∀ Z : (Σ r : ℕ, DirichletCharacter ℂ r) → Finset ℂ,
      (∀ e ρ, ρ ∈ Z e → Lfun e.2 ρ = 0 ∧ ρ ≠ 1 ∧ α ≤ ρ.re ∧ |ρ.im| ≤ T) →
      ∑ r ∈ Finset.Icc 1 Q, ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ r => χ.IsPrimitive),
        ∑ ρ ∈ Z ⟨r, χ⟩, (zmult χ ρ : ℝ) ≤ C * ((Q : ℝ) * T) ^ (c * (1 - α))
def ZeroFreeStmt : Prop :=
  ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ (Q T r : ℕ), 2 ≤ Q → 2 ≤ T → 1 ≤ r → r ≤ Q →
    ∀ χ : DirichletCharacter ℂ r, χ.IsPrimitive → ∀ ρ : ℂ, Lfun χ ρ = 0 → ρ ≠ 1 →
      |ρ.im| ≤ T → 1 - c₀ / Real.log ((Q : ℝ) * T) < ρ.re → χ ^ 2 = 1 ∧ ρ.im = 0
lemma exists_pos_le_finset {ι : Type*} (s : Finset ι) (f : ι → ℝ) (hf : ∀ i ∈ s, 0 < f i) :
    ∃ δ > 0, ∀ i ∈ s, δ ≤ f i := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | insert a s ha ih =>
    obtain ⟨δ, hδ, h⟩ := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    refine ⟨min δ (f a), lt_min hδ (hf a (Finset.mem_insert_self _ _)), ?_⟩
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (h i hi)
lemma zero_gap_one {r : ℕ} (hr : 1 ≤ r) (χ : DirichletCharacter ℂ r) (hχ : χ.IsPrimitive) :
    ∃ δ > 0, ∀ ρ : ℂ, Lfun χ ρ = 0 → ρ ≠ 1 → δ ≤ ‖ρ - 1‖ := by
  have : NeZero r := ⟨by omega⟩
  rw [Lfun_eq]
  by_cases h1 : χ = 1
  ·
    have hr1 : r = 1 := by
      have hc := hχ
      unfold DirichletCharacter.IsPrimitive at hc
      rw [h1, DirichletCharacter.conductor_one] at hc
      omega
    subst hr1
    have hres := riemannZeta_residue_one
    have hev : ∀ᶠ s in 𝓝[≠] (1 : ℂ), (s - 1) * riemannZeta s ≠ 0 :=
      hres.eventually_ne one_ne_zero
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp hev
    refine ⟨δ, hδ, fun ρ hρ hρ1 => ?_⟩
    by_contra hlt
    push Not at hlt
    have hmem : ρ ∈ Metric.ball (1 : ℂ) δ := by rw [Metric.mem_ball, dist_eq_norm]; exact hlt
    have : (ρ - 1) * riemannZeta ρ ≠ 0 := hball ⟨hmem, hρ1⟩
    rw [DirichletCharacter.LFunction_modOne_eq] at hρ
    rw [hρ, mul_zero] at this
    exact this rfl
  · have hcont : ContinuousAt χ.LFunction 1 :=
      (DirichletCharacter.differentiableAt_LFunction χ 1 (Or.inr h1)).continuousAt
    have hne := DirichletCharacter.LFunction_apply_one_ne_zero h1
    have hev : ∀ᶠ s in 𝓝 (1 : ℂ), χ.LFunction s ≠ 0 := hcont.eventually_ne hne
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev
    refine ⟨δ, hδ, fun ρ hρ _ => ?_⟩
    by_contra hlt
    push Not at hlt
    exact hball (by rw [dist_eq_norm]; exact hlt) hρ
theorem small_conductor_gap (B : ℕ) :
    ∃ δ > 0, ∀ r : ℕ, 1 ≤ r → r ≤ B → ∀ χ : DirichletCharacter ℂ r, χ.IsPrimitive →
      ∀ ρ : ℂ, Lfun χ ρ = 0 → ρ ≠ 1 → δ ≤ ‖ρ - 1‖ := by
  set S : Finset (Σ r : ℕ, DirichletCharacter ℂ r) :=
    (Finset.Icc 1 B).sigma (fun r => Finset.univ.filter (fun χ : DirichletCharacter ℂ r => χ.IsPrimitive))
  have hgap : ∀ e ∈ S, ∃ δ > 0, ∀ ρ : ℂ, Lfun e.2 ρ = 0 → ρ ≠ 1 → δ ≤ ‖ρ - 1‖ := by
    intro e he
    rw [Finset.mem_sigma] at he
    exact zero_gap_one (Finset.mem_Icc.mp he.1).1 e.2 (Finset.mem_filter.mp he.2).2
  choose! f hfpos hf using hgap
  obtain ⟨δ, hδ, hle⟩ := exists_pos_le_finset S f hfpos
  refine ⟨δ, hδ, fun r hr1 hrB χ hχ ρ hρ hρ1 => ?_⟩
  have he : (⟨r, χ⟩ : Σ r : ℕ, DirichletCharacter ℂ r) ∈ S := by
    rw [Finset.mem_sigma]
    exact ⟨Finset.mem_Icc.mpr ⟨hr1, hrB⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hχ⟩⟩
  exact (hle _ he).trans (hf _ he ρ hρ hρ1)
end Gallagher
end
section
open scoped BigOperators Classical
open Finset Real
namespace Gallagher
theorem layer_sum {ι : Type*} (S : Finset ι) (w b : ι → ℝ) {𝓛 μ c₀ C₂ c₂ : ℝ}
    (hw : ∀ i ∈ S, 0 ≤ w i) (h𝓛 : 0 < 𝓛) (hc₀ : 0 < c₀) (hc₂ : 0 ≤ c₂) (hμ : c₂ + 1 ≤ μ)
    (hb1 : ∀ i ∈ S, b i ≤ 1 - c₀ / 𝓛) (hb0 : ∀ i ∈ S, 0 ≤ b i)
    (hdens : ∀ j : ℕ, ∑ i ∈ S.filter (fun i => 1 - (c₀ + j + 1) / 𝓛 ≤ b i), w i ≤
      C₂ * Real.exp (c₂ * (c₀ + j + 1))) :
    ∑ i ∈ S, w i * Real.exp (-((1 - b i) * 𝓛) * μ) ≤
      2 * C₂ * Real.exp c₂ * Real.exp (-(c₀ * (μ - c₂))) := by
  set J : ℕ := ⌈𝓛⌉₊ + 1 with hJ
  have hμ0 : 0 ≤ μ := by linarith
  have hpt : ∀ i ∈ S, w i * Real.exp (-((1 - b i) * 𝓛) * μ) ≤
      ∑ j ∈ Finset.range J, Real.exp (-(c₀ + j) * μ) *
        (if 1 - (c₀ + j + 1) / 𝓛 ≤ b i then w i else 0) := by
    intro i hi
    set lam : ℝ := (1 - b i) * 𝓛 with hlam
    have hlam1 : c₀ ≤ lam := by
      have := hb1 i hi
      rw [hlam]
      have h2 : c₀ / 𝓛 ≤ 1 - b i := by linarith
      rwa [div_le_iff₀ h𝓛] at h2
    have hlam2 : lam ≤ 𝓛 := by
      have := hb0 i hi
      rw [hlam]; nlinarith
    set j : ℕ := ⌊lam - c₀⌋₊ with hj
    have hj1 : (j : ℝ) ≤ lam - c₀ := Nat.floor_le (by linarith)
    have hj2 : lam - c₀ < (j : ℝ) + 1 := Nat.lt_floor_add_one _
    have hjJ : j ∈ Finset.range J := by
      rw [Finset.mem_range, hJ]
      have : (j : ℝ) < (⌈𝓛⌉₊ : ℝ) + 1 := by
        have := Nat.le_ceil 𝓛
        linarith
      exact_mod_cast this
    have hcond : 1 - (c₀ + j + 1) / 𝓛 ≤ b i := by
      have h3 : lam ≤ c₀ + j + 1 := by linarith
      rw [hlam] at h3
      have h4 : 1 - b i ≤ (c₀ + j + 1) / 𝓛 := by rw [le_div_iff₀ h𝓛]; exact h3
      linarith
    have hexp : Real.exp (-lam * μ) ≤ Real.exp (-(c₀ + j) * μ) := by
      apply Real.exp_le_exp.mpr
      have : c₀ + j ≤ lam := by linarith
      nlinarith
    have hterm : w i * Real.exp (-lam * μ) ≤
        Real.exp (-(c₀ + j) * μ) * (if 1 - (c₀ + j + 1) / 𝓛 ≤ b i then w i else 0) := by
      rw [if_pos hcond, mul_comm]
      exact mul_le_mul_of_nonneg_right hexp (hw i hi)
    refine hterm.trans ?_
    apply Finset.single_le_sum (f := fun j : ℕ => Real.exp (-(c₀ + j) * μ) *
      (if 1 - (c₀ + j + 1) / 𝓛 ≤ b i then w i else 0)) _ hjJ
    intro k _
    split_ifs
    · exact mul_nonneg (Real.exp_pos _).le (hw i hi)
    · simp
  have hq0 : 0 < Real.exp (-(μ - c₂)) := Real.exp_pos _
  have hq1 : Real.exp (-(μ - c₂)) < 1 := by
    rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by linarith)
  have hq2 : Real.exp (-(μ - c₂)) ≤ 1 / 2 := by
    have h1 : Real.exp (-(μ - c₂)) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
    have h2 : Real.exp (-1) ≤ 1 / 2 := by
      rw [Real.exp_neg, inv_eq_one_div]
      apply one_div_le_one_div_of_le (by norm_num)
      linarith [Real.exp_one_gt_d9]
    linarith
  have hgeom : ∑ j ∈ Finset.range J, Real.exp (-(μ - c₂)) ^ j ≤ 2 := by
    have h := mul_neg_geom_sum (Real.exp (-(μ - c₂))) J
    have hpow : 0 ≤ Real.exp (-(μ - c₂)) ^ J := pow_nonneg hq0.le J
    have hs0 : 0 ≤ ∑ j ∈ Finset.range J, Real.exp (-(μ - c₂)) ^ j :=
      Finset.sum_nonneg fun j _ => pow_nonneg hq0.le j
    nlinarith
  calc ∑ i ∈ S, w i * Real.exp (-((1 - b i) * 𝓛) * μ)
      ≤ ∑ i ∈ S, ∑ j ∈ Finset.range J, Real.exp (-(c₀ + j) * μ) *
          (if 1 - (c₀ + j + 1) / 𝓛 ≤ b i then w i else 0) := Finset.sum_le_sum hpt
    _ = ∑ j ∈ Finset.range J, Real.exp (-(c₀ + j) * μ) *
          ∑ i ∈ S.filter (fun i => 1 - (c₀ + j + 1) / 𝓛 ≤ b i), w i := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_filter, Finset.mul_sum]
    _ ≤ ∑ j ∈ Finset.range J, Real.exp (-(c₀ + j) * μ) * (C₂ * Real.exp (c₂ * (c₀ + j + 1))) :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hdens j) (Real.exp_pos _).le
    _ = C₂ * Real.exp c₂ * Real.exp (-(c₀ * (μ - c₂))) *
          ∑ j ∈ Finset.range J, Real.exp (-(μ - c₂)) ^ j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Real.exp_nat_mul]
        have e : Real.exp (-(c₀ + j) * μ) * (C₂ * Real.exp (c₂ * (c₀ + j + 1))) =
            C₂ * Real.exp (-(c₀ + j) * μ + c₂ * (c₀ + j + 1)) := by
          rw [Real.exp_add]; ring
        have e2 : C₂ * Real.exp c₂ * Real.exp (-(c₀ * (μ - c₂))) * Real.exp (j * -(μ - c₂)) =
            C₂ * Real.exp (c₂ + -(c₀ * (μ - c₂)) + j * -(μ - c₂)) := by
          rw [Real.exp_add, Real.exp_add]; ring
        rw [e, e2]; congr 2; ring
    _ ≤ C₂ * Real.exp c₂ * Real.exp (-(c₀ * (μ - c₂))) * 2 := by
        apply mul_le_mul_of_nonneg_left hgeom
        have : 0 ≤ C₂ := by
          have h := (Finset.sum_nonneg fun i hi => hw i (Finset.mem_filter.mp hi).1).trans (hdens 0)
          exact (mul_nonneg_iff_of_pos_right (Real.exp_pos _)).mp h
        positivity
    _ = 2 * C₂ * Real.exp c₂ * Real.exp (-(c₀ * (μ - c₂))) := by ring
end Gallagher
end
section
open scoped BigOperators Classical
open Finset Real Filter Topology
namespace Gallagher
theorem errors_bound {x P : ℕ} {Ce A : ℝ} (hCe : 0 ≤ Ce) (hP : 1 ≤ P) (hx : 0 < x) (H : ℕ → ℕ)
    (hH : ∀ r ∈ Finset.Icc 1 P, (x : ℝ) / (4 * P) ≤ H r)
    (s : (r : ℕ) → Finset (DirichletCharacter ℂ r)) :
    ∑ r ∈ Finset.Icc 1 P, ∑ _χ ∈ s r, Ce * (Real.log x ^ 2 * x / (((P ^ 4 : ℕ) : ℝ) * H r) +
        (x : ℝ) ^ (99 / 100 : ℝ) * ((P ^ 4 : ℕ) : ℝ) ^ A / H r) ≤
      (P : ℝ) * ((P : ℝ) * (Ce * (4 * P * (Real.log x ^ 2 / ((P ^ 4 : ℕ) : ℝ) +
        (x : ℝ) ^ (99 / 100 : ℝ) * ((P ^ 4 : ℕ) : ℝ) ^ A / x)))) := by
  have hxR : (0 : ℝ) < x := by exact_mod_cast hx
  have hPR : (1 : ℝ) ≤ P := by exact_mod_cast hP
  have hT : (0 : ℝ) < ((P ^ 4 : ℕ) : ℝ) := by positivity
  set B : ℝ := Ce * (4 * P * (Real.log x ^ 2 / ((P ^ 4 : ℕ) : ℝ) +
    (x : ℝ) ^ (99 / 100 : ℝ) * ((P ^ 4 : ℕ) : ℝ) ^ A / x)) with hB
  have hB0 : 0 ≤ B := by positivity
  have hterm : ∀ r ∈ Finset.Icc 1 P, Ce * (Real.log x ^ 2 * x / (((P ^ 4 : ℕ) : ℝ) * H r) +
      (x : ℝ) ^ (99 / 100 : ℝ) * ((P ^ 4 : ℕ) : ℝ) ^ A / H r) ≤ B := by
    intro r hr
    have hHr := hH r hr
    have hH0 : (0 : ℝ) < H r := lt_of_lt_of_le (by positivity) hHr
    have hinv : 1 / (H r : ℝ) ≤ 4 * P / x := by
      rw [div_le_div_iff₀ hH0 hxR]
      rw [div_le_iff₀ (by positivity)] at hHr
      linarith
    have e1 : Real.log x ^ 2 * x / (((P ^ 4 : ℕ) : ℝ) * H r) =
        (Real.log x ^ 2 * x / ((P ^ 4 : ℕ) : ℝ)) * (1 / (H r : ℝ)) := by
      field_simp
    have e2 : (x : ℝ) ^ (99 / 100 : ℝ) * ((P ^ 4 : ℕ) : ℝ) ^ A / H r =
        ((x : ℝ) ^ (99 / 100 : ℝ) * ((P ^ 4 : ℕ) : ℝ) ^ A) * (1 / (H r : ℝ)) := by
      field_simp
    have h1 : (Real.log x ^ 2 * x / ((P ^ 4 : ℕ) : ℝ)) * (1 / (H r : ℝ)) ≤
        (Real.log x ^ 2 * x / ((P ^ 4 : ℕ) : ℝ)) * (4 * P / x) :=
      mul_le_mul_of_nonneg_left hinv (by positivity)
    have h2 : ((x : ℝ) ^ (99 / 100 : ℝ) * ((P ^ 4 : ℕ) : ℝ) ^ A) * (1 / (H r : ℝ)) ≤
        ((x : ℝ) ^ (99 / 100 : ℝ) * ((P ^ 4 : ℕ) : ℝ) ^ A) * (4 * P / x) :=
      mul_le_mul_of_nonneg_left hinv (by positivity)
    rw [e1, e2, hB]
    apply mul_le_mul_of_nonneg_left _ hCe
    have e3 : (Real.log x ^ 2 * x / ((P ^ 4 : ℕ) : ℝ)) * (4 * P / x) +
        ((x : ℝ) ^ (99 / 100 : ℝ) * ((P ^ 4 : ℕ) : ℝ) ^ A) * (4 * P / x) =
        4 * P * (Real.log x ^ 2 / ((P ^ 4 : ℕ) : ℝ) +
          (x : ℝ) ^ (99 / 100 : ℝ) * ((P ^ 4 : ℕ) : ℝ) ^ A / x) := by
      field_simp
    linarith
  calc _ ≤ ∑ r ∈ Finset.Icc 1 P, ∑ χ ∈ s r, B :=
        Finset.sum_le_sum fun r hr => Finset.sum_le_sum fun χ _ => hterm r hr
    _ ≤ ∑ r ∈ Finset.Icc 1 P, (P : ℝ) * B := by
        apply Finset.sum_le_sum; intro r hr
        obtain ⟨hr1, hrP⟩ := Finset.mem_Icc.mp hr
        rw [Finset.sum_const, nsmul_eq_mul]
        apply mul_le_mul_of_nonneg_right _ hB0
        have : NeZero r := ⟨by omega⟩
        have hc : ((s r).card : ℝ) ≤ ((Finset.univ : Finset (DirichletCharacter ℂ r)).card : ℝ) := by
          exact_mod_cast Finset.card_le_univ _
        rw [card_chars r] at hc
        have : (r.totient : ℝ) ≤ P := by exact_mod_cast (Nat.totient_le r).trans hrP
        linarith
    _ = (P : ℝ) * ((P : ℝ) * B) := by
        rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc]; push_cast; ring
theorem errors_tendsto {θ Ce : ℝ} (hθ : 0 < θ) :
    Tendsto (fun y : ℝ => 4 * Ce * (2 * y ^ 2 * Real.exp (-(θ * y)) + Real.exp (-(y / 200))))
      atTop (𝓝 0) := by
  have h1 : Tendsto (fun y : ℝ => (θ * y) ^ 2 * Real.exp (-(θ * y))) atTop (𝓝 0) :=
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp (tendsto_id.const_mul_atTop hθ)
  have h2 : Tendsto (fun y : ℝ => y ^ 2 * Real.exp (-(θ * y))) atTop (𝓝 0) := by
    have := h1.div_const (θ ^ 2)
    rw [zero_div] at this
    refine this.congr fun y => ?_
    field_simp
  have h3 : Tendsto (fun y : ℝ => Real.exp (-(y / 200))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_div_const (by norm_num))
  have := ((h2.const_mul 2).add h3).const_mul (4 * Ce)
  rw [mul_zero, zero_add, mul_zero] at this
  exact this.congr fun y => by ring
theorem zero_sizes {x P : ℕ} {θ M A : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1 / 100) (hM : 3 ≤ M) (hA : 0 < A)
    (hθA : θ * (4 * A + 3) ≤ 1 / 400) (hPdef : P = ⌊(x : ℝ) ^ θ⌋₊)
    (hy : Real.log 2 + M ≤ θ * Real.log x) :
    2 ≤ P ∧ (P : ℝ) ≤ Real.exp (θ * Real.log x) ∧ Real.exp (θ * Real.log x) / 2 ≤ P ∧
    P ^ 4 ≤ x ∧
    (∀ r ∈ Finset.Icc 1 P, (x : ℝ) / (4 * P) ≤ (shortLen x P r : ℝ) ∧ shortLen x P r ≤ x) ∧
    M ≤ Real.log ((P : ℝ) * ((P ^ 4 + 1 : ℕ) : ℝ)) ∧
    Real.log ((P : ℝ) * ((P ^ 4 + 1 : ℕ) : ℝ)) ≤ 6 * (θ * Real.log x) ∧
    (P : ℝ) ^ 3 * (Real.log x ^ 2 / ((P ^ 4 : ℕ) : ℝ) +
        (x : ℝ) ^ (99 / 100 : ℝ) * ((P ^ 4 : ℕ) : ℝ) ^ A / x) ≤
      2 * Real.log x ^ 2 * Real.exp (-(θ * Real.log x)) + Real.exp (-(Real.log x / 200)) := by
  set y := Real.log (x : ℝ) with hydef
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hθy : M ≤ θ * y := by linarith
  have hy0 : 0 < y := by
    have : 0 < θ * y := by linarith
    by_contra h; push Not at h; nlinarith
  have hX0 : (0 : ℝ) < x := by
    rcases Nat.eq_zero_or_pos x with h | h
    · exfalso; rw [hydef, h] at hy0; simp at hy0
    · exact_mod_cast h
  have hXe : (x : ℝ) = Real.exp y := (Real.exp_log hX0).symm
  have hxθ : (x : ℝ) ^ θ = Real.exp (θ * y) := by rw [Real.rpow_def_of_pos hX0, mul_comm]
  have h2 : (2 : ℝ) ≤ Real.exp (θ * y) := by
    have : Real.log 2 ≤ θ * y := by linarith
    calc (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
      _ ≤ Real.exp (θ * y) := Real.exp_le_exp.mpr this
  have hP2 : 2 ≤ P := by
    rw [hPdef]; exact Nat.le_floor (by rw [hxθ]; exact_mod_cast h2)
  have hPR : (2 : ℝ) ≤ P := by exact_mod_cast hP2
  have hPle : (P : ℝ) ≤ Real.exp (θ * y) := by
    rw [hPdef, ← hxθ]; exact Nat.floor_le (by positivity)
  have hPge : Real.exp (θ * y) / 2 ≤ P := by
    have h := Nat.lt_floor_add_one ((x : ℝ) ^ θ)
    rw [← hPdef, hxθ] at h
    linarith
  have hP4 : P ^ 4 ≤ x := by
    have h1 : (P : ℝ) ^ 4 ≤ Real.exp (θ * y) ^ 4 := pow_le_pow_left₀ (by positivity) hPle 4
    have h2' : Real.exp (θ * y) ^ 4 ≤ (x : ℝ) := by
      rw [← Real.exp_nat_mul, hXe]; apply Real.exp_le_exp.mpr; push_cast; nlinarith
    exact_mod_cast h1.trans h2'
  have hx4P : 4 * (P : ℝ) ≤ x := by
    have h4 : Real.log 4 ≤ 2 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      have := Real.add_one_le_exp 1
      have h' : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
      rw [h']; nlinarith [Real.exp_one_gt_d9]
    have hyθ : θ * y + Real.log 4 ≤ y := by nlinarith
    calc 4 * (P : ℝ) ≤ 4 * Real.exp (θ * y) := by linarith
      _ = Real.exp (θ * y + Real.log 4) := by rw [Real.exp_add, Real.exp_log (by norm_num)]; ring
      _ ≤ Real.exp y := Real.exp_le_exp.mpr hyθ
      _ = x := hXe.symm
  have hshort : ∀ r ∈ Finset.Icc 1 P, (x : ℝ) / (4 * P) ≤ (shortLen x P r : ℝ) ∧ shortLen x P r ≤ x := by
    intro r hr
    obtain ⟨hr1, hrP⟩ := Finset.mem_Icc.mp hr
    have hrR : (1 : ℝ) ≤ r := by exact_mod_cast hr1
    have hrP' : (r : ℝ) ≤ P := by exact_mod_cast hrP
    have hP0 : (0 : ℝ) < P := by linarith
    constructor
    · have hfl := Nat.lt_floor_add_one (((r : ℝ) * (x : ℝ)) / (2 * (P : ℝ)))
      have hge : (x : ℝ) / (2 * P) ≤ ((r : ℝ) * (x : ℝ)) / (2 * (P : ℝ)) := by
        apply div_le_div_of_nonneg_right _ (by positivity); nlinarith
      have h1 : 1 ≤ (x : ℝ) / (4 * P) := by rw [le_div_iff₀ (by positivity)]; linarith
      have e : (x : ℝ) / (2 * P) = 2 * ((x : ℝ) / (4 * P)) := by field_simp; ring
      unfold shortLen; linarith
    · have hle := Nat.floor_le (show (0 : ℝ) ≤ ((r : ℝ) * (x : ℝ)) / (2 * (P : ℝ)) by positivity)
      have h1 : ((r : ℝ) * (x : ℝ)) / (2 * (P : ℝ)) ≤ x := by
        rw [div_le_iff₀ (by positivity)]; nlinarith
      have : (shortLen x P r : ℝ) ≤ x := by unfold shortLen; linarith
      exact_mod_cast this
  have hPP : (P : ℝ) ≤ (P : ℝ) * ((P ^ 4 + 1 : ℕ) : ℝ) := by
    have : (1 : ℝ) ≤ ((P ^ 4 + 1 : ℕ) : ℝ) := by push_cast; nlinarith [pow_nonneg (show (0:ℝ) ≤ P by linarith) 4]
    nlinarith
  have hL1 : M ≤ Real.log ((P : ℝ) * ((P ^ 4 + 1 : ℕ) : ℝ)) := by
    have h1 : Real.log (Real.exp (θ * y) / 2) ≤ Real.log P := Real.log_le_log (by positivity) hPge
    rw [Real.log_div (Real.exp_pos _).ne' (by norm_num), Real.log_exp] at h1
    have h2' := Real.log_le_log (by linarith) hPP
    linarith
  have hL2 : Real.log ((P : ℝ) * ((P ^ 4 + 1 : ℕ) : ℝ)) ≤ 6 * (θ * y) := by
    have hle : (P : ℝ) * ((P ^ 4 + 1 : ℕ) : ℝ) ≤ 2 * (P : ℝ) ^ 5 := by
      push_cast
      have : (1 : ℝ) ≤ (P : ℝ) ^ 4 := one_le_pow₀ (by linarith)
      nlinarith
    have h1 := Real.log_le_log (by positivity) hle
    have h5 : Real.log (2 * (P : ℝ) ^ 5) = Real.log 2 + 5 * Real.log P := by
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; push_cast; ring
    have h3 : Real.log P ≤ θ * y := by
      have := Real.log_le_log (by linarith) hPle
      rwa [Real.log_exp] at this
    linarith
  have herr : (P : ℝ) ^ 3 * (Real.log x ^ 2 / ((P ^ 4 : ℕ) : ℝ) +
        (x : ℝ) ^ (99 / 100 : ℝ) * ((P ^ 4 : ℕ) : ℝ) ^ A / x) ≤
      2 * Real.log x ^ 2 * Real.exp (-(θ * Real.log x)) + Real.exp (-(Real.log x / 200)) := by
    rw [← hydef]
    have hP0 : (0 : ℝ) < P := by linarith
    have hcast : ((P ^ 4 : ℕ) : ℝ) = (P : ℝ) ^ 4 := by push_cast; ring
    rw [hcast]
    have e1 : (P : ℝ) ^ 3 * (y ^ 2 / (P : ℝ) ^ 4) = y ^ 2 / P := by field_simp
    have h1 : y ^ 2 / (P : ℝ) ≤ 2 * y ^ 2 * Real.exp (-(θ * y)) := by
      rw [div_le_iff₀ hP0, Real.exp_neg]
      have : y ^ 2 * 2 * (Real.exp (θ * y))⁻¹ * Real.exp (θ * y) = 2 * y ^ 2 := by
        field_simp
      nlinarith [sq_nonneg y, Real.exp_pos (θ * y), inv_pos.mpr (Real.exp_pos (θ * y))]
    have hpow : ((P : ℝ) ^ 4) ^ A ≤ Real.exp (4 * A * (θ * y)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hP0.le]
      calc (P : ℝ) ^ ((4 : ℕ) * A) ≤ Real.exp (θ * y) ^ ((4 : ℕ) * A) :=
            Real.rpow_le_rpow hP0.le hPle (by positivity)
        _ = Real.exp (4 * A * (θ * y)) := by
            rw [← Real.exp_mul]; congr 1; push_cast; ring
    have hP3 : (P : ℝ) ^ 3 ≤ Real.exp (3 * (θ * y)) := by
      calc (P : ℝ) ^ 3 ≤ Real.exp (θ * y) ^ 3 := pow_le_pow_left₀ hP0.le hPle 3
        _ = Real.exp (3 * (θ * y)) := by rw [← Real.exp_nat_mul]; norm_num
    have hx99 : (x : ℝ) ^ (99 / 100 : ℝ) / x = Real.exp (-(y / 100)) := by
      rw [Real.rpow_def_of_pos hX0, ← hydef, hXe, ← Real.exp_sub]; congr 1; ring
    have h2' : (P : ℝ) ^ 3 * ((x : ℝ) ^ (99 / 100 : ℝ) * ((P : ℝ) ^ 4) ^ A / x) ≤
        Real.exp (-(y / 200)) := by
      have e : (P : ℝ) ^ 3 * ((x : ℝ) ^ (99 / 100 : ℝ) * ((P : ℝ) ^ 4) ^ A / x) =
          (P : ℝ) ^ 3 * ((P : ℝ) ^ 4) ^ A * ((x : ℝ) ^ (99 / 100 : ℝ) / x) := by ring
      rw [e, hx99]
      calc (P : ℝ) ^ 3 * ((P : ℝ) ^ 4) ^ A * Real.exp (-(y / 100))
          ≤ Real.exp (3 * (θ * y)) * Real.exp (4 * A * (θ * y)) * Real.exp (-(y / 100)) := by
            gcongr
        _ = Real.exp (θ * y * (4 * A + 3) - y / 100) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp (-(y / 200)) := by
            apply Real.exp_le_exp.mpr
            have : θ * y * (4 * A + 3) ≤ y / 400 := by
              have := mul_le_mul_of_nonneg_left hθA hy0.le
              nlinarith
            linarith
    rw [mul_add, e1]
    linarith
  exact ⟨hP2, hPle, hPge, hP4, hshort, hL1, hL2, herr⟩
end Gallagher
end
section
open scoped BigOperators Classical
open Finset Real Filter Topology
namespace Gallagher
abbrev ChIdx := Σ r : ℕ, DirichletCharacter ℂ r
noncomputable def primFam (P : ℕ) : Finset ChIdx :=
  (Finset.Icc 1 P).sigma (fun r => Finset.univ.filter (fun χ : DirichletCharacter ℂ r => χ.IsPrimitive))
lemma sum_sigma_filter {ι : Type*} {κ : ι → Type*} (s : Finset ι) (t : (i : ι) → Finset (κ i))
    (p : (Σ i, κ i) → Prop) (f : (Σ i, κ i) → ℝ) :
    ∑ x ∈ (s.sigma t).filter p, f x = ∑ i ∈ s, ∑ k ∈ (t i).filter (fun k => p ⟨i, k⟩), f ⟨i, k⟩ := by
  rw [Finset.sum_filter, Finset.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_filter]
theorem band_count {C₂ c₂ : ℝ} (hc₂ : 0 ≤ c₂)
    (hDen : ∀ (Q T : ℕ), 2 ≤ Q → 2 ≤ T → ∀ α : ℝ, 24 / 25 ≤ α →
      ∀ Z : ChIdx → Finset ℂ,
        (∀ e ρ, ρ ∈ Z e → Lfun e.2 ρ = 0 ∧ ρ ≠ 1 ∧ α ≤ ρ.re ∧ |ρ.im| ≤ T) →
        ∑ r ∈ Finset.Icc 1 Q, ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ r => χ.IsPrimitive),
          ∑ ρ ∈ Z ⟨r, χ⟩, (zmult χ ρ : ℝ) ≤ C₂ * ((Q : ℝ) * T) ^ (c₂ * (1 - α)))
    {P T : ℕ} (hP : 2 ≤ P) (hT : 2 ≤ T) (Zf : ChIdx → Finset ℂ)
    (hZ : ∀ e ρ, ρ ∈ Zf e → Lfun e.2 ρ = 0 ∧ ρ ≠ 1 ∧ 97 / 100 ≤ ρ.re ∧ |ρ.im| ≤ T)
    (F' : Finset ChIdx) (hF' : F' ⊆ primFam P) (a : ℝ) :
    ∑ i ∈ (F'.sigma Zf).filter (fun i => 1 - a ≤ i.2.re), (zmult i.1.2 i.2 : ℝ) ≤
      C₂ * ((P : ℝ) * T) ^ (c₂ * a) := by
  set α' : ℝ := max (1 - a) (24 / 25) with hα'
  set Z' : ChIdx → Finset ℂ := fun e => (Zf e).filter (fun ρ => 1 - a ≤ ρ.re) with hZ'
  have hZ'h : ∀ e ρ, ρ ∈ Z' e → Lfun e.2 ρ = 0 ∧ ρ ≠ 1 ∧ α' ≤ ρ.re ∧ |ρ.im| ≤ T := by
    intro e ρ hρ
    obtain ⟨hρ1, hρ2⟩ := Finset.mem_filter.mp hρ
    obtain ⟨h1, h2, h3, h4⟩ := hZ e ρ hρ1
    exact ⟨h1, h2, max_le hρ2 (by linarith), h4⟩
  have hden := hDen P T hP hT α' (le_max_right _ _) Z' hZ'h
  have hbase : (1 : ℝ) ≤ (P : ℝ) * T := by
    have : (2 : ℝ) ≤ P := by exact_mod_cast hP
    have : (2 : ℝ) ≤ T := by exact_mod_cast hT
    nlinarith
  have hexp : c₂ * (1 - α') ≤ c₂ * a := by
    apply mul_le_mul_of_nonneg_left _ hc₂
    have := le_max_left (1 - a) (24 / 25 : ℝ); linarith
  have hC₂ : 0 ≤ C₂ := by
    have h0 : (0 : ℝ) ≤ ∑ r ∈ Finset.Icc 1 P, ∑ χ ∈ Finset.univ.filter
        (fun χ : DirichletCharacter ℂ r => χ.IsPrimitive), ∑ ρ ∈ Z' ⟨r, χ⟩, (zmult χ ρ : ℝ) := by
      positivity
    exact (mul_nonneg_iff_of_pos_right (Real.rpow_pos_of_pos (by linarith) _)).mp (h0.trans hden)
  calc ∑ i ∈ (F'.sigma Zf).filter (fun i => 1 - a ≤ i.2.re), (zmult i.1.2 i.2 : ℝ)
      = ∑ e ∈ F', ∑ ρ ∈ Z' e, (zmult e.2 ρ : ℝ) := by
        rw [sum_sigma_filter]
    _ ≤ ∑ e ∈ primFam P, ∑ ρ ∈ Z' e, (zmult e.2 ρ : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hF' fun e _ _ => by positivity
    _ = ∑ r ∈ Finset.Icc 1 P, ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ r => χ.IsPrimitive),
          ∑ ρ ∈ Z' ⟨r, χ⟩, (zmult χ ρ : ℝ) := by
        rw [primFam, Finset.sum_sigma]
    _ ≤ C₂ * ((P : ℝ) * T) ^ (c₂ * (1 - α')) := hden
    _ ≤ C₂ * ((P : ℝ) * T) ^ (c₂ * a) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hbase hexp) hC₂
lemma rpow_div_log_eq {B s : ℝ} (hB : 0 < B) (hL : Real.log B ≠ 0) :
    B ^ (s / Real.log B) = Real.exp s := by
  rw [Real.rpow_def_of_pos hB]; congr 1; field_simp
theorem exc_props {P B : ℕ} {θ δ c₀ c₀' : ℝ} (hP2 : 2 ≤ P)
    (hZF : ∀ (Q T r : ℕ), 2 ≤ Q → 2 ≤ T → 1 ≤ r → r ≤ Q →
      ∀ χ : DirichletCharacter ℂ r, χ.IsPrimitive → ∀ ρ : ℂ, Lfun χ ρ = 0 → ρ ≠ 1 →
        |ρ.im| ≤ T → 1 - c₀' / Real.log ((Q : ℝ) * T) < ρ.re → χ ^ 2 = 1 ∧ ρ.im = 0)
    (hc₀ : 0 ≤ c₀) (hc₀le : c₀ ≤ c₀') (hδ : 0 < δ)
    (h𝓛δ : c₀ / δ < Real.log ((P : ℝ) * ((P ^ 4 + 1 : ℕ) : ℝ)))
    (hgap : ∀ r : ℕ, 1 ≤ r → r ≤ B → ∀ χ : DirichletCharacter ℂ r, χ.IsPrimitive →
      ∀ ρ : ℂ, Lfun χ ρ = 0 → ρ ≠ 1 → δ ≤ ‖ρ - 1‖)
    (hB : Real.exp ((1 / θ) ^ 8) ≤ B)
    {e : ChIdx} (heF : e ∈ primFam P) {ρ : ℂ} (hρ0 : Lfun e.2 ρ = 0) (hρ1 : ρ ≠ 1)
    (hρim : |ρ.im| ≤ ((P ^ 4 + 1 : ℕ) : ℝ))
    (hρre : 1 - c₀ / Real.log ((P : ℝ) * ((P ^ 4 + 1 : ℕ) : ℝ)) < ρ.re) :
    1 < e.1 ∧ e.1 ≤ P ∧ e.2.IsPrimitive ∧ e.2 ^ 2 = 1 ∧ (1 / θ) ^ 8 ≤ Real.log (e.1 : ℝ) := by
  set 𝓛 := Real.log ((P : ℝ) * ((P ^ 4 + 1 : ℕ) : ℝ)) with h𝓛
  rw [primFam, Finset.mem_sigma] at heF
  obtain ⟨hr, hχ⟩ := heF
  obtain ⟨hr1, hrP⟩ := Finset.mem_Icc.mp hr
  have hprim := (Finset.mem_filter.mp hχ).2
  have h𝓛0 : 0 < 𝓛 := lt_of_le_of_lt (by positivity) h𝓛δ
  have hre' : 1 - c₀' / 𝓛 < ρ.re := by
    have : c₀ / 𝓛 ≤ c₀' / 𝓛 := div_le_div_of_nonneg_right hc₀le h𝓛0.le
    linarith
  obtain ⟨hsq, him⟩ := hZF P (P ^ 4 + 1) e.1 hP2 (by have := Nat.one_le_two_pow (n := 0); nlinarith [Nat.pow_le_pow_left hP2 4]) hr1 hrP e.2 hprim ρ hρ0 hρ1 hρim hre'
  have hlt1 : ρ.re < 1 := by
    by_contra hge
    push Not at hge
    have : NeZero e.1 := ⟨by omega⟩
    rw [Lfun_eq] at hρ0
    exact DirichletCharacter.LFunction_ne_zero_of_one_le_re e.2 (Or.inr hρ1) hge hρ0
  have hnorm : ‖ρ - 1‖ < δ := by
    have h1 := Complex.norm_le_abs_re_add_abs_im (ρ - 1)
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, him, sub_zero,
      abs_zero, add_zero] at h1
    have h2 : |ρ.re - 1| = 1 - ρ.re := by rw [abs_sub_comm]; exact abs_of_nonneg (by linarith)
    have h3 : c₀ / 𝓛 < δ := by
      rw [div_lt_iff₀ h𝓛0]
      have := (div_lt_iff₀ hδ).mp h𝓛δ
      linarith
    linarith
  have hBr : B < e.1 := by
    by_contra hle
    push Not at hle
    have := hgap e.1 hr1 hle e.2 hprim ρ hρ0 hρ1
    linarith
  have hB1 : 1 ≤ B := by
    have : (1 : ℝ) ≤ B := le_trans (Real.one_le_exp (by positivity)) hB
    exact_mod_cast this
  refine ⟨by omega, hrP, hprim, hsq, ?_⟩
  have hBR : Real.exp ((1 / θ) ^ 8) ≤ (e.1 : ℝ) :=
    hB.trans (by exact_mod_cast hBr.le)
  have := Real.log_le_log (Real.exp_pos _) hBR
  rwa [Real.log_exp] at this
theorem shortIntervalK_of_zeros (h1 : ExplicitShortStmt) (h2 : LogFreeDensityStmt)
    (h3 : ZeroFreeStmt) : ShortIntervalCharStmtK := by
  obtain ⟨Ce, A, hCe, hA, hEx⟩ := h1
  obtain ⟨C₂, c₂, hC₂, hc₂, hDen⟩ := h2
  obtain ⟨c₀', hc₀', hZF⟩ := h3
  set c₀ : ℝ := min c₀' 1 with hc₀def
  have hc₀ : 0 < c₀ := lt_min hc₀' one_pos
  have hc₀le : c₀ ≤ c₀' := min_le_left _ _
  refine ⟨4 * C₂ * Real.exp c₂ + 1, c₀ / 24,
    min (1 / 100) (min (1 / (24 * (c₂ + 1))) (1 / (400 * (4 * A + 3)))),
    ⌈C₂ * Real.exp (c₂ * c₀)⌉₊, by positivity, by positivity, by positivity, min_le_left _ _, ?_⟩
  intro θ hθ hθle
  have hθ1 : θ ≤ 1 / 100 := hθle.trans (min_le_left _ _)
  have hθc : θ * (24 * (c₂ + 1)) ≤ 1 := by
    have h := hθle.trans ((min_le_right _ _).trans (min_le_left _ _))
    rwa [le_div_iff₀ (by positivity)] at h
  have hθA : θ * (4 * A + 3) ≤ 1 / 400 := by
    have h := hθle.trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ (by positivity)] at h; linarith
  set B : ℕ := ⌈Real.exp ((1 / θ) ^ 8)⌉₊ with hBdef
  obtain ⟨δ, hδ, hgap⟩ := small_conductor_gap B
  set M : ℝ := max 100 (c₀ / δ + 1) with hM
  set Ts : ℝ := max (max 6 ((Keta / θ ^ 2) ^ 4)) (65536 / θ ^ 2) with hTs
  have hev_y : ∀ᶠ y : ℝ in atTop, Ts ≤ y ∧ Real.log 2 + M ≤ θ * y ∧
      4 * Ce * (2 * y ^ 2 * Real.exp (-(θ * y)) + Real.exp (-(y / 200))) <
        Real.exp (-(c₀ / 24) / θ) := by
    filter_upwards [eventually_ge_atTop Ts, eventually_ge_atTop ((Real.log 2 + M) / θ),
      (errors_tendsto (Ce := Ce) hθ).eventually (gt_mem_nhds (Real.exp_pos (-(c₀ / 24) / θ)))]
      with y hy1 hy2 hy3
    refine ⟨hy1, ?_, hy3⟩
    rw [div_le_iff₀ hθ] at hy2; linarith
  have hev_x : ∀ᶠ x : ℕ in atTop, Ts ≤ Real.log x ∧ Real.log 2 + M ≤ θ * Real.log x ∧
      4 * Ce * (2 * Real.log x ^ 2 * Real.exp (-(θ * Real.log x)) +
        Real.exp (-(Real.log x / 200))) < Real.exp (-(c₀ / 24) / θ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually hev_y
  filter_upwards [hEx, hev_x] with x hExx hx
  obtain ⟨hTsx, hMx, herrx⟩ := hx
  dsimp only
  set P : ℕ := ⌊(x : ℝ) ^ θ⌋₊ with hPdef
  have hM3 : (3 : ℝ) ≤ M := le_trans (by norm_num) (le_max_left _ _)
  obtain ⟨hP2, -, -, hP4, hshort, hL1, hL2, herr⟩ := zero_sizes hθ hθ1 hM3 hA hθA hPdef hMx
  obtain ⟨-, -, hPx, -, hHsq, -, -⟩ := err_sizes hθ hθ1 hPdef hTsx
  set 𝓛 : ℝ := Real.log ((P : ℝ) * ((P ^ 4 + 1 : ℕ) : ℝ)) with h𝓛
  have h𝓛100 : 100 ≤ 𝓛 := le_trans (le_max_left _ _) hL1
  have h𝓛δ : c₀ / δ < 𝓛 := by have := le_max_right 100 (c₀ / δ + 1); linarith
  have h𝓛0 : 0 < 𝓛 := by linarith
  have hT2 : 2 ≤ P ^ 4 := le_trans hP2 (Nat.le_self_pow (by norm_num) P)
  have hT2' : 2 ≤ P ^ 4 + 1 := by omega
  have hbase0 : (0 : ℝ) < (P : ℝ) * ((P ^ 4 + 1 : ℕ) : ℝ) := by
    have : (2 : ℝ) ≤ P := by exact_mod_cast hP2
    positivity
  have hrpow : ∀ t : ℝ, ((P : ℝ) * ((P ^ 4 + 1 : ℕ) : ℝ)) ^ (c₂ * (t / 𝓛)) = Real.exp (c₂ * t) := by
    intro t
    rw [show c₂ * (t / 𝓛) = (c₂ * t) / 𝓛 by ring]
    exact rpow_div_log_eq hbase0 h𝓛0.ne'
  choose Zc hZc using hExx
  have hrx : ∀ r ∈ Finset.Icc 1 P, r ≤ x := fun r hr => (Finset.mem_Icc.mp hr).2.trans hPx
  let Zf : ChIdx → Finset ℂ := fun e => if h : e.2.IsPrimitive ∧ e.1 ∈ Finset.Icc 1 P then
      Zc e.1 e.2 (P ^ 4) (shortLen x P e.1) h.1 (Finset.mem_Icc.mp h.2).1 (hrx _ h.2) hT2 hP4
        (hHsq _ h.2) (hshort _ h.2).2 else ∅
  have hZf : ∀ e (h : e.2.IsPrimitive ∧ e.1 ∈ Finset.Icc 1 P),
      (∀ ρ ∈ Zf e, Lfun e.2 ρ = 0 ∧ ρ ≠ 1 ∧ 97 / 100 ≤ ρ.re ∧ |ρ.im| ≤ ((P ^ 4 : ℕ) : ℝ) + 1) ∧
      shortErr x (shortLen x P e.1) e.1 e.2 ≤
        2 * ∑ ρ ∈ Zf e, (zmult e.2 ρ : ℝ) * (x : ℝ) ^ (-(1 - ρ.re) / 2) +
          Ce * (Real.log x ^ 2 * x / (((P ^ 4 : ℕ) : ℝ) * (shortLen x P e.1 : ℝ)) +
            (x : ℝ) ^ (99 / 100 : ℝ) * ((P ^ 4 : ℕ) : ℝ) ^ A / (shortLen x P e.1 : ℝ)) := by
    intro e h
    have := hZc e.1 e.2 (P ^ 4) (shortLen x P e.1) h.1 (Finset.mem_Icc.mp h.2).1 (hrx _ h.2) hT2 hP4
      (hHsq _ h.2) (hshort _ h.2).2
    simp only [Zf, dif_pos h]
    exact this
  have hZf1 : ∀ e ρ, ρ ∈ Zf e → Lfun e.2 ρ = 0 ∧ ρ ≠ 1 ∧ 97 / 100 ≤ ρ.re ∧
      |ρ.im| ≤ ((P ^ 4 + 1 : ℕ) : ℝ) := by
    intro e ρ hρ
    by_cases h : e.2.IsPrimitive ∧ e.1 ∈ Finset.Icc 1 P
    · obtain ⟨ha, hb, hc, hd⟩ := (hZf e h).1 ρ hρ
      refine ⟨ha, hb, hc, ?_⟩
      push_cast at hd ⊢; linarith
    · simp only [Zf, dif_neg h] at hρ
      exact absurd hρ (Finset.notMem_empty _)
  set E : Finset ChIdx := (primFam P).filter (fun e => ∃ ρ ∈ Zf e, 1 - c₀ / 𝓛 < ρ.re) with hE
  refine ⟨E, ?_, ?_, ?_⟩
  ·
    have hcnt : (E.card : ℝ) ≤
        ∑ i ∈ (E.sigma Zf).filter (fun i => 1 - c₀ / 𝓛 ≤ i.2.re), (zmult i.1.2 i.2 : ℝ) := by
      rw [sum_sigma_filter, Finset.card_eq_sum_ones, Nat.cast_sum]
      apply Finset.sum_le_sum
      intro e he
      obtain ⟨-, ρ, hρ, hρre⟩ := Finset.mem_filter.mp he
      have hmem : ρ ∈ (Zf e).filter (fun k => 1 - c₀ / 𝓛 ≤ k.re) :=
        Finset.mem_filter.mpr ⟨hρ, hρre.le⟩
      calc ((1 : ℕ) : ℝ) ≤ (zmult e.2 ρ : ℝ) := by exact_mod_cast one_le_zmult e.2 ρ
        _ ≤ ∑ k ∈ (Zf e).filter (fun k => 1 - c₀ / 𝓛 ≤ k.re), (zmult e.2 k : ℝ) :=
          Finset.single_le_sum (f := fun k => (zmult e.2 k : ℝ)) (fun k _ => by positivity) hmem
    have hband := band_count hc₂.le hDen hP2 hT2' Zf hZf1 E (Finset.filter_subset _ _) (c₀ / 𝓛)
    rw [hrpow] at hband
    have : (E.card : ℝ) ≤ (⌈C₂ * Real.exp (c₂ * c₀)⌉₊ : ℝ) :=
      (hcnt.trans hband).trans (Nat.le_ceil _)
    exact_mod_cast this
  ·
    intro e he
    obtain ⟨heF, ρ, hρ, hρre⟩ := Finset.mem_filter.mp he
    obtain ⟨ha, hb, -, hd⟩ := hZf1 e ρ hρ
    exact exc_props hP2 hZF hc₀.le hc₀le hδ h𝓛δ hgap (Nat.le_ceil _) heF ha hb hd hρre
  ·
    set F' : Finset ChIdx := (primFam P).filter (fun e => e ∉ E) with hF'
    have hF'eq : (Finset.Icc 1 P).sigma (fun r => Finset.univ.filter (fun χ : DirichletCharacter ℂ r =>
        χ.IsPrimitive ∧ (⟨r, χ⟩ : ChIdx) ∉ E)) = F' := by
      ext ⟨r, χ⟩
      simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and, hF', primFam]
      tauto
    have hsumF' : ∀ g : ChIdx → ℝ, ∑ r ∈ Finset.Icc 1 P, ∑ χ ∈ Finset.univ.filter
        (fun χ : DirichletCharacter ℂ r => χ.IsPrimitive ∧ (⟨r, χ⟩ : ChIdx) ∉ E), g ⟨r, χ⟩ =
        ∑ e ∈ F', g e := by
      intro g; rw [← hF'eq, Finset.sum_sigma]
    have hF'mem : ∀ e ∈ F', e.2.IsPrimitive ∧ e.1 ∈ Finset.Icc 1 P := by
      intro e he
      have h := (Finset.mem_filter.mp he).1
      rw [primFam, Finset.mem_sigma] at h
      exact ⟨(Finset.mem_filter.mp h.2).2, h.1⟩
    set Err : ChIdx → ℝ := fun e => Ce * (Real.log x ^ 2 * x / (((P ^ 4 : ℕ) : ℝ) * (shortLen x P e.1 : ℝ)) +
      (x : ℝ) ^ (99 / 100 : ℝ) * ((P ^ 4 : ℕ) : ℝ) ^ A / (shortLen x P e.1 : ℝ)) with hErr
    set Zs : ChIdx → ℝ := fun e => ∑ ρ ∈ Zf e, (zmult e.2 ρ : ℝ) * (x : ℝ) ^ (-(1 - ρ.re) / 2) with hZs
    have hstep1 : ∑ r ∈ Finset.Icc 1 P, ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ r =>
        χ.IsPrimitive ∧ (⟨r, χ⟩ : ChIdx) ∉ E), shortErr x (shortLen x P r) r χ ≤
        2 * ∑ e ∈ F', Zs e + ∑ e ∈ F', Err e := by
      rw [hsumF' (fun e => shortErr x (shortLen x P e.1) e.1 e.2), Finset.mul_sum,
        ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun e he => (hZf e (hF'mem e he)).2
    have hX0 : (0 : ℝ) < x := by
      have : 0 < θ * Real.log x := by have := Real.log_pos (show (1:ℝ) < 2 by norm_num); linarith
      have hl : 0 < Real.log x := by
        by_contra hc; push Not at hc; nlinarith
      by_contra hc; push Not at hc
      have : (x : ℝ) = 0 := le_antisymm hc (Nat.cast_nonneg _)
      rw [this, Real.log_zero] at hl; exact lt_irrefl _ hl
    set μ : ℝ := Real.log x / (2 * 𝓛) with hμ
    have hlx : 0 < θ * Real.log x := by have := Real.log_pos (show (1:ℝ) < 2 by norm_num); linarith
    have hμ12 : 1 / (12 * θ) ≤ μ := by
      rw [hμ, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have hc₂24 : c₂ + 1 ≤ 1 / (24 * θ) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    have h2412 : 1 / (24 * θ) ≤ 1 / (12 * θ) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    have hμc₂ : c₂ + 1 ≤ μ := by linarith
    have hμ24 : 1 / (24 * θ) ≤ μ - c₂ := by
      have e : 1 / (12 * θ) = 2 * (1 / (24 * θ)) := by field_simp; ring
      linarith
    have hZsum : ∑ e ∈ F', Zs e ≤ 2 * C₂ * Real.exp c₂ * Real.exp (-(c₀ / 24) / θ) := by
      have e1 : ∑ e ∈ F', Zs e = ∑ i ∈ F'.sigma Zf,
          (zmult i.1.2 i.2 : ℝ) * Real.exp (-((1 - i.2.re) * 𝓛) * μ) := by
        rw [Finset.sum_sigma]
        refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun ρ _ => ?_
        congr 1
        rw [Real.rpow_def_of_pos hX0]
        congr 1
        rw [hμ]; field_simp
      rw [e1]
      have hlay := layer_sum (F'.sigma Zf) (fun i => (zmult i.1.2 i.2 : ℝ)) (fun i => i.2.re)
        (𝓛 := 𝓛) (μ := μ) (c₀ := c₀) (C₂ := C₂) (c₂ := c₂)
        (fun i _ => by positivity) h𝓛0 hc₀ hc₂.le hμc₂
        (by
          intro i hi
          rw [Finset.mem_sigma] at hi
          obtain ⟨he, hρ⟩ := hi
          have hne : i.1 ∉ E := (Finset.mem_filter.mp he).2
          have heF := (Finset.mem_filter.mp he).1
          by_contra hc
          push Not at hc
          exact hne (Finset.mem_filter.mpr ⟨heF, i.2, hρ, hc⟩))
        (by
          intro i hi
          rw [Finset.mem_sigma] at hi
          have := (hZf1 i.1 i.2 hi.2).2.2.1
          linarith)
        (by
          intro j
          have hb := band_count hc₂.le hDen hP2 hT2' Zf hZf1 F' (Finset.filter_subset _ _)
            ((c₀ + j + 1) / 𝓛)
          rw [hrpow] at hb
          exact hb)
      refine hlay.trans ?_
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.exp_le_exp.mpr
      have : c₀ * (1 / (24 * θ)) ≤ c₀ * (μ - c₂) := mul_le_mul_of_nonneg_left hμ24 hc₀.le
      have e : -(c₀ / 24) / θ = -(c₀ * (1 / (24 * θ))) := by field_simp
      linarith
    have hErrsum : ∑ e ∈ F', Err e < Real.exp (-(c₀ / 24) / θ) := by
      rw [← hsumF' Err]
      have hb := errors_bound (A := A) hCe.le (by omega : 1 ≤ P) (by exact_mod_cast hX0)
        (shortLen x P) (fun r hr => (hshort r hr).1)
        (fun r => Finset.univ.filter (fun χ : DirichletCharacter ℂ r =>
          χ.IsPrimitive ∧ (⟨r, χ⟩ : ChIdx) ∉ E))
      refine lt_of_le_of_lt hb ?_
      refine lt_of_le_of_lt ?_ herrx
      have e : (P : ℝ) * ((P : ℝ) * (Ce * (4 * P * (Real.log x ^ 2 / ((P ^ 4 : ℕ) : ℝ) +
          (x : ℝ) ^ (99 / 100 : ℝ) * ((P ^ 4 : ℕ) : ℝ) ^ A / x)))) =
          4 * Ce * ((P : ℝ) ^ 3 * (Real.log x ^ 2 / ((P ^ 4 : ℕ) : ℝ) +
            (x : ℝ) ^ (99 / 100 : ℝ) * ((P ^ 4 : ℕ) : ℝ) ^ A / x)) := by ring
      rw [e]
      exact mul_le_mul_of_nonneg_left herr (by positivity)
    calc _ ≤ 2 * ∑ e ∈ F', Zs e + ∑ e ∈ F', Err e := hstep1
      _ ≤ 2 * (2 * C₂ * Real.exp c₂ * Real.exp (-(c₀ / 24) / θ)) + Real.exp (-(c₀ / 24) / θ) := by
          linarith
      _ = (4 * C₂ * Real.exp c₂ + 1) * Real.exp (-(c₀ / 24) / θ) := by ring
end Gallagher
end
section
section
noncomputable section
open Complex Filter LSeries Metric Set Topology
namespace Gallagher.BVHeight
noncomputable section
variable (t : ℝ)
lemma hre {s : ℂ} (hs : s ∈ (ball (2+I*t : ℂ) (7/4 : ℝ))) : 1/4 < s.re := by
  have h := Complex.abs_re_le_norm (s-(2+I*t))
  rw [mem_ball, dist_eq_norm] at hs
  norm_num [sub_re, add_re, mul_re] at h
  linarith [neg_abs_le (s.re-2)]
lemma hnorm {s : ℂ} (hs : s ∈ (ball (2+I*t : ℂ) (7/4 : ℝ))) : ‖s‖ ≤ (4+|t|) := by
  rw [mem_ball, dist_eq_norm] at hs
  have h := norm_sub_norm_le s (2+I*t)
  have h' := norm_add_le (2:ℂ) (I*t)
  simp [Real.norm_eq_abs] at h'
  linarith
noncomputable def characterLBlock {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) (k : ℕ) (s : ℂ) : ℂ :=
  ∑ j : ZMod N, χ j * ((k * N + j.val : ℕ) : ℂ) ^ (-s)
theorem characterLBlock_recenter {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (k : ℕ) (s : ℂ) :
    characterLBlock χ k s =
      ∑ j : ZMod N, χ j *
        (((k * N + j.val : ℕ) : ℂ) ^ (-s) - (((k + 1) * N : ℕ) : ℂ) ^ (-s)) := by
  rw [characterLBlock]
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  rw [χ.sum_eq_zero_of_ne_one hχ, zero_mul, sub_zero]
theorem characterLBlock_differentiableOn {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (k : ℕ) :
    DifferentiableOn ℂ (characterLBlock χ k) (ball (2+I*t : ℂ) (7/4 : ℝ)) := by
  have hN : N ≠ 1 := by
    intro h
    subst N
    exact hχ (Subsingleton.elim _ _)
  rw [show characterLBlock χ k = fun s ↦
      ∑ j : ZMod N, χ j *
        (((k * N + j.val : ℕ) : ℂ) ^ (-s) - (((k + 1) * N : ℕ) : ℂ) ^ (-s)) by
    funext s
    exact characterLBlock_recenter χ hχ k s]
  intro s hs
  apply DifferentiableAt.differentiableWithinAt
  apply DifferentiableAt.fun_sum
  intro j hj
  by_cases hj0 : j = 0
  · subst j
    rw [χ.map_zero' hN]
    simp
  · have hx : ((k * N + j.val : ℕ) : ℂ) ≠ 0 := by
      exact Nat.cast_ne_zero.mpr (by
        have hjv : j.val ≠ 0 := (ZMod.val_ne_zero j).mpr hj0
        omega)
    have hy : ((((k + 1) * N : ℕ) : ℂ)) ≠ 0 := by
      exact Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (by omega) (NeZero.ne N))
    exact (((differentiableAt_id.neg).const_cpow (Or.inl hx)).sub
      ((differentiableAt_id.neg).const_cpow (Or.inl hy))).const_mul (χ j)
theorem norm_cpow_neg_sub_le {s : ℂ} {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y)
    (hre : (1 / 4 : ℝ) ≤ s.re) (hs : ‖s‖ ≤ (4+|t|)) :
    ‖(x : ℂ) ^ (-s) - (y : ℂ) ^ (-s)‖ ≤
      (4+|t|) * (y - x) * x ^ (-5 / 4 : ℝ) := by
  have hs0 : -s ≠ 0 := by
    intro h
    have : s = 0 := neg_eq_zero.mp h
    subst s
    norm_num at hre
  have hderiv (t : ℝ) (ht : t ∈ Icc x y) :
      HasDerivWithinAt (fun u : ℝ ↦ (u : ℂ) ^ (-s))
        ((-s) * (t : ℂ) ^ (-s - 1)) (Icc x y) t := by
    exact (hasDerivAt_ofReal_cpow_const (ne_of_gt (lt_of_lt_of_le zero_lt_one (hx.trans ht.1)))
      hs0).hasDerivWithinAt
  have hbound (u : ℝ) (ht : u ∈ Icc x y) :
      ‖(-s) * (u : ℂ) ^ (-s - 1)‖ ≤ (4+|t|) * x ^ (-5 / 4 : ℝ) := by
    have htpos : 0 < u := lt_of_lt_of_le zero_lt_one (hx.trans ht.1)
    have hpow_exp : u ^ (-s.re - 1) ≤ u ^ (-5 / 4 : ℝ) := by
      apply Real.rpow_le_rpow_of_exponent_le
      · exact hx.trans ht.1
      · linarith
    have hpow_base : u ^ (-5 / 4 : ℝ) ≤ x ^ (-5 / 4 : ℝ) := by
      exact Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le zero_lt_one hx) ht.1 (by norm_num)
    rw [norm_mul, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos htpos]
    exact mul_le_mul hs (hpow_exp.trans hpow_base) (Real.rpow_nonneg htpos.le _) (by positivity)
  have hmv := (convex_Icc x y : Convex ℝ (Icc x y)).norm_image_sub_le_of_norm_hasDerivWithin_le
    hderiv hbound (left_mem_Icc.mpr hxy) (right_mem_Icc.mpr hxy)
  rw [norm_sub_rev, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hxy)] at hmv
  calc
    ‖(x : ℂ) ^ (-s) - (y : ℂ) ^ (-s)‖
        ≤ ((4+|t|) * x ^ (-5 / 4 : ℝ)) * (y - x) := hmv
    _ = (4+|t|) * (y - x) * x ^ (-5 / 4 : ℝ) := by ring
noncomputable def characterLBlockMajorant (N k : ℕ) : ℝ :=
  (4+|t|) * (N : ℝ) ^ 2 * ((k + 1 : ℕ) : ℝ) ^ (-5 / 4 : ℝ)
theorem norm_characterLBlock_le {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (k : ℕ) {s : ℂ}
    (hs : s ∈ (ball (2+I*t : ℂ) (7/4 : ℝ))) :
    ‖characterLBlock χ k s‖ ≤ characterLBlockMajorant t N k := by
  have hN : N ≠ 1 := by
    intro h
    subst N
    exact hχ (Subsingleton.elim _ _)
  rw [characterLBlock_recenter χ hχ]
  calc
    ‖∑ j : ZMod N, χ j *
        (((k * N + j.val : ℕ) : ℂ) ^ (-s) - (((k + 1) * N : ℕ) : ℂ) ^ (-s))‖
        ≤ ∑ j : ZMod N, ‖χ j *
          (((k * N + j.val : ℕ) : ℂ) ^ (-s) - (((k + 1) * N : ℕ) : ℂ) ^ (-s))‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _j : ZMod N,
        (4+|t|) * (N : ℝ) * ((k + 1 : ℕ) : ℝ) ^ (-5 / 4 : ℝ) := by
      apply Finset.sum_le_sum
      intro j hj
      by_cases hj0 : j = 0
      · subst j
        rw [χ.map_zero' hN]
        simp only [zero_mul, norm_zero]
        positivity
      · have hjv : j.val ≠ 0 := (ZMod.val_ne_zero j).mpr hj0
        have hxoneNat : 1 ≤ k * N + j.val := by omega
        have hxyNat : k * N + j.val ≤ (k + 1) * N := by
          have hjlt := j.val_lt
          rw [Nat.add_mul, one_mul]
          omega
        have hlenNat : (k + 1) * N - (k * N + j.val) ≤ N := by
          have hjlt := j.val_lt
          rw [Nat.add_mul, one_mul]
          omega
        have hxkNat : k + 1 ≤ k * N + j.val := by
          have hNp := NeZero.pos N
          have hk : k ≤ k * N := by
            simpa using Nat.mul_le_mul_left k hNp
          omega
        have hxone : (1 : ℝ) ≤ (k * N + j.val : ℕ) := by exact_mod_cast hxoneNat
        have hxy : ((k * N + j.val : ℕ) : ℝ) ≤ ((k + 1) * N : ℕ) := by
          exact_mod_cast hxyNat
        have hlen : (((k + 1) * N : ℕ) : ℝ) - (k * N + j.val : ℕ) ≤ N := by
          rw [← Nat.cast_sub hxyNat]
          exact_mod_cast hlenNat
        have hxk : (((k + 1 : ℕ) : ℝ)) ≤ (k * N + j.val : ℕ) := by
          exact_mod_cast hxkNat
        have hpow : ((k * N + j.val : ℕ) : ℝ) ^ (-5 / 4 : ℝ) ≤
            ((k + 1 : ℕ) : ℝ) ^ (-5 / 4 : ℝ) := by
          exact Real.rpow_le_rpow_of_nonpos (by positivity) hxk (by norm_num)
        have hvar := norm_cpow_neg_sub_le t hxone hxy
          (le_of_lt (hre t hs))
          (hnorm t hs)
        rw [norm_mul]
        calc
          ‖χ j‖ * ‖((k * N + j.val : ℕ) : ℂ) ^ (-s) -
              (((k + 1) * N : ℕ) : ℂ) ^ (-s)‖
              ≤ ‖χ j‖ * ((4+|t|) *
                ((((k + 1) * N : ℕ) : ℝ) - (k * N + j.val : ℕ)) *
                  ((k * N + j.val : ℕ) : ℝ) ^ (-5 / 4 : ℝ)) :=
            mul_le_mul_of_nonneg_left hvar (norm_nonneg _)
          _ ≤ 1 * ((4+|t|) *
                ((((k + 1) * N : ℕ) : ℝ) - (k * N + j.val : ℕ)) *
                  ((k * N + j.val : ℕ) : ℝ) ^ (-5 / 4 : ℝ)) := by
            gcongr
            exact χ.norm_le_one j
          _ = (4+|t|) *
                ((((k + 1) * N : ℕ) : ℝ) - (k * N + j.val : ℕ)) *
                  ((k * N + j.val : ℕ) : ℝ) ^ (-5 / 4 : ℝ) := by ring
          _ ≤ (4+|t|) * (N : ℝ) *
                ((k * N + j.val : ℕ) : ℝ) ^ (-5 / 4 : ℝ) := by
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hlen (by positivity)) (Real.rpow_nonneg (by positivity) _)
          _ ≤ (4+|t|) * (N : ℝ) * ((k + 1 : ℕ) : ℝ) ^ (-5 / 4 : ℝ) := by
            exact mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = characterLBlockMajorant t N k := by
      simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
      rw [characterLBlockMajorant]
      ring
noncomputable def characterLBlockSeries {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) (s : ℂ) : ℂ :=
  ∑' k : ℕ, characterLBlock χ k s
theorem characterLBlockMajorant_summable (N : ℕ) :
    Summable (characterLBlockMajorant t N) := by
  have hp : Summable (fun n : ℕ ↦ (n : ℝ) ^ (-5 / 4 : ℝ)) :=
    Real.summable_nat_rpow.mpr (by norm_num)
  have hshift := (summable_nat_add_iff 1).mpr hp
  change Summable (fun k : ℕ ↦
    (4+|t|) * (N : ℝ) ^ 2 * ((k + 1 : ℕ) : ℝ) ^ (-5 / 4 : ℝ))
  exact hshift.mul_left ((4+|t|) * (N : ℝ) ^ 2)
theorem characterLBlockSeries_differentiableOn {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) :
    DifferentiableOn ℂ (characterLBlockSeries χ) (ball (2+I*t : ℂ) (7/4 : ℝ)) := by
  change DifferentiableOn ℂ (fun s ↦ ∑' k : ℕ, characterLBlock χ k s)
    (ball (2+I*t : ℂ) (7/4 : ℝ))
  exact Complex.differentiableOn_tsum_of_summable_norm
    (characterLBlockMajorant_summable t N)
    (fun k ↦ characterLBlock_differentiableOn t χ hχ k)
    (by exact Metric.isOpen_ball)
    (fun k s hs ↦ norm_characterLBlock_le t χ hχ k hs)
theorem LFunction_eq_characterLBlockSeries_of_one_lt_re {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) (hN : N ≠ 1) {s : ℂ} (hs : 1 < s.re) :
    χ.LFunction s = characterLBlockSeries χ s ∧ Summable (fun k => characterLBlock χ k s) := by
  have hzero : (fun n : ℕ ↦ χ n) 0 = 0 := by
    simpa using χ.map_zero' hN
  have hsum : Summable (fun n : ℕ ↦ χ n * (n : ℂ) ^ (-s)) := by
    rw [← funext (LSeries.term_def₀ hzero s)]
    exact DirichletCharacter.LSeriesSummable_of_one_lt_re χ hs
  have hterm (j : ZMod N) (k : ℕ) :
      χ ((j.val + N * k : ℕ) : ZMod N) * ((j.val + N * k : ℕ) : ℂ) ^ (-s) =
        χ j * ((k * N + j.val : ℕ) : ℂ) ^ (-s) := by
    have hcast : ((j.val + N * k : ℕ) : ZMod N) = j := by
      simp [Nat.cast_add, Nat.cast_mul]
    rw [hcast]
    congr 2
    simp only [Nat.add_comm, Nat.mul_comm]
  have hsub (j : ZMod N) :
      Summable (fun k : ℕ ↦ χ j * ((k * N + j.val : ℕ) : ℂ) ^ (-s)) := by
    have hinj : Function.Injective (fun k : ℕ ↦ j.val + N * k) := by
      intro a b hab
      exact Nat.mul_left_cancel (NeZero.pos N) (Nat.add_left_cancel hab)
    have h := hsum.comp_injective hinj
    exact h.congr (hterm j)
  have hswap := Summable.tsum_finsetSum (s := Finset.univ)
    (fun j _hj ↦ hsub j)
  refine ⟨?_, ?_⟩
  · exact calc
    χ.LFunction s = LSeries (χ ·) s := DirichletCharacter.LFunction_eq_LSeries χ hs
    _ = ∑' n : ℕ, χ n * (n : ℂ) ^ (-s) := by
      rw [LSeries_def₀ hzero]
      congr 1
      funext n
      rw [Complex.cpow_neg, div_eq_mul_inv]
    _ = ∑ j : ZMod N, ∑' k : ℕ,
        χ ((j.val + N * k : ℕ) : ZMod N) * ((j.val + N * k : ℕ) : ℂ) ^ (-s) :=
      Nat.sumByResidueClasses hsum N
    _ = ∑ j : ZMod N, ∑' k : ℕ,
        χ j * ((k * N + j.val : ℕ) : ℂ) ^ (-s) := by
      apply Finset.sum_congr rfl
      intro j hj
      exact tsum_congr (hterm j)
    _ = ∑' k : ℕ, ∑ j : ZMod N,
        χ j * ((k * N + j.val : ℕ) : ℂ) ^ (-s) := by
      simpa only [Finset.mem_univ, ↓reduceIte] using hswap.symm
    _ = characterLBlockSeries χ s := rfl
  · classical
    have aux (S : Finset (ZMod N)) : Summable (fun k : ℕ => ∑ j ∈ S, χ j * ((k*N+j.val:ℕ):ℂ)^(-s)) := by
      induction S using Finset.induction_on with
      | empty => simp
      | insert j S hj ih => simpa [Finset.sum_insert hj] using (hsub j).add ih
    exact aux _
theorem LFunction_eq_characterLBlockSeries {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) {s : ℂ}
    (hs : s ∈ (ball (2+I*t : ℂ) (7/4 : ℝ))) : χ.LFunction s = characterLBlockSeries χ s := by
  have hL : AnalyticOnNhd ℂ (χ.LFunction) (ball (2+I*t : ℂ) (7/4 : ℝ)) :=
    (DirichletCharacter.differentiable_LFunction hχ).differentiableOn.analyticOnNhd
      Metric.isOpen_ball
  have hB : AnalyticOnNhd ℂ (characterLBlockSeries χ) (ball (2+I*t : ℂ) (7/4 : ℝ)) :=
    (characterLBlockSeries_differentiableOn t χ hχ).analyticOnNhd Metric.isOpen_ball
  have h2 : (2+I*t : ℂ) ∈ (ball (2+I*t : ℂ) (7/4 : ℝ)) := by
    rw [mem_ball]
    norm_num
  have heq : χ.LFunction =ᶠ[𝓝 (2+I*t : ℂ)] characterLBlockSeries χ := by
    have hV : {z : ℂ | 1 < z.re} ∈ 𝓝 (2+I*t : ℂ) :=
      (continuous_re.isOpen_preimage _ isOpen_Ioi).mem_nhds (by norm_num [mul_re])
    filter_upwards [hV] with z hz
    exact (LFunction_eq_characterLBlockSeries_of_one_lt_re χ (by rintro rfl; exact hχ (Subsingleton.elim _ _)) hz).1
  exact hL.eqOn_of_preconnected_of_eventuallyEq hB
    (convex_ball (2+I*t : ℂ) (7 / 4 : ℝ)).isPreconnected h2 heq hs
end
end Gallagher.BVHeight
end
end
end
section
open Complex Filter Topology
namespace Gallagher
noncomputable def Lzeta : ℂ → ℂ := Function.update (fun s => (s - 1) * riemannZeta s) 1 1
lemma Lzeta_of_ne {s : ℂ} (hs : s ≠ 1) : Lzeta s = (s - 1) * riemannZeta s := by
  unfold Lzeta; rw [Function.update_of_ne hs]
lemma Lzeta_one : Lzeta 1 = 1 := by unfold Lzeta; simp
lemma Lzeta_eventuallyEq {s : ℂ} (hs : s ≠ 1) :
    Lzeta =ᶠ[𝓝 s] (fun w => (w - 1) * riemannZeta w) := by
  filter_upwards [isOpen_ne.mem_nhds hs] with w hw
  exact Lzeta_of_ne hw
lemma differentiable_Lzeta : Differentiable ℂ Lzeta := by
  have hcont : ContinuousAt Lzeta 1 := by
    unfold Lzeta
    rw [continuousAt_update_same]
    exact riemannZeta_residue_one
  have hoff : DifferentiableOn ℂ Lzeta (Set.univ \ {1}) := by
    intro s hs
    have hs1 : s ≠ 1 := hs.2
    have hd : DifferentiableAt ℂ (fun w => (w - 1) * riemannZeta w) s :=
      (differentiableAt_id.sub (differentiableAt_const _)).mul (differentiableAt_riemannZeta hs1)
    exact (hd.congr_of_eventuallyEq (Lzeta_eventuallyEq hs1)).differentiableWithinAt
  have h := (Complex.differentiableOn_compl_singleton_and_continuousAt_iff
    (s := Set.univ) (c := 1) Filter.univ_mem).mp ⟨hoff, hcont⟩
  exact fun s => (h s (Set.mem_univ s)).differentiableAt Filter.univ_mem
noncomputable def Lent {r : ℕ} (χ : DirichletCharacter ℂ r) : ℂ → ℂ :=
  if r = 1 then Lzeta else Lfun χ
lemma ne_one_of_primitive {r : ℕ} (hr : 2 ≤ r) (χ : DirichletCharacter ℂ r) (hχ : χ.IsPrimitive) :
    χ ≠ 1 := by
  intro h
  have : NeZero r := ⟨by omega⟩
  have hc := hχ
  unfold DirichletCharacter.IsPrimitive at hc
  rw [h, DirichletCharacter.conductor_one] at hc
  omega
lemma differentiable_Lent {r : ℕ} (hr : 1 ≤ r) (χ : DirichletCharacter ℂ r) (hχ : χ.IsPrimitive) :
    Differentiable ℂ (Lent χ) := by
  unfold Lent
  split_ifs with h1
  · exact differentiable_Lzeta
  · have : NeZero r := ⟨by omega⟩
    rw [Lfun_eq]
    exact DirichletCharacter.differentiable_LFunction (ne_one_of_primitive (by omega) χ hχ)
lemma Lent_eq_mul {r : ℕ} (χ : DirichletCharacter ℂ r) (hr1 : r = 1) {s : ℂ} (hs : s ≠ 1) :
    Lent χ s = (s - 1) * Lfun χ s := by
  subst hr1
  unfold Lent
  rw [if_pos rfl, Lzeta_of_ne hs, Lfun_eq, DirichletCharacter.LFunction_modOne_eq]
lemma Lent_eventuallyEq_mul {r : ℕ} (χ : DirichletCharacter ℂ r) (hr1 : r = 1) {s : ℂ} (hs : s ≠ 1) :
    Lent χ =ᶠ[𝓝 s] (fun w => (w - 1) * Lfun χ w) := by
  filter_upwards [isOpen_ne.mem_nhds hs] with w hw
  exact Lent_eq_mul χ hr1 hw
lemma Lent_eq_Lfun {r : ℕ} (χ : DirichletCharacter ℂ r) (hr1 : r ≠ 1) : Lent χ = Lfun χ := by
  unfold Lent; rw [if_neg hr1]
lemma Lent_zero_iff {r : ℕ} (χ : DirichletCharacter ℂ r) {s : ℂ} (hs : s ≠ 1) :
    Lent χ s = 0 ↔ Lfun χ s = 0 := by
  by_cases hr1 : r = 1
  · rw [Lent_eq_mul χ hr1 hs, mul_eq_zero, sub_eq_zero]
    simp [hs]
  · rw [Lent_eq_Lfun χ hr1]
lemma Lent_one_ne_zero {r : ℕ} (hr : 1 ≤ r) (χ : DirichletCharacter ℂ r) (hχ : χ.IsPrimitive) :
    Lent χ 1 ≠ 0 := by
  by_cases hr1 : r = 1
  · unfold Lent; rw [if_pos hr1, Lzeta_one]; exact one_ne_zero
  · rw [Lent_eq_Lfun χ hr1]
    have : NeZero r := ⟨by omega⟩
    rw [Lfun_eq]
    exact DirichletCharacter.LFunction_apply_one_ne_zero (ne_one_of_primitive (by omega) χ hχ)
lemma analyticAt_Lfun {r : ℕ} (hr : 1 ≤ r) (χ : DirichletCharacter ℂ r)
    {s : ℂ} (hs : s ≠ 1) : AnalyticAt ℂ (Lfun χ) s := by
  have : NeZero r := ⟨by omega⟩
  rw [Lfun_eq]
  rw [Complex.analyticAt_iff_eventually_differentiableAt]
  filter_upwards [isOpen_ne.mem_nhds hs] with w hw
  exact DirichletCharacter.differentiableAt_LFunction χ w (Or.inl hw)
lemma order_Lent {r : ℕ} (hr : 1 ≤ r) (χ : DirichletCharacter ℂ r)
    {s : ℂ} (hs : s ≠ 1) : analyticOrderAt (Lent χ) s = analyticOrderAt (Lfun χ) s := by
  by_cases hr1 : r = 1
  · rw [analyticOrderAt_congr (Lent_eventuallyEq_mul χ hr1 hs)]
    have h1 : AnalyticAt ℂ (fun w : ℂ => w - 1) s := analyticAt_id.sub analyticAt_const
    have : (fun w => (w - 1) * Lfun χ w) = (fun w : ℂ => w - 1) * Lfun χ := rfl
    rw [this, analyticOrderAt_mul h1 (analyticAt_Lfun hr χ hs),
      (analyticOrderAt_eq_zero (f := fun w : ℂ => w - 1)).mpr (Or.inr (sub_ne_zero.mpr hs)), zero_add]
  · rw [Lent_eq_Lfun χ hr1]
lemma logDeriv_Lent {r : ℕ} (hr : 1 ≤ r) (χ : DirichletCharacter ℂ r)
    {s : ℂ} (hs : s ≠ 1) (hL : Lfun χ s ≠ 0) :
    deriv (Lent χ) s / Lent χ s =
      deriv (Lfun χ) s / Lfun χ s + (if r = 1 then 1 / (s - 1) else 0) := by
  by_cases hr1 : r = 1
  · rw [if_pos hr1, (Lent_eventuallyEq_mul χ hr1 hs).deriv_eq, Lent_eq_mul χ hr1 hs]
    have hd : HasDerivAt (fun w => (w - 1) * Lfun χ w)
        (1 * Lfun χ s + (s - 1) * deriv (Lfun χ) s) s :=
      ((hasDerivAt_id s).sub_const 1).mul (analyticAt_Lfun hr χ hs).differentiableAt.hasDerivAt
    rw [hd.deriv]
    have hs' : s - 1 ≠ 0 := sub_ne_zero.mpr hs
    field_simp
    ring
  · rw [if_neg hr1, Lent_eq_Lfun χ hr1, add_zero]
end Gallagher
end
section
open Complex Metric Set Filter Topology LSeries
namespace Gallagher
noncomputable def Kz : ℝ := ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ (-5 / 4 : ℝ)
lemma Kz_nonneg : 0 ≤ Kz := tsum_nonneg fun _ => by positivity
theorem norm_LFunction_le_ball (t : ℝ) {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1)
    {s : ℂ} (hs : s ∈ ball (2 + I * t : ℂ) (7 / 4 : ℝ)) :
    ‖χ.LFunction s‖ ≤ (4 + |t|) * (N : ℝ) ^ 2 * Kz := by
  have hsum := BVHeight.characterLBlockMajorant_summable t N
  have hle : ∀ k, ‖BVHeight.characterLBlock χ k s‖ ≤ BVHeight.characterLBlockMajorant t N k :=
    fun k => BVHeight.norm_characterLBlock_le t χ hχ k hs
  have hns : Summable (fun k => ‖BVHeight.characterLBlock χ k s‖) :=
    hsum.of_nonneg_of_le (fun _ => norm_nonneg _) hle
  rw [BVHeight.LFunction_eq_characterLBlockSeries t χ hχ hs, BVHeight.characterLBlockSeries]
  calc ‖∑' k, BVHeight.characterLBlock χ k s‖ ≤ ∑' k, ‖BVHeight.characterLBlock χ k s‖ :=
        norm_tsum_le_tsum_norm hns
    _ ≤ ∑' k, BVHeight.characterLBlockMajorant t N k := hns.tsum_le_tsum hle hsum
    _ = (4 + |t|) * (N : ℝ) ^ 2 * Kz := by
        unfold BVHeight.characterLBlockMajorant Kz
        rw [tsum_mul_left]
noncomputable def S₀ : ℝ := ∑' n : ℕ, ‖term 1 ((23 / 20 : ℝ) : ℂ) n‖
lemma summable_S₀ : Summable (fun n : ℕ => ‖term 1 ((23 / 20 : ℝ) : ℂ) n‖) :=
  (LSeriesSummable_one_iff.mpr (by simp; norm_num)).norm
lemma one_le_S₀ : 1 ≤ S₀ := by
  have h := summable_S₀.le_tsum 1 (fun n _ => norm_nonneg _)
  have h1 : ‖term 1 ((23 / 20 : ℝ) : ℂ) 1‖ = 1 := by simp [term]
  unfold S₀; linarith
lemma S₀_pos : 0 < S₀ := lt_of_lt_of_le one_pos one_le_S₀
theorem norm_LFunction_ge {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {s : ℂ}
    (hs : s.re = 23 / 20) : 1 / S₀ ≤ ‖χ.LFunction s‖ := by
  have hs1 : 1 < s.re := by rw [hs]; norm_num
  rw [DirichletCharacter.LFunction_eq_LSeries χ hs1]
  have hmul := DirichletCharacter.LSeries.mul_mu_eq_one χ hs1
  set f : ℕ → ℂ := (fun n : ℕ => χ (n : ZMod N)) *
    (fun n : ℕ => ((ArithmeticFunction.moebius n : ℤ) : ℂ)) with hf
  have hfs : LSeriesSummable f s :=
    DirichletCharacter.LSeriesSummable_mul χ (ArithmeticFunction.LSeriesSummable_moebius_iff.mpr hs1)
  have hterm : ∀ n, ‖term f s n‖ ≤ ‖term 1 ((23 / 20 : ℝ) : ℂ) n‖ := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    rw [norm_term_eq, norm_term_eq, if_neg hn, if_neg hn]
    have hre : ((23 / 20 : ℝ) : ℂ).re = s.re := by rw [hs]; simp
    rw [hre]
    apply div_le_div_of_nonneg_right _ (by positivity)
    simp only [hf, Pi.mul_apply, norm_mul, Pi.one_apply, norm_one]
    have h1 : ‖χ (n : ZMod N)‖ ≤ 1 := χ.norm_le_one _
    have h2 : ‖((ArithmeticFunction.moebius n : ℤ) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_intCast]
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one
    calc ‖χ (n : ZMod N)‖ * ‖((ArithmeticFunction.moebius n : ℤ) : ℂ)‖ ≤ 1 * 1 :=
          mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hbound : ‖LSeries f s‖ ≤ S₀ :=
    (norm_tsum_le_tsum_norm hfs.norm).trans (hfs.norm.tsum_le_tsum hterm summable_S₀)
  have h1 : (1 : ℝ) ≤ ‖LSeries (fun n : ℕ => χ (n : ZMod N)) s‖ * S₀ := by
    calc (1 : ℝ) = ‖LSeries (fun n : ℕ => χ (n : ZMod N)) s * LSeries f s‖ := by
          rw [hf, hmul, norm_one]
      _ = ‖LSeries (fun n : ℕ => χ (n : ZMod N)) s‖ * ‖LSeries f s‖ := norm_mul _ _
      _ ≤ ‖LSeries (fun n : ℕ => χ (n : ZMod N)) s‖ * S₀ :=
          mul_le_mul_of_nonneg_left hbound (norm_nonneg _)
  rw [div_le_iff₀ S₀_pos]
  linarith
end Gallagher
end
section
open Complex Metric Set Filter Topology LSeries
namespace Gallagher
noncomputable def etaTerm (k : ℕ) (s : ℂ) : ℂ :=
  ((2 * k + 1 : ℕ) : ℂ) ^ (-s) - ((2 * k + 2 : ℕ) : ℂ) ^ (-s)
lemma norm_etaTerm_le (t : ℝ) (k : ℕ) {s : ℂ} (hs : s ∈ ball (2 + I * t : ℂ) (7 / 4 : ℝ)) :
    ‖etaTerm k s‖ ≤ (4 + |t|) * ((k + 1 : ℕ) : ℝ) ^ (-5 / 4 : ℝ) := by
  have hx1 : (1 : ℝ) ≤ ((2 * k + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ 2 * k + 1 by omega)
  have hxy : ((2 * k + 1 : ℕ) : ℝ) ≤ ((2 * k + 2 : ℕ) : ℝ) := by exact_mod_cast (show 2 * k + 1 ≤ 2 * k + 2 by omega)
  have h := BVHeight.norm_cpow_neg_sub_le t hx1 hxy (le_of_lt (BVHeight.hre t hs)) (BVHeight.hnorm t hs)
  have e1 : ((((2 * k + 1 : ℕ) : ℝ)) : ℂ) = ((2 * k + 1 : ℕ) : ℂ) := by push_cast; ring
  have e2 : ((((2 * k + 2 : ℕ) : ℝ)) : ℂ) = ((2 * k + 2 : ℕ) : ℂ) := by push_cast; ring
  rw [e1, e2] at h
  have hdiff : ((2 * k + 2 : ℕ) : ℝ) - ((2 * k + 1 : ℕ) : ℝ) = 1 := by push_cast; ring
  rw [hdiff, mul_one] at h
  unfold etaTerm
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact Real.rpow_le_rpow_of_nonpos (by positivity) (by exact_mod_cast (show k + 1 ≤ 2 * k + 1 by omega))
    (by norm_num)
lemma differentiable_etaTerm (k : ℕ) : Differentiable ℂ (etaTerm k) := by
  intro s
  unfold etaTerm
  have h1 : ((2 * k + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (show 2 * k + 1 ≠ 0 by omega)
  have h2 : ((2 * k + 2 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (show 2 * k + 2 ≠ 0 by omega)
  exact ((differentiableAt_id.neg).const_cpow (Or.inl h1)).sub
    ((differentiableAt_id.neg).const_cpow (Or.inl h2))
noncomputable def etaSeries (s : ℂ) : ℂ := ∑' k : ℕ, etaTerm k s
lemma summable_majorant (t : ℝ) : Summable (fun k : ℕ => (4 + |t|) * ((k + 1 : ℕ) : ℝ) ^ (-5 / 4 : ℝ)) := by
  have hp : Summable (fun n : ℕ ↦ (n : ℝ) ^ (-5 / 4 : ℝ)) := Real.summable_nat_rpow.mpr (by norm_num)
  exact ((summable_nat_add_iff 1).mpr hp).mul_left _
lemma etaSeries_differentiableOn (t : ℝ) :
    DifferentiableOn ℂ etaSeries (ball (2 + I * t : ℂ) (7 / 4 : ℝ)) :=
  Complex.differentiableOn_tsum_of_summable_norm (summable_majorant t)
    (fun k => (differentiable_etaTerm k).differentiableOn) isOpen_ball
    (fun k _w hw => norm_etaTerm_le t k hw)
lemma norm_etaSeries_le (t : ℝ) {s : ℂ} (hs : s ∈ ball (2 + I * t : ℂ) (7 / 4 : ℝ)) :
    ‖etaSeries s‖ ≤ (4 + |t|) * Kz := by
  have hle := fun k => norm_etaTerm_le t k hs
  have hns : Summable (fun k => ‖etaTerm k s‖) :=
    (summable_majorant t).of_nonneg_of_le (fun _ => norm_nonneg _) hle
  calc ‖etaSeries s‖ ≤ ∑' k, ‖etaTerm k s‖ := norm_tsum_le_tsum_norm hns
    _ ≤ ∑' k : ℕ, (4 + |t|) * ((k + 1 : ℕ) : ℝ) ^ (-5 / 4 : ℝ) := hns.tsum_le_tsum hle (summable_majorant t)
    _ = (4 + |t|) * Kz := by rw [tsum_mul_left]; rfl
lemma etaSeries_eq_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    etaSeries s = (1 - 2 * (2 : ℂ) ^ (-s)) * riemannZeta s := by
  have hsum : Summable (fun n : ℕ => 1 / ((n + 1 : ℕ) : ℂ) ^ s) := by
    have := (LSeriesSummable_one_iff.mpr hs)
    have h2 := (summable_nat_add_iff 1).mpr this
    refine h2.congr fun n => ?_
    simp [LSeries.term, Nat.cast_add]
  have hz : riemannZeta s = ∑' n : ℕ, 1 / ((n + 1 : ℕ) : ℂ) ^ s := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs]; push_cast; rfl
  set f : ℕ → ℂ := fun n => 1 / ((n + 1 : ℕ) : ℂ) ^ s with hf
  have he : Summable (fun k => f (2 * k)) := hsum.comp_injective (mul_right_injective₀ two_ne_zero)
  have ho : Summable (fun k => f (2 * k + 1)) :=
    hsum.comp_injective (fun a b h => by simpa using h)
  have hsplit := tsum_even_add_odd he ho
  have hodd : ∀ k, f (2 * k + 1) = (2 : ℂ) ^ (-s) * f k := by
    intro k
    simp only [hf]
    have : ((2 * k + 1 + 1 : ℕ) : ℂ) = ((2 : ℕ) : ℂ) * ((k + 1 : ℕ) : ℂ) := by push_cast; ring
    rw [this, natCast_mul_natCast_cpow, Complex.cpow_neg]
    push_cast
    field_simp
  have htodd : ∑' k, f (2 * k + 1) = (2 : ℂ) ^ (-s) * riemannZeta s := by
    simp_rw [hodd]; rw [tsum_mul_left, hz]
  have h3 : ∑' n, f n = riemannZeta s := hz.symm
  have hteven : ∑' k, f (2 * k) = riemannZeta s - (2 : ℂ) ^ (-s) * riemannZeta s := by
    linear_combination hsplit - htodd + h3
  have hterm : ∀ k, etaTerm k s = f (2 * k) - f (2 * k + 1) := by
    intro k
    simp only [etaTerm, hf, Complex.cpow_neg, one_div]
  unfold etaSeries
  simp_rw [hterm]
  rw [he.tsum_sub ho, hteven, htodd]
  ring
lemma one_notMem_ball {t : ℝ} (ht : 3 ≤ |t|) : (1 : ℂ) ∉ ball (2 + I * t : ℂ) (7 / 4 : ℝ) := by
  rw [mem_ball, dist_eq_norm, not_lt]
  have h := Complex.abs_im_le_norm ((1 : ℂ) - (2 + I * t))
  simp at h
  linarith
lemma etaSeries_eq {t : ℝ} (ht : 3 ≤ |t|) {s : ℂ} (hs : s ∈ ball (2 + I * t : ℂ) (7 / 4 : ℝ)) :
    etaSeries s = (1 - 2 * (2 : ℂ) ^ (-s)) * riemannZeta s := by
  have h1 : (1 : ℂ) ∉ ball (2 + I * t : ℂ) (7 / 4 : ℝ) := one_notMem_ball ht
  have hE : AnalyticOnNhd ℂ etaSeries (ball (2 + I * t : ℂ) (7 / 4 : ℝ)) :=
    (etaSeries_differentiableOn t).analyticOnNhd isOpen_ball
  have hZ : AnalyticOnNhd ℂ (fun s => (1 - 2 * (2 : ℂ) ^ (-s)) * riemannZeta s)
      (ball (2 + I * t : ℂ) (7 / 4 : ℝ)) := by
    apply DifferentiableOn.analyticOnNhd _ isOpen_ball
    intro w hw
    have hw1 : w ≠ 1 := fun h => h1 (h ▸ hw)
    exact ((differentiableAt_const _).sub ((differentiableAt_const _).mul
      ((differentiableAt_id.neg).const_cpow (Or.inl two_ne_zero)))).mul
      (differentiableAt_riemannZeta hw1) |>.differentiableWithinAt
  have hc : (2 + I * t : ℂ) ∈ ball (2 + I * t : ℂ) (7 / 4 : ℝ) := mem_ball_self (by norm_num)
  have heq : etaSeries =ᶠ[𝓝 (2 + I * t : ℂ)] (fun s => (1 - 2 * (2 : ℂ) ^ (-s)) * riemannZeta s) := by
    have hV : {z : ℂ | 1 < z.re} ∈ 𝓝 (2 + I * t : ℂ) :=
      (continuous_re.isOpen_preimage _ isOpen_Ioi).mem_nhds (by simp)
    filter_upwards [hV] with z hz
    exact etaSeries_eq_of_one_lt_re hz
  exact hE.eqOn_of_preconnected_of_eventuallyEq hZ (convex_ball _ _).isPreconnected hc heq hs
end Gallagher
end
section
open Complex Metric Set Filter Topology
namespace Gallagher
noncomputable def etaZero (k : ℤ) : ℂ := 1 + ((2 * Real.pi * k / Real.log 2 : ℝ) : ℂ) * I
lemma two_mul_two_cpow (s : ℂ) :
    2 * (2 : ℂ) ^ (-s) = Complex.exp ((1 - s) * (Real.log 2 : ℂ)) := by
  rw [Complex.cpow_def_of_ne_zero two_ne_zero, ← Complex.ofReal_ofNat, ← Complex.ofReal_log (by norm_num)]
  rw [show (1 - s) * (Real.log 2 : ℂ) = (Real.log 2 : ℂ) + (Real.log 2 : ℂ) * -s by ring,
    Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (by norm_num)]
theorem one_sub_two_cpow_lower : ∃ c > 0, ∀ s : ℂ, |s.re - 1| ≤ 2 →
    (∀ k : ℤ, 1 / 400 ≤ ‖s - etaZero k‖) → c ≤ ‖1 - 2 * (2 : ℂ) ^ (-s)‖ := by
  set l : ℝ := Real.log 2 with hl
  have hl0 : 0 < l := Real.log_pos (by norm_num)
  set K : Set ℂ := {u : ℂ | |u.re| ≤ 2 * l ∧ |u.im| ≤ Real.pi ∧ l / 400 ≤ ‖u‖} with hK
  have hKc : IsCompact K := by
    apply Metric.isCompact_of_isClosed_isBounded
    · apply IsClosed.inter
      · exact isClosed_le (continuous_abs.comp continuous_re) continuous_const
      apply IsClosed.inter
      · exact isClosed_le (continuous_abs.comp continuous_im) continuous_const
      · exact isClosed_le continuous_const continuous_norm
    · rw [Metric.isBounded_iff_subset_closedBall 0]
      refine ⟨2 * l + Real.pi, fun u hu => ?_⟩
      rw [mem_closedBall, dist_zero_right]
      have h := Complex.norm_le_abs_re_add_abs_im u
      linarith [hu.1, hu.2.1]
  have hne : ∀ u ∈ K, 1 - Complex.exp u ≠ 0 := by
    intro u hu h
    have h1 : Complex.exp u = 1 := by linear_combination -h
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h1
    have him : u.im = n * (2 * Real.pi) := by rw [hn]; simp
    have hn0 : n = 0 := by
      have h2 := hu.2.1
      rw [him, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)] at h2
      have h3 : |(n : ℝ)| ≤ 1 / 2 := by
        by_contra hc; push Not at hc
        have : (1 / 2) * (2 * Real.pi) < |(n : ℝ)| * (2 * Real.pi) :=
          mul_lt_mul_of_pos_right hc (by positivity)
        linarith [Real.pi_pos]
      have : |n| < 1 := by
        have : ((|n| : ℤ) : ℝ) ≤ 1 / 2 := by rw [Int.cast_abs]; exact h3
        exact_mod_cast (show ((|n| : ℤ) : ℝ) < 1 by linarith)
      exact Int.abs_lt_one_iff.mp this
    rw [hn, hn0] at hu
    have := hu.2.2
    simp at this
    linarith
  by_cases hKn : K.Nonempty
  · obtain ⟨u₀, hu₀, hmin⟩ := hKc.exists_isMinOn hKn
      ((continuous_const.sub Complex.continuous_exp).norm.continuousOn)
    refine ⟨‖1 - Complex.exp u₀‖, norm_pos_iff.mpr (hne u₀ hu₀), ?_⟩
    intro s hs hfar
    set u : ℂ := (1 - s) * (l : ℂ) with hu
    set n : ℤ := round (u.im / (2 * Real.pi)) with hn
    set u' : ℂ := u - n * (2 * Real.pi * I) with hu'
    have hexp : Complex.exp u' = Complex.exp u := by
      rw [hu', Complex.exp_sub, Complex.exp_int_mul_two_pi_mul_I, div_one]
    have hu'K : u' ∈ K := by
      refine ⟨?_, ?_, ?_⟩
      · have : u'.re = (1 - s.re) * l := by simp [hu', hu]
        rw [this, abs_mul, abs_of_pos hl0, abs_sub_comm]
        exact mul_le_mul_of_nonneg_right hs hl0.le
      · have him : u'.im = u.im - n * (2 * Real.pi) := by simp [hu']
        rw [him]
        have hr := abs_sub_round (u.im / (2 * Real.pi))
        rw [← hn] at hr
        have hpi : 0 < 2 * Real.pi := by positivity
        have : u.im - n * (2 * Real.pi) = (u.im / (2 * Real.pi) - n) * (2 * Real.pi) := by
          field_simp
        rw [this, abs_mul, abs_of_pos hpi]
        nlinarith [Real.pi_pos]
      · have hk := hfar (-n)
        have heq : u' = -(l : ℂ) * (s - etaZero (-n)) := by
          simp only [hu', hu, etaZero, ← hl]
          have : (l : ℂ) ≠ 0 := by exact_mod_cast hl0.ne'
          push_cast
          field_simp
          ring
        rw [heq, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hl0]
        nlinarith
    have hmin' := hmin hu'K
    simp only [Set.mem_ofPred_eq] at hmin'
    rw [two_mul_two_cpow, ← hexp]
    exact hmin'
  · refine ⟨1, one_pos, fun s hs hfar => ?_⟩
    exfalso
    apply hKn
    refine ⟨(l : ℂ), ?_, ?_, ?_⟩
    · simp [abs_of_pos hl0]; linarith
    · simp [Real.pi_pos.le]
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hl0]; linarith
lemma two_pi_div_log_two : 9 ≤ 2 * Real.pi / Real.log 2 := by
  have h1 := Real.pi_gt_d2
  have h2 := Real.log_two_lt_d9
  have hl0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [le_div_iff₀ hl0]
  linarith
theorem choose_radius (t : ℝ) : ∃ R : ℝ, 7 / 8 ≤ R ∧ R ≤ 22 / 25 ∧
    ∀ z ∈ sphere (23 / 20 + I * t : ℂ) R, ∀ k : ℤ, 1 / 400 ≤ ‖z - etaZero k‖ := by
  set z₀ : ℂ := 23 / 20 + I * t with hz₀
  set d : ℤ → ℝ := fun k => ‖etaZero k - z₀‖ with hd
  have hsph : ∀ R, (∀ k, 1 / 400 ≤ |d k - R|) → ∀ z ∈ sphere z₀ R, ∀ k : ℤ, 1 / 400 ≤ ‖z - etaZero k‖ := by
    intro R hR z hz k
    rw [mem_sphere, dist_eq_norm] at hz
    have h1 := hR k
    have h2 : |d k - R| ≤ ‖z - etaZero k‖ := by
      have := abs_norm_sub_norm_le (etaZero k - z₀) (z - z₀)
      simp only [hd]
      rw [hz] at this
      calc |‖etaZero k - z₀‖ - R| ≤ ‖(etaZero k - z₀) - (z - z₀)‖ := this
        _ = ‖z - etaZero k‖ := by rw [norm_sub_rev]; congr 1; ring
    linarith
  by_cases h : ∀ k, 1 / 400 ≤ |d k - 7 / 8|
  · exact ⟨7 / 8, le_refl _, by norm_num, hsph _ h⟩
  · push Not at h
    obtain ⟨k₁, hk₁⟩ := h
    refine ⟨22 / 25, by norm_num, le_refl _, hsph _ fun k => ?_⟩
    by_cases hk : k = k₁
    · subst hk
      rw [abs_lt] at hk₁
      rw [le_abs]; right; linarith [hk₁.1, hk₁.2]
    ·
      have himk : ∀ j : ℤ, |2 * Real.pi * j / Real.log 2 - t| ≤ d j := by
        intro j
        have := Complex.abs_im_le_norm (etaZero j - z₀)
        simp only [hd]
        refine le_trans (le_of_eq ?_) this
        simp only [etaZero, hz₀, Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_im]
        have h2320 : (23 / 20 : ℂ).im = 0 := by norm_num
        rw [h2320]
        ring_nf
      have hdiff : 9 ≤ |2 * Real.pi * k / Real.log 2 - 2 * Real.pi * k₁ / Real.log 2| := by
        have hkk : (1 : ℝ) ≤ |(k : ℝ) - k₁| := by
          have : (1 : ℤ) ≤ |k - k₁| := Int.one_le_abs (sub_ne_zero.mpr hk)
          exact_mod_cast this
        have e : 2 * Real.pi * k / Real.log 2 - 2 * Real.pi * k₁ / Real.log 2 =
            (2 * Real.pi / Real.log 2) * ((k : ℝ) - k₁) := by ring
        rw [e, abs_mul, abs_of_pos (by positivity [Real.log_pos (show (1:ℝ) < 2 by norm_num)])]
        nlinarith [two_pi_div_log_two]
      have h1 := himk k
      have h2 := himk k₁
      have h3 : |2 * Real.pi * k / Real.log 2 - 2 * Real.pi * k₁ / Real.log 2| ≤
          |2 * Real.pi * k / Real.log 2 - t| + |2 * Real.pi * k₁ / Real.log 2 - t| := by
        rw [abs_sub_comm (2 * Real.pi * k₁ / Real.log 2) t]
        exact abs_sub_le _ _ _
      rw [abs_lt] at hk₁
      rw [le_abs]; left; linarith
theorem Lzeta_sphere_bound : ∃ C : ℝ, 1 ≤ C ∧ ∀ t : ℝ, ∃ R : ℝ, 7 / 8 ≤ R ∧ R ≤ 22 / 25 ∧
    ∀ z ∈ sphere (23 / 20 + I * t : ℂ) R, ‖Lzeta z‖ ≤ C * (|t| + 5) ^ 2 := by
  obtain ⟨c, hc, hlow⟩ := one_sub_two_cpow_lower
  obtain ⟨B₀, hB₀⟩ := (isCompact_closedBall (23 / 20 : ℂ) 4).exists_bound_of_continuousOn
    differentiable_Lzeta.continuous.continuousOn
  refine ⟨max 1 (max B₀ (Kz / c)), le_max_left _ _, fun t => ?_⟩
  obtain ⟨R, hR1, hR2, hfar⟩ := choose_radius t
  refine ⟨R, hR1, hR2, fun z hz => ?_⟩
  have hzR : ‖z - (23 / 20 + I * t)‖ = R := by rw [mem_sphere, dist_eq_norm] at hz; exact hz
  have hIt : ‖I * (t : ℂ)‖ = |t| := by rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  have ht5 : (1 : ℝ) ≤ (|t| + 5) ^ 2 := by nlinarith [abs_nonneg t]
  have hC : 0 ≤ max 1 (max B₀ (Kz / c)) := le_trans zero_le_one (le_max_left _ _)
  by_cases ht : |t| < 3
  · have hmem : z ∈ closedBall (23 / 20 : ℂ) 4 := by
      rw [mem_closedBall, dist_eq_norm]
      calc ‖z - 23 / 20‖ = ‖(z - (23 / 20 + I * t)) + I * t‖ := by ring_nf
        _ ≤ ‖z - (23 / 20 + I * t)‖ + ‖I * (t : ℂ)‖ := norm_add_le _ _
        _ ≤ 4 := by rw [hzR, hIt]; linarith
    calc ‖Lzeta z‖ ≤ B₀ := hB₀ z hmem
      _ ≤ max 1 (max B₀ (Kz / c)) := le_trans (le_max_left _ _) (le_max_right _ _)
      _ = max 1 (max B₀ (Kz / c)) * 1 := (mul_one _).symm
      _ ≤ max 1 (max B₀ (Kz / c)) * (|t| + 5) ^ 2 := mul_le_mul_of_nonneg_left ht5 hC
  · push Not at ht
    have hball : z ∈ ball (2 + I * t : ℂ) (7 / 4 : ℝ) := by
      rw [mem_ball, dist_eq_norm]
      calc ‖z - (2 + I * t)‖ = ‖(z - (23 / 20 + I * t)) + (-(17 / 20 : ℂ))‖ := by ring_nf
        _ ≤ ‖z - (23 / 20 + I * t)‖ + ‖(-(17 / 20 : ℂ))‖ := norm_add_le _ _
        _ < 7 / 4 := by
            rw [hzR, norm_neg]
            have : ‖(17 / 20 : ℂ)‖ = 17 / 20 := by
              rw [show (17 / 20 : ℂ) = ((17 / 20 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real]
              norm_num
            rw [this]; linarith
    have hz1 : z ≠ 1 := fun h => one_notMem_ball ht (h ▸ hball)
    have hre : |z.re - 1| ≤ 2 := by
      have h := Complex.abs_re_le_norm (z - (23 / 20 + I * t))
      rw [hzR] at h
      simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im] at h
      have h2320 : (23 / 20 : ℂ).re = 23 / 20 := by norm_num
      rw [h2320] at h
      rw [abs_le] at h ⊢
      constructor <;> nlinarith [h.1, h.2]
    have hlow' := hlow z hre (hfar z hz)
    have heta := etaSeries_eq ht hball
    have hetab := norm_etaSeries_le t hball
    have hζ : ‖riemannZeta z‖ ≤ (4 + |t|) * Kz / c := by
      rw [le_div_iff₀ hc]
      have h1 : ‖etaSeries z‖ = ‖1 - 2 * (2 : ℂ) ^ (-z)‖ * ‖riemannZeta z‖ := by
        rw [heta, norm_mul]
      have h2 : c * ‖riemannZeta z‖ ≤ ‖1 - 2 * (2 : ℂ) ^ (-z)‖ * ‖riemannZeta z‖ :=
        mul_le_mul_of_nonneg_right hlow' (norm_nonneg _)
      nlinarith [norm_nonneg (riemannZeta z)]
    have hz1n : ‖z - 1‖ ≤ |t| + 5 := by
      calc ‖z - 1‖ = ‖(z - (23 / 20 + I * t)) + (3 / 20 + I * t)‖ := by ring_nf
        _ ≤ ‖z - (23 / 20 + I * t)‖ + ‖(3 / 20 : ℂ) + I * t‖ := norm_add_le _ _
        _ ≤ R + (3 / 20 + |t|) := by
            rw [hzR]
            gcongr
            calc ‖(3 / 20 : ℂ) + I * t‖ ≤ ‖(3 / 20 : ℂ)‖ + ‖I * (t : ℂ)‖ := norm_add_le _ _
              _ = 3 / 20 + |t| := by
                rw [hIt, show (3 / 20 : ℂ) = ((3 / 20 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real]
                norm_num
        _ ≤ |t| + 5 := by linarith
    have hKc : 0 ≤ Kz / c := div_nonneg Kz_nonneg hc.le
    rw [Lzeta_of_ne hz1, norm_mul]
    calc ‖z - 1‖ * ‖riemannZeta z‖ ≤ (|t| + 5) * ((4 + |t|) * Kz / c) :=
          mul_le_mul hz1n hζ (norm_nonneg _) (by positivity)
      _ ≤ (|t| + 5) * ((|t| + 5) * (Kz / c)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rw [mul_div_assoc]
          exact mul_le_mul_of_nonneg_right (by linarith) hKc
      _ = (Kz / c) * (|t| + 5) ^ 2 := by ring
      _ ≤ max 1 (max B₀ (Kz / c)) * (|t| + 5) ^ 2 :=
          mul_le_mul_of_nonneg_right (le_trans (le_max_right _ _) (le_max_right _ _)) (by positivity)
theorem Lzeta_center_lower (t : ℝ) : (3 / 20) / S₀ ≤ ‖Lzeta (23 / 20 + I * t)‖ := by
  set z₀ : ℂ := 23 / 20 + I * t with hz₀
  have hre : z₀.re = 23 / 20 := by simp [hz₀]
  have hz1 : z₀ ≠ 1 := by
    intro h; rw [h] at hre; simp at hre; norm_num at hre
  rw [Lzeta_of_ne hz1, norm_mul]
  have h1 : 3 / 20 ≤ ‖z₀ - 1‖ := by
    have := Complex.abs_re_le_norm (z₀ - 1)
    rw [Complex.sub_re, hre, Complex.one_re] at this
    norm_num at this ⊢; linarith
  have h2 : 1 / S₀ ≤ ‖riemannZeta z₀‖ := by
    have := norm_LFunction_ge (1 : DirichletCharacter ℂ 1) hre
    rwa [DirichletCharacter.LFunction_modOne_eq] at this
  calc 3 / 20 / S₀ = (3 / 20) * (1 / S₀) := by ring
    _ ≤ ‖z₀ - 1‖ * ‖riemannZeta z₀‖ :=
        mul_le_mul h1 h2 (by have := S₀_pos; positivity) (norm_nonneg _)
end Gallagher
end
section
open Complex Metric Set
namespace Gallagher
theorem logDeriv_le_of_zeroFree {G : ℂ → ℂ} {z₀ : ℂ} {R M : ℝ} (hR : 0 < R) (hM : 1 ≤ M)
    (hG : DifferentiableOn ℂ G (ball z₀ R)) (hG0 : ∀ z ∈ ball z₀ R, G z ≠ 0)
    (hGM : ∀ z ∈ ball z₀ R, ‖G z‖ ≤ M * ‖G z₀‖) {z : ℂ} (hz : ‖z - z₀‖ ≤ R / 2) :
    ‖deriv G z / G z‖ ≤ 24 * (Real.log M + 1) / R := by
  have hz₀ : z₀ ∈ ball z₀ R := mem_ball_self hR
  have hGz₀ : G z₀ ≠ 0 := hG0 z₀ hz₀
  set φ : ℂ → ℂ := fun w => deriv G w / G w with hφ
  have hderiv : DifferentiableOn ℂ (deriv G) (ball z₀ R) := hG.deriv isOpen_ball
  have hφd : DifferentiableOn ℂ φ (ball z₀ R) := hderiv.div hG hG0
  obtain ⟨h, hh0, hh⟩ := (hφd.isExactOn_ball).with_val_at z₀ 0
  have hhd : DifferentiableOn ℂ h (ball z₀ R) := fun w hw => (hh w hw).differentiableAt.differentiableWithinAt
  set ψ : ℂ → ℂ := fun w => G w * Complex.exp (-h w) with hψ
  have hψd : DifferentiableOn ℂ ψ (ball z₀ R) :=
    hG.mul (hhd.neg.cexp)
  have hψ' : (ball z₀ R).EqOn (deriv ψ) 0 := by
    intro w hw
    have hGw : HasDerivAt G (deriv G w) w :=
      (hG.differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt
    have hexp : HasDerivAt (fun w => Complex.exp (-h w)) (Complex.exp (-h w) * (-φ w)) w :=
      ((hh w hw).neg).cexp
    have h2 : HasDerivAt ψ (deriv G w * Complex.exp (-h w) + G w * (Complex.exp (-h w) * -φ w)) w :=
      hGw.mul hexp
    rw [h2.deriv]
    simp only [Pi.zero_apply, hφ]
    field_simp [hG0 w hw]
    ring
  have hconst : ∀ w ∈ ball z₀ R, ψ w = ψ z₀ :=
    fun w hw => isOpen_ball.is_const_of_deriv_eq_zero (convex_ball z₀ R).isPreconnected hψd hψ' hw hz₀
  have hψz₀ : ψ z₀ = G z₀ := by simp [hψ, hh0]
  have hGexp : ∀ w ∈ ball z₀ R, G w = G z₀ * Complex.exp (h w) := by
    intro w hw
    have := hconst w hw
    rw [hψz₀] at this
    simp only [hψ] at this
    rw [← this, mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
  have hre : ∀ w ∈ ball z₀ R, (h w).re ≤ Real.log M + 1 := by
    intro w hw
    have h1 := hGM w hw
    rw [hGexp w hw, norm_mul, Complex.norm_exp] at h1
    have hpos : 0 < ‖G z₀‖ := norm_pos_iff.mpr hGz₀
    have h2 : Real.exp (h w).re ≤ M := by
      have h1' : ‖G z₀‖ * Real.exp (h w).re ≤ ‖G z₀‖ * M := by linarith [h1]
      exact le_of_mul_le_mul_left h1' hpos
    have h3 : (h w).re ≤ Real.log M := by
      rw [← Real.exp_le_exp, Real.exp_log (by linarith)]; exact h2
    linarith
  have hA : 0 < Real.log M + 1 := by have := Real.log_nonneg hM; linarith
  have hBC : ∀ w, ‖w - z₀‖ ≤ 3 * R / 4 → ‖h w‖ ≤ 6 * (Real.log M + 1) := by
    intro w hw
    set f : ℂ → ℂ := fun u => h (z₀ + u) with hf
    have hfd : DifferentiableOn ℂ f (ball 0 R) := by
      intro u hu
      have hu' : z₀ + u ∈ ball z₀ R := by
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left]; simpa using hu
      exact ((hhd.differentiableAt (isOpen_ball.mem_nhds hu')).comp u
        (differentiableAt_id.const_add z₀)).differentiableWithinAt
    have hfmaps : MapsTo f (ball 0 R) {u | u.re ≤ Real.log M + 1} := by
      intro u hu
      have hu' : z₀ + u ∈ ball z₀ R := by
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left]; simpa using hu
      exact hre _ hu'
    have hwu : w - z₀ ∈ ball (0 : ℂ) R := by
      rw [mem_ball, dist_zero_right]; linarith
    have hf0 : f 0 = 0 := by simp [hf, hh0]
    have hbc := Complex.borelCaratheodory_zero hA hfd hfmaps hR hwu hf0
    simp only [hf, add_sub_cancel] at hbc
    have hden : R / 4 ≤ R - ‖w - z₀‖ := by linarith
    calc ‖h w‖ ≤ 2 * (Real.log M + 1) * ‖w - z₀‖ / (R - ‖w - z₀‖) := hbc
      _ ≤ 2 * (Real.log M + 1) * (3 * R / 4) / (R / 4) := by
          apply div_le_div₀ (by positivity) (by gcongr) (by positivity) hden
      _ = 6 * (Real.log M + 1) := by field_simp; ring
  have hcl : closedBall z (R / 4) ⊆ ball z₀ R := by
    intro w hw
    rw [mem_closedBall, dist_eq_norm] at hw
    rw [mem_ball, dist_eq_norm]
    calc ‖w - z₀‖ = ‖(w - z) + (z - z₀)‖ := by ring_nf
      _ ≤ ‖w - z‖ + ‖z - z₀‖ := norm_add_le _ _
      _ < R := by linarith
  have hdc : DiffContOnCl ℂ h (ball z (R / 4)) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball z (by positivity : R / 4 ≠ 0)]
    exact hhd.mono hcl
  have hsph : ∀ w ∈ sphere z (R / 4), ‖h w‖ ≤ 6 * (Real.log M + 1) := by
    intro w hw
    apply hBC
    rw [mem_sphere, dist_eq_norm] at hw
    calc ‖w - z₀‖ = ‖(w - z) + (z - z₀)‖ := by ring_nf
      _ ≤ ‖w - z‖ + ‖z - z₀‖ := norm_add_le _ _
      _ ≤ 3 * R / 4 := by linarith
  have hcauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by positivity) hdc hsph
  have hzball : z ∈ ball z₀ R := by rw [mem_ball, dist_eq_norm]; linarith
  have hhz : deriv h z = φ z := (hh z hzball).deriv
  rw [hhz] at hcauchy
  calc ‖deriv G z / G z‖ = ‖φ z‖ := rfl
    _ ≤ 6 * (Real.log M + 1) / (R / 4) := hcauchy
    _ = 24 * (Real.log M + 1) / R := by field_simp; ring
end Gallagher
end
section
open Complex Metric Set Filter Topology
namespace Gallagher
lemma remove_zero {f : ℂ → ℂ} {U : Set ℂ} (hf : AnalyticOnNhd ℂ f U) {ρ : ℂ} (hρ : ρ ∈ U)
    {m : ℕ} (hm : analyticOrderAt f ρ = m) :
    ∃ G : ℂ → ℂ, AnalyticOnNhd ℂ G U ∧ G ρ ≠ 0 ∧ ∀ z, f z = (z - ρ) ^ m * G z := by
  obtain ⟨g, hg, hgρ, hev⟩ := (hf ρ hρ).analyticOrderAt_eq_natCast.mp hm
  refine ⟨fun z => if z = ρ then g ρ else f z / (z - ρ) ^ m, ?_, by simpa using hgρ, ?_⟩
  · intro w hw
    by_cases hwρ : w = ρ
    · subst hwρ
      apply hg.congr
      filter_upwards [hev] with z hz
      by_cases hzρ : z = w
      · subst hzρ; simp
      · simp only [if_neg hzρ]
        rw [hz, smul_eq_mul]
        field_simp [pow_ne_zero m (sub_ne_zero.mpr hzρ)]
    · have hev2 : (fun z => f z / (z - ρ) ^ m) =ᶠ[𝓝 w]
          (fun z => if z = ρ then g ρ else f z / (z - ρ) ^ m) := by
        filter_upwards [isOpen_ne.mem_nhds hwρ] with z hz
        simp [hz]
      refine AnalyticAt.congr ?_ hev2
      exact (hf w hw).div ((analyticAt_id.sub analyticAt_const).pow m)
        (pow_ne_zero _ (sub_ne_zero.mpr hwρ))
  · intro z
    by_cases hzρ : z = ρ
    · subst hzρ
      have := hev.self_of_nhds
      simpa using this
    · simp only [if_neg hzρ]
      field_simp [pow_ne_zero m (sub_ne_zero.mpr hzρ)]
lemma remove_zeros {f : ℂ → ℂ} {U : Set ℂ} (hf : AnalyticOnNhd ℂ f U) (m : ℂ → ℕ)
    (Z : Finset ℂ) (hZU : ∀ ρ ∈ Z, ρ ∈ U) (hm : ∀ ρ ∈ Z, analyticOrderAt f ρ = m ρ) :
    ∃ G : ℂ → ℂ, AnalyticOnNhd ℂ G U ∧ (∀ ρ ∈ Z, G ρ ≠ 0) ∧
      ∀ z, f z = (∏ ρ ∈ Z, (z - ρ) ^ (m ρ)) * G z := by
  induction Z using Finset.induction_on with
  | empty => exact ⟨f, hf, by simp, fun z => by simp⟩
  | insert a S ha ih =>
    obtain ⟨G₁, hG₁, hG₁0, hG₁eq⟩ := ih (fun ρ hρ => hZU ρ (Finset.mem_insert_of_mem hρ))
      (fun ρ hρ => hm ρ (Finset.mem_insert_of_mem hρ))
    have haU := hZU a (Finset.mem_insert_self a S)
    have hPa : (∏ ρ ∈ S, (a - ρ) ^ (m ρ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun ρ hρ => pow_ne_zero _ (sub_ne_zero.mpr (fun h => ha (h ▸ hρ)))
    have hPan : AnalyticAt ℂ (fun z => ∏ ρ ∈ S, (z - ρ) ^ (m ρ)) a := by fun_prop
    have hord : analyticOrderAt G₁ a = m a := by
      have h1 : analyticOrderAt f a =
          analyticOrderAt ((fun z => ∏ ρ ∈ S, (z - ρ) ^ (m ρ)) * G₁) a := by
        congr 1; funext z; exact hG₁eq z
      have h0 : analyticOrderAt (fun z => ∏ ρ ∈ S, (z - ρ) ^ (m ρ)) a = 0 :=
        analyticOrderAt_eq_zero.mpr (Or.inr hPa)
      rw [analyticOrderAt_mul hPan (hG₁ a haU), h0, zero_add] at h1
      rw [← h1, hm a (Finset.mem_insert_self a S)]
    obtain ⟨G, hG, hGa, hGeq⟩ := remove_zero hG₁ haU hord
    refine ⟨G, hG, ?_, ?_⟩
    · intro ρ hρ
      rcases Finset.mem_insert.mp hρ with rfl | hρS
      · exact hGa
      · have := hG₁0 ρ hρS
        rw [hGeq ρ] at this
        exact right_ne_zero_of_mul this
    · intro z
      rw [hG₁eq z, hGeq z, Finset.prod_insert ha]
      ring
lemma orders_finite {f : ℂ → ℂ} {z₀ : ℂ} {R : ℝ} (hR : 0 ≤ R)
    (hf : AnalyticOnNhd ℂ f (closedBall z₀ R)) (hf0 : f z₀ ≠ 0) :
    ∀ ρ ∈ closedBall z₀ R, analyticOrderAt f ρ ≠ ⊤ := by
  intro ρ hρ
  have hz₀ : z₀ ∈ closedBall z₀ R := mem_closedBall_self hR
  refine hf.analyticOrderAt_ne_top_of_isPreconnected (convex_closedBall z₀ R).isPreconnected hz₀ hρ ?_
  rw [(analyticOrderAt_eq_zero (f := f)).mpr (Or.inr hf0)]
  exact ENat.zero_ne_top
theorem landau_logDeriv {f : ℂ → ℂ} {z₀ : ℂ} {R M : ℝ} (hR : 0 < R) (hM : 1 ≤ M)
    (hf : AnalyticOnNhd ℂ f (closedBall z₀ R)) (hf0 : f z₀ ≠ 0)
    (hfM : ∀ z ∈ sphere z₀ R, ‖f z‖ ≤ M * ‖f z₀‖)
    (Z : Finset ℂ) (hZ : ∀ ρ, ρ ∈ Z ↔ f ρ = 0 ∧ ‖ρ - z₀‖ ≤ R / 2)
    {z : ℂ} (hz : ‖z - z₀‖ ≤ R / 4) (hfz : f z ≠ 0) :
    ‖deriv f z / f z - ∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℂ) / (z - ρ)‖ ≤
      48 * (Real.log M + 1) / R := by
  set U : Set ℂ := {w | AnalyticAt ℂ f w} with hU
  have hfU : AnalyticOnNhd ℂ f U := fun w hw => hw
  have hcU : closedBall z₀ R ⊆ U := fun w hw => hf w hw
  have hZcl : ∀ ρ ∈ Z, ρ ∈ closedBall z₀ R := by
    intro ρ hρ
    rw [mem_closedBall, dist_eq_norm]
    have := ((hZ ρ).mp hρ).2; linarith
  have hfin := orders_finite hR.le hf hf0
  have hm : ∀ ρ ∈ Z, analyticOrderAt f ρ = (analyticOrderNatAt f ρ : ℕ∞) := fun ρ hρ =>
    (Nat.cast_analyticOrderNatAt (hfin ρ (hZcl ρ hρ))).symm
  obtain ⟨G, hG, hG0, hGeq⟩ :=
    remove_zeros hfU (analyticOrderNatAt f) Z (fun ρ hρ => hcU (hZcl ρ hρ)) hm
  set P : ℂ → ℂ := fun w => ∏ ρ ∈ Z, (w - ρ) ^ (analyticOrderNatAt f ρ) with hP
  have hfPG : f = fun w => P w * G w := funext hGeq
  have hGnz : ∀ w ∈ closedBall z₀ (R / 2), G w ≠ 0 := by
    intro w hw
    by_cases hwZ : w ∈ Z
    · exact hG0 w hwZ
    · have hfw : f w ≠ 0 := by
        intro h0
        apply hwZ
        rw [hZ]
        refine ⟨h0, ?_⟩
        rw [mem_closedBall, dist_eq_norm] at hw; exact hw
      intro hGw
      apply hfw
      rw [hGeq w, hGw, mul_zero]
  have hz₀Z : P z₀ ≠ 0 := by
    intro h; apply hf0; rw [hGeq z₀]; simp only [hP] at h; rw [h, zero_mul]
  have hGbound : ∀ w ∈ closedBall z₀ R, ‖G w‖ ≤ M * ‖G z₀‖ := by
    have hdc : DiffContOnCl ℂ G (ball z₀ R) := by
      apply DifferentiableOn.diffContOnCl
      rw [closure_ball z₀ hR.ne']
      exact fun w hw => (hG w (hcU hw)).differentiableAt.differentiableWithinAt
    intro w hw
    have hw' : w ∈ closure (ball z₀ R) := by rw [closure_ball z₀ hR.ne']; exact hw
    refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hdc ?_ hw'
    intro u hu
    rw [frontier_ball z₀ hR.ne', mem_sphere, dist_eq_norm] at hu
    have hfar : ∀ ρ ∈ Z, ‖z₀ - ρ‖ ≤ ‖u - ρ‖ := by
      intro ρ hρ
      have h1 := ((hZ ρ).mp hρ).2
      have h2 : ‖u - z₀‖ ≤ ‖u - ρ‖ + ‖ρ - z₀‖ := by
        calc ‖u - z₀‖ = ‖(u - ρ) + (ρ - z₀)‖ := by ring_nf
          _ ≤ _ := norm_add_le _ _
      rw [norm_sub_rev z₀ ρ]
      linarith
    have hPle : ‖P z₀‖ ≤ ‖P u‖ := by
      simp only [hP, norm_prod, norm_pow]
      exact Finset.prod_le_prod (fun ρ _ => by positivity)
        (fun ρ hρ => pow_le_pow_left₀ (norm_nonneg _) (hfar ρ hρ) _)
    have hPz₀pos : 0 < ‖P z₀‖ := norm_pos_iff.mpr hz₀Z
    have hfu := hfM u (by rw [mem_sphere, dist_eq_norm]; exact hu)
    rw [hGeq u, hGeq z₀, norm_mul, norm_mul] at hfu
    have hPupos : 0 < ‖P u‖ := lt_of_lt_of_le hPz₀pos hPle
    have : ‖P u‖ * ‖G u‖ ≤ ‖P u‖ * (M * ‖G z₀‖) := by
      calc ‖P u‖ * ‖G u‖ ≤ M * (‖P z₀‖ * ‖G z₀‖) := hfu
        _ ≤ M * (‖P u‖ * ‖G z₀‖) := by gcongr
        _ = ‖P u‖ * (M * ‖G z₀‖) := by ring
    exact le_of_mul_le_mul_left this hPupos
  have hGd : DifferentiableOn ℂ G (ball z₀ (R / 2)) := fun w hw =>
    (hG w (hcU (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith)) hw))).differentiableAt.differentiableWithinAt
  have hA := logDeriv_le_of_zeroFree (by positivity : 0 < R / 2) hM hGd
    (fun w hw => hGnz w (ball_subset_closedBall hw))
    (fun w hw => hGbound w (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith)) hw))
    (by linarith : ‖z - z₀‖ ≤ R / 2 / 2)
  have hzZ : ∀ ρ ∈ Z, z - ρ ≠ 0 := by
    intro ρ hρ h
    apply hfz
    rw [sub_eq_zero.mp h]
    exact ((hZ ρ).mp hρ).1
  have hPz : P z ≠ 0 := Finset.prod_ne_zero_iff.mpr fun ρ hρ => pow_ne_zero _ (hzZ ρ hρ)
  have hGz : G z ≠ 0 := by
    intro h; apply hfz; rw [hGeq z, h, mul_zero]
  have hzU : z ∈ U := hcU (by rw [mem_closedBall, dist_eq_norm]; linarith)
  have hlog : deriv f z / f z = (∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℂ) / (z - ρ)) + deriv G z / G z := by
    have h1 : deriv f z / f z = logDeriv (fun w => P w * G w) z := by
      rw [← hfPG]; rfl
    rw [h1, logDeriv_mul z hPz hGz (by simp only [hP]; fun_prop) (hG z hzU).differentiableAt]
    congr 1
    have hprod := logDeriv_prod (s := Z) (x := z)
      (f := fun ρ (w : ℂ) => (w - ρ) ^ (analyticOrderNatAt f ρ))
      (fun ρ hρ => pow_ne_zero _ (hzZ ρ hρ)) (fun ρ _ => by fun_prop)
    have hPeq : P = (fun w => ∏ ρ ∈ Z, (fun ρ (w : ℂ) => (w - ρ) ^ (analyticOrderNatAt f ρ)) ρ w) := by
      funext w; simp [hP]
    rw [hPeq, hprod]
    refine Finset.sum_congr rfl fun ρ hρ => ?_
    have hp := logDeriv_fun_pow (f := fun w : ℂ => w - ρ) (x := z) (by fun_prop)
      (analyticOrderNatAt f ρ)
    rw [hp, logDeriv_apply]
    simp only [deriv_sub_const, deriv_id'']
    field_simp
  rw [hlog, add_sub_cancel_left]
  calc ‖deriv G z / G z‖ ≤ 24 * (Real.log M + 1) / (R / 2) := hA
    _ = 48 * (Real.log M + 1) / R := by field_simp; ring
end Gallagher
end
section
open Complex Metric Set Filter Topology MeromorphicOn
namespace Gallagher
lemma divisor_eq_order {F : ℂ → ℂ} {U : Set ℂ} (hF : AnalyticOnNhd ℂ F U) {u : ℂ} (hu : u ∈ U)
    (hfin : analyticOrderAt F u ≠ ⊤) :
    divisor F U u = (analyticOrderNatAt F u : ℤ) := by
  rw [hF.divisor_apply hu, ← Nat.cast_analyticOrderNatAt hfin]
  simp
theorem exists_zero_finset {f : ℂ → ℂ} {z₀ : ℂ} {R r : ℝ} (hr : 0 ≤ r) (hrR : r ≤ R)
    (hf : AnalyticOnNhd ℂ f (closedBall z₀ R)) (hf0 : f z₀ ≠ 0) :
    ∃ Z : Finset ℂ, ∀ ρ, ρ ∈ Z ↔ f ρ = 0 ∧ ‖ρ - z₀‖ ≤ r := by
  set U := closedBall z₀ r
  have hfU : AnalyticOnNhd ℂ f U := hf.mono (closedBall_subset_closedBall hrR)
  have hfinU := orders_finite hr hfU hf0
  have hsupp := (divisor f U).finiteSupport (isCompact_closedBall z₀ r)
  have hsub : {ρ | f ρ = 0 ∧ ‖ρ - z₀‖ ≤ r} ⊆ (divisor f U).support := by
    intro ρ ⟨h0, hρ⟩
    have hρU : ρ ∈ U := by rw [mem_closedBall, dist_eq_norm]; exact hρ
    rw [Function.mem_support, divisor_eq_order hfU hρU (hfinU ρ hρU)]
    have hpos : analyticOrderAt f ρ ≠ 0 := by
      rw [Ne, analyticOrderAt_eq_zero]; push Not; exact ⟨hfU ρ hρU, h0⟩
    have : analyticOrderNatAt f ρ ≠ 0 := by
      intro h
      apply hpos
      rw [← Nat.cast_analyticOrderNatAt (hfinU ρ hρU), h, Nat.cast_zero]
    exact_mod_cast this
  refine ⟨(hsupp.subset hsub).toFinset, fun ρ => ?_⟩
  rw [Set.Finite.mem_toFinset]; rfl
theorem landau_count {f : ℂ → ℂ} {z₀ : ℂ} {R M : ℝ} (hR : 0 < R) (hM : 1 ≤ M)
    (hf : AnalyticOnNhd ℂ f (closedBall z₀ R)) (hf0 : f z₀ ≠ 0)
    (hfM : ∀ z ∈ sphere z₀ R, ‖f z‖ ≤ M * ‖f z₀‖)
    (Z : Finset ℂ) (hZ : ∀ ρ, ρ ∈ Z ↔ f ρ = 0 ∧ ‖ρ - z₀‖ ≤ R / 2) :
    ∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℝ) ≤ Real.log M / Real.log 2 := by
  set c : ℂ := (f z₀)⁻¹ with hc
  have hc0 : c ≠ 0 := inv_ne_zero hf0
  set F : ℂ → ℂ := fun z => f z * c with hF
  have hFa : AnalyticOnNhd ℂ F (closedBall z₀ R) := fun z hz => (hf z hz).mul analyticAt_const
  have hFz₀ : F z₀ = 1 := by simp [hF, hc, hf0]
  have hord : ∀ u ∈ closedBall z₀ R, analyticOrderAt F u = analyticOrderAt f u := by
    intro u hu
    have : F = f * (fun _ => c) := rfl
    rw [this, analyticOrderAt_mul (hf u hu) analyticAt_const,
      (analyticOrderAt_eq_zero (f := fun _ : ℂ => c)).mpr (Or.inr hc0), add_zero]
  have habsR : |R| = R := abs_of_pos hR
  have habsr : |R / 2| = R / 2 := abs_of_pos (by positivity)
  have hJ := AnalyticOnNhd.sum_divisor_le (c := z₀) (r := R / 2) (R := R) (M := M) (f := F)
    (by rw [habsr]; positivity) (by rw [habsr, habsR]; linarith) hM (by rw [habsR]; exact hFa)
    (by rw [hFz₀]; exact one_ne_zero)
    (by
      intro z hz
      rw [habsR] at hz
      have := hfM z hz
      simp only [hF, norm_mul, hc, norm_inv]
      rw [mul_inv_le_iff₀ (norm_pos_iff.mpr hf0)]
      linarith)
  rw [hFz₀, norm_one, div_one, show R / (R / 2) = 2 by field_simp] at hJ
  rw [habsr] at hJ
  set U := closedBall z₀ (R / 2)
  have hFU : AnalyticOnNhd ℂ F U := hFa.mono (closedBall_subset_closedBall (by linarith))
  have hfin := orders_finite hR.le hf hf0
  have hsupp : (Function.support (divisor F U)) ⊆ (Z : Set ℂ) := by
    intro u hu
    rw [Function.mem_support] at hu
    have huU : u ∈ U := by
      by_contra h
      exact hu (Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ h)
    have huR : u ∈ closedBall z₀ R := closedBall_subset_closedBall (by linarith) huU
    rw [Finset.mem_coe, hZ]
    refine ⟨?_, by rw [mem_closedBall, dist_eq_norm] at huU; exact huU⟩
    by_contra hfu
    apply hu
    rw [divisor_eq_order hFU huU (by rw [hord u huR]; exact hfin u huR)]
    have : analyticOrderAt F u = 0 := by
      rw [hord u huR]; exact analyticOrderAt_eq_zero.mpr (Or.inr hfu)
    simp [analyticOrderNatAt, this]
  rw [finsum_eq_sum_of_support_subset _ hsupp] at hJ
  have hZU : ∀ ρ ∈ Z, ρ ∈ U := by
    intro ρ hρ; rw [mem_closedBall, dist_eq_norm]; exact ((hZ ρ).mp hρ).2
  have heq : ∀ ρ ∈ Z, (divisor F U ρ : ℝ) = (analyticOrderNatAt f ρ : ℝ) := by
    intro ρ hρ
    have hρR : ρ ∈ closedBall z₀ R := closedBall_subset_closedBall (by linarith) (hZU ρ hρ)
    rw [divisor_eq_order hFU (hZU ρ hρ) (by rw [hord ρ hρR]; exact hfin ρ hρR)]
    simp [analyticOrderNatAt, hord ρ hρR]
  push_cast at hJ
  calc ∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℝ) = ∑ ρ ∈ Z, (divisor F U ρ : ℝ) :=
        Finset.sum_congr rfl fun ρ hρ => (heq ρ hρ).symm
    _ ≤ Real.log M / Real.log 2 := hJ
end Gallagher
end
section
open Complex Metric Set Filter Topology
namespace Gallagher
noncomputable def Mland (K : ℝ) (r : ℕ) (t : ℝ) : ℝ := K * (r : ℝ) ^ 2 * (|t| + 5) ^ 2
lemma one_le_Mland {K : ℝ} (hK : 1 ≤ K) {r : ℕ} (hr : 1 ≤ r) (t : ℝ) : 1 ≤ Mland K r t := by
  unfold Mland
  have h1 : (1 : ℝ) ≤ (r : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hr)
  have h2 : (1 : ℝ) ≤ (|t| + 5) ^ 2 := by nlinarith [abs_nonneg t]
  have h3 : (1 : ℝ) ≤ K * (r : ℝ) ^ 2 := by nlinarith
  nlinarith
theorem Lent_setup : ∃ K : ℝ, 1 ≤ K ∧ ∀ (r : ℕ) (χ : DirichletCharacter ℂ r), 1 ≤ r → χ.IsPrimitive →
    ∀ t : ℝ, ∃ R : ℝ, 7 / 8 ≤ R ∧ R ≤ 22 / 25 ∧ Lent χ (23 / 20 + I * t) ≠ 0 ∧
      ∀ z ∈ sphere (23 / 20 + I * t : ℂ) R,
        ‖Lent χ z‖ ≤ Mland K r t * ‖Lent χ (23 / 20 + I * t)‖ := by
  obtain ⟨Cζ, hCζ, hζ⟩ := Lzeta_sphere_bound
  have hS := S₀_pos
  refine ⟨max 1 (max (Cζ * (20 * S₀ / 3)) (Kz * S₀)), le_max_left _ _, ?_⟩
  intro r χ hr hχ t
  set K := max 1 (max (Cζ * (20 * S₀ / 3)) (Kz * S₀)) with hKdef
  set z₀ : ℂ := 23 / 20 + I * t with hz₀
  have hre : z₀.re = 23 / 20 := by simp [hz₀]
  have ht5 : 0 ≤ (|t| + 5) ^ 2 := by positivity
  have hr2 : (1 : ℝ) ≤ (r : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hr)
  by_cases hr1 : r = 1
  · obtain ⟨R, hR1, hR2, hbd⟩ := hζ t
    have hL : Lent χ = Lzeta := by unfold Lent; rw [if_pos hr1]
    have hlow := Lzeta_center_lower t
    have hlow0 : 0 < ‖Lzeta z₀‖ := lt_of_lt_of_le (by positivity) hlow
    refine ⟨R, hR1, hR2, ?_, ?_⟩
    · rw [hL]; exact norm_pos_iff.mp hlow0
    · intro z hz
      rw [hL]
      have h1 := hbd z hz
      have h2 : 1 ≤ (20 * S₀ / 3) * ‖Lzeta z₀‖ := by
        have := mul_le_mul_of_nonneg_left hlow (show 0 ≤ 20 * S₀ / 3 by positivity)
        rwa [show 20 * S₀ / 3 * (3 / 20 / S₀) = 1 by field_simp] at this
      calc ‖Lzeta z‖ ≤ Cζ * (|t| + 5) ^ 2 := h1
        _ ≤ Cζ * (|t| + 5) ^ 2 * ((20 * S₀ / 3) * ‖Lzeta z₀‖) := by
            have : 0 ≤ Cζ * (|t| + 5) ^ 2 := by positivity
            nlinarith
        _ = (Cζ * (20 * S₀ / 3)) * 1 * (|t| + 5) ^ 2 * ‖Lzeta z₀‖ := by ring
        _ ≤ K * (r : ℝ) ^ 2 * (|t| + 5) ^ 2 * ‖Lzeta z₀‖ := by
            gcongr
            exact le_trans (le_max_left _ _) (le_max_right _ _)
        _ = Mland K r t * ‖Lzeta z₀‖ := by rfl
  · have : NeZero r := ⟨by omega⟩
    have hχ1 := ne_one_of_primitive (by omega) χ hχ
    have hL : Lent χ = χ.LFunction := by rw [Lent_eq_Lfun χ hr1, Lfun_eq]
    have hlow := norm_LFunction_ge χ hre
    have hlow0 : 0 < ‖χ.LFunction z₀‖ := lt_of_lt_of_le (by positivity) hlow
    refine ⟨22 / 25, by norm_num, le_refl _, ?_, ?_⟩
    · rw [hL]; exact norm_pos_iff.mp hlow0
    · intro z hz
      rw [hL]
      have hball : z ∈ ball (2 + I * t : ℂ) (7 / 4 : ℝ) := by
        rw [mem_sphere, dist_eq_norm] at hz
        rw [mem_ball, dist_eq_norm]
        calc ‖z - (2 + I * t)‖ = ‖(z - z₀) + (-(17 / 20 : ℂ))‖ := by rw [hz₀]; ring_nf
          _ ≤ ‖z - z₀‖ + ‖(-(17 / 20 : ℂ))‖ := norm_add_le _ _
          _ < 7 / 4 := by
              rw [hz, norm_neg]
              have : ‖(17 / 20 : ℂ)‖ = 17 / 20 := by
                rw [show (17 / 20 : ℂ) = ((17 / 20 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real]
                norm_num
              rw [this]; norm_num
      have h1 := norm_LFunction_le_ball t χ hχ1 hball
      have h2 : 1 ≤ S₀ * ‖χ.LFunction z₀‖ := by
        have := mul_le_mul_of_nonneg_left hlow hS.le
        rwa [show S₀ * (1 / S₀) = 1 by field_simp] at this
      have h4 : (4 + |t|) ≤ (|t| + 5) ^ 2 := by nlinarith [abs_nonneg t]
      calc ‖χ.LFunction z‖ ≤ (4 + |t|) * (r : ℝ) ^ 2 * Kz := h1
        _ ≤ (|t| + 5) ^ 2 * (r : ℝ) ^ 2 * Kz := by
            have := Kz_nonneg
            gcongr
        _ ≤ (|t| + 5) ^ 2 * (r : ℝ) ^ 2 * Kz * (S₀ * ‖χ.LFunction z₀‖) := by
            have : 0 ≤ (|t| + 5) ^ 2 * (r : ℝ) ^ 2 * Kz := by have := Kz_nonneg; positivity
            nlinarith
        _ = (Kz * S₀) * (r : ℝ) ^ 2 * (|t| + 5) ^ 2 * ‖χ.LFunction z₀‖ := by ring
        _ ≤ K * (r : ℝ) ^ 2 * (|t| + 5) ^ 2 * ‖χ.LFunction z₀‖ := by
            gcongr
            exact le_trans (le_max_right _ _) (le_max_right _ _)
        _ = Mland K r t * ‖χ.LFunction z₀‖ := rfl
theorem Lent_landau : ∃ K : ℝ, 1 ≤ K ∧ ∀ (r : ℕ) (χ : DirichletCharacter ℂ r), 1 ≤ r → χ.IsPrimitive →
    ∀ t : ℝ, ∃ R : ℝ, 7 / 8 ≤ R ∧ R ≤ 22 / 25 ∧ ∃ Z : Finset ℂ,
      (∀ ρ, ρ ∈ Z ↔ Lent χ ρ = 0 ∧ ‖ρ - (23 / 20 + I * t)‖ ≤ R / 2) ∧
      (∑ ρ ∈ Z, (analyticOrderNatAt (Lent χ) ρ : ℝ) ≤ Real.log (Mland K r t) / Real.log 2) ∧
      ∀ z : ℂ, ‖z - (23 / 20 + I * t)‖ ≤ R / 4 → Lent χ z ≠ 0 →
        ‖deriv (Lent χ) z / Lent χ z - ∑ ρ ∈ Z, (analyticOrderNatAt (Lent χ) ρ : ℂ) / (z - ρ)‖ ≤
          55 * (Real.log (Mland K r t) + 1) := by
  obtain ⟨K, hK, hset⟩ := Lent_setup
  refine ⟨K, hK, fun r χ hr hχ t => ?_⟩
  obtain ⟨R, hR1, hR2, h0, hbd⟩ := hset r χ hr hχ t
  have hRpos : 0 < R := by linarith
  have hM := one_le_Mland hK hr t
  have hf : AnalyticOnNhd ℂ (Lent χ) (closedBall (23 / 20 + I * t) R) := fun z _ =>
    (differentiable_Lent hr χ hχ).analyticAt z
  obtain ⟨Z, hZ⟩ := exists_zero_finset (R := R) (r := R / 2) (by linarith) (by linarith) hf h0
  refine ⟨R, hR1, hR2, Z, hZ, landau_count hRpos hM hf h0 hbd Z hZ, ?_⟩
  intro z hz hzne
  have h := landau_logDeriv hRpos hM hf h0 hbd Z hZ hz hzne
  refine h.trans ?_
  have hlog : 0 ≤ Real.log (Mland K r t) + 1 := by have := Real.log_nonneg hM; linarith
  rw [div_le_iff₀ hRpos]
  nlinarith
end Gallagher
end
section
open Complex Filter Topology LSeries
namespace Gallagher
noncomputable def vmCoef {r : ℕ} (χ : DirichletCharacter ℂ r) : ℕ → ℂ :=
  fun n => χ (n : ZMod r) * ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)
noncomputable def vmLS {r : ℕ} (χ : DirichletCharacter ℂ r) (s : ℂ) : ℂ := LSeries (vmCoef χ) s
lemma vmCoef_eq {r : ℕ} (χ : DirichletCharacter ℂ r) :
    vmCoef χ = (fun n : ℕ => χ (n : ZMod r)) *
      (fun n : ℕ => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) := rfl
lemma vmLS_summable {r : ℕ} (χ : DirichletCharacter ℂ r) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (vmCoef χ) s := by
  rw [vmCoef_eq]; exact DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ hs
lemma vmLS_eq {r : ℕ} [NeZero r] (χ : DirichletCharacter ℂ r) {s : ℂ} (hs : 1 < s.re) :
    vmLS χ s = -deriv (Lfun χ) s / Lfun χ s := by
  rw [vmLS, vmCoef_eq, DirichletCharacter.LSeries_twist_vonMangoldt_eq χ hs, Lfun_eq]
  have hev : χ.LFunction =ᶠ[𝓝 s] LSeries (fun n : ℕ => χ (n : ZMod r)) := by
    have hV : {z : ℂ | 1 < z.re} ∈ 𝓝 s := (continuous_re.isOpen_preimage _ isOpen_Ioi).mem_nhds hs
    filter_upwards [hV] with z hz
    exact DirichletCharacter.LFunction_eq_LSeries χ hz
  rw [hev.deriv_eq, DirichletCharacter.LFunction_eq_LSeries χ hs]
lemma re_three_four_one {z : ℂ} (hz : ‖z‖ = 1) : 0 ≤ (3 + 4 * z + z ^ 2).re := by
  have h : z.re ^ 2 + z.im ^ 2 = 1 := by
    have := Complex.sq_norm z
    rw [hz, Complex.normSq_apply] at this
    nlinarith
  simp only [add_re, mul_re, pow_two, re_ofNat, im_ofNat]
  norm_num
  nlinarith [sq_nonneg (1 + z.re)]
lemma norm_natCast_cpow_I_mul {n : ℕ} (hn : n ≠ 0) (γ : ℝ) : ‖(n : ℂ) ^ (-(γ * I))‖ = 1 := by
  rw [Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]
  simp
lemma term_vm {r : ℕ} (χ : DirichletCharacter ℂ r) {n : ℕ} (hn : n ≠ 0) (σ γ : ℝ) :
    term (vmCoef χ) ((σ : ℂ) + γ * I) n =
      (((ArithmeticFunction.vonMangoldt n : ℝ) * (n : ℝ) ^ (-σ) : ℝ) : ℂ) *
        (χ (n : ZMod r) * (n : ℂ) ^ (-(γ * I))) := by
  rw [term_of_ne_zero hn, vmCoef]
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have e1 : (((n : ℝ) ^ (-σ) : ℝ) : ℂ) = ((n : ℂ) ^ (σ : ℂ))⁻¹ := by
    rw [Complex.ofReal_cpow (Nat.cast_nonneg n), Complex.ofReal_neg, Complex.cpow_neg,
      Complex.ofReal_natCast]
  rw [Complex.cpow_add _ _ hn', Complex.ofReal_mul, e1, Complex.cpow_neg]
  have h1 : (n : ℂ) ^ (σ : ℂ) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]; tauto
  have h2 : (n : ℂ) ^ ((γ : ℂ) * I) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]; tauto
  field_simp
lemma re_ofReal_mul' (x : ℝ) (w : ℂ) : ((x : ℂ) * w).re = x * w.re := by simp
lemma vmLS_re_eq {r : ℕ} (χ : DirichletCharacter ℂ r) {s : ℂ} (hs : 1 < s.re) :
    (vmLS χ s).re = ∑' n, (term (vmCoef χ) s n).re := by
  rw [vmLS, LSeries, Complex.re_tsum (vmLS_summable χ hs)]
lemma summable_re_term {r : ℕ} (χ : DirichletCharacter ℂ r) {s : ℂ} (hs : 1 < s.re) :
    Summable (fun n => (term (vmCoef χ) s n).re) :=
  (Complex.reCLM.summable (vmLS_summable χ hs))
lemma cpow_two_mul_I {n : ℕ} (γ : ℝ) :
    (n : ℂ) ^ (-(((2 * γ : ℝ) : ℂ) * I)) = ((n : ℂ) ^ (-((γ : ℂ) * I))) ^ 2 := by
  rw [← Complex.cpow_nat_mul]
  congr 1
  push_cast; ring
theorem three_four_one {r : ℕ} (χ : DirichletCharacter ℂ r) {σ : ℝ} (hσ : 1 < σ) (γ : ℝ) :
    0 ≤ 3 * (vmLS (1 : DirichletCharacter ℂ r) ((σ : ℂ) + ((0 : ℝ) : ℂ) * I)).re +
      4 * (vmLS χ ((σ : ℂ) + (γ : ℂ) * I)).re +
      (vmLS (χ ^ 2) ((σ : ℂ) + ((2 * γ : ℝ) : ℂ) * I)).re := by
  have hre : ∀ g : ℝ, 1 < ((σ : ℂ) + (g : ℂ) * I).re := fun g => by simpa using hσ
  rw [vmLS_re_eq _ (hre 0), vmLS_re_eq _ (hre γ), vmLS_re_eq _ (hre (2 * γ)),
    ← tsum_mul_left, ← tsum_mul_left,
    ← ((summable_re_term _ (hre 0)).mul_left 3).tsum_add ((summable_re_term _ (hre γ)).mul_left 4),
    ← (((summable_re_term _ (hre 0)).mul_left 3).add
      ((summable_re_term _ (hre γ)).mul_left 4)).tsum_add (summable_re_term _ (hre (2 * γ)))]
  apply tsum_nonneg
  intro n
  rcases eq_or_ne n 0 with rfl | hn
  · simp [term_zero]
  rw [term_vm _ hn, term_vm _ hn, term_vm _ hn, re_ofReal_mul', re_ofReal_mul', re_ofReal_mul']
  set Lx : ℝ := ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-σ) with hLx
  have hLx0 : 0 ≤ Lx := mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity)
  set u : ℂ := (n : ℂ) ^ (-((γ : ℂ) * I)) with hu
  have hu1 : ‖u‖ = 1 := norm_natCast_cpow_I_mul hn γ
  have hu0 : (n : ℂ) ^ (-(((0 : ℝ) : ℂ) * I)) = 1 := by simp
  rw [hu0, cpow_two_mul_I, ← hu, MulChar.pow_apply' χ (by norm_num)]
  by_cases hunit : IsUnit (n : ZMod r)
  · rw [MulChar.one_apply hunit]
    have hχ1 : ‖χ (n : ZMod r)‖ = 1 := χ.unit_norm_eq_one hunit.unit
    set z := χ (n : ZMod r) * u with hz
    have hz1 : ‖z‖ = 1 := by rw [hz, norm_mul, hχ1, hu1, one_mul]
    have hzz : χ (n : ZMod r) ^ 2 * u ^ 2 = z ^ 2 := by rw [hz]; ring
    rw [hzz]
    have h := re_three_four_one hz1
    simp only [add_re, mul_re, re_ofNat, im_ofNat] at h
    have e : 3 * (Lx * (1 * 1 : ℂ).re) + 4 * (Lx * z.re) + Lx * (z ^ 2).re =
        Lx * (3 + 4 * z.re + (z ^ 2).re) := by simp; ring
    rw [e]
    apply mul_nonneg hLx0
    norm_num at h ⊢
    linarith
  · rw [MulChar.map_nonunit _ hunit, χ.map_nonunit hunit]
    simp
theorem zeta_plus_nonneg {r : ℕ} (χ : DirichletCharacter ℂ r) {σ : ℝ} (hσ : 1 < σ) :
    0 ≤ (vmLS (1 : DirichletCharacter ℂ 1) ((σ : ℂ) + ((0 : ℝ) : ℂ) * I)).re +
      (vmLS χ ((σ : ℂ) + ((0 : ℝ) : ℂ) * I)).re := by
  have hre : 1 < ((σ : ℂ) + ((0 : ℝ) : ℂ) * I).re := by simpa using hσ
  rw [vmLS_re_eq _ hre, vmLS_re_eq _ hre,
    ← (summable_re_term _ hre).tsum_add (summable_re_term _ hre)]
  apply tsum_nonneg
  intro n
  rcases eq_or_ne n 0 with rfl | hn
  · simp [term_zero]
  rw [term_vm _ hn, term_vm _ hn, re_ofReal_mul', re_ofReal_mul']
  have hLx0 : 0 ≤ ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-σ) :=
    mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity)
  have hu0 : (n : ℂ) ^ (-(((0 : ℝ) : ℂ) * I)) = 1 := by simp
  rw [hu0, mul_one, mul_one, ← mul_add]
  apply mul_nonneg hLx0
  have h1 : (1 : DirichletCharacter ℂ 1) (n : ZMod 1) = 1 :=
    MulChar.one_apply (isUnit_of_subsingleton _)
  rw [h1, one_re]
  have h2 := Complex.re_le_norm (-(χ (n : ZMod r)))
  rw [norm_neg] at h2
  have h3 := χ.norm_le_one (n : ZMod r)
  simp at h2
  linarith
end Gallagher
end
section
open Complex Filter Topology LSeries
namespace Gallagher
theorem primePow_vm_le {p : ℕ} (hp : p.Prime) {σ : ℝ} (hσ : 1 < σ) :
    ∑' n : ℕ, (if IsPrimePow n ∧ n.minFac = p then
      ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-σ) else 0) ≤ Real.log p := by
  set f : ℕ → ℝ := fun n => if IsPrimePow n ∧ n.minFac = p then
    ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-σ) else 0 with hf
  have hinj : Function.Injective (fun k : ℕ => p ^ (k + 1)) := by
    intro a b h
    have := Nat.pow_right_injective hp.two_le h
    omega
  have hsupp : Function.support f ⊆ Set.range (fun k : ℕ => p ^ (k + 1)) := by
    intro n hn
    rw [Function.mem_support] at hn
    simp only [hf] at hn
    split_ifs at hn with h
    · obtain ⟨hpp, hmin⟩ := h
      obtain ⟨q, k, hq, hk, rfl⟩ := (isPrimePow_nat_iff _).mp hpp
      rw [Nat.Prime.pow_minFac hq hk.ne'] at hmin
      subst hmin
      exact ⟨k - 1, by show q ^ (k - 1 + 1) = q ^ k; rw [Nat.sub_add_cancel hk]⟩
    · exact absurd rfl hn
  rw [← hinj.tsum_eq hsupp]
  set x : ℝ := (p : ℝ) ^ (-σ) with hx
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hx0 : 0 < x := by positivity
  have hxh : x ≤ 1 / 2 := by
    have h1 : x ≤ (p : ℝ) ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hp1.le (by linarith)
    rw [Real.rpow_neg_one] at h1
    have h2 : (p : ℝ)⁻¹ ≤ 1 / 2 := by
      rw [inv_eq_one_div]; apply one_div_le_one_div_of_le (by norm_num)
      exact_mod_cast hp.two_le
    linarith
  have hterm : ∀ k : ℕ, f (p ^ (k + 1)) = Real.log p * x ^ (k + 1) := by
    intro k
    have hpp : IsPrimePow (p ^ (k + 1)) := (hp.isPrimePow).pow (by omega)
    simp only [hf, hpp, Nat.Prime.pow_minFac hp (by omega : k + 1 ≠ 0), and_self, if_true,
      ArithmeticFunction.vonMangoldt_apply_pow (by omega : k + 1 ≠ 0),
      ArithmeticFunction.vonMangoldt_apply_prime hp]
    congr 1
    rw [hx, Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), mul_comm,
      Real.rpow_mul (by positivity), Real.rpow_natCast]
  simp_rw [hterm]
  have hgeom : Summable (fun k : ℕ => x ^ k) := summable_geometric_of_lt_one hx0.le (by linarith)
  rw [tsum_mul_left]
  have h1 : ∑' k : ℕ, x ^ (k + 1) = x * (1 - x)⁻¹ := by
    simp_rw [pow_succ', tsum_mul_left, tsum_geometric_of_lt_one hx0.le (by linarith)]
  rw [h1]
  have hlog : 0 ≤ Real.log p := Real.log_nonneg hp1.le
  have h2 : x * (1 - x)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one (by linarith)]; linarith
  calc Real.log p * (x * (1 - x)⁻¹) ≤ Real.log p * 1 := mul_le_mul_of_nonneg_left h2 hlog
    _ = Real.log p := mul_one _
lemma summable_vm_rpow {σ : ℝ} (hσ : 1 < σ) :
    Summable (fun n : ℕ => ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-σ)) := by
  have h := ArithmeticFunction.LSeriesSummable_vonMangoldt (s := (σ : ℂ)) (by simpa using hσ)
  have h2 := h.norm
  refine h2.congr fun n => ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp [term_zero]
  rw [norm_term_eq, if_neg hn]
  simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
    Complex.ofReal_re]
  rw [Real.rpow_neg (Nat.cast_nonneg n), div_eq_mul_inv]
theorem nonCoprime_vm_le {r : ℕ} (hr : 1 ≤ r) {σ : ℝ} (hσ : 1 < σ) :
    ∑' n : ℕ, (if Nat.Coprime n r then 0 else
      ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-σ)) ≤ Real.log r := by
  have hpt : ∀ n : ℕ, (if Nat.Coprime n r then 0 else ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-σ)) =
      ∑ p ∈ r.primeFactors, (if IsPrimePow n ∧ n.minFac = p then
        ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-σ) else 0) := by
    intro n
    by_cases hpp : IsPrimePow n
    · obtain ⟨q, k, hq, hk, rfl⟩ := (isPrimePow_nat_iff _).mp hpp
      rw [Nat.Prime.pow_minFac hq hk.ne']
      simp only [hpp, true_and, Finset.sum_ite_eq]
      have hcop : Nat.Coprime (q ^ k) r ↔ ¬ q ∣ r := by
        rw [Nat.coprime_pow_left_iff hk, Nat.Prime.coprime_iff_not_dvd hq]
      have hmem : q ∈ r.primeFactors ↔ q ∣ r := by
        rw [Nat.mem_primeFactors]; constructor
        · exact fun h => h.2.1
        · exact fun h => ⟨hq, h, by omega⟩
      by_cases hd : q ∣ r
      · rw [if_neg (by rw [hcop]; exact not_not.mpr hd), if_pos (hmem.mpr hd)]
      · rw [if_pos (hcop.mpr hd), if_neg (fun h => hd (hmem.mp h))]
    · have hΛ : ArithmeticFunction.vonMangoldt n = 0 := by
        rw [ArithmeticFunction.vonMangoldt_apply, if_neg hpp]
      simp [hpp, hΛ]
  simp_rw [hpt]
  have hsum : ∀ p ∈ r.primeFactors, Summable (fun n : ℕ => if IsPrimePow n ∧ n.minFac = p then
      ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-σ) else 0) := by
    intro p _
    refine (summable_vm_rpow hσ).of_nonneg_of_le (fun n => ?_) (fun n => ?_)
    · split_ifs
      · exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity)
      · exact le_refl 0
    · split_ifs
      · exact le_refl _
      · exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity)
  rw [Summable.tsum_finsetSum hsum]
  calc ∑ p ∈ r.primeFactors, ∑' n : ℕ, (if IsPrimePow n ∧ n.minFac = p then
        ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-σ) else 0)
      ≤ ∑ p ∈ r.primeFactors, Real.log p :=
        Finset.sum_le_sum fun p hp => primePow_vm_le (Nat.prime_of_mem_primeFactors hp) hσ
    _ = Real.log (∏ p ∈ r.primeFactors, (p : ℝ)) := by
        rw [Real.log_prod]
        intro p hp
        exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
    _ ≤ Real.log r := by
        apply Real.log_le_log
        · exact Finset.prod_pos fun p hp => Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors hp).pos
        · have := Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd r)
          rw [← Nat.cast_prod]
          exact_mod_cast this
theorem vmLS_re_le_of_agree {r r' : ℕ} (hr : 1 ≤ r) (χ : DirichletCharacter ℂ r)
    (ψ : DirichletCharacter ℂ r') (h : ∀ n : ℕ, Nat.Coprime n r → χ (n : ZMod r) = ψ (n : ZMod r'))
    {σ : ℝ} (hσ : 1 < σ) (γ : ℝ) :
    (vmLS χ ((σ : ℂ) + (γ : ℂ) * I)).re ≤ (vmLS ψ ((σ : ℂ) + (γ : ℂ) * I)).re + Real.log r := by
  have hre : 1 < ((σ : ℂ) + (γ : ℂ) * I).re := by simpa using hσ
  set g : ℕ → ℝ := fun n => if Nat.Coprime n r then 0 else
    ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-σ) with hg
  have hgs : Summable g := by
    refine (summable_vm_rpow hσ).of_nonneg_of_le (fun n => ?_) (fun n => ?_)
    · show 0 ≤ (if Nat.Coprime n r then 0 else ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-σ))
      split_ifs
      · exact le_refl 0
      · exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity)
    · show (if Nat.Coprime n r then 0 else ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-σ)) ≤ _
      split_ifs
      · exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity)
      · exact le_refl _
  rw [vmLS_re_eq _ hre, vmLS_re_eq _ hre]
  have hpt : ∀ n, (term (vmCoef χ) ((σ : ℂ) + (γ : ℂ) * I) n).re ≤
      (term (vmCoef ψ) ((σ : ℂ) + (γ : ℂ) * I) n).re + g n := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp only [term_zero, zero_re, zero_add]
      show 0 ≤ (if Nat.Coprime 0 r then 0 else ArithmeticFunction.vonMangoldt 0 * ((0 : ℕ) : ℝ) ^ (-σ))
      split_ifs <;> simp
    rw [term_vm _ hn, term_vm _ hn, re_ofReal_mul', re_ofReal_mul']
    set Lx : ℝ := ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-σ) with hLx
    have hLx0 : 0 ≤ Lx := mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity)
    by_cases hc : Nat.Coprime n r
    · rw [h n hc]
      have hg0 : g n = 0 := by
        show (if Nat.Coprime n r then (0 : ℝ) else _) = 0
        exact if_pos hc
      rw [hg0, add_zero]
    · have hnu : ¬ IsUnit (n : ZMod r) := by
        rwa [ZMod.isUnit_iff_coprime]
      rw [χ.map_nonunit hnu, zero_mul, zero_re, mul_zero]
      simp only [hg, if_neg hc]
      have hb : -(ψ (n : ZMod r') * (n : ℂ) ^ (-((γ : ℂ) * I))).re ≤ 1 := by
        have h1 := Complex.abs_re_le_norm (ψ (n : ZMod r') * (n : ℂ) ^ (-((γ : ℂ) * I)))
        rw [norm_mul, norm_natCast_cpow_I_mul hn γ, mul_one] at h1
        have h2 := neg_abs_le (ψ (n : ZMod r') * (n : ℂ) ^ (-((γ : ℂ) * I))).re
        have h3 := ψ.norm_le_one (n : ZMod r')
        linarith
      nlinarith
  calc ∑' n, (term (vmCoef χ) ((σ : ℂ) + (γ : ℂ) * I) n).re
      ≤ ∑' n, ((term (vmCoef ψ) ((σ : ℂ) + (γ : ℂ) * I) n).re + g n) :=
        (summable_re_term χ hre).tsum_le_tsum hpt ((summable_re_term ψ hre).add hgs)
    _ = ∑' n, (term (vmCoef ψ) ((σ : ℂ) + (γ : ℂ) * I) n).re + ∑' n, g n :=
        (summable_re_term ψ hre).tsum_add hgs
    _ ≤ _ := by
        have := nonCoprime_vm_le hr hσ
        linarith
end Gallagher
end
section
open Complex Filter Topology LSeries ComplexConjugate
namespace Gallagher
lemma re_one_div_nonneg {s ρ : ℂ} (h : ρ.re ≤ s.re) : 0 ≤ (1 / (s - ρ)).re := by
  rw [one_div, Complex.inv_re]
  apply div_nonneg _ (Complex.normSq_nonneg _)
  simp; linarith
lemma re_lt_one_of_zero {r : ℕ} [NeZero r] (χ : DirichletCharacter ℂ r) {ρ : ℂ} (h0 : Lfun χ ρ = 0)
    (h1 : ρ ≠ 1) : ρ.re < 1 := by
  by_contra hge
  push Not at hge
  rw [Lfun_eq] at h0
  exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inr h1) hge h0
theorem vmLS_re_upper : ∃ K : ℝ, 1 ≤ K ∧ ∀ (r : ℕ) (ψ : DirichletCharacter ℂ r), 1 ≤ r →
    ψ.IsPrimitive → ∀ (σ γ : ℝ), 1 < σ → σ ≤ 6 / 5 →
    ∃ Z : Finset ℂ, (∀ ρ ∈ Z, Lfun ψ ρ = 0 ∧ ρ ≠ 1 ∧ ρ.re < 1 ∧ 1 ≤ analyticOrderNatAt (Lent ψ) ρ) ∧
      (∀ ρ, Lfun ψ ρ = 0 → ρ ≠ 1 → ‖ρ - (23 / 20 + I * γ)‖ ≤ 7 / 16 → ρ ∈ Z) ∧
      (vmLS ψ ((σ : ℂ) + (γ : ℂ) * I)).re ≤
        -(∑ ρ ∈ Z, (analyticOrderNatAt (Lent ψ) ρ : ℝ) * (1 / ((σ : ℂ) + (γ : ℂ) * I - ρ)).re) +
          (if r = 1 then (1 / ((σ : ℂ) + (γ : ℂ) * I - 1)).re else 0) +
          55 * (Real.log (Mland K r γ) + 1) := by
  obtain ⟨K, hK, hland⟩ := Lent_landau
  refine ⟨K, hK, fun r ψ hr hψ σ γ hσ hσ2 => ?_⟩
  have : NeZero r := ⟨by omega⟩
  obtain ⟨R, hR1, hR2, Z, hZ, -, hlog⟩ := hland r ψ hr hψ γ
  set z : ℂ := (σ : ℂ) + (γ : ℂ) * I with hz
  have hzre : z.re = σ := by simp [hz]
  have hz1 : z ≠ 1 := by intro h; rw [h] at hzre; simp at hzre; linarith
  have hzL : Lfun ψ z ≠ 0 := by
    intro h; exact absurd (re_lt_one_of_zero ψ h hz1) (by rw [hzre]; linarith)
  have hzE : Lent ψ z ≠ 0 := by rw [Ne, Lent_zero_iff ψ hz1]; exact hzL
  have hzdist : ‖z - (23 / 20 + I * γ)‖ ≤ R / 4 := by
    have e : z - (23 / 20 + I * γ) = ((σ - 23 / 20 : ℝ) : ℂ) := by
      rw [hz]; push_cast; ring
    rw [e, Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  have hE := hlog z hzdist hzE
  have hmemZ : ∀ ρ ∈ Z, Lfun ψ ρ = 0 ∧ ρ ≠ 1 ∧ ρ.re < 1 ∧ 1 ≤ analyticOrderNatAt (Lent ψ) ρ := by
    intro ρ hρ
    obtain ⟨h0, -⟩ := (hZ ρ).mp hρ
    have hρ1 : ρ ≠ 1 := fun h => Lent_one_ne_zero hr ψ hψ (h ▸ h0)
    have hL0 : Lfun ψ ρ = 0 := (Lent_zero_iff ψ hρ1).mp h0
    refine ⟨hL0, hρ1, re_lt_one_of_zero ψ hL0 hρ1, ?_⟩
    have han : AnalyticAt ℂ (Lent ψ) ρ := (differentiable_Lent hr ψ hψ).analyticAt ρ
    have hfin : analyticOrderAt (Lent ψ) ρ ≠ ⊤ := by
      have := orders_finite (R := ‖ρ - 1‖) (z₀ := 1) (norm_nonneg _)
        (fun w _ => (differentiable_Lent hr ψ hψ).analyticAt w) (Lent_one_ne_zero hr ψ hψ)
      exact this ρ (by rw [Metric.mem_closedBall, dist_eq_norm])
    have hpos : analyticOrderAt (Lent ψ) ρ ≠ 0 := by
      rw [Ne, analyticOrderAt_eq_zero]; push Not; exact ⟨han, h0⟩
    by_contra hlt
    push Not at hlt
    have h00 : analyticOrderNatAt (Lent ψ) ρ = 0 := by omega
    apply hpos
    rw [← Nat.cast_analyticOrderNatAt hfin, h00, Nat.cast_zero]
  refine ⟨Z, hmemZ, ?_, ?_⟩
  · intro ρ h0 h1 hd
    rw [hZ]
    refine ⟨(Lent_zero_iff ψ h1).mpr h0, ?_⟩
    linarith
  ·
    have hvm := vmLS_eq ψ (s := z) (by rw [hzre]; exact hσ)
    have hld := logDeriv_Lent hr ψ hz1 hzL
    set S : ℂ := ∑ ρ ∈ Z, (analyticOrderNatAt (Lent ψ) ρ : ℂ) / (z - ρ) with hS
    set D : ℂ := deriv (Lent ψ) z / Lent ψ z with hD
    have hv : vmLS ψ z = -(D - (if r = 1 then 1 / (z - 1) else 0)) := by
      rw [hvm, hld]; ring
    have hSre : S.re = ∑ ρ ∈ Z, (analyticOrderNatAt (Lent ψ) ρ : ℝ) * (1 / (z - ρ)).re := by
      rw [hS, Complex.re_sum]
      refine Finset.sum_congr rfl fun ρ _ => ?_
      rw [div_eq_mul_one_div]
      simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]
    have hDre : D.re ≥ S.re - 55 * (Real.log (Mland K r γ) + 1) := by
      have h1 := Complex.abs_re_le_norm (D - S)
      rw [Complex.sub_re] at h1
      have := abs_le.mp (h1.trans hE)
      linarith [this.1]
    rw [hv]
    have hpole : (-(D - (if r = 1 then 1 / (z - 1) else 0))).re =
        -D.re + (if r = 1 then (1 / (z - 1)).re else 0) := by
      split_ifs <;> simp only [Complex.neg_re, Complex.sub_re, Complex.zero_re] <;> ring
    rw [hpole, ← hSre]
    linarith
lemma conj_apply_of_sq_eq_one {r : ℕ} (χ : DirichletCharacter ℂ r) (hχ : χ ^ 2 = 1) (a : ZMod r) :
    conj (χ a) = χ a := by
  by_cases hu : IsUnit a
  · have h1 : χ a ^ 2 = 1 := by
      rw [← MulChar.pow_apply' χ (by norm_num), hχ, MulChar.one_apply hu]
    have h2 : χ a = 1 ∨ χ a = -1 := by
      have : (χ a - 1) * (χ a + 1) = 0 := by linear_combination h1
      rcases mul_eq_zero.mp this with h | h
      · left; linear_combination h
      · right; linear_combination h
    rcases h2 with h | h <;> rw [h] <;> simp
  · rw [χ.map_nonunit hu, map_zero]
lemma conj_LSeries {f : ℕ → ℂ} (hf : ∀ n, conj (f n) = f n) (s : ℂ) :
    conj (LSeries f (conj s)) = LSeries f s := by
  rw [LSeries, LSeries, Complex.conj_tsum]
  congr 1
  funext n
  rcases eq_or_ne n 0 with rfl | hn
  · simp [term_zero]
  rw [term_of_ne_zero hn, term_of_ne_zero hn, map_div₀, hf n]
  congr 1
  have harg : (n : ℂ).arg ≠ Real.pi := by
    rw [Complex.natCast_arg]; exact Real.pi_pos.ne
  rw [Complex.cpow_conj _ _ harg, Complex.conj_conj, Complex.conj_natCast]
theorem Lent_conj {r : ℕ} (hr : 1 ≤ r) (χ : DirichletCharacter ℂ r) (hχ : χ.IsPrimitive)
    (hreal : χ ^ 2 = 1) (s : ℂ) : Lent χ (conj s) = conj (Lent χ s) := by
  have : NeZero r := ⟨by omega⟩
  set G : ℂ → ℂ := conj ∘ Lent χ ∘ conj with hG
  have hd := differentiable_Lent hr χ hχ
  have hGd : Differentiable ℂ G := fun x => by
    rw [hG]; exact differentiableAt_conj_conj_iff.mpr (hd (conj x))
  have hcoef : ∀ n : ℕ, conj (χ (n : ZMod r)) = χ (n : ZMod r) := fun n =>
    conj_apply_of_sq_eq_one χ hreal _
  have heq : Lent χ =ᶠ[𝓝 (2 : ℂ)] G := by
    have hV : {z : ℂ | 1 < z.re} ∈ 𝓝 (2 : ℂ) :=
      (continuous_re.isOpen_preimage _ isOpen_Ioi).mem_nhds (by norm_num)
    filter_upwards [hV] with z hz
    have hz1 : z ≠ 1 := by intro h; rw [h] at hz; simp at hz
    have hcz : (conj z).re = z.re := Complex.conj_re z
    have hcz1 : conj z ≠ 1 := by intro h; rw [h] at hcz; simp at hcz; linarith
    have hL : ∀ w : ℂ, 1 < w.re → Lfun χ w = LSeries (fun n : ℕ => χ (n : ZMod r)) w := fun w hw => by
      rw [Lfun_eq]; exact DirichletCharacter.LFunction_eq_LSeries χ hw
    have hconjL : conj (Lfun χ (conj z)) = Lfun χ z := by
      rw [hL _ (by rw [hcz]; exact hz), hL _ hz]
      exact conj_LSeries hcoef z
    simp only [hG, Function.comp_apply]
    by_cases hr1 : r = 1
    · rw [Lent_eq_mul χ hr1 hz1, Lent_eq_mul χ hr1 hcz1, map_mul, hconjL, map_sub, Complex.conj_conj,
        map_one]
    · rw [Lent_eq_Lfun χ hr1, hconjL]
  have hA : AnalyticOnNhd ℂ (Lent χ) Set.univ := fun z _ => hd.analyticAt z
  have hB : AnalyticOnNhd ℂ G Set.univ := fun z _ => hGd.analyticAt z
  have h := hA.eqOn_of_preconnected_of_eventuallyEq hB isPreconnected_univ (Set.mem_univ 2) heq
    (Set.mem_univ (conj s))
  rw [h]
  simp [hG]
theorem Lfun_conj_zero {r : ℕ} (hr : 1 ≤ r) (χ : DirichletCharacter ℂ r) (hχ : χ.IsPrimitive)
    (hreal : χ ^ 2 = 1) {ρ : ℂ} (h0 : Lfun χ ρ = 0) (h1 : ρ ≠ 1) : Lfun χ (conj ρ) = 0 := by
  have hc1 : conj ρ ≠ 1 := by
    intro h; apply h1; rw [← Complex.conj_conj ρ, h, map_one]
  rw [← Lent_zero_iff χ hc1, Lent_conj hr χ hχ hreal, (Lent_zero_iff χ h1).mpr h0, map_zero]
end Gallagher
end
section
open Complex Filter Topology LSeries ComplexConjugate
namespace Gallagher
noncomputable def C1 (K : ℝ) : ℝ := 55 * (Real.log K + 3 + 2 * Real.log 5)
lemma one_le_log_four : 1 ≤ Real.log 4 := by
  rw [Real.le_log_iff_exp_le (by norm_num)]
  have := Real.exp_one_lt_d9; linarith
lemma log_Mland_le {K : ℝ} (hK : 1 ≤ K) {Q T r : ℕ} (hQ : 2 ≤ Q) (hT : 2 ≤ T) (hr : 1 ≤ r)
    (hrQ : r ≤ Q) {t : ℝ} (ht : |t| ≤ 2 * T) :
    55 * (Real.log (Mland K r t) + 1) ≤ C1 K * Real.log ((Q : ℝ) * T) := by
  have hQR : (2 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hTR : (2 : ℝ) ≤ T := by exact_mod_cast hT
  have hrR : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hrQR : (r : ℝ) ≤ Q := by exact_mod_cast hrQ
  have hL : Real.log ((Q : ℝ) * T) = Real.log Q + Real.log T :=
    Real.log_mul (by positivity) (by positivity)
  have hL1 : 1 ≤ Real.log ((Q : ℝ) * T) := by
    have : (4 : ℝ) ≤ (Q : ℝ) * T := by nlinarith
    exact one_le_log_four.trans (Real.log_le_log (by norm_num) this)
  have hM : Real.log (Mland K r t) = Real.log K + 2 * Real.log r + 2 * Real.log (|t| + 5) := by
    unfold Mland
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow]
    push_cast; ring
  have h1 : Real.log r ≤ Real.log Q := Real.log_le_log (by linarith) hrQR
  have h2 : Real.log (|t| + 5) ≤ Real.log 5 + Real.log T := by
    rw [← Real.log_mul (by norm_num) (by positivity)]
    apply Real.log_le_log (by positivity)
    have := abs_nonneg t
    linarith
  have hlogK : 0 ≤ Real.log K := Real.log_nonneg hK
  have hlog5 : 0 ≤ Real.log 5 := Real.log_nonneg (by norm_num)
  have hlogT : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
  have hlogQ : 0 ≤ Real.log Q := Real.log_nonneg (by linarith)
  unfold C1
  rw [hM]
  have hB : 0 ≤ Real.log K + 1 + 2 * Real.log 5 := by positivity
  nlinarith
lemma sum_drop_le {Z : Finset ℂ} (f : ℂ → ℝ) (hf : ∀ ρ ∈ Z, 0 ≤ f ρ) : -(∑ ρ ∈ Z, f ρ) ≤ 0 := by
  have := Finset.sum_nonneg hf; linarith
lemma sum_drop_one {Z : Finset ℂ} (m : ℂ → ℕ) (g : ℂ → ℝ) (hm : ∀ ρ ∈ Z, 1 ≤ m ρ)
    (hg : ∀ ρ ∈ Z, 0 ≤ g ρ) {ρ₀ : ℂ} (h₀ : ρ₀ ∈ Z) :
    -(∑ ρ ∈ Z, (m ρ : ℝ) * g ρ) ≤ -g ρ₀ := by
  have hnn : ∀ ρ ∈ Z, 0 ≤ (m ρ : ℝ) * g ρ := fun ρ hρ => mul_nonneg (Nat.cast_nonneg _) (hg ρ hρ)
  have h1 := Finset.single_le_sum hnn h₀
  have h2 : g ρ₀ ≤ (m ρ₀ : ℝ) * g ρ₀ := by
    have : (1 : ℝ) ≤ m ρ₀ := by exact_mod_cast hm ρ₀ h₀
    nlinarith [hg ρ₀ h₀]
  linarith
lemma sum_drop_two {Z : Finset ℂ} (m : ℂ → ℕ) (g : ℂ → ℝ) (hm : ∀ ρ ∈ Z, 1 ≤ m ρ)
    (hg : ∀ ρ ∈ Z, 0 ≤ g ρ) {ρ₁ ρ₂ : ℂ} (h₁ : ρ₁ ∈ Z) (h₂ : ρ₂ ∈ Z) (hne : ρ₁ ≠ ρ₂) :
    -(∑ ρ ∈ Z, (m ρ : ℝ) * g ρ) ≤ -(g ρ₁ + g ρ₂) := by
  have hnn : ∀ ρ ∈ Z, 0 ≤ (m ρ : ℝ) * g ρ := fun ρ hρ => mul_nonneg (Nat.cast_nonneg _) (hg ρ hρ)
  have hsub : ({ρ₁, ρ₂} : Finset ℂ) ⊆ Z := by
    intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx
    · exact h₁
    · rw [Finset.mem_singleton] at hx; rw [hx]; exact h₂
  have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun ρ hρ _ => hnn ρ hρ)
  rw [Finset.sum_pair hne] at h1
  have e1 : g ρ₁ ≤ (m ρ₁ : ℝ) * g ρ₁ := by
    have : (1 : ℝ) ≤ m ρ₁ := by exact_mod_cast hm ρ₁ h₁
    nlinarith [hg ρ₁ h₁]
  have e2 : g ρ₂ ≤ (m ρ₂ : ℝ) * g ρ₂ := by
    have : (1 : ℝ) ≤ m ρ₂ := by exact_mod_cast hm ρ₂ h₂
    nlinarith [hg ρ₂ h₂]
  linarith
end Gallagher
end
section
open Complex Filter Topology LSeries ComplexConjugate Metric
namespace Gallagher
lemma re_one_div_sub (σ t : ℝ) (ρ : ℂ) :
    (1 / ((σ : ℂ) + (t : ℂ) * I - ρ)).re = (σ - ρ.re) / ((σ - ρ.re) ^ 2 + (t - ρ.im) ^ 2) := by
  rw [one_div, Complex.inv_re, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
    Complex.ofReal_im, Complex.I_im, Complex.sub_im, Complex.add_im, Complex.mul_im]
  ring_nf
lemma C1_ge {K : ℝ} (hK : 1 ≤ K) : 165 ≤ C1 K := by
  unfold C1
  have := Real.log_nonneg hK
  have := Real.log_nonneg (show (1 : ℝ) ≤ 5 by norm_num)
  nlinarith
theorem zeta_zero_gap : ∃ δ₀ > 0, ∀ ρ : ℂ, riemannZeta ρ = 0 → ρ ≠ 1 → |ρ.im| ≤ 1 →
    ρ.re ≤ 1 - δ₀ := by
  set K₁ : Set ℂ := {s | s.re = 1 ∧ |s.im| ≤ 1} with hK₁
  have hK₁c : IsCompact K₁ := by
    apply Metric.isCompact_of_isClosed_isBounded
    · exact (isClosed_eq continuous_re continuous_const).inter
        (isClosed_le (continuous_abs.comp continuous_im) continuous_const)
    · rw [Metric.isBounded_iff_subset_closedBall 0]
      refine ⟨2, fun s hs => ?_⟩
      rw [mem_closedBall, dist_zero_right]
      have h := Complex.norm_le_abs_re_add_abs_im s
      rw [hs.1] at h; simp at h; linarith [hs.2]
  set U : Set ℂ := {s | Lzeta s ≠ 0} with hU
  have hUo : IsOpen U := isOpen_ne_fun differentiable_Lzeta.continuous continuous_const
  have hsub : K₁ ⊆ U := by
    intro s hs
    show Lzeta s ≠ 0
    by_cases h1 : s = 1
    · rw [h1, Lzeta_one]; exact one_ne_zero
    · rw [Lzeta_of_ne h1]
      exact mul_ne_zero (sub_ne_zero.mpr h1) (riemannZeta_ne_zero_of_one_le_re (by rw [hs.1]))
  obtain ⟨δ, hδ, hcth⟩ := hK₁c.exists_cthickening_subset_open hUo hsub
  refine ⟨δ, hδ, fun ρ h0 h1 him => ?_⟩
  by_contra hlt
  push Not at hlt
  have hre1 : ρ.re < 1 := by
    by_contra hge; push Not at hge
    exact riemannZeta_ne_zero_of_one_le_re hge h0
  set s : ℂ := 1 + (ρ.im : ℂ) * I with hs
  have hsK : s ∈ K₁ := ⟨by simp [hs], by simpa [hs] using him⟩
  have hdist : dist ρ s ≤ δ := by
    rw [dist_eq_norm]
    have e : ρ - s = ((ρ.re - 1 : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [hs]
    rw [e, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]
    linarith
  have hρU := hcth (mem_cthickening_of_dist_le ρ s δ K₁ hsK hdist)
  apply hρU
  show Lzeta ρ = 0
  rw [Lzeta_of_ne h1, h0, mul_zero]
end Gallagher
end
section
open Complex Filter Topology LSeries ComplexConjugate Metric
namespace Gallagher
def UpperProp (K : ℝ) : Prop :=
  ∀ (r : ℕ) (ψ : DirichletCharacter ℂ r), 1 ≤ r →
    ψ.IsPrimitive → ∀ (σ γ : ℝ), 1 < σ → σ ≤ 6 / 5 →
    ∃ Z : Finset ℂ, (∀ ρ ∈ Z, Lfun ψ ρ = 0 ∧ ρ ≠ 1 ∧ ρ.re < 1 ∧ 1 ≤ analyticOrderNatAt (Lent ψ) ρ) ∧
      (∀ ρ, Lfun ψ ρ = 0 → ρ ≠ 1 → ‖ρ - (23 / 20 + I * γ)‖ ≤ 7 / 16 → ρ ∈ Z) ∧
      (vmLS ψ ((σ : ℂ) + (γ : ℂ) * I)).re ≤
        -(∑ ρ ∈ Z, (analyticOrderNatAt (Lent ψ) ρ : ℝ) * (1 / ((σ : ℂ) + (γ : ℂ) * I - ρ)).re) +
          (if r = 1 then (1 / ((σ : ℂ) + (γ : ℂ) * I - 1)).re else 0) +
          55 * (Real.log (Mland K r γ) + 1)
theorem exists_upperProp : ∃ K : ℝ, 1 ≤ K ∧ UpperProp K := vmLS_re_upper
theorem zeta_bound {K : ℝ} (hK : 1 ≤ K) (hup : UpperProp K) {Q T : ℕ} (hQ : 2 ≤ Q) (hT : 2 ≤ T)
    {σ t : ℝ} (hσ : 1 < σ) (hσ2 : σ ≤ 6 / 5) (ht : |t| ≤ 2 * T) :
    (vmLS (1 : DirichletCharacter ℂ 1) ((σ : ℂ) + (t : ℂ) * I)).re ≤
      (σ - 1) / ((σ - 1) ^ 2 + t ^ 2) + C1 K * Real.log ((Q : ℝ) * T) := by
  obtain ⟨Z, hZ, -, hb⟩ := hup 1 1 le_rfl DirichletCharacter.isPrimitive_one_level_one σ t hσ hσ2
  have hdrop := sum_drop_le (Z := Z)
    (fun ρ' => (analyticOrderNatAt (Lent (1 : DirichletCharacter ℂ 1)) ρ' : ℝ) *
      (1 / ((σ : ℂ) + (t : ℂ) * I - ρ')).re)
    (fun ρ' hρ' => mul_nonneg (Nat.cast_nonneg _) (re_one_div_nonneg (by
      have := (hZ ρ' hρ').2.2.1; simp; linarith)))
  rw [if_pos rfl] at hb
  have hpole : (1 / ((σ : ℂ) + (t : ℂ) * I - 1)).re = (σ - 1) / ((σ - 1) ^ 2 + t ^ 2) := by
    rw [re_one_div_sub]; simp
  have := log_Mland_le hK hQ hT le_rfl (by omega) ht
  linarith
theorem zero_bound {K : ℝ} (hK : 1 ≤ K) (hup : UpperProp K) {Q T r : ℕ} (hQ : 2 ≤ Q) (hT : 2 ≤ T)
    (hr : 1 ≤ r) (hrQ : r ≤ Q) (χ : DirichletCharacter ℂ r) (hχ : χ.IsPrimitive) {ρ : ℂ}
    (h0 : Lfun χ ρ = 0) (h1 : ρ ≠ 1) (hγ : |ρ.im| ≤ 2 * T) (hβ : 99 / 100 < ρ.re) (hβ1 : ρ.re < 1)
    {σ : ℝ} (hσ : 1 < σ) (hσ2 : σ ≤ 6 / 5) :
    (vmLS χ ((σ : ℂ) + (ρ.im : ℂ) * I)).re ≤
      -(1 / (σ - ρ.re)) + (if r = 1 then (σ - 1) / ((σ - 1) ^ 2 + ρ.im ^ 2) else 0) +
        C1 K * Real.log ((Q : ℝ) * T) := by
  obtain ⟨Z, hZ, hZmem, hb⟩ := hup r χ hr hχ σ ρ.im hσ hσ2
  have hρZ : ρ ∈ Z := by
    apply hZmem ρ h0 h1
    have e : ρ - (23 / 20 + I * ρ.im) = ((ρ.re - 23 / 20 : ℝ) : ℂ) := by
      apply Complex.ext <;> simp
    rw [e, Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  have hdrop := sum_drop_one (Z := Z) (fun ρ' => analyticOrderNatAt (Lent χ) ρ')
    (fun ρ' => (1 / ((σ : ℂ) + (ρ.im : ℂ) * I - ρ')).re) (fun ρ' hρ' => (hZ ρ' hρ').2.2.2)
    (fun ρ' hρ' => re_one_div_nonneg (by have := (hZ ρ' hρ').2.2.1; simp; linarith)) hρZ
  have hval : (1 / ((σ : ℂ) + (ρ.im : ℂ) * I - ρ)).re = 1 / (σ - ρ.re) := by
    rw [re_one_div_sub, sub_self]
    have : σ - ρ.re ≠ 0 := by linarith
    field_simp
    ring
  rw [hval] at hdrop
  have hpole : (if r = 1 then (1 / ((σ : ℂ) + (ρ.im : ℂ) * I - 1)).re else 0) =
      (if r = 1 then (σ - 1) / ((σ - 1) ^ 2 + ρ.im ^ 2) else 0) := by
    split_ifs
    · rw [re_one_div_sub]; simp
    · rfl
  have := log_Mland_le hK hQ hT hr hrQ hγ
  linarith
theorem prim_bound {K : ℝ} (hK : 1 ≤ K) (hup : UpperProp K) {Q T r : ℕ} (hQ : 2 ≤ Q) (hT : 2 ≤ T)
    (hr : 1 ≤ r) (hrQ : r ≤ Q) (hr1 : r ≠ 1) (ψ : DirichletCharacter ℂ r) (hψ : ψ.IsPrimitive)
    {σ t : ℝ} (hσ : 1 < σ) (hσ2 : σ ≤ 6 / 5) (ht : |t| ≤ 2 * T) :
    (vmLS ψ ((σ : ℂ) + (t : ℂ) * I)).re ≤ C1 K * Real.log ((Q : ℝ) * T) := by
  obtain ⟨Z, hZ, -, hb⟩ := hup r ψ hr hψ σ t hσ hσ2
  rw [if_neg hr1, add_zero] at hb
  have hdrop := sum_drop_le (Z := Z)
    (fun ρ' => (analyticOrderNatAt (Lent ψ) ρ' : ℝ) * (1 / ((σ : ℂ) + (t : ℂ) * I - ρ')).re)
    (fun ρ' hρ' => mul_nonneg (Nat.cast_nonneg _) (re_one_div_nonneg (by
      have := (hZ ρ' hρ').2.2.1; simp; linarith)))
  have := log_Mland_le hK hQ hT hr hrQ ht
  linarith
end Gallagher
end
section
open Complex Filter Topology LSeries ComplexConjugate Metric
namespace Gallagher
lemma arith341 {C₁ 𝓛 X P1 P2 P3 E F : ℝ} (hC₁ : 0 < C₁) (h𝓛 : 1 ≤ 𝓛)
    (h : 0 ≤ 3 * P1 + 4 * P2 + P3) (hP1 : P1 ≤ 4 * ((8 * C₁ + 8) * 𝓛) + C₁ * 𝓛 + 𝓛)
    (hP2 : P2 ≤ -X + E + C₁ * 𝓛) (hP3 : P3 ≤ F + C₁ * 𝓛 + 𝓛)
    (hX : 40 / 11 * ((8 * C₁ + 8) * 𝓛) ≤ X) (hE : 4 * E + F ≤ 4 / 5 * ((8 * C₁ + 8) * 𝓛)) :
    False := by
  have hCL : 0 < C₁ * 𝓛 := by positivity
  nlinarith
lemma arith_two {C₁ 𝓛 G : ℝ} (hC₁ : 0 < C₁) (h𝓛 : 1 ≤ 𝓛)
    (hG : 95 / 1000 * (4 * ((8 * C₁ + 8) * 𝓛)) ≤ G)
    (h : 2 * G ≤ 4 / 10 * ((8 * C₁ + 8) * 𝓛) + 2 * (C₁ * 𝓛)) : False := by
  have hCL : 0 < C₁ * 𝓛 := by positivity
  nlinarith
lemma X_bound {C₂ 𝓛 η σ β : ℝ} (hη : 0 < η) (hinv : 1 / η = 4 * (C₂ * 𝓛)) (hσ : σ = 1 + η)
    (hδ : 1 - β < η / 10) (hβ1 : β < 1) : 40 / 11 * (C₂ * 𝓛) ≤ 1 / (σ - β) := by
  have hpos : 0 < σ - β := by linarith
  have hle : σ - β ≤ 11 / 10 * η := by linarith
  have hCη : C₂ * 𝓛 * η = 1 / 4 := by
    have : C₂ * 𝓛 = 1 / η / 4 := by rw [hinv]; ring
    rw [this]; field_simp
  rw [le_div_iff₀ hpos]
  calc 40 / 11 * (C₂ * 𝓛) * (σ - β) ≤ 40 / 11 * (C₂ * 𝓛) * (11 / 10 * η) := by
        apply mul_le_mul_of_nonneg_left hle
        have : 0 ≤ C₂ * 𝓛 := by
          have h4 : 0 < 1 / η := by positivity
          rw [hinv] at h4; linarith
        positivity
    _ = 4 * (C₂ * 𝓛 * η) := by ring
    _ = 1 := by rw [hCη]; norm_num
lemma C1_pos {K : ℝ} (hK : 1 ≤ K) : 0 < C1 K := lt_of_lt_of_le (by norm_num) (C1_ge hK)
lemma log_QT_ge {Q T : ℕ} (hQ : 2 ≤ Q) (hT : 2 ≤ T) : 1 ≤ Real.log ((Q : ℝ) * T) := by
  have hQR : (2 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hTR : (2 : ℝ) ≤ T := by exact_mod_cast hT
  have : (4 : ℝ) ≤ (Q : ℝ) * T := by nlinarith
  exact one_le_log_four.trans (Real.log_le_log (by norm_num) this)
lemma log_r_le {Q T r : ℕ} (hT : 2 ≤ T) (hr : 1 ≤ r) (hrQ : r ≤ Q) :
    Real.log r ≤ Real.log ((Q : ℝ) * T) := by
  have hrR : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hrQR : (r : ℝ) ≤ Q := by exact_mod_cast hrQ
  have hTR : (2 : ℝ) ≤ T := by exact_mod_cast hT
  exact Real.log_le_log (by linarith) (by nlinarith)
lemma principal_le {r : ℕ} (hr : 1 ≤ r) {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    (vmLS (1 : DirichletCharacter ℂ r) ((σ : ℂ) + (t : ℂ) * I)).re ≤
      (vmLS (1 : DirichletCharacter ℂ 1) ((σ : ℂ) + (t : ℂ) * I)).re + Real.log r :=
  vmLS_re_le_of_agree hr _ _ (fun n hn => by
    rw [MulChar.one_apply ((ZMod.isUnit_iff_coprime n r).mpr hn),
      MulChar.one_apply (isUnit_of_subsingleton _)]) hσ t
lemma pole_zero_eq {η : ℝ} (hη : 0 < η) :
    (1 + η - 1) / ((1 + η - 1) ^ 2 + (0 : ℝ) ^ 2) = 1 / η := by
  have : (1 + η - 1) = η := by ring
  rw [this, zero_pow two_ne_zero, add_zero]; field_simp
theorem case_complex {K : ℝ} (hK : 1 ≤ K) (hup : UpperProp K) {Q T r : ℕ} (hQ : 2 ≤ Q) (hT : 2 ≤ T)
    (hr : 1 ≤ r) (hrQ : r ≤ Q) (hr1 : r ≠ 1) (χ : DirichletCharacter ℂ r) (hχ : χ.IsPrimitive)
    (hsq : χ ^ 2 ≠ 1) {ρ : ℂ} (h0 : Lfun χ ρ = 0) (h1 : ρ ≠ 1) (hγ : |ρ.im| ≤ T) {η : ℝ}
    (hη : 0 < η) (hη1 : η ≤ 1 / 100)
    (hinv : 1 / η = 4 * ((8 * C1 K + 8) * Real.log ((Q : ℝ) * T)))
    (hδ : 1 - ρ.re < η / 10) (hβ1 : ρ.re < 1) : False := by
  have : NeZero r := ⟨by omega⟩
  have h𝓛 := log_QT_ge hQ hT
  have hlogr := log_r_le hT hr hrQ
  have hβ99 : 99 / 100 < ρ.re := by linarith
  have hγ2 : |ρ.im| ≤ 2 * T := by linarith [show (0 : ℝ) ≤ T by positivity]
  have hσ1 : 1 < 1 + η := by linarith
  have hσ2 : 1 + η ≤ 6 / 5 := by linarith
  have hP1 : (vmLS (1 : DirichletCharacter ℂ r) (((1 + η : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * I)).re ≤
      4 * ((8 * C1 K + 8) * Real.log ((Q : ℝ) * T)) + C1 K * Real.log ((Q : ℝ) * T) +
        Real.log ((Q : ℝ) * T) := by
    have h1' := principal_le hr hσ1 0
    have h2' := zeta_bound hK hup hQ hT hσ1 hσ2 (t := 0) (by simp)
    rw [pole_zero_eq hη, hinv] at h2'
    linarith
  have hP2 := zero_bound hK hup hQ hT hr hrQ χ hχ h0 h1 hγ2 hβ99 hβ1 hσ1 hσ2
  rw [if_neg hr1] at hP2
  set ψ := (χ ^ 2).primitiveCharacter with hψdef
  have hr'1 : 1 ≤ (χ ^ 2).conductor :=
    Nat.pos_of_ne_zero (DirichletCharacter.conductor_ne_zero _)
  have hr'r : (χ ^ 2).conductor ≤ r :=
    Nat.le_of_dvd (by omega) (DirichletCharacter.conductor_dvd_level _)
  have hr'ne : (χ ^ 2).conductor ≠ 1 := fun h =>
    hsq ((DirichletCharacter.eq_one_iff_conductor_eq_one).mpr h)
  have hψ : ψ.IsPrimitive := DirichletCharacter.primitiveCharacter_isPrimitive _
  have hagree : ∀ n : ℕ, Nat.Coprime n r →
      (χ ^ 2) (n : ZMod r) = ψ (n : ZMod (χ ^ 2).conductor) := by
    intro n hn
    have hc : IsCoprime (n : ℤ) (r : ℤ) := Nat.isCoprime_iff_coprime.mpr hn
    have := DirichletCharacter.primitiveCharacter_apply_of_isCoprime (χ ^ 2) hc
    simpa using this.symm
  have hP3a := vmLS_re_le_of_agree hr (χ ^ 2) ψ hagree hσ1 (2 * ρ.im)
  have hP3b := prim_bound hK hup hQ hT hr'1 (hr'r.trans hrQ) hr'ne ψ hψ hσ1 hσ2 (t := 2 * ρ.im)
    (by rw [abs_mul]; norm_num; linarith)
  have hX := X_bound hη hinv rfl hδ hβ1
  have h341 := three_four_one χ hσ1 ρ.im
  exact arith341 (C1_pos hK) h𝓛 h341 hP1 (E := 0) (by linarith) (F := 0) (by linarith) hX
    (by have hc := C1_pos hK; nlinarith)
theorem case_real_big {K : ℝ} (hK : 1 ≤ K) (hup : UpperProp K) {Q T r : ℕ} (hQ : 2 ≤ Q)
    (hT : 2 ≤ T) (hr : 1 ≤ r) (hrQ : r ≤ Q) (hr1 : r ≠ 1) (χ : DirichletCharacter ℂ r)
    (hχ : χ.IsPrimitive) (hsq : χ ^ 2 = 1) {ρ : ℂ} (h0 : Lfun χ ρ = 0) (h1 : ρ ≠ 1)
    (hγ : |ρ.im| ≤ T) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 100)
    (hinv : 1 / η = 4 * ((8 * C1 K + 8) * Real.log ((Q : ℝ) * T)))
    (hδ : 1 - ρ.re < η / 10) (hβ1 : ρ.re < 1) (hbig : η ≤ |ρ.im|) : False := by
  have : NeZero r := ⟨by omega⟩
  have h𝓛 := log_QT_ge hQ hT
  have hlogr := log_r_le hT hr hrQ
  have hβ99 : 99 / 100 < ρ.re := by linarith
  have hγ2 : |ρ.im| ≤ 2 * T := by linarith [show (0 : ℝ) ≤ T by positivity]
  have hσ1 : 1 < 1 + η := by linarith
  have hσ2 : 1 + η ≤ 6 / 5 := by linarith
  have hP1 : (vmLS (1 : DirichletCharacter ℂ r) (((1 + η : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * I)).re ≤
      4 * ((8 * C1 K + 8) * Real.log ((Q : ℝ) * T)) + C1 K * Real.log ((Q : ℝ) * T) +
        Real.log ((Q : ℝ) * T) := by
    have h1' := principal_le hr hσ1 0
    have h2' := zeta_bound hK hup hQ hT hσ1 hσ2 (t := 0) (by simp)
    rw [pole_zero_eq hη, hinv] at h2'
    linarith
  have hP2 := zero_bound hK hup hQ hT hr hrQ χ hχ h0 h1 hγ2 hβ99 hβ1 hσ1 hσ2
  rw [if_neg hr1] at hP2
  have hP3a := principal_le hr hσ1 (2 * ρ.im)
  have hP3b := zeta_bound hK hup hQ hT hσ1 hσ2 (t := 2 * ρ.im) (by rw [abs_mul]; norm_num; linarith)
  have hF : (1 + η - 1) / ((1 + η - 1) ^ 2 + (2 * ρ.im) ^ 2) ≤
      4 / 5 * ((8 * C1 K + 8) * Real.log ((Q : ℝ) * T)) := by
    have e : 4 / 5 * ((8 * C1 K + 8) * Real.log ((Q : ℝ) * T)) = 1 / 5 * (1 / η) := by
      rw [hinv]; ring
    rw [e, show (1 + η - 1) = η by ring]
    have hγsq : η ^ 2 ≤ ρ.im ^ 2 := by
      have := sq_abs ρ.im
      nlinarith [abs_nonneg ρ.im]
    rw [div_le_iff₀ (by positivity)]
    field_simp
    nlinarith
  have hX := X_bound hη hinv rfl hδ hβ1
  have h341 := three_four_one χ hσ1 ρ.im
  rw [hsq] at h341
  exact arith341 (C1_pos hK) h𝓛 h341 hP1 (E := 0) (by linarith)
    (F := (1 + η - 1) / ((1 + η - 1) ^ 2 + (2 * ρ.im) ^ 2)) (by linarith) hX (by linarith)
end Gallagher
end
section
open Complex Filter Topology LSeries ComplexConjugate Metric
namespace Gallagher
theorem case_real_small {K : ℝ} (hK : 1 ≤ K) (hup : UpperProp K) {Q T r : ℕ} (hQ : 2 ≤ Q)
    (hT : 2 ≤ T) (hr : 1 ≤ r) (hrQ : r ≤ Q) (hr1 : r ≠ 1) (χ : DirichletCharacter ℂ r)
    (hχ : χ.IsPrimitive) (hsq : χ ^ 2 = 1) {ρ : ℂ} (h0 : Lfun χ ρ = 0) (h1 : ρ ≠ 1)
    {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 100)
    (hinv : 1 / η = 4 * ((8 * C1 K + 8) * Real.log ((Q : ℝ) * T)))
    (hδ : 1 - ρ.re < η / 10) (hβ1 : ρ.re < 1) (hγ0 : ρ.im ≠ 0) (hsmall : |ρ.im| < η) : False := by
  have : NeZero r := ⟨by omega⟩
  have h𝓛 := log_QT_ge hQ hT
  have hβ99 : 99 / 100 < ρ.re := by linarith
  have hσ'1 : 1 < 1 + 10 * η := by linarith
  have hσ'2 : 1 + 10 * η ≤ 6 / 5 := by linarith
  have hρc0 : Lfun χ (conj ρ) = 0 := Lfun_conj_zero hr χ hχ hsq h0 h1
  have hρc1 : conj ρ ≠ 1 := by
    intro h; apply h1; rw [← Complex.conj_conj ρ, h, map_one]
  have hne : ρ ≠ conj ρ := by
    intro h; apply hγ0
    have := congrArg Complex.im h
    simp at this
    linarith
  obtain ⟨Z, hZ, hZmem, hb⟩ := hup r χ hr hχ (1 + 10 * η) 0 hσ'1 hσ'2
  rw [if_neg hr1, add_zero] at hb
  have hnear : ∀ x : ℂ, x.re = ρ.re → |x.im| < η →
      ‖x - (23 / 20 + I * ((0 : ℝ) : ℂ))‖ ≤ 7 / 16 := by
    intro x hxr hxi
    have h1' := Complex.norm_le_abs_re_add_abs_im (x - (23 / 20 + I * ((0 : ℝ) : ℂ)))
    have hre' : (x - (23 / 20 + I * ((0 : ℝ) : ℂ))).re = ρ.re - 23 / 20 := by simp [hxr]
    have him' : (x - (23 / 20 + I * ((0 : ℝ) : ℂ))).im = x.im := by simp
    rw [hre', him'] at h1'
    have : |ρ.re - 23 / 20| ≤ 1 / 5 := by rw [abs_le]; constructor <;> linarith
    linarith
  have hρZ : ρ ∈ Z := hZmem ρ h0 h1 (hnear ρ rfl hsmall)
  have hρcZ : conj ρ ∈ Z := hZmem _ hρc0 hρc1
    (hnear _ (by simp) (by simp only [Complex.conj_im, abs_neg]; exact hsmall))
  have hdrop := sum_drop_two (Z := Z) (fun ρ' => analyticOrderNatAt (Lent χ) ρ')
    (fun ρ' => (1 / (((1 + 10 * η : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * I - ρ')).re)
    (fun ρ' hρ' => (hZ ρ' hρ').2.2.2)
    (fun ρ' hρ' => re_one_div_nonneg (by have := (hZ ρ' hρ').2.2.1; simp; linarith))
    hρZ hρcZ hne
  set u : ℝ := 1 + 10 * η - ρ.re with hudef
  set G : ℝ := u / (u ^ 2 + ρ.im ^ 2) with hGdef
  have hg1 : (1 / (((1 + 10 * η : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * I - ρ)).re = G := by
    rw [re_one_div_sub]; simp [hGdef, hudef]
  have hg2 : (1 / (((1 + 10 * η : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * I - conj ρ)).re = G := by
    rw [re_one_div_sub]; simp [hGdef, hudef]
  rw [hg1, hg2] at hdrop
  have hpos := zeta_plus_nonneg χ hσ'1
  have hz := zeta_bound hK hup hQ hT hσ'1 hσ'2 (t := 0) (by simp)
  have hz' : (1 + 10 * η - 1) / ((1 + 10 * η - 1) ^ 2 + (0 : ℝ) ^ 2) =
      4 / 10 * ((8 * C1 K + 8) * Real.log ((Q : ℝ) * T)) := by
    have e1 : (1 + 10 * η - 1) = 10 * η := by ring
    rw [e1, zero_pow two_ne_zero, add_zero]
    have e2 : 4 / 10 * ((8 * C1 K + 8) * Real.log ((Q : ℝ) * T)) = 1 / η / 10 := by
      rw [hinv]; ring
    rw [e2]; field_simp
  rw [hz'] at hz
  have hherr := log_Mland_le hK hQ hT hr hrQ (t := 0) (by simp)
  have hu1 : 10 * η ≤ u := by linarith
  have hu2 : u ≤ 101 / 10 * η := by linarith
  have hv : ρ.im ^ 2 ≤ η ^ 2 := by
    have := sq_abs ρ.im
    nlinarith [abs_nonneg ρ.im]
  have hGlow : 95 / 1000 * (4 * ((8 * C1 K + 8) * Real.log ((Q : ℝ) * T))) ≤ G := by
    rw [← hinv, hGdef, show 95 / 1000 * (1 / η) = (95 / 1000) / η by ring,
      div_le_div_iff₀ hη (by positivity)]
    have hu0 : 0 ≤ u := by linarith
    have hsq' : u ^ 2 ≤ (101 / 10 * η) ^ 2 := pow_le_pow_left₀ hu0 hu2 2
    nlinarith
  exact arith_two (C1_pos hK) h𝓛 hGlow (by linarith)
theorem case_zeta {K : ℝ} (hK : 1 ≤ K) (hup : UpperProp K) {Q T : ℕ} (hQ : 2 ≤ Q) (hT : 2 ≤ T)
    (χ : DirichletCharacter ℂ 1) {ρ : ℂ} (h0 : Lfun χ ρ = 0) (h1 : ρ ≠ 1) (hγ : |ρ.im| ≤ T)
    {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 100)
    (hinv : 1 / η = 4 * ((8 * C1 K + 8) * Real.log ((Q : ℝ) * T)))
    (hδ : 1 - ρ.re < η / 10) (hβ1 : ρ.re < 1) (hbig : 1 < |ρ.im|) : False := by
  have h𝓛 := log_QT_ge hQ hT
  have hχ1 : χ = 1 := DirichletCharacter.level_one χ
  have hβ99 : 99 / 100 < ρ.re := by linarith
  have hγ2 : |ρ.im| ≤ 2 * T := by linarith [show (0 : ℝ) ≤ T by positivity]
  have hσ1 : 1 < 1 + η := by linarith
  have hσ2 : 1 + η ≤ 6 / 5 := by linarith
  have hγsq : 1 ≤ ρ.im ^ 2 := by
    have := sq_abs ρ.im
    nlinarith [abs_nonneg ρ.im]
  have hP1 := zeta_bound hK hup hQ hT hσ1 hσ2 (t := 0) (by simp)
  rw [pole_zero_eq hη, hinv] at hP1
  have hP2 := zero_bound hK hup hQ hT le_rfl (by omega) χ
    (by rw [hχ1]; exact DirichletCharacter.isPrimitive_one_level_one) h0 h1 hγ2 hβ99 hβ1 hσ1 hσ2
  rw [if_pos rfl] at hP2
  have hP3 := zeta_bound hK hup hQ hT hσ1 hσ2 (t := 2 * ρ.im) (by rw [abs_mul]; norm_num; linarith)
  have hE : (1 + η - 1) / ((1 + η - 1) ^ 2 + ρ.im ^ 2) ≤ 1 := by
    rw [div_le_one (by positivity)]; nlinarith
  have hF : (1 + η - 1) / ((1 + η - 1) ^ 2 + (2 * ρ.im) ^ 2) ≤ 1 := by
    rw [div_le_one (by positivity)]; nlinarith
  have hX := X_bound hη hinv rfl hδ hβ1
  have h341 := three_four_one χ hσ1 ρ.im
  rw [hχ1, one_pow] at h341
  rw [hχ1] at hP2
  have hc := C1_pos hK
  exact arith341 hc h𝓛 h341 (by linarith) hP2 (by linarith) hX (by nlinarith)
theorem zero_free : ZeroFreeStmt := by
  obtain ⟨K, hK, hup⟩ := exists_upperProp
  obtain ⟨δ₀, hδ₀, hgapζ⟩ := zeta_zero_gap
  have hC1 := C1_pos hK
  have hC1big := C1_ge hK
  set C₂ : ℝ := 8 * C1 K + 8 with hC₂def
  have hC₂ : 0 < C₂ := by positivity
  set a : ℝ := 1 / (4 * C₂) with hadef
  have ha : 0 < a := by positivity
  have hasmall : a ≤ 1 / 100 := by
    rw [hadef, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  refine ⟨min (a / 10) δ₀, lt_min (by positivity) hδ₀, ?_⟩
  intro Q T r hQ hT hr hrQ χ hχ ρ h0 h1 hγT hβ
  have : NeZero r := ⟨by omega⟩
  have h𝓛 := log_QT_ge hQ hT
  set 𝓛 := Real.log ((Q : ℝ) * T) with h𝓛def
  have h𝓛0 : 0 < 𝓛 := by linarith
  set η : ℝ := a / 𝓛 with hηdef
  have hη : 0 < η := by positivity
  have hη1 : η ≤ 1 / 100 := (div_le_self ha.le h𝓛).trans hasmall
  have hinv : 1 / η = 4 * (C₂ * 𝓛) := by rw [hηdef, hadef]; field_simp
  have hβ1 : ρ.re < 1 := re_lt_one_of_zero χ h0 h1
  have hδ : 1 - ρ.re < η / 10 := by
    have : min (a / 10) δ₀ / 𝓛 ≤ a / 10 / 𝓛 := div_le_div_of_nonneg_right (min_le_left _ _) h𝓛0.le
    have e : a / 10 / 𝓛 = η / 10 := by rw [hηdef]; ring
    linarith
  have hδζ : 1 - δ₀ < ρ.re := by
    have : min (a / 10) δ₀ / 𝓛 ≤ δ₀ :=
      (div_le_self (le_trans (by positivity) (min_le_left _ _)) h𝓛).trans (min_le_right _ _)
    linarith
  by_cases hr1 : r = 1
  · subst hr1
    refine ⟨by rw [DirichletCharacter.level_one χ, one_pow], ?_⟩
    by_contra hγ0
    by_cases hsmall : |ρ.im| ≤ 1
    · have hζ0 : riemannZeta ρ = 0 := by
        rw [Lfun_eq, DirichletCharacter.LFunction_modOne_eq] at h0; exact h0
      have := hgapζ ρ hζ0 h1 hsmall
      linarith
    · push Not at hsmall
      exact case_zeta hK hup hQ hT χ h0 h1 hγT hη hη1 hinv hδ hβ1 hsmall
  · by_cases hsq : χ ^ 2 = 1
    · refine ⟨hsq, ?_⟩
      by_contra hγ0
      by_cases hbig : η ≤ |ρ.im|
      · exact case_real_big hK hup hQ hT hr hrQ hr1 χ hχ hsq h0 h1 hγT hη hη1 hinv hδ hβ1 hbig
      · push Not at hbig
        exact case_real_small hK hup hQ hT hr hrQ hr1 χ hχ hsq h0 h1 hη hη1 hinv hδ hβ1 hγ0 hbig
    · exact (case_complex hK hup hQ hT hr hrQ hr1 χ hχ hsq h0 h1 hγT hη hη1 hinv hδ hβ1).elim
end Gallagher
end
section
open scoped BigOperators
open Finset Real ArithmeticFunction
open scoped ArithmeticFunction.Moebius
namespace Gallagher
noncomputable def cutBump : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
noncomputable def fcut (u : ℝ) : ℝ := cutBump u
lemma fcut_eq_one {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) : fcut u = 1 := by
  unfold fcut
  apply ContDiffBump.one_of_mem_closedBall
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg h0]
  exact h1
lemma fcut_eq_zero {u : ℝ} (h : 2 ≤ u) : fcut u = 0 := by
  unfold fcut
  apply ContDiffBump.zero_of_le_dist
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by linarith)]
  exact h
lemma fcut_nonneg (u : ℝ) : 0 ≤ fcut u := ContDiffBump.nonneg _
lemma fcut_le_one (u : ℝ) : fcut u ≤ 1 := ContDiffBump.le_one _
noncomputable def lam (R : ℝ) (d : ℕ) : ℝ := (μ d : ℝ) * fcut (Real.log d / Real.log R)
noncomputable def betaR (R : ℝ) (n : ℕ) : ℝ := ∑ d ∈ n.divisors, lam R d
noncomputable def Dset (R : ℝ) : Finset ℕ := Finset.Icc 1 ⌊R ^ 2⌋₊
lemma abs_lam_le (R : ℝ) (d : ℕ) : |lam R d| ≤ 1 := by
  unfold lam
  rw [abs_mul]
  have h1 : |(μ d : ℝ)| ≤ 1 := by
    have := abs_moebius_le_one (n := d)
    exact_mod_cast this
  have h2 : |fcut (Real.log d / Real.log R)| ≤ 1 := by
    rw [abs_of_nonneg (fcut_nonneg _)]; exact fcut_le_one _
  calc |(μ d : ℝ)| * |fcut (Real.log d / Real.log R)| ≤ 1 * 1 :=
        mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
    _ = 1 := by ring
lemma lam_eq_zero {R : ℝ} (hR : 1 < R) {d : ℕ} (hd : R ^ 2 < d) : lam R d = 0 := by
  unfold lam
  have hlR : 0 < Real.log R := Real.log_pos hR
  have hd0 : (0 : ℝ) < d := lt_trans (by positivity) hd
  have h1 : Real.log (R ^ 2) < Real.log d := Real.log_lt_log (by positivity) hd
  rw [Real.log_pow] at h1
  have h2 : 2 ≤ Real.log d / Real.log R := by
    rw [le_div_iff₀ hlR]; push_cast at h1; linarith
  rw [fcut_eq_zero h2, mul_zero]
lemma lam_eq_moebius {R : ℝ} (hR : 1 < R) {d : ℕ} (hd1 : 1 ≤ d) (hd : (d : ℝ) ≤ R) :
    lam R d = μ d := by
  unfold lam
  have hlR : 0 < Real.log R := Real.log_pos hR
  have h0 : 0 ≤ Real.log d / Real.log R :=
    div_nonneg (Real.log_nonneg (by exact_mod_cast hd1)) hlR.le
  have h1 : Real.log d / Real.log R ≤ 1 := by
    rw [div_le_one hlR]
    exact Real.log_le_log (by exact_mod_cast hd1) hd
  rw [fcut_eq_one h0 h1, mul_one]
lemma sum_moebius_divisors_real {n : ℕ} (hn : n ≠ 1) : ∑ d ∈ n.divisors, (μ d : ℝ) = 0 := by
  have h := congrArg (fun F : ArithmeticFunction ℝ => F n) (coe_moebius_mul_coe_zeta (R := ℝ))
  simp only [coe_mul_zeta_apply, intCoe_apply, one_apply_ne hn] at h
  exact h
lemma betaR_one {R : ℝ} (hR : 1 < R) : betaR R 1 = 1 := by
  unfold betaR
  rw [Nat.divisors_one, Finset.sum_singleton, lam_eq_moebius hR le_rfl (by simp; linarith)]
  simp
lemma betaR_eq_zero {R : ℝ} (hR : 1 < R) {n : ℕ} (h1 : 1 < n) (hn : (n : ℝ) ≤ R) :
    betaR R n = 0 := by
  unfold betaR
  have : ∀ d ∈ n.divisors, lam R d = μ d := by
    intro d hd
    have hdn := Nat.divisor_le hd
    have hd1 : 1 ≤ d := Nat.pos_of_mem_divisors hd
    exact lam_eq_moebius hR hd1 (le_trans (by exact_mod_cast hdn) hn)
  rw [Finset.sum_congr rfl this]
  exact sum_moebius_divisors_real (by omega)
lemma mem_Dset_of_lam_ne {R : ℝ} (hR : 1 < R) {d : ℕ} (hd1 : 1 ≤ d) (h : lam R d ≠ 0) :
    d ∈ Dset R := by
  unfold Dset
  rw [Finset.mem_Icc]
  refine ⟨hd1, ?_⟩
  by_contra hc
  push Not at hc
  apply h
  apply lam_eq_zero hR
  have := Nat.lt_of_floor_lt hc
  exact this
lemma betaR_eq_sum {R : ℝ} (hR : 1 < R) {n : ℕ} (hn : n ≠ 0) :
    betaR R n = ∑ d ∈ Dset R, if d ∣ n then lam R d else 0 := by
  unfold betaR
  rw [← Finset.sum_filter]
  symm
  apply Finset.sum_subset_zero_on_sdiff
  · intro d hd
    rw [Finset.mem_filter] at hd
    exact Nat.mem_divisors.mpr ⟨hd.2, hn⟩
  · intro d hd
    rw [Finset.mem_sdiff, Finset.mem_filter] at hd
    by_contra hne
    apply hd.2
    have hdn := Nat.mem_divisors.mp hd.1
    exact ⟨mem_Dset_of_lam_ne hR (Nat.pos_of_dvd_of_pos hdn.1 (Nat.pos_of_ne_zero hn)) hne, hdn.1⟩
  · intro d _; rfl
lemma card_Dset_le {R : ℝ} (hR : 1 ≤ R) : ((Dset R).card : ℝ) ≤ R ^ 2 := by
  unfold Dset
  rw [Nat.card_Icc, Nat.add_sub_cancel]
  exact Nat.floor_le (by positivity)
lemma sum_beta_mul_dvd {R₁ R₂ : ℝ} (h1 : 1 < R₁) (h2 : 1 < R₂) (N e : ℕ) :
    ∑ n ∈ Finset.Ioc 0 N, (if e ∣ n then betaR R₁ n * betaR R₂ n else 0) =
      ∑ d₁ ∈ Dset R₁, ∑ d₂ ∈ Dset R₂,
        lam R₁ d₁ * lam R₂ d₂ * ((N / Nat.lcm (Nat.lcm d₁ d₂) e : ℕ) : ℝ) := by
  have step : ∀ n ∈ Finset.Ioc 0 N, (if e ∣ n then betaR R₁ n * betaR R₂ n else 0) =
      ∑ d₁ ∈ Dset R₁, ∑ d₂ ∈ Dset R₂,
        (if Nat.lcm (Nat.lcm d₁ d₂) e ∣ n then lam R₁ d₁ * lam R₂ d₂ else 0) := by
    intro n hn
    have hn0 : n ≠ 0 := by rw [Finset.mem_Ioc] at hn; omega
    rw [betaR_eq_sum h1 hn0, betaR_eq_sum h2 hn0, Finset.sum_mul_sum]
    by_cases he : e ∣ n
    · rw [if_pos he]
      apply Finset.sum_congr rfl; intro d₁ _
      apply Finset.sum_congr rfl; intro d₂ _
      by_cases hd₁ : d₁ ∣ n <;> by_cases hd₂ : d₂ ∣ n
      · rw [if_pos hd₁, if_pos hd₂, if_pos (Nat.lcm_dvd (Nat.lcm_dvd hd₁ hd₂) he)]
      · rw [if_neg hd₂, mul_zero, if_neg]
        intro h; exact hd₂ ((Nat.dvd_lcm_right d₁ d₂).trans ((Nat.dvd_lcm_left _ e).trans h))
      · rw [if_neg hd₁, zero_mul, if_neg]
        intro h; exact hd₁ ((Nat.dvd_lcm_left d₁ d₂).trans ((Nat.dvd_lcm_left _ e).trans h))
      · rw [if_neg hd₁, zero_mul, if_neg]
        intro h; exact hd₁ ((Nat.dvd_lcm_left d₁ d₂).trans ((Nat.dvd_lcm_left _ e).trans h))
    · rw [if_neg he]
      symm
      apply Finset.sum_eq_zero; intro d₁ _
      apply Finset.sum_eq_zero; intro d₂ _
      rw [if_neg]
      intro h; exact he ((Nat.dvd_lcm_right _ e).trans h)
  rw [Finset.sum_congr rfl step, Finset.sum_comm]
  apply Finset.sum_congr rfl; intro d₁ _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro d₂ _
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Nat.Ioc_filter_dvd_card_eq_div]
  ring
noncomputable def Sbil (R₁ R₂ : ℝ) : ℝ :=
  ∑ d₁ ∈ Dset R₁, ∑ d₂ ∈ Dset R₂, lam R₁ d₁ * lam R₂ d₂ / (Nat.lcm d₁ d₂ : ℝ)
lemma floor_div_err (N D : ℕ) (hD : 0 < D) :
    |((N / D : ℕ) : ℝ) - (N : ℝ) / D| ≤ 1 := by
  have hDR : (0 : ℝ) < D := by exact_mod_cast hD
  have h1 : ((N / D : ℕ) : ℝ) ≤ (N : ℝ) / D := Nat.cast_div_le
  have h2 : (N : ℝ) / D < ((N / D : ℕ) : ℝ) + 1 := by
    rw [div_lt_iff₀ hDR]
    have := Nat.lt_div_mul_add hD (a := N)
    have h3 : (N : ℝ) < ((N / D * D + D : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at h3; linarith
  rw [abs_le]; constructor <;> linarith
lemma lcm_pos_of_mem {R₁ R₂ : ℝ} {d₁ d₂ e : ℕ} (hd₁ : d₁ ∈ Dset R₁) (hd₂ : d₂ ∈ Dset R₂)
    (he : 0 < e) : 0 < Nat.lcm (Nat.lcm d₁ d₂) e := by
  unfold Dset at hd₁ hd₂
  rw [Finset.mem_Icc] at hd₁ hd₂
  exact Nat.lcm_pos (Nat.lcm_pos (by omega) (by omega)) he
lemma mean_dvd {R₁ R₂ : ℝ} (h1 : 1 < R₁) (h2 : 1 < R₂) (N e : ℕ) (he : 0 < e) :
    |∑ n ∈ Finset.Ioc 0 N, (if e ∣ n then betaR R₁ n * betaR R₂ n else 0) -
      N * ∑ d₁ ∈ Dset R₁, ∑ d₂ ∈ Dset R₂,
        lam R₁ d₁ * lam R₂ d₂ / (Nat.lcm (Nat.lcm d₁ d₂) e : ℝ)| ≤
      ((Dset R₁).card : ℝ) * (Dset R₂).card := by
  rw [sum_beta_mul_dvd h1 h2, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have : ∀ d₁ ∈ Dset R₁, |∑ d₂ ∈ Dset R₂, lam R₁ d₁ * lam R₂ d₂ *
      ((N / Nat.lcm (Nat.lcm d₁ d₂) e : ℕ) : ℝ) -
      N * ∑ d₂ ∈ Dset R₂, lam R₁ d₁ * lam R₂ d₂ / (Nat.lcm (Nat.lcm d₁ d₂) e : ℝ)| ≤
      (Dset R₂).card := by
    intro d₁ hd₁
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have : ∀ d₂ ∈ Dset R₂, |lam R₁ d₁ * lam R₂ d₂ * ((N / Nat.lcm (Nat.lcm d₁ d₂) e : ℕ) : ℝ) -
        N * (lam R₁ d₁ * lam R₂ d₂ / (Nat.lcm (Nat.lcm d₁ d₂) e : ℝ))| ≤ 1 := by
      intro d₂ hd₂
      have hL := lcm_pos_of_mem hd₁ hd₂ he
      have e1 : lam R₁ d₁ * lam R₂ d₂ * ((N / Nat.lcm (Nat.lcm d₁ d₂) e : ℕ) : ℝ) -
          N * (lam R₁ d₁ * lam R₂ d₂ / (Nat.lcm (Nat.lcm d₁ d₂) e : ℝ)) =
          lam R₁ d₁ * lam R₂ d₂ * (((N / Nat.lcm (Nat.lcm d₁ d₂) e : ℕ) : ℝ) -
            (N : ℝ) / (Nat.lcm (Nat.lcm d₁ d₂) e : ℕ)) := by push_cast; ring
      rw [e1, abs_mul, abs_mul]
      have a1 := abs_lam_le R₁ d₁
      have a2 := abs_lam_le R₂ d₂
      have a3 := floor_div_err N _ hL
      calc |lam R₁ d₁| * |lam R₂ d₂| * |((N / Nat.lcm (Nat.lcm d₁ d₂) e : ℕ) : ℝ) -
            (N : ℝ) / (Nat.lcm (Nat.lcm d₁ d₂) e : ℕ)| ≤ 1 * 1 * 1 := by
            gcongr
        _ = 1 := by ring
    refine (Finset.sum_le_sum this).trans ?_
    simp
  refine (Finset.sum_le_sum this).trans ?_
  simp
lemma mean_bil {R₁ R₂ : ℝ} (h1 : 1 < R₁) (h2 : 1 < R₂) (N : ℕ) :
    |∑ n ∈ Finset.Ioc 0 N, betaR R₁ n * betaR R₂ n - N * Sbil R₁ R₂| ≤
      ((Dset R₁).card : ℝ) * (Dset R₂).card := by
  have h := mean_dvd h1 h2 N 1 one_pos
  simp only [one_dvd, if_true, Nat.lcm_one_right] at h
  exact h
lemma nonpos_of_forall_nat_mul_le {a b : ℝ} (h : ∀ N : ℕ, (N : ℝ) * a ≤ b) : a ≤ 0 := by
  by_contra ha
  push Not at ha
  obtain ⟨N, hN⟩ := exists_nat_gt (b / a)
  have := h N
  rw [div_lt_iff₀ ha] at hN
  linarith
lemma abs_Sbil_le {R₁ R₂ : ℝ} (h1 : 1 < R₁) (h2 : 1 < R₂) :
    |Sbil R₁ R₂| ≤ (Sbil R₁ R₁ + Sbil R₂ R₂) / 2 := by
  set E : ℝ := ((Dset R₁).card : ℝ) * (Dset R₂).card + ((Dset R₁).card : ℝ) * (Dset R₁).card +
    ((Dset R₂).card : ℝ) * (Dset R₂).card
  have key : ∀ N : ℕ, ∀ s : ℝ, s = 1 ∨ s = -1 →
      (N : ℝ) * (2 * s * Sbil R₁ R₂ - Sbil R₁ R₁ - Sbil R₂ R₂) ≤ 3 * E := by
    intro N s hs
    have m12 := mean_bil h1 h2 N
    have m11 := mean_bil h1 h1 N
    have m22 := mean_bil h2 h2 N
    have hpos : 0 ≤ ∑ n ∈ Finset.Ioc 0 N, (betaR R₁ n - s * betaR R₂ n) ^ 2 :=
      Finset.sum_nonneg fun n _ => sq_nonneg _
    have hs2 : s ^ 2 = 1 := by rcases hs with h | h <;> rw [h] <;> norm_num
    have e : ∑ n ∈ Finset.Ioc 0 N, (betaR R₁ n - s * betaR R₂ n) ^ 2 =
        ∑ n ∈ Finset.Ioc 0 N, betaR R₁ n * betaR R₁ n -
          2 * s * ∑ n ∈ Finset.Ioc 0 N, betaR R₁ n * betaR R₂ n +
          ∑ n ∈ Finset.Ioc 0 N, betaR R₂ n * betaR R₂ n := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro n _
      have : (betaR R₁ n - s * betaR R₂ n) ^ 2 = betaR R₁ n * betaR R₁ n -
          2 * s * (betaR R₁ n * betaR R₂ n) + s ^ 2 * (betaR R₂ n * betaR R₂ n) := by ring
      rw [this, hs2]; ring
    rw [e] at hpos
    have hE0 : 0 ≤ ((Dset R₁).card : ℝ) * (Dset R₂).card := by positivity
    have hE1 : 0 ≤ ((Dset R₁).card : ℝ) * (Dset R₁).card := by positivity
    have hE2 : 0 ≤ ((Dset R₂).card : ℝ) * (Dset R₂).card := by positivity
    rw [abs_le] at m12 m11 m22
    have hsabs : |s| = 1 := by rcases hs with h | h <;> rw [h] <;> norm_num
    have t1 : |2 * s * (∑ n ∈ Finset.Ioc 0 N, betaR R₁ n * betaR R₂ n - N * Sbil R₁ R₂)| ≤
        2 * (((Dset R₁).card : ℝ) * (Dset R₂).card) := by
      rw [abs_mul, abs_mul, hsabs, abs_two]
      have := abs_le.mpr m12
      linarith
    rw [abs_le] at t1
    nlinarith [t1.1, t1.2, m11.1, m11.2, m22.1, m22.2]
  have hp := nonpos_of_forall_nat_mul_le (fun N => key N 1 (Or.inl rfl))
  have hm := nonpos_of_forall_nat_mul_le (fun N => key N (-1) (Or.inr rfl))
  rw [abs_le]; constructor <;> linarith
noncomputable def kap (q : ℕ) (R : ℝ) : ℝ :=
  ∑ e ∈ q.divisors, (μ e : ℝ) * ∑ d₁ ∈ Dset R, ∑ d₂ ∈ Dset R,
    lam R d₁ * lam R d₂ / (Nat.lcm (Nat.lcm d₁ d₂) e : ℝ)
lemma sum_coprime_eq {q : ℕ} (hq : 0 < q) (R : ℝ) (N : ℕ) :
    ∑ n ∈ Finset.Ioc 0 N, (if Nat.Coprime n q then betaR R n * betaR R n else 0) =
      ∑ e ∈ q.divisors, (μ e : ℝ) *
        ∑ n ∈ Finset.Ioc 0 N, (if e ∣ n then betaR R n * betaR R n else 0) := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro n _
  have hcop : (if Nat.Coprime n q then (1 : ℝ) else 0) = ∑ e ∈ q.divisors, if e ∣ n then (μ e : ℝ) else 0 := by
    rw [← Finset.sum_filter]
    have hfil : q.divisors.filter (· ∣ n) = (Nat.gcd n q).divisors := by
      ext e
      simp only [Finset.mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
      constructor
      · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨⟨h3, h1⟩, (Nat.gcd_pos_of_pos_right n hq).ne'⟩
      · rintro ⟨⟨h1, h2⟩, _⟩; exact ⟨⟨h2, hq.ne'⟩, h1⟩
    rw [hfil]
    by_cases hc : Nat.Coprime n q
    · rw [if_pos hc, Nat.Coprime.gcd_eq_one hc, Nat.divisors_one, Finset.sum_singleton]; simp
    · rw [if_neg hc, sum_moebius_divisors_real hc]
  have : (if Nat.Coprime n q then betaR R n * betaR R n else 0) =
      (if Nat.Coprime n q then (1 : ℝ) else 0) * (betaR R n * betaR R n) := by
    split_ifs <;> ring
  rw [this, hcop, Finset.sum_mul]
  apply Finset.sum_congr rfl; intro e _
  split_ifs <;> ring
lemma mean_coprime {q : ℕ} (hq : 0 < q) {R : ℝ} (hR : 1 < R) (N : ℕ) :
    |∑ n ∈ Finset.Ioc 0 N, (if Nat.Coprime n q then betaR R n * betaR R n else 0) - N * kap q R| ≤
      q * (((Dset R).card : ℝ) * (Dset R).card) := by
  rw [sum_coprime_eq hq R N, kap, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have : ∀ e ∈ q.divisors, |(μ e : ℝ) * ∑ n ∈ Finset.Ioc 0 N,
      (if e ∣ n then betaR R n * betaR R n else 0) -
      N * ((μ e : ℝ) * ∑ d₁ ∈ Dset R, ∑ d₂ ∈ Dset R,
        lam R d₁ * lam R d₂ / (Nat.lcm (Nat.lcm d₁ d₂) e : ℝ))| ≤
      ((Dset R).card : ℝ) * (Dset R).card := by
    intro e he
    have he0 : 0 < e := Nat.pos_of_mem_divisors he
    have h := mean_dvd hR hR N e he0
    have e1 : (μ e : ℝ) * ∑ n ∈ Finset.Ioc 0 N, (if e ∣ n then betaR R n * betaR R n else 0) -
        N * ((μ e : ℝ) * ∑ d₁ ∈ Dset R, ∑ d₂ ∈ Dset R,
          lam R d₁ * lam R d₂ / (Nat.lcm (Nat.lcm d₁ d₂) e : ℝ)) =
        (μ e : ℝ) * (∑ n ∈ Finset.Ioc 0 N, (if e ∣ n then betaR R n * betaR R n else 0) -
          N * ∑ d₁ ∈ Dset R, ∑ d₂ ∈ Dset R,
            lam R d₁ * lam R d₂ / (Nat.lcm (Nat.lcm d₁ d₂) e : ℝ)) := by ring
    rw [e1, abs_mul]
    have hmu : |(μ e : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one (n := e)
    calc |(μ e : ℝ)| * _ ≤ 1 * (((Dset R).card : ℝ) * (Dset R).card) :=
          mul_le_mul hmu h (abs_nonneg _) zero_le_one
      _ = _ := one_mul _
  refine (Finset.sum_le_sum this).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have : (q.divisors.card : ℝ) ≤ q := by exact_mod_cast Nat.card_divisors_le_self q
  have h0 : 0 ≤ ((Dset R).card : ℝ) * (Dset R).card := by positivity
  nlinarith
lemma kap_bounds {q : ℕ} (hq : 0 < q) {R : ℝ} (hR : 1 < R) :
    0 ≤ kap q R ∧ kap q R ≤ Sbil R R := by
  set E : ℝ := q * (((Dset R).card : ℝ) * (Dset R).card) + ((Dset R).card : ℝ) * (Dset R).card
  have hE0 : 0 ≤ ((Dset R).card : ℝ) * (Dset R).card := by positivity
  constructor
  · have : ∀ N : ℕ, (N : ℝ) * (-kap q R) ≤ E := by
      intro N
      have h := mean_coprime hq hR N
      have hpos : 0 ≤ ∑ n ∈ Finset.Ioc 0 N, (if Nat.Coprime n q then betaR R n * betaR R n else 0) :=
        Finset.sum_nonneg fun n _ => by split_ifs <;> nlinarith [sq_nonneg (betaR R n)]
      rw [abs_le] at h
      have : (0 : ℝ) ≤ q * (((Dset R).card : ℝ) * (Dset R).card) := by positivity
      nlinarith
    linarith [nonpos_of_forall_nat_mul_le this]
  · have : ∀ N : ℕ, (N : ℝ) * (kap q R - Sbil R R) ≤ E := by
      intro N
      have h := mean_coprime hq hR N
      have h2 := mean_bil hR hR N
      have hle : ∑ n ∈ Finset.Ioc 0 N, (if Nat.Coprime n q then betaR R n * betaR R n else 0) ≤
          ∑ n ∈ Finset.Ioc 0 N, betaR R n * betaR R n :=
        Finset.sum_le_sum fun n _ => by split_ifs <;> nlinarith [sq_nonneg (betaR R n)]
      rw [abs_le] at h h2
      nlinarith
    linarith [nonpos_of_forall_nat_mul_le this]
end Gallagher
end
section
open scoped BigOperators ArithmeticFunction.Moebius ArithmeticFunction.zeta
open Finset Real ArithmeticFunction
namespace Gallagher
noncomputable def ratioAF : ArithmeticFunction ℝ :=
  ⟨fun n => (n : ℝ) / (Nat.totient n : ℝ), by simp⟩
noncomputable def gAF : ArithmeticFunction ℝ :=
  ⟨fun n => (μ n : ℝ) ^ 2 / (Nat.totient n : ℝ), by simp⟩
lemma ratioAF_apply (n : ℕ) : ratioAF n = (n : ℝ) / (Nat.totient n : ℝ) := rfl
lemma gAF_apply (n : ℕ) : gAF n = (μ n : ℝ) ^ 2 / (Nat.totient n : ℝ) := rfl
lemma ratioAF_mult : ratioAF.IsMultiplicative := by
  refine ⟨by simp [ratioAF_apply], fun {m n} hmn => ?_⟩
  simp only [ratioAF_apply, Nat.totient_mul hmn]
  push_cast
  rw [mul_div_mul_comm]
lemma gAF_mult : gAF.IsMultiplicative := by
  refine ⟨by simp [gAF_apply], fun {m n} hmn => ?_⟩
  simp only [gAF_apply, Nat.totient_mul hmn, isMultiplicative_moebius.map_mul_of_coprime hmn]
  push_cast
  rw [mul_pow, mul_div_mul_comm]
lemma ratio_eq_sum (n : ℕ) :
    (n : ℝ) / (Nat.totient n : ℝ) = ∑ d ∈ n.divisors, (μ d : ℝ) ^ 2 / (Nat.totient d : ℝ) := by
  have hmul : (gAF * (ζ : ArithmeticFunction ℝ)).IsMultiplicative :=
    gAF_mult.mul isMultiplicative_zeta.natCast
  have key : ratioAF = gAF * (ζ : ArithmeticFunction ℝ) := by
    rw [ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers _ ratioAF_mult _ hmul]
    intro p i hp
    rw [coe_mul_zeta_apply, Nat.sum_divisors_prime_pow hp, ratioAF_apply]
    rcases Nat.eq_zero_or_pos i with h | h
    · subst h; simp [gAF_apply]
    · rw [Finset.sum_range_succ']
      have hs : ∑ x ∈ Finset.range i, gAF (p ^ (x + 1)) = 1 / ((p : ℝ) - 1) := by
        rw [Finset.sum_eq_single 0]
        · rw [gAF_apply, zero_add, pow_one, moebius_apply_prime hp, Nat.totient_prime hp]
          have hp1 : 1 ≤ p := hp.one_lt.le
          push_cast [Nat.cast_sub hp1]
          ring
        · intro b _ hb
          rw [gAF_apply, moebius_apply_prime_pow hp (by omega), if_neg (by omega)]
          simp
        · intro h0; exfalso; exact h0 (Finset.mem_range.mpr h)
      rw [hs, pow_zero, gAF_apply]
      simp only [ArithmeticFunction.moebius_apply_one, Nat.totient_one]
      rw [Nat.totient_prime_pow hp h]
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
      have hp1 : 1 ≤ p := hp.one_lt.le
      push_cast [Nat.cast_sub hp1]
      have hpi : (p : ℝ) ^ i = p ^ (i - 1) * p := by
        rw [← pow_succ]; congr 1; omega
      rw [hpi]
      have hpp : (p : ℝ) ^ (i - 1) ≠ 0 := by positivity
      have hp1' : (p : ℝ) - 1 ≠ 0 := by linarith
      field_simp
      ring
  have := congrArg (fun F : ArithmeticFunction ℝ => F n) key
  simp only [ratioAF_apply, coe_mul_zeta_apply, gAF_apply] at this
  exact this
lemma gAF_le_one (n : ℕ) : (μ n : ℝ) ^ 2 / (Nat.totient n : ℝ) ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h; simp
  have h1 : (μ n : ℝ) ^ 2 ≤ 1 := by
    have := abs_moebius_le_one (n := n)
    have h2 : |(μ n : ℝ)| ≤ 1 := by exact_mod_cast this
    nlinarith [abs_nonneg (μ n : ℝ), sq_abs (μ n : ℝ)]
  have h3 : (1 : ℝ) ≤ Nat.totient n := by exact_mod_cast Nat.totient_pos.mpr h
  rw [div_le_one (by linarith)]; linarith
lemma gAF_nonneg (n : ℕ) : 0 ≤ (μ n : ℝ) ^ 2 / (Nat.totient n : ℝ) := by positivity
lemma sum_divisors_comm (N : ℕ) (h : ℕ → ℕ → ℝ) :
    ∑ e ∈ Icc 1 N, ∑ d ∈ e.divisors, h d e =
      ∑ d ∈ Icc 1 N, ∑ e ∈ (Icc 1 N).filter (d ∣ ·), h d e := by
  apply Finset.sum_comm'
  intro e d
  simp only [Finset.mem_Icc, Nat.mem_divisors, Finset.mem_filter]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    exact ⟨⟨⟨h1, h2⟩, h3⟩, Nat.pos_of_dvd_of_pos h3 (by omega), le_trans (Nat.le_of_dvd (by omega) h3) h2⟩
  · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4, h5⟩
    exact ⟨⟨h1, h2⟩, h3, by omega⟩
lemma sum_filter_dvd_le (N d : ℕ) (hd : 1 ≤ d) (f : ℕ → ℝ) (hf : ∀ m, 0 ≤ f m) :
    ∑ e ∈ (Icc 1 N).filter (d ∣ ·), f e ≤ ∑ m ∈ Icc 1 N, f (d * m) := by
  have himg : (Icc 1 N).filter (d ∣ ·) = ((Icc 1 N).filter (fun m => d * m ≤ N)).image (d * ·) := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨⟨h1, h2⟩, m, rfl⟩
      refine ⟨m, ⟨⟨?_, ?_⟩, h2⟩, rfl⟩
      · rcases Nat.eq_zero_or_pos m with h | h
        · subst h; omega
        · exact h
      · exact le_trans (Nat.le_mul_of_pos_left m (by omega)) h2
    · rintro ⟨m, ⟨⟨h1, _⟩, h3⟩, rfl⟩
      exact ⟨⟨Nat.mul_pos (by omega) (by omega), h3⟩, dvd_mul_right d m⟩
  rw [himg, Finset.sum_image (fun a _ b _ hab => Nat.eq_of_mul_eq_mul_left (by omega) hab)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun m _ _ => hf _)
lemma sum_Icc_inv_sq_le (N : ℕ) : ∑ m ∈ Icc 1 N, 1 / ((m : ℝ) ^ 2) ≤ 2 := by
  have h := sum_Ioo_inv_sq_le (α := ℝ) 0 (N + 1)
  have e : Icc 1 N = Ioo 0 (N + 1) := by ext m; simp; omega
  rw [e]
  simp only [one_div]
  push_cast at h
  linarith
lemma sum_Icc_inv_le (N : ℕ) : ∑ m ∈ Icc 1 N, 1 / (m : ℝ) ≤ 1 + Real.log N := by
  have h := harmonic_le_one_add_log N
  rw [harmonic_eq_sum_Icc] at h
  push_cast at h
  simpa [one_div] using h
theorem sum_inv_totient_le (N : ℕ) :
    ∑ e ∈ Icc 1 N, 1 / (Nat.totient e : ℝ) ≤ 4 * (1 + Real.log N) := by
  have hlog : 0 ≤ 1 + Real.log N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · subst h; simp
    · have := Real.log_nonneg (show (1 : ℝ) ≤ N by exact_mod_cast h); linarith
  have step1 : ∀ e ∈ Icc 1 N, 1 / (Nat.totient e : ℝ) =
      ∑ d ∈ e.divisors, (μ d : ℝ) ^ 2 / (Nat.totient d : ℝ) * (1 / (e : ℝ)) := by
    intro e he
    have he1 : (1 : ℝ) ≤ e := by exact_mod_cast (Finset.mem_Icc.mp he).1
    rw [← Finset.sum_mul, ← ratio_eq_sum]
    field_simp
  rw [Finset.sum_congr rfl step1, sum_divisors_comm]
  have step2 : ∀ d ∈ Icc 1 N, ∑ e ∈ (Icc 1 N).filter (d ∣ ·),
      (μ d : ℝ) ^ 2 / (Nat.totient d : ℝ) * (1 / (e : ℝ)) ≤
      (μ d : ℝ) ^ 2 / (Nat.totient d : ℝ) * (1 / (d : ℝ)) * (1 + Real.log N) := by
    intro d hd
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    rw [← Finset.mul_sum]
    have h1 := sum_filter_dvd_le N d hd1 (fun e => 1 / (e : ℝ)) (fun m => by positivity)
    have h2 : ∑ m ∈ Icc 1 N, 1 / ((d * m : ℕ) : ℝ) = (1 / (d : ℝ)) * ∑ m ∈ Icc 1 N, 1 / (m : ℝ) := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro m _; push_cast; field_simp
    rw [h2] at h1
    have h3 := sum_Icc_inv_le N
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (gAF_nonneg d)
    calc ∑ e ∈ (Icc 1 N).filter (d ∣ ·), 1 / (e : ℝ) ≤ 1 / (d : ℝ) * ∑ m ∈ Icc 1 N, 1 / (m : ℝ) := h1
      _ ≤ 1 / (d : ℝ) * (1 + Real.log N) := mul_le_mul_of_nonneg_left h3 (by positivity)
  refine (Finset.sum_le_sum step2).trans ?_
  rw [← Finset.sum_mul, mul_comm, mul_comm (4 : ℝ)]
  apply mul_le_mul_of_nonneg_left _ hlog
  have step3 : ∀ d ∈ Icc 1 N, (μ d : ℝ) ^ 2 / (Nat.totient d : ℝ) * (1 / (d : ℝ)) ≤
      ∑ k ∈ d.divisors, 1 / ((d : ℝ) ^ 2) := by
    intro d hd
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (Finset.mem_Icc.mp hd).1
    have hmu : (μ d : ℝ) ^ 2 ≤ 1 := by
      have := abs_moebius_le_one (n := d)
      have h2 : |(μ d : ℝ)| ≤ 1 := by exact_mod_cast this
      nlinarith [abs_nonneg (μ d : ℝ), sq_abs (μ d : ℝ)]
    have e1 : (μ d : ℝ) ^ 2 / (Nat.totient d : ℝ) * (1 / (d : ℝ)) =
        (μ d : ℝ) ^ 2 * (1 / ((d : ℝ) ^ 2)) * ((d : ℝ) / (Nat.totient d : ℝ)) := by
      field_simp
    rw [e1, ratio_eq_sum d, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k _
    have hk := gAF_le_one k
    have hk0 := gAF_nonneg k
    have hdd : (0 : ℝ) ≤ 1 / ((d : ℝ) ^ 2) := by positivity
    calc (μ d : ℝ) ^ 2 * (1 / ((d : ℝ) ^ 2)) * ((μ k : ℝ) ^ 2 / (Nat.totient k : ℝ))
        ≤ 1 * (1 / ((d : ℝ) ^ 2)) * 1 := by gcongr
      _ = 1 / ((d : ℝ) ^ 2) := by ring
  refine (Finset.sum_le_sum step3).trans ?_
  rw [sum_divisors_comm]
  have step4 : ∀ k ∈ Icc 1 N, ∑ d ∈ (Icc 1 N).filter (k ∣ ·), 1 / ((d : ℝ) ^ 2) ≤
      1 / ((k : ℝ) ^ 2) * 2 := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have h1 := sum_filter_dvd_le N k hk1 (fun d => 1 / ((d : ℝ) ^ 2)) (fun m => by positivity)
    have h2 : ∑ m ∈ Icc 1 N, 1 / (((k * m : ℕ) : ℝ) ^ 2) =
        1 / ((k : ℝ) ^ 2) * ∑ m ∈ Icc 1 N, 1 / ((m : ℝ) ^ 2) := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro m _; push_cast; field_simp
    rw [h2] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (sum_Icc_inv_sq_le N) (by positivity))
  refine (Finset.sum_le_sum step4).trans ?_
  rw [← Finset.sum_mul]
  have := sum_Icc_inv_sq_le N
  nlinarith
noncomputable def yS (R : ℝ) (e : ℕ) : ℝ :=
  ∑ d ∈ (Dset R).filter (e ∣ ·), lam R d / d
theorem Sbil_diag (R : ℝ) :
    Sbil R R = ∑ e ∈ Dset R, (Nat.totient e : ℝ) * yS R e ^ 2 := by
  unfold Sbil yS
  have hD : ∀ d ∈ Dset R, 1 ≤ d := fun d hd => (Finset.mem_Icc.mp hd).1
  have step : ∀ d₁ ∈ Dset R, ∀ d₂ ∈ Dset R, lam R d₁ * lam R d₂ / (Nat.lcm d₁ d₂ : ℝ) =
      ∑ e ∈ Dset R, if e ∣ d₁ ∧ e ∣ d₂ then
        (Nat.totient e : ℝ) * (lam R d₁ / d₁) * (lam R d₂ / d₂) else 0 := by
    intro d₁ h₁ d₂ h₂
    have hd₁ := hD d₁ h₁
    have hd₂ := hD d₂ h₂
    rw [← Finset.sum_filter]
    have hfil : (Dset R).filter (fun e => e ∣ d₁ ∧ e ∣ d₂) = (Nat.gcd d₁ d₂).divisors := by
      ext e
      simp only [Finset.mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
      constructor
      · rintro ⟨_, h1, h2⟩; exact ⟨⟨h1, h2⟩, (Nat.gcd_pos_of_pos_left _ (by omega)).ne'⟩
      · rintro ⟨⟨h1, h2⟩, _⟩
        refine ⟨?_, h1, h2⟩
        unfold Dset at h₁ ⊢
        rw [Finset.mem_Icc] at h₁ ⊢
        exact ⟨Nat.pos_of_dvd_of_pos h1 (by omega), le_trans (Nat.le_of_dvd (by omega) h1) h₁.2⟩
    rw [hfil, ← Finset.sum_mul, ← Finset.sum_mul]
    have hsum : ∑ e ∈ (Nat.gcd d₁ d₂).divisors, (Nat.totient e : ℝ) = Nat.gcd d₁ d₂ := by
      exact_mod_cast Nat.sum_totient _
    rw [hsum]
    have hl : ((Nat.lcm d₁ d₂ : ℕ) : ℝ) = (d₁ : ℝ) * d₂ / Nat.gcd d₁ d₂ := by
      have := Nat.gcd_mul_lcm d₁ d₂
      have hg : (0 : ℝ) < Nat.gcd d₁ d₂ := by exact_mod_cast Nat.gcd_pos_of_pos_left _ (by omega)
      rw [eq_div_iff hg.ne']
      have h' : ((Nat.gcd d₁ d₂ * Nat.lcm d₁ d₂ : ℕ) : ℝ) = ((d₁ * d₂ : ℕ) : ℝ) := by
        rw [this]
      push_cast at h'; linarith
    rw [hl]
    have h1 : (0 : ℝ) < d₁ := by exact_mod_cast hd₁
    have h2 : (0 : ℝ) < d₂ := by exact_mod_cast hd₂
    have hg : (0 : ℝ) < Nat.gcd d₁ d₂ := by exact_mod_cast Nat.gcd_pos_of_pos_left _ (by omega)
    field_simp
  rw [Finset.sum_congr rfl (fun d₁ h₁ => Finset.sum_congr rfl (step d₁ h₁))]
  have inner : ∀ d₁ ∈ Dset R, ∑ d₂ ∈ Dset R, ∑ e ∈ Dset R, (if e ∣ d₁ ∧ e ∣ d₂ then
      (Nat.totient e : ℝ) * (lam R d₁ / d₁) * (lam R d₂ / d₂) else 0) =
      ∑ e ∈ Dset R, ∑ d₂ ∈ Dset R, (if e ∣ d₁ ∧ e ∣ d₂ then
      (Nat.totient e : ℝ) * (lam R d₁ / d₁) * (lam R d₂ / d₂) else 0) := fun _ _ => Finset.sum_comm
  rw [Finset.sum_congr rfl inner, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  have he : ∀ d₁ ∈ Dset R, ∑ d₂ ∈ Dset R, (if e ∣ d₁ ∧ e ∣ d₂ then
      (Nat.totient e : ℝ) * (lam R d₁ / d₁) * (lam R d₂ / d₂) else 0) =
      (Nat.totient e : ℝ) * ((if e ∣ d₁ then lam R d₁ / d₁ else 0) *
        ∑ d₂ ∈ Dset R, if e ∣ d₂ then lam R d₂ / d₂ else 0) := by
    intro d₁ _
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d₂ _
    by_cases h1 : e ∣ d₁ <;> by_cases h2 : e ∣ d₂
    · rw [if_pos ⟨h1, h2⟩, if_pos h1, if_pos h2]; ring
    · rw [if_neg (fun h => h2 h.2), if_neg h2]; ring
    · rw [if_neg (fun h => h1 h.1), if_neg h1]; ring
    · rw [if_neg (fun h => h1 h.1), if_neg h1]; ring
  rw [Finset.sum_congr rfl he, ← Finset.mul_sum, ← Finset.sum_mul, sq]
  simp only [Finset.sum_filter]
end Gallagher
end
section
open scoped BigOperators FourierTransform
open Real Complex MeasureTheory
namespace Gallagher
noncomputable def phiC (u : ℝ) : ℂ := ((Real.exp u * fcut u : ℝ) : ℂ)
lemma contDiff_fcut : ContDiff ℝ 5 fcut := by
  unfold fcut
  exact cutBump.contDiff (n := 5)
lemma contDiff_phiC : ContDiff ℝ 5 phiC := by
  unfold phiC
  exact Complex.ofRealCLM.contDiff.comp (Real.contDiff_exp.mul contDiff_fcut)
lemma hasCompactSupport_fcut : HasCompactSupport fcut := by
  unfold fcut
  exact ContDiffBump.hasCompactSupport _
lemma hasCompactSupport_phiC : HasCompactSupport phiC := by
  have h : HasCompactSupport (fun u => Real.exp u * fcut u) :=
    HasCompactSupport.mul_left hasCompactSupport_fcut
  exact h.comp_left (g := fun x : ℝ => (x : ℂ)) (by simp)
lemma integrable_iteratedDeriv_phiC (n : ℕ) (hn : n ≤ 5) : Integrable (iteratedDeriv n phiC) := by
  have hc : Continuous (iteratedDeriv n phiC) :=
    contDiff_phiC.continuous_iteratedDeriv n (by exact_mod_cast hn)
  have hs : HasCompactSupport (iteratedDeriv n phiC) := by
    have h := hasCompactSupport_phiC.iteratedFDeriv (𝕜 := ℝ) n
    have e : iteratedDeriv n phiC = (fun L => L (fun _ => (1 : ℝ))) ∘ iteratedFDeriv ℝ n phiC := by
      funext x; simp [iteratedDeriv_eq_iteratedFDeriv]
    rw [e]
    exact h.comp_left (by simp)
  exact hc.integrable_of_hasCompactSupport hs
noncomputable def Fphi : ℝ → ℂ := 𝓕 phiC
lemma continuous_Fphi : Continuous Fphi := by
  unfold Fphi
  have hi : Integrable phiC := by
    have := integrable_iteratedDeriv_phiC 0 (by norm_num)
    simpa using this
  exact VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (by fun_prop) hi
lemma norm_Fphi_le (ξ : ℝ) : ‖Fphi ξ‖ ≤ ∫ u, ‖phiC u‖ :=
  VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ _
lemma norm_Fphi_mul_le (ξ : ℝ) :
    (2 * π * |ξ|) ^ 4 * ‖Fphi ξ‖ ≤ ∫ u, ‖iteratedDeriv 4 phiC u‖ := by
  have h := fourier_iteratedDeriv (N := 5) (n := 4) contDiff_phiC
    (fun n hn => integrable_iteratedDeriv_phiC n (by exact_mod_cast hn)) (by norm_num)
  have h2 := congrFun h ξ
  have h3 : ‖𝓕 (iteratedDeriv 4 phiC) ξ‖ ≤ ∫ u, ‖iteratedDeriv 4 phiC u‖ :=
    VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ _
  rw [h2, norm_smul, norm_pow] at h3
  have h4 : ‖(2 * π * I * ξ : ℂ)‖ = 2 * π * |ξ| := by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Complex.norm_ofNat]
    rw [Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    ring
  rw [h4] at h3
  exact h3
theorem Fphi_decay : ∃ CF : ℝ, 0 ≤ CF ∧ ∀ ξ : ℝ, ‖Fphi ξ‖ * (1 + |ξ|) ^ 4 ≤ CF := by
  set C0 := ∫ u, ‖phiC u‖
  set C4 := ∫ u, ‖iteratedDeriv 4 phiC u‖
  have hC0 : 0 ≤ C0 := integral_nonneg fun _ => norm_nonneg _
  have hC4 : 0 ≤ C4 := integral_nonneg fun _ => norm_nonneg _
  refine ⟨16 * (C0 + C4), by positivity, fun ξ => ?_⟩
  have hF0 := norm_nonneg (Fphi ξ)
  have h0 := norm_Fphi_le ξ
  have h4 := norm_Fphi_mul_le ξ
  have hpi : (1 : ℝ) ≤ 2 * π := by linarith [Real.pi_gt_three]
  rcases le_or_gt |ξ| 1 with hξ | hξ
  · have : (1 + |ξ|) ^ 4 ≤ 16 := by
      have : 1 + |ξ| ≤ 2 := by linarith
      calc (1 + |ξ|) ^ 4 ≤ 2 ^ 4 := pow_le_pow_left₀ (by positivity) this 4
        _ = 16 := by norm_num
    nlinarith
  · have hx : (1 + |ξ|) ^ 4 ≤ 16 * |ξ| ^ 4 := by
      have : 1 + |ξ| ≤ 2 * |ξ| := by linarith
      calc (1 + |ξ|) ^ 4 ≤ (2 * |ξ|) ^ 4 := pow_le_pow_left₀ (by positivity) this 4
        _ = 16 * |ξ| ^ 4 := by ring
    have hx2 : |ξ| ^ 4 ≤ (2 * π * |ξ|) ^ 4 := by
      rw [mul_pow]
      have : (1 : ℝ) ≤ (2 * π) ^ 4 := one_le_pow₀ hpi
      nlinarith [pow_nonneg (abs_nonneg ξ) 4]
    have : ‖Fphi ξ‖ * |ξ| ^ 4 ≤ C4 := by
      calc ‖Fphi ξ‖ * |ξ| ^ 4 ≤ ‖Fphi ξ‖ * (2 * π * |ξ|) ^ 4 := mul_le_mul_of_nonneg_left hx2 hF0
        _ ≤ C4 := by linarith
    nlinarith
lemma integrable_Fphi_weight (k : ℕ) (hk : k ≤ 2) :
    Integrable (fun ξ : ℝ => ‖Fphi ξ‖ * (1 + |ξ|) ^ k) := by
  obtain ⟨CF, hCF0, hCF⟩ := Fphi_decay
  have hint : Integrable (fun ξ : ℝ => CF * (1 + ‖ξ‖) ^ (-(2 : ℝ))) :=
    (integrable_one_add_norm (E := ℝ) (r := 2) (by simp)).const_mul CF
  refine hint.mono' ?_ ?_
  · exact ((continuous_Fphi.norm.mul ((continuous_const.add continuous_abs).pow k))).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun ξ => ?_
    have h1 : (1 : ℝ) ≤ 1 + |ξ| := by linarith [abs_nonneg ξ]
    have hpos : 0 < 1 + |ξ| := by linarith
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Real.norm_eq_abs]
    have e : (1 + |ξ|) ^ (-(2 : ℝ)) = 1 / (1 + |ξ|) ^ 2 := by
      rw [Real.rpow_neg hpos.le, Real.rpow_two, one_div]
    rw [e]
    have hk' : (1 + |ξ|) ^ k ≤ (1 + |ξ|) ^ 2 := pow_le_pow_right₀ h1 hk
    have := hCF ξ
    have h4 : (1 + |ξ|) ^ 4 = (1 + |ξ|) ^ 2 * (1 + |ξ|) ^ 2 := by ring
    rw [h4] at this
    rw [mul_one_div, le_div_iff₀ (by positivity)]
    have hF0 := norm_nonneg (Fphi ξ)
    calc ‖Fphi ξ‖ * (1 + |ξ|) ^ k * (1 + |ξ|) ^ 2 ≤ ‖Fphi ξ‖ * (1 + |ξ|) ^ 2 * (1 + |ξ|) ^ 2 := by
          gcongr
      _ ≤ CF := by rw [mul_assoc]; exact this
lemma integrable_Fphi : Integrable Fphi := by
  have h := integrable_Fphi_weight 0 (by norm_num)
  simp only [pow_zero, mul_one] at h
  exact (integrable_norm_iff continuous_Fphi.aestronglyMeasurable).mp h
theorem fcut_fourier (u : ℝ) :
    ((fcut u : ℝ) : ℂ) = ∫ ξ, Fphi ξ * Complex.exp (-(1 - 2 * π * I * ξ) * u) := by
  have hcont : Continuous phiC := contDiff_phiC.continuous
  have hi : Integrable phiC := by
    have := integrable_iteratedDeriv_phiC 0 (by norm_num)
    simpa using this
  have hinv := hcont.fourierInv_fourier_eq hi integrable_Fphi
  have hu := congrFun hinv u
  rw [fourierInv_eq'] at hu
  have er : Real.exp (-u) * (Real.exp u * fcut u) = fcut u := by
    rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  have e1 : ((fcut u : ℝ) : ℂ) = (Real.exp (-u) : ℂ) * phiC u := by
    unfold phiC
    rw [← Complex.ofReal_mul, er]
  rw [e1, ← hu, ← integral_const_mul]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun ξ => ?_
  simp only [smul_eq_mul]
  have hin : (inner ℝ ξ u : ℝ) = ξ * u := by
    simp [real_inner_eq_re_inner, mul_comm]
  rw [hin]
  unfold Fphi
  have hx : Complex.exp (-(1 - 2 * π * I * ξ) * u) =
      (Real.exp (-u) : ℂ) * Complex.exp (((2 * π * (ξ * u) : ℝ) : ℂ) * I) := by
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hx]
  ring
end Gallagher
end
section
open scoped BigOperators ArithmeticFunction.Moebius
open Real Complex ArithmeticFunction LSeries
namespace Gallagher
noncomputable def coprMu (e : ℕ) (m : ℕ) : ℂ := if Nat.Coprime m e then (μ m : ℂ) else 0
noncomputable def divMu (e : ℕ) (d : ℕ) : ℂ := if d ∣ e then (μ d : ℂ) else 0
lemma coprMu_mult (e : ℕ) : (toArithmeticFunction (coprMu e)).IsMultiplicative := by
  refine ⟨by simp [toArithmeticFunction, coprMu], fun {m n} hmn => ?_⟩
  simp only [toArithmeticFunction, ArithmeticFunction.coe_mk, coprMu]
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm; simp
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn; simp
  rw [if_neg (by positivity), if_neg hm.ne', if_neg hn.ne']
  by_cases h1 : Nat.Coprime m e <;> by_cases h2 : Nat.Coprime n e
  · rw [if_pos (Nat.coprime_mul_iff_left.mpr ⟨h1, h2⟩), if_pos h1, if_pos h2,
      isMultiplicative_moebius.map_mul_of_coprime hmn]
    push_cast; ring
  · rw [if_neg (fun h => h2 (Nat.coprime_mul_iff_left.mp h).2), if_neg h2, mul_zero]
  · rw [if_neg (fun h => h1 (Nat.coprime_mul_iff_left.mp h).1), if_neg h1, zero_mul]
  · rw [if_neg (fun h => h1 (Nat.coprime_mul_iff_left.mp h).1), if_neg h1, zero_mul]
lemma divMu_mult {e : ℕ} (he : e ≠ 0) : (toArithmeticFunction (divMu e)).IsMultiplicative := by
  refine ⟨by simp [toArithmeticFunction, divMu], fun {m n} hmn => ?_⟩
  simp only [toArithmeticFunction, ArithmeticFunction.coe_mk, divMu]
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm; simp
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn; simp
  rw [if_neg (by positivity), if_neg hm.ne', if_neg hn.ne',
    isMultiplicative_moebius.map_mul_of_coprime hmn]
  have hiff : m * n ∣ e ↔ m ∣ e ∧ n ∣ e :=
    ⟨fun h => ⟨(dvd_mul_right m n).trans h, (dvd_mul_left n m).trans h⟩,
      fun h => hmn.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
  by_cases h1 : m ∣ e <;> by_cases h2 : n ∣ e <;> simp [hiff, h1, h2]
lemma coprMu_conv {e : ℕ} (he : e ≠ 0) :
    toArithmeticFunction (coprMu e) * toArithmeticFunction (divMu e) =
      ((μ : ArithmeticFunction ℤ) : ArithmeticFunction ℂ) := by
  rw [IsMultiplicative.eq_iff_eq_on_prime_powers _ ((coprMu_mult e).mul (divMu_mult he)) _
    isMultiplicative_moebius.intCast]
  intro p k hp
  rw [ArithmeticFunction.mul_apply, intCoe_apply]
  have hpk : p ^ k ≠ 0 := pow_ne_zero _ hp.ne_zero
  by_cases hpe : p ∣ e
  · rw [Finset.sum_eq_single (1, p ^ k)]
    · simp only [toArithmeticFunction, ArithmeticFunction.coe_mk, coprMu, divMu]
      rw [if_neg one_ne_zero, if_neg hpk, if_pos (Nat.coprime_one_left e)]
      simp only [ArithmeticFunction.moebius_apply_one, Int.cast_one, one_mul]
      split_ifs with hdvd
      · rfl
      · rcases Nat.lt_or_ge k 2 with hk | hk
        · interval_cases k
          · simp at hdvd
          · simp at hdvd; exact absurd hpe hdvd
        · rw [moebius_apply_prime_pow hp (by omega), if_neg (by omega)]; simp
    · intro b hb hb1
      rw [Nat.mem_divisorsAntidiagonal] at hb
      have hb1' : b.1 ≠ 1 := by
        intro h; apply hb1
        ext
        · exact h
        · rw [h, one_mul] at hb; exact hb.1
      have hdvd : b.1 ∣ p ^ k := ⟨b.2, hb.1.symm⟩
      obtain ⟨i, hi, hbi⟩ := (Nat.dvd_prime_pow hp).mp hdvd
      have hi0 : i ≠ 0 := by intro h; rw [h, pow_zero] at hbi; exact hb1' hbi
      have hA : toArithmeticFunction (coprMu e) b.1 = 0 := by
        simp only [toArithmeticFunction, ArithmeticFunction.coe_mk]
        split_ifs
        · rfl
        · unfold coprMu
          rw [if_neg]
          rw [hbi]
          intro hcop
          have := Nat.Coprime.coprime_dvd_left (dvd_pow_self p hi0) hcop
          exact (Nat.Prime.coprime_iff_not_dvd hp).mp this hpe
      rw [hA, zero_mul]
    · intro h; exfalso; apply h
      rw [Nat.mem_divisorsAntidiagonal]; exact ⟨one_mul _, hpk⟩
  · rw [Finset.sum_eq_single (p ^ k, 1)]
    · simp only [toArithmeticFunction, ArithmeticFunction.coe_mk, coprMu, divMu]
      rw [if_neg hpk, if_neg one_ne_zero, if_pos (one_dvd e),
        if_pos (Nat.Coprime.pow_left k ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpe))]
      simp
    · intro b hb hb1
      rw [Nat.mem_divisorsAntidiagonal] at hb
      have hb1' : b.2 ≠ 1 := by
        intro h; apply hb1
        ext
        · rw [h, mul_one] at hb; exact hb.1
        · exact h
      have hdvd : b.2 ∣ p ^ k := ⟨b.1, by rw [mul_comm]; exact hb.1.symm⟩
      obtain ⟨i, hi, hbi⟩ := (Nat.dvd_prime_pow hp).mp hdvd
      have hi0 : i ≠ 0 := by intro h; rw [h, pow_zero] at hbi; exact hb1' hbi
      have hB : toArithmeticFunction (divMu e) b.2 = 0 := by
        simp only [toArithmeticFunction, ArithmeticFunction.coe_mk]
        split_ifs
        · rfl
        · unfold divMu
          rw [if_neg]
          rw [hbi]
          intro hd
          exact hpe ((dvd_pow_self p hi0).trans hd)
      rw [hB, mul_zero]
    · intro h; exfalso; apply h
      rw [Nat.mem_divisorsAntidiagonal]; exact ⟨mul_one _, hpk⟩
lemma norm_coprMu_le_one (e m : ℕ) : ‖coprMu e m‖ ≤ 1 := by
  unfold coprMu
  split_ifs
  · have := abs_moebius_le_one (n := m)
    rw [Complex.norm_intCast]; exact_mod_cast this
  · simp
lemma norm_divMu_le_one (e m : ℕ) : ‖divMu e m‖ ≤ 1 := by
  unfold divMu
  split_ifs
  · have := abs_moebius_le_one (n := m)
    rw [Complex.norm_intCast]; exact_mod_cast this
  · simp
lemma summable_of_bounded {f : ℕ → ℂ} (hf : ∀ n, ‖f n‖ ≤ 1) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable f s :=
  LSeriesSummable_of_le_const_mul_rpow (x := 1) hs ⟨1, fun n _ => by simp [hf n]⟩
lemma coprMu_mul_divMu {e : ℕ} (he : e ≠ 0) {s : ℂ} (hs : 1 < s.re) :
    LSeries (coprMu e) s * LSeries (divMu e) s = LSeries (fun n => ((μ n : ℤ) : ℂ)) s := by
  rw [← LSeries_convolution' (summable_of_bounded (norm_coprMu_le_one e) hs)
    (summable_of_bounded (norm_divMu_le_one e) hs)]
  apply LSeries_congr
  intro n _
  have h := congrArg (fun F : ArithmeticFunction ℂ => F n) (coprMu_conv he)
  simp only [intCoe_apply] at h
  exact h
lemma LSeries_divMu {e : ℕ} (he : e ≠ 0) (s : ℂ) :
    LSeries (divMu e) s = ∑ d ∈ e.divisors, (μ d : ℂ) * ((d : ℂ) ^ s)⁻¹ := by
  unfold LSeries
  rw [tsum_eq_sum (s := e.divisors)]
  · apply Finset.sum_congr rfl
    intro d hd
    have hd0 : d ≠ 0 := Nat.ne_of_gt (Nat.pos_of_mem_divisors hd)
    rw [term_of_ne_zero hd0, divMu, if_pos (Nat.dvd_of_mem_divisors hd), div_eq_mul_inv]
  · intro d hd
    rcases Nat.eq_zero_or_pos d with h0 | h0
    · subst h0; simp
    · rw [term_of_ne_zero h0.ne', divMu, if_neg]
      · simp
      · intro hdvd; exact hd (Nat.mem_divisors.mpr ⟨hdvd, he⟩)
noncomputable def powAF (s : ℂ) : ArithmeticFunction ℂ :=
  toArithmeticFunction (fun d : ℕ => ((d : ℂ) ^ s)⁻¹)
lemma powAF_mult (s : ℂ) : (powAF s).IsMultiplicative := by
  refine ⟨by simp [powAF, toArithmeticFunction], fun {m n} _ => ?_⟩
  simp only [powAF, toArithmeticFunction, ArithmeticFunction.coe_mk]
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm; simp
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn; simp
  rw [if_neg (by positivity), if_neg hm.ne', if_neg hn.ne']
  push_cast
  rw [Complex.natCast_mul_natCast_cpow, mul_inv]
lemma LSeries_divMu_prod {e : ℕ} (he : Squarefree e) (s : ℂ) :
    LSeries (divMu e) s = ∏ p ∈ e.primeFactors, (1 - ((p : ℂ) ^ s)⁻¹) := by
  have he0 : e ≠ 0 := Squarefree.ne_zero he
  have hR : ∏ p ∈ e.primeFactors, (1 - ((p : ℂ) ^ s)⁻¹) = ∏ p ∈ e.primeFactors, (1 - powAF s p) := by
    apply Finset.prod_congr rfl
    intro p hp
    have hp0 : p ≠ 0 := (Nat.prime_of_mem_primeFactors hp).ne_zero
    simp [powAF, toArithmeticFunction, hp0]
  rw [LSeries_divMu he0, hR, IsMultiplicative.prodPrimeFactors_one_sub_of_squarefree _ (powAF_mult s) he]
  apply Finset.sum_congr rfl
  intro d hd
  have hd0 : d ≠ 0 := Nat.ne_of_gt (Nat.pos_of_mem_divisors hd)
  simp [powAF, toArithmeticFunction, hd0]
lemma prod_one_sub_inv_eq (e : ℕ) (he : e ≠ 0) :
    ∏ p ∈ e.primeFactors, (1 - 1 / (p : ℝ)) = (Nat.totient e : ℝ) / e := by
  have h := Nat.totient_mul_prod_primeFactors e
  have hprod : (0 : ℝ) < ∏ p ∈ e.primeFactors, (p : ℝ) :=
    Finset.prod_pos fun p hp => by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
  have hR : ((Nat.totient e : ℝ)) * ∏ p ∈ e.primeFactors, (p : ℝ) =
      (e : ℝ) * ∏ p ∈ e.primeFactors, ((p : ℝ) - 1) := by
    have h' : ((Nat.totient e * ∏ p ∈ e.primeFactors, p : ℕ) : ℝ) =
        ((e * ∏ p ∈ e.primeFactors, (p - 1) : ℕ) : ℝ) := by rw [h]
    push_cast at h'
    rw [h']
    congr 1
    apply Finset.prod_congr rfl
    intro p hp
    rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_lt.le]; simp
  have he' : (0 : ℝ) < e := by exact_mod_cast Nat.pos_of_ne_zero he
  have e1 : ∏ p ∈ e.primeFactors, (1 - 1 / (p : ℝ)) =
      (∏ p ∈ e.primeFactors, ((p : ℝ) - 1)) / ∏ p ∈ e.primeFactors, (p : ℝ) := by
    rw [← Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro p hp
    have : (0 : ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
    field_simp
  rw [e1, div_eq_div_iff hprod.ne' he'.ne']
  linarith
lemma norm_divMu_ge {e : ℕ} (he : Squarefree e) {s : ℂ} (hs : 1 ≤ s.re) :
    (Nat.totient e : ℝ) / e ≤ ‖LSeries (divMu e) s‖ := by
  have he0 : e ≠ 0 := Squarefree.ne_zero he
  rw [LSeries_divMu_prod he, norm_prod, ← prod_one_sub_inv_eq e he0]
  apply Finset.prod_le_prod
  · intro p hp
    have : (1 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt.le
    rw [sub_nonneg, div_le_one (by linarith)]; exact this
  · intro p hp
    have hp1 : (1 : ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
    have hp0 : (0 : ℝ) < p := by linarith
    have hn : ‖((p : ℂ) ^ s)⁻¹‖ ≤ 1 / (p : ℝ) := by
      rw [norm_inv, Complex.norm_natCast_cpow_of_pos (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos)]
      rw [one_div]
      apply inv_anti₀ hp0
      calc (p : ℝ) = (p : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (p : ℝ) ^ s.re := Real.rpow_le_rpow_of_exponent_le hp1.le hs
    have := norm_sub_norm_le (1 : ℂ) ((p : ℂ) ^ s)⁻¹
    rw [norm_one] at this
    linarith
theorem norm_coprMu_le {e : ℕ} (he : Squarefree e) {s : ℂ} (hs : 1 < s.re) :
    ‖LSeries (coprMu e) s‖ ≤ (e : ℝ) / Nat.totient e * ‖LSeries (fun n => ((μ n : ℤ) : ℂ)) s‖ := by
  have he0 : e ≠ 0 := Squarefree.ne_zero he
  have hφ : (0 : ℝ) < Nat.totient e := by exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero he0)
  have he' : (0 : ℝ) < e := by exact_mod_cast Nat.pos_of_ne_zero he0
  have hB := norm_divMu_ge he hs.le
  have hBpos : 0 < ‖LSeries (divMu e) s‖ := lt_of_lt_of_le (div_pos hφ he') hB
  rw [← coprMu_mul_divMu he0 hs, norm_mul]
  have hA := norm_nonneg (LSeries (coprMu e) s)
  rw [div_mul_eq_mul_div, le_div_iff₀ hφ]
  calc ‖LSeries (coprMu e) s‖ * (Nat.totient e : ℝ)
      = ‖LSeries (coprMu e) s‖ * ((Nat.totient e : ℝ) / e) * e := by field_simp
    _ ≤ ‖LSeries (coprMu e) s‖ * ‖LSeries (divMu e) s‖ * e := by gcongr
    _ = (e : ℝ) * (‖LSeries (coprMu e) s‖ * ‖LSeries (divMu e) s‖) := by ring
lemma LSeries_mu_eq {s : ℂ} (hs : 1 < s.re) :
    riemannZeta s * LSeries (fun n => ((μ n : ℤ) : ℂ)) s = 1 := by
  have h := LSeries_zeta_mul_Lseries_moebius hs
  rw [LSeries_zeta_eq_riemannZeta hs] at h
  exact h
theorem norm_LSeries_mu_small : ∃ δ : ℝ, 0 < δ ∧ ∀ z : ℂ, 0 < z.re → ‖z‖ ≤ δ →
    ‖LSeries (fun n => ((μ n : ℤ) : ℂ)) (1 + z)‖ ≤ 2 * ‖z‖ := by
  have hc : ContinuousAt Lzeta 1 := differentiable_Lzeta.continuous.continuousAt
  have hev : ∀ᶠ s in nhds (1 : ℂ), ‖Lzeta s - 1‖ < 1 / 2 := by
    have := hc.eventually (Metric.ball_mem_nhds (Lzeta 1) (by norm_num : (0 : ℝ) < 1 / 2))
    filter_upwards [this] with s hs
    rw [dist_eq_norm, Lzeta_one] at hs
    exact hs
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨ε / 2, by positivity, fun z hz0 hzδ => ?_⟩
  have hz : z ≠ 0 := by intro h; rw [h] at hz0; simp at hz0
  have hs1 : 1 + z ≠ 1 := by intro h; apply hz; linear_combination h
  have hre : 1 < (1 + z).re := by simp; linarith
  have hL := hball (y := 1 + z) (by rw [dist_eq_norm]; simp; linarith)
  have hLz : ‖Lzeta (1 + z)‖ ≥ 1 / 2 := by
    have := norm_sub_norm_le (1 : ℂ) (1 - Lzeta (1 + z))
    rw [norm_one, sub_sub_cancel] at this
    rw [norm_sub_rev] at hL
    linarith
  have hmu := LSeries_mu_eq hre
  rw [Lzeta_of_ne hs1] at hLz
  have e1 : (1 + z - 1) = z := by ring
  rw [e1] at hLz
  have hLmu : LSeries (fun n => ((μ n : ℤ) : ℂ)) (1 + z) = z / (z * riemannZeta (1 + z)) := by
    have hζ : riemannZeta (1 + z) ≠ 0 := by
      intro h; rw [h, zero_mul] at hmu; exact zero_ne_one hmu
    field_simp
    linear_combination hmu
  rw [hLmu, norm_div]
  have hpos : 0 < ‖z * riemannZeta (1 + z)‖ := by linarith
  rw [div_le_iff₀ hpos]
  nlinarith [norm_nonneg z]
lemma sum_rpow_le {σ : ℝ} (hσ : 1 < σ) (N : ℕ) :
    ∑ n ∈ Finset.range N, ((n + 1 : ℕ) : ℝ) ^ (-σ) ≤ 1 + 1 / (σ - 1) := by
  induction N with
  | zero => simp; positivity
  | succ N _ =>
    rw [Finset.sum_range_succ']
    simp only [zero_add, Nat.cast_one, Real.one_rpow]
    have hint : ∑ n ∈ Finset.range N, ((n + 1 + 1 : ℕ) : ℝ) ^ (-σ) ≤
        ∫ x in (1 : ℝ)..(1 + N), x ^ (-σ) := by
      have hanti : AntitoneOn (fun x : ℝ => x ^ (-σ)) (Set.Icc 1 (1 + N)) := by
        intro a ha b _ hab
        exact Real.rpow_le_rpow_of_nonpos (by linarith [ha.1]) hab (by linarith)
      have := hanti.sum_le_integral (x₀ := 1) (a := N)
      convert this using 2
      push_cast; ring_nf
    have hI : ∫ x in (1 : ℝ)..(1 + N), x ^ (-σ) ≤ 1 / (σ - 1) := by
      rw [integral_rpow (Or.inr ⟨by linarith, by
        simp only [Set.mem_uIcc, not_or, not_and, not_le]
        constructor <;> intro h <;> linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]⟩)]
      rw [Real.one_rpow]
      have h1 : 0 ≤ (1 + (N : ℝ)) ^ (-σ + 1) := by positivity
      have key : ((1 + (N : ℝ)) ^ (-σ + 1) - 1) / (-σ + 1) =
          (1 - (1 + (N : ℝ)) ^ (-σ + 1)) / (σ - 1) := by
        have h2 : -σ + 1 ≠ 0 := by linarith
        have h3 : σ - 1 ≠ 0 := by linarith
        field_simp
        ring
      rw [key]
      exact div_le_div_of_nonneg_right (by linarith) (by linarith)
    linarith
lemma norm_LSeries_le_one_add {f : ℕ → ℂ} (hf : ∀ n, ‖f n‖ ≤ 1) {s : ℂ} (hs : 1 < s.re) :
    ‖LSeries f s‖ ≤ 1 + 1 / (s.re - 1) := by
  have hsum := summable_of_bounded hf hs
  have hnorm : Summable fun n => ‖term f s n‖ := hsum.norm
  unfold LSeries
  refine (norm_tsum_le_tsum_norm hnorm).trans ?_
  have hb : ∀ n, ‖term f s n‖ ≤ if n = 0 then 0 else ((n : ℕ) : ℝ) ^ (-s.re) := by
    intro n
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp
    · rw [if_neg h.ne', norm_term_eq, if_neg h.ne']
      rw [div_le_iff₀ (by positivity), ← Real.rpow_add (by exact_mod_cast h)]
      simp [hf n]
  refine Real.tsum_le_of_sum_range_le (fun n => norm_nonneg _) fun N => ?_
  rcases Nat.eq_zero_or_pos N with h | h
  · subst h; simp; positivity
  · obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
    rw [Finset.sum_range_succ']
    simp only [term_zero, norm_zero, add_zero]
    calc ∑ i ∈ Finset.range M, ‖term f s (i + 1)‖ ≤ ∑ i ∈ Finset.range M, ((i + 1 : ℕ) : ℝ) ^ (-s.re) :=
          Finset.sum_le_sum fun i _ => by have := hb (i + 1); simpa using this
      _ ≤ 1 + 1 / (s.re - 1) := sum_rpow_le hs M
end Gallagher
end
section
open scoped BigOperators ArithmeticFunction.Moebius
open Real Complex ArithmeticFunction LSeries MeasureTheory
namespace Gallagher
noncomputable def zR (R ξ : ℝ) : ℂ := (1 - 2 * π * I * ξ) / (Real.log R : ℂ)
lemma zR_re {R : ℝ} (hR : 1 < R) (ξ : ℝ) : (zR R ξ).re = 1 / Real.log R := by
  have hlR : 0 < Real.log R := Real.log_pos hR
  unfold zR
  rw [Complex.div_ofReal_re]
  simp
lemma norm_zR_le {R : ℝ} (hR : 1 < R) (ξ : ℝ) :
    ‖zR R ξ‖ ≤ 2 * π * (1 + |ξ|) / Real.log R := by
  have hlR : 0 < Real.log R := Real.log_pos hR
  unfold zR
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlR]
  apply div_le_div_of_nonneg_right _ hlR.le
  have h1 : ‖(1 : ℂ) - 2 * π * I * ξ‖ ≤ 1 + 2 * π * |ξ| := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one]
    have : ‖(2 * π * I * ξ : ℂ)‖ = 2 * π * |ξ| := by
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Complex.norm_ofNat,
        Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
      ring
    rw [this]
  have hpi : (1 : ℝ) ≤ 2 * π := by linarith [Real.pi_gt_three]
  nlinarith [abs_nonneg ξ]
lemma cexp_log_eq {R : ℝ} (hR : 1 < R) (ξ : ℝ) {n : ℕ} (hn : n ≠ 0) :
    Complex.exp (-(1 - 2 * π * I * ξ) * ((Real.log n / Real.log R : ℝ) : ℂ)) =
      ((n : ℂ) ^ zR R ξ)⁻¹ := by
  have hlR : (Real.log R : ℂ) ≠ 0 := by exact_mod_cast (Real.log_pos hR).ne'
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hn), ← Complex.exp_neg, ← natCast_log]
  congr 1
  unfold zR
  push_cast
  field_simp
lemma norm_cpow_zR_inv_le {R : ℝ} (hR : 1 < R) (ξ : ℝ) {n : ℕ} (hn : n ≠ 0) :
    ‖((n : ℂ) ^ zR R ξ)⁻¹‖ ≤ 1 := by
  rw [norm_inv, Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn), zR_re hR]
  apply inv_le_one_of_one_le₀
  apply Real.one_le_rpow (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn)
  exact (div_pos one_pos (Real.log_pos hR)).le
noncomputable def Gterm (R : ℝ) (e m : ℕ) (ξ : ℝ) : ℂ :=
  coprMu e m / m * (Fphi ξ * Complex.exp (-(1 - 2 * π * I * ξ) *
    ((Real.log (e * m : ℕ) / Real.log R : ℝ) : ℂ)))
lemma norm_cexp_u (ξ u : ℝ) :
    ‖Complex.exp (-(1 - 2 * π * I * ξ) * (u : ℂ))‖ = Real.exp (-u) := by
  rw [Complex.norm_exp]
  congr 1
  simp
lemma integrable_Gterm {R : ℝ} (e m : ℕ) : Integrable (Gterm R e m) := by
  unfold Gterm
  apply Integrable.const_mul
  set u : ℝ := Real.log (e * m : ℕ) / Real.log R
  have hint : Integrable (fun ξ => Real.exp (-u) * ‖Fphi ξ‖) := integrable_Fphi.norm.const_mul _
  refine hint.mono' ?_ ?_
  · exact (continuous_Fphi.mul (Complex.continuous_exp.comp (by fun_prop))).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun ξ => ?_
    rw [norm_mul, norm_cexp_u, mul_comm]
lemma integral_norm_Gterm_le {R : ℝ} (hR : 1 < R) {e : ℕ} (he : 1 ≤ e) (m : ℕ) :
    ∫ ξ, ‖Gterm R e m ξ‖ ≤ (∫ ξ, ‖Fphi ξ‖) * ((m : ℝ) ^ (1 + 1 / Real.log R))⁻¹ := by
  have hlR : 0 < Real.log R := Real.log_pos hR
  rcases Nat.eq_zero_or_pos m with h | h
  · subst h
    have : ∀ ξ, Gterm R e 0 ξ = 0 := by intro ξ; simp [Gterm]
    simp only [this, norm_zero, integral_zero]
    exact mul_nonneg (integral_nonneg fun _ => norm_nonneg _)
      (inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  have hm : (1 : ℝ) ≤ m := by exact_mod_cast h
  have hem : (1 : ℝ) ≤ ((e * m : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by positivity)
  set u : ℝ := Real.log (e * m : ℕ) / Real.log R
  have hpt : ∀ ξ, ‖Gterm R e m ξ‖ ≤ ((m : ℝ) ^ (1 + 1 / Real.log R))⁻¹ * ‖Fphi ξ‖ := by
    intro ξ
    unfold Gterm
    rw [norm_mul, norm_mul, norm_cexp_u, norm_div, Complex.norm_natCast]
    have h1 := norm_coprMu_le_one e m
    have h2 : Real.exp (-u) ≤ ((m : ℝ) ^ (1 / Real.log R))⁻¹ := by
      have : Real.exp (-u) = (((e * m : ℕ) : ℝ) ^ (1 / Real.log R))⁻¹ := by
        rw [Real.rpow_def_of_pos (by linarith), ← Real.exp_neg]
        congr 1; simp only [u]; field_simp
      rw [this]
      apply inv_anti₀ (by positivity)
      apply Real.rpow_le_rpow (by linarith) _ (by positivity)
      push_cast
      nlinarith [(by exact_mod_cast he : (1 : ℝ) ≤ e)]
    have h3 : ((m : ℝ) ^ (1 + 1 / Real.log R))⁻¹ = (1 / (m : ℝ)) * ((m : ℝ) ^ (1 / Real.log R))⁻¹ := by
      rw [Real.rpow_add (by linarith), Real.rpow_one, mul_inv]; ring
    rw [h3]
    have hF := norm_nonneg (Fphi ξ)
    have hc := norm_nonneg (coprMu e m)
    have h4 : ‖coprMu e m‖ / (m : ℝ) ≤ 1 / (m : ℝ) := div_le_div_of_nonneg_right h1 (by linarith)
    have h5 : 0 ≤ Real.exp (-u) := (Real.exp_pos _).le
    calc ‖coprMu e m‖ / (m : ℝ) * (‖Fphi ξ‖ * Real.exp (-u))
        ≤ 1 / (m : ℝ) * (‖Fphi ξ‖ * ((m : ℝ) ^ (1 / Real.log R))⁻¹) := by
          gcongr
      _ = _ := by ring
  calc ∫ ξ, ‖Gterm R e m ξ‖ ≤ ∫ ξ, ((m : ℝ) ^ (1 + 1 / Real.log R))⁻¹ * ‖Fphi ξ‖ :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
          (integrable_Fphi.norm.const_mul _) (Filter.Eventually.of_forall hpt)
    _ = _ := by rw [integral_const_mul]; ring
lemma Gterm_eq {R : ℝ} (hR : 1 < R) {e : ℕ} (he : 1 ≤ e) (m : ℕ) (ξ : ℝ) :
    Gterm R e m ξ = Fphi ξ * ((e : ℂ) ^ zR R ξ)⁻¹ * term (coprMu e) (1 + zR R ξ) m := by
  rcases Nat.eq_zero_or_pos m with h | h
  · subst h; simp [Gterm]
  unfold Gterm
  rw [cexp_log_eq hR ξ (by positivity), term_of_ne_zero h.ne']
  push_cast
  rw [Complex.natCast_mul_natCast_cpow, Complex.cpow_add _ _ (by exact_mod_cast h.ne'),
    Complex.cpow_one]
  have hm : (m : ℂ) ≠ 0 := by exact_mod_cast h.ne'
  have he' : (e : ℂ) ^ zR R ξ ≠ 0 := by
    rw [Complex.cpow_ne_zero_iff_of_exponent_ne_zero]
    · exact_mod_cast (show e ≠ 0 by omega)
    · intro h0
      have := zR_re hR ξ
      rw [h0, Complex.zero_re] at this
      have hlR := Real.log_pos hR
      have : 0 < 1 / Real.log R := by positivity
      linarith
  have hm' : (m : ℂ) ^ zR R ξ ≠ 0 := by
    rw [Complex.cpow_ne_zero_iff_of_exponent_ne_zero]
    · exact hm
    · intro h0
      have := zR_re hR ξ
      rw [h0, Complex.zero_re] at this
      have hlR := Real.log_pos hR
      have : 0 < 1 / Real.log R := by positivity
      linarith
  field_simp
theorem tsum_fcut_eq {R : ℝ} (hR : 1 < R) {e : ℕ} (he : 1 ≤ e) :
    ∑' m : ℕ, coprMu e m / m * ((fcut (Real.log (e * m : ℕ) / Real.log R) : ℝ) : ℂ) =
      ∫ ξ, Fphi ξ * ((e : ℂ) ^ zR R ξ)⁻¹ * LSeries (coprMu e) (1 + zR R ξ) := by
  have hlR : 0 < Real.log R := Real.log_pos hR
  have h1 : ∀ m : ℕ, coprMu e m / m * ((fcut (Real.log (e * m : ℕ) / Real.log R) : ℝ) : ℂ) =
      ∫ ξ, Gterm R e m ξ := by
    intro m
    unfold Gterm
    rw [integral_const_mul, fcut_fourier]
  simp_rw [h1]
  have hsum : Summable fun m => ∫ ξ, ‖Gterm R e m ξ‖ := by
    refine Summable.of_nonneg_of_le (fun m => integral_nonneg fun _ => norm_nonneg _)
      (integral_norm_Gterm_le hR he) ?_
    apply Summable.mul_left
    have hpos := one_div_pos.mpr hlR
    exact Real.summable_nat_rpow_inv.mpr (by linarith)
  rw [integral_tsum_of_summable_integral_norm (fun m => integrable_Gterm e m) hsum]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun ξ => ?_
  simp only
  simp_rw [Gterm_eq hR he]
  rw [tsum_mul_left]
  rfl
lemma yS_eq {R : ℝ} (hR : 1 < R) {e : ℕ} (he : Squarefree e) :
    ((yS R e : ℝ) : ℂ) = (μ e : ℂ) / e *
      ∑' m : ℕ, coprMu e m / m * ((fcut (Real.log (e * m : ℕ) / Real.log R) : ℝ) : ℂ) := by
  have he0 : e ≠ 0 := Squarefree.ne_zero he
  set f : ℕ → ℂ := fun d => if e ∣ d then ((lam R d / d : ℝ) : ℂ) else 0
  have hY : ((yS R e : ℝ) : ℂ) = ∑' d, f d := by
    rw [tsum_eq_sum (s := Dset R)]
    · unfold yS
      push_cast
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro d _
      simp only [f]
      split_ifs <;> push_cast <;> rfl
    · intro d hd
      simp only [f]
      split_ifs
      · rcases Nat.eq_zero_or_pos d with h0 | h0
        · subst h0; simp
        · by_contra hne
          apply hd
          apply mem_Dset_of_lam_ne hR h0
          intro hl; apply hne; rw [hl]; simp
      · rfl
  have hinj : Function.Injective (fun m : ℕ => e * m) := fun a b h => Nat.eq_of_mul_eq_mul_left
    (Nat.pos_of_ne_zero he0) h
  have hsupp : Function.support f ⊆ Set.range (fun m : ℕ => e * m) := by
    intro d hd
    simp only [Function.mem_support, f] at hd
    split_ifs at hd with h
    · obtain ⟨m, rfl⟩ := h; exact ⟨m, rfl⟩
    · exact absurd rfl hd
  rw [hY, ← hinj.tsum_eq hsupp, ← tsum_mul_left]
  congr 1
  funext m
  simp only [f, if_pos (dvd_mul_right e m)]
  unfold lam
  by_cases hc : Nat.Coprime m e
  · have hmu : μ (e * m) = μ e * μ m :=
      isMultiplicative_moebius.map_mul_of_coprime (Nat.Coprime.symm hc)
    unfold coprMu
    rw [if_pos hc, hmu]
    push_cast
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · subst h0; simp
    have : (e : ℂ) ≠ 0 := by exact_mod_cast he0
    have : (m : ℂ) ≠ 0 := by exact_mod_cast h0.ne'
    field_simp
  · have hmu : μ (e * m) = 0 := by
      apply moebius_eq_zero_of_not_squarefree
      intro hsq
      rw [Nat.squarefree_mul_iff] at hsq
      exact hc (Nat.Coprime.symm hsq.1)
    unfold coprMu
    rw [if_neg hc, hmu]
    simp
lemma yS_eq_zero_of_not_squarefree (R : ℝ) {e : ℕ} (he : ¬Squarefree e) : yS R e = 0 := by
  unfold yS
  apply Finset.sum_eq_zero
  intro d hd
  rw [Finset.mem_filter] at hd
  unfold lam
  rw [moebius_eq_zero_of_not_squarefree]
  · simp
  · intro hsq; exact he (hsq.squarefree_of_dvd hd.2)
theorem norm_coprMu_zR_le : ∃ CA : ℝ, 0 < CA ∧ ∀ R : ℝ, Real.exp 1 ≤ R → ∀ e : ℕ, Squarefree e →
    ∀ ξ : ℝ, ‖LSeries (coprMu e) (1 + zR R ξ)‖ ≤
      (e : ℝ) / Nat.totient e * (CA * (1 + |ξ|) ^ 2 / Real.log R) := by
  obtain ⟨δ, hδ, hsmall⟩ := norm_LSeries_mu_small
  refine ⟨4 * π + 2 * (2 * π) ^ 2 / δ ^ 2, by positivity, fun R hR e he ξ => ?_⟩
  have hR1 : 1 < R := lt_of_lt_of_le (by have := Real.add_one_le_exp 1; linarith) hR
  have hlR1 : 1 ≤ Real.log R := by
    rw [Real.le_log_iff_exp_le (by linarith)]; exact hR
  have hlR : 0 < Real.log R := by linarith
  have he0 : e ≠ 0 := Squarefree.ne_zero he
  have hφ : (0 : ℝ) < Nat.totient e := by exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero he0)
  have hratio : (1 : ℝ) ≤ (e : ℝ) / Nat.totient e := by
    rw [le_div_iff₀ hφ, one_mul]; exact_mod_cast Nat.totient_le e
  have hzre : 0 < (zR R ξ).re := by rw [zR_re hR1]; positivity
  have hre : 1 < (1 + zR R ξ).re := by simp; linarith
  have hz := norm_zR_le hR1 ξ
  have hxi : (1 : ℝ) ≤ 1 + |ξ| := by linarith [abs_nonneg ξ]
  have hxi2 : 1 + |ξ| ≤ (1 + |ξ|) ^ 2 := by nlinarith
  have hpi : 0 < π := Real.pi_pos
  rcases le_or_gt ‖zR R ξ‖ δ with hzδ | hzδ
  · have h1 := norm_coprMu_le he hre
    have h2 := hsmall (zR R ξ) hzre hzδ
    have h3 : ‖LSeries (fun n => ((μ n : ℤ) : ℂ)) (1 + zR R ξ)‖ ≤
        (4 * π + 2 * (2 * π) ^ 2 / δ ^ 2) * (1 + |ξ|) ^ 2 / Real.log R := by
      have h4 : 2 * ‖zR R ξ‖ ≤ 4 * π * (1 + |ξ|) ^ 2 / Real.log R := by
        have : 2 * (2 * π * (1 + |ξ|) / Real.log R) ≤ 4 * π * (1 + |ξ|) ^ 2 / Real.log R := by
          rw [mul_div_assoc', div_le_div_iff_of_pos_right hlR]; nlinarith
        linarith
      have h5 : 0 ≤ 2 * (2 * π) ^ 2 / δ ^ 2 * (1 + |ξ|) ^ 2 / Real.log R := by positivity
      have h6 : (4 * π + 2 * (2 * π) ^ 2 / δ ^ 2) * (1 + |ξ|) ^ 2 / Real.log R =
          4 * π * (1 + |ξ|) ^ 2 / Real.log R + 2 * (2 * π) ^ 2 / δ ^ 2 * (1 + |ξ|) ^ 2 / Real.log R := by
        ring
      linarith
    calc ‖LSeries (coprMu e) (1 + zR R ξ)‖
        ≤ (e : ℝ) / Nat.totient e * ‖LSeries (fun n => ((μ n : ℤ) : ℂ)) (1 + zR R ξ)‖ := h1
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by positivity)
  · have h1 := norm_LSeries_le_one_add (norm_coprMu_le_one e) hre
    have hre' : (1 + zR R ξ).re - 1 = 1 / Real.log R := by simp [zR_re hR1]
    rw [hre', one_div_one_div] at h1
    have hk : δ * Real.log R < 2 * π * (1 + |ξ|) := by
      have := lt_of_lt_of_le hzδ hz
      rwa [lt_div_iff₀ hlR] at this
    have hk2 : δ ^ 2 * Real.log R ^ 2 < (2 * π) ^ 2 * (1 + |ξ|) ^ 2 := by
      have h0 : 0 ≤ δ * Real.log R := by positivity
      have := mul_lt_mul'' hk hk h0 h0
      nlinarith
    have hbound : 1 + Real.log R ≤ 2 * (2 * π) ^ 2 / δ ^ 2 * (1 + |ξ|) ^ 2 / Real.log R := by
      rw [le_div_iff₀ hlR]
      have : (1 + Real.log R) * Real.log R ≤ 2 * Real.log R ^ 2 := by nlinarith
      have h2 : 2 * Real.log R ^ 2 ≤ 2 * (2 * π) ^ 2 / δ ^ 2 * (1 + |ξ|) ^ 2 := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        nlinarith
      linarith
    have h3 : 1 + Real.log R ≤ (4 * π + 2 * (2 * π) ^ 2 / δ ^ 2) * (1 + |ξ|) ^ 2 / Real.log R := by
      have : 0 ≤ 4 * π * (1 + |ξ|) ^ 2 / Real.log R := by positivity
      have h6 : (4 * π + 2 * (2 * π) ^ 2 / δ ^ 2) * (1 + |ξ|) ^ 2 / Real.log R =
          4 * π * (1 + |ξ|) ^ 2 / Real.log R + 2 * (2 * π) ^ 2 / δ ^ 2 * (1 + |ξ|) ^ 2 / Real.log R := by
        ring
      linarith
    calc ‖LSeries (coprMu e) (1 + zR R ξ)‖ ≤ 1 + Real.log R := h1
      _ ≤ 1 * ((4 * π + 2 * (2 * π) ^ 2 / δ ^ 2) * (1 + |ξ|) ^ 2 / Real.log R) := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_right hratio (by positivity)
theorem abs_yS_le : ∃ CY : ℝ, 0 < CY ∧ ∀ R : ℝ, Real.exp 1 ≤ R → ∀ e : ℕ, 1 ≤ e →
    |yS R e| ≤ CY / (Nat.totient e * Real.log R) := by
  obtain ⟨CA, hCA, hA⟩ := norm_coprMu_zR_le
  set I2 := ∫ ξ, ‖Fphi ξ‖ * (1 + |ξ|) ^ 2
  have hI2 : 0 ≤ I2 := integral_nonneg fun ξ => by positivity
  refine ⟨CA * I2 + 1, by positivity, fun R hR e he => ?_⟩
  have hR1 : 1 < R := lt_of_lt_of_le (by have := Real.add_one_le_exp 1; linarith) hR
  have hlR1 : 1 ≤ Real.log R := by
    rw [Real.le_log_iff_exp_le (by linarith)]; exact hR
  have hlR : 0 < Real.log R := by linarith
  have hφ : (0 : ℝ) < Nat.totient e := by exact_mod_cast Nat.totient_pos.mpr he
  by_cases hsq : Squarefree e
  · have hY := yS_eq hR1 hsq
    rw [tsum_fcut_eq hR1 he] at hY
    have he' : (0 : ℝ) < e := by exact_mod_cast he
    have hnorm : ‖∫ ξ, Fphi ξ * ((e : ℂ) ^ zR R ξ)⁻¹ * LSeries (coprMu e) (1 + zR R ξ)‖ ≤
        ∫ ξ, (e : ℝ) / Nat.totient e * (CA / Real.log R) * (‖Fphi ξ‖ * (1 + |ξ|) ^ 2) := by
      apply norm_integral_le_of_norm_le ((integrable_Fphi_weight 2 le_rfl).const_mul _)
      refine Filter.Eventually.of_forall fun ξ => ?_
      rw [norm_mul, norm_mul]
      have h1 := norm_cpow_zR_inv_le hR1 ξ (show e ≠ 0 by omega)
      have h2 := hA R hR e hsq ξ
      have hF := norm_nonneg (Fphi ξ)
      calc ‖Fphi ξ‖ * ‖((e : ℂ) ^ zR R ξ)⁻¹‖ * ‖LSeries (coprMu e) (1 + zR R ξ)‖
          ≤ ‖Fphi ξ‖ * 1 * ((e : ℝ) / Nat.totient e * (CA * (1 + |ξ|) ^ 2 / Real.log R)) := by
            gcongr
        _ = _ := by ring
    rw [integral_const_mul] at hnorm
    have hYn : |yS R e| = ‖((yS R e : ℝ) : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs]
    rw [hYn, hY, norm_mul, norm_div, Complex.norm_natCast]
    have hmu : ‖(μ e : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_intCast]; exact_mod_cast abs_moebius_le_one (n := e)
    calc ‖(μ e : ℂ)‖ / (e : ℝ) * ‖∫ ξ, Fphi ξ * ((e : ℂ) ^ zR R ξ)⁻¹ * LSeries (coprMu e) (1 + zR R ξ)‖
        ≤ 1 / (e : ℝ) * ((e : ℝ) / Nat.totient e * (CA / Real.log R) * I2) := by
          gcongr
      _ = CA * I2 / (Nat.totient e * Real.log R) := by field_simp
      _ ≤ (CA * I2 + 1) / (Nat.totient e * Real.log R) := by
          apply div_le_div_of_nonneg_right (by linarith) (by positivity)
  · rw [yS_eq_zero_of_not_squarefree R hsq, abs_zero]
    positivity
theorem Sbil_le : ∃ CS : ℝ, 0 < CS ∧ ∀ R : ℝ, Real.exp 1 ≤ R → Sbil R R ≤ CS / Real.log R := by
  obtain ⟨CY, hCY, hY⟩ := abs_yS_le
  refine ⟨12 * CY ^ 2, by positivity, fun R hR => ?_⟩
  have hR1 : 1 < R := lt_of_lt_of_le (by have := Real.add_one_le_exp 1; linarith) hR
  have hlR1 : 1 ≤ Real.log R := by
    rw [Real.le_log_iff_exp_le (by linarith)]; exact hR
  have hlR : 0 < Real.log R := by linarith
  rw [Sbil_diag]
  have hterm : ∀ e ∈ Dset R, (Nat.totient e : ℝ) * yS R e ^ 2 ≤
      CY ^ 2 / Real.log R ^ 2 * (1 / (Nat.totient e : ℝ)) := by
    intro e he
    have he1 : 1 ≤ e := (Finset.mem_Icc.mp he).1
    have hφ : (0 : ℝ) < Nat.totient e := by exact_mod_cast Nat.totient_pos.mpr he1
    have h := hY R hR e he1
    have h2 : yS R e ^ 2 ≤ (CY / (Nat.totient e * Real.log R)) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
    calc (Nat.totient e : ℝ) * yS R e ^ 2 ≤ (Nat.totient e : ℝ) * (CY / (Nat.totient e * Real.log R)) ^ 2 :=
          mul_le_mul_of_nonneg_left h2 hφ.le
      _ = CY ^ 2 / Real.log R ^ 2 * (1 / (Nat.totient e : ℝ)) := by field_simp
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.mul_sum]
  have hsum := sum_inv_totient_le ⌊R ^ 2⌋₊
  have hfl : Real.log (⌊R ^ 2⌋₊ : ℝ) ≤ 2 * Real.log R := by
    have h1 : (1 : ℝ) ≤ ⌊R ^ 2⌋₊ := by exact_mod_cast Nat.le_floor (by push_cast; nlinarith)
    calc Real.log (⌊R ^ 2⌋₊ : ℝ) ≤ Real.log (R ^ 2) :=
          Real.log_le_log (by linarith) (Nat.floor_le (by positivity))
      _ = 2 * Real.log R := by rw [Real.log_pow]; push_cast; ring
  have hD : Dset R = Finset.Icc 1 ⌊R ^ 2⌋₊ := rfl
  rw [hD]
  have h3 : ∑ e ∈ Finset.Icc 1 ⌊R ^ 2⌋₊, 1 / (Nat.totient e : ℝ) ≤ 12 * Real.log R := by linarith
  calc CY ^ 2 / Real.log R ^ 2 * ∑ e ∈ Finset.Icc 1 ⌊R ^ 2⌋₊, 1 / (Nat.totient e : ℝ)
      ≤ CY ^ 2 / Real.log R ^ 2 * (12 * Real.log R) := by gcongr
    _ = 12 * CY ^ 2 / Real.log R := by field_simp
end Gallagher
end
section
open Complex Filter Topology Set Metric
noncomputable section
namespace Gallagher.UpEM
abbrev Z : ℂ → ℂ := DirichletCharacter.LFunctionTrivChar₁ 1
theorem Z_diff : Differentiable ℂ Z := DirichletCharacter.differentiable_LFunctionTrivChar₁ 1
theorem Z_eq {s : ℂ} (hs : s ≠ 1) : Z s = (s - 1) * riemannZeta s := by
  simp [Z, DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hs,
    DirichletCharacter.LFunctionTrivChar]
def En (n : ℕ) (s : ℂ) : ℂ :=
  (s - 1) * (n : ℂ) ^ (-s) + ((n : ℂ) + 1) ^ (1 - s) - (n : ℂ) ^ (1 - s)
theorem En_differentiable (n : ℕ) (hn : 0 < n) : Differentiable ℂ (En n) := by
  have h1 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have h2 : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero n)
  intro s
  unfold En
  apply DifferentiableAt.sub
  · apply DifferentiableAt.add
    · exact (differentiableAt_id.sub_const 1).mul
        ((differentiableAt_id.neg).const_cpow (Or.inl h1))
    · exact ((differentiableAt_const 1).sub differentiableAt_id).const_cpow (Or.inl h2)
  · exact ((differentiableAt_const 1).sub differentiableAt_id).const_cpow (Or.inl h1)
theorem En_bound (n : ℕ) (hn : 0 < n) (s : ℂ) (hs : 0 < s.re) :
    ‖En n s‖ ≤ ‖s - 1‖ * ‖s‖ * (n : ℝ) ^ (-s.re - 1) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  by_cases hs1 : s = 1
  · subst hs1; simp [En]
  have hs0 : s ≠ 0 := fun h => by rw [h] at hs; simp at hs
  have h1s : (1 - s) ≠ 0 := sub_ne_zero.2 (Ne.symm hs1)
  have hns : -s ≠ 0 := neg_ne_zero.2 hs0
  set f' : ℝ → ℂ := fun u => (1 - s) * (u : ℂ) ^ (-s) with hf'
  have hderf : ∀ u : ℝ, 0 < u → HasDerivAt (fun y : ℝ => (y : ℂ) ^ (1 - s)) (f' u) u := by
    intro u hu
    have := hasDerivAt_ofReal_cpow_const hu.ne' h1s
    simpa [hf', sub_sub, add_comm] using this
  have hderf' : ∀ u : ℝ, 0 < u →
      HasDerivAt f' ((1 - s) * (-s * (u : ℂ) ^ (-s - 1))) u := by
    intro u hu
    exact (hasDerivAt_ofReal_cpow_const hu.ne' hns).const_mul (1 - s)
  have hbd2 : ∀ u ∈ Ico (n : ℝ) (n + 1), ‖(1 - s) * (-s * (u : ℂ) ^ (-s - 1))‖ ≤
      ‖s - 1‖ * ‖s‖ * (n : ℝ) ^ (-s.re - 1) := by
    intro u hu
    have hu0 : 0 < u := hn0.trans_le hu.1
    rw [norm_mul, norm_mul, norm_neg, norm_cpow_eq_rpow_re_of_pos hu0, norm_sub_rev]
    have : u ^ (-s - 1).re ≤ (n : ℝ) ^ (-s.re - 1) := by
      simp only [sub_re, neg_re, one_re]
      exact Real.rpow_le_rpow_of_nonpos hn0 hu.1 (by linarith)
    rw [mul_assoc]
    gcongr
  set K := ‖s - 1‖ * ‖s‖ * (n : ℝ) ^ (-s.re - 1) with hK
  have step1 : ∀ u ∈ Icc (n : ℝ) (n + 1), ‖f' u - f' n‖ ≤ K * (u - n) := by
    apply norm_image_sub_le_of_norm_deriv_le_segment' _ hbd2
    intro u hu
    exact (hderf' u (hn0.trans_le hu.1)).hasDerivWithinAt
  have step2 := norm_image_sub_le_of_norm_deriv_le_segment'
    (f := fun u : ℝ => (u : ℂ) ^ (1 - s) - f' n * u) (f' := fun u => f' u - f' n) (C := K)
    (a := n) (b := n + 1) (fun u hu => by
      have h := (hderf u (hn0.trans_le hu.1)).sub ((hasDerivAt_id u).ofReal_comp.const_mul (f' n))
      convert h.hasDerivWithinAt using 1
      · funext y; simp
      · simp)
    (fun u hu => (step1 u (Ico_subset_Icc_self hu)).trans (by
      have : u - n ≤ 1 := by linarith [hu.2]
      have hK0 : 0 ≤ K := by positivity
      nlinarith [hu.1]))
    (n + 1) ⟨by linarith, le_refl _⟩
  have e : En n s = ((((n : ℝ) + 1 : ℝ) : ℂ) ^ (1 - s) - f' n * (((n : ℝ) + 1 : ℝ) : ℂ)) -
      ((((n : ℝ)) : ℂ) ^ (1 - s) - f' n * ((n : ℝ) : ℂ)) := by
    simp only [En, hf']
    push_cast
    ring
  rw [e]
  simpa using step2
theorem summable_shift_rpow {p : ℝ} (hp : p < -1) :
    Summable (fun n : ℕ => ((n : ℝ) + 1) ^ p) := by
  have h := (summable_nat_add_iff 1).2 (Real.summable_nat_rpow.2 hp)
  simpa using h
def Sser (s : ℂ) : ℂ := ∑' n : ℕ, En (n + 1) s
theorem En_bound' (n : ℕ) (s : ℂ) (hs : 0 < s.re) :
    ‖En (n + 1) s‖ ≤ ‖s - 1‖ * ‖s‖ * ((n : ℝ) + 1) ^ (-s.re - 1) := by
  have := En_bound (n + 1) (Nat.succ_pos n) s hs
  simpa using this
theorem En_summable (s : ℂ) (hs : 0 < s.re) : Summable (fun n : ℕ => ‖En (n + 1) s‖) :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => En_bound' n s hs)
    ((summable_shift_rpow (by linarith : -s.re - 1 < -1)).mul_left _)
theorem En_sum_partial (s : ℂ) (N : ℕ) : ∑ n ∈ Finset.range N, En (n + 1) s =
    (s - 1) * ∑ n ∈ Finset.range N, ((n : ℂ) + 1) ^ (-s) + ((N : ℂ) + 1) ^ (1 - s) - 1 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
    simp only [En]
    push_cast
    ring
theorem Sser_eq (s : ℂ) (hs : 1 < s.re) : Sser s = (s - 1) * riemannZeta s - 1 := by
  have hsum := (En_summable s (by linarith)).of_norm.hasSum.tendsto_sum_nat
  have h2 : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, ((n : ℂ) + 1) ^ (-s)) atTop
      (𝓝 (riemannZeta s)) := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs]
    have hs' : Summable (fun n : ℕ => 1 / ((n : ℂ) + 1) ^ s) := by
      have := (summable_nat_add_iff 1).2 (Complex.summable_one_div_nat_cpow.2 hs)
      simpa using this
    have := hs'.hasSum.tendsto_sum_nat
    simpa [cpow_neg, one_div] using this
  have h3 : Tendsto (fun N : ℕ => ((N : ℂ) + 1) ^ (1 - s)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have : (fun N : ℕ => ‖((N : ℂ) + 1) ^ (1 - s)‖) = fun N : ℕ => ((N : ℝ) + 1) ^ (1 - s.re) := by
      funext N
      have : ((N : ℂ) + 1) = (((N : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
      rw [this, norm_cpow_eq_rpow_re_of_pos (by positivity)]
      simp
    rw [this]
    have := (tendsto_rpow_neg_atTop (by linarith : 0 < s.re - 1)).comp
      (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
    refine this.congr (fun N => ?_)
    simp only [Function.comp]
    ring_nf
  have h4 : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, En (n + 1) s) atTop
      (𝓝 ((s - 1) * riemannZeta s + 0 - 1)) := by
    simp_rw [En_sum_partial]
    exact ((h2.const_mul _).add h3).sub_const 1
  rw [Sser]
  rw [tendsto_nhds_unique hsum h4]
  ring
theorem Sser_diffOn {a K : ℝ} (ha : 0 < a) :
    DifferentiableOn ℂ Sser ({s : ℂ | a < s.re} ∩ ball 0 K) := by
  have hU : IsOpen ({s : ℂ | a < s.re} ∩ ball 0 K) :=
    (isOpen_lt continuous_const continuous_re).inter isOpen_ball
  refine differentiableOn_tsum_of_summable_norm
    ((summable_shift_rpow (by linarith : -a - 1 < -1)).mul_left ((K + 1) * K))
    (fun n => (En_differentiable (n + 1) (Nat.succ_pos n)).differentiableOn) hU ?_
  intro n w hw
  have hw1 : a < w.re := hw.1
  have hw2 : ‖w‖ < K := by simpa using hw.2
  refine (En_bound' n w (by linarith)).trans ?_
  have h1 : ‖w - 1‖ ≤ K + 1 := by
    calc ‖w - 1‖ ≤ ‖w‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ ≤ K + 1 := by simp; linarith
  have h2 : ((n : ℝ) + 1) ^ (-w.re - 1) ≤ ((n : ℝ) + 1) ^ (-a - 1) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]) (by linarith)
  have h3 : 0 ≤ ((n : ℝ) + 1) ^ (-w.re - 1) := by positivity
  calc ‖w - 1‖ * ‖w‖ * ((n : ℝ) + 1) ^ (-w.re - 1) ≤ (K + 1) * K * ((n : ℝ) + 1) ^ (-a - 1) := by
        have hK : 0 < K := lt_of_le_of_lt (norm_nonneg w) hw2
        gcongr
theorem Z_eq_series {s : ℂ} (hs : 0 < s.re) : Z s = 1 + Sser s := by
  set a := min (s.re / 2) 1
  set K := ‖s‖ + 3
  have ha : 0 < a := lt_min (by positivity) one_pos
  have ha1 : a ≤ 1 := min_le_right _ _
  have has : a < s.re := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  set V := {s : ℂ | a < s.re} ∩ ball 0 K
  have hV : IsOpen V := (isOpen_lt continuous_const continuous_re).inter isOpen_ball
  have hVc : IsPreconnected V :=
    ((convex_halfSpace_re_gt a).inter (convex_ball 0 K)).isPreconnected
  have h2V : (2 : ℂ) ∈ V := by
    refine ⟨?_, ?_⟩
    · show a < (2 : ℂ).re
      simp only [re_ofNat]
      linarith
    · simp [K]; linarith [norm_nonneg s]
  have hsV : s ∈ V := ⟨has, by simp [K]⟩
  have hf : AnalyticOnNhd ℂ Z V := fun z _ => Z_diff.analyticAt z
  have hg : AnalyticOnNhd ℂ (fun s => 1 + Sser s) V :=
    ((differentiableOn_const 1).add (Sser_diffOn ha)).analyticOnNhd hV
  have heq : Z =ᶠ[𝓝 (2 : ℂ)] (fun s => 1 + Sser s) := by
    have : {s : ℂ | 1 < s.re} ∈ 𝓝 (2 : ℂ) :=
      (isOpen_lt continuous_const continuous_re).mem_nhds (by simp)
    filter_upwards [this] with w hw
    have hw1 : w ≠ 1 := fun h => by rw [h] at hw; simp at hw
    rw [Z_eq hw1, Sser_eq w hw]; ring
  exact hf.eqOn_of_preconnected_of_eventuallyEq hg hVc h2V heq hsV
end Gallagher.UpEM
end
end
section
open scoped BigOperators
open Complex Real Filter Set Metric
namespace Gallagher
lemma norm_cpow_sub_le' {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) {w : ℂ} (hw : w.re ≤ 1) :
    ‖(y : ℂ) ^ w - (x : ℂ) ^ w‖ ≤ ‖w‖ * (y - x) * x ^ (w.re - 1) := by
  by_cases hw0 : w = 0
  · subst hw0; simp
  have hderiv : ∀ u ∈ Icc x y, HasDerivWithinAt (fun u : ℝ => (u : ℂ) ^ w)
      (w * (u : ℂ) ^ (w - 1)) (Icc x y) u := by
    intro u hu
    exact (hasDerivAt_ofReal_cpow_const (ne_of_gt (lt_of_lt_of_le hx hu.1)) hw0).hasDerivWithinAt
  have hbound : ∀ u ∈ Ico x y, ‖w * (u : ℂ) ^ (w - 1)‖ ≤ ‖w‖ * x ^ (w.re - 1) := by
    intro u hu
    have hu0 : 0 < u := lt_of_lt_of_le hx hu.1
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hu0]
    gcongr
    simp only [sub_re, one_re]
    exact Real.rpow_le_rpow_of_nonpos hx hu.1 (by linarith)
  have hmv := norm_image_sub_le_of_norm_deriv_le_segment' hderiv hbound y (right_mem_Icc.mpr hxy)
  calc ‖(y : ℂ) ^ w - (x : ℂ) ^ w‖ ≤ ‖w‖ * x ^ (w.re - 1) * (y - x) := hmv
    _ = ‖w‖ * (y - x) * x ^ (w.re - 1) := by ring
lemma sum_tail_rpow_le {σ : ℝ} (hσ : 0 < σ) {N : ℕ} (hN : 1 ≤ N) (M : ℕ) :
    ∑ n ∈ Finset.range M, ((n + N : ℕ) : ℝ) ^ (-σ - 1) ≤ (N : ℝ) ^ (-σ) * (1 + 1 / σ) := by
  have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN
  rcases Nat.eq_zero_or_pos M with h | h
  · subst h; simp; positivity
  obtain ⟨M', rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
  rw [Finset.sum_range_succ']
  simp only [zero_add]
  have hint : ∑ n ∈ Finset.range M', ((n + 1 + N : ℕ) : ℝ) ^ (-σ - 1) ≤
      ∫ u in (N : ℝ)..(N + M'), u ^ (-σ - 1) := by
    have hanti : AntitoneOn (fun u : ℝ => u ^ (-σ - 1)) (Set.Icc (N : ℝ) (N + M')) := by
      intro a ha b _ hab
      exact Real.rpow_le_rpow_of_nonpos (by linarith [ha.1]) hab (by linarith)
    have := hanti.sum_le_integral (x₀ := (N : ℝ)) (a := M')
    convert this using 2
    push_cast; ring_nf
  have hI : ∫ u in (N : ℝ)..(N + M'), u ^ (-σ - 1) ≤ (N : ℝ) ^ (-σ) / σ := by
    rw [integral_rpow (Or.inr ⟨by linarith, by
      simp only [Set.mem_uIcc, not_or, not_and, not_le]
      constructor <;> intro h <;> linarith [(Nat.cast_nonneg M' : (0 : ℝ) ≤ M')]⟩)]
    have e : -σ - 1 + 1 = -σ := by ring
    rw [e]
    have h1 : 0 ≤ ((N : ℝ) + M') ^ (-σ) := by positivity
    have key : (((N : ℝ) + M') ^ (-σ) - (N : ℝ) ^ (-σ)) / (-σ) =
        ((N : ℝ) ^ (-σ) - ((N : ℝ) + M') ^ (-σ)) / σ := by
      field_simp
      ring
    rw [key]
    exact div_le_div_of_nonneg_right (by linarith) hσ.le
  have hN1 : ((N : ℕ) : ℝ) ^ (-σ - 1) ≤ (N : ℝ) ^ (-σ) := by
    apply Real.rpow_le_rpow_of_exponent_le hNR; linarith
  have : (N : ℝ) ^ (-σ) * (1 + 1 / σ) = (N : ℝ) ^ (-σ) + (N : ℝ) ^ (-σ) / σ := by ring
  rw [this]
  push_cast at hN1 hint ⊢
  linarith
lemma tsum_tail_rpow_le {σ : ℝ} (hσ : 0 < σ) {N : ℕ} (hN : 1 ≤ N) :
    ∑' n : ℕ, ((n + N : ℕ) : ℝ) ^ (-σ - 1) ≤ (N : ℝ) ^ (-σ) * (1 + 1 / σ) :=
  Real.tsum_le_of_sum_range_le (fun n => by positivity) (sum_tail_rpow_le hσ hN)
lemma summable_tail_rpow {σ : ℝ} (hσ : 0 < σ) (N : ℕ) :
    Summable fun n : ℕ => ((n + N : ℕ) : ℝ) ^ (-σ - 1) := by
  have h := (summable_nat_add_iff N).mpr (Real.summable_nat_rpow.mpr (by linarith : -σ - 1 < -1))
  convert h using 2 with n
lemma sum_Icc_eq_range_succ (f : ℕ → ℂ) (M : ℕ) :
    ∑ n ∈ Finset.Icc 1 M, f n = ∑ n ∈ Finset.range M, f (n + 1) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ]
theorem zeta_partial {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) (M : ℕ) (hM : 1 ≤ M) :
    ∃ E : ℂ, ‖E‖ ≤ ‖s - 1‖ * ‖s‖ * ((M + 1 : ℕ) : ℝ) ^ (-s.re) * (1 + 1 / s.re) ∧
      (s - 1) * riemannZeta s =
        (s - 1) * ∑ n ∈ Finset.Icc 1 M, (n : ℂ) ^ (-s) + ((M : ℂ) + 1) ^ (1 - s) + E := by
  have hsum := (UpEM.En_summable s hs).of_norm
  refine ⟨∑' n : ℕ, UpEM.En (n + M + 1) s, ?_, ?_⟩
  · have hb : ∀ n : ℕ, ‖UpEM.En (n + M + 1) s‖ ≤
        ‖s - 1‖ * ‖s‖ * ((n + (M + 1) : ℕ) : ℝ) ^ (-s.re - 1) := by
      intro n
      have := UpEM.En_bound (n + M + 1) (Nat.succ_pos _) s hs
      convert this using 3
      push_cast; ring_nf
    have hs2 : Summable fun n : ℕ => ‖s - 1‖ * ‖s‖ * ((n + (M + 1) : ℕ) : ℝ) ^ (-s.re - 1) :=
      (summable_tail_rpow hs (M + 1)).mul_left _
    have hnorm : Summable fun n : ℕ => ‖UpEM.En (n + M + 1) s‖ :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hb hs2
    refine (norm_tsum_le_tsum_norm hnorm).trans ?_
    refine (hnorm.tsum_le_tsum hb hs2).trans ?_
    rw [tsum_mul_left, mul_assoc (‖s - 1‖ * ‖s‖)]
    exact mul_le_mul_of_nonneg_left (tsum_tail_rpow_le hs (by omega)) (by positivity)
  · have hZ := UpEM.Z_eq_series hs
    rw [UpEM.Z_eq hs1, UpEM.Sser, ← hsum.sum_add_tsum_nat_add M, UpEM.En_sum_partial] at hZ
    have hIcc : ∑ n ∈ Finset.Icc 1 M, (n : ℂ) ^ (-s) = ∑ n ∈ Finset.range M, ((n : ℂ) + 1) ^ (-s) := by
      rw [sum_Icc_eq_range_succ (fun n : ℕ => (n : ℂ) ^ (-s))]
      push_cast; rfl
    rw [hZ, hIcc]
    ring
lemma block_eq_Ico {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (k : ℕ) (s : ℂ) :
    BVHeight.characterLBlock χ k s =
      ∑ n ∈ Finset.Ico (k * q) (k * q + q), χ (n : ZMod q) * ((n : ℕ) : ℂ) ^ (-s) := by
  unfold BVHeight.characterLBlock
  rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
  apply Finset.sum_nbij' (fun j : ZMod q => j.val) (fun i : ℕ => (i : ZMod q))
  · intro j _; exact Finset.mem_range.mpr (ZMod.val_lt j)
  · intro i _; exact Finset.mem_univ _
  · intro j _; exact ZMod.natCast_zmod_val j
  · intro i hi; exact ZMod.val_cast_of_lt (Finset.mem_range.mp hi)
  · intro j _
    congr 1
    congr 1
    push_cast
    simp
lemma sum_blocks_eq {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (K : ℕ) (s : ℂ) :
    ∑ k ∈ Finset.range K, BVHeight.characterLBlock χ k s =
      ∑ n ∈ Finset.range (K * q), χ (n : ZMod q) * ((n : ℕ) : ℂ) ^ (-s) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, ih, block_eq_Ico, add_mul, one_mul,
      Finset.sum_range_add_sum_Ico _ (by nlinarith : K * q ≤ K * q + q)]
lemma norm_block_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) {k : ℕ}
    (hk : 1 ≤ k) {s : ℂ} (hs : 0 < s.re) :
    ‖BVHeight.characterLBlock χ k s‖ ≤ ‖s‖ * (q : ℝ) ^ (1 - s.re) * (k : ℝ) ^ (-s.re - 1) := by
  rw [BVHeight.characterLBlock_recenter χ hχ]
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hkq : (1 : ℝ) ≤ (k : ℝ) * q := by nlinarith
  have hterm : ∀ j : ZMod q, ‖χ j * (((k * q + j.val : ℕ) : ℂ) ^ (-s) -
      (((k + 1) * q : ℕ) : ℂ) ^ (-s))‖ ≤ ‖s‖ * q * ((k : ℝ) * q) ^ (-s.re - 1) := by
    intro j
    rw [norm_mul]
    have h1 : ‖χ j‖ ≤ 1 := χ.norm_le_one j
    have hjq : (j.val : ℝ) < q := by exact_mod_cast ZMod.val_lt j
    have hj0 : (0 : ℝ) ≤ j.val := Nat.cast_nonneg _
    set x : ℝ := ((k * q + j.val : ℕ) : ℝ) with hxdef
    set y : ℝ := (((k + 1) * q : ℕ) : ℝ) with hydef
    have hxv : x = (k : ℝ) * q + j.val := by rw [hxdef]; push_cast; ring
    have hyv : y = ((k : ℝ) + 1) * q := by rw [hydef]; push_cast; ring
    have hx : 0 < x := by rw [hxv]; linarith
    have hxy : x ≤ y := by rw [hxv, hyv]; nlinarith
    have h2 := norm_cpow_sub_le' hx hxy (w := -s) (by simp; linarith)
    have hcx : (((k * q + j.val : ℕ) : ℂ)) = ((x : ℝ) : ℂ) := by rw [hxdef, Complex.ofReal_natCast]
    have hcy : ((((k + 1) * q : ℕ) : ℂ)) = ((y : ℝ) : ℂ) := by rw [hydef, Complex.ofReal_natCast]
    rw [hcx, hcy, norm_sub_rev]
    rw [norm_neg] at h2
    have h3 : y - x ≤ q := by rw [hxv, hyv]; nlinarith
    have h4 : x ^ ((-s).re - 1) ≤ ((k : ℝ) * q) ^ (-s.re - 1) := by
      simp only [neg_re]
      exact Real.rpow_le_rpow_of_nonpos (by linarith) (by rw [hxv]; linarith) (by linarith)
    have h5 : 0 ≤ x ^ ((-s).re - 1) := by positivity
    have h6 : 0 ≤ y - x := by linarith
    calc ‖χ j‖ * ‖((y : ℝ) : ℂ) ^ (-s) - ((x : ℝ) : ℂ) ^ (-s)‖
        ≤ 1 * (‖s‖ * (y - x) * x ^ ((-s).re - 1)) :=
          mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
      _ ≤ ‖s‖ * q * ((k : ℝ) * q) ^ (-s.re - 1) := by
          rw [one_mul]
          have hs0 := norm_nonneg s
          calc ‖s‖ * (y - x) * x ^ ((-s).re - 1) ≤ ‖s‖ * q * x ^ ((-s).re - 1) := by gcongr
            _ ≤ ‖s‖ * q * ((k : ℝ) * q) ^ (-s.re - 1) := by gcongr
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum fun j _ => hterm j).trans ?_
  rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  rw [Real.mul_rpow (by positivity) (by positivity)]
  have e : (q : ℝ) ^ (-s.re - 1) = (q : ℝ) ^ (1 - s.re) / (q : ℝ) ^ (2 : ℝ) := by
    rw [← Real.rpow_sub (by positivity)]; congr 1; ring
  apply le_of_eq
  rw [e, Real.rpow_two]
  field_simp
theorem L_partial {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (t : ℝ) {s : ℂ}
    (hs : s ∈ ball (2 + I * t : ℂ) (7 / 4 : ℝ)) (hs1 : 1 / 2 ≤ s.re) (hs2 : s.re ≤ 2)
    {M : ℕ} (hM : 2 * q ≤ M) :
    ‖χ.LFunction s - ∑ n ∈ Finset.Icc 1 M, χ (n : ZMod q) * ((n : ℕ) : ℂ) ^ (-s)‖ ≤
      8 * q * (3 * ‖s‖ + 1) * (M : ℝ) ^ (-s.re) := by
  have hq1 : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hσ : 0 < s.re := by linarith
  set K := M / q with hK
  have hK1 : 1 ≤ K := by rw [hK, Nat.le_div_iff_mul_le (by omega)]; omega
  have hKq : K * q ≤ M := Nat.div_mul_le_self M q
  have hKq2 : M ≤ 2 * (K * q) := by
    have := Nat.lt_div_mul_add (a := M) (b := q) (by omega)
    rw [← hK] at this; nlinarith
  have hser := BVHeight.LFunction_eq_characterLBlockSeries t χ hχ hs
  have hsumb : Summable fun k => BVHeight.characterLBlock χ k s :=
    Summable.of_norm_bounded (BVHeight.characterLBlockMajorant_summable t q)
      (fun k => BVHeight.norm_characterLBlock_le t χ hχ k hs)
  rw [hser, BVHeight.characterLBlockSeries, ← hsumb.sum_add_tsum_nat_add K, sum_blocks_eq]
  have hsplit : ∑ n ∈ Finset.Icc 1 M, χ (n : ZMod q) * ((n : ℕ) : ℂ) ^ (-s) =
      ∑ n ∈ Finset.range (K * q), χ (n : ZMod q) * ((n : ℕ) : ℂ) ^ (-s) +
        ∑ n ∈ Finset.Ico (K * q) (M + 1), χ (n : ZMod q) * ((n : ℕ) : ℂ) ^ (-s) := by
    have h0 : ∑ n ∈ Finset.range (M + 1), χ (n : ZMod q) * ((n : ℕ) : ℂ) ^ (-s) =
        ∑ n ∈ Finset.Icc 1 M, χ (n : ZMod q) * ((n : ℕ) : ℂ) ^ (-s) := by
      rw [Finset.sum_range_succ', sum_Icc_eq_range_succ (fun n : ℕ => χ (n : ZMod q) * ((n : ℕ) : ℂ) ^ (-s))]
      have hs0 : s ≠ 0 := by intro h; rw [h] at hσ; simp at hσ
      simp [Complex.zero_cpow (neg_ne_zero.mpr hs0)]
    rw [← h0, Finset.sum_range_add_sum_Ico _ (by omega : K * q ≤ M + 1)]
  rw [hsplit]
  have e : ∑ n ∈ Finset.range (K * q), χ (n : ZMod q) * ((n : ℕ) : ℂ) ^ (-s) +
      ∑' k, BVHeight.characterLBlock χ (k + K) s -
      (∑ n ∈ Finset.range (K * q), χ (n : ZMod q) * ((n : ℕ) : ℂ) ^ (-s) +
        ∑ n ∈ Finset.Ico (K * q) (M + 1), χ (n : ZMod q) * ((n : ℕ) : ℂ) ^ (-s)) =
      ∑' k, BVHeight.characterLBlock χ (k + K) s -
        ∑ n ∈ Finset.Ico (K * q) (M + 1), χ (n : ZMod q) * ((n : ℕ) : ℂ) ^ (-s) := by ring
  rw [e]
  have hKqR : (1 : ℝ) ≤ (K * q : ℕ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hMR : ((K * q : ℕ) : ℝ) ^ (-s.re) ≤ 4 * (M : ℝ) ^ (-s.re) := by
    have h1 : (M : ℝ) / 2 ≤ ((K * q : ℕ) : ℝ) := by
      have : (M : ℝ) ≤ 2 * ((K * q : ℕ) : ℝ) := by exact_mod_cast hKq2
      linarith
    have hM0 : (0 : ℝ) < M := by
      have : (1 : ℝ) ≤ M := by exact_mod_cast (show 1 ≤ M by omega)
      linarith
    calc ((K * q : ℕ) : ℝ) ^ (-s.re) ≤ ((M : ℝ) / 2) ^ (-s.re) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) h1 (by linarith)
      _ = (M : ℝ) ^ (-s.re) * 2 ^ s.re := by
          rw [Real.div_rpow hM0.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
          field_simp
      _ ≤ (M : ℝ) ^ (-s.re) * 4 := by
          gcongr
          calc (2 : ℝ) ^ s.re ≤ 2 ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hs2
            _ = 4 := by norm_num
      _ = 4 * (M : ℝ) ^ (-s.re) := by ring
  have htail : ‖∑' k, BVHeight.characterLBlock χ (k + K) s‖ ≤
      3 * ‖s‖ * q * ((K * q : ℕ) : ℝ) ^ (-s.re) := by
    have hb : ∀ k : ℕ, ‖BVHeight.characterLBlock χ (k + K) s‖ ≤
        ‖s‖ * (q : ℝ) ^ (1 - s.re) * ((k + K : ℕ) : ℝ) ^ (-s.re - 1) := by
      intro k
      have := norm_block_le χ hχ (k := k + K) (by omega) hσ
      push_cast at this ⊢; exact this
    have hs2' : Summable fun k : ℕ => ‖s‖ * (q : ℝ) ^ (1 - s.re) * ((k + K : ℕ) : ℝ) ^ (-s.re - 1) :=
      (summable_tail_rpow hσ K).mul_left _
    have hnorm := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hb hs2'
    refine (norm_tsum_le_tsum_norm hnorm).trans ((hnorm.tsum_le_tsum hb hs2').trans ?_)
    rw [tsum_mul_left]
    have ht := tsum_tail_rpow_le hσ hK1
    have h1 : 1 + 1 / s.re ≤ 3 := by
      have : 1 / s.re ≤ 2 := by rw [div_le_iff₀ hσ]; linarith
      linarith
    have hKqe : ((K * q : ℕ) : ℝ) ^ (-s.re) = (K : ℝ) ^ (-s.re) * (q : ℝ) ^ (-s.re) := by
      push_cast; rw [Real.mul_rpow (by positivity) (by positivity)]
    rw [hKqe]
    have hq1' : (q : ℝ) ^ (1 - s.re) = q * (q : ℝ) ^ (-s.re) := by
      rw [Real.rpow_sub (by positivity), Real.rpow_one, Real.rpow_neg (by positivity)]
      field_simp
    rw [hq1']
    have hK0 : 0 ≤ (K : ℝ) ^ (-s.re) := by positivity
    calc ‖s‖ * (q * (q : ℝ) ^ (-s.re)) * ∑' k : ℕ, ((k + K : ℕ) : ℝ) ^ (-s.re - 1)
        ≤ ‖s‖ * (q * (q : ℝ) ^ (-s.re)) * ((K : ℝ) ^ (-s.re) * (1 + 1 / s.re)) := by gcongr
      _ ≤ ‖s‖ * (q * (q : ℝ) ^ (-s.re)) * ((K : ℝ) ^ (-s.re) * 3) := by gcongr
      _ = 3 * ‖s‖ * q * ((K : ℝ) ^ (-s.re) * (q : ℝ) ^ (-s.re)) := by ring
  have hshort : ‖∑ n ∈ Finset.Ico (K * q) (M + 1), χ (n : ZMod q) * ((n : ℕ) : ℂ) ^ (-s)‖ ≤
      (q + 1) * ((K * q : ℕ) : ℝ) ^ (-s.re) := by
    refine (norm_sum_le _ _).trans ?_
    have hb : ∀ n ∈ Finset.Ico (K * q) (M + 1), ‖χ (n : ZMod q) * ((n : ℕ) : ℂ) ^ (-s)‖ ≤
        ((K * q : ℕ) : ℝ) ^ (-s.re) := by
      intro n hn
      have hn1 := (Finset.mem_Ico.mp hn).1
      have hnpos : (0 : ℝ) < n := by
        have : (1 : ℝ) ≤ (K * q : ℕ) := hKqR
        have : ((K * q : ℕ) : ℝ) ≤ n := by exact_mod_cast hn1
        linarith
      rw [norm_mul, Complex.norm_natCast_cpow_of_pos (by exact_mod_cast hnpos)]
      have h1 := χ.norm_le_one (n : ZMod q)
      have h2 : (n : ℝ) ^ (-s).re ≤ ((K * q : ℕ) : ℝ) ^ (-s.re) := by
        simp only [neg_re]
        exact Real.rpow_le_rpow_of_nonpos (by linarith) (by exact_mod_cast hn1) (by linarith)
      calc ‖χ (n : ZMod q)‖ * (n : ℝ) ^ (-s).re ≤ 1 * ((K * q : ℕ) : ℝ) ^ (-s.re) := by
            gcongr
        _ = _ := one_mul _
    refine (Finset.sum_le_sum hb).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Ico]
    gcongr
    have : M + 1 - K * q ≤ q + 1 := by
      have := Nat.lt_div_mul_add (a := M) (b := q) (by omega)
      rw [← hK] at this; omega
    exact_mod_cast this
  calc ‖∑' k, BVHeight.characterLBlock χ (k + K) s -
        ∑ n ∈ Finset.Ico (K * q) (M + 1), χ (n : ZMod q) * ((n : ℕ) : ℂ) ^ (-s)‖
      ≤ 3 * ‖s‖ * q * ((K * q : ℕ) : ℝ) ^ (-s.re) + (q + 1) * ((K * q : ℕ) : ℝ) ^ (-s.re) :=
        (norm_sub_le _ _).trans (add_le_add htail hshort)
    _ = (3 * ‖s‖ * q + q + 1) * ((K * q : ℕ) : ℝ) ^ (-s.re) := by ring
    _ ≤ (3 * ‖s‖ * q + q + 1) * (4 * (M : ℝ) ^ (-s.re)) := by gcongr
    _ ≤ 8 * q * (3 * ‖s‖ + 1) * (M : ℝ) ^ (-s.re) := by
        have hq : (1 : ℝ) ≤ q := by exact_mod_cast hq1
        have h0 : 0 ≤ (M : ℝ) ^ (-s.re) := by positivity
        have : 3 * ‖s‖ * q + q + 1 ≤ 2 * (q * (3 * ‖s‖ + 1)) := by nlinarith [norm_nonneg s]
        nlinarith [norm_nonneg s]
end Gallagher
end
section
open scoped BigOperators ArithmeticFunction.Moebius
open Complex Real Finset
namespace Gallagher
lemma betaR_mul_eq {R₁ R₂ : ℝ} (h1 : 1 < R₁) (h2 : 1 < R₂) {n : ℕ} (hn : n ≠ 0) :
    betaR R₁ n * betaR R₂ n = ∑ d₁ ∈ Dset R₁, ∑ d₂ ∈ Dset R₂,
      if Nat.lcm d₁ d₂ ∣ n then lam R₁ d₁ * lam R₂ d₂ else 0 := by
  rw [betaR_eq_sum h1 hn, betaR_eq_sum h2 hn, Finset.sum_mul_sum]
  apply Finset.sum_congr rfl; intro d₁ _
  apply Finset.sum_congr rfl; intro d₂ _
  by_cases hd₁ : d₁ ∣ n <;> by_cases hd₂ : d₂ ∣ n
  · rw [if_pos hd₁, if_pos hd₂, if_pos (Nat.lcm_dvd hd₁ hd₂)]
  · rw [if_neg hd₂, mul_zero, if_neg]
    intro h; exact hd₂ ((Nat.dvd_lcm_right d₁ d₂).trans h)
  · rw [if_neg hd₁, zero_mul, if_neg]
    intro h; exact hd₁ ((Nat.dvd_lcm_left d₁ d₂).trans h)
  · rw [if_neg hd₁, zero_mul, if_neg]
    intro h; exact hd₁ ((Nat.dvd_lcm_left d₁ d₂).trans h)
lemma sum_multiples_eq {D Y : ℕ} (hD : 1 ≤ D) (g : ℕ → ℂ) :
    ∑ n ∈ (Icc 1 Y).filter (D ∣ ·), g n = ∑ k ∈ Icc 1 (Y / D), g (D * k) := by
  symm
  apply Finset.sum_nbij' (fun k => D * k) (fun n => n / D)
  · intro k hk
    rw [Finset.mem_Icc] at hk
    rw [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨Nat.mul_pos (by omega) (by omega), ?_⟩, dvd_mul_right D k⟩
    exact (Nat.le_div_iff_mul_le (by omega)).mp hk.2 |>.trans' (by rw [mul_comm])
  · intro n hn
    rw [Finset.mem_filter, Finset.mem_Icc] at hn
    rw [Finset.mem_Icc]
    obtain ⟨⟨h1, h2⟩, ⟨m, rfl⟩⟩ := hn
    rw [Nat.mul_div_cancel_left m (by omega)]
    refine ⟨?_, ?_⟩
    · rcases Nat.eq_zero_or_pos m with h | h
      · subst h; simp at h1
      · exact h
    · rw [Nat.le_div_iff_mul_le (by omega), mul_comm]; exact h2
  · intro k _; exact Nat.mul_div_cancel_left k (by omega)
  · intro n hn
    rw [Finset.mem_filter] at hn
    exact Nat.mul_div_cancel' hn.2
  · intro k _; rfl
lemma sum_beta_char {q : ℕ} (χ : DirichletCharacter ℂ q) {R₁ R₂ : ℝ} (h1 : 1 < R₁) (h2 : 1 < R₂)
    (Y : ℕ) (s : ℂ) :
    ∑ n ∈ Icc 1 Y, ((betaR R₁ n * betaR R₂ n : ℝ) : ℂ) * (χ n * (n : ℂ) ^ (-s)) =
      ∑ d₁ ∈ Dset R₁, ∑ d₂ ∈ Dset R₂, ((lam R₁ d₁ * lam R₂ d₂ : ℝ) : ℂ) *
        (χ (Nat.lcm d₁ d₂) * ((Nat.lcm d₁ d₂ : ℕ) : ℂ) ^ (-s) *
          ∑ k ∈ Icc 1 (Y / Nat.lcm d₁ d₂), χ k * (k : ℂ) ^ (-s)) := by
  have step : ∀ n ∈ Icc 1 Y, ((betaR R₁ n * betaR R₂ n : ℝ) : ℂ) * (χ n * (n : ℂ) ^ (-s)) =
      ∑ d₁ ∈ Dset R₁, ∑ d₂ ∈ Dset R₂, if Nat.lcm d₁ d₂ ∣ n then
        ((lam R₁ d₁ * lam R₂ d₂ : ℝ) : ℂ) * (χ n * (n : ℂ) ^ (-s)) else 0 := by
    intro n hn
    have hn0 : n ≠ 0 := by rw [Finset.mem_Icc] at hn; omega
    rw [betaR_mul_eq h1 h2 hn0]
    push_cast
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl; intro d₁ _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl; intro d₂ _
    split_ifs <;> simp
  rw [Finset.sum_congr rfl step, Finset.sum_comm]
  apply Finset.sum_congr rfl; intro d₁ hd₁
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro d₂ hd₂
  rw [← Finset.sum_filter]
  have hD : 1 ≤ Nat.lcm d₁ d₂ := Nat.one_le_iff_ne_zero.mpr
    (lcm_pos_of_mem hd₁ hd₂ one_pos |> fun h => by rw [Nat.lcm_one_right] at h; exact h.ne')
  rw [sum_multiples_eq hD, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro k _
  push_cast
  rw [map_mul, Complex.natCast_mul_natCast_cpow]
  ring
lemma lcm_le_of_mem {R₁ R₂ : ℝ} (h1 : 1 < R₁) (h2 : 1 < R₂) {d₁ d₂ : ℕ} (hd₁ : d₁ ∈ Dset R₁)
    (hd₂ : d₂ ∈ Dset R₂) : ((Nat.lcm d₁ d₂ : ℕ) : ℝ) ≤ R₁ ^ 2 * R₂ ^ 2 := by
  unfold Dset at hd₁ hd₂
  rw [Finset.mem_Icc] at hd₁ hd₂
  have hl : Nat.lcm d₁ d₂ ≤ d₁ * d₂ := Nat.le_of_dvd (Nat.mul_pos (by omega) (by omega))
    (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _))
  have e1 : (d₁ : ℝ) ≤ R₁ ^ 2 := (Nat.cast_le.mpr hd₁.2).trans (Nat.floor_le (by positivity))
  have e2 : (d₂ : ℝ) ≤ R₂ ^ 2 := (Nat.cast_le.mpr hd₂.2).trans (Nat.floor_le (by positivity))
  calc ((Nat.lcm d₁ d₂ : ℕ) : ℝ) ≤ ((d₁ * d₂ : ℕ) : ℝ) := by exact_mod_cast hl
    _ = (d₁ : ℝ) * d₂ := by push_cast; ring
    _ ≤ R₁ ^ 2 * R₂ ^ 2 := mul_le_mul e1 e2 (Nat.cast_nonneg _) (by positivity)
lemma mul_div_ge_half {D Y : ℕ} (hD : 1 ≤ D) (hY : 4 * D ≤ Y) :
    (Y : ℝ) / 2 ≤ ((D * (Y / D) : ℕ) : ℝ) := by
  have h := Nat.lt_div_mul_add (a := Y) (b := D) (by omega)
  have : Y ≤ 2 * (D * (Y / D)) := by nlinarith [Nat.div_mul_le_self Y D]
  have h' : (Y : ℝ) ≤ 2 * ((D * (Y / D) : ℕ) : ℝ) := by exact_mod_cast this
  linarith
lemma rpow_neg_le_of_half {x Y σ : ℝ} (hY : 0 < Y) (hx : Y / 2 ≤ x) (hσ0 : 0 ≤ σ) (hσ : σ ≤ 2) :
    x ^ (-σ) ≤ 4 * Y ^ (-σ) := by
  calc x ^ (-σ) ≤ (Y / 2) ^ (-σ) := Real.rpow_le_rpow_of_nonpos (by positivity) hx (by linarith)
    _ = Y ^ (-σ) * 2 ^ σ := by
        rw [Real.div_rpow hY.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
        field_simp
    _ ≤ Y ^ (-σ) * 4 := by
        gcongr
        calc (2 : ℝ) ^ σ ≤ 2 ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hσ
          _ = 4 := by norm_num
    _ = 4 * Y ^ (-σ) := by ring
lemma detector_term {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) {s : ℂ}
    (hL : χ.LFunction s = 0) (hs1 : 1 / 2 ≤ s.re) (hs2 : s.re ≤ 2) {D Y : ℕ} (hD : 1 ≤ D)
    (hY : 4 * q * D ≤ Y) :
    ‖χ D * ((D : ℕ) : ℂ) ^ (-s) * ∑ k ∈ Icc 1 (Y / D), χ k * (k : ℂ) ^ (-s)‖ ≤
      32 * q * (3 * ‖s‖ + 1) * (Y : ℝ) ^ (-s.re) := by
  have hq1 : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hM : 2 * q ≤ Y / D := by
    rw [Nat.le_div_iff_mul_le (by omega)]; nlinarith
  have hball : s ∈ Metric.ball (2 + I * s.im : ℂ) (7 / 4 : ℝ) := by
    rw [Metric.mem_ball, dist_eq_norm]
    have : s - (2 + I * s.im) = ((s.re - 2 : ℝ) : ℂ) := by
      apply Complex.ext <;> simp
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
    linarith
  have hp := L_partial χ hχ s.im hball hs1 hs2 hM
  rw [hL, zero_sub, norm_neg] at hp
  have hYpos : (0 : ℝ) < Y := by
    have : 1 ≤ Y := by nlinarith
    exact_mod_cast this
  have hDY := mul_div_ge_half hD (by nlinarith : 4 * D ≤ Y)
  rw [norm_mul, norm_mul]
  have h1 : ‖χ (D : ZMod q)‖ ≤ 1 := χ.norm_le_one _
  have h2 : ‖((D : ℕ) : ℂ) ^ (-s)‖ = (D : ℝ) ^ (-s.re) := by
    rw [Complex.norm_natCast_cpow_of_pos (by omega)]; simp
  rw [h2]
  have hMpos : (0 : ℝ) < (Y / D : ℕ) := by
    have : 1 ≤ Y / D := by omega
    exact_mod_cast this
  have h3 : (D : ℝ) ^ (-s.re) * ((Y / D : ℕ) : ℝ) ^ (-s.re) ≤ 4 * (Y : ℝ) ^ (-s.re) := by
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    have : ((D : ℝ) * ((Y / D : ℕ) : ℝ)) = ((D * (Y / D) : ℕ) : ℝ) := by push_cast; ring
    rw [this]
    exact rpow_neg_le_of_half hYpos hDY (by linarith) hs2
  have hc : 0 ≤ 8 * q * (3 * ‖s‖ + 1) := by positivity
  calc ‖χ (D : ZMod q)‖ * (D : ℝ) ^ (-s.re) * ‖∑ k ∈ Icc 1 (Y / D), χ k * (k : ℂ) ^ (-s)‖
      ≤ 1 * (D : ℝ) ^ (-s.re) * (8 * q * (3 * ‖s‖ + 1) * ((Y / D : ℕ) : ℝ) ^ (-s.re)) := by
        gcongr
    _ = 8 * q * (3 * ‖s‖ + 1) * ((D : ℝ) ^ (-s.re) * ((Y / D : ℕ) : ℝ) ^ (-s.re)) := by ring
    _ ≤ 8 * q * (3 * ‖s‖ + 1) * (4 * (Y : ℝ) ^ (-s.re)) := by gcongr
    _ = 32 * q * (3 * ‖s‖ + 1) * (Y : ℝ) ^ (-s.re) := by ring
lemma cpow_mul_div_eq {D Y : ℕ} (hD : 1 ≤ D) (hY : 1 ≤ Y) (s : ℂ) :
    ((D : ℕ) : ℂ) ^ (-s) * (((Y : ℝ) / D : ℝ) : ℂ) ^ (1 - s) = (Y : ℂ) ^ (1 - s) / D := by
  have hD0 : (0 : ℝ) < D := by exact_mod_cast hD
  have hY0 : (0 : ℝ) < Y := by exact_mod_cast hY
  have hq : (0 : ℝ) < (Y : ℝ) / D := by positivity
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (show D ≠ 0 by omega)),
    Complex.cpow_def_of_ne_zero (by exact_mod_cast hq.ne'),
    Complex.cpow_def_of_ne_zero (by exact_mod_cast (show Y ≠ 0 by omega))]
  rw [← Complex.ofReal_log hq.le, Real.log_div hY0.ne' hD0.ne', ← natCast_log, ← natCast_log]
  rw [← Complex.exp_add]
  have hDexp : (D : ℂ) = Complex.exp (Real.log D) := by
    rw [← Complex.ofReal_exp, Real.exp_log hD0]; push_cast; rfl
  rw [hDexp, ← Complex.exp_sub]
  congr 1
  push_cast
  ring
lemma detector_term_zeta {s : ℂ} (hζ : riemannZeta s = 0) (hs1 : s ≠ 1) (hσ1 : 1 / 2 ≤ s.re)
    (hσ2 : s.re ≤ 2) {D Y : ℕ} (hD : 1 ≤ D) (hY : 4 * D ≤ Y) :
    ∃ err : ℂ, ‖err‖ ≤ (1 + 3 * ‖s‖) * (4 * (Y : ℝ) ^ (-s.re)) ∧
      ((D : ℕ) : ℂ) ^ (-s) * ∑ k ∈ Icc 1 (Y / D), (k : ℂ) ^ (-s) =
        -((Y : ℂ) ^ (1 - s) / D) / (s - 1) + err := by
  have hσ0 : 0 < s.re := by linarith
  have hM1 : 1 ≤ Y / D := by rw [Nat.le_div_iff_mul_le (by omega)]; omega
  have hY1 : 1 ≤ Y := by omega
  obtain ⟨E, hE, hEq⟩ := zeta_partial hσ0 hs1 (Y / D) hM1
  rw [hζ, mul_zero] at hEq
  have hs1' : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  have hsum : ∑ k ∈ Icc 1 (Y / D), (k : ℂ) ^ (-s) =
      -((((Y / D : ℕ) : ℂ) + 1) ^ (1 - s) + E) / (s - 1) := by
    rw [eq_div_iff hs1']
    linear_combination -hEq
  set x : ℝ := (Y : ℝ) / D
  set y : ℝ := ((Y / D : ℕ) : ℝ) + 1
  have hD0 : (0 : ℝ) < D := by exact_mod_cast hD
  have hx0 : 0 < x := by positivity
  have hxy : x ≤ y := by
    have := Nat.lt_div_mul_add (a := Y) (b := D) (by omega)
    have h' : (Y : ℝ) < ((Y / D : ℕ) : ℝ) * D + D := by exact_mod_cast this
    simp only [x, y]
    rw [div_le_iff₀ hD0]; linarith
  have hyx : y - x ≤ 1 := by
    have : ((Y / D : ℕ) : ℝ) ≤ (Y : ℝ) / D := Nat.cast_div_le
    simp only [x, y]; linarith
  have hmv := norm_cpow_sub_le' hx0 hxy (w := 1 - s) (by simp; linarith)
  have hyC : (((Y / D : ℕ) : ℂ) + 1) = ((y : ℝ) : ℂ) := by simp only [y]; push_cast; rfl
  refine ⟨-((((D : ℕ) : ℂ) ^ (-s) * (((y : ℝ) : ℂ) ^ (1 - s) - ((x : ℝ) : ℂ) ^ (1 - s)) +
      ((D : ℕ) : ℂ) ^ (-s) * E) / (s - 1)), ?_, ?_⟩
  · rw [norm_neg, norm_div]
    have hDn : ‖((D : ℕ) : ℂ) ^ (-s)‖ = (D : ℝ) ^ (-s.re) := by
      rw [Complex.norm_natCast_cpow_of_pos (by omega)]; simp
    have hnorm_s1 : 0 < ‖s - 1‖ := norm_pos_iff.mpr hs1'
    rw [div_le_iff₀ hnorm_s1]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, hDn]
    have hw : ‖(1 : ℂ) - s‖ = ‖s - 1‖ := norm_sub_rev _ _
    have hre : (1 - s).re - 1 = -s.re := by simp
    rw [hw, hre] at hmv
    have hYpos : (0 : ℝ) < Y := by exact_mod_cast hY1
    have hDx : (D : ℝ) ^ (-s.re) * x ^ (-s.re) = (Y : ℝ) ^ (-s.re) := by
      rw [← Real.mul_rpow hD0.le hx0.le]; congr 1; simp only [x]; field_simp
    have hDy : (D : ℝ) ^ (-s.re) * y ^ (-s.re) ≤ (Y : ℝ) ^ (-s.re) := by
      rw [← hDx]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact Real.rpow_le_rpow_of_nonpos hx0 hxy (by linarith)
    have hE' : ‖E‖ ≤ ‖s - 1‖ * ‖s‖ * y ^ (-s.re) * 3 := by
      have h13 : 1 + 1 / s.re ≤ 3 := by
        have : 1 / s.re ≤ 2 := by rw [div_le_iff₀ hσ0]; linarith
        linarith
      have hyy : (((Y / D + 1 : ℕ)) : ℝ) = y := by simp only [y]; push_cast; ring
      rw [hyy] at hE
      calc ‖E‖ ≤ ‖s - 1‖ * ‖s‖ * y ^ (-s.re) * (1 + 1 / s.re) := hE
        _ ≤ ‖s - 1‖ * ‖s‖ * y ^ (-s.re) * 3 := by gcongr
    have hYn : 0 ≤ (Y : ℝ) ^ (-s.re) := by positivity
    have hDp : 0 ≤ (D : ℝ) ^ (-s.re) := by positivity
    have t1 : (D : ℝ) ^ (-s.re) * ‖((y : ℝ) : ℂ) ^ (1 - s) - ((x : ℝ) : ℂ) ^ (1 - s)‖ ≤
        ‖s - 1‖ * (Y : ℝ) ^ (-s.re) := by
      calc (D : ℝ) ^ (-s.re) * ‖((y : ℝ) : ℂ) ^ (1 - s) - ((x : ℝ) : ℂ) ^ (1 - s)‖
          ≤ (D : ℝ) ^ (-s.re) * (‖s - 1‖ * (y - x) * x ^ (-s.re)) := by gcongr
        _ ≤ (D : ℝ) ^ (-s.re) * (‖s - 1‖ * 1 * x ^ (-s.re)) := by gcongr
        _ = ‖s - 1‖ * ((D : ℝ) ^ (-s.re) * x ^ (-s.re)) := by ring
        _ = ‖s - 1‖ * (Y : ℝ) ^ (-s.re) := by rw [hDx]
    have t2 : (D : ℝ) ^ (-s.re) * ‖E‖ ≤ ‖s - 1‖ * (3 * ‖s‖) * (Y : ℝ) ^ (-s.re) := by
      calc (D : ℝ) ^ (-s.re) * ‖E‖ ≤ (D : ℝ) ^ (-s.re) * (‖s - 1‖ * ‖s‖ * y ^ (-s.re) * 3) := by
            gcongr
        _ = ‖s - 1‖ * (3 * ‖s‖) * ((D : ℝ) ^ (-s.re) * y ^ (-s.re)) := by ring
        _ ≤ ‖s - 1‖ * (3 * ‖s‖) * (Y : ℝ) ^ (-s.re) := by gcongr
    have h4 : (1 + 3 * ‖s‖) * (Y : ℝ) ^ (-s.re) ≤ (1 + 3 * ‖s‖) * (4 * (Y : ℝ) ^ (-s.re)) := by
      have : 0 ≤ 1 + 3 * ‖s‖ := by positivity
      nlinarith
    nlinarith [norm_nonneg s]
  · rw [hsum, hyC]
    have hmain := cpow_mul_div_eq hD hY1 s
    have hxC : ((x : ℝ) : ℂ) = (((Y : ℝ) / D : ℝ) : ℂ) := rfl
    rw [← hxC] at hmain
    linear_combination (-1 / (s - 1)) * hmain
lemma char_modOne (χ : DirichletCharacter ℂ 1) (n : ℕ) : χ (n : ZMod 1) = 1 := by
  rw [Subsingleton.elim (n : ZMod 1) 1, map_one]
theorem detector {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) {ρ : ℂ}
    (hρ0 : Lfun χ ρ = 0) (hρ1 : ρ ≠ 1) (hσ1 : 1 / 2 ≤ ρ.re) (hσ2 : ρ.re ≤ 2) {R₁ R₂ : ℝ}
    (h1 : 1 < R₁) (h2 : 1 < R₂) {Y : ℕ} (hY : 4 * q * (R₁ ^ 2 * R₂ ^ 2) ≤ Y) :
    ‖∑ n ∈ Icc 1 Y, ((betaR R₁ n * betaR R₂ n : ℝ) : ℂ) * (χ n * (n : ℂ) ^ (-ρ))‖ ≤
      (if q = 1 then (Y : ℝ) ^ (1 - ρ.re) * |Sbil R₁ R₂| / ‖ρ - 1‖ else 0) +
        R₁ ^ 2 * R₂ ^ 2 * (32 * q * (3 * ‖ρ‖ + 1)) * (Y : ℝ) ^ (-ρ.re) := by
  rw [sum_beta_char χ h1 h2 Y ρ]
  have hq1 : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hcard : ((Dset R₁).card : ℝ) * (Dset R₂).card ≤ R₁ ^ 2 * R₂ ^ 2 :=
    mul_le_mul (card_Dset_le h1.le) (card_Dset_le h2.le) (Nat.cast_nonneg _) (by positivity)
  have hDY : ∀ d₁ ∈ Dset R₁, ∀ d₂ ∈ Dset R₂, 4 * q * Nat.lcm d₁ d₂ ≤ Y := by
    intro d₁ hd₁ d₂ hd₂
    have h := lcm_le_of_mem h1 h2 hd₁ hd₂
    have hq : (0 : ℝ) ≤ 4 * q := by positivity
    have : ((4 * q * Nat.lcm d₁ d₂ : ℕ) : ℝ) ≤ Y := by
      push_cast
      calc 4 * (q : ℝ) * (Nat.lcm d₁ d₂ : ℕ) ≤ 4 * q * (R₁ ^ 2 * R₂ ^ 2) :=
            mul_le_mul_of_nonneg_left h hq
        _ ≤ Y := hY
    exact_mod_cast this
  have hD1 : ∀ d₁ ∈ Dset R₁, ∀ d₂ ∈ Dset R₂, 1 ≤ Nat.lcm d₁ d₂ := by
    intro d₁ hd₁ d₂ hd₂
    have := lcm_pos_of_mem hd₁ hd₂ one_pos
    rw [Nat.lcm_one_right] at this; exact this
  have hYn : 0 ≤ (Y : ℝ) ^ (-ρ.re) := by positivity
  by_cases hq : q = 1
  · subst hq
    rw [if_pos rfl]
    have hζ : riemannZeta ρ = 0 := by
      rw [Lfun_eq, DirichletCharacter.LFunction_modOne_eq] at hρ0; exact hρ0
    have hz : ∀ D : ℕ, 1 ≤ D → 4 * D ≤ Y → ∃ err : ℂ, ‖err‖ ≤ (1 + 3 * ‖ρ‖) * (4 * (Y : ℝ) ^ (-ρ.re)) ∧
        ((D : ℕ) : ℂ) ^ (-ρ) * ∑ k ∈ Icc 1 (Y / D), (k : ℂ) ^ (-ρ) =
          -((Y : ℂ) ^ (1 - ρ) / D) / (ρ - 1) + err :=
      fun D hD hDY => detector_term_zeta hζ hρ1 hσ1 hσ2 hD hDY
    choose! errf herr using hz
    have hterm : ∀ d₁ ∈ Dset R₁, ∀ d₂ ∈ Dset R₂,
        ((lam R₁ d₁ * lam R₂ d₂ : ℝ) : ℂ) * (χ (Nat.lcm d₁ d₂) *
          ((Nat.lcm d₁ d₂ : ℕ) : ℂ) ^ (-ρ) * ∑ k ∈ Icc 1 (Y / Nat.lcm d₁ d₂), χ k * (k : ℂ) ^ (-ρ)) =
        -((Y : ℂ) ^ (1 - ρ) / (ρ - 1)) * ((lam R₁ d₁ * lam R₂ d₂ / (Nat.lcm d₁ d₂ : ℝ) : ℝ) : ℂ) +
          ((lam R₁ d₁ * lam R₂ d₂ : ℝ) : ℂ) * errf (Nat.lcm d₁ d₂) := by
      intro d₁ hd₁ d₂ hd₂
      have hD := hD1 d₁ hd₁ d₂ hd₂
      have h4 : 4 * Nat.lcm d₁ d₂ ≤ Y := by have := hDY d₁ hd₁ d₂ hd₂; simpa using this
      simp only [char_modOne, one_mul]
      rw [(herr _ hD h4).2]
      have hDC : ((Nat.lcm d₁ d₂ : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (show Nat.lcm d₁ d₂ ≠ 0 by omega)
      have hs1' : ρ - 1 ≠ 0 := sub_ne_zero.mpr hρ1
      push_cast
      field_simp
    rw [Finset.sum_congr rfl (fun d₁ hd₁ => Finset.sum_congr rfl (hterm d₁ hd₁))]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    have hS : ∑ d₁ ∈ Dset R₁, ∑ d₂ ∈ Dset R₂,
        ((lam R₁ d₁ * lam R₂ d₂ / (Nat.lcm d₁ d₂ : ℝ) : ℝ) : ℂ) = ((Sbil R₁ R₂ : ℝ) : ℂ) := by
      unfold Sbil; push_cast; rfl
    rw [hS]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul, norm_neg, norm_div, Complex.norm_real, Real.norm_eq_abs]
      have hY1 : (0 : ℝ) < Y := by
        have : (1 : ℝ) ≤ 4 * 1 * (R₁ ^ 2 * R₂ ^ 2) := by
          have : 1 ≤ R₁ ^ 2 * R₂ ^ 2 := one_le_mul_of_one_le_of_one_le (by nlinarith) (by nlinarith)
          linarith
        push_cast at hY; linarith
      rw [Complex.norm_natCast_cpow_of_pos (by exact_mod_cast hY1)]
      have : (1 - ρ).re = 1 - ρ.re := by simp
      rw [this]
      apply le_of_eq; ring
    · refine (norm_sum_le _ _).trans ?_
      have hb : ∀ d₁ ∈ Dset R₁, ‖∑ d₂ ∈ Dset R₂, ((lam R₁ d₁ * lam R₂ d₂ : ℝ) : ℂ) * errf (Nat.lcm d₁ d₂)‖ ≤
          (Dset R₂).card * ((1 + 3 * ‖ρ‖) * (4 * (Y : ℝ) ^ (-ρ.re))) := by
        intro d₁ hd₁
        refine (norm_sum_le _ _).trans ?_
        have : ∀ d₂ ∈ Dset R₂, ‖((lam R₁ d₁ * lam R₂ d₂ : ℝ) : ℂ) * errf (Nat.lcm d₁ d₂)‖ ≤
            (1 + 3 * ‖ρ‖) * (4 * (Y : ℝ) ^ (-ρ.re)) := by
          intro d₂ hd₂
          have hD := hD1 d₁ hd₁ d₂ hd₂
          have h4 : 4 * Nat.lcm d₁ d₂ ≤ Y := by have := hDY d₁ hd₁ d₂ hd₂; simpa using this
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
          have a1 := abs_lam_le R₁ d₁
          have a2 := abs_lam_le R₂ d₂
          calc |lam R₁ d₁| * |lam R₂ d₂| * ‖errf (Nat.lcm d₁ d₂)‖ ≤ 1 * 1 * ((1 + 3 * ‖ρ‖) * (4 * (Y : ℝ) ^ (-ρ.re))) := by
                gcongr
                exact (herr _ hD h4).1
            _ = _ := by ring
        refine (Finset.sum_le_sum this).trans ?_
        rw [Finset.sum_const, nsmul_eq_mul]
      refine (Finset.sum_le_sum hb).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      push_cast
      have hρn := norm_nonneg ρ
      calc ((Dset R₁).card : ℝ) * ((Dset R₂).card * ((1 + 3 * ‖ρ‖) * (4 * (Y : ℝ) ^ (-ρ.re))))
          = (((Dset R₁).card : ℝ) * (Dset R₂).card) * ((1 + 3 * ‖ρ‖) * 4) * (Y : ℝ) ^ (-ρ.re) := by ring
        _ ≤ (R₁ ^ 2 * R₂ ^ 2) * (32 * 1 * (3 * ‖ρ‖ + 1)) * (Y : ℝ) ^ (-ρ.re) := by
            have hc1 : (1 + 3 * ‖ρ‖) * 4 ≤ 32 * 1 * (3 * ‖ρ‖ + 1) := by nlinarith
            have hc0 : 0 ≤ (1 + 3 * ‖ρ‖) * 4 := by positivity
            have hcc : (0 : ℝ) ≤ ((Dset R₁).card : ℝ) * (Dset R₂).card := by positivity
            apply mul_le_mul_of_nonneg_right _ hYn
            exact mul_le_mul hcard hc1 hc0 (by positivity)
  · rw [if_neg hq, zero_add]
    have hq2 : 2 ≤ q := by omega
    have hχ1 := ne_one_of_primitive hq2 χ hχ
    have hL : χ.LFunction ρ = 0 := by rw [Lfun_eq] at hρ0; exact hρ0
    refine (norm_sum_le _ _).trans ?_
    have hb : ∀ d₁ ∈ Dset R₁, ‖∑ d₂ ∈ Dset R₂, ((lam R₁ d₁ * lam R₂ d₂ : ℝ) : ℂ) *
        (χ (Nat.lcm d₁ d₂) * ((Nat.lcm d₁ d₂ : ℕ) : ℂ) ^ (-ρ) *
          ∑ k ∈ Icc 1 (Y / Nat.lcm d₁ d₂), χ k * (k : ℂ) ^ (-ρ))‖ ≤
        (Dset R₂).card * (32 * q * (3 * ‖ρ‖ + 1) * (Y : ℝ) ^ (-ρ.re)) := by
      intro d₁ hd₁
      refine (norm_sum_le _ _).trans ?_
      have : ∀ d₂ ∈ Dset R₂, ‖((lam R₁ d₁ * lam R₂ d₂ : ℝ) : ℂ) *
          (χ (Nat.lcm d₁ d₂) * ((Nat.lcm d₁ d₂ : ℕ) : ℂ) ^ (-ρ) *
            ∑ k ∈ Icc 1 (Y / Nat.lcm d₁ d₂), χ k * (k : ℂ) ^ (-ρ))‖ ≤
          32 * q * (3 * ‖ρ‖ + 1) * (Y : ℝ) ^ (-ρ.re) := by
        intro d₂ hd₂
        have h := detector_term χ hχ1 hL hσ1 hσ2 (hD1 d₁ hd₁ d₂ hd₂) (hDY d₁ hd₁ d₂ hd₂)
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
        have a1 := abs_lam_le R₁ d₁
        have a2 := abs_lam_le R₂ d₂
        calc |lam R₁ d₁| * |lam R₂ d₂| * _ ≤ 1 * 1 * (32 * q * (3 * ‖ρ‖ + 1) * (Y : ℝ) ^ (-ρ.re)) := by
              gcongr
          _ = _ := by ring
      refine (Finset.sum_le_sum this).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
    refine (Finset.sum_le_sum hb).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have hc : 0 ≤ 32 * q * (3 * ‖ρ‖ + 1) * (Y : ℝ) ^ (-ρ.re) := by positivity
    calc ((Dset R₁).card : ℝ) * ((Dset R₂).card * (32 * q * (3 * ‖ρ‖ + 1) * (Y : ℝ) ^ (-ρ.re)))
        = (((Dset R₁).card : ℝ) * (Dset R₂).card) * (32 * q * (3 * ‖ρ‖ + 1) * (Y : ℝ) ^ (-ρ.re)) := by ring
      _ ≤ (R₁ ^ 2 * R₂ ^ 2) * (32 * q * (3 * ‖ρ‖ + 1) * (Y : ℝ) ^ (-ρ.re)) := by gcongr
      _ = _ := by ring
lemma sum_Icc_split {q : ℕ} (χ : DirichletCharacter ℂ q) {R₁ R₂ : ℝ} (h1 : 1 < R₁) (h2 : 1 < R₂)
    {Y : ℕ} (hY : ⌊R₂⌋₊ ≤ Y) (s : ℂ) :
    ∑ n ∈ Icc 1 Y, ((betaR R₁ n * betaR R₂ n : ℝ) : ℂ) * (χ n * (n : ℂ) ^ (-s)) =
      1 + ∑ n ∈ Ioc ⌊R₂⌋₊ Y, ((betaR R₁ n * betaR R₂ n : ℝ) : ℂ) * (χ n * (n : ℂ) ^ (-s)) := by
  have hIcc : Icc 1 Y = Ioc 0 Y := by ext n; simp; omega
  rw [hIcc, ← Finset.sum_Ioc_consecutive _ (Nat.zero_le _) hY]
  congr 1
  have hR2 : 1 ≤ ⌊R₂⌋₊ := Nat.le_floor (by push_cast; linarith)
  rw [Finset.sum_eq_single 1]
  · rw [betaR_one h1, betaR_one h2]; simp
  · intro n hn hn1
    rw [Finset.mem_Ioc] at hn
    have hnR : (n : ℝ) ≤ R₂ := (Nat.cast_le.mpr hn.2).trans (Nat.floor_le (by linarith))
    rw [betaR_eq_zero h2 (by omega) hnR]
    simp
  · intro h; exfalso; apply h; rw [Finset.mem_Ioc]; omega
end Gallagher
end
section
open scoped BigOperators Interval
open Complex Real Set Filter Topology
namespace Gallagher
lemma fcut_eq_zero' {u : ℝ} (h : 2 ≤ |u|) : fcut u = 0 := by
  unfold fcut
  apply ContDiffBump.zero_of_le_dist
  rw [Real.dist_eq, sub_zero]
  exact h
lemma differentiable_fcut : Differentiable ℝ fcut := contDiff_fcut.differentiable (by norm_num)
lemma contDiff_deriv_fcut : ContDiff ℝ 4 (deriv fcut) := by
  have := contDiff_fcut.iterate_deriv' 4 1
  simpa using this
lemma differentiable_deriv_fcut : Differentiable ℝ (deriv fcut) :=
  contDiff_deriv_fcut.differentiable (by norm_num)
lemma continuous_deriv2_fcut : Continuous (deriv (deriv fcut)) :=
  contDiff_deriv_fcut.continuous_deriv (by norm_num)
lemma deriv_fcut_eq_zero {y : ℝ} (hy : 2 < |y|) : deriv fcut y = 0 := by
  have hev : fcut =ᶠ[𝓝 y] fun _ => 0 := by
    have : {u : ℝ | 2 < |u|} ∈ 𝓝 y := (isOpen_lt continuous_const continuous_abs).mem_nhds hy
    filter_upwards [this] with u hu
    exact fcut_eq_zero' (le_of_lt hu)
  rw [hev.deriv_eq]; simp
lemma fcut_deriv_bounds : ∃ K : ℝ, 0 ≤ K ∧ ∀ y, |deriv fcut y| ≤ K ∧ |deriv (deriv fcut) y| ≤ K := by
  have h1 : HasCompactSupport (deriv fcut) := hasCompactSupport_fcut.deriv
  have h2 : HasCompactSupport (deriv (deriv fcut)) := h1.deriv
  obtain ⟨C1, hC1⟩ := (contDiff_fcut.continuous_deriv (by norm_num)).bounded_above_of_compact_support h1
  obtain ⟨C2, hC2⟩ := continuous_deriv2_fcut.bounded_above_of_compact_support h2
  refine ⟨max (max C1 C2) 0, le_max_right _ _, fun y => ⟨?_, ?_⟩⟩
  · have := hC1 y; rw [Real.norm_eq_abs] at this
    exact this.trans ((le_max_left _ _).trans (le_max_left _ _))
  · have := hC2 y; rw [Real.norm_eq_abs] at this
    exact this.trans ((le_max_right _ _).trans (le_max_left _ _))
noncomputable def Gw (c r : ℝ) (w : ℂ) (u : ℝ) : ℂ :=
  (u : ℂ) ^ (w - 1) * ((fcut ((Real.log u - c) / r) : ℝ) : ℂ)
noncomputable def Gw' (c r : ℝ) (w : ℂ) (u : ℝ) : ℂ :=
  (w - 1) * (u : ℂ) ^ (w - 1 - 1) * ((fcut ((Real.log u - c) / r) : ℝ) : ℂ) +
    (u : ℂ) ^ (w - 1) * (((deriv fcut ((Real.log u - c) / r) / r / u : ℝ)) : ℂ)
lemma hasDerivAt_fcut_log {c r u : ℝ} (hu : 0 < u) :
    HasDerivAt (fun u : ℝ => fcut ((Real.log u - c) / r))
      (deriv fcut ((Real.log u - c) / r) / r / u) u := by
  have h1 : HasDerivAt (fun u : ℝ => (Real.log u - c) / r) (1 / u / r) u := by
    have := ((Real.hasDerivAt_log hu.ne').sub_const c).div_const r
    simpa [one_div] using this
  have h2 := (differentiable_fcut ((Real.log u - c) / r)).hasDerivAt.comp u h1
  exact h2.congr_deriv (by ring)
lemma hasDerivAt_Gw {c r : ℝ} {w : ℂ} (hw : w ≠ 1) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (Gw c r w) (Gw' c r w u) u := by
  have h1 := hasDerivAt_ofReal_cpow_const (x := u) hu.ne' (r := w - 1) (sub_ne_zero.mpr hw)
  have h2 := (hasDerivAt_fcut_log (c := c) (r := r) hu).ofReal_comp
  unfold Gw Gw'
  exact h1.mul h2
lemma Gw_eq_zero_of_le {c r : ℝ} (hr : 0 < r) {w : ℂ} (hw : w ≠ 1) {u : ℝ} (hu0 : 0 ≤ u)
    (hu : u ≤ Real.exp (c - 2 * r)) : Gw c r w u = 0 := by
  unfold Gw
  rcases eq_or_lt_of_le hu0 with h | h
  · subst h
    rw [Complex.ofReal_zero, Complex.zero_cpow (sub_ne_zero.mpr hw), zero_mul]
  · have hl : Real.log u ≤ c - 2 * r := by
      rw [← Real.exp_le_exp, Real.exp_log h]; exact hu
    have : 2 ≤ |(Real.log u - c) / r| := by
      rw [abs_div, abs_of_pos hr, le_div_iff₀ hr, abs_of_nonpos (by linarith)]; linarith
    rw [fcut_eq_zero' this]; simp
lemma Gw_eq_zero_of_ge {c r : ℝ} (hr : 0 < r) {w : ℂ} {u : ℝ}
    (hu : Real.exp (c + 2 * r) ≤ u) : Gw c r w u = 0 := by
  unfold Gw
  have h : 0 < u := lt_of_lt_of_le (Real.exp_pos _) hu
  have hl : c + 2 * r ≤ Real.log u := by
    rw [← Real.exp_le_exp, Real.exp_log h]; exact hu
  have : 2 ≤ |(Real.log u - c) / r| := by
    rw [abs_div, abs_of_pos hr, le_div_iff₀ hr, abs_of_nonneg (by linarith)]; linarith
  rw [fcut_eq_zero' this]; simp
lemma norm_Gw'_le {c r K : ℝ} (hr : 0 < r) (hK : ∀ y, |deriv fcut y| ≤ K) {w : ℂ} (hw0 : 0 ≤ w.re)
    {u : ℝ} (hu : 0 < u) (hu1 : u ≤ Real.exp (c + 2 * r)) :
    ‖Gw' c r w u‖ ≤ (‖w - 1‖ + K / r) * Real.exp (c + 2 * r) ^ w.re * (u ^ 2)⁻¹ := by
  unfold Gw'
  have hf0 := fcut_nonneg ((Real.log u - c) / r)
  have hf1 := fcut_le_one ((Real.log u - c) / r)
  have hd := hK ((Real.log u - c) / r)
  have hK0 : 0 ≤ K := le_trans (abs_nonneg _) (hK 0)
  have hpow : u ^ w.re ≤ Real.exp (c + 2 * r) ^ w.re := Real.rpow_le_rpow hu.le hu1 hw0
  have e1 : ‖(u : ℂ) ^ (w - 1 - 1)‖ = u ^ w.re * (u ^ 2)⁻¹ := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hu]
    have : (w - 1 - 1).re = w.re - 2 := by simp; ring
    rw [this, Real.rpow_sub hu, Real.rpow_two]; field_simp
  have e2 : ‖(u : ℂ) ^ (w - 1)‖ = u ^ w.re * u⁻¹ := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hu]
    have : (w - 1).re = w.re - 1 := by simp
    rw [this, Real.rpow_sub hu, Real.rpow_one]; field_simp
  have hu2 : 0 < (u ^ 2)⁻¹ := by positivity
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, norm_mul, e1, e2, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hf0]
  have h3 : |deriv fcut ((Real.log u - c) / r) / r / u| ≤ K / r * u⁻¹ := by
    rw [abs_div, abs_div, abs_of_pos hr, abs_of_pos hu, div_div]
    rw [div_le_iff₀ (by positivity)]
    calc |deriv fcut ((Real.log u - c) / r)| ≤ K := hd
      _ = K / r * u⁻¹ * (r * u) := by field_simp
  have hpw : 0 ≤ u ^ w.re := by positivity
  calc ‖w - 1‖ * (u ^ w.re * (u ^ 2)⁻¹) * fcut ((Real.log u - c) / r) +
        u ^ w.re * u⁻¹ * |deriv fcut ((Real.log u - c) / r) / r / u|
      ≤ ‖w - 1‖ * (u ^ w.re * (u ^ 2)⁻¹) * 1 + u ^ w.re * u⁻¹ * (K / r * u⁻¹) := by
        gcongr
    _ = (‖w - 1‖ + K / r) * u ^ w.re * (u ^ 2)⁻¹ := by field_simp
    _ ≤ (‖w - 1‖ + K / r) * Real.exp (c + 2 * r) ^ w.re * (u ^ 2)⁻¹ := by gcongr
lemma continuousOn_Gw' {c r : ℝ} (w : ℂ) {a b : ℝ} (ha : 0 < a) :
    ContinuousOn (Gw' c r w) (Icc a b) := by
  unfold Gw'
  have hlog : ContinuousOn Real.log (Icc a b) :=
    Real.continuousOn_log.mono fun x hx => ne_of_gt (lt_of_lt_of_le ha hx.1)
  have hcp : ∀ z : ℂ, ContinuousOn (fun u : ℝ => (u : ℂ) ^ z) (Icc a b) := by
    intro z u hu
    apply ContinuousAt.continuousWithinAt
    apply ContinuousAt.cpow continuous_ofReal.continuousAt continuousAt_const
    exact Or.inl (by simp; exact lt_of_lt_of_le ha hu.1)
  have hf : ContinuousOn (fun u : ℝ => ((fcut ((Real.log u - c) / r) : ℝ) : ℂ)) (Icc a b) :=
    continuous_ofReal.comp_continuousOn
      (contDiff_fcut.continuous.comp_continuousOn ((hlog.sub continuousOn_const).div_const r))
  have hdf : ContinuousOn (fun u : ℝ => ((deriv fcut ((Real.log u - c) / r) / r / u : ℝ) : ℂ))
      (Icc a b) := by
    apply continuous_ofReal.comp_continuousOn
    apply ContinuousOn.div _ continuousOn_id (fun x hx => ne_of_gt (lt_of_lt_of_le ha hx.1))
    exact ((contDiff_fcut.continuous_deriv (by norm_num)).comp_continuousOn
      ((hlog.sub continuousOn_const).div_const r)).div_const r
  exact ((continuousOn_const.mul (hcp _)).mul hf).add ((hcp _).mul hdf)
lemma integral_inv_sq {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ u in a..b, (u ^ 2)⁻¹ = 1 / a - 1 / b := by
  have hd : ∀ x ∈ [[a, b]], HasDerivAt (fun u : ℝ => -u⁻¹) ((x ^ 2)⁻¹) x := by
    intro x hx
    rw [uIcc_of_le hab] at hx
    have hx0 : x ≠ 0 := ne_of_gt (lt_of_lt_of_le ha hx.1)
    have h := (hasDerivAt_inv hx0).neg
    rw [neg_neg] at h
    exact h
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd]
  · ring
  · apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.inv₀ (continuousOn_pow 2)
    intro x hx; rw [uIcc_of_le hab] at hx
    have : 0 < x := lt_of_lt_of_le ha hx.1
    positivity
noncomputable def clampW (c r t : ℝ) : ℝ := min (max t (Real.exp (c - 2 * r))) (Real.exp (c + 2 * r))
lemma Gw_clamp {c r : ℝ} (hr : 0 < r) {w : ℂ} (hw : w ≠ 1) {t : ℝ} (ht : 0 ≤ t) :
    Gw c r w (clampW c r t) = Gw c r w t := by
  unfold clampW
  have hlt : Real.exp (c - 2 * r) ≤ Real.exp (c + 2 * r) := Real.exp_le_exp.mpr (by linarith)
  rcases le_total t (Real.exp (c - 2 * r)) with h1 | h1
  · rw [max_eq_right h1, min_eq_left hlt, Gw_eq_zero_of_le hr hw (Real.exp_pos _).le le_rfl,
      Gw_eq_zero_of_le hr hw ht h1]
  · rw [max_eq_left h1]
    rcases le_total t (Real.exp (c + 2 * r)) with h2 | h2
    · rw [min_eq_left h2]
    · rw [min_eq_right h2, Gw_eq_zero_of_ge hr le_rfl, Gw_eq_zero_of_ge hr h2]
lemma clampW_mono {c r : ℝ} (hr : 0 < r) {x y : ℝ} (hxy : x ≤ y) : clampW c r x ≤ clampW c r y := by
  unfold clampW
  exact min_le_min_right _ (max_le_max_right _ hxy)
lemma clampW_pos (c r t : ℝ) (hr : 0 < r) : 0 < clampW c r t := by
  unfold clampW
  exact lt_min (lt_of_lt_of_le (Real.exp_pos _) (le_max_right _ _)) (Real.exp_pos _)
theorem Gw_sub_le {c r K : ℝ} (hr : 0 < r) (hK : ∀ y, |deriv fcut y| ≤ K) {w : ℂ} (hw : w ≠ 1)
    (hw0 : 0 ≤ w.re) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    ‖Gw c r w y - Gw c r w x‖ ≤ (‖w - 1‖ + K / r) * Real.exp (c + 2 * r) ^ w.re *
      (1 / clampW c r x - 1 / clampW c r y) := by
  rw [← Gw_clamp hr hw hx, ← Gw_clamp hr hw (hx.trans hxy)]
  set a := clampW c r x
  set b := clampW c r y
  have ha : 0 < a := clampW_pos c r x hr
  have hab : a ≤ b := clampW_mono hr hxy
  have hb1 : b ≤ Real.exp (c + 2 * r) := min_le_right _ _
  have hderiv : ∀ u ∈ [[a, b]], HasDerivAt (Gw c r w) (Gw' c r w u) u := by
    intro u hu; rw [uIcc_of_le hab] at hu
    exact hasDerivAt_Gw hw (lt_of_lt_of_le ha hu.1)
  have hint : IntervalIntegrable (Gw' c r w) MeasureTheory.volume a b :=
    (continuousOn_Gw' w ha).intervalIntegrable_of_Icc hab
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  set M := (‖w - 1‖ + K / r) * Real.exp (c + 2 * r) ^ w.re
  have hbound : ∀ᵐ u ∂MeasureTheory.volume, u ∈ Ioc a b → ‖Gw' c r w u‖ ≤ M * (u ^ 2)⁻¹ := by
    refine Filter.Eventually.of_forall fun u hu => ?_
    have hu0 : 0 < u := lt_trans ha hu.1
    exact norm_Gw'_le hr hK hw0 hu0 (hu.2.trans hb1)
  have hgint : IntervalIntegrable (fun u : ℝ => M * (u ^ 2)⁻¹) MeasureTheory.volume a b := by
    apply ContinuousOn.intervalIntegrable
    apply continuousOn_const.mul
    apply ContinuousOn.inv₀ (continuousOn_pow 2)
    intro u hu; rw [uIcc_of_le hab] at hu
    have : 0 < u := lt_of_lt_of_le ha hu.1
    positivity
  refine (intervalIntegral.norm_integral_le_of_norm_le hab hbound hgint).trans (le_of_eq ?_)
  rw [intervalIntegral.integral_const_mul, integral_inv_sq ha hab]
end Gallagher
end
section
open scoped BigOperators Interval
open Complex Real Set Filter Topology MeasureTheory
namespace Gallagher
section abstract
variable {G : ℝ → ℂ} {φ : ℝ → ℝ} {M φ₀ : ℝ}
lemma tv_le (hvar : ∀ x y, 0 ≤ x → x ≤ y → ‖G y - G x‖ ≤ M * (φ x - φ y))
    (hφ0 : ∀ x, 0 ≤ x → 0 ≤ φ x) (hφ1 : ∀ x, 0 ≤ x → φ x ≤ φ₀) (hM : 0 ≤ M) {s : ℝ} (hs : 0 ≤ s)
    (N : ℕ) : ∑ m ∈ Finset.range N, ‖G (s * (m + 1)) - G (s * m)‖ ≤ M * φ₀ := by
  have key : ∀ N : ℕ, ∑ m ∈ Finset.range N, ‖G (s * (m + 1)) - G (s * m)‖ ≤
      M * (φ 0 - φ (s * N)) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ]
      have h := hvar (s * N) (s * (N + 1)) (by positivity) (by nlinarith)
      push_cast
      calc _ ≤ M * (φ 0 - φ (s * N)) + M * (φ (s * N) - φ (s * (N + 1))) := add_le_add ih h
        _ = M * (φ 0 - φ (s * (N + 1))) := by ring
  refine (key N).trans ?_
  have := hφ0 (s * N) (by positivity)
  have := hφ1 0 le_rfl
  nlinarith
lemma char_sum_le (hvar : ∀ x y, 0 ≤ x → x ≤ y → ‖G y - G x‖ ≤ M * (φ x - φ y))
    (hφ0 : ∀ x, 0 ≤ x → 0 ≤ φ x) (hφ1 : ∀ x, 0 ≤ x → φ x ≤ φ₀) (hM : 0 ≤ M) {s : ℝ} (hs : 0 ≤ s)
    {ψ : ℕ → ℂ} {P : ℝ} (hP : ∀ k, ‖∑ m ∈ Finset.range k, ψ m‖ ≤ P) (N : ℕ) :
    ‖∑ m ∈ Finset.range N, ψ m * G (s * m)‖ ≤ P * (‖G (s * (N - 1 : ℕ))‖ + M * φ₀) := by
  have hP0 : 0 ≤ P := le_trans (norm_nonneg _) (hP 0)
  have hbp := Finset.sum_range_by_parts (fun m => G (s * m)) ψ N
  simp only [smul_eq_mul] at hbp
  have e : ∑ m ∈ Finset.range N, ψ m * G (s * m) = ∑ m ∈ Finset.range N, G (s * m) * ψ m := by
    apply Finset.sum_congr rfl; intro m _; ring
  rw [e, hbp]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul]
  have h1 : ‖G (s * ((N - 1 : ℕ) : ℝ))‖ * ‖∑ j ∈ Finset.range N, ψ j‖ ≤
      ‖G (s * ((N - 1 : ℕ) : ℝ))‖ * P := mul_le_mul_of_nonneg_left (hP N) (norm_nonneg _)
  have h2 : ‖∑ i ∈ Finset.range (N - 1), (G (s * ((i + 1 : ℕ) : ℝ)) - G (s * (i : ℝ))) *
      ∑ j ∈ Finset.range (i + 1), ψ j‖ ≤ P * (M * φ₀) := by
    refine (norm_sum_le _ _).trans ?_
    have hb : ∀ i ∈ Finset.range (N - 1), ‖(G (s * ((i + 1 : ℕ) : ℝ)) - G (s * (i : ℝ))) *
        ∑ j ∈ Finset.range (i + 1), ψ j‖ ≤ P * ‖G (s * (i + 1)) - G (s * i)‖ := by
      intro i _
      rw [norm_mul, mul_comm]
      push_cast
      exact mul_le_mul_of_nonneg_right (hP _) (norm_nonneg _)
    refine (Finset.sum_le_sum hb).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (tv_le hvar hφ0 hφ1 hM hs (N - 1)) hP0
  calc _ ≤ ‖G (s * ((N - 1 : ℕ) : ℝ))‖ * P + P * (M * φ₀) := add_le_add h1 h2
    _ = P * (‖G (s * (N - 1 : ℕ))‖ + M * φ₀) := by ring
lemma sum_vs_int (hvar : ∀ x y, 0 ≤ x → x ≤ y → ‖G y - G x‖ ≤ M * (φ x - φ y))
    (hφ0 : ∀ x, 0 ≤ x → 0 ≤ φ x) (hφ1 : ∀ x, 0 ≤ x → φ x ≤ φ₀)
    (hanti : ∀ x y, 0 ≤ x → x ≤ y → φ y ≤ φ x) (hM : 0 ≤ M)
    (hcont : ∀ a b, 0 < a → ContinuousOn G (Icc a b)) {s : ℝ} (hs : 0 < s) (N : ℕ) :
    ‖(s : ℂ) * ∑ m ∈ Finset.Icc 1 N, G (s * m) - ∫ u in s..s * (N + 1), G u‖ ≤ s * M * φ₀ := by
  have hint : ∀ k < N, IntervalIntegrable G volume (s * ((k : ℝ) + 1)) (s * (((k + 1 : ℕ) : ℝ) + 1)) := by
    intro k _
    apply ContinuousOn.intervalIntegrable
    have hle : s * ((k : ℝ) + 1) ≤ s * (((k + 1 : ℕ) : ℝ) + 1) := by push_cast; nlinarith
    rw [uIcc_of_le hle]
    exact hcont _ _ (by positivity)
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (a := fun k : ℕ => s * ((k : ℝ) + 1))
    (f := G) (μ := volume) hint
  simp only [Nat.cast_zero, zero_add, mul_one] at hsum
  rw [← hsum]
  have hIcc : ∑ m ∈ Finset.Icc 1 N, G (s * m) = ∑ k ∈ Finset.range N, G (s * ((k : ℝ) + 1)) := by
    rw [sum_Icc_eq_range_succ (fun m : ℕ => G (s * m))]
    push_cast; rfl
  rw [hIcc, Finset.mul_sum, ← Finset.sum_sub_distrib]
  have key : ∀ N : ℕ, ∑ k ∈ Finset.range N, ‖(s : ℂ) * G (s * ((k : ℝ) + 1)) -
      ∫ u in s * ((k : ℝ) + 1)..s * (((k + 1 : ℕ) : ℝ) + 1), G u‖ ≤
      s * M * (φ s - φ (s * ((N : ℝ) + 1))) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ]
      have hblock : ‖(s : ℂ) * G (s * ((N : ℝ) + 1)) -
          ∫ u in s * ((N : ℝ) + 1)..s * (((N + 1 : ℕ) : ℝ) + 1), G u‖ ≤
          s * M * (φ (s * ((N : ℝ) + 1)) - φ (s * (((N + 1 : ℕ) : ℝ) + 1))) := by
        set a := s * ((N : ℝ) + 1)
        set b := s * (((N + 1 : ℕ) : ℝ) + 1)
        have hab : b - a = s := by simp only [a, b]; push_cast; ring
        have ha0 : 0 ≤ a := by positivity
        have hab' : a ≤ b := by linarith
        have hconst : ∫ _ in a..b, G a = (s : ℂ) * G a := by
          rw [intervalIntegral.integral_const, hab]; simp
        have hGint : IntervalIntegrable G volume a b := by
          apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le hab']
          exact hcont _ _ (by positivity)
        rw [← hconst, ← intervalIntegral.integral_sub intervalIntegrable_const hGint]
        have hb : ∀ u ∈ Ι a b, ‖G a - G u‖ ≤ M * (φ a - φ b) := by
          intro u hu
          rw [uIoc_of_le hab'] at hu
          rw [norm_sub_rev]
          refine (hvar a u ha0 hu.1.le).trans ?_
          have := hanti u b (by linarith [hu.1]) hu.2
          exact mul_le_mul_of_nonneg_left (by linarith) hM
        refine (intervalIntegral.norm_integral_le_of_norm_le_const hb).trans (le_of_eq ?_)
        rw [abs_of_nonneg (by linarith), hab]; ring
      calc _ ≤ s * M * (φ s - φ (s * ((N : ℝ) + 1))) +
            s * M * (φ (s * ((N : ℝ) + 1)) - φ (s * (((N + 1 : ℕ) : ℝ) + 1))) :=
            add_le_add ih hblock
        _ = s * M * (φ s - φ (s * (((N + 1 : ℕ) : ℝ) + 1))) := by ring
  refine (norm_sum_le _ _).trans ((key N).trans ?_)
  have := hφ0 (s * ((N : ℝ) + 1)) (by positivity)
  have := hφ1 s hs.le
  have : 0 ≤ s * M := by positivity
  nlinarith
end abstract
theorem norm_integral_Gw_le {c r K : ℝ} (hr : 0 < r) (hc : 3 * r ≤ c)
    (hK : ∀ y, |deriv fcut y| ≤ K ∧ |deriv (deriv fcut) y| ≤ K) {w : ℂ} (hw : w ≠ 0) (hw1 : w ≠ 1)
    (hw0 : 0 ≤ w.re) :
    ‖∫ u in Real.exp (c - 3 * r)..Real.exp (c + 3 * r), Gw c r w u‖ ≤
      Real.exp (c + 3 * r) ^ w.re * (6 * r) ∧
    ‖∫ u in Real.exp (c - 3 * r)..Real.exp (c + 3 * r), Gw c r w u‖ ≤
      Real.exp (c + 3 * r) ^ w.re * (6 * K / r) / ‖w‖ ^ 2 := by
  set A := Real.exp (c - 3 * r)
  set B := Real.exp (c + 3 * r)
  have hA : 0 < A := Real.exp_pos _
  have hAB : A ≤ B := Real.exp_le_exp.mpr (by linarith)
  have hlogAB : Real.log B - Real.log A = 6 * r := by
    simp only [A, B, Real.log_exp]; ring
  have hpos : ∀ u ∈ [[A, B]], 0 < u := by
    intro u hu; rw [uIcc_of_le hAB] at hu; exact lt_of_lt_of_le hA hu.1
  have hK0 : 0 ≤ K := le_trans (abs_nonneg _) (hK 0).1
  have hlogint : ∀ a : ℝ, 0 ≤ a → ∫ u in A..B, u ^ (a - 1) ≤ B ^ a * (6 * r) := by
    intro a ha
    have h1 : ∫ u in A..B, u ^ (a - 1) ≤ ∫ u in A..B, B ^ a * u⁻¹ := by
      apply intervalIntegral.integral_mono_on hAB
      · apply ContinuousOn.intervalIntegrable
        exact ContinuousOn.rpow_const continuousOn_id fun x hx => Or.inl (hpos x hx).ne'
      · apply ContinuousOn.intervalIntegrable
        exact continuousOn_const.mul (ContinuousOn.inv₀ continuousOn_id fun x hx => (hpos x hx).ne')
      · intro u hu
        have hu0 : 0 < u := lt_of_lt_of_le hA hu.1
        rw [Real.rpow_sub hu0, Real.rpow_one, div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hu0.le hu.2 ha) (by positivity)
    rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hA (lt_of_lt_of_le hA hAB),
      Real.log_div (by positivity) (by positivity), hlogAB] at h1
    exact h1
  constructor
  ·
    have hb : ∀ u ∈ Ι A B, ‖Gw c r w u‖ ≤ u ^ (w.re - 1) := by
      intro u hu
      rw [uIoc_of_le hAB] at hu
      have hu0 : 0 < u := lt_trans hA hu.1
      unfold Gw
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hu0, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (fcut_nonneg _)]
      have : (w - 1).re = w.re - 1 := by simp
      rw [this]
      have := fcut_le_one ((Real.log u - c) / r)
      have : 0 ≤ u ^ (w.re - 1) := by positivity
      nlinarith
    refine (intervalIntegral.norm_integral_le_of_norm_le hAB (Eventually.of_forall
      fun u hu => hb u (by rw [uIoc_of_le hAB]; exact hu)) ?_).trans (hlogint w.re hw0)
    apply ContinuousOn.intervalIntegrable
    exact ContinuousOn.rpow_const continuousOn_id fun x hx => Or.inl (hpos x hx).ne'
  ·
    set ψ : ℝ → ℂ := fun u => ((fcut ((Real.log u - c) / r) : ℝ) : ℂ)
    set ψ' : ℝ → ℂ := fun u => ((deriv fcut ((Real.log u - c) / r) / r / u : ℝ) : ℂ)
    set φ1 : ℝ → ℂ := fun u => ((deriv fcut ((Real.log u - c) / r) / r : ℝ) : ℂ)
    set φ1' : ℝ → ℂ := fun u => ((deriv (deriv fcut) ((Real.log u - c) / r) / r / r / u : ℝ) : ℂ)
    set v : ℝ → ℂ := fun u => (u : ℂ) ^ w / w
    have hv : ∀ u ∈ [[A, B]], HasDerivAt v ((u : ℂ) ^ (w - 1)) u := by
      intro u hu
      have := (hasDerivAt_ofReal_cpow_const (hpos u hu).ne' hw).div_const w
      exact this.congr_deriv (mul_div_cancel_left₀ _ hw)
    have hψ : ∀ u ∈ [[A, B]], HasDerivAt ψ (ψ' u) u := by
      intro u hu
      exact (hasDerivAt_fcut_log (c := c) (r := r) (hpos u hu)).ofReal_comp
    have hφ1 : ∀ u ∈ [[A, B]], HasDerivAt φ1 (φ1' u) u := by
      intro u hu
      have hu0 := hpos u hu
      have h1 : HasDerivAt (fun u : ℝ => (Real.log u - c) / r) (1 / u / r) u := by
        have := ((Real.hasDerivAt_log hu0.ne').sub_const c).div_const r
        simpa [one_div] using this
      have h2 := ((differentiable_deriv_fcut ((Real.log u - c) / r)).hasDerivAt.comp u h1).div_const r
      have h3 := h2.ofReal_comp
      exact h3.congr_deriv (by simp only [φ1']; push_cast; ring)
    have hA3 : |(Real.log A - c) / r| = 3 := by
      simp only [A, Real.log_exp]; rw [show (c - 3 * r - c) / r = -3 by field_simp; ring]; norm_num
    have hB3 : |(Real.log B - c) / r| = 3 := by
      simp only [B, Real.log_exp]; rw [show (c + 3 * r - c) / r = 3 by field_simp; ring]; norm_num
    have hψA : ψ A = 0 := by simp only [ψ, fcut_eq_zero' (by rw [hA3]; norm_num)]; simp
    have hψB : ψ B = 0 := by simp only [ψ, fcut_eq_zero' (by rw [hB3]; norm_num)]; simp
    have hφA : φ1 A = 0 := by simp only [φ1, deriv_fcut_eq_zero (by rw [hA3]; norm_num)]; simp
    have hφB : φ1 B = 0 := by simp only [φ1, deriv_fcut_eq_zero (by rw [hB3]; norm_num)]; simp
    have hlogc : ContinuousOn (fun u : ℝ => (Real.log u - c) / r) [[A, B]] :=
      ((Real.continuousOn_log.mono fun x hx => (hpos x hx).ne').sub continuousOn_const).div_const r
    have hcpow : ∀ z : ℂ, ContinuousOn (fun u : ℝ => (u : ℂ) ^ z) [[A, B]] := by
      intro z u hu
      apply ContinuousAt.continuousWithinAt
      apply ContinuousAt.cpow continuous_ofReal.continuousAt continuousAt_const
      exact Or.inl (by simp; exact hpos u hu)
    have hcψ' : ContinuousOn ψ' [[A, B]] := by
      apply continuous_ofReal.comp_continuousOn
      apply ContinuousOn.div _ continuousOn_id (fun x hx => (hpos x hx).ne')
      exact ((contDiff_fcut.continuous_deriv (by norm_num)).comp_continuousOn hlogc).div_const r
    have hcφ1' : ContinuousOn φ1' [[A, B]] := by
      apply continuous_ofReal.comp_continuousOn
      apply ContinuousOn.div _ continuousOn_id (fun x hx => (hpos x hx).ne')
      exact ((continuous_deriv2_fcut.comp_continuousOn hlogc).div_const r).div_const r
    have ibp1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul hψ hv
      (hcψ'.intervalIntegrable) ((hcpow (w - 1)).intervalIntegrable)
    rw [hψA, hψB, zero_mul, zero_mul, sub_zero, zero_sub] at ibp1
    have e1 : ∫ u in A..B, Gw c r w u = ∫ u in A..B, ψ u * (u : ℂ) ^ (w - 1) := by
      apply intervalIntegral.integral_congr; intro u _; simp only [Gw, ψ]; ring
    have e2 : ∫ u in A..B, ψ' u * v u = (1 / w) * ∫ u in A..B, φ1 u * (u : ℂ) ^ (w - 1) := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr; intro u hu
      have hu0 := hpos u hu
      simp only [ψ', φ1, v]
      have hu' : (u : ℂ) ≠ 0 := by exact_mod_cast hu0.ne'
      rw [Complex.cpow_sub _ _ hu', Complex.cpow_one]
      push_cast
      field_simp
    have ibp2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul hφ1 hv
      (hcφ1'.intervalIntegrable) ((hcpow (w - 1)).intervalIntegrable)
    rw [hφA, hφB, zero_mul, zero_mul, sub_zero, zero_sub] at ibp2
    have hJ : ∫ u in A..B, Gw c r w u = (1 / w) * (1 / w) * ∫ u in A..B, φ1' u * (u : ℂ) ^ w := by
      rw [e1, ibp1, e2, ibp2]
      have e3 : ∫ u in A..B, φ1' u * v u = (1 / w) * ∫ u in A..B, φ1' u * (u : ℂ) ^ w := by
        rw [← intervalIntegral.integral_const_mul]
        apply intervalIntegral.integral_congr; intro u _; simp only [v]; ring
      rw [e3]; ring
    rw [hJ, norm_mul, norm_mul]
    have hint2 : ‖∫ u in A..B, φ1' u * (u : ℂ) ^ w‖ ≤ (K / r / r) * (B ^ w.re * (6 * r)) := by
      have hb : ∀ u ∈ Ι A B, ‖φ1' u * (u : ℂ) ^ w‖ ≤ (K / r / r) * u ^ (w.re - 1) := by
        intro u hu
        rw [uIoc_of_le hAB] at hu
        have hu0 : 0 < u := lt_trans hA hu.1
        simp only [φ1']
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_cpow_eq_rpow_re_of_pos hu0]
        have e : |deriv (deriv fcut) ((Real.log u - c) / r) / r / r / u| =
            |deriv (deriv fcut) ((Real.log u - c) / r)| / r / r / u := by
          rw [abs_div, abs_div, abs_div, abs_of_pos hr, abs_of_pos hu0]
        rw [e]
        have hd := (hK ((Real.log u - c) / r)).2
        calc |deriv (deriv fcut) ((Real.log u - c) / r)| / r / r / u * u ^ w.re
            ≤ K / r / r / u * u ^ w.re := by gcongr
          _ = K / r / r * u ^ (w.re - 1) := by rw [Real.rpow_sub hu0, Real.rpow_one]; ring
      refine (intervalIntegral.norm_integral_le_of_norm_le hAB (Eventually.of_forall
        fun u hu => hb u (by rw [uIoc_of_le hAB]; exact hu)) ?_).trans ?_
      · apply ContinuousOn.intervalIntegrable
        exact continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id fun x hx => Or.inl (hpos x hx).ne')
      · rw [intervalIntegral.integral_const_mul]
        exact mul_le_mul_of_nonneg_left (hlogint w.re hw0) (by positivity)
    have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw
    have hn : ‖(1 : ℂ) / w‖ = 1 / ‖w‖ := by rw [norm_div, norm_one]
    rw [hn]
    calc 1 / ‖w‖ * (1 / ‖w‖) * ‖∫ u in A..B, φ1' u * (u : ℂ) ^ w‖
        ≤ 1 / ‖w‖ * (1 / ‖w‖) * ((K / r / r) * (B ^ w.re * (6 * r))) := by gcongr
      _ = B ^ w.re * (6 * K / r) / ‖w‖ ^ 2 := by field_simp
end Gallagher
end
section
open scoped BigOperators ComplexConjugate
open Complex Finset
namespace Gallagher
lemma conj_mul_self_char {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (n : ℕ) :
    conj (χ n) * χ n = if Nat.Coprime n q then 1 else 0 := by
  split_ifs with hc
  · have hu : IsUnit (n : ZMod q) := (ZMod.isUnit_iff_coprime n q).mpr hc
    rw [Complex.conj_mul']
    have h1 : ‖χ (n : ZMod q)‖ = 1 := χ.unit_norm_eq_one hu.unit
    rw [h1]; simp
  · have hu : ¬IsUnit (n : ZMod q) := fun h => hc ((ZMod.isUnit_iff_coprime n q).mp h)
    rw [MulChar.map_nonunit χ hu, mul_zero]
noncomputable def prodChar {q q' : ℕ} [NeZero q] [NeZero q'] (χ : DirichletCharacter ℂ q)
    (χ' : DirichletCharacter ℂ q') : DirichletCharacter ℂ (q * q') :=
  (DirichletCharacter.changeLevel (dvd_mul_right q q') χ)⁻¹ *
    DirichletCharacter.changeLevel (dvd_mul_left q' q) χ'
lemma changeLevel_natCast {q L : ℕ} [NeZero L] (h : q ∣ L) (χ : DirichletCharacter ℂ q) {n : ℕ}
    (hn : Nat.Coprime n L) : DirichletCharacter.changeLevel h χ (n : ZMod L) = χ (n : ZMod q) := by
  have hc : IsCoprime (n : ℤ) (L : ℤ) := Nat.isCoprime_iff_coprime.mpr hn
  have := DirichletCharacter.changeLevel_eq_cast_of_dvd' χ h hc
  simpa using this
lemma prodChar_apply {q q' : ℕ} [NeZero q] [NeZero q'] (χ : DirichletCharacter ℂ q)
    (χ' : DirichletCharacter ℂ q') (n : ℕ) : prodChar χ χ' n = conj (χ n) * χ' n := by
  unfold prodChar
  rw [MulChar.coeToFun_mul, Pi.mul_apply, ← MulChar.star_apply']
  by_cases hc : Nat.Coprime n (q * q')
  · rw [changeLevel_natCast _ χ hc, changeLevel_natCast _ χ' hc]
    rfl
  · have hu : ¬IsUnit (n : ZMod (q * q')) := fun h => hc ((ZMod.isUnit_iff_coprime n _).mp h)
    rw [MulChar.map_nonunit _ hu, star_zero, zero_mul]
    rw [Nat.coprime_mul_iff_right] at hc
    by_cases h1 : Nat.Coprime n q
    · have h2 : ¬Nat.Coprime n q' := fun h => hc ⟨h1, h⟩
      have hu2 : ¬IsUnit (n : ZMod q') := fun h => h2 ((ZMod.isUnit_iff_coprime n _).mp h)
      rw [MulChar.map_nonunit χ' hu2, mul_zero]
    · have hu1 : ¬IsUnit (n : ZMod q) := fun h => h1 ((ZMod.isUnit_iff_coprime n _).mp h)
      rw [MulChar.map_nonunit χ hu1, map_zero, zero_mul]
lemma prodChar_ne_one {q q' : ℕ} [NeZero q] [NeZero q'] (χ : DirichletCharacter ℂ q)
    (χ' : DirichletCharacter ℂ q') (hχ : χ.IsPrimitive) (hχ' : χ'.IsPrimitive)
    (hne : (⟨q, χ⟩ : Σ r : ℕ, DirichletCharacter ℂ r) ≠ ⟨q', χ'⟩) : prodChar χ χ' ≠ 1 := by
  intro h
  unfold prodChar at h
  have heq : DirichletCharacter.changeLevel (dvd_mul_left q' q) χ' =
      DirichletCharacter.changeLevel (dvd_mul_right q q') χ := by
    rw [inv_mul_eq_one] at h; exact h.symm
  have hc := congrArg DirichletCharacter.conductor heq
  rw [DirichletCharacter.conductor_changeLevel, DirichletCharacter.conductor_changeLevel] at hc
  have hq : q' = q := by
    rw [DirichletCharacter.isPrimitive_def] at hχ hχ'
    rw [hχ, hχ'] at hc; exact hc
  subst hq
  apply hne
  have := DirichletCharacter.changeLevel_injective (dvd_mul_right q' q') heq
  rw [this]
lemma sum_Ico_block_eq {L : ℕ} [NeZero L] (f : ZMod L → ℂ) (t : ℕ) :
    ∑ m ∈ Finset.Ico (t * L) (t * L + L), f (m : ZMod L) = ∑ a : ZMod L, f a := by
  rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
  apply Finset.sum_nbij' (fun i : ℕ => (i : ZMod L)) (fun a : ZMod L => a.val)
  · intro i _; exact Finset.mem_univ _
  · intro a _; exact Finset.mem_range.mpr (ZMod.val_lt a)
  · intro i hi; exact ZMod.val_cast_of_lt (Finset.mem_range.mp hi)
  · intro a _; exact ZMod.natCast_zmod_val a
  · intro i _
    congr 1
    push_cast
    simp
lemma norm_sum_range_char_le {L : ℕ} [NeZero L] (ψ : DirichletCharacter ℂ L) (hψ : ψ ≠ 1)
    (k : ℕ) : ‖∑ m ∈ Finset.range k, ψ m‖ ≤ L := by
  have hzero : ∀ t : ℕ, ∑ m ∈ Finset.range (t * L), ψ m = 0 := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [add_mul, one_mul, ← Finset.sum_range_add_sum_Ico _ (by omega : t * L ≤ t * L + L), ih,
        zero_add, sum_Ico_block_eq (fun a => ψ a) t]
      exact MulChar.sum_eq_zero_of_ne_one hψ
  have hk : k = k / L * L + k % L := (Nat.div_add_mod' k L).symm
  rw [hk, ← Finset.sum_range_add_sum_Ico _ (by omega : k / L * L ≤ k / L * L + k % L), hzero,
    zero_add]
  refine (norm_sum_le _ _).trans ?_
  have hb : ∀ m ∈ Finset.Ico (k / L * L) (k / L * L + k % L), ‖ψ (m : ZMod L)‖ ≤ 1 :=
    fun m _ => ψ.norm_le_one _
  refine (Finset.sum_le_sum hb).trans ?_
  rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
  have : k / L * L + k % L - k / L * L = k % L := by omega
  rw [this]
  exact_mod_cast (Nat.mod_lt k (Nat.pos_of_ne_zero (NeZero.ne L))).le
end Gallagher
end
section
open scoped BigOperators ComplexConjugate Interval ArithmeticFunction.Moebius
open Complex Real Finset MeasureTheory
namespace Gallagher
lemma sum_beta_dvd_F {R₁ R₂ : ℝ} (h1 : 1 < R₁) (h2 : 1 < R₂) (N e : ℕ) (he : 1 ≤ e) (F : ℕ → ℂ) :
    ∑ n ∈ Icc 1 N, (if e ∣ n then ((betaR R₁ n * betaR R₂ n : ℝ) : ℂ) * F n else 0) =
      ∑ d₁ ∈ Dset R₁, ∑ d₂ ∈ Dset R₂, ((lam R₁ d₁ * lam R₂ d₂ : ℝ) : ℂ) *
        ∑ m ∈ Icc 1 (N / Nat.lcm (Nat.lcm d₁ d₂) e), F (Nat.lcm (Nat.lcm d₁ d₂) e * m) := by
  have step : ∀ n ∈ Icc 1 N, (if e ∣ n then ((betaR R₁ n * betaR R₂ n : ℝ) : ℂ) * F n else 0) =
      ∑ d₁ ∈ Dset R₁, ∑ d₂ ∈ Dset R₂, if Nat.lcm (Nat.lcm d₁ d₂) e ∣ n then
        ((lam R₁ d₁ * lam R₂ d₂ : ℝ) : ℂ) * F n else 0 := by
    intro n hn
    have hn0 : n ≠ 0 := by rw [Finset.mem_Icc] at hn; omega
    by_cases hen : e ∣ n
    · rw [if_pos hen, betaR_mul_eq h1 h2 hn0]
      push_cast
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl; intro d₁ _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl; intro d₂ _
      by_cases hD : Nat.lcm d₁ d₂ ∣ n
      · rw [if_pos hD, if_pos (Nat.lcm_dvd hD hen)]; push_cast; ring
      · rw [if_neg hD, if_neg (fun h => hD ((Nat.dvd_lcm_left _ e).trans h))]; simp
    · rw [if_neg hen]
      symm
      apply Finset.sum_eq_zero; intro d₁ _
      apply Finset.sum_eq_zero; intro d₂ _
      rw [if_neg (fun h => hen ((Nat.dvd_lcm_right _ e).trans h))]
  rw [Finset.sum_congr rfl step, Finset.sum_comm]
  apply Finset.sum_congr rfl; intro d₁ hd₁
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro d₂ hd₂
  rw [← Finset.sum_filter]
  have hL : 1 ≤ Nat.lcm (Nat.lcm d₁ d₂) e := lcm_pos_of_mem hd₁ hd₂ he
  rw [sum_multiples_eq hL, Finset.mul_sum]
lemma sum_coprime_expand {q : ℕ} (hq : 0 < q) (N : ℕ) (X : ℕ → ℂ) :
    ∑ n ∈ Icc 1 N, (if Nat.Coprime n q then X n else 0) =
      ∑ e ∈ q.divisors, (μ e : ℂ) * ∑ n ∈ Icc 1 N, (if e ∣ n then X n else 0) := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro n _
  have hcop : (if Nat.Coprime n q then (1 : ℂ) else 0) =
      ∑ e ∈ q.divisors, if e ∣ n then (μ e : ℂ) else 0 := by
    rw [← Finset.sum_filter]
    have hfil : q.divisors.filter (· ∣ n) = (Nat.gcd n q).divisors := by
      ext e
      simp only [Finset.mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
      constructor
      · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨⟨h3, h1⟩, (Nat.gcd_pos_of_pos_right n hq).ne'⟩
      · rintro ⟨⟨h1, h2⟩, _⟩; exact ⟨⟨h2, hq.ne'⟩, h1⟩
    rw [hfil]
    by_cases hc : Nat.Coprime n q
    · rw [if_pos hc, Nat.Coprime.gcd_eq_one hc, Nat.divisors_one, Finset.sum_singleton]; simp
    · rw [if_neg hc]
      have := sum_moebius_divisors_real hc
      have h' : ∑ d ∈ (Nat.gcd n q).divisors, (μ d : ℂ) = ((∑ d ∈ (Nat.gcd n q).divisors, (μ d : ℝ) : ℝ) : ℂ) := by
        push_cast; rfl
      rw [h', this]; simp
  have : (if Nat.Coprime n q then X n else 0) = (if Nat.Coprime n q then (1 : ℂ) else 0) * X n := by
    split_ifs <;> ring
  rw [this, hcop, Finset.sum_mul]
  apply Finset.sum_congr rfl; intro e _
  split_ifs <;> ring
lemma continuousOn_Gw (c r : ℝ) (w : ℂ) {a b : ℝ} (ha : 0 < a) : ContinuousOn (Gw c r w) (Set.Icc a b) := by
  unfold Gw
  have hlog : ContinuousOn Real.log (Set.Icc a b) :=
    Real.continuousOn_log.mono fun x hx => ne_of_gt (lt_of_lt_of_le ha hx.1)
  have hcp : ContinuousOn (fun u : ℝ => (u : ℂ) ^ (w - 1)) (Set.Icc a b) := by
    intro u hu
    apply ContinuousAt.continuousWithinAt
    apply ContinuousAt.cpow continuous_ofReal.continuousAt continuousAt_const
    exact Or.inl (by simp; exact lt_of_lt_of_le ha hu.1)
  exact hcp.mul (continuous_ofReal.comp_continuousOn
    (contDiff_fcut.continuous.comp_continuousOn ((hlog.sub continuousOn_const).div_const r)))
lemma Gw_hyps {c r Kd : ℝ} (hr : 0 < r) (hK : ∀ y, |deriv fcut y| ≤ Kd) {w : ℂ} (hw : w ≠ 1)
    (hw0 : 0 ≤ w.re) :
    (∀ x y, 0 ≤ x → x ≤ y → ‖Gw c r w y - Gw c r w x‖ ≤
      (‖w - 1‖ + Kd / r) * Real.exp (c + 2 * r) ^ w.re * (1 / clampW c r x - 1 / clampW c r y)) ∧
    (∀ x, 0 ≤ x → 0 ≤ 1 / clampW c r x) ∧
    (∀ x, 0 ≤ x → 1 / clampW c r x ≤ Real.exp (-(c - 2 * r))) ∧
    (∀ x y, 0 ≤ x → x ≤ y → 1 / clampW c r y ≤ 1 / clampW c r x) := by
  refine ⟨fun x y hx hxy => Gw_sub_le hr hK hw hw0 hx hxy, fun x _ => ?_, fun x _ => ?_,
    fun x y _ hxy => ?_⟩
  · exact (one_div_pos.mpr (clampW_pos c r x hr)).le
  · rw [Real.exp_neg, ← one_div]
    apply one_div_le_one_div_of_le (Real.exp_pos _)
    unfold clampW
    exact le_min (le_max_right _ _) (Real.exp_le_exp.mpr (by linarith))
  · exact one_div_le_one_div_of_le (clampW_pos c r x hr) (clampW_mono hr hxy)
lemma Gw_zero {c r : ℝ} (hr : 0 < r) (hc : 2 * r ≤ c) {w : ℂ} (hw : w ≠ 1) : Gw c r w 0 = 0 :=
  Gw_eq_zero_of_le hr hw le_rfl (Real.exp_pos _).le
lemma integral_Gw_eq {c r : ℝ} (hr : 0 < r) {w : ℂ} (hw : w ≠ 1) {s X : ℝ} (hs : 0 < s)
    (hsA : s ≤ Real.exp (c - 3 * r)) (hXB : Real.exp (c + 3 * r) ≤ X) :
    ∫ u in s..X, Gw c r w u = ∫ u in Real.exp (c - 3 * r)..Real.exp (c + 3 * r), Gw c r w u := by
  set A := Real.exp (c - 3 * r)
  set B := Real.exp (c + 3 * r)
  have hAB : A ≤ B := Real.exp_le_exp.mpr (by linarith)
  have hint : ∀ a b, s ≤ a → a ≤ b → IntervalIntegrable (Gw c r w) volume a b := by
    intro a b ha hab
    exact (continuousOn_Gw c r w (lt_of_lt_of_le hs ha)).intervalIntegrable_of_Icc hab
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint s A le_rfl hsA)
      (hint A X hsA (hAB.trans hXB)),
    ← intervalIntegral.integral_add_adjacent_intervals (hint A B hsA hAB) (hint B X (hsA.trans hAB) hXB)]
  have h1 : ∫ u in s..A, Gw c r w u = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℂ))]
    · simp
    · intro u hu
      rw [Set.uIcc_of_le hsA] at hu
      exact Gw_eq_zero_of_le hr hw (hs.le.trans hu.1)
        (hu.2.trans (Real.exp_le_exp.mpr (by linarith)))
  have h2 : ∫ u in B..X, Gw c r w u = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℂ))]
    · simp
    · intro u hu
      rw [Set.uIcc_of_le hXB] at hu
      exact Gw_eq_zero_of_ge hr ((Real.exp_le_exp.mpr (by linarith)).trans hu.1)
  rw [h1, h2]; ring
lemma lcm3_le {R : ℝ} (hR : 1 < R) {d₁ d₂ e q : ℕ} (hd₁ : d₁ ∈ Dset R) (hd₂ : d₂ ∈ Dset R)
    (he : e ∣ q) (hq : 0 < q) : ((Nat.lcm (Nat.lcm d₁ d₂) e : ℕ) : ℝ) ≤ q * R ^ 4 := by
  have hD := lcm_le_of_mem hR hR hd₁ hd₂
  have he0 : 0 < e := Nat.pos_of_dvd_of_pos he hq
  have hl : Nat.lcm (Nat.lcm d₁ d₂) e ≤ Nat.lcm d₁ d₂ * e := Nat.le_of_dvd
    (Nat.mul_pos (lcm_pos_of_mem hd₁ hd₂ one_pos |> fun h => by rw [Nat.lcm_one_right] at h; exact h) he0)
    (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _))
  have heq : (e : ℝ) ≤ q := by exact_mod_cast Nat.le_of_dvd hq he
  calc ((Nat.lcm (Nat.lcm d₁ d₂) e : ℕ) : ℝ) ≤ ((Nat.lcm d₁ d₂ * e : ℕ) : ℝ) := by exact_mod_cast hl
    _ = ((Nat.lcm d₁ d₂ : ℕ) : ℝ) * e := by push_cast; ring
    _ ≤ (R ^ 2 * R ^ 2) * q := mul_le_mul hD heq (Nat.cast_nonneg _) (by positivity)
    _ = q * R ^ 4 := by ring
lemma inner_vs_int {c r Kd : ℝ} (hr : 0 < r) (hc : 3 * r ≤ c) (hK : ∀ y, |deriv fcut y| ≤ Kd)
    {w : ℂ} (hw : w ≠ 1) (hw0 : 0 ≤ w.re) {L N : ℕ} (hL : 1 ≤ L)
    (hLA : (L : ℝ) ≤ Real.exp (c - 3 * r)) (hN : Real.exp (c + 3 * r) ≤ N) :
    ‖∑ m ∈ Icc 1 (N / L), Gw c r w ((L * m : ℕ) : ℝ) -
      (1 / (L : ℂ)) * ∫ u in Real.exp (c - 3 * r)..Real.exp (c + 3 * r), Gw c r w u‖ ≤
      (‖w - 1‖ + Kd / r) * Real.exp (c + 2 * r) ^ w.re * Real.exp (-(c - 2 * r)) := by
  obtain ⟨hvar, hφ0, hφ1, hanti⟩ := Gw_hyps (c := c) hr hK hw hw0
  have hK0 : 0 ≤ Kd := le_trans (abs_nonneg _) (hK 0)
  have hM : 0 ≤ (‖w - 1‖ + Kd / r) * Real.exp (c + 2 * r) ^ w.re := by positivity
  have hLR : (0 : ℝ) < L := by exact_mod_cast hL
  have h := sum_vs_int hvar hφ0 hφ1 hanti hM (fun a b ha => continuousOn_Gw c r w ha) hLR (N / L)
  have hX : Real.exp (c + 3 * r) ≤ (L : ℝ) * (((N / L : ℕ) : ℝ) + 1) := by
    have := Nat.lt_div_mul_add (a := N) (b := L) (by omega)
    have h' : (N : ℝ) ≤ ((N / L : ℕ) : ℝ) * L + L := by exact_mod_cast this.le
    nlinarith
  rw [integral_Gw_eq hr hw hLR hLA hX] at h
  have e1 : ∑ m ∈ Icc 1 (N / L), Gw c r w ((L * m : ℕ) : ℝ) = ∑ m ∈ Icc 1 (N / L), Gw c r w ((L : ℝ) * m) := by
    apply Finset.sum_congr rfl; intro m _; push_cast; rfl
  rw [e1]
  have hLC : (L : ℂ) ≠ 0 := by exact_mod_cast (show L ≠ 0 by omega)
  have e2 : ∑ m ∈ Icc 1 (N / L), Gw c r w ((L : ℝ) * m) -
      (1 / (L : ℂ)) * ∫ u in Real.exp (c - 3 * r)..Real.exp (c + 3 * r), Gw c r w u =
      (1 / (L : ℂ)) * ((L : ℂ) * ∑ m ∈ Icc 1 (N / L), Gw c r w ((L : ℝ) * m) -
        ∫ u in Real.exp (c - 3 * r)..Real.exp (c + 3 * r), Gw c r w u) := by
    field_simp
  rw [e2, norm_mul, norm_div, norm_one, Complex.norm_natCast]
  have h' : ‖((L : ℝ) : ℂ) * ∑ m ∈ Icc 1 (N / L), Gw c r w ((L : ℝ) * m) -
      ∫ u in Real.exp (c - 3 * r)..Real.exp (c + 3 * r), Gw c r w u‖ ≤
      L * ((‖w - 1‖ + Kd / r) * Real.exp (c + 2 * r) ^ w.re) * Real.exp (-(c - 2 * r)) := h
  push_cast at h'
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hLR]
  linarith
theorem cross_same {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {R c r Kd : ℝ} (hR : 1 < R)
    (hr : 0 < r) (hc : 3 * r ≤ c) (hK : ∀ y, |deriv fcut y| ≤ Kd) {w : ℂ} (hw : w ≠ 1)
    (hw0 : 0 ≤ w.re) {N : ℕ} (hLA : q * R ^ 4 ≤ Real.exp (c - 3 * r))
    (hN : Real.exp (c + 3 * r) ≤ N) :
    ‖∑ n ∈ Icc 1 N, ((betaR R n * betaR R n : ℝ) : ℂ) * (conj (χ n) * χ n * Gw c r w n) -
      (kap q R : ℂ) * ∫ u in Real.exp (c - 3 * r)..Real.exp (c + 3 * r), Gw c r w u‖ ≤
      q * R ^ 4 * ((‖w - 1‖ + Kd / r) * Real.exp (c + 2 * r) ^ w.re * Real.exp (-(c - 2 * r))) := by
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  set J := ∫ u in Real.exp (c - 3 * r)..Real.exp (c + 3 * r), Gw c r w u
  set E := (‖w - 1‖ + Kd / r) * Real.exp (c + 2 * r) ^ w.re * Real.exp (-(c - 2 * r))
  have hE0 : 0 ≤ E := by
    have : 0 ≤ Kd := le_trans (abs_nonneg _) (hK 0)
    positivity
  have e1 : ∑ n ∈ Icc 1 N, ((betaR R n * betaR R n : ℝ) : ℂ) * (conj (χ n) * χ n * Gw c r w n) =
      ∑ n ∈ Icc 1 N, (if Nat.Coprime n q then ((betaR R n * betaR R n : ℝ) : ℂ) * Gw c r w n else 0) := by
    apply Finset.sum_congr rfl; intro n _
    rw [conj_mul_self_char]
    split_ifs <;> ring
  rw [e1, sum_coprime_expand hq]
  have hkap : (kap q R : ℂ) * J = ∑ e ∈ q.divisors, (μ e : ℂ) * ∑ d₁ ∈ Dset R, ∑ d₂ ∈ Dset R,
      ((lam R d₁ * lam R d₂ : ℝ) : ℂ) * ((1 / ((Nat.lcm (Nat.lcm d₁ d₂) e : ℕ) : ℂ)) * J) := by
    unfold kap
    push_cast
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl; intro e _
    rw [mul_assoc, Finset.sum_mul]
    congr 1
    apply Finset.sum_congr rfl; intro d₁ _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl; intro d₂ _
    ring
  rw [hkap, ← Finset.sum_sub_distrib]
  have hcard : ((Dset R).card : ℝ) ≤ R ^ 2 := card_Dset_le hR.le
  have hterm : ∀ e ∈ q.divisors, ‖(μ e : ℂ) * ∑ n ∈ Icc 1 N,
      (if e ∣ n then ((betaR R n * betaR R n : ℝ) : ℂ) * Gw c r w n else 0) -
      (μ e : ℂ) * ∑ d₁ ∈ Dset R, ∑ d₂ ∈ Dset R, ((lam R d₁ * lam R d₂ : ℝ) : ℂ) *
        ((1 / ((Nat.lcm (Nat.lcm d₁ d₂) e : ℕ) : ℂ)) * J)‖ ≤
      ((Dset R).card : ℝ) * ((Dset R).card * E) := by
    intro e he
    have he1 : 1 ≤ e := Nat.pos_of_mem_divisors he
    rw [sum_beta_dvd_F hR hR N e he1 (fun n => Gw c r w n), ← mul_sub, norm_mul,
      ← Finset.sum_sub_distrib]
    have hmu : ‖(μ e : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_intCast]; exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := e)
    have hin : ∀ d₁ ∈ Dset R, ‖∑ d₂ ∈ Dset R, ((lam R d₁ * lam R d₂ : ℝ) : ℂ) *
        ∑ m ∈ Icc 1 (N / Nat.lcm (Nat.lcm d₁ d₂) e), Gw c r w ((Nat.lcm (Nat.lcm d₁ d₂) e * m : ℕ) : ℝ) -
        ∑ d₂ ∈ Dset R, ((lam R d₁ * lam R d₂ : ℝ) : ℂ) *
          ((1 / ((Nat.lcm (Nat.lcm d₁ d₂) e : ℕ) : ℂ)) * J)‖ ≤ (Dset R).card * E := by
      intro d₁ hd₁
      rw [← Finset.sum_sub_distrib]
      refine (norm_sum_le _ _).trans ?_
      have hb : ∀ d₂ ∈ Dset R, ‖((lam R d₁ * lam R d₂ : ℝ) : ℂ) *
          ∑ m ∈ Icc 1 (N / Nat.lcm (Nat.lcm d₁ d₂) e), Gw c r w ((Nat.lcm (Nat.lcm d₁ d₂) e * m : ℕ) : ℝ) -
          ((lam R d₁ * lam R d₂ : ℝ) : ℂ) * ((1 / ((Nat.lcm (Nat.lcm d₁ d₂) e : ℕ) : ℂ)) * J)‖ ≤ E := by
        intro d₂ hd₂
        rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
        have hL1 : 1 ≤ Nat.lcm (Nat.lcm d₁ d₂) e := lcm_pos_of_mem hd₁ hd₂ he1
        have hLA' : ((Nat.lcm (Nat.lcm d₁ d₂) e : ℕ) : ℝ) ≤ Real.exp (c - 3 * r) :=
          (lcm3_le hR hd₁ hd₂ (Nat.dvd_of_mem_divisors he) hq).trans hLA
        have hv := inner_vs_int hr hc hK hw hw0 hL1 hLA' hN
        have a1 := abs_lam_le R d₁
        have a2 := abs_lam_le R d₂
        calc |lam R d₁| * |lam R d₂| * ‖∑ m ∈ Icc 1 (N / Nat.lcm (Nat.lcm d₁ d₂) e),
              Gw c r w ((Nat.lcm (Nat.lcm d₁ d₂) e * m : ℕ) : ℝ) -
              (1 / ((Nat.lcm (Nat.lcm d₁ d₂) e : ℕ) : ℂ)) * J‖ ≤ 1 * 1 * E := by gcongr
          _ = E := by ring
      refine (Finset.sum_le_sum hb).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
    have hsum := (norm_sum_le _ _).trans (Finset.sum_le_sum hin)
    rw [Finset.sum_const, nsmul_eq_mul] at hsum
    calc ‖(μ e : ℂ)‖ * _ ≤ 1 * (((Dset R).card : ℝ) * ((Dset R).card * E)) :=
          mul_le_mul hmu hsum (norm_nonneg _) zero_le_one
      _ = _ := one_mul _
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul]
  have hdiv : (q.divisors.card : ℝ) ≤ q := by exact_mod_cast Nat.card_divisors_le_self q
  have hc2 : ((Dset R).card : ℝ) * (Dset R).card ≤ R ^ 4 := by
    have : (0 : ℝ) ≤ (Dset R).card := Nat.cast_nonneg _
    nlinarith
  have h0 : (0 : ℝ) ≤ ((Dset R).card : ℝ) * (Dset R).card := by positivity
  calc (q.divisors.card : ℝ) * (((Dset R).card : ℝ) * ((Dset R).card * E))
      = (q.divisors.card : ℝ) * ((((Dset R).card : ℝ) * (Dset R).card) * E) := by ring
    _ ≤ q * (R ^ 4 * E) := by gcongr
    _ = q * R ^ 4 * E := by ring
theorem cross_diff {P₀ : ℕ} [NeZero P₀] (ψ : DirichletCharacter ℂ P₀) (hψ : ψ ≠ 1) {R c r Kd : ℝ}
    (hR : 1 < R) (hr : 0 < r) (hc : 3 * r ≤ c) (hK : ∀ y, |deriv fcut y| ≤ Kd) {w : ℂ} (hw : w ≠ 1)
    (hw0 : 0 ≤ w.re) {N : ℕ} (hN : Real.exp (c + 2 * r) + R ^ 4 ≤ N) :
    ‖∑ n ∈ Icc 1 N, ((betaR R n * betaR R n : ℝ) : ℂ) * (ψ n * Gw c r w n)‖ ≤
      R ^ 4 * (P₀ * ((‖w - 1‖ + Kd / r) * Real.exp (c + 2 * r) ^ w.re * Real.exp (-(c - 2 * r)))) := by
  obtain ⟨hvar, hφ0, hφ1, hanti⟩ := Gw_hyps (c := c) hr hK hw hw0
  set E := (‖w - 1‖ + Kd / r) * Real.exp (c + 2 * r) ^ w.re * Real.exp (-(c - 2 * r))
  have hK0 : 0 ≤ Kd := le_trans (abs_nonneg _) (hK 0)
  have hM : 0 ≤ (‖w - 1‖ + Kd / r) * Real.exp (c + 2 * r) ^ w.re := by positivity
  have hE0 : 0 ≤ E := by positivity
  have e0 : ∑ n ∈ Icc 1 N, ((betaR R n * betaR R n : ℝ) : ℂ) * (ψ n * Gw c r w n) =
      ∑ n ∈ Icc 1 N, (if 1 ∣ n then ((betaR R n * betaR R n : ℝ) : ℂ) * (ψ n * Gw c r w n) else 0) := by
    apply Finset.sum_congr rfl; intro n _; rw [if_pos (one_dvd n)]
  rw [e0, sum_beta_dvd_F hR hR N 1 le_rfl (fun n => ψ n * Gw c r w n)]
  simp only [Nat.lcm_one_right]
  have hP : ∀ k, ‖∑ m ∈ Finset.range k, ψ m‖ ≤ (P₀ : ℝ) := norm_sum_range_char_le ψ hψ
  have hinner : ∀ d₁ ∈ Dset R, ∀ d₂ ∈ Dset R,
      ‖((lam R d₁ * lam R d₂ : ℝ) : ℂ) * ∑ m ∈ Icc 1 (N / Nat.lcm d₁ d₂),
        ψ ((Nat.lcm d₁ d₂ * m : ℕ) : ZMod P₀) * Gw c r w ((Nat.lcm d₁ d₂ * m : ℕ) : ℝ)‖ ≤ P₀ * E := by
    intro d₁ hd₁ d₂ hd₂
    set D := Nat.lcm d₁ d₂
    have hD1 : 1 ≤ D := by
      have := lcm_pos_of_mem hd₁ hd₂ one_pos; rw [Nat.lcm_one_right] at this; exact this
    have hDR : (D : ℝ) ≤ R ^ 4 := by
      have := lcm_le_of_mem hR hR hd₁ hd₂; nlinarith
    set M := N / D
    have hsum : ∑ m ∈ Icc 1 M, ψ ((D * m : ℕ) : ZMod P₀) * Gw c r w ((D * m : ℕ) : ℝ) =
        ψ (D : ZMod P₀) * ∑ m ∈ Finset.range (M + 1), ψ m * Gw c r w ((D : ℝ) * m) := by
      rw [Finset.sum_range_succ', sum_Icc_eq_range_succ (fun m : ℕ =>
        ψ ((D * m : ℕ) : ZMod P₀) * Gw c r w ((D * m : ℕ) : ℝ)), mul_add, Finset.mul_sum]
      have hz : Gw c r w ((D : ℝ) * ((0 : ℕ) : ℝ)) = 0 := by
        simp only [Nat.cast_zero, mul_zero]; exact Gw_zero hr (by linarith) hw
      rw [hz, mul_zero, mul_zero, add_zero]
      apply Finset.sum_congr rfl; intro m _
      push_cast
      rw [map_mul]; ring
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, hsum, norm_mul]
    have hcs := char_sum_le hvar hφ0 hφ1 hM (s := (D : ℝ)) (by positivity) hP (M + 1)
    have hGM : Gw c r w ((D : ℝ) * ((M + 1 - 1 : ℕ) : ℝ)) = 0 := by
      apply Gw_eq_zero_of_ge hr
      have h1 := Nat.lt_div_mul_add (a := N) (b := D) (by omega)
      have h2 : (N : ℝ) < ((M : ℕ) : ℝ) * D + D := by exact_mod_cast h1
      simp only [Nat.add_sub_cancel]
      nlinarith
    rw [hGM, norm_zero, zero_add] at hcs
    have a1 := abs_lam_le R d₁
    have a2 := abs_lam_le R d₂
    have hψD : ‖ψ (D : ZMod P₀)‖ ≤ 1 := ψ.norm_le_one _
    calc |lam R d₁| * |lam R d₂| * (‖ψ (D : ZMod P₀)‖ *
          ‖∑ m ∈ Finset.range (M + 1), ψ m * Gw c r w ((D : ℝ) * m)‖)
        ≤ 1 * 1 * (1 * (P₀ * ((‖w - 1‖ + Kd / r) * Real.exp (c + 2 * r) ^ w.re *
          Real.exp (-(c - 2 * r))))) := by gcongr
      _ = P₀ * E := by ring
  refine (norm_sum_le _ _).trans ?_
  have hb : ∀ d₁ ∈ Dset R, ‖∑ d₂ ∈ Dset R, ((lam R d₁ * lam R d₂ : ℝ) : ℂ) *
      ∑ m ∈ Icc 1 (N / Nat.lcm d₁ d₂), ψ ((Nat.lcm d₁ d₂ * m : ℕ) : ZMod P₀) *
        Gw c r w ((Nat.lcm d₁ d₂ * m : ℕ) : ℝ)‖ ≤ (Dset R).card * (P₀ * E) := by
    intro d₁ hd₁
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (hinner d₁ hd₁)).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul]
  refine (Finset.sum_le_sum hb).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have hcard : ((Dset R).card : ℝ) ≤ R ^ 2 := card_Dset_le hR.le
  have hc2 : ((Dset R).card : ℝ) * (Dset R).card ≤ R ^ 4 := by
    have : (0 : ℝ) ≤ (Dset R).card := Nat.cast_nonneg _
    nlinarith
  have : 0 ≤ (P₀ : ℝ) * E := by positivity
  calc ((Dset R).card : ℝ) * ((Dset R).card * (P₀ * E))
      = (((Dset R).card : ℝ) * (Dset R).card) * (P₀ * E) := by ring
    _ ≤ R ^ 4 * (P₀ * E) := by gcongr
end Gallagher
end
section
open scoped BigOperators ComplexConjugate
open Complex Real Finset
namespace Gallagher
theorem duality {ι : Type*} (J : Finset ι) (N : Finset ℕ) (x : ℕ → ℂ) (y : ι → ℕ → ℂ)
    (w : ℕ → ℝ) (hw : ∀ n ∈ N, 0 ≤ w n) (hxw : ∀ n ∈ N, x n ≠ 0 → 0 < w n) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ j ∈ J, ∑ j' ∈ J, ‖∑ n ∈ N, (w n : ℂ) * (conj (y j n) * y j' n)‖ ≤ B) :
    ∑ j ∈ J, ‖∑ n ∈ N, x n * y j n‖ ^ 2 ≤ (∑ n ∈ N, ‖x n‖ ^ 2 / w n) * B := by
  set a : ι → ℂ := fun j => ∑ n ∈ N, x n * y j n with ha
  set S := ∑ j ∈ J, ‖a j‖ ^ 2
  set X := ∑ n ∈ N, ‖x n‖ ^ 2 / w n
  set Z : ℕ → ℂ := fun n => ∑ j ∈ J, conj (a j) * y j n
  set K : ι → ι → ℂ := fun j j' => ∑ n ∈ N, (w n : ℂ) * (conj (y j n) * y j' n)
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun j _ => sq_nonneg _
  have hX0 : 0 ≤ X := Finset.sum_nonneg fun n hn => div_nonneg (sq_nonneg _) (hw n hn)
  have hSZ : (S : ℂ) = ∑ n ∈ N, x n * Z n := by
    simp only [S, Z]
    push_cast
    have : ∀ j ∈ J, ((‖a j‖ : ℂ)) ^ 2 = conj (a j) * a j := by
      intro j _; rw [Complex.conj_mul']
    rw [Finset.sum_congr rfl this]
    simp only [ha, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro n _
    apply Finset.sum_congr rfl; intro j _
    ring
  have hCS : S ≤ Real.sqrt X * Real.sqrt (∑ n ∈ N, w n * ‖Z n‖ ^ 2) := by
    have h1 : S ≤ ∑ n ∈ N, ‖x n‖ * ‖Z n‖ := by
      have : S = ‖(S : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hS0]
      rw [this, hSZ]
      refine (norm_sum_le _ _).trans (le_of_eq ?_)
      apply Finset.sum_congr rfl; intro n _; rw [norm_mul]
    set f : ℕ → ℝ := fun n => ‖x n‖ / Real.sqrt (w n)
    set g : ℕ → ℝ := fun n => Real.sqrt (w n) * ‖Z n‖
    have hfg : ∀ n ∈ N, ‖x n‖ * ‖Z n‖ = f n * g n := by
      intro n hn
      simp only [f, g]
      by_cases hx : x n = 0
      · simp [hx]
      · have hwn := hxw n hn hx
        have hs : Real.sqrt (w n) ≠ 0 := (Real.sqrt_pos.mpr hwn).ne'
        field_simp
    rw [Finset.sum_congr rfl hfg] at h1
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq N f g
    have hf2 : ∑ n ∈ N, f n ^ 2 = X := by
      apply Finset.sum_congr rfl; intro n hn
      simp only [f]
      rw [div_pow, Real.sq_sqrt (hw n hn)]
    have hg2 : ∑ n ∈ N, g n ^ 2 = ∑ n ∈ N, w n * ‖Z n‖ ^ 2 := by
      apply Finset.sum_congr rfl; intro n hn
      simp only [g]
      rw [mul_pow, Real.sq_sqrt (hw n hn)]
    rw [hf2, hg2] at hcs
    have hsq : (∑ n ∈ N, f n * g n) ≤ Real.sqrt X * Real.sqrt (∑ n ∈ N, w n * ‖Z n‖ ^ 2) := by
      rw [← Real.sqrt_mul hX0]
      apply Real.le_sqrt_of_sq_le
      exact hcs
    exact h1.trans hsq
  have hQ : ∑ n ∈ N, w n * ‖Z n‖ ^ 2 ≤ S * B := by
    have e1 : ((∑ n ∈ N, w n * ‖Z n‖ ^ 2 : ℝ) : ℂ) = ∑ j ∈ J, ∑ j' ∈ J, a j * conj (a j') * K j j' := by
      push_cast
      have : ∀ n ∈ N, (w n : ℂ) * ((‖Z n‖ : ℂ)) ^ 2 =
          ∑ j ∈ J, ∑ j' ∈ J, (w n : ℂ) * (a j * conj (a j') * (conj (y j n) * y j' n)) := by
        intro n _
        rw [← Complex.conj_mul']
        simp only [Z, map_sum, map_mul, Complex.conj_conj, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro j _
        apply Finset.sum_congr rfl; intro j' _
        ring
      rw [Finset.sum_congr rfl this, Finset.sum_comm]
      apply Finset.sum_congr rfl; intro j _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro j' _
      simp only [K, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro n _
      ring
    have hnn : 0 ≤ ∑ n ∈ N, w n * ‖Z n‖ ^ 2 := Finset.sum_nonneg fun n hn =>
      mul_nonneg (hw n hn) (sq_nonneg _)
    have h2 : ∑ n ∈ N, w n * ‖Z n‖ ^ 2 ≤ ∑ j ∈ J, ∑ j' ∈ J, ‖a j‖ * ‖a j'‖ * ‖K j j'‖ := by
      have : ∑ n ∈ N, w n * ‖Z n‖ ^ 2 = ‖((∑ n ∈ N, w n * ‖Z n‖ ^ 2 : ℝ) : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn]
      rw [this, e1]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun j' _ => ?_))
      rw [norm_mul, norm_mul, Complex.norm_conj]
    have hKsym : ∀ j j', ‖K j' j‖ = ‖K j j'‖ := by
      intro j j'
      have : K j' j = conj (K j j') := by
        simp only [K, map_sum, map_mul, Complex.conj_conj, Complex.conj_ofReal]
        apply Finset.sum_congr rfl; intro n _; ring
      rw [this, Complex.norm_conj]
    have h3 : ∑ j ∈ J, ∑ j' ∈ J, ‖a j‖ * ‖a j'‖ * ‖K j j'‖ ≤
        ∑ j ∈ J, ∑ j' ∈ J, (‖a j‖ ^ 2 / 2 + ‖a j'‖ ^ 2 / 2) * ‖K j j'‖ := by
      apply Finset.sum_le_sum; intro j _
      apply Finset.sum_le_sum; intro j' _
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      nlinarith [sq_nonneg (‖a j‖ - ‖a j'‖)]
    have h4 : ∑ j ∈ J, ∑ j' ∈ J, (‖a j‖ ^ 2 / 2 + ‖a j'‖ ^ 2 / 2) * ‖K j j'‖ =
        (1 / 2) * ∑ j ∈ J, ‖a j‖ ^ 2 * ∑ j' ∈ J, ‖K j j'‖ +
          (1 / 2) * ∑ j' ∈ J, ‖a j'‖ ^ 2 * ∑ j ∈ J, ‖K j' j‖ := by
      simp only [add_mul, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      · apply Finset.sum_congr rfl; intro j _; apply Finset.sum_congr rfl; intro j' _; ring
      · rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro j' _; apply Finset.sum_congr rfl; intro j _
        rw [hKsym]; ring
    have h5 : ∀ j ∈ J, ‖a j‖ ^ 2 * ∑ j' ∈ J, ‖K j j'‖ ≤ ‖a j‖ ^ 2 * B :=
      fun j hj => mul_le_mul_of_nonneg_left (hB j hj) (sq_nonneg _)
    have h6 := Finset.sum_le_sum h5
    rw [← Finset.sum_mul] at h6
    have h7 : ∑ j' ∈ J, ‖a j'‖ ^ 2 * ∑ j ∈ J, ‖K j' j‖ ≤ S * B := h6
    linarith
  have hQ0 : 0 ≤ ∑ n ∈ N, w n * ‖Z n‖ ^ 2 :=
    Finset.sum_nonneg fun n hn => mul_nonneg (hw n hn) (sq_nonneg _)
  rcases eq_or_lt_of_le hS0 with h | h
  · rw [← h]; exact mul_nonneg hX0 hB0
  · have hsq : S ^ 2 ≤ X * ∑ n ∈ N, w n * ‖Z n‖ ^ 2 := by
      have := pow_le_pow_left₀ hS0 hCS 2
      rwa [mul_pow, Real.sq_sqrt hX0, Real.sq_sqrt hQ0] at this
    have h2 : S * S ≤ S * (X * B) := by
      have := mul_le_mul_of_nonneg_left hQ hX0
      nlinarith
    exact le_of_mul_le_mul_left h2 h
lemma Sbil_nonneg (R : ℝ) : 0 ≤ Sbil R R := by
  rw [Sbil_diag]
  exact Finset.sum_nonneg fun e _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
lemma sum_range_H_le {δ κ : ℝ} (hδ : 0 < δ) (hκ : 0 ≤ κ) (K : ℕ) :
    ∑ k ∈ Finset.range K, (if k = 0 then (1 : ℝ) else κ / ((k : ℝ) ^ 2 * δ ^ 2)) ≤
      1 + 2 * κ / δ ^ 2 := by
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range K) (fun k => k = 0)]
  have h0 : ∑ k ∈ (Finset.range K).filter (fun k => k = 0),
      (if k = 0 then (1 : ℝ) else κ / ((k : ℝ) ^ 2 * δ ^ 2)) ≤ 1 := by
    have hsub : (Finset.range K).filter (fun k => k = 0) ⊆ {0} := by
      intro k hk; rw [Finset.mem_filter] at hk; rw [Finset.mem_singleton]; exact hk.2
    calc _ ≤ ∑ k ∈ ({0} : Finset ℕ), (if k = 0 then (1 : ℝ) else κ / ((k : ℝ) ^ 2 * δ ^ 2)) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg hsub
          intro k _ _; split_ifs
          · norm_num
          · positivity
      _ = 1 := by simp
  have h1 : ∑ k ∈ (Finset.range K).filter (fun k => ¬k = 0),
      (if k = 0 then (1 : ℝ) else κ / ((k : ℝ) ^ 2 * δ ^ 2)) ≤ 2 * κ / δ ^ 2 := by
    have hfil : (Finset.range K).filter (fun k => ¬k = 0) = Finset.Ioo 0 K := by
      ext k; simp; omega
    rw [hfil]
    have e : ∑ k ∈ Finset.Ioo 0 K, (if k = 0 then (1 : ℝ) else κ / ((k : ℝ) ^ 2 * δ ^ 2)) =
        κ / δ ^ 2 * ∑ k ∈ Finset.Ioo 0 K, ((k : ℝ) ^ 2)⁻¹ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro k hk
      rw [Finset.mem_Ioo] at hk
      rw [if_neg (by omega)]
      have : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
      field_simp
    rw [e]
    have hs := sum_Ioo_inv_sq_le (α := ℝ) 0 K
    have : (0 : ℝ) ≤ κ / δ ^ 2 := by positivity
    calc κ / δ ^ 2 * ∑ k ∈ Finset.Ioo 0 K, ((k : ℝ) ^ 2)⁻¹ ≤ κ / δ ^ 2 * 2 := by
          gcongr; push_cast at hs; linarith
      _ = 2 * κ / δ ^ 2 := by ring
  linarith
theorem sum_separated_le (T : Finset ℝ) {δ κ : ℝ} (hδ : 0 < δ) (hκ : 0 ≤ κ)
    (hsep : ∀ t ∈ T, ∀ t' ∈ T, t ≠ t' → δ ≤ |t - t'|) (t₀ : ℝ) :
    ∑ t ∈ T, min 1 (κ / (t - t₀) ^ 2) ≤ 2 + 4 * κ / δ ^ 2 := by
  set φ : ℝ → Bool × ℕ := fun t => (decide (t₀ ≤ t), ⌊|t - t₀| / δ⌋₊)
  set H : Bool × ℕ → ℝ := fun p => if p.2 = 0 then 1 else κ / ((p.2 : ℝ) ^ 2 * δ ^ 2)
  have hinj : Set.InjOn φ T := by
    intro t ht t' ht' h
    simp only [φ, Prod.mk.injEq, decide_eq_decide] at h
    obtain ⟨hs, hk⟩ := h
    by_contra hne
    have hd := hsep t ht t' ht' hne
    set k := ⌊|t - t₀| / δ⌋₊
    have hb1 : (k : ℝ) * δ ≤ |t - t₀| ∧ |t - t₀| < ((k : ℝ) + 1) * δ := by
      have h1 := Nat.floor_le (show 0 ≤ |t - t₀| / δ by positivity)
      have h2 := Nat.lt_floor_add_one (|t - t₀| / δ)
      rw [le_div_iff₀ hδ] at h1; rw [div_lt_iff₀ hδ] at h2
      exact ⟨h1, h2⟩
    have hb2 : (k : ℝ) * δ ≤ |t' - t₀| ∧ |t' - t₀| < ((k : ℝ) + 1) * δ := by
      have h1 := Nat.floor_le (show 0 ≤ |t' - t₀| / δ by positivity)
      have h2 := Nat.lt_floor_add_one (|t' - t₀| / δ)
      rw [le_div_iff₀ hδ, ← hk] at h1; rw [div_lt_iff₀ hδ, ← hk] at h2
      exact ⟨h1, h2⟩
    have hclose : |t - t'| < δ := by
      by_cases h1 : t₀ ≤ t
      · have h2 : t₀ ≤ t' := hs.mp h1
        have e1 : |t - t₀| = t - t₀ := abs_of_nonneg (by linarith)
        have e2 : |t' - t₀| = t' - t₀ := abs_of_nonneg (by linarith)
        rw [e1] at hb1; rw [e2] at hb2
        rw [abs_lt]; constructor <;> nlinarith [hb1.1, hb1.2, hb2.1, hb2.2]
      · have h2 : ¬t₀ ≤ t' := fun h => h1 (hs.mpr h)
        push Not at h1 h2
        have e1 : |t - t₀| = t₀ - t := by rw [abs_of_neg (by linarith)]; ring
        have e2 : |t' - t₀| = t₀ - t' := by rw [abs_of_neg (by linarith)]; ring
        rw [e1] at hb1; rw [e2] at hb2
        rw [abs_lt]; constructor <;> nlinarith [hb1.1, hb1.2, hb2.1, hb2.2]
    linarith
  have hpt : ∀ t ∈ T, min 1 (κ / (t - t₀) ^ 2) ≤ H (φ t) := by
    intro t _
    simp only [H, φ]
    split_ifs with hk
    · exact min_le_left _ _
    · refine (min_le_right _ _).trans ?_
      have hk1 : (1 : ℝ) ≤ (⌊|t - t₀| / δ⌋₊ : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk
      have hf := Nat.floor_le (show 0 ≤ |t - t₀| / δ by positivity)
      rw [le_div_iff₀ hδ] at hf
      have hpos : 0 < (⌊|t - t₀| / δ⌋₊ : ℝ) ^ 2 * δ ^ 2 := by positivity
      apply div_le_div_of_nonneg_left hκ hpos
      rw [← sq_abs (t - t₀)]
      calc (⌊|t - t₀| / δ⌋₊ : ℝ) ^ 2 * δ ^ 2 = ((⌊|t - t₀| / δ⌋₊ : ℝ) * δ) ^ 2 := by ring
        _ ≤ |t - t₀| ^ 2 := pow_le_pow_left₀ (by positivity) hf 2
  have hH0 : ∀ p, 0 ≤ H p := by
    intro p; simp only [H]; split_ifs
    · norm_num
    · positivity
  calc ∑ t ∈ T, min 1 (κ / (t - t₀) ^ 2) ≤ ∑ t ∈ T, H (φ t) := Finset.sum_le_sum hpt
    _ = ∑ p ∈ T.image φ, H p := (Finset.sum_image hinj).symm
    _ ≤ ∑ p ∈ (Finset.univ : Finset Bool) ×ˢ Finset.range ((T.image φ).sup Prod.snd + 1), H p := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro p hp
          rw [Finset.mem_product]
          refine ⟨Finset.mem_univ _, Finset.mem_range.mpr (Nat.lt_succ_of_le ?_)⟩
          exact Finset.le_sup (f := Prod.snd) hp
        · intro p _ _; exact hH0 p
    _ = 2 * ∑ k ∈ Finset.range ((T.image φ).sup Prod.snd + 1),
          (if k = 0 then (1 : ℝ) else κ / ((k : ℝ) ^ 2 * δ ^ 2)) := by
        rw [Finset.sum_product]
        simp [H, Finset.sum_const]
    _ ≤ 2 * (1 + 2 * κ / δ ^ 2) := by
        gcongr
        exact sum_range_H_le hδ hκ _
    _ = 2 + 4 * κ / δ ^ 2 := by ring
theorem fcut_ge : ∃ m₀ : ℝ, 0 < m₀ ∧ ∀ y : ℝ, |y| ≤ 3 / 2 → m₀ ≤ fcut y := by
  have hK : IsCompact (Set.Icc (-(3 / 2 : ℝ)) (3 / 2)) := isCompact_Icc
  obtain ⟨y₀, hy₀, hmin⟩ := hK.exists_isMinOn (Set.nonempty_Icc.mpr (by norm_num))
    contDiff_fcut.continuous.continuousOn
  refine ⟨fcut y₀, ?_, fun y hy => hmin (by rw [Set.mem_Icc]; constructor <;> linarith [abs_le.mp hy])⟩
  unfold fcut
  apply ContDiffBump.pos_of_mem_ball
  rw [Metric.mem_ball, Real.dist_eq, sub_zero]
  have : |y₀| ≤ 3 / 2 := abs_le.mpr ⟨hy₀.1, hy₀.2⟩
  show |y₀| < 2
  linarith
end Gallagher
end
section
open scoped BigOperators ArithmeticFunction.Moebius ArithmeticFunction.zeta
open Finset Real ArithmeticFunction
namespace Gallagher
noncomputable def Seta (R η : ℝ) : ℝ :=
  ∑ d₁ ∈ Dset R, ∑ d₂ ∈ Dset R, lam R d₁ * lam R d₂ * ((Nat.lcm d₁ d₂ : ℕ) : ℝ) ^ (-1 - η)
noncomputable def yEta (R η : ℝ) (e : ℕ) : ℝ :=
  ∑ d ∈ (Dset R).filter (e ∣ ·), lam R d * (d : ℝ) ^ (-1 - η)
noncomputable def powAFr (η : ℝ) : ArithmeticFunction ℝ :=
  toArithmeticFunction (fun n : ℕ => (n : ℝ) ^ (1 + η))
noncomputable def Jeta (η : ℝ) : ArithmeticFunction ℝ := (μ : ArithmeticFunction ℝ) * powAFr η
lemma powAFr_apply {η : ℝ} {n : ℕ} (hn : n ≠ 0) : powAFr η n = (n : ℝ) ^ (1 + η) := by
  simp [powAFr, toArithmeticFunction, hn]
lemma sum_Jeta {η : ℝ} {n : ℕ} (hn : n ≠ 0) : ∑ e ∈ n.divisors, Jeta η e = (n : ℝ) ^ (1 + η) := by
  have h : Jeta η * (ζ : ArithmeticFunction ℝ) = powAFr η := by
    unfold Jeta
    rw [mul_comm (μ : ArithmeticFunction ℝ), mul_assoc, coe_moebius_mul_coe_zeta, mul_one]
  have := congrArg (fun F : ArithmeticFunction ℝ => F n) h
  simp only [coe_mul_zeta_apply] at this
  rw [this, powAFr_apply hn]
noncomputable def invPowAF (η : ℝ) : ArithmeticFunction ℝ :=
  toArithmeticFunction (fun n : ℕ => (n : ℝ) ^ (-1 - η))
lemma invPowAF_mult (η : ℝ) : (invPowAF η).IsMultiplicative := by
  refine ⟨by simp [invPowAF, toArithmeticFunction], fun {m n} _ => ?_⟩
  simp only [invPowAF, toArithmeticFunction, ArithmeticFunction.coe_mk]
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm; simp
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn; simp
  rw [if_neg (by positivity), if_neg hm.ne', if_neg hn.ne']
  push_cast
  rw [Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
lemma Jeta_eq {η : ℝ} {e : ℕ} (he : Squarefree e) :
    Jeta η e = (e : ℝ) ^ (1 + η) * ∏ p ∈ e.primeFactors, (1 - (p : ℝ) ^ (-1 - η)) := by
  have he0 : e ≠ 0 := Squarefree.ne_zero he
  have heR : (0 : ℝ) < e := by exact_mod_cast Nat.pos_of_ne_zero he0
  unfold Jeta
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun a b => (μ : ArithmeticFunction ℝ) a * powAFr η b)]
  have hprod : ∏ p ∈ e.primeFactors, (1 - (p : ℝ) ^ (-1 - η)) =
      ∑ d ∈ e.divisors, (μ d : ℝ) * (d : ℝ) ^ (-1 - η) := by
    have := IsMultiplicative.prodPrimeFactors_one_sub_of_squarefree _ (invPowAF_mult η) he
    rw [Finset.prod_congr rfl (fun p hp => by
      rw [show invPowAF η p = (p : ℝ) ^ (-1 - η) by
        simp [invPowAF, toArithmeticFunction, (Nat.prime_of_mem_primeFactors hp).ne_zero]])] at this
    rw [this]
    apply Finset.sum_congr rfl
    intro d hd
    have hd0 : d ≠ 0 := Nat.ne_of_gt (Nat.pos_of_mem_divisors hd)
    simp [invPowAF, toArithmeticFunction, hd0]
  rw [hprod, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  have hd0 : d ≠ 0 := Nat.ne_of_gt (Nat.pos_of_mem_divisors hd)
  have hdvd := Nat.dvd_of_mem_divisors hd
  have hq0 : e / d ≠ 0 := by
    have := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero he0) hdvd) (Nat.pos_of_ne_zero hd0)
    omega
  rw [intCoe_apply, powAFr_apply hq0]
  have hdR : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero hd0
  rw [Nat.cast_div hdvd hdR.ne', Real.div_rpow heR.le hdR.le]
  rw [show (-1 - η) = -(1 + η) by ring, Real.rpow_neg hdR.le]
  field_simp
lemma one_sub_rpow_le {p : ℝ} (hp : 2 ≤ p) {η : ℝ} (hη : 0 ≤ η) :
    1 - p ^ (-1 - η) ≤ p ^ η * (1 - 1 / p) := by
  have hp0 : 0 < p := by linarith
  set x := p ^ η
  have hx : 1 ≤ x := Real.one_le_rpow (by linarith) hη
  have e1 : p ^ (-1 - η) = 1 / (p * x) := by
    rw [show (-1 - η) = -(1 + η) by ring, Real.rpow_neg hp0.le, Real.rpow_add hp0, Real.rpow_one]
    simp [x, one_div]
  rw [e1]
  have hpx : 0 < p * x := by positivity
  rw [div_eq_mul_inv, div_eq_mul_inv]
  have key : (1 - x) * (1 - (1 + x) / (p * x)) ≤ 0 := by
    apply mul_nonpos_of_nonpos_of_nonneg (by linarith)
    rw [sub_nonneg, div_le_one hpx]; nlinarith
  have e2 : x * (1 - p⁻¹) - (1 - (p * x)⁻¹) = -((1 - x) * (1 - (1 + x) / (p * x))) := by
    field_simp; ring
  nlinarith
lemma Jeta_bounds {η : ℝ} (hη : 0 ≤ η) {e : ℕ} (he : Squarefree e) :
    0 ≤ Jeta η e ∧ Jeta η e ≤ (e : ℝ) ^ (2 * η) * Nat.totient e := by
  have he0 : e ≠ 0 := Squarefree.ne_zero he
  have heR : (0 : ℝ) < e := by exact_mod_cast Nat.pos_of_ne_zero he0
  rw [Jeta_eq he]
  have hpos : ∀ p ∈ e.primeFactors, 0 ≤ 1 - (p : ℝ) ^ (-1 - η) := by
    intro p hp
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt.le
    have : (p : ℝ) ^ (-1 - η) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hp1 (by linarith)
    linarith
  constructor
  · exact mul_nonneg (by positivity) (Finset.prod_nonneg hpos)
  · have h1 : ∏ p ∈ e.primeFactors, (1 - (p : ℝ) ^ (-1 - η)) ≤
        ∏ p ∈ e.primeFactors, ((p : ℝ) ^ η * (1 - 1 / p)) :=
      Finset.prod_le_prod hpos (fun p hp => one_sub_rpow_le
        (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le) hη)
    rw [Finset.prod_mul_distrib, Real.finset_prod_rpow _ _ (fun p _ => Nat.cast_nonneg p)] at h1
    have hprod : ∏ p ∈ e.primeFactors, (p : ℝ) = e := by
      rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree he]
    rw [hprod, prod_one_sub_inv_eq e he0] at h1
    calc (e : ℝ) ^ (1 + η) * ∏ p ∈ e.primeFactors, (1 - (p : ℝ) ^ (-1 - η))
        ≤ (e : ℝ) ^ (1 + η) * ((e : ℝ) ^ η * ((Nat.totient e : ℝ) / e)) := by gcongr
      _ = (e : ℝ) ^ (2 * η) * Nat.totient e := by
          rw [Real.rpow_add heR, Real.rpow_one, show 2 * η = η + η by ring, Real.rpow_add heR]
          field_simp
theorem Seta_diag (R η : ℝ) :
    Seta R η = ∑ e ∈ Dset R, Jeta η e * yEta R η e ^ 2 := by
  unfold Seta yEta
  have hD : ∀ d ∈ Dset R, 1 ≤ d := fun d hd => (Finset.mem_Icc.mp hd).1
  have step : ∀ d₁ ∈ Dset R, ∀ d₂ ∈ Dset R,
      lam R d₁ * lam R d₂ * ((Nat.lcm d₁ d₂ : ℕ) : ℝ) ^ (-1 - η) =
      ∑ e ∈ Dset R, if e ∣ d₁ ∧ e ∣ d₂ then
        Jeta η e * (lam R d₁ * (d₁ : ℝ) ^ (-1 - η)) * (lam R d₂ * (d₂ : ℝ) ^ (-1 - η)) else 0 := by
    intro d₁ h₁ d₂ h₂
    have hd₁ := hD d₁ h₁
    have hd₂ := hD d₂ h₂
    rw [← Finset.sum_filter]
    have hfil : (Dset R).filter (fun e => e ∣ d₁ ∧ e ∣ d₂) = (Nat.gcd d₁ d₂).divisors := by
      ext e
      simp only [Finset.mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
      constructor
      · rintro ⟨_, h1, h2⟩; exact ⟨⟨h1, h2⟩, (Nat.gcd_pos_of_pos_left _ (by omega)).ne'⟩
      · rintro ⟨⟨h1, h2⟩, _⟩
        refine ⟨?_, h1, h2⟩
        unfold Dset at h₁ ⊢
        rw [Finset.mem_Icc] at h₁ ⊢
        exact ⟨Nat.pos_of_dvd_of_pos h1 (by omega), le_trans (Nat.le_of_dvd (by omega) h1) h₁.2⟩
    rw [hfil, ← Finset.sum_mul, ← Finset.sum_mul]
    have hg0 : Nat.gcd d₁ d₂ ≠ 0 := (Nat.gcd_pos_of_pos_left _ (by omega)).ne'
    rw [sum_Jeta hg0]
    have h1 : (0 : ℝ) < d₁ := by exact_mod_cast hd₁
    have h2 : (0 : ℝ) < d₂ := by exact_mod_cast hd₂
    have hg : (0 : ℝ) < Nat.gcd d₁ d₂ := by exact_mod_cast Nat.pos_of_ne_zero hg0
    have hl : ((Nat.lcm d₁ d₂ : ℕ) : ℝ) = (d₁ : ℝ) * d₂ / Nat.gcd d₁ d₂ := by
      have := Nat.gcd_mul_lcm d₁ d₂
      rw [eq_div_iff hg.ne']
      have h' : ((Nat.gcd d₁ d₂ * Nat.lcm d₁ d₂ : ℕ) : ℝ) = ((d₁ * d₂ : ℕ) : ℝ) := by rw [this]
      push_cast at h'; linarith
    rw [hl, Real.div_rpow (by positivity) hg.le, Real.mul_rpow h1.le h2.le]
    rw [show (-1 - η) = -(1 + η) by ring, Real.rpow_neg hg.le, Real.rpow_neg h1.le, Real.rpow_neg h2.le]
    have : (Nat.gcd d₁ d₂ : ℝ) ^ (1 + η) ≠ 0 := by positivity
    field_simp
  rw [Finset.sum_congr rfl (fun d₁ h₁ => Finset.sum_congr rfl (step d₁ h₁))]
  have inner : ∀ d₁ ∈ Dset R, ∑ d₂ ∈ Dset R, ∑ e ∈ Dset R, (if e ∣ d₁ ∧ e ∣ d₂ then
      Jeta η e * (lam R d₁ * (d₁ : ℝ) ^ (-1 - η)) * (lam R d₂ * (d₂ : ℝ) ^ (-1 - η)) else 0) =
      ∑ e ∈ Dset R, ∑ d₂ ∈ Dset R, (if e ∣ d₁ ∧ e ∣ d₂ then
      Jeta η e * (lam R d₁ * (d₁ : ℝ) ^ (-1 - η)) * (lam R d₂ * (d₂ : ℝ) ^ (-1 - η)) else 0) :=
    fun _ _ => Finset.sum_comm
  rw [Finset.sum_congr rfl inner, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  have he : ∀ d₁ ∈ Dset R, ∑ d₂ ∈ Dset R, (if e ∣ d₁ ∧ e ∣ d₂ then
      Jeta η e * (lam R d₁ * (d₁ : ℝ) ^ (-1 - η)) * (lam R d₂ * (d₂ : ℝ) ^ (-1 - η)) else 0) =
      Jeta η e * ((if e ∣ d₁ then lam R d₁ * (d₁ : ℝ) ^ (-1 - η) else 0) *
        ∑ d₂ ∈ Dset R, if e ∣ d₂ then lam R d₂ * (d₂ : ℝ) ^ (-1 - η) else 0) := by
    intro d₁ _
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d₂ _
    by_cases h1 : e ∣ d₁ <;> by_cases h2 : e ∣ d₂
    · rw [if_pos ⟨h1, h2⟩, if_pos h1, if_pos h2]; ring
    · rw [if_neg (fun h => h2 h.2), if_neg h2]; ring
    · rw [if_neg (fun h => h1 h.1), if_neg h1]; ring
    · rw [if_neg (fun h => h1 h.1), if_neg h1]; ring
  rw [Finset.sum_congr rfl he, ← Finset.mul_sum, ← Finset.sum_mul, sq]
  simp only [Finset.sum_filter]
end Gallagher
end
section
open scoped BigOperators ArithmeticFunction.Moebius
open Real Complex ArithmeticFunction LSeries MeasureTheory Finset
namespace Gallagher
noncomputable def GtermEta (R η : ℝ) (e m : ℕ) (ξ : ℝ) : ℂ :=
  (((m : ℝ) ^ (-η) : ℝ) : ℂ) * Gterm R e m ξ
lemma norm_rpow_neg_le_one {η : ℝ} (hη : 0 ≤ η) (m : ℕ) : ‖(((m : ℝ) ^ (-η) : ℝ) : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
  rcases Nat.eq_zero_or_pos m with h | h
  · subst h
    rcases eq_or_lt_of_le hη with h0 | h0
    · subst h0; simp
    · rw [Nat.cast_zero, Real.zero_rpow (by linarith)]; norm_num
  · exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast h) (by linarith)
lemma GtermEta_eq {R η : ℝ} (hR : 1 < R) {e : ℕ} (he : 1 ≤ e) (m : ℕ) (ξ : ℝ) :
    GtermEta R η e m ξ = Fphi ξ * ((e : ℂ) ^ zR R ξ)⁻¹ * term (coprMu e) (1 + η + zR R ξ) m := by
  unfold GtermEta
  rw [Gterm_eq hR he]
  rcases Nat.eq_zero_or_pos m with h | h
  · subst h; simp
  have hm : (m : ℂ) ≠ 0 := by exact_mod_cast h.ne'
  rw [term_of_ne_zero h.ne', term_of_ne_zero h.ne']
  rw [Complex.ofReal_cpow (Nat.cast_nonneg _)]
  push_cast
  have e1 : (1 + (η : ℂ) + zR R ξ) = (η : ℂ) + (1 + zR R ξ) := by ring
  have h3 : (m : ℂ) ^ ((η : ℂ) + (1 + zR R ξ)) = (m : ℂ) ^ (η : ℂ) * (m : ℂ) ^ (1 + zR R ξ) :=
    Complex.cpow_add _ _ hm
  rw [e1, h3, Complex.cpow_neg]
  have h1 : (m : ℂ) ^ (η : ℂ) ≠ 0 := by simp [Complex.cpow_eq_zero_iff, hm]
  have h2 : (m : ℂ) ^ (1 + zR R ξ) ≠ 0 := by simp [Complex.cpow_eq_zero_iff, hm]
  field_simp
lemma integrable_GtermEta {R η : ℝ} (e m : ℕ) : Integrable (GtermEta R η e m) :=
  (integrable_Gterm (R := R) e m).const_mul _
lemma integral_norm_GtermEta_le {R η : ℝ} (hR : 1 < R) (hη : 0 ≤ η) {e : ℕ} (he : 1 ≤ e) (m : ℕ) :
    ∫ ξ, ‖GtermEta R η e m ξ‖ ≤ (∫ ξ, ‖Fphi ξ‖) * ((m : ℝ) ^ (1 + 1 / Real.log R))⁻¹ := by
  refine le_trans ?_ (integral_norm_Gterm_le hR he m)
  apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
  · exact (integrable_Gterm e m).norm
  · refine Filter.Eventually.of_forall fun ξ => ?_
    show ‖(((m : ℝ) ^ (-η) : ℝ) : ℂ) * Gterm R e m ξ‖ ≤ ‖Gterm R e m ξ‖
    rw [norm_mul]
    calc ‖(((m : ℝ) ^ (-η) : ℝ) : ℂ)‖ * ‖Gterm R e m ξ‖ ≤ 1 * ‖Gterm R e m ξ‖ :=
          mul_le_mul_of_nonneg_right (norm_rpow_neg_le_one hη m) (norm_nonneg _)
      _ = _ := one_mul _
theorem tsum_fcut_eta_eq {R η : ℝ} (hR : 1 < R) (hη : 0 ≤ η) {e : ℕ} (he : 1 ≤ e) :
    ∑' m : ℕ, (((m : ℝ) ^ (-η) : ℝ) : ℂ) *
      (coprMu e m / m * ((fcut (Real.log (e * m : ℕ) / Real.log R) : ℝ) : ℂ)) =
      ∫ ξ, Fphi ξ * ((e : ℂ) ^ zR R ξ)⁻¹ * LSeries (coprMu e) (1 + η + zR R ξ) := by
  have hlR : 0 < Real.log R := Real.log_pos hR
  have h1 : ∀ m : ℕ, (((m : ℝ) ^ (-η) : ℝ) : ℂ) *
      (coprMu e m / m * ((fcut (Real.log (e * m : ℕ) / Real.log R) : ℝ) : ℂ)) =
      ∫ ξ, GtermEta R η e m ξ := by
    intro m
    unfold GtermEta Gterm
    rw [integral_const_mul, integral_const_mul, fcut_fourier]
  simp_rw [h1]
  have hsum : Summable fun m => ∫ ξ, ‖GtermEta R η e m ξ‖ := by
    refine Summable.of_nonneg_of_le (fun m => integral_nonneg fun _ => norm_nonneg _)
      (integral_norm_GtermEta_le hR hη he) ?_
    apply Summable.mul_left
    have hpos := one_div_pos.mpr hlR
    exact Real.summable_nat_rpow_inv.mpr (by linarith)
  rw [integral_tsum_of_summable_integral_norm (fun m => integrable_GtermEta e m) hsum]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun ξ => ?_
  simp only
  simp_rw [GtermEta_eq hR he]
  rw [tsum_mul_left]
  rfl
lemma yEta_eq {R η : ℝ} (hR : 1 < R) {e : ℕ} (he : Squarefree e) :
    ((yEta R η e : ℝ) : ℂ) = (μ e : ℂ) * (((e : ℝ) ^ (-1 - η) : ℝ) : ℂ) *
      ∑' m : ℕ, (((m : ℝ) ^ (-η) : ℝ) : ℂ) *
        (coprMu e m / m * ((fcut (Real.log (e * m : ℕ) / Real.log R) : ℝ) : ℂ)) := by
  have he0 : e ≠ 0 := Squarefree.ne_zero he
  set f : ℕ → ℂ := fun d => if e ∣ d then ((lam R d * (d : ℝ) ^ (-1 - η) : ℝ) : ℂ) else 0
  have hY : ((yEta R η e : ℝ) : ℂ) = ∑' d, f d := by
    rw [tsum_eq_sum (s := Dset R)]
    · unfold yEta
      push_cast
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro d _
      simp only [f]
      split_ifs <;> push_cast <;> rfl
    · intro d hd
      simp only [f]
      split_ifs
      · rcases Nat.eq_zero_or_pos d with h0 | h0
        · subst h0; simp [lam]
        · by_contra hne
          apply hd
          apply mem_Dset_of_lam_ne hR h0
          intro hl; apply hne; rw [hl]; simp
      · rfl
  have hinj : Function.Injective (fun m : ℕ => e * m) := fun a b h => Nat.eq_of_mul_eq_mul_left
    (Nat.pos_of_ne_zero he0) h
  have hsupp : Function.support f ⊆ Set.range (fun m : ℕ => e * m) := by
    intro d hd
    simp only [Function.mem_support, f] at hd
    split_ifs at hd with h
    · obtain ⟨m, rfl⟩ := h; exact ⟨m, rfl⟩
    · exact absurd rfl hd
  rw [hY, ← hinj.tsum_eq hsupp, ← tsum_mul_left]
  congr 1
  funext m
  simp only [f, if_pos (dvd_mul_right e m)]
  rcases Nat.eq_zero_or_pos m with h0 | h0
  · subst h0; simp [lam, coprMu]
  have heR : (0 : ℝ) < e := by exact_mod_cast Nat.pos_of_ne_zero he0
  have hmR : (0 : ℝ) < m := by exact_mod_cast h0
  have hpow : ((e * m : ℕ) : ℝ) ^ (-1 - η) = (e : ℝ) ^ (-1 - η) * ((m : ℝ) ^ (-η) / m) := by
    push_cast
    rw [Real.mul_rpow heR.le hmR.le, show (-1 - η) = -η + -1 by ring, Real.rpow_add hmR,
      Real.rpow_neg_one]
    ring
  unfold lam
  rw [hpow]
  by_cases hc : Nat.Coprime m e
  · have hmu : μ (e * m) = μ e * μ m :=
      isMultiplicative_moebius.map_mul_of_coprime (Nat.Coprime.symm hc)
    unfold coprMu
    rw [if_pos hc, hmu]
    push_cast
    have : (m : ℂ) ≠ 0 := by exact_mod_cast h0.ne'
    field_simp
  · have hmu : μ (e * m) = 0 := by
      apply moebius_eq_zero_of_not_squarefree
      intro hsq
      rw [Nat.squarefree_mul_iff] at hsq
      exact hc (Nat.Coprime.symm hsq.1)
    unfold coprMu
    rw [if_neg hc, hmu]
    simp
lemma yEta_eq_zero_of_not_squarefree (R η : ℝ) {e : ℕ} (he : ¬Squarefree e) : yEta R η e = 0 := by
  unfold yEta
  apply Finset.sum_eq_zero
  intro d hd
  rw [Finset.mem_filter] at hd
  unfold lam
  rw [moebius_eq_zero_of_not_squarefree]
  · simp
  · intro hsq; exact he (hsq.squarefree_of_dvd hd.2)
theorem norm_coprMu_gen : ∃ δ : ℝ, 0 < δ ∧ ∀ e : ℕ, Squarefree e → ∀ z : ℂ, 0 < z.re →
    ‖LSeries (coprMu e) (1 + z)‖ ≤ (e : ℝ) / Nat.totient e * (2 * ‖z‖ + (1 + 1 / z.re) * (‖z‖ / δ) ^ 2) := by
  obtain ⟨δ, hδ, hsmall⟩ := norm_LSeries_mu_small
  refine ⟨δ, hδ, fun e he z hz => ?_⟩
  have he0 : e ≠ 0 := Squarefree.ne_zero he
  have hφ : (0 : ℝ) < Nat.totient e := by exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero he0)
  have hratio : (1 : ℝ) ≤ (e : ℝ) / Nat.totient e := by
    rw [le_div_iff₀ hφ, one_mul]; exact_mod_cast Nat.totient_le e
  have hre : 1 < (1 + z).re := by simp; linarith
  have hq0 : 0 ≤ (1 + 1 / z.re) * (‖z‖ / δ) ^ 2 := by
    have : 0 < 1 / z.re := by positivity
    positivity
  rcases le_or_gt ‖z‖ δ with hzδ | hzδ
  · have h1 := norm_coprMu_le he hre
    have h2 := hsmall z hz hzδ
    calc ‖LSeries (coprMu e) (1 + z)‖ ≤ (e : ℝ) / Nat.totient e * (2 * ‖z‖) :=
          h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
      _ ≤ _ := by gcongr; linarith
  · have h1 := norm_LSeries_le_one_add (norm_coprMu_le_one e) hre
    have hre' : (1 + z).re - 1 = z.re := by simp
    rw [hre'] at h1
    have hq1 : 1 < (‖z‖ / δ) ^ 2 := by
      have : 1 < ‖z‖ / δ := by rw [lt_div_iff₀ hδ]; linarith
      nlinarith
    have h3 : 1 + 1 / z.re ≤ (1 + 1 / z.re) * (‖z‖ / δ) ^ 2 := by
      have hpos : 0 < 1 / z.re := by positivity
      have : 0 < 1 + 1 / z.re := by linarith
      nlinarith
    calc ‖LSeries (coprMu e) (1 + z)‖ ≤ 1 + 1 / z.re := h1
      _ ≤ 1 * (2 * ‖z‖ + (1 + 1 / z.re) * (‖z‖ / δ) ^ 2) := by
          have := norm_nonneg z; nlinarith
      _ ≤ _ := mul_le_mul_of_nonneg_right hratio (by positivity)
theorem abs_yEta_le : ∃ CY : ℝ, 0 < CY ∧ ∀ R : ℝ, Real.exp 1 ≤ R → ∀ η : ℝ, 0 ≤ η →
    η ≤ 1 / Real.log R → ∀ e : ℕ, 1 ≤ e →
    |yEta R η e| ≤ (e : ℝ) ^ (-η) * (CY / (Nat.totient e * Real.log R)) := by
  obtain ⟨δ, hδ, hA⟩ := norm_coprMu_gen
  set CA := 8 * π + 32 * π ^ 2 / δ ^ 2
  set I2 := ∫ ξ, ‖Fphi ξ‖ * (1 + |ξ|) ^ 2
  have hI2 : 0 ≤ I2 := integral_nonneg fun ξ => by positivity
  refine ⟨CA * I2 + 1, by positivity, fun R hR η hη0 hη1 e he => ?_⟩
  have hR1 : 1 < R := lt_of_lt_of_le (by have := Real.add_one_le_exp 1; linarith) hR
  have hlR1 : 1 ≤ Real.log R := by rw [Real.le_log_iff_exp_le (by linarith)]; exact hR
  have hlR : 0 < Real.log R := by linarith
  have hφ : (0 : ℝ) < Nat.totient e := by exact_mod_cast Nat.totient_pos.mpr he
  have heR : (0 : ℝ) < e := by exact_mod_cast he
  by_cases hsq : Squarefree e
  · have hY := yEta_eq (η := η) hR1 hsq
    rw [tsum_fcut_eta_eq hR1 hη0 he] at hY
    have hpt : ∀ ξ : ℝ, ‖Fphi ξ * ((e : ℂ) ^ zR R ξ)⁻¹ * LSeries (coprMu e) (1 + η + zR R ξ)‖ ≤
        (e : ℝ) / Nat.totient e * (CA / Real.log R) * (‖Fphi ξ‖ * (1 + |ξ|) ^ 2) := by
      intro ξ
      set z := (η : ℂ) + zR R ξ
      have hzre : z.re = η + 1 / Real.log R := by simp [z, zR_re hR1]
      have hzre0 : 0 < z.re := by rw [hzre]; positivity
      have hz := norm_zR_le hR1 ξ
      have hxi : (1 : ℝ) ≤ 1 + |ξ| := by linarith [abs_nonneg ξ]
      have hpi : (1 : ℝ) ≤ 2 * π := by linarith [Real.pi_gt_three]
      have hzn : ‖z‖ ≤ 4 * π * (1 + |ξ|) / Real.log R := by
        have h1 : ‖z‖ ≤ η + ‖zR R ξ‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hη0]
        have h2 : η ≤ 2 * π * (1 + |ξ|) / Real.log R := by
          refine hη1.trans ?_
          apply div_le_div_of_nonneg_right _ hlR.le
          have := mul_le_mul hpi hxi zero_le_one (by positivity)
          linarith
        have : 4 * π * (1 + |ξ|) / Real.log R = 2 * π * (1 + |ξ|) / Real.log R +
            2 * π * (1 + |ξ|) / Real.log R := by ring
        linarith
      have hre1 : 1 + 1 / z.re ≤ 2 * Real.log R := by
        have : 1 / z.re ≤ Real.log R := by
          rw [div_le_iff₀ hzre0, hzre]
          have h1 : Real.log R * (1 / Real.log R) = 1 := by field_simp
          nlinarith [mul_nonneg hlR.le hη0]
        linarith
      have hAz := hA e hsq z hzre0
      have e1 : (1 : ℂ) + η + zR R ξ = 1 + z := by simp [z]; ring
      rw [e1, norm_mul, norm_mul]
      have hcp := norm_cpow_zR_inv_le hR1 ξ (show e ≠ 0 by omega)
      have hbound : 2 * ‖z‖ + (1 + 1 / z.re) * (‖z‖ / δ) ^ 2 ≤ CA * (1 + |ξ|) ^ 2 / Real.log R := by
        have hz0 := norm_nonneg z
        have t1 : 2 * ‖z‖ ≤ 8 * π * (1 + |ξ|) ^ 2 / Real.log R := by
          have hx2 : 1 + |ξ| ≤ (1 + |ξ|) ^ 2 := by nlinarith
          have h4 : 4 * π * (1 + |ξ|) ≤ 4 * π * (1 + |ξ|) ^ 2 :=
            mul_le_mul_of_nonneg_left hx2 (by positivity)
          calc 2 * ‖z‖ ≤ 2 * (4 * π * (1 + |ξ|) / Real.log R) := by linarith
            _ ≤ 2 * (4 * π * (1 + |ξ|) ^ 2 / Real.log R) := by gcongr
            _ = 8 * π * (1 + |ξ|) ^ 2 / Real.log R := by ring
        have t2 : (‖z‖ / δ) ^ 2 ≤ (4 * π * (1 + |ξ|) / Real.log R / δ) ^ 2 := by
          gcongr
        have t3 : (1 + 1 / z.re) * (‖z‖ / δ) ^ 2 ≤ 2 * Real.log R * (4 * π * (1 + |ξ|) / Real.log R / δ) ^ 2 :=
          mul_le_mul hre1 t2 (by positivity) (by positivity)
        have t4 : 2 * Real.log R * (4 * π * (1 + |ξ|) / Real.log R / δ) ^ 2 =
            32 * π ^ 2 / δ ^ 2 * (1 + |ξ|) ^ 2 / Real.log R := by field_simp; ring
        have t5 : CA * (1 + |ξ|) ^ 2 / Real.log R =
            8 * π * (1 + |ξ|) ^ 2 / Real.log R + 32 * π ^ 2 / δ ^ 2 * (1 + |ξ|) ^ 2 / Real.log R := by
          simp only [CA]; ring
        linarith
      calc ‖Fphi ξ‖ * ‖((e : ℂ) ^ zR R ξ)⁻¹‖ * ‖LSeries (coprMu e) (1 + z)‖
          ≤ ‖Fphi ξ‖ * 1 * ((e : ℝ) / Nat.totient e * (CA * (1 + |ξ|) ^ 2 / Real.log R)) := by
            gcongr
            exact hAz.trans (mul_le_mul_of_nonneg_left hbound (by positivity))
        _ = (e : ℝ) / Nat.totient e * (CA / Real.log R) * (‖Fphi ξ‖ * (1 + |ξ|) ^ 2) := by ring
    have hnorm : ‖∫ ξ, Fphi ξ * ((e : ℂ) ^ zR R ξ)⁻¹ * LSeries (coprMu e) (1 + η + zR R ξ)‖ ≤
        (e : ℝ) / Nat.totient e * (CA / Real.log R) * I2 := by
      refine (norm_integral_le_of_norm_le ((integrable_Fphi_weight 2 le_rfl).const_mul _)
        (Filter.Eventually.of_forall hpt)).trans (le_of_eq ?_)
      rw [integral_const_mul]
    have hYn : |yEta R η e| = ‖((yEta R η e : ℝ) : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs]
    rw [hYn, hY, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg heR.le _)]
    have hmu : ‖(μ e : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_intCast]; exact_mod_cast abs_moebius_le_one (n := e)
    have he1 : (e : ℝ) ^ (-1 - η) = (e : ℝ) ^ (-η) / e := by
      rw [show (-1 - η) = -η + -1 by ring, Real.rpow_add heR, Real.rpow_neg_one]; ring
    rw [he1]
    have hpw : 0 ≤ (e : ℝ) ^ (-η) := Real.rpow_nonneg heR.le _
    calc ‖(μ e : ℂ)‖ * ((e : ℝ) ^ (-η) / e) * ‖∫ ξ, Fphi ξ * ((e : ℂ) ^ zR R ξ)⁻¹ *
          LSeries (coprMu e) (1 + η + zR R ξ)‖
        ≤ 1 * ((e : ℝ) ^ (-η) / e) * ((e : ℝ) / Nat.totient e * (CA / Real.log R) * I2) := by
          gcongr
      _ = (e : ℝ) ^ (-η) * (CA * I2 / (Nat.totient e * Real.log R)) := by field_simp
      _ ≤ (e : ℝ) ^ (-η) * ((CA * I2 + 1) / (Nat.totient e * Real.log R)) := by
          gcongr; linarith
  · rw [yEta_eq_zero_of_not_squarefree R η hsq, abs_zero]
    positivity
theorem Seta_le : ∃ CS : ℝ, 0 < CS ∧ ∀ R : ℝ, Real.exp 1 ≤ R → ∀ η : ℝ, 0 ≤ η →
    η ≤ 1 / Real.log R → Seta R η ≤ CS / Real.log R := by
  obtain ⟨CY, hCY, hY⟩ := abs_yEta_le
  refine ⟨12 * CY ^ 2, by positivity, fun R hR η hη0 hη1 => ?_⟩
  have hR1 : 1 < R := lt_of_lt_of_le (by have := Real.add_one_le_exp 1; linarith) hR
  have hlR1 : 1 ≤ Real.log R := by rw [Real.le_log_iff_exp_le (by linarith)]; exact hR
  have hlR : 0 < Real.log R := by linarith
  rw [Seta_diag]
  have hterm : ∀ e ∈ Dset R, Jeta η e * yEta R η e ^ 2 ≤
      CY ^ 2 / Real.log R ^ 2 * (1 / (Nat.totient e : ℝ)) := by
    intro e he
    have he1 : 1 ≤ e := (Finset.mem_Icc.mp he).1
    have hφ : (0 : ℝ) < Nat.totient e := by exact_mod_cast Nat.totient_pos.mpr he1
    have heR : (0 : ℝ) < e := by exact_mod_cast he1
    by_cases hsq : Squarefree e
    · obtain ⟨hJ0, hJ1⟩ := Jeta_bounds hη0 hsq
      have h := hY R hR η hη0 hη1 e he1
      have h2 : yEta R η e ^ 2 ≤ ((e : ℝ) ^ (-η) * (CY / (Nat.totient e * Real.log R))) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
      have hcancel : (e : ℝ) ^ (2 * η) * ((e : ℝ) ^ (-η)) ^ 2 = 1 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul heR.le, ← Real.rpow_add heR]
        ring_nf; simp
      calc Jeta η e * yEta R η e ^ 2
          ≤ ((e : ℝ) ^ (2 * η) * Nat.totient e) *
            ((e : ℝ) ^ (-η) * (CY / (Nat.totient e * Real.log R))) ^ 2 :=
            mul_le_mul hJ1 h2 (sq_nonneg _) (by positivity)
        _ = ((e : ℝ) ^ (2 * η) * ((e : ℝ) ^ (-η)) ^ 2) * (CY ^ 2 / Real.log R ^ 2 *
            (1 / (Nat.totient e : ℝ))) := by field_simp
        _ = _ := by rw [hcancel, one_mul]
    · rw [yEta_eq_zero_of_not_squarefree R η hsq]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
      positivity
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.mul_sum]
  have hsum := sum_inv_totient_le ⌊R ^ 2⌋₊
  have hfl : Real.log (⌊R ^ 2⌋₊ : ℝ) ≤ 2 * Real.log R := by
    have h1 : (1 : ℝ) ≤ ⌊R ^ 2⌋₊ := by exact_mod_cast Nat.le_floor (by push_cast; nlinarith)
    calc Real.log (⌊R ^ 2⌋₊ : ℝ) ≤ Real.log (R ^ 2) :=
          Real.log_le_log (by linarith) (Nat.floor_le (by positivity))
      _ = 2 * Real.log R := by rw [Real.log_pow]; push_cast; ring
  have hD : Dset R = Finset.Icc 1 ⌊R ^ 2⌋₊ := rfl
  rw [hD]
  have h3 : ∑ e ∈ Finset.Icc 1 ⌊R ^ 2⌋₊, 1 / (Nat.totient e : ℝ) ≤ 12 * Real.log R := by linarith
  calc CY ^ 2 / Real.log R ^ 2 * ∑ e ∈ Finset.Icc 1 ⌊R ^ 2⌋₊, 1 / (Nat.totient e : ℝ)
      ≤ CY ^ 2 / Real.log R ^ 2 * (12 * Real.log R) := by gcongr
    _ = 12 * CY ^ 2 / Real.log R := by field_simp
lemma abs_betaR_le (R : ℝ) (hR : 1 < R) (n : ℕ) : |betaR R n| ≤ (Dset R).card := by
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h; simp [betaR]
  rw [betaR_eq_sum hR h.ne']
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have : ∀ d ∈ Dset R, |(if d ∣ n then lam R d else 0)| ≤ 1 := by
    intro d _; split_ifs
    · exact abs_lam_le R d
    · simp
  refine (Finset.sum_le_sum this).trans ?_
  simp
lemma zeta_real_le {η : ℝ} (hη : 0 < η) :
    ∑' m : ℕ, (m : ℝ) ^ (-1 - η) ≤ 1 + 1 / η := by
  have hs : Summable fun m : ℕ => (m : ℝ) ^ (-1 - η) := Real.summable_nat_rpow.mpr (by linarith)
  rw [hs.tsum_eq_zero_add]
  rw [Nat.cast_zero, Real.zero_rpow (by linarith), zero_add]
  refine Real.tsum_le_of_sum_range_le (fun n => by positivity) fun N => ?_
  have := sum_rpow_le (σ := 1 + η) (by linarith) N
  have e : (1 + η) - 1 = η := by ring
  rw [e] at this
  convert this using 2 with n
  push_cast; ring_nf
lemma tsum_beta_sq_eq {R η : ℝ} (hR : 1 < R) (hη : 0 < η) :
    ∑' n : ℕ, betaR R n ^ 2 * (n : ℝ) ^ (-1 - η) = (∑' m : ℕ, (m : ℝ) ^ (-1 - η)) * Seta R η := by
  have hs : Summable fun m : ℕ => (m : ℝ) ^ (-1 - η) := Real.summable_nat_rpow.mpr (by linarith)
  have hpt : ∀ n : ℕ, betaR R n ^ 2 * (n : ℝ) ^ (-1 - η) = ∑ d₁ ∈ Dset R, ∑ d₂ ∈ Dset R,
      (if Nat.lcm d₁ d₂ ∣ n then lam R d₁ * lam R d₂ * (n : ℝ) ^ (-1 - η) else 0) := by
    intro n
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h
      rw [Nat.cast_zero, Real.zero_rpow (by linarith)]
      simp
    · rw [sq, betaR_mul_eq hR hR h.ne', Finset.sum_mul]
      apply Finset.sum_congr rfl; intro d₁ _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl; intro d₂ _
      split_ifs <;> ring
  simp_rw [hpt]
  have hsum1 : ∀ d₁ ∈ Dset R, ∀ d₂ ∈ Dset R, Summable fun n : ℕ =>
      (if Nat.lcm d₁ d₂ ∣ n then lam R d₁ * lam R d₂ * (n : ℝ) ^ (-1 - η) else 0) := by
    intro d₁ _ d₂ _
    refine Summable.of_norm_bounded hs (fun n => ?_)
    split_ifs
    · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
      have a1 := abs_lam_le R d₁
      have a2 := abs_lam_le R d₂
      have : 0 ≤ (n : ℝ) ^ (-1 - η) := Real.rpow_nonneg (Nat.cast_nonneg _) _
      calc |lam R d₁| * |lam R d₂| * (n : ℝ) ^ (-1 - η) ≤ 1 * 1 * (n : ℝ) ^ (-1 - η) := by gcongr
        _ = _ := by ring
    · simp; positivity
  rw [Summable.tsum_finsetSum (fun d₁ hd₁ => summable_sum fun d₂ hd₂ => hsum1 d₁ hd₁ d₂ hd₂)]
  unfold Seta
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro d₁ hd₁
  rw [Summable.tsum_finsetSum (fun d₂ hd₂ => hsum1 d₁ hd₁ d₂ hd₂), Finset.mul_sum]
  apply Finset.sum_congr rfl; intro d₂ hd₂
  set D := Nat.lcm d₁ d₂
  have hD1 : 1 ≤ D := by
    have := lcm_pos_of_mem hd₁ hd₂ one_pos; rw [Nat.lcm_one_right] at this; exact this
  have hDR : (0 : ℝ) < D := by exact_mod_cast hD1
  have hinj : Function.Injective (fun m : ℕ => D * m) := fun a b h => Nat.eq_of_mul_eq_mul_left hD1 h
  have hsupp : Function.support (fun n : ℕ =>
      (if D ∣ n then lam R d₁ * lam R d₂ * (n : ℝ) ^ (-1 - η) else 0)) ⊆ Set.range (fun m : ℕ => D * m) := by
    intro n hn
    simp only [Function.mem_support] at hn
    split_ifs at hn with h
    · obtain ⟨m, rfl⟩ := h; exact ⟨m, rfl⟩
    · exact absurd rfl hn
  rw [← hinj.tsum_eq hsupp]
  simp only [dvd_mul_right, if_true]
  have e : ∀ m : ℕ, lam R d₁ * lam R d₂ * ((D * m : ℕ) : ℝ) ^ (-1 - η) =
      lam R d₁ * lam R d₂ * (D : ℝ) ^ (-1 - η) * (m : ℝ) ^ (-1 - η) := by
    intro m; push_cast; rw [Real.mul_rpow hDR.le (Nat.cast_nonneg _)]; ring
  simp_rw [e]
  rw [tsum_mul_left]
  ring
theorem sum_beta_sq_div_rankin : ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, Real.exp 1 ≤ R → ∀ U Y : ℕ,
    ∑ n ∈ Ioc U Y, betaR R n ^ 2 / n ≤ C * Real.exp (Real.log Y / Real.log R) := by
  obtain ⟨CS, hCS, hS⟩ := Seta_le
  refine ⟨2 * CS, by positivity, fun R hR U Y => ?_⟩
  have hR1 : 1 < R := lt_of_lt_of_le (by have := Real.add_one_le_exp 1; linarith) hR
  have hlR1 : 1 ≤ Real.log R := by rw [Real.le_log_iff_exp_le (by linarith)]; exact hR
  have hlR : 0 < Real.log R := by linarith
  set η := 1 / Real.log R with hηdef
  have hη : 0 < η := by positivity
  have hSeta := hS R hR η hη.le le_rfl
  have hSeta0 : 0 ≤ Seta R η := by
    rw [Seta_diag]
    apply Finset.sum_nonneg
    intro e he
    by_cases hsq : Squarefree e
    · exact mul_nonneg (Jeta_bounds hη.le hsq).1 (sq_nonneg _)
    · rw [yEta_eq_zero_of_not_squarefree R η hsq]; simp
  rcases Nat.eq_zero_or_pos Y with hY | hY
  · subst hY; simp; positivity
  have hYR : (1 : ℝ) ≤ Y := by exact_mod_cast hY
  have hs : Summable fun n : ℕ => betaR R n ^ 2 * (n : ℝ) ^ (-1 - η) := by
    refine Summable.of_norm_bounded ((Real.summable_nat_rpow.mpr (by linarith : -1 - η < -1)).mul_left
      (((Dset R).card : ℝ) ^ 2)) (fun n => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _),
      abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
    have h1 := abs_betaR_le R hR1 n
    have h2 : betaR R n ^ 2 ≤ ((Dset R).card : ℝ) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    exact mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hpt : ∀ n ∈ Ioc U Y, betaR R n ^ 2 / n ≤ (Y : ℝ) ^ η * (betaR R n ^ 2 * (n : ℝ) ^ (-1 - η)) := by
    intro n hn
    rw [Finset.mem_Ioc] at hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hnY : (n : ℝ) ≤ Y := by exact_mod_cast hn.2
    have hb := sq_nonneg (betaR R n)
    have e : (n : ℝ) ^ (-1 - η) = (n : ℝ) ^ (-η) / n := by
      rw [show (-1 - η) = -η + -1 by ring, Real.rpow_add hn0, Real.rpow_neg_one]; ring
    rw [e]
    have h1 : (Y : ℝ) ^ η * (n : ℝ) ^ (-η) ≥ 1 := by
      rw [Real.rpow_neg hn0.le, ← div_eq_mul_inv, ge_iff_le, one_le_div (by positivity)]
      exact Real.rpow_le_rpow hn0.le hnY hη.le
    have : betaR R n ^ 2 / n = betaR R n ^ 2 / n * 1 := by ring
    rw [this]
    have h2 : 0 ≤ betaR R n ^ 2 / n := by positivity
    calc betaR R n ^ 2 / n * 1 ≤ betaR R n ^ 2 / n * ((Y : ℝ) ^ η * (n : ℝ) ^ (-η)) :=
          mul_le_mul_of_nonneg_left h1 h2
      _ = _ := by ring
  calc ∑ n ∈ Ioc U Y, betaR R n ^ 2 / n
      ≤ ∑ n ∈ Ioc U Y, (Y : ℝ) ^ η * (betaR R n ^ 2 * (n : ℝ) ^ (-1 - η)) := Finset.sum_le_sum hpt
    _ = (Y : ℝ) ^ η * ∑ n ∈ Ioc U Y, betaR R n ^ 2 * (n : ℝ) ^ (-1 - η) := by rw [Finset.mul_sum]
    _ ≤ (Y : ℝ) ^ η * ∑' n : ℕ, betaR R n ^ 2 * (n : ℝ) ^ (-1 - η) := by
        gcongr
        exact hs.sum_le_tsum _ (fun n _ => mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    _ = (Y : ℝ) ^ η * ((∑' m : ℕ, (m : ℝ) ^ (-1 - η)) * Seta R η) := by rw [tsum_beta_sq_eq hR1 hη]
    _ ≤ (Y : ℝ) ^ η * ((1 + 1 / η) * (CS / Real.log R)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul (zeta_real_le hη) hSeta hSeta0 (by positivity)
    _ ≤ (Y : ℝ) ^ η * (2 * CS) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have h1 : 1 + 1 / η = 1 + Real.log R := by rw [hηdef, one_div_one_div]
        rw [h1, mul_div_assoc', div_le_iff₀ hlR]
        nlinarith
    _ = 2 * CS * Real.exp (Real.log Y / Real.log R) := by
        rw [Real.rpow_def_of_pos (by linarith), hηdef]; ring_nf
end Gallagher
end
section
open scoped BigOperators ComplexConjugate
open Complex Real Finset
namespace Gallagher
abbrev Pt := (Σ r : ℕ, DirichletCharacter ℂ r) × ℂ
lemma conj_natCast_cpow (n : ℕ) (z : ℂ) : conj ((n : ℂ) ^ z) = (n : ℂ) ^ (conj z) := by
  rw [Complex.cpow_conj _ _ (by rw [Complex.natCast_arg]; exact Real.pi_ne_zero.symm),
    Complex.conj_natCast]
noncomputable def winSq (c r : ℝ) (n : ℕ) : ℝ := Real.sqrt (fcut ((Real.log n - c) / r))
noncomputable def yv (c r : ℝ) (p : Pt) (n : ℕ) : ℂ :=
  p.1.2 (n : ZMod p.1.1) * (n : ℂ) ^ (1 - p.2) * ((winSq c r n : ℝ) : ℂ)
noncomputable def xv (R₁ R₂ c r : ℝ) (U Y : ℕ) (n : ℕ) : ℂ :=
  if n ∈ Ioc U Y then ((betaR R₁ n * betaR R₂ n : ℝ) : ℂ) / ((n : ℂ) * ((winSq c r n : ℝ) : ℂ)) else 0
noncomputable def wv (R₁ : ℝ) (n : ℕ) : ℝ := betaR R₁ n ^ 2 / n
lemma sum_xv_yv {R₁ R₂ c r : ℝ} {U Y N : ℕ} (hsub : Ioc U Y ⊆ Icc 1 N)
    (hwin : ∀ n ∈ Ioc U Y, 0 < winSq c r n) (p : Pt) :
    ∑ n ∈ Icc 1 N, xv R₁ R₂ c r U Y n * yv c r p n =
      ∑ n ∈ Ioc U Y, ((betaR R₁ n * betaR R₂ n : ℝ) : ℂ) * (p.1.2 (n : ZMod p.1.1) * (n : ℂ) ^ (-p.2)) := by
  rw [← Finset.sum_subset hsub]
  · apply Finset.sum_congr rfl
    intro n hn
    have hn0 : (n : ℂ) ≠ 0 := by
      rw [Finset.mem_Ioc] at hn; exact_mod_cast (show n ≠ 0 by omega)
    have hw : ((winSq c r n : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (hwin n hn).ne'
    unfold xv yv
    rw [if_pos hn, Complex.cpow_sub _ _ hn0, Complex.cpow_one, Complex.cpow_neg]
    field_simp
  · intro n _ hn
    unfold xv
    rw [if_neg hn, zero_mul]
lemma wv_yv_eq {R₁ c r : ℝ} (p p' : Pt) (n : ℕ) :
    ((wv R₁ n : ℝ) : ℂ) * (conj (yv c r p n) * yv c r p' n) =
      ((betaR R₁ n * betaR R₁ n : ℝ) : ℂ) * (conj (p.1.2 (n : ZMod p.1.1)) * p'.1.2 (n : ZMod p'.1.1) *
        Gw c r (2 - conj p.2 - p'.2) n) := by
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h; simp [wv, betaR]
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast h.ne'
  unfold wv yv Gw
  rw [map_mul, map_mul, conj_natCast_cpow, Complex.conj_ofReal]
  have hsq : ((winSq c r n : ℝ) : ℂ) * ((winSq c r n : ℝ) : ℂ) =
      ((fcut ((Real.log n - c) / r) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul]; unfold winSq
    rw [Real.mul_self_sqrt (fcut_nonneg _)]
  have hpow : (n : ℂ) ^ (conj (1 - p.2)) * (n : ℂ) ^ (1 - p'.2) =
      (n : ℂ) * (n : ℂ) ^ (2 - conj p.2 - p'.2 - 1) := by
    rw [← Complex.cpow_add _ _ hn0]
    conv_lhs => rw [show conj (1 - p.2) + (1 - p'.2) = 1 + (2 - conj p.2 - p'.2 - 1) by simp; ring]
    rw [Complex.cpow_add _ _ hn0, Complex.cpow_one]
  have e1 : conj (p.1.2 (n : ZMod p.1.1)) * (n : ℂ) ^ (conj (1 - p.2)) * ((winSq c r n : ℝ) : ℂ) *
      (p'.1.2 (n : ZMod p'.1.1) * (n : ℂ) ^ (1 - p'.2) * ((winSq c r n : ℝ) : ℂ)) =
      conj (p.1.2 (n : ZMod p.1.1)) * p'.1.2 (n : ZMod p'.1.1) *
        ((n : ℂ) ^ (conj (1 - p.2)) * (n : ℂ) ^ (1 - p'.2)) *
        (((winSq c r n : ℝ) : ℂ) * ((winSq c r n : ℝ) : ℂ)) := by ring
  rw [e1, hpow, hsq]
  push_cast
  field_simp
lemma sum_xv_sq_le {R₁ R₂ c r m₀ : ℝ} (hm₀ : 0 < m₀) {U Y N : ℕ} (hsub : Ioc U Y ⊆ Icc 1 N)
    (hwin : ∀ n ∈ Ioc U Y, m₀ ≤ fcut ((Real.log n - c) / r)) :
    ∑ n ∈ Icc 1 N, ‖xv R₁ R₂ c r U Y n‖ ^ 2 / wv R₁ n ≤
      (1 / m₀) * ∑ n ∈ Ioc U Y, betaR R₂ n ^ 2 / n := by
  rw [← Finset.sum_subset hsub (f := fun n => ‖xv R₁ R₂ c r U Y n‖ ^ 2 / wv R₁ n)]
  · rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro n hn
    have hn0 : (0 : ℝ) < n := by rw [Finset.mem_Ioc] at hn; exact_mod_cast (show 0 < n by omega)
    have hΨ : m₀ ≤ fcut ((Real.log n - c) / r) := hwin n hn
    have hΨ0 : 0 < fcut ((Real.log n - c) / r) := lt_of_lt_of_le hm₀ hΨ
    have hx : xv R₁ R₂ c r U Y n =
        (((betaR R₁ n * betaR R₂ n) / (n * winSq c r n) : ℝ) : ℂ) := by
      unfold xv; rw [if_pos hn]; push_cast; rfl
    rw [hx, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    unfold wv
    by_cases hb : betaR R₁ n = 0
    · simp [hb]; positivity
    · have hs : (winSq c r n) ^ 2 = fcut ((Real.log n - c) / r) := by
        unfold winSq; rw [Real.sq_sqrt (fcut_nonneg _)]
      have hws : 0 < winSq c r n := by unfold winSq; exact Real.sqrt_pos.mpr hΨ0
      have key : ((betaR R₁ n * betaR R₂ n) / (n * winSq c r n)) ^ 2 / (betaR R₁ n ^ 2 / n) =
          (1 / fcut ((Real.log n - c) / r)) * (betaR R₂ n ^ 2 / n) := by
        rw [div_pow, mul_pow, mul_pow, hs]
        field_simp
      rw [key]
      exact mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le hm₀ hΨ) (by positivity)
  · intro n _ hn
    unfold xv
    rw [if_neg hn]; simp
theorem count_core {R₁ R₂ c r : ℝ} {U Y N : ℕ} (hsub : Ioc U Y ⊆ Icc 1 N)
    (hwin : ∀ n ∈ Ioc U Y, 0 < winSq c r n) (P : Finset Pt)
    (hdet : ∀ p ∈ P, 1 / 2 ≤ ‖∑ n ∈ Ioc U Y, ((betaR R₁ n * betaR R₂ n : ℝ) : ℂ) *
      (p.1.2 (n : ZMod p.1.1) * (n : ℂ) ^ (-p.2))‖)
    {B : ℝ} (hB0 : 0 ≤ B)
    (hrow : ∀ p ∈ P, ∑ p' ∈ P, ‖∑ n ∈ Icc 1 N, ((wv R₁ n : ℝ) : ℂ) *
      (conj (yv c r p n) * yv c r p' n)‖ ≤ B) :
    (P.card : ℝ) / 4 ≤ (∑ n ∈ Icc 1 N, ‖xv R₁ R₂ c r U Y n‖ ^ 2 / wv R₁ n) * B := by
  have hdual := duality P (Icc 1 N) (xv R₁ R₂ c r U Y) (yv c r) (wv R₁)
    (fun n _ => by unfold wv; positivity)
    (fun n hn hx => by
      unfold xv at hx
      split_ifs at hx with h
      · unfold wv
        have hb : betaR R₁ n ≠ 0 := by intro h0; apply hx; simp [h0]
        have hn0 : (0 : ℝ) < n := by rw [Finset.mem_Ioc] at h; exact_mod_cast (show 0 < n by omega)
        positivity
      · exact absurd rfl hx) hB0 hrow
  refine le_trans ?_ hdual
  have hlow : ∀ p ∈ P, (1 : ℝ) / 4 ≤ ‖∑ n ∈ Icc 1 N, xv R₁ R₂ c r U Y n * yv c r p n‖ ^ 2 := by
    intro p hp
    rw [sum_xv_yv hsub hwin p]
    have := hdet p hp
    nlinarith
  calc (P.card : ℝ) / 4 = ∑ p ∈ P, (1 : ℝ) / 4 := by rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ _ := Finset.sum_le_sum hlow
end Gallagher
end
section
open scoped BigOperators ComplexConjugate Interval
open Complex Real Finset
namespace Gallagher
def PtOK (Q T : ℕ) (a : ℝ) (p : Pt) : Prop :=
  1 ≤ p.1.1 ∧ p.1.1 ≤ Q ∧ p.1.2.IsPrimitive ∧ 1 - a ≤ p.2.re ∧ p.2.re < 1 ∧ |p.2.im| ≤ T
lemma w_props {a : ℝ} (ha : a ≤ 1 / 4) {ρ ρ' : ℂ} (h1 : 1 - a ≤ ρ.re) (h2 : ρ.re < 1)
    (h1' : 1 - a ≤ ρ'.re) (h2' : ρ'.re < 1) :
    0 < (2 - conj ρ - ρ').re ∧ (2 - conj ρ - ρ').re ≤ 2 * a ∧ (2 - conj ρ - ρ') ≠ 1 ∧
      (2 - conj ρ - ρ') ≠ 0 ∧ |ρ.im - ρ'.im| ≤ ‖2 - conj ρ - ρ'‖ := by
  have hre : (2 - conj ρ - ρ').re = 2 - ρ.re - ρ'.re := by simp
  have him : (2 - conj ρ - ρ').im = ρ.im - ρ'.im := by simp
  refine ⟨by rw [hre]; linarith, by rw [hre]; linarith, fun h => ?_, fun h => ?_, ?_⟩
  · have := congrArg Complex.re h; rw [hre] at this; simp at this; linarith
  · have := congrArg Complex.re h; rw [hre] at this; simp at this; linarith
  · rw [← him]; exact Complex.abs_im_le_norm _
lemma norm_w_sub_one_le {T : ℝ} {ρ ρ' : ℂ} (h2 : ρ.re < 1) (h2' : ρ'.re < 1) (h0 : 0 ≤ ρ.re)
    (h0' : 0 ≤ ρ'.re) (hT : |ρ.im| ≤ T) (hT' : |ρ'.im| ≤ T) :
    ‖2 - conj ρ - ρ' - 1‖ ≤ 3 + 2 * T := by
  have e : (2 - conj ρ - ρ' - 1) = 1 - conj ρ - ρ' := by ring
  rw [e]
  have hρ : ‖ρ‖ ≤ 1 + T := by
    refine (Complex.norm_le_abs_re_add_abs_im ρ).trans ?_
    rw [abs_of_nonneg h0]; linarith
  have hρ' : ‖ρ'‖ ≤ 1 + T := by
    refine (Complex.norm_le_abs_re_add_abs_im ρ').trans ?_
    rw [abs_of_nonneg h0']; linarith
  calc ‖1 - conj ρ - ρ'‖ ≤ ‖1 - conj ρ‖ + ‖ρ'‖ := norm_sub_le _ _
    _ ≤ ‖(1 : ℂ)‖ + ‖conj ρ‖ + ‖ρ'‖ := by gcongr; exact norm_sub_le _ _
    _ ≤ 3 + 2 * T := by rw [norm_one, Complex.norm_conj]; linarith
lemma exp_rpow_le {x y b : ℝ} (hx : 0 ≤ x) (hy : y ≤ b) : Real.exp x ^ y ≤ Real.exp (b * x) := by
  rw [← Real.exp_mul]; apply Real.exp_le_exp.mpr; nlinarith
noncomputable def Emax (T a c r Kd : ℝ) : ℝ :=
  (3 + 2 * T + Kd / r) * Real.exp (2 * a * (c + 2 * r)) * Real.exp (-(c - 2 * r))
lemma E_le_Emax {T a c r Kd : ℝ} (hr : 0 < r) (hc : 3 * r ≤ c) (hK0 : 0 ≤ Kd) {w : ℂ}
    (hw1 : ‖w - 1‖ ≤ 3 + 2 * T) (hw0 : 0 ≤ w.re) (hwa : w.re ≤ 2 * a) :
    (‖w - 1‖ + Kd / r) * Real.exp (c + 2 * r) ^ w.re * Real.exp (-(c - 2 * r)) ≤ Emax T a c r Kd := by
  unfold Emax
  have h1 : Real.exp (c + 2 * r) ^ w.re ≤ Real.exp (2 * a * (c + 2 * r)) :=
    exp_rpow_le (by linarith) hwa
  have h2 : 0 ≤ Real.exp (c + 2 * r) ^ w.re := Real.rpow_nonneg (Real.exp_pos _).le _
  have h3 : 0 ≤ 3 + 2 * T := le_trans (norm_nonneg _) hw1
  have h4 : 0 ≤ Kd / r := div_nonneg hK0 hr.le
  have h5 : 0 ≤ 3 + 2 * T + Kd / r := by linarith
  gcongr
lemma cross_pair_same_triv {Q T : ℕ} {a R₁ c r Kd : ℝ} (ha : a ≤ 1 / 4) (hR₁ : 1 < R₁) (hr : 0 < r)
    (hc : 3 * r ≤ c) (hK : ∀ y, |deriv fcut y| ≤ Kd ∧ |deriv (deriv fcut) y| ≤ Kd) {N : ℕ}
    (hLA : Q * R₁ ^ 4 ≤ Real.exp (c - 3 * r)) (hN : Real.exp (c + 3 * r) ≤ N) {p p' : Pt}
    (hp : PtOK Q T a p) (hp' : PtOK Q T a p') (hpp : p.1 = p'.1) :
    ‖∑ n ∈ Icc 1 N, ((wv R₁ n : ℝ) : ℂ) * (conj (yv c r p n) * yv c r p' n)‖ ≤
      Sbil R₁ R₁ * (Real.exp (2 * a * (c + 3 * r)) * (6 * r)) + Q * R₁ ^ 4 * Emax T a c r Kd := by
  obtain ⟨hq1, hqQ, hprim, hre1, hre2, him⟩ := hp
  obtain ⟨hq1', hqQ', hprim', hre1', hre2', him'⟩ := hp'
  have hK0 : 0 ≤ Kd := le_trans (abs_nonneg _) (hK 0).1
  obtain ⟨hw0, hwa, hw1, hwne, hwim⟩ := w_props ha hre1 hre2 hre1' hre2'
  set w := 2 - conj p.2 - p'.2
  haveI : NeZero p.1.1 := ⟨by omega⟩
  simp_rw [wv_yv_eq]
  have hsame : ∀ n : ℕ, conj (p.1.2 (n : ZMod p.1.1)) * p'.1.2 (n : ZMod p'.1.1) =
      conj (p.1.2 (n : ZMod p.1.1)) * p.1.2 (n : ZMod p.1.1) := by
    intro n; rw [hpp]
  simp_rw [hsame]
  have hqR : ((p.1.1 : ℕ) : ℝ) * R₁ ^ 4 ≤ Real.exp (c - 3 * r) :=
    le_trans (by gcongr) hLA
  have hcs := cross_same p.1.2 hR₁ hr hc (fun y => (hK y).1) hw1 hw0.le hqR hN
  set J := ∫ u in Real.exp (c - 3 * r)..Real.exp (c + 3 * r), Gw c r w u
  obtain ⟨hk0, hk1⟩ := kap_bounds (Nat.pos_of_ne_zero (NeZero.ne p.1.1)) hR₁ (q := p.1.1)
  have hJ := (norm_integral_Gw_le hr hc hK hwne hw1 hw0.le).1
  have hJ' : ‖J‖ ≤ Real.exp (2 * a * (c + 3 * r)) * (6 * r) :=
    hJ.trans (mul_le_mul_of_nonneg_right (exp_rpow_le (by linarith) hwa) (by positivity))
  have hE := E_le_Emax (T := T) hr hc hK0
    (norm_w_sub_one_le hre2 hre2' (by linarith) (by linarith) him him') hw0.le hwa
  calc ‖∑ n ∈ Icc 1 N, ((betaR R₁ n * betaR R₁ n : ℝ) : ℂ) *
        (conj (p.1.2 (n : ZMod p.1.1)) * p.1.2 (n : ZMod p.1.1) * Gw c r w n)‖
      ≤ ‖(kap p.1.1 R₁ : ℂ) * J‖ + ((p.1.1 : ℕ) : ℝ) * R₁ ^ 4 *
          ((‖w - 1‖ + Kd / r) * Real.exp (c + 2 * r) ^ w.re * Real.exp (-(c - 2 * r))) := by
        have := norm_sub_norm_le (∑ n ∈ Icc 1 N, ((betaR R₁ n * betaR R₁ n : ℝ) : ℂ) *
          (conj (p.1.2 (n : ZMod p.1.1)) * p.1.2 (n : ZMod p.1.1) * Gw c r w n)) ((kap p.1.1 R₁ : ℂ) * J)
        linarith
    _ ≤ Sbil R₁ R₁ * (Real.exp (2 * a * (c + 3 * r)) * (6 * r)) + Q * R₁ ^ 4 * Emax T a c r Kd := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hk0]
        have hqQR : ((p.1.1 : ℕ) : ℝ) ≤ Q := by exact_mod_cast hqQ
        have hEw : 0 ≤ (‖w - 1‖ + Kd / r) * Real.exp (c + 2 * r) ^ w.re * Real.exp (-(c - 2 * r)) := by
          have := Real.rpow_nonneg (Real.exp_pos (c + 2 * r)).le w.re
          positivity
        have hR4 : (0 : ℝ) ≤ R₁ ^ 4 := by positivity
        exact add_le_add (mul_le_mul hk1 hJ' (norm_nonneg _) (Sbil_nonneg _))
          (mul_le_mul (mul_le_mul_of_nonneg_right hqQR hR4) hE hEw (by positivity))
lemma cross_pair_same {Q T : ℕ} {a R₁ c r Kd : ℝ} (ha : a ≤ 1 / 4) (hR₁ : 1 < R₁) (hr : 0 < r)
    (hc : 3 * r ≤ c) (hK : ∀ y, |deriv fcut y| ≤ Kd ∧ |deriv (deriv fcut) y| ≤ Kd) {N : ℕ}
    (hLA : Q * R₁ ^ 4 ≤ Real.exp (c - 3 * r)) (hN : Real.exp (c + 3 * r) ≤ N) {p p' : Pt}
    (hp : PtOK Q T a p) (hp' : PtOK Q T a p') (hpp : p.1 = p'.1) (hγ : p.2.im ≠ p'.2.im) :
    ‖∑ n ∈ Icc 1 N, ((wv R₁ n : ℝ) : ℂ) * (conj (yv c r p n) * yv c r p' n)‖ ≤
      Sbil R₁ R₁ * (Real.exp (2 * a * (c + 3 * r)) * (6 * r) *
        min 1 (Kd / r ^ 2 / (p'.2.im - p.2.im) ^ 2)) + Q * R₁ ^ 4 * Emax T a c r Kd := by
  obtain ⟨hq1, hqQ, hprim, hre1, hre2, him⟩ := hp
  obtain ⟨hq1', hqQ', hprim', hre1', hre2', him'⟩ := hp'
  have hK0 : 0 ≤ Kd := le_trans (abs_nonneg _) (hK 0).1
  obtain ⟨hw0, hwa, hw1, hwne, hwim⟩ := w_props ha hre1 hre2 hre1' hre2'
  set w := 2 - conj p.2 - p'.2
  haveI : NeZero p.1.1 := ⟨by omega⟩
  simp_rw [wv_yv_eq]
  have hsame : ∀ n : ℕ, conj (p.1.2 (n : ZMod p.1.1)) * p'.1.2 (n : ZMod p'.1.1) =
      conj (p.1.2 (n : ZMod p.1.1)) * p.1.2 (n : ZMod p.1.1) := by
    intro n; rw [hpp]
  simp_rw [hsame]
  have hqR : ((p.1.1 : ℕ) : ℝ) * R₁ ^ 4 ≤ Real.exp (c - 3 * r) :=
    le_trans (by gcongr) hLA
  have hcs := cross_same p.1.2 hR₁ hr hc (fun y => (hK y).1) hw1 hw0.le hqR hN
  set J := ∫ u in Real.exp (c - 3 * r)..Real.exp (c + 3 * r), Gw c r w u
  obtain ⟨hk0, hk1⟩ := kap_bounds (Nat.pos_of_ne_zero (NeZero.ne p.1.1)) hR₁ (q := p.1.1)
  obtain ⟨hJa, hJb⟩ := norm_integral_Gw_le hr hc hK hwne hw1 hw0.le
  have hX : Real.exp (c + 3 * r) ^ w.re ≤ Real.exp (2 * a * (c + 3 * r)) := exp_rpow_le (by linarith) hwa
  have hX0 : 0 ≤ Real.exp (c + 3 * r) ^ w.re := Real.rpow_nonneg (Real.exp_pos _).le _
  have hΔ : 0 < (p'.2.im - p.2.im) ^ 2 := by
    have : p'.2.im - p.2.im ≠ 0 := sub_ne_zero.mpr (Ne.symm hγ)
    positivity
  have hwn : (p'.2.im - p.2.im) ^ 2 ≤ ‖w‖ ^ 2 := by
    rw [← sq_abs, abs_sub_comm]; exact pow_le_pow_left₀ (abs_nonneg _) hwim 2
  have hJ' : ‖J‖ ≤ Real.exp (2 * a * (c + 3 * r)) * (6 * r) * min 1 (Kd / r ^ 2 / (p'.2.im - p.2.im) ^ 2) := by
    rcases le_total 1 (Kd / r ^ 2 / (p'.2.im - p.2.im) ^ 2) with hm | hm
    · rw [min_eq_left hm, mul_one]
      exact hJa.trans (mul_le_mul_of_nonneg_right hX (by positivity))
    · rw [min_eq_right hm]
      have h1 : Real.exp (c + 3 * r) ^ w.re * (6 * Kd / r) / ‖w‖ ^ 2 ≤
          Real.exp (2 * a * (c + 3 * r)) * (6 * Kd / r) / (p'.2.im - p.2.im) ^ 2 := by
        gcongr
      refine hJb.trans (h1.trans (le_of_eq ?_))
      field_simp
  have hE := E_le_Emax (T := T) hr hc hK0
    (norm_w_sub_one_le hre2 hre2' (by linarith) (by linarith) him him') hw0.le hwa
  calc ‖∑ n ∈ Icc 1 N, ((betaR R₁ n * betaR R₁ n : ℝ) : ℂ) *
        (conj (p.1.2 (n : ZMod p.1.1)) * p.1.2 (n : ZMod p.1.1) * Gw c r w n)‖
      ≤ ‖(kap p.1.1 R₁ : ℂ) * J‖ + ((p.1.1 : ℕ) : ℝ) * R₁ ^ 4 *
          ((‖w - 1‖ + Kd / r) * Real.exp (c + 2 * r) ^ w.re * Real.exp (-(c - 2 * r))) := by
        have := norm_sub_norm_le (∑ n ∈ Icc 1 N, ((betaR R₁ n * betaR R₁ n : ℝ) : ℂ) *
          (conj (p.1.2 (n : ZMod p.1.1)) * p.1.2 (n : ZMod p.1.1) * Gw c r w n)) ((kap p.1.1 R₁ : ℂ) * J)
        linarith
    _ ≤ _ := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hk0]
        have hqQR : ((p.1.1 : ℕ) : ℝ) ≤ Q := by exact_mod_cast hqQ
        have hEw : 0 ≤ (‖w - 1‖ + Kd / r) * Real.exp (c + 2 * r) ^ w.re * Real.exp (-(c - 2 * r)) := by
          have := Real.rpow_nonneg (Real.exp_pos (c + 2 * r)).le w.re
          positivity
        have hR4 : (0 : ℝ) ≤ R₁ ^ 4 := by positivity
        exact add_le_add (mul_le_mul hk1 hJ' (norm_nonneg _) (Sbil_nonneg _))
          (mul_le_mul (mul_le_mul_of_nonneg_right hqQR hR4) hE hEw (by positivity))
lemma cross_pair_diff {Q T : ℕ} {a R₁ c r Kd : ℝ} (ha : a ≤ 1 / 4) (hR₁ : 1 < R₁) (hr : 0 < r)
    (hc : 3 * r ≤ c) (hK : ∀ y, |deriv fcut y| ≤ Kd ∧ |deriv (deriv fcut) y| ≤ Kd) {N : ℕ}
    (hN : Real.exp (c + 2 * r) + R₁ ^ 4 ≤ N) {p p' : Pt}
    (hp : PtOK Q T a p) (hp' : PtOK Q T a p') (hpp : p.1 ≠ p'.1) :
    ‖∑ n ∈ Icc 1 N, ((wv R₁ n : ℝ) : ℂ) * (conj (yv c r p n) * yv c r p' n)‖ ≤
      R₁ ^ 4 * ((Q : ℝ) * Q) * Emax T a c r Kd := by
  obtain ⟨hq1, hqQ, hprim, hre1, hre2, him⟩ := hp
  obtain ⟨hq1', hqQ', hprim', hre1', hre2', him'⟩ := hp'
  have hK0 : 0 ≤ Kd := le_trans (abs_nonneg _) (hK 0).1
  obtain ⟨hw0, hwa, hw1, hwne, hwim⟩ := w_props ha hre1 hre2 hre1' hre2'
  haveI : NeZero p.1.1 := ⟨by omega⟩
  haveI : NeZero p'.1.1 := ⟨by omega⟩
  simp_rw [wv_yv_eq]
  set w := 2 - conj p.2 - p'.2
  have hψ := prodChar_ne_one p.1.2 p'.1.2 hprim hprim' hpp
  have hrw : ∀ n : ℕ, conj (p.1.2 (n : ZMod p.1.1)) * p'.1.2 (n : ZMod p'.1.1) * Gw c r w n =
      prodChar p.1.2 p'.1.2 n * Gw c r w n := by
    intro n; rw [prodChar_apply]
  simp_rw [hrw]
  have hcd := cross_diff (prodChar p.1.2 p'.1.2) hψ hR₁ hr hc (fun y => (hK y).1) hw1 hw0.le hN
  have hE := E_le_Emax (T := T) hr hc hK0
    (norm_w_sub_one_le hre2 hre2' (by linarith) (by linarith) him him') hw0.le hwa
  refine hcd.trans ?_
  have hPQ : (((p.1.1 * p'.1.1 : ℕ)) : ℝ) ≤ (Q : ℝ) * Q := by
    push_cast; exact mul_le_mul (by exact_mod_cast hqQ) (by exact_mod_cast hqQ') (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hE0 : 0 ≤ (‖w - 1‖ + Kd / r) * Real.exp (c + 2 * r) ^ w.re * Real.exp (-(c - 2 * r)) := by
    have := Real.rpow_nonneg (Real.exp_pos (c + 2 * r)).le w.re
    positivity
  calc R₁ ^ 4 * (((p.1.1 * p'.1.1 : ℕ) : ℝ) * ((‖w - 1‖ + Kd / r) * Real.exp (c + 2 * r) ^ w.re *
        Real.exp (-(c - 2 * r))))
      ≤ R₁ ^ 4 * (((Q : ℝ) * Q) * Emax T a c r Kd) := by gcongr
    _ = _ := by ring
theorem row_bound {Q T : ℕ} {a R₁ c r Kd : ℝ} (ha : a ≤ 1 / 4) (hR₁ : 1 < R₁) (hr : 0 < r)
    (hc : 3 * r ≤ c) (hK : ∀ y, |deriv fcut y| ≤ Kd ∧ |deriv (deriv fcut) y| ≤ Kd) {N : ℕ}
    (hLA : Q * R₁ ^ 4 ≤ Real.exp (c - 3 * r)) (hN : Real.exp (c + 3 * r) ≤ N)
    (hN2 : Real.exp (c + 2 * r) + R₁ ^ 4 ≤ N) (P : Finset Pt) (hP : ∀ p ∈ P, PtOK Q T a p)
    {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ p ∈ P, ∀ p' ∈ P, p ≠ p' → p.1 = p'.1 → δ ≤ |p.2.im - p'.2.im|) {p : Pt} (hp : p ∈ P) :
    ∑ p' ∈ P, ‖∑ n ∈ Icc 1 N, ((wv R₁ n : ℝ) : ℂ) * (conj (yv c r p n) * yv c r p' n)‖ ≤
      Sbil R₁ R₁ * (Real.exp (2 * a * (c + 3 * r)) * (6 * r)) * (3 + 4 * (Kd / r ^ 2) / δ ^ 2) +
        P.card * (((Q : ℝ) + Q * Q) * R₁ ^ 4 * Emax T a c r Kd) := by
  classical
  have hK0 : 0 ≤ Kd := le_trans (abs_nonneg _) (hK 0).1
  set X := Sbil R₁ R₁ * (Real.exp (2 * a * (c + 3 * r)) * (6 * r))
  set E := Emax T a c r Kd
  set κ := Kd / r ^ 2
  have hX0 : 0 ≤ X := mul_nonneg (Sbil_nonneg _) (by positivity)
  have hE0 : 0 ≤ E := by
    unfold E Emax
    have h3 : 0 ≤ 3 + 2 * (T : ℝ) := by positivity
    have h4 : 0 ≤ Kd / r := div_nonneg hK0 hr.le
    have : 0 ≤ 3 + 2 * (T : ℝ) + Kd / r := by linarith
    positivity
  have hκ0 : 0 ≤ κ := by positivity
  set K : Pt → ℝ := fun p' => ‖∑ n ∈ Icc 1 N, ((wv R₁ n : ℝ) : ℂ) * (conj (yv c r p n) * yv c r p' n)‖
  rw [← Finset.sum_filter_add_sum_filter_not P (fun p' => p'.1 = p.1)]
  set F := P.filter (fun p' => p'.1 = p.1)
  set G : Pt → ℝ := fun p' => if p' = p then 1 else min 1 (κ / (p'.2.im - p.2.im) ^ 2)
  have hsame : ∀ p' ∈ F, K p' ≤ X * G p' + Q * R₁ ^ 4 * E := by
    intro p' hp'
    rw [Finset.mem_filter] at hp'
    by_cases hpp : p' = p
    · subst hpp
      simp only [G, if_pos rfl, mul_one, K]
      exact cross_pair_same_triv ha hR₁ hr hc hK hLA hN (hP _ hp) (hP _ hp) rfl
    · simp only [G, if_neg hpp, K]
      have hγ : p.2.im ≠ p'.2.im := by
        intro h
        have := hsep p hp p' hp'.1 (Ne.symm hpp) hp'.2.symm
        rw [h, sub_self, abs_zero] at this; linarith
      have := cross_pair_same ha hR₁ hr hc hK hLA hN (hP _ hp) (hP _ hp'.1) hp'.2.symm hγ
      calc _ ≤ _ := this
        _ = X * min 1 (κ / (p'.2.im - p.2.im) ^ 2) + Q * R₁ ^ 4 * E := by simp only [X, κ, E]; ring
  have hdiff : ∀ p' ∈ P.filter (fun p' => ¬p'.1 = p.1), K p' ≤ R₁ ^ 4 * ((Q : ℝ) * Q) * E := by
    intro p' hp'
    rw [Finset.mem_filter] at hp'
    exact cross_pair_diff ha hR₁ hr hc hK hN2 (hP _ hp) (hP _ hp'.1) (fun h => hp'.2 h.symm)
  have hG : ∑ p' ∈ F, G p' ≤ 3 + 4 * κ / δ ^ 2 := by
    have hpF : p ∈ F := Finset.mem_filter.mpr ⟨hp, rfl⟩
    rw [← Finset.add_sum_erase F G hpF]
    simp only [G, if_pos rfl]
    have hS : ∑ p' ∈ F.erase p, (if p' = p then (1 : ℝ) else min 1 (κ / (p'.2.im - p.2.im) ^ 2)) =
        ∑ p' ∈ F.erase p, min 1 (κ / (p'.2.im - p.2.im) ^ 2) := by
      apply Finset.sum_congr rfl; intro p' hp'
      rw [if_neg (Finset.ne_of_mem_erase hp')]
    rw [hS]
    have hinj : Set.InjOn (fun p' : Pt => p'.2.im) (F.erase p) := by
      intro x hx y hy hxy
      by_contra hne
      have hx' := Finset.mem_filter.mp (Finset.mem_of_mem_erase hx)
      have hy' := Finset.mem_filter.mp (Finset.mem_of_mem_erase hy)
      have := hsep x hx'.1 y hy'.1 hne (hx'.2.trans hy'.2.symm)
      simp only at hxy
      rw [hxy, sub_self, abs_zero] at this; linarith
    rw [← Finset.sum_image (f := fun t => min 1 (κ / (t - p.2.im) ^ 2)) hinj]
    have hsepT : ∀ t ∈ (F.erase p).image (fun p' : Pt => p'.2.im), ∀ t' ∈ (F.erase p).image
        (fun p' : Pt => p'.2.im), t ≠ t' → δ ≤ |t - t'| := by
      intro t ht t' ht' hne
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ht
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp ht'
      have hx' := Finset.mem_filter.mp (Finset.mem_of_mem_erase hx)
      have hy' := Finset.mem_filter.mp (Finset.mem_of_mem_erase hy)
      have hxy : x ≠ y := by intro h; apply hne; rw [h]
      exact hsep x hx'.1 y hy'.1 hxy (hx'.2.trans hy'.2.symm)
    have := sum_separated_le _ hδ hκ0 hsepT p.2.im
    linarith
  have h1 : ∑ p' ∈ F, K p' ≤ X * (3 + 4 * κ / δ ^ 2) + F.card * (Q * R₁ ^ 4 * E) := by
    refine (Finset.sum_le_sum hsame).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    gcongr
  have h2 : ∑ p' ∈ P.filter (fun p' => ¬p'.1 = p.1), K p' ≤
      (P.filter (fun p' => ¬p'.1 = p.1)).card * (R₁ ^ 4 * ((Q : ℝ) * Q) * E) := by
    refine (Finset.sum_le_sum hdiff).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
  have hcF : (F.card : ℝ) ≤ P.card := by exact_mod_cast Finset.card_filter_le _ _
  have hcG : ((P.filter (fun p' => ¬p'.1 = p.1)).card : ℝ) ≤ P.card := by
    exact_mod_cast Finset.card_filter_le _ _
  have hQ0 : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
  have hR4 : (0 : ℝ) ≤ R₁ ^ 4 := by positivity
  have t1 : (F.card : ℝ) * (Q * R₁ ^ 4 * E) ≤ P.card * (Q * R₁ ^ 4 * E) :=
    mul_le_mul_of_nonneg_right hcF (by positivity)
  have t2 : ((P.filter (fun p' => ¬p'.1 = p.1)).card : ℝ) * (R₁ ^ 4 * ((Q : ℝ) * Q) * E) ≤
      P.card * (R₁ ^ 4 * ((Q : ℝ) * Q) * E) := mul_le_mul_of_nonneg_right hcG (by positivity)
  have e : (P.card : ℝ) * (((Q : ℝ) + Q * Q) * R₁ ^ 4 * E) =
      P.card * (Q * R₁ ^ 4 * E) + P.card * (R₁ ^ 4 * ((Q : ℝ) * Q) * E) := by ring
  have e2 : X * (3 + 4 * κ / δ ^ 2) = X * (3 + 4 * (Kd / r ^ 2) / δ ^ 2) := rfl
  linarith
end Gallagher
end
section
open scoped BigOperators ComplexConjugate
open Complex Real Finset
namespace Gallagher
theorem detect_point {p : Pt} (hq : 1 ≤ p.1.1) (hprim : p.1.2.IsPrimitive) (hzero : Lfun p.1.2 p.2 = 0)
    (hρ1 : p.2 ≠ 1) (hσ1 : 1 / 2 ≤ p.2.re) (hσ2 : p.2.re ≤ 2) {R₁ R₂ : ℝ} (h1 : 1 < R₁) (h2 : 1 < R₂)
    {Y : ℕ} (hY : 4 * (p.1.1 : ℝ) * (R₁ ^ 2 * R₂ ^ 2) ≤ Y) (hY2 : ⌊R₂⌋₊ ≤ Y)
    (hζ : p.1.1 = 1 → (Y : ℝ) ^ (1 - p.2.re) * |Sbil R₁ R₂| / ‖p.2 - 1‖ ≤ 1 / 4)
    (hD : R₁ ^ 2 * R₂ ^ 2 * (32 * p.1.1 * (3 * ‖p.2‖ + 1)) * (Y : ℝ) ^ (-p.2.re) ≤ 1 / 4) :
    1 / 2 ≤ ‖∑ n ∈ Ioc ⌊R₂⌋₊ Y, ((betaR R₁ n * betaR R₂ n : ℝ) : ℂ) *
      (p.1.2 (n : ZMod p.1.1) * (n : ℂ) ^ (-p.2))‖ := by
  haveI : NeZero p.1.1 := ⟨by omega⟩
  have hdet := detector p.1.2 hprim hzero hρ1 hσ1 hσ2 h1 h2 hY
  rw [sum_Icc_split p.1.2 h1 h2 hY2] at hdet
  have herr : (if p.1.1 = 1 then (Y : ℝ) ^ (1 - p.2.re) * |Sbil R₁ R₂| / ‖p.2 - 1‖ else 0) ≤ 1 / 4 := by
    split_ifs with h
    · exact hζ h
    · norm_num
  have hb : ‖1 + ∑ n ∈ Ioc ⌊R₂⌋₊ Y, ((betaR R₁ n * betaR R₂ n : ℝ) : ℂ) *
      (p.1.2 (n : ZMod p.1.1) * (n : ℂ) ^ (-p.2))‖ ≤ 1 / 2 := by linarith
  have := norm_sub_norm_le (1 : ℂ) (-(∑ n ∈ Ioc ⌊R₂⌋₊ Y, ((betaR R₁ n * betaR R₂ n : ℝ) : ℂ) *
      (p.1.2 (n : ZMod p.1.1) * (n : ℂ) ^ (-p.2))))
  rw [sub_neg_eq_add, norm_neg, norm_one] at this
  linarith
lemma exp_mul_log {B : ℝ} (hB : 0 < B) (m : ℕ) : Real.exp (m * Real.log B) = B ^ m := by
  rw [← Real.exp_log (pow_pos hB m), Real.log_pow]
lemma log_ge_one_of_ge_four {B : ℝ} (hB : 4 ≤ B) : 1 ≤ Real.log B := by
  rw [Real.le_log_iff_exp_le (by linarith)]
  have := Real.exp_one_lt_d9; linarith
lemma num_detD {B : ℝ} (hB : 4 ≤ B) {q : ℝ} (hq0 : 0 ≤ q) (hq : q ≤ B) {ρ : ℂ} (hρ : ‖ρ‖ ≤ 1 + B)
    {σ : ℝ} (hσ1 : 249 / 250 ≤ σ) (hσ2 : σ ≤ 1) (hρσ : ρ.re = σ) {Y : ℕ} (hY : B ^ 250 / 2 ≤ Y) :
    B ^ 2 * (B ^ 100) ^ 2 * (32 * q * (3 * ‖ρ‖ + 1)) * (Y : ℝ) ^ (-ρ.re) ≤ 1 / 4 := by
  rw [hρσ]
  have hB0 : 0 < B := by linarith
  have hY0 : 0 < (Y : ℝ) := lt_of_lt_of_le (by positivity) hY
  have h1 : (Y : ℝ) ^ (-σ) ≤ (B ^ 250 / 2) ^ (-σ) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) hY (by linarith)
  have h2 : (B ^ 250 / 2) ^ (-σ) = (B ^ 250) ^ (-σ) * 2 ^ σ := by
    rw [Real.div_rpow (by positivity) (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    field_simp
  have h3 : (2 : ℝ) ^ σ ≤ 2 := by
    calc (2 : ℝ) ^ σ ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hσ2
      _ = 2 := Real.rpow_one 2
  have h4 : (B ^ 250) ^ (-σ) ≤ B ^ (-249 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hB0.le]
    apply Real.rpow_le_rpow_of_exponent_le (by linarith)
    push_cast; linarith
  have hYb : (Y : ℝ) ^ (-σ) ≤ 2 * B ^ (-249 : ℝ) := by
    have h5 : 0 ≤ (B ^ 250) ^ (-σ) := by positivity
    calc (Y : ℝ) ^ (-σ) ≤ (B ^ 250) ^ (-σ) * 2 ^ σ := h1.trans (le_of_eq h2)
      _ ≤ B ^ (-249 : ℝ) * 2 := mul_le_mul h4 h3 (by positivity) (by positivity)
      _ = 2 * B ^ (-249 : ℝ) := by ring
  have h6 : 3 * ‖ρ‖ + 1 ≤ 4 * B := by linarith
  have h7 : 32 * q * (3 * ‖ρ‖ + 1) ≤ 128 * B ^ 2 := by
    have : 0 ≤ 3 * ‖ρ‖ + 1 := by positivity
    nlinarith
  have hcomb : B ^ 2 * (B ^ 100) ^ 2 * (128 * B ^ 2) * (2 * B ^ (-249 : ℝ)) = 256 * B ^ (-45 : ℝ) := by
    have : B ^ 2 * (B ^ 100) ^ 2 * B ^ 2 = B ^ (204 : ℝ) := by
      rw [show (204 : ℝ) = ((204 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
    calc B ^ 2 * (B ^ 100) ^ 2 * (128 * B ^ 2) * (2 * B ^ (-249 : ℝ))
        = 256 * ((B ^ 2 * (B ^ 100) ^ 2 * B ^ 2) * B ^ (-249 : ℝ)) := by ring
      _ = 256 * B ^ (-45 : ℝ) := by
          rw [this, ← Real.rpow_add hB0]; norm_num
  have h8 : B ^ (-45 : ℝ) ≤ 1 / 1024 := by
    rw [Real.rpow_neg hB0.le, ← one_div]
    apply one_div_le_one_div_of_le (by norm_num)
    have : (4 : ℝ) ^ (45 : ℝ) ≤ B ^ (45 : ℝ) := Real.rpow_le_rpow (by norm_num) hB (by norm_num)
    have h45 : (4 : ℝ) ^ (45 : ℝ) = 4 ^ (45 : ℕ) := by
      rw [show (45 : ℝ) = ((45 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [h45] at this
    nlinarith [this]
  have hpos1 : 0 ≤ B ^ 2 * (B ^ 100) ^ 2 := by positivity
  have hY0' : 0 ≤ (Y : ℝ) ^ (-σ) := by positivity
  calc B ^ 2 * (B ^ 100) ^ 2 * (32 * q * (3 * ‖ρ‖ + 1)) * (Y : ℝ) ^ (-σ)
      ≤ B ^ 2 * (B ^ 100) ^ 2 * (128 * B ^ 2) * (2 * B ^ (-249 : ℝ)) := by gcongr
    _ = 256 * B ^ (-45 : ℝ) := hcomb
    _ ≤ 1 / 4 := by linarith
lemma exp_real_mul_log {B : ℝ} (hB : 0 < B) (m : ℝ) : Real.exp (m * Real.log B) = B ^ m := by
  rw [Real.rpow_def_of_pos hB, mul_comm]
lemma num_Ypow {B A σ : ℝ} (hB : 4 ≤ B) {Y : ℕ} (hY1 : 1 ≤ Y) (hYB : (Y : ℝ) ≤ B ^ 250)
    (hσ1 : 1 - A / Real.log B ≤ σ) (hσ2 : σ ≤ 1) :
    (Y : ℝ) ^ (1 - σ) ≤ Real.exp (250 * A) := by
  have hB0 : 0 < B := by linarith
  have hL := log_ge_one_of_ge_four hB
  have hY0 : (0 : ℝ) < Y := by exact_mod_cast hY1
  calc (Y : ℝ) ^ (1 - σ) ≤ (B ^ 250) ^ (1 - σ) := Real.rpow_le_rpow hY0.le hYB (by linarith)
    _ = Real.exp (250 * Real.log B * (1 - σ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hB0.le, ← exp_real_mul_log hB0]; push_cast; ring_nf
    _ ≤ Real.exp (250 * A) := by
        apply Real.exp_le_exp.mpr
        have : 1 - σ ≤ A / Real.log B := by linarith
        have h2 : Real.log B * (1 - σ) ≤ A := by
          rw [le_div_iff₀ (by linarith)] at this; linarith
        nlinarith
lemma num_zeta {CS A : ℝ} (hCS : 0 < CS) (hA : 1 ≤ A) {X S : ℝ} (hX : X ≤ Real.exp (250 * A))
    (hX0 : 0 ≤ X) (hS : |S| ≤ CS) {D : ℝ}
    (hD : Real.exp ((650 + Real.log (4 * CS + 1)) * A) ≤ D) :
    X * |S| / D ≤ 1 / 4 := by
  have hD0 : 0 < D := lt_of_lt_of_le (Real.exp_pos _) hD
  rw [div_le_iff₀ hD0]
  have h1 : X * |S| ≤ Real.exp (250 * A) * CS :=
    mul_le_mul hX hS (abs_nonneg _) (Real.exp_pos _).le
  have hl : 0 ≤ Real.log (4 * CS + 1) := Real.log_nonneg (by linarith)
  have h2 : Real.exp (250 * A) * (4 * CS + 1) ≤ Real.exp ((650 + Real.log (4 * CS + 1)) * A) := by
    have e : Real.exp (250 * A) * (4 * CS + 1) = Real.exp (250 * A + Real.log (4 * CS + 1)) := by
      rw [Real.exp_add, Real.exp_log (by linarith)]
    rw [e]
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_left hA hl]
  have h3 : Real.exp (250 * A) * CS ≤ 1 / 4 * (Real.exp (250 * A) * (4 * CS + 1)) := by
    have := Real.exp_pos (250 * A); nlinarith
  linarith
lemma num_Emax {B A Kd : ℝ} (hB : 4 ≤ B) (hK0 : 0 ≤ Kd) (hA0 : 0 ≤ A)
    (hA : A ≤ Real.log B / 10000) {Q T : ℝ} (hQ0 : 0 ≤ Q) (hQ : Q ≤ B) (hT0 : 0 ≤ T) (hT : T ≤ B) :
    (Q + Q * Q) * B ^ 4 * Emax T (A / Real.log B) (175 * Real.log B) (50 * Real.log B) Kd ≤
      2 * (5 + Kd) / B ^ 67 := by
  have hB0 : 0 < B := by linarith
  have hL := log_ge_one_of_ge_four hB
  set L := Real.log B
  unfold Emax
  have e1 : Real.exp (2 * (A / L) * (175 * L + 2 * (50 * L))) = Real.exp (550 * A) := by
    congr 1; field_simp; ring
  have e2 : Real.exp (-(175 * L - 2 * (50 * L))) = 1 / B ^ 75 := by
    rw [show -(175 * L - 2 * (50 * L)) = -((75 : ℕ) * L) by push_cast; ring, Real.exp_neg,
      exp_mul_log hB0, one_div]
  rw [e1, e2]
  have h1 : Real.exp (550 * A) ≤ B := by
    rw [← Real.exp_log hB0]; apply Real.exp_le_exp.mpr; nlinarith
  have h2 : 3 + 2 * T + Kd / (50 * L) ≤ (5 + Kd) * B := by
    have : Kd / (50 * L) ≤ Kd := div_le_self hK0 (by nlinarith)
    nlinarith
  have h3 : Q + Q * Q ≤ 2 * B ^ 2 := by nlinarith
  have hB75 : 0 < B ^ 75 := by positivity
  have h4 : 0 ≤ 3 + 2 * T + Kd / (50 * L) := by
    have : 0 ≤ Kd / (50 * L) := by positivity
    linarith
  calc (Q + Q * Q) * B ^ 4 * ((3 + 2 * T + Kd / (50 * L)) * Real.exp (550 * A) * (1 / B ^ 75))
      ≤ (2 * B ^ 2) * B ^ 4 * (((5 + Kd) * B) * B * (1 / B ^ 75)) := by
        gcongr
    _ = 2 * (5 + Kd) / B ^ 67 := by field_simp
lemma num_main {B A Kd CS : ℝ} (hB : 4 ≤ B) (hK0 : 0 ≤ Kd) (hA : 1 ≤ A) (hCS : 0 < CS)
    {S : ℝ} (hS0 : 0 ≤ S) (hS : S ≤ CS / Real.log B) :
    S * (Real.exp (2 * (A / Real.log B) * (175 * Real.log B + 3 * (50 * Real.log B))) *
      (6 * (50 * Real.log B))) * (3 + 4 * (Kd / (50 * Real.log B) ^ 2) / (A / Real.log B) ^ 2) ≤
      300 * CS * (3 + Kd / 625) * Real.exp (650 * A) := by
  have hL := log_ge_one_of_ge_four hB
  set L := Real.log B
  have e1 : Real.exp (2 * (A / L) * (175 * L + 3 * (50 * L))) = Real.exp (650 * A) := by
    congr 1; field_simp; ring
  rw [e1]
  have e2 : 4 * (Kd / (50 * L) ^ 2) / (A / L) ^ 2 = Kd / (625 * A ^ 2) := by field_simp; ring
  rw [e2]
  have h3 : Kd / (625 * A ^ 2) ≤ Kd / 625 := by
    apply div_le_div_of_nonneg_left hK0 (by norm_num); nlinarith
  have hE := Real.exp_pos (650 * A)
  have hk : 0 ≤ Kd / (625 * A ^ 2) := by positivity
  calc S * (Real.exp (650 * A) * (6 * (50 * L))) * (3 + Kd / (625 * A ^ 2))
      ≤ (CS / L) * (Real.exp (650 * A) * (6 * (50 * L))) * (3 + Kd / 625) := by gcongr
    _ = 300 * CS * (3 + Kd / 625) * Real.exp (650 * A) := by field_simp; ring
lemma num_window {B m₀ : ℝ} (hB : 4 ≤ B) (hm : ∀ y : ℝ, |y| ≤ 3 / 2 → m₀ ≤ fcut y) {n : ℕ}
    (hn1 : B ^ 100 < n) (hn2 : (n : ℝ) ≤ B ^ 250) :
    m₀ ≤ fcut ((Real.log n - 175 * Real.log B) / (50 * Real.log B)) := by
  have hB0 : 0 < B := by linarith
  have hL := log_ge_one_of_ge_four hB
  apply hm
  have hn0 : (0 : ℝ) < n := lt_trans (by positivity) hn1
  have h1 : 100 * Real.log B < Real.log n := by
    rw [← exp_mul_log hB0 100] at hn1
    rw [Real.lt_log_iff_exp_lt hn0]; push_cast at hn1; exact hn1
  have h2 : Real.log n ≤ 250 * Real.log B := by
    rw [← exp_mul_log hB0 250] at hn2
    rw [Real.log_le_iff_le_exp hn0]; push_cast at hn2; exact hn2
  rw [abs_div, abs_of_pos (by linarith : 0 < 50 * Real.log B), div_le_iff₀ (by linarith), abs_le]
  constructor <;> linarith
end Gallagher
end
section
open scoped BigOperators ComplexConjugate
open Complex Real Finset
namespace Gallagher
def PtZero (Q T : ℕ) (a c₀ A : ℝ) (p : Pt) : Prop :=
  PtOK Q T a p ∧ Lfun p.1.2 p.2 = 0 ∧ p.2 ≠ 1 ∧ (p.1.1 = 1 → Real.exp (c₀ * A) ≤ |p.2.im|)
lemma floor_ge_half {x : ℝ} (hx : 2 ≤ x) : x / 2 ≤ (⌊x⌋₊ : ℝ) := by
  have := Nat.lt_floor_add_one x
  linarith
lemma norm_le_one_add {ρ : ℂ} {T : ℝ} (h0 : 0 ≤ ρ.re) (h1 : ρ.re < 1) (hT : |ρ.im| ≤ T) :
    ‖ρ‖ ≤ 1 + T := by
  refine (Complex.norm_le_abs_re_add_abs_im ρ).trans ?_
  rw [abs_of_nonneg h0]; linarith
lemma detect_all {CS : ℝ} (hCS : 0 < CS) (hS : ∀ R : ℝ, Real.exp 1 ≤ R → Sbil R R ≤ CS / Real.log R)
    {Q T : ℕ} (hQ : 2 ≤ Q) (hT : 2 ≤ T) {A : ℝ} (hA1 : 1 ≤ A)
    (hA2 : A ≤ Real.log ((Q : ℝ) * T) / 10000) {p : Pt}
    (hp : PtZero Q T (A / Real.log ((Q : ℝ) * T)) (650 + Real.log (4 * CS + 1)) A p) :
    1 / 2 ≤ ‖∑ n ∈ Ioc ⌊((Q : ℝ) * T) ^ 100⌋₊ ⌊((Q : ℝ) * T) ^ 250⌋₊,
      ((betaR ((Q : ℝ) * T) n * betaR (((Q : ℝ) * T) ^ 100) n : ℝ) : ℂ) *
        (p.1.2 (n : ZMod p.1.1) * (n : ℂ) ^ (-p.2))‖ := by
  obtain ⟨⟨hq1, hqQ, hprim, hre1, hre2, him⟩, hzero, hρ1, hζ⟩ := hp
  set B := (Q : ℝ) * T
  have hB4 : 4 ≤ B := by
    have : (2 : ℝ) ≤ Q := by exact_mod_cast hQ
    have : (2 : ℝ) ≤ T := by exact_mod_cast hT
    simp only [B]; nlinarith
  have hB0 : 0 < B := by linarith
  have hL := log_ge_one_of_ge_four hB4
  have ha : A / Real.log B ≤ 1 / 10000 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  have hσ : 249 / 250 ≤ p.2.re := by linarith
  have hR1 : 1 < B := by linarith
  have hR2 : 1 < B ^ 100 := one_lt_pow₀ hR1 (by norm_num)
  have hY2 : B ^ 250 / 2 ≤ (⌊B ^ 250⌋₊ : ℝ) :=
    floor_ge_half (by nlinarith [one_le_pow₀ (by linarith : (1 : ℝ) ≤ B) (n := 249)])
  have hYB : (⌊B ^ 250⌋₊ : ℝ) ≤ B ^ 250 := Nat.floor_le (by positivity)
  have hY1 : 1 ≤ ⌊B ^ 250⌋₊ := Nat.le_floor (by push_cast; nlinarith [one_le_pow₀ (by linarith : (1 : ℝ) ≤ B) (n := 249)])
  have hqB : (p.1.1 : ℝ) ≤ B := by
    have : (p.1.1 : ℝ) ≤ Q := by exact_mod_cast hqQ
    have : (Q : ℝ) ≤ B := by
      have : (1 : ℝ) ≤ T := by exact_mod_cast (by omega : 1 ≤ T)
      simp only [B]; nlinarith
    linarith
  have hTB : (T : ℝ) ≤ B := by
    have : (1 : ℝ) ≤ Q := by exact_mod_cast (by omega : 1 ≤ Q)
    simp only [B]; nlinarith
  apply detect_point hq1 hprim hzero hρ1 (by linarith) (by linarith) hR1 hR2
  ·
    have h1 : 4 * (p.1.1 : ℝ) * (B ^ 2 * (B ^ 100) ^ 2) ≤ 4 * B ^ 203 := by
      have : B ^ 2 * (B ^ 100) ^ 2 * B = B ^ 203 := by ring
      nlinarith [pow_pos hB0 202]
    have h2 : 4 * B ^ 203 ≤ B ^ 250 / 2 := by
      have : (8 : ℝ) ≤ B ^ 47 := by
        calc (8 : ℝ) ≤ 4 ^ 47 := by norm_num
          _ ≤ B ^ 47 := pow_le_pow_left₀ (by norm_num) hB4 47
      have e : B ^ 250 = B ^ 47 * B ^ 203 := by ring
      rw [e]; nlinarith [pow_pos hB0 203]
    linarith
  · exact Nat.floor_le_floor (pow_le_pow_right₀ hR1.le (by norm_num))
  · intro hq
    have hX := num_Ypow hB4 hY1 hYB (by simp only [B] at *; linarith) hre2.le
    have hS12 : |Sbil B (B ^ 100)| ≤ CS := by
      refine (abs_Sbil_le hR1 hR2).trans ?_
      have he : Real.exp 1 ≤ B := by have := Real.exp_one_lt_d9; linarith
      have he2 : Real.exp 1 ≤ B ^ 100 := le_trans he (le_self_pow₀ hR1.le (by norm_num))
      have s1 := hS B he
      have s2 := hS (B ^ 100) he2
      have l1 : CS / Real.log B ≤ CS := div_le_self hCS.le hL
      have l2 : CS / Real.log (B ^ 100) ≤ CS := div_le_self hCS.le (by
        rw [Real.log_pow]; push_cast; nlinarith)
      linarith
    have hD : Real.exp ((650 + Real.log (4 * CS + 1)) * A) ≤ ‖p.2 - 1‖ := by
      refine (hζ hq).trans ?_
      have : (p.2 - 1).im = p.2.im := by simp
      rw [← this]; exact Complex.abs_im_le_norm _
    exact num_zeta hCS hA1 hX (by positivity) hS12 hD
  · exact num_detD hB4 (Nat.cast_nonneg _) hqB (norm_le_one_add (by linarith) hre2 (him.trans hTB))
      hσ hre2.le rfl hY2
lemma exp_nat_log {B : ℝ} (hB : 0 < B) {x : ℝ} (m : ℕ) (hx : x = m * Real.log B) :
    Real.exp x = B ^ m := by rw [hx, exp_mul_log hB]
lemma row_all {CS Kd : ℝ} (hCS : 0 < CS) (hS : ∀ R : ℝ, Real.exp 1 ≤ R → Sbil R R ≤ CS / Real.log R)
    (hK0 : 0 ≤ Kd) (hK : ∀ y, |deriv fcut y| ≤ Kd ∧ |deriv (deriv fcut) y| ≤ Kd)
    {Q T : ℕ} (hQ : 2 ≤ Q) (hT : 2 ≤ T) {A : ℝ} (hA1 : 1 ≤ A)
    (hA2 : A ≤ Real.log ((Q : ℝ) * T) / 10000) {c₀ : ℝ} (P : Finset Pt)
    (hP : ∀ p ∈ P, PtZero Q T (A / Real.log ((Q : ℝ) * T)) c₀ A p)
    (hsep : ∀ p ∈ P, ∀ p' ∈ P, p ≠ p' → p.1 = p'.1 → A / Real.log ((Q : ℝ) * T) ≤ |p.2.im - p'.2.im|)
    {p : Pt} (hp : p ∈ P) :
    ∑ p' ∈ P, ‖∑ n ∈ Icc 1 ⌈((Q : ℝ) * T) ^ 325 + ((Q : ℝ) * T) ^ 4⌉₊,
      ((wv ((Q : ℝ) * T) n : ℝ) : ℂ) * (conj (yv (175 * Real.log ((Q : ℝ) * T))
        (50 * Real.log ((Q : ℝ) * T)) p n) * yv (175 * Real.log ((Q : ℝ) * T))
        (50 * Real.log ((Q : ℝ) * T)) p' n)‖ ≤
      300 * CS * (3 + Kd / 625) * Real.exp (650 * A) + P.card * (2 * (5 + Kd) / ((Q : ℝ) * T) ^ 67) := by
  set B := (Q : ℝ) * T
  have hB4 : 4 ≤ B := by
    have : (2 : ℝ) ≤ Q := by exact_mod_cast hQ
    have : (2 : ℝ) ≤ T := by exact_mod_cast hT
    simp only [B]; nlinarith
  have hB0 : 0 < B := by linarith
  have hL := log_ge_one_of_ge_four hB4
  set L := Real.log B
  set a := A / L
  have ha0 : 0 < a := by positivity
  have ha : a ≤ 1 / 4 := by
    simp only [a]; rw [div_le_iff₀ (by linarith)]; linarith
  have hR1 : 1 < B := by linarith
  have hQB : (Q : ℝ) ≤ B := by
    have : (1 : ℝ) ≤ T := by exact_mod_cast (by omega : 1 ≤ T)
    simp only [B]; nlinarith
  have hTB : (T : ℝ) ≤ B := by
    have : (1 : ℝ) ≤ Q := by exact_mod_cast (by omega : 1 ≤ Q)
    simp only [B]; nlinarith
  have hLA : (Q : ℝ) * B ^ 4 ≤ Real.exp (175 * L - 3 * (50 * L)) := by
    rw [exp_nat_log hB0 25 (by push_cast; ring)]
    have : B ^ 4 * B ≤ B ^ 25 := by
      have : B ^ 25 = B ^ 5 * B ^ 20 := by ring
      rw [this]
      have h1 : (1 : ℝ) ≤ B ^ 20 := one_le_pow₀ (by linarith)
      have : B ^ 4 * B = B ^ 5 := by ring
      rw [this]; nlinarith [pow_pos hB0 5]
    nlinarith [pow_pos hB0 4]
  have hN : Real.exp (175 * L + 3 * (50 * L)) ≤ (⌈B ^ 325 + B ^ 4⌉₊ : ℝ) := by
    rw [exp_nat_log hB0 325 (by push_cast; ring)]
    exact le_trans (by nlinarith [pow_pos hB0 4]) (Nat.le_ceil _)
  have hN2 : Real.exp (175 * L + 2 * (50 * L)) + B ^ 4 ≤ (⌈B ^ 325 + B ^ 4⌉₊ : ℝ) := by
    rw [exp_nat_log hB0 275 (by push_cast; ring)]
    refine le_trans ?_ (Nat.le_ceil _)
    have : B ^ 275 ≤ B ^ 325 := pow_le_pow_right₀ hR1.le (by norm_num)
    linarith
  have hrow := row_bound ha hR1 (by positivity : (0 : ℝ) < 50 * L) (by nlinarith) hK hLA hN hN2 P
    (fun p hp => (hP p hp).1) ha0 hsep hp
  refine hrow.trans (add_le_add ?_ ?_)
  · have hS0 : 0 ≤ Sbil B B := Sbil_nonneg B
    have hSB : Sbil B B ≤ CS / L := hS B (by have := Real.exp_one_lt_d9; linarith)
    exact num_main hB4 hK0 hA1 hCS hS0 hSB
  · apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    exact num_Emax hB4 hK0 (by linarith) hA2 (Nat.cast_nonneg _) hQB (Nat.cast_nonneg _) hTB
lemma xs_all {Crk m₀ : ℝ} (hCrk : 0 < Crk) (hm₀ : 0 < m₀)
    (hRk : ∀ R : ℝ, Real.exp 1 ≤ R → ∀ U Y : ℕ,
      ∑ n ∈ Ioc U Y, betaR R n ^ 2 / n ≤ Crk * Real.exp (Real.log Y / Real.log R))
    (hm : ∀ y : ℝ, |y| ≤ 3 / 2 → m₀ ≤ fcut y) {B : ℝ} (hB4 : 4 ≤ B) :
    ∑ n ∈ Icc 1 ⌈B ^ 325 + B ^ 4⌉₊, ‖xv B (B ^ 100) (175 * Real.log B) (50 * Real.log B)
      ⌊B ^ 100⌋₊ ⌊B ^ 250⌋₊ n‖ ^ 2 / wv B n ≤ Crk * Real.exp (5 / 2) / m₀ := by
  have hB0 : 0 < B := by linarith
  have hL := log_ge_one_of_ge_four hB4
  have hR1 : 1 < B := by linarith
  have hsub : Ioc ⌊B ^ 100⌋₊ ⌊B ^ 250⌋₊ ⊆ Icc 1 ⌈B ^ 325 + B ^ 4⌉₊ := by
    intro n hn
    rw [Finset.mem_Ioc] at hn
    rw [Finset.mem_Icc]
    refine ⟨by omega, ?_⟩
    have h1 : (n : ℝ) ≤ B ^ 250 := le_trans (by exact_mod_cast hn.2) (Nat.floor_le (by positivity))
    have h2 : B ^ 250 ≤ B ^ 325 + B ^ 4 := by
      have : B ^ 250 ≤ B ^ 325 := pow_le_pow_right₀ hR1.le (by norm_num)
      nlinarith [pow_pos hB0 4]
    exact_mod_cast (h1.trans h2).trans (Nat.le_ceil _)
  have hwin : ∀ n ∈ Ioc ⌊B ^ 100⌋₊ ⌊B ^ 250⌋₊,
      m₀ ≤ fcut ((Real.log n - 175 * Real.log B) / (50 * Real.log B)) := by
    intro n hn
    rw [Finset.mem_Ioc] at hn
    exact num_window hB4 hm (Nat.lt_of_floor_lt hn.1)
      (le_trans (by exact_mod_cast hn.2) (Nat.floor_le (by positivity)))
  refine (sum_xv_sq_le hm₀ hsub hwin).trans ?_
  have hR2e : Real.exp 1 ≤ B ^ 100 := by
    have he : Real.exp 1 ≤ B := by have := Real.exp_one_lt_d9; linarith
    exact le_trans he (le_self_pow₀ hR1.le (by norm_num))
  have hrk := hRk (B ^ 100) hR2e ⌊B ^ 100⌋₊ ⌊B ^ 250⌋₊
  have hratio : Real.log (⌊B ^ 250⌋₊ : ℝ) / Real.log (B ^ 100) ≤ 5 / 2 := by
    rw [Real.log_pow, div_le_iff₀ (by push_cast; nlinarith)]
    rcases Nat.eq_zero_or_pos ⌊B ^ 250⌋₊ with h | h
    · rw [h]; simp; nlinarith
    · have : Real.log (⌊B ^ 250⌋₊ : ℝ) ≤ Real.log (B ^ 250) :=
        Real.log_le_log (by exact_mod_cast h) (Nat.floor_le (by positivity))
      rw [Real.log_pow] at this; push_cast at this ⊢; linarith
  have h3 : Crk * Real.exp (Real.log (⌊B ^ 250⌋₊ : ℝ) / Real.log (B ^ 100)) ≤ Crk * Real.exp (5 / 2) :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hratio) hCrk.le
  calc 1 / m₀ * ∑ n ∈ Ioc ⌊B ^ 100⌋₊ ⌊B ^ 250⌋₊, betaR (B ^ 100) n ^ 2 / n
      ≤ 1 / m₀ * (Crk * Real.exp (5 / 2)) := by gcongr; exact hrk.trans h3
    _ = Crk * Real.exp (5 / 2) / m₀ := by ring
theorem sep_count : ∃ C₀ c₀ Bst : ℝ, 0 < C₀ ∧ 650 ≤ c₀ ∧ ∀ Q T : ℕ, 2 ≤ Q → 2 ≤ T →
    Bst ≤ (Q : ℝ) * T → ∀ A : ℝ, 1 ≤ A → A ≤ Real.log ((Q : ℝ) * T) / 10000 → ∀ P : Finset Pt,
    (∀ p ∈ P, PtZero Q T (A / Real.log ((Q : ℝ) * T)) c₀ A p) →
    (∀ p ∈ P, ∀ p' ∈ P, p ≠ p' → p.1 = p'.1 → A / Real.log ((Q : ℝ) * T) ≤ |p.2.im - p'.2.im|) →
    (P.card : ℝ) ≤ C₀ * Real.exp (c₀ * A) := by
  obtain ⟨CS, hCS, hS⟩ := Sbil_le
  obtain ⟨Crk, hCrk, hRk⟩ := sum_beta_sq_div_rankin
  obtain ⟨m₀, hm₀, hm⟩ := fcut_ge
  obtain ⟨Kd, hK0, hK⟩ := fcut_deriv_bounds
  set Bf0 := Crk * Real.exp (5 / 2) / m₀
  set M0 := 300 * CS * (3 + Kd / 625)
  have hBf0 : 0 < Bf0 := by positivity
  have hM0 : 0 < M0 := by positivity
  have hl : 0 ≤ Real.log (4 * CS + 1) := Real.log_nonneg (by linarith)
  refine ⟨8 * Bf0 * M0, 650 + Real.log (4 * CS + 1), 16 * Bf0 * (5 + Kd) + 4, by positivity,
    by linarith, fun Q T hQ hT hBst A hA1 hA2 P hP hsep => ?_⟩
  set B := (Q : ℝ) * T
  have hB4 : 4 ≤ B := by
    have : 0 ≤ 16 * Bf0 * (5 + Kd) := by positivity
    linarith
  have hB0 : 0 < B := by linarith
  set L := Real.log B
  have hL := log_ge_one_of_ge_four hB4
  have hdet := fun p hp => detect_all hCS hS hQ hT hA1 hA2 (hP p hp)
  have hrow := fun p hp => row_all hCS hS hK0 hK hQ hT hA1 hA2 P hP hsep (p := p) hp
  have hxs := xs_all hCrk hm₀ hRk hm hB4
  have hsub : Ioc ⌊B ^ 100⌋₊ ⌊B ^ 250⌋₊ ⊆ Icc 1 ⌈B ^ 325 + B ^ 4⌉₊ := by
    intro n hn
    rw [Finset.mem_Ioc] at hn
    rw [Finset.mem_Icc]
    refine ⟨by omega, ?_⟩
    have h1 : (n : ℝ) ≤ B ^ 250 := le_trans (by exact_mod_cast hn.2) (Nat.floor_le (by positivity))
    have h2 : B ^ 250 ≤ B ^ 325 + B ^ 4 := by
      have : B ^ 250 ≤ B ^ 325 := pow_le_pow_right₀ (by linarith) (by norm_num)
      nlinarith [pow_pos hB0 4]
    exact_mod_cast (h1.trans h2).trans (Nat.le_ceil _)
  have hwin : ∀ n ∈ Ioc ⌊B ^ 100⌋₊ ⌊B ^ 250⌋₊, 0 < winSq (175 * L) (50 * L) n := by
    intro n hn
    rw [Finset.mem_Ioc] at hn
    have := num_window hB4 hm (Nat.lt_of_floor_lt hn.1)
      (le_trans (by exact_mod_cast hn.2) (Nat.floor_le (by positivity)))
    unfold winSq
    exact Real.sqrt_pos.mpr (lt_of_lt_of_le hm₀ this)
  set ε0 := 2 * (5 + Kd) / B ^ 67
  have hε0 : 0 ≤ ε0 := by positivity
  have hBrow : 0 ≤ M0 * Real.exp (650 * A) + P.card * ε0 := by positivity
  have hcore := count_core hsub hwin P hdet hBrow (fun p hp => hrow p hp)
  set Xs := ∑ n ∈ Icc 1 ⌈B ^ 325 + B ^ 4⌉₊, ‖xv B (B ^ 100) (175 * L) (50 * L)
      ⌊B ^ 100⌋₊ ⌊B ^ 250⌋₊ n‖ ^ 2 / wv B n
  have hXs0 : 0 ≤ Xs := Finset.sum_nonneg fun n _ => by unfold wv; positivity
  have hBε : Bf0 * ε0 ≤ 1 / 8 := by
    have h67 : B ≤ B ^ 67 := le_self_pow₀ (by linarith) (by norm_num)
    have h1 : ε0 ≤ 2 * (5 + Kd) / B := by
      apply div_le_div_of_nonneg_left (by positivity) hB0 h67
    have h2 : 2 * (5 + Kd) / B ≤ 2 * (5 + Kd) / (16 * Bf0 * (5 + Kd)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    have h3 : Bf0 * (2 * (5 + Kd) / (16 * Bf0 * (5 + Kd))) = 1 / 8 := by field_simp; ring
    calc Bf0 * ε0 ≤ Bf0 * (2 * (5 + Kd) / (16 * Bf0 * (5 + Kd))) :=
          mul_le_mul_of_nonneg_left (h1.trans h2) hBf0.le
      _ = 1 / 8 := h3
  have hmain : (P.card : ℝ) / 4 ≤ Bf0 * (M0 * Real.exp (650 * A) + P.card * ε0) :=
    hcore.trans (mul_le_mul_of_nonneg_right hxs hBrow)
  have hexp : Real.exp (650 * A) ≤ Real.exp ((650 + Real.log (4 * CS + 1)) * A) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have hP0 : (0 : ℝ) ≤ P.card := Nat.cast_nonneg _
  have h4 : (P.card : ℝ) ≤ 8 * Bf0 * M0 * Real.exp (650 * A) := by
    have : Bf0 * (P.card * ε0) ≤ P.card / 8 := by
      have := mul_le_mul_of_nonneg_left hBε hP0
      nlinarith
    nlinarith
  calc (P.card : ℝ) ≤ 8 * Bf0 * M0 * Real.exp (650 * A) := h4
    _ ≤ 8 * Bf0 * M0 * Real.exp ((650 + Real.log (4 * CS + 1)) * A) := by gcongr
end Gallagher
end
section
open scoped BigOperators ComplexConjugate
open Complex Real Finset LSeries
namespace Gallagher
theorem zeta_plus_nonneg_gen {r : ℕ} (χ : DirichletCharacter ℂ r) {σ : ℝ} (hσ : 1 < σ) (γ : ℝ) :
    0 ≤ (vmLS (1 : DirichletCharacter ℂ 1) ((σ : ℂ) + ((0 : ℝ) : ℂ) * I)).re +
      (vmLS χ ((σ : ℂ) + (γ : ℂ) * I)).re := by
  have hre : 1 < ((σ : ℂ) + ((0 : ℝ) : ℂ) * I).re := by simpa using hσ
  have hre' : 1 < ((σ : ℂ) + (γ : ℂ) * I).re := by simpa using hσ
  rw [vmLS_re_eq _ hre, vmLS_re_eq _ hre',
    ← (summable_re_term _ hre).tsum_add (summable_re_term _ hre')]
  apply tsum_nonneg
  intro n
  rcases eq_or_ne n 0 with rfl | hn
  · simp [term_zero]
  rw [term_vm _ hn, term_vm _ hn, re_ofReal_mul', re_ofReal_mul']
  have hLx0 : 0 ≤ ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-σ) :=
    mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity)
  have hu0 : (n : ℂ) ^ (-(((0 : ℝ) : ℂ) * I)) = 1 := by simp
  have h1 : ((1 : DirichletCharacter ℂ 1) (n : ZMod 1) * (n : ℂ) ^ (-(((0 : ℝ) : ℂ) * I))).re = 1 := by
    rw [hu0, mul_one, char_modOne]; simp
  have h2 : -1 ≤ (χ (n : ZMod r) * (n : ℂ) ^ (-((γ : ℂ) * I))).re := by
    have hn1 : ‖χ (n : ZMod r) * (n : ℂ) ^ (-((γ : ℂ) * I))‖ ≤ 1 := by
      rw [norm_mul, norm_natCast_cpow_I_mul hn, mul_one]; exact χ.norm_le_one _
    have := Complex.abs_re_le_norm (χ (n : ZMod r) * (n : ℂ) ^ (-((γ : ℂ) * I)))
    rw [abs_le] at this; linarith
  rw [h1]
  nlinarith
lemma zmult_le_order {r : ℕ} (hr : 1 ≤ r) (χ : DirichletCharacter ℂ r) {ρ : ℂ} (hρ1 : ρ ≠ 1)
    (hm : 1 ≤ analyticOrderNatAt (Lent χ) ρ) : zmult χ ρ ≤ analyticOrderNatAt (Lent χ) ρ := by
  unfold zmult analyticOrderNatAt at *
  rw [← order_Lent hr χ hρ1]
  exact max_le hm le_rfl
theorem box_bound {K : ℝ} (hK : 1 ≤ K) (hup : UpperProp K) {Q T r : ℕ} (hQ : 2 ≤ Q) (hT : 2 ≤ T)
    (hr : 1 ≤ r) (hrQ : r ≤ Q) (χ : DirichletCharacter ℂ r) (hχ : χ.IsPrimitive) {η t₀ : ℝ}
    (hη0 : 0 < η) (hη1 : η ≤ 1 / 25) (ht₀ : |t₀| ≤ T) (W : Finset ℂ)
    (hW : ∀ ρ ∈ W, Lfun χ ρ = 0 ∧ ρ ≠ 1 ∧ 1 - η ≤ ρ.re ∧ t₀ ≤ ρ.im ∧ ρ.im < t₀ + η) :
    (∑ ρ ∈ W, (zmult χ ρ : ℝ)) ≤ 10 + 10 * C1 K * Real.log ((Q : ℝ) * T) * η := by
  set σ := 1 + η
  set γ := t₀ + η / 2
  have hσ : 1 < σ := by simp only [σ]; linarith
  have hσ2 : σ ≤ 6 / 5 := by simp only [σ]; linarith
  have hTR : (2 : ℝ) ≤ T := by exact_mod_cast hT
  have hγ : |γ| ≤ 2 * T := by
    have h1 : |γ| ≤ |t₀| + |η / 2| := abs_add_le _ _
    have h2 : |η / 2| = η / 2 := abs_of_pos (by positivity)
    linarith
  obtain ⟨Z, hZ, hZmem, hb⟩ := hup r χ hr hχ σ γ hσ hσ2
  have hL := log_QT_ge hQ hT
  have hC := C1_pos hK
  have hz := zeta_plus_nonneg_gen χ hσ γ
  have hzb := zeta_bound hK hup hQ hT hσ hσ2 (t := 0) (by rw [abs_zero]; positivity)
  have hpole : (if r = 1 then (1 / ((σ : ℂ) + (γ : ℂ) * I - 1)).re else 0) ≤ 1 / η := by
    split_ifs
    · have e := re_one_div_sub σ γ 1
      simp only [Complex.one_re, Complex.one_im, sub_zero] at e
      rw [e]
      have h1 : σ - 1 = η := by simp only [σ]; ring
      rw [h1, div_le_div_iff₀ (by positivity) hη0]
      nlinarith [sq_nonneg γ]
    · positivity
  have hzb' : (vmLS (1 : DirichletCharacter ℂ 1) ((σ : ℂ) + ((0 : ℝ) : ℂ) * I)).re ≤
      1 / η + C1 K * Real.log ((Q : ℝ) * T) := by
    have e : (σ - 1) / ((σ - 1) ^ 2 + (0 : ℝ) ^ 2) = 1 / η := by
      have h1 : σ - 1 = η := by simp only [σ]; ring
      rw [h1]; field_simp; ring
    rw [e] at hzb; exact hzb
  have hM := log_Mland_le hK hQ hT hr hrQ hγ
  have hsumZ : ∑ ρ ∈ Z, (analyticOrderNatAt (Lent χ) ρ : ℝ) * (1 / ((σ : ℂ) + (γ : ℂ) * I - ρ)).re ≤
      2 / η + 2 * (C1 K * Real.log ((Q : ℝ) * T)) := by
    have : 2 / η = 1 / η + 1 / η := by ring
    linarith
  have hWZ : W ⊆ Z := by
    intro ρ hρ
    obtain ⟨h0, h1, h2, h3, h4⟩ := hW ρ hρ
    apply hZmem ρ h0 h1
    haveI : NeZero r := ⟨by omega⟩
    have hb1 : ρ.re < 1 := re_lt_one_of_zero χ h0 h1
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    have e1 : (ρ - (23 / 20 + I * γ)).re = ρ.re - 23 / 20 := by simp
    have e2 : (ρ - (23 / 20 + I * γ)).im = ρ.im - γ := by simp
    rw [e1, e2, abs_of_neg (by linarith)]
    have : |ρ.im - γ| ≤ η / 2 := by rw [abs_le]; constructor <;> simp only [γ] <;> linarith
    linarith
  have hcontrib : ∀ ρ ∈ W, (zmult χ ρ : ℝ) ≤
      5 * η * ((analyticOrderNatAt (Lent χ) ρ : ℝ) * (1 / ((σ : ℂ) + (γ : ℂ) * I - ρ)).re) := by
    intro ρ hρ
    obtain ⟨h0, h1, h2, h3, h4⟩ := hW ρ hρ
    have hZρ := hZ ρ (hWZ hρ)
    have hm : (zmult χ ρ : ℝ) ≤ analyticOrderNatAt (Lent χ) ρ := by
      exact_mod_cast zmult_le_order hr χ h1 hZρ.2.2.2
    rw [re_one_div_sub]
    set x := σ - ρ.re
    set y := γ - ρ.im
    have hx1 : η < x := by simp only [x, σ]; linarith [hZρ.2.2.1]
    have hx2 : x ≤ 2 * η := by simp only [x, σ]; linarith
    have hy : y ^ 2 ≤ η ^ 2 / 4 := by
      have : |y| ≤ η / 2 := by rw [abs_le]; constructor <;> simp only [y, γ] <;> linarith
      have := pow_le_pow_left₀ (abs_nonneg y) this 2
      rw [sq_abs] at this; linarith
    have hfrac : 1 ≤ 5 * η * (x / (x ^ 2 + y ^ 2)) := by
      have hx0 : 0 < x := by linarith
      have hpos : 0 < x ^ 2 + y ^ 2 := by nlinarith [sq_nonneg y]
      rw [mul_div_assoc', le_div_iff₀ hpos]
      nlinarith
    have hm0 : (0 : ℝ) ≤ analyticOrderNatAt (Lent χ) ρ := Nat.cast_nonneg _
    calc (zmult χ ρ : ℝ) ≤ analyticOrderNatAt (Lent χ) ρ := hm
      _ ≤ analyticOrderNatAt (Lent χ) ρ * (5 * η * (x / (x ^ 2 + y ^ 2))) := by
          nlinarith
      _ = 5 * η * ((analyticOrderNatAt (Lent χ) ρ : ℝ) * (x / (x ^ 2 + y ^ 2))) := by ring
  have hsub : ∑ ρ ∈ W, (analyticOrderNatAt (Lent χ) ρ : ℝ) * (1 / ((σ : ℂ) + (γ : ℂ) * I - ρ)).re ≤
      ∑ ρ ∈ Z, (analyticOrderNatAt (Lent χ) ρ : ℝ) * (1 / ((σ : ℂ) + (γ : ℂ) * I - ρ)).re := by
    apply Finset.sum_le_sum_of_subset_of_nonneg hWZ
    intro ρ hρ _
    apply mul_nonneg (Nat.cast_nonneg _)
    apply re_one_div_nonneg
    have := (hZ ρ hρ).2.2.1
    simp; linarith
  calc ∑ ρ ∈ W, (zmult χ ρ : ℝ)
      ≤ ∑ ρ ∈ W, 5 * η * ((analyticOrderNatAt (Lent χ) ρ : ℝ) * (1 / ((σ : ℂ) + (γ : ℂ) * I - ρ)).re) :=
        Finset.sum_le_sum hcontrib
    _ = 5 * η * ∑ ρ ∈ W, (analyticOrderNatAt (Lent χ) ρ : ℝ) * (1 / ((σ : ℂ) + (γ : ℂ) * I - ρ)).re := by
        rw [Finset.mul_sum]
    _ ≤ 5 * η * (2 / η + 2 * (C1 K * Real.log ((Q : ℝ) * T))) := by
        gcongr; exact hsub.trans hsumZ
    _ = 10 + 10 * C1 K * Real.log ((Q : ℝ) * T) * η := by field_simp; ring
end Gallagher
end
section
open scoped BigOperators Classical
open Complex Real Finset
namespace Gallagher
noncomputable def boxIdx (η : ℝ) (ρ : ℂ) : ℤ := ⌊ρ.im / η⌋
lemma boxIdx_bounds {η : ℝ} (hη : 0 < η) (ρ : ℂ) :
    (boxIdx η ρ : ℝ) * η ≤ ρ.im ∧ ρ.im < (boxIdx η ρ : ℝ) * η + η := by
  unfold boxIdx
  have h1 := Int.floor_le (ρ.im / η)
  have h2 := Int.lt_floor_add_one (ρ.im / η)
  constructor
  · rw [le_div_iff₀ hη] at h1; exact h1
  · rw [div_lt_iff₀ hη] at h2; linarith
lemma box_sum_le {Z : Finset ℂ} {η : ℝ} {m : ℂ → ℝ} {Mb : ℝ}
    (hbox : ∀ k ∈ Z.image (boxIdx η), ∑ ρ ∈ Z.filter (fun ρ => boxIdx η ρ = k), m ρ ≤ Mb) :
    ∑ ρ ∈ Z, m ρ ≤ (Z.image (boxIdx η)).card * Mb := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := boxIdx η) (t := Z.image (boxIdx η))
    (fun ρ hρ => Finset.mem_image_of_mem _ hρ)]
  refine (Finset.sum_le_sum hbox).trans (le_of_eq ?_)
  rw [Finset.sum_const, nsmul_eq_mul]
lemma image_card_le {Z : Finset ℂ} {η T : ℝ} (hη : 0 < η) (hT : 0 ≤ T) (hZ : ∀ ρ ∈ Z, |ρ.im| ≤ T) :
    ((Z.image (boxIdx η)).card : ℝ) ≤ 2 * T / η + 2 := by
  have hsub : Z.image (boxIdx η) ⊆ Finset.Icc ⌊-T / η⌋ ⌊T / η⌋ := by
    intro k hk
    obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_image.mp hk
    have h := hZ ρ hρ
    rw [abs_le] at h
    rw [Finset.mem_Icc]
    unfold boxIdx
    constructor
    · exact Int.floor_mono (div_le_div_of_nonneg_right h.1 hη.le)
    · exact Int.floor_mono (div_le_div_of_nonneg_right h.2 hη.le)
  refine (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans ?_
  rw [Int.card_Icc]
  have h1 := Int.floor_le (T / η)
  have h2 := Int.lt_floor_add_one (-T / η)
  have hnn : (0 : ℤ) ≤ ⌊T / η⌋ + 1 - ⌊-T / η⌋ := by
    have : ⌊-T / η⌋ ≤ ⌊T / η⌋ := Int.floor_mono (div_le_div_of_nonneg_right (by linarith) hη.le)
    omega
  have hcast : (((⌊T / η⌋ + 1 - ⌊-T / η⌋).toNat : ℕ) : ℝ) = ((⌊T / η⌋ + 1 - ⌊-T / η⌋ : ℤ) : ℝ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hnn]
  rw [hcast]
  push_cast
  have e : -T / η = -(T / η) := by ring
  have : 2 * T / η = T / η + T / η := by ring
  linarith
theorem char_box_bound {K : ℝ} (hK : 1 ≤ K) (hup : UpperProp K) {Q T r : ℕ} (hQ : 2 ≤ Q) (hT : 2 ≤ T)
    (hr : 1 ≤ r) (hrQ : r ≤ Q) (χ : DirichletCharacter ℂ r) (hχ : χ.IsPrimitive) {η : ℝ}
    (hη0 : 0 < η) (hη1 : η ≤ 1 / 25) (Z : Finset ℂ)
    (hZ : ∀ ρ ∈ Z, Lfun χ ρ = 0 ∧ ρ ≠ 1 ∧ 1 - η ≤ ρ.re ∧ |ρ.im| ≤ T) :
    (∑ ρ ∈ Z, (zmult χ ρ : ℝ)) ≤
      (Z.image (boxIdx η)).card * (10 + 10 * C1 K * Real.log ((Q : ℝ) * (T + 1 : ℕ)) * η) := by
  apply box_sum_le
  intro k hk
  obtain ⟨ρ₀, hρ₀, hk0⟩ := Finset.mem_image.mp hk
  have ht₀ : |(k : ℝ) * η| ≤ ((T + 1 : ℕ) : ℝ) := by
    obtain ⟨b1, b2⟩ := boxIdx_bounds hη0 ρ₀
    rw [hk0] at b1 b2
    have h := (hZ ρ₀ hρ₀).2.2.2
    rw [abs_le] at h ⊢
    push_cast
    constructor <;> linarith
  apply box_bound hK hup hQ (by omega) hr hrQ χ hχ hη0 hη1 ht₀
  intro ρ hρ
  rw [Finset.mem_filter] at hρ
  obtain ⟨h0, h1, h2, _⟩ := hZ ρ hρ.1
  obtain ⟨b1, b2⟩ := boxIdx_bounds hη0 ρ
  rw [hρ.2] at b1 b2
  exact ⟨h0, h1, h2, b1, b2⟩
noncomputable def primSet (Q : ℕ) : Finset (Σ r : ℕ, DirichletCharacter ℂ r) :=
  (Finset.Icc 1 Q).sigma (fun r => Finset.univ.filter (fun χ : DirichletCharacter ℂ r => χ.IsPrimitive))
lemma sum_primSet (Q : ℕ) (f : (Σ r : ℕ, DirichletCharacter ℂ r) → ℝ) :
    ∑ r ∈ Finset.Icc 1 Q, ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ r => χ.IsPrimitive),
      f ⟨r, χ⟩ = ∑ e ∈ primSet Q, f e := by
  unfold primSet
  rw [Finset.sum_sigma]
lemma card_primSet_le (Q : ℕ) : ((primSet Q).card : ℝ) ≤ (Q : ℝ) * Q := by
  unfold primSet
  rw [Finset.card_sigma]
  push_cast
  have : ∀ r ∈ Finset.Icc 1 Q, ((Finset.univ.filter (fun χ : DirichletCharacter ℂ r =>
      χ.IsPrimitive)).card : ℝ) ≤ Q := by
    intro r hr
    rw [Finset.mem_Icc] at hr
    have : NeZero r := ⟨by omega⟩
    have h1 : ((Finset.univ.filter (fun χ : DirichletCharacter ℂ r => χ.IsPrimitive)).card : ℝ) ≤
        ((Finset.univ : Finset (DirichletCharacter ℂ r)).card : ℝ) := by
      exact_mod_cast Finset.card_filter_le _ _
    rw [card_chars r] at h1
    have h2 : (r.totient : ℝ) ≤ r := by exact_mod_cast Nat.totient_le r
    have h3 : (r : ℝ) ≤ Q := by exact_mod_cast hr.2
    linarith
  refine (Finset.sum_le_sum this).trans (le_of_eq ?_)
  rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
  simp
theorem triv_count : ∃ Ct : ℝ, 0 < Ct ∧ ∀ Q T : ℕ, 2 ≤ Q → 2 ≤ T →
    ∀ Z : (Σ r : ℕ, DirichletCharacter ℂ r) → Finset ℂ,
      (∀ e ρ, ρ ∈ Z e → Lfun e.2 ρ = 0 ∧ ρ ≠ 1 ∧ 24 / 25 ≤ ρ.re ∧ |ρ.im| ≤ T) →
      ∑ e ∈ primSet Q, ∑ ρ ∈ Z e, (zmult e.2 ρ : ℝ) ≤ Ct * ((Q : ℝ) * T) ^ 3 := by
  obtain ⟨K, hK, hup⟩ := exists_upperProp
  have hC := C1_pos hK
  refine ⟨51 * (10 + 2 * C1 K), by positivity, fun Q T hQ hT Z hZ => ?_⟩
  have hQR : (2 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hTR : (2 : ℝ) ≤ T := by exact_mod_cast hT
  set Mc := (2 * (T : ℝ) / (1 / 25) + 2) * (10 + 10 * C1 K * Real.log ((Q : ℝ) * (T + 1 : ℕ)) * (1 / 25))
  have hper : ∀ e ∈ primSet Q, ∑ ρ ∈ Z e, (zmult e.2 ρ : ℝ) ≤ Mc := by
    intro e he
    unfold primSet at he
    rw [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter] at he
    have hb := char_box_bound hK hup hQ hT he.1.1 he.1.2 e.2 he.2.2 (η := 1 / 25) (by norm_num)
      le_rfl (Z e) (fun ρ hρ => by
        obtain ⟨h0, h1, h2, h3⟩ := hZ e ρ hρ
        exact ⟨h0, h1, by linarith, h3⟩)
    refine hb.trans ?_
    have hcard := image_card_le (Z := Z e) (η := 1 / 25) (T := T) (by norm_num) (by positivity)
      (fun ρ hρ => (hZ e ρ hρ).2.2.2)
    have hlog : 0 ≤ Real.log ((Q : ℝ) * (T + 1 : ℕ)) := Real.log_nonneg (by push_cast; nlinarith)
    apply mul_le_mul_of_nonneg_right hcard
    positivity
  refine (Finset.sum_le_sum hper).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have hE := card_primSet_le Q
  have hlog : Real.log ((Q : ℝ) * (T + 1 : ℕ)) ≤ 2 * ((Q : ℝ) * T) := by
    have h1 : Real.log ((Q : ℝ) * (T + 1 : ℕ)) ≤ (Q : ℝ) * (T + 1 : ℕ) - 1 :=
      Real.log_le_sub_one_of_pos (by push_cast; positivity)
    push_cast at h1 ⊢; nlinarith
  have hlog0 : 0 ≤ Real.log ((Q : ℝ) * (T + 1 : ℕ)) := Real.log_nonneg (by push_cast; nlinarith)
  have hMc : Mc ≤ 51 * T * ((10 + 2 * C1 K) * ((Q : ℝ) * T)) := by
    have h1 : 2 * (T : ℝ) / (1 / 25) + 2 ≤ 51 * T := by
      rw [show 2 * (T : ℝ) / (1 / 25) = 50 * T by ring]; linarith
    have h2 : 10 + 10 * C1 K * Real.log ((Q : ℝ) * (T + 1 : ℕ)) * (1 / 25) ≤
        (10 + 2 * C1 K) * ((Q : ℝ) * T) := by
      have hQT : (1 : ℝ) ≤ (Q : ℝ) * T := by nlinarith
      nlinarith
    exact mul_le_mul h1 h2 (by positivity) (by positivity)
  have hMc0 : 0 ≤ Mc := by positivity
  calc ((primSet Q).card : ℝ) * Mc ≤ ((Q : ℝ) * Q) * (51 * T * ((10 + 2 * C1 K) * ((Q : ℝ) * T))) :=
        mul_le_mul hE hMc hMc0 (by positivity)
    _ ≤ 51 * (10 + 2 * C1 K) * ((Q : ℝ) * T) ^ 3 := by
        have hQT : (Q : ℝ) * Q * T * (Q * T) ≤ ((Q : ℝ) * T) ^ 3 := by
          have h1 : (Q : ℝ) * Q * T * (Q * T) ≤ (Q : ℝ) * Q * T * (Q * T) * T :=
            le_mul_of_one_le_right (by positivity) (by linarith)
          have h2 : ((Q : ℝ) * T) ^ 3 = (Q : ℝ) * Q * T * (Q * T) * T := by ring
          linarith
        have hc : 0 ≤ 51 * (10 + 2 * C1 K) := by positivity
        nlinarith
end Gallagher
end
section
open scoped BigOperators Classical
open Complex Real Finset
namespace Gallagher
noncomputable def boxRep (Z' : (Σ r : ℕ, DirichletCharacter ℂ r) → Finset ℂ) (η : ℝ)
    (x : Σ _ : (Σ r : ℕ, DirichletCharacter ℂ r), ℤ) : ℂ :=
  if h : ∃ ρ ∈ Z' x.1, boxIdx η ρ = x.2 then h.choose else 0
lemma boxRep_spec {Z' : (Σ r : ℕ, DirichletCharacter ℂ r) → Finset ℂ} {η : ℝ}
    {x : Σ _ : (Σ r : ℕ, DirichletCharacter ℂ r), ℤ} (h : ∃ ρ ∈ Z' x.1, boxIdx η ρ = x.2) :
    boxRep Z' η x ∈ Z' x.1 ∧ boxIdx η (boxRep Z' η x) = x.2 := by
  unfold boxRep
  rw [dif_pos h]
  exact h.choose_spec
lemma parity_sep {η : ℝ} (hη : 0 < η) {ρ ρ' : ℂ} {k k' : ℤ} (hk : boxIdx η ρ = k)
    (hk' : boxIdx η ρ' = k') (hne : k ≠ k') (hpar : Even k ↔ Even k') :
    η ≤ |ρ.im - ρ'.im| := by
  obtain ⟨a1, a2⟩ := boxIdx_bounds hη ρ
  obtain ⟨b1, b2⟩ := boxIdx_bounds hη ρ'
  rw [hk] at a1 a2
  rw [hk'] at b1 b2
  have h2 : 2 ≤ |k - k'| := by
    rcases lt_or_gt_of_ne hne with h | h
    · have : k + 1 ≠ k' := by
        intro h'; rw [← h', Int.even_add_one] at hpar
        exact iff_not_self hpar
      rw [abs_of_neg (by omega)]; omega
    · have : k' + 1 ≠ k := by
        intro h'; rw [← h', Int.even_add_one] at hpar
        exact iff_not_self hpar.symm
      rw [abs_of_pos (by omega)]; omega
  have h2R : (2 : ℝ) ≤ |(k : ℝ) - k'| := by
    have : ((|k - k'| : ℤ) : ℝ) = |(k : ℝ) - k'| := by push_cast; rfl
    rw [← this]; exact_mod_cast h2
  rcases le_total (k : ℝ) k' with h | h
  · rw [abs_of_nonpos (by linarith)] at h2R
    rw [abs_sub_comm, abs_of_nonneg (by nlinarith)]
    nlinarith
  · rw [abs_of_nonneg (by linarith)] at h2R
    rw [abs_of_nonneg (by nlinarith)]
    nlinarith
theorem rep_count (E : Finset (Σ r : ℕ, DirichletCharacter ℂ r))
    (Z' : (Σ r : ℕ, DirichletCharacter ℂ r) → Finset ℂ) {η : ℝ} (hη : 0 < η) {Cnt : ℝ}
    (hcount : ∀ P : Finset Pt, (∀ p ∈ P, p.1 ∈ E ∧ p.2 ∈ Z' p.1) →
      (∀ p ∈ P, ∀ p' ∈ P, p ≠ p' → p.1 = p'.1 → η ≤ |p.2.im - p'.2.im|) → (P.card : ℝ) ≤ Cnt) :
    (∑ e ∈ E, ((Z' e).image (boxIdx η)).card : ℝ) ≤ 2 * Cnt := by
  set S := E.sigma (fun e => (Z' e).image (boxIdx η))
  have hS : (∑ e ∈ E, ((Z' e).image (boxIdx η)).card : ℝ) = S.card := by
    rw [Finset.card_sigma]; push_cast; rfl
  rw [hS]
  have hsplit : (S.card : ℝ) = (S.filter (fun x => Even x.2)).card +
      (S.filter (fun x => ¬Even x.2)).card := by
    exact_mod_cast (Finset.card_filter_add_card_filter_not (s := S) (fun x => Even x.2)).symm
  rw [hsplit]
  have hmem : ∀ x ∈ S, ∃ ρ ∈ Z' x.1, boxIdx η ρ = x.2 := by
    intro x hx
    rw [Finset.mem_sigma] at hx
    obtain ⟨ρ, hρ, h⟩ := Finset.mem_image.mp hx.2
    exact ⟨ρ, hρ, h⟩
  have hpart : ∀ (b : Prop) [DecidablePred fun x : (Σ _ : (Σ r : ℕ, DirichletCharacter ℂ r), ℤ) => (Even x.2 ↔ b)],
      ((S.filter (fun x => (Even x.2 ↔ b))).card : ℝ) ≤ Cnt := by
    intro b _
    set F := S.filter (fun x => (Even x.2 ↔ b))
    set f : (Σ _ : (Σ r : ℕ, DirichletCharacter ℂ r), ℤ) → Pt := fun x => (x.1, boxRep Z' η x)
    have hinj : Set.InjOn f F := by
      intro x hx y hy hxy
      simp only [f, Prod.mk.injEq] at hxy
      obtain ⟨h1, h2⟩ := hxy
      have hx' := hmem x (Finset.mem_filter.mp hx).1
      have hy' := hmem y (Finset.mem_filter.mp hy).1
      have kx := (boxRep_spec hx').2
      have ky := (boxRep_spec hy').2
      apply Sigma.ext h1
      have : x.2 = y.2 := by rw [← kx, ← ky, h2]
      exact heq_of_eq this
    have hcard : (F.image f).card = F.card := Finset.card_image_of_injOn hinj
    have := hcount (F.image f) (fun p hp => by
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
        have hxS := (Finset.mem_filter.mp hx).1
        refine ⟨(Finset.mem_sigma.mp hxS).1, (boxRep_spec (hmem x hxS)).1⟩)
      (fun p hp p' hp' hne he => by
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hp'
        have hxF := Finset.mem_filter.mp hx
        have hyF := Finset.mem_filter.mp hy
        have kx := (boxRep_spec (hmem x hxF.1)).2
        have ky := (boxRep_spec (hmem y hyF.1)).2
        simp only [f] at he ⊢
        have hk : x.2 ≠ y.2 := by
          intro h
          apply hne
          have hxy : x = y := Sigma.ext he (heq_of_eq h)
          rw [hxy]
        exact parity_sep hη kx ky hk (by rw [hxF.2, hyF.2]))
    rw [hcard] at this
    exact this
  have h1 := hpart True
  have h2 := hpart False
  have e1 : S.filter (fun x => (Even x.2 ↔ True)) = S.filter (fun x => Even x.2) := by
    ext x; simp
  have e2 : S.filter (fun x => (Even x.2 ↔ False)) = S.filter (fun x => ¬Even x.2) := by
    ext x; simp
  rw [e1] at h1; rw [e2] at h2
  linarith
end Gallagher
end
section
open scoped BigOperators Classical
open Complex Real Finset
namespace Gallagher
theorem small_zeta_count : ∃ Cz : ℝ, 0 < Cz ∧ ∀ H : ℝ, 1 ≤ H → ∀ r : ℕ, r = 1 →
    ∀ χ : DirichletCharacter ℂ r, χ.IsPrimitive → ∀ W : Finset ℂ,
    (∀ ρ ∈ W, Lfun χ ρ = 0 ∧ ρ ≠ 1 ∧ 24 / 25 ≤ ρ.re ∧ |ρ.im| < H) →
    ∑ ρ ∈ W, (zmult χ ρ : ℝ) ≤ Cz * H ^ 2 := by
  obtain ⟨K, hK, hup⟩ := exists_upperProp
  have hC := C1_pos hK
  refine ⟨202 * (10 + 4 * C1 K), by positivity, fun H hH r hr1 χ hχ W hW => ?_⟩
  set T' := ⌈H⌉₊ + 2
  have hT'2 : 2 ≤ T' := by omega
  have hHT : H ≤ (T' : ℝ) := by
    have := Nat.le_ceil H; simp only [T']; push_cast; linarith
  have hT'H : (T' : ℝ) ≤ H + 3 := by
    have := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ H); simp only [T']; push_cast; linarith
  have hb := char_box_bound hK hup (Q := 2) (T := T') le_rfl hT'2 (by omega) (by omega) χ hχ
    (η := 1 / 25) (by norm_num) le_rfl W (fun ρ hρ => by
      obtain ⟨h0, h1, h2, h3⟩ := hW ρ hρ
      exact ⟨h0, h1, by linarith, by linarith⟩)
  have hcard := image_card_le (Z := W) (η := 1 / 25) (T := T') (by norm_num) (by positivity)
    (fun ρ hρ => by have := (hW ρ hρ).2.2.2; linarith)
  refine hb.trans ?_
  have hlog : Real.log (((2 : ℕ) : ℝ) * ((T' + 1 : ℕ) : ℝ)) ≤ 10 * H := by
    have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((2 : ℕ) : ℝ) * ((T' + 1 : ℕ) : ℝ) by positivity)
    push_cast at h1 ⊢; linarith
  have hlog0 : 0 ≤ Real.log (((2 : ℕ) : ℝ) * ((T' + 1 : ℕ) : ℝ)) :=
    Real.log_nonneg (by push_cast; nlinarith)
  have h1 : ((W.image (boxIdx (1 / 25))).card : ℝ) ≤ 202 * H := by
    refine hcard.trans ?_
    rw [show 2 * (T' : ℝ) / (1 / 25) = 50 * T' by ring]; linarith
  have h2 : 10 + 10 * C1 K * Real.log (((2 : ℕ) : ℝ) * ((T' + 1 : ℕ) : ℝ)) * (1 / 25) ≤
      (10 + 4 * C1 K) * H := by
    have h4 := mul_le_mul_of_nonneg_left hlog hC.le
    have e : 10 + 10 * C1 K * Real.log (((2 : ℕ) : ℝ) * ((T' + 1 : ℕ) : ℝ)) * (1 / 25) =
        10 + 2 / 5 * (C1 K * Real.log (((2 : ℕ) : ℝ) * ((T' + 1 : ℕ) : ℝ))) := by ring
    rw [e]
    have h5 : 10 ≤ 10 * H := by linarith
    have h6 : 2 / 5 * (C1 K * (10 * H)) = 4 * C1 K * H := by ring
    have h7 : (10 + 4 * C1 K) * H = 10 * H + 4 * C1 K * H := by ring
    rw [h7]
    calc 10 + 2 / 5 * (C1 K * Real.log (((2 : ℕ) : ℝ) * ((T' + 1 : ℕ) : ℝ)))
        ≤ 10 + 2 / 5 * (C1 K * (10 * H)) := by gcongr
      _ = 10 + 4 * C1 K * H := by rw [h6]
      _ ≤ 10 * H + 4 * C1 K * H := by linarith
  have h3 : 0 ≤ 10 + 10 * C1 K * Real.log (((2 : ℕ) : ℝ) * ((T' + 1 : ℕ) : ℝ)) * (1 / 25) := by positivity
  calc ((W.image (boxIdx (1 / 25))).card : ℝ) *
        (10 + 10 * C1 K * Real.log (((2 : ℕ) : ℝ) * ((T' + 1 : ℕ) : ℝ)) * (1 / 25))
      ≤ (202 * H) * ((10 + 4 * C1 K) * H) := mul_le_mul h1 h2 h3 (by positivity)
    _ = 202 * (10 + 4 * C1 K) * H ^ 2 := by ring
lemma card_primSet_one (Q : ℕ) : ((primSet Q).filter (fun e => e.1 = 1)).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro a ha b hb
  have ha1 := (Finset.mem_filter.mp ha).2
  have hb1 := (Finset.mem_filter.mp hb).2
  obtain ⟨ra, χa⟩ := a
  obtain ⟨rb, χb⟩ := b
  simp only at ha1 hb1
  subst ha1; subst hb1
  rw [Subsingleton.elim χa χb]
theorem main_count : ∃ Cm c₀ Bst : ℝ, 0 < Cm ∧ 650 ≤ c₀ ∧ ∀ Q T : ℕ, 2 ≤ Q → 2 ≤ T →
    Bst ≤ (Q : ℝ) * T → ∀ A : ℝ, 1 ≤ A → A ≤ Real.log ((Q : ℝ) * T) / 10000 →
    ∀ Z : (Σ r : ℕ, DirichletCharacter ℂ r) → Finset ℂ,
      (∀ e ρ, ρ ∈ Z e → Lfun e.2 ρ = 0 ∧ ρ ≠ 1 ∧ 1 - A / Real.log ((Q : ℝ) * T) ≤ ρ.re ∧ |ρ.im| ≤ T) →
      ∑ e ∈ primSet Q, ∑ ρ ∈ Z e, (zmult e.2 ρ : ℝ) ≤ Cm * Real.exp (3 * c₀ * A) := by
  obtain ⟨C₀, c₀, Bst, hC₀, hc₀, hsep⟩ := sep_count
  obtain ⟨Cz, hCz, hsmall⟩ := small_zeta_count
  obtain ⟨K, hK, hup⟩ := exists_upperProp
  have hC := C1_pos hK
  refine ⟨Cz + 2 * C₀ * (10 + 20 * C1 K), c₀, Bst, by positivity, hc₀,
    fun Q T hQ hT hBst A hA1 hA2 Z hZ => ?_⟩
  set L := Real.log ((Q : ℝ) * T)
  have hL := log_QT_ge hQ hT
  set η := A / L
  have hη0 : 0 < η := by positivity
  have hη1 : η ≤ 1 / 10000 := by simp only [η]; rw [div_le_iff₀ (by linarith)]; linarith
  set H := Real.exp (c₀ * A)
  have hH1 : 1 ≤ H := Real.one_le_exp (by nlinarith)
  set small : (Σ r : ℕ, DirichletCharacter ℂ r) → ℂ → Prop := fun e ρ => e.1 = 1 ∧ |ρ.im| < H
  have hsplit : ∀ e, ∑ ρ ∈ Z e, (zmult e.2 ρ : ℝ) =
      ∑ ρ ∈ (Z e).filter (small e), (zmult e.2 ρ : ℝ) +
        ∑ ρ ∈ (Z e).filter (fun ρ => ¬small e ρ), (zmult e.2 ρ : ℝ) :=
    fun e => (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib]
  have hpart1 : ∑ e ∈ primSet Q, ∑ ρ ∈ (Z e).filter (small e), (zmult e.2 ρ : ℝ) ≤ Cz * H ^ 2 := by
    have hb : ∀ e ∈ primSet Q, ∑ ρ ∈ (Z e).filter (small e), (zmult e.2 ρ : ℝ) ≤
        if e.1 = 1 then Cz * H ^ 2 else 0 := by
      intro e he
      have he' := he
      unfold primSet at he'
      rw [Finset.mem_sigma, Finset.mem_filter] at he'
      split_ifs with h1
      · apply hsmall H hH1 e.1 h1 e.2 he'.2.2
        intro ρ hρ
        rw [Finset.mem_filter] at hρ
        obtain ⟨h0, hne, hre, _⟩ := hZ e ρ hρ.1
        exact ⟨h0, hne, by linarith, hρ.2.2⟩
      · rw [Finset.sum_eq_zero]
        intro ρ hρ
        exact absurd (Finset.mem_filter.mp hρ).2.1 h1
    refine (Finset.sum_le_sum hb).trans ?_
    rw [← Finset.sum_filter]
    rw [Finset.sum_const, nsmul_eq_mul]
    have := card_primSet_one Q
    have h1 : (((primSet Q).filter (fun e => e.1 = 1)).card : ℝ) ≤ 1 := by exact_mod_cast this
    have : 0 ≤ Cz * H ^ 2 := by positivity
    nlinarith
  set Z' : (Σ r : ℕ, DirichletCharacter ℂ r) → Finset ℂ := fun e => (Z e).filter (fun ρ => ¬small e ρ)
  set Mb := 10 + 10 * C1 K * Real.log ((Q : ℝ) * (T + 1 : ℕ)) * η
  have hbox : ∀ e ∈ primSet Q, ∑ ρ ∈ Z' e, (zmult e.2 ρ : ℝ) ≤ ((Z' e).image (boxIdx η)).card * Mb := by
    intro e he
    unfold primSet at he
    rw [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter] at he
    apply char_box_bound hK hup hQ hT he.1.1 he.1.2 e.2 he.2.2 hη0 (by linarith)
    intro ρ hρ
    obtain ⟨h0, hne, hre, him⟩ := hZ e ρ (Finset.mem_filter.mp hρ).1
    exact ⟨h0, hne, hre, him⟩
  have hreps := rep_count (primSet Q) Z' hη0 (Cnt := C₀ * Real.exp (c₀ * A)) (fun P hP hsepP => by
    apply hsep Q T hQ hT hBst A hA1 hA2 P _ hsepP
    intro p hp
    obtain ⟨hpE, hpZ⟩ := hP p hp
    have hpE' := hpE
    unfold primSet at hpE'
    rw [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter] at hpE'
    have hpZ' := Finset.mem_filter.mp hpZ
    obtain ⟨h0, hne, hre, him⟩ := hZ p.1 p.2 hpZ'.1
    haveI : NeZero p.1.1 := ⟨by omega⟩
    refine ⟨⟨hpE'.1.1, hpE'.1.2, hpE'.2.2, hre, re_lt_one_of_zero p.1.2 h0 hne, him⟩, h0, hne, ?_⟩
    intro h1
    have := hpZ'.2
    simp only [small, not_and, not_lt] at this
    exact this h1)
  have hMb : Mb ≤ 10 + 20 * C1 K * A := by
    have hlog : Real.log ((Q : ℝ) * (T + 1 : ℕ)) ≤ 2 * L := by
      have hTR : (2 : ℝ) ≤ T := by exact_mod_cast hT
      have h1 : Real.log ((Q : ℝ) * (T + 1 : ℕ)) ≤ Real.log (2 * ((Q : ℝ) * T)) :=
        Real.log_le_log (by push_cast; positivity) (by push_cast; nlinarith)
      have hQT0 : (Q : ℝ) * T ≠ 0 := mul_ne_zero (by exact_mod_cast (show Q ≠ 0 by omega))
        (by exact_mod_cast (show T ≠ 0 by omega))
      rw [Real.log_mul (by norm_num) hQT0] at h1
      have : Real.log 2 ≤ L := by
        have := Real.log_le_log (by norm_num) (show (2 : ℝ) ≤ (Q : ℝ) * T by
          have : (2 : ℝ) ≤ Q := by exact_mod_cast hQ
          nlinarith)
        linarith
      linarith
    have e : 10 * C1 K * Real.log ((Q : ℝ) * (T + 1 : ℕ)) * η ≤ 10 * C1 K * (2 * L) * η := by
      gcongr
    have hL0 : L ≠ 0 := by linarith
    have e2 : 10 * C1 K * (2 * L) * η = 20 * C1 K * A := by simp only [η]; field_simp; ring
    simp only [Mb]; linarith
  have hMb0 : 0 ≤ Mb := by
    have : 0 ≤ Real.log ((Q : ℝ) * (T + 1 : ℕ)) := Real.log_nonneg (by
      have : (2 : ℝ) ≤ Q := by exact_mod_cast hQ
      have : (1 : ℝ) ≤ (T + 1 : ℕ) := by push_cast; linarith
      push_cast at this ⊢; nlinarith)
    positivity
  have hpart2 : ∑ e ∈ primSet Q, ∑ ρ ∈ Z' e, (zmult e.2 ρ : ℝ) ≤
      (10 + 20 * C1 K * A) * (2 * (C₀ * Real.exp (c₀ * A))) := by
    refine (Finset.sum_le_sum hbox).trans ?_
    rw [← Finset.sum_mul, mul_comm]
    exact mul_le_mul hMb hreps (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) (by positivity)
  have hA0 : 0 ≤ A := by linarith
  have hE1 : H ^ 2 ≤ Real.exp (3 * c₀ * A) := by
    rw [← Real.exp_nat_mul]; apply Real.exp_le_exp.mpr; push_cast; nlinarith
  have hE2 : (10 + 20 * C1 K * A) * Real.exp (c₀ * A) ≤ (10 + 20 * C1 K) * Real.exp (3 * c₀ * A) := by
    have h1 : 10 + 20 * C1 K * A ≤ (10 + 20 * C1 K) * Real.exp A := by
      have := Real.add_one_le_exp A
      nlinarith
    have h2 : Real.exp A * Real.exp (c₀ * A) ≤ Real.exp (3 * c₀ * A) := by
      rw [← Real.exp_add]; apply Real.exp_le_exp.mpr; nlinarith
    calc (10 + 20 * C1 K * A) * Real.exp (c₀ * A) ≤ (10 + 20 * C1 K) * Real.exp A * Real.exp (c₀ * A) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = (10 + 20 * C1 K) * (Real.exp A * Real.exp (c₀ * A)) := by ring
      _ ≤ (10 + 20 * C1 K) * Real.exp (3 * c₀ * A) := by gcongr
  have hE0 := Real.exp_pos (3 * c₀ * A)
  calc ∑ e ∈ primSet Q, ∑ ρ ∈ (Z e).filter (small e), (zmult e.2 ρ : ℝ) +
        ∑ e ∈ primSet Q, ∑ ρ ∈ Z' e, (zmult e.2 ρ : ℝ)
      ≤ Cz * H ^ 2 + (10 + 20 * C1 K * A) * (2 * (C₀ * Real.exp (c₀ * A))) := add_le_add hpart1 hpart2
    _ ≤ Cz * Real.exp (3 * c₀ * A) + 2 * C₀ * ((10 + 20 * C1 K) * Real.exp (3 * c₀ * A)) := by
        have := mul_le_mul_of_nonneg_left hE1 hCz.le
        have := mul_le_mul_of_nonneg_left hE2 (by positivity : (0 : ℝ) ≤ 2 * C₀)
        nlinarith
    _ = (Cz + 2 * C₀ * (10 + 20 * C1 K)) * Real.exp (3 * c₀ * A) := by ring
theorem logFree : LogFreeDensityStmt := by
  obtain ⟨Ct, hCt, htriv⟩ := triv_count
  obtain ⟨Cm, c₀, Bst, hCm, hc₀, hmain⟩ := main_count
  set B₁ := max Bst (Real.exp 10000)
  have hB₁ : 0 < B₁ := lt_of_lt_of_le (Real.exp_pos _) (le_max_right _ _)
  refine ⟨Ct * B₁ ^ 3 + Ct + Cm * Real.exp (3 * c₀), 30000 + 3 * c₀, by positivity, by positivity,
    fun Q T hQ hT α hα Z hZ => ?_⟩
  rw [sum_primSet Q (fun e => ∑ ρ ∈ Z e, (zmult e.2 ρ : ℝ))]
  set S := ∑ e ∈ primSet Q, ∑ ρ ∈ Z e, (zmult e.2 ρ : ℝ)
  set B := (Q : ℝ) * T
  have hQR : (2 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hTR : (2 : ℝ) ≤ T := by exact_mod_cast hT
  have hB4 : 4 ≤ B := by simp only [B]; nlinarith
  have hB0 : 0 < B := by linarith
  set L := Real.log B
  have hL := log_QT_ge hQ hT
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun e _ => Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hRHS0 : 0 ≤ (Ct * B₁ ^ 3 + Ct + Cm * Real.exp (3 * c₀)) * B ^ ((30000 + 3 * c₀) * (1 - α)) := by
    positivity
  have hT3 : S ≤ Ct * B ^ 3 := htriv Q T hQ hT Z (fun e ρ hρ => by
    obtain ⟨h0, h1, h2, h3⟩ := hZ e ρ hρ
    exact ⟨h0, h1, by linarith, h3⟩)
  by_cases hα1 : 1 < α
  · have : S = 0 := by
      apply Finset.sum_eq_zero; intro e he
      apply Finset.sum_eq_zero; intro ρ hρ
      obtain ⟨h0, h1, h2, _⟩ := hZ e ρ hρ
      unfold primSet at he
      rw [Finset.mem_sigma, Finset.mem_Icc] at he
      haveI : NeZero e.1 := ⟨by omega⟩
      have := re_lt_one_of_zero e.2 h0 h1
      linarith
    rw [this]; exact hRHS0
  push Not at hα1
  have hexp0 : 0 ≤ (30000 + 3 * c₀) * (1 - α) := by
    apply mul_nonneg (by positivity); linarith
  have hBpow1 : 1 ≤ B ^ ((30000 + 3 * c₀) * (1 - α)) := Real.one_le_rpow (by linarith) hexp0
  have hC1 : Ct * B₁ ^ 3 ≤ Ct * B₁ ^ 3 + Ct + Cm * Real.exp (3 * c₀) := by
    have : 0 ≤ Cm * Real.exp (3 * c₀) := by positivity
    linarith
  have hC2 : Ct ≤ Ct * B₁ ^ 3 + Ct + Cm * Real.exp (3 * c₀) := by
    have : 0 ≤ Cm * Real.exp (3 * c₀) := by positivity
    have : 0 ≤ Ct * B₁ ^ 3 := by positivity
    linarith
  have hC3 : Cm * Real.exp (3 * c₀) ≤ Ct * B₁ ^ 3 + Ct + Cm * Real.exp (3 * c₀) := by
    have : 0 ≤ Ct * B₁ ^ 3 := by positivity
    linarith
  by_cases hBsmall : B < B₁
  ·
    calc S ≤ Ct * B ^ 3 := hT3
      _ ≤ Ct * B₁ ^ 3 := by gcongr
      _ ≤ (Ct * B₁ ^ 3 + Ct + Cm * Real.exp (3 * c₀)) * 1 := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left hBpow1 (by positivity)
  push Not at hBsmall
  by_cases hfar : 1 / 10000 ≤ 1 - α
  ·
    have h3 : (3 : ℝ) ≤ (30000 + 3 * c₀) * (1 - α) := by nlinarith
    have hB3 : B ^ 3 ≤ B ^ ((30000 + 3 * c₀) * (1 - α)) := by
      rw [← Real.rpow_natCast]; push_cast
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) h3
    calc S ≤ Ct * B ^ 3 := hT3
      _ ≤ Ct * B ^ ((30000 + 3 * c₀) * (1 - α)) := by gcongr
      _ ≤ _ := mul_le_mul_of_nonneg_right hC2 (by positivity)
  push Not at hfar
  have hL10 : 10000 ≤ L := by
    have : Real.exp 10000 ≤ B := le_trans (le_max_right _ _) hBsmall
    rw [Real.le_log_iff_exp_le hB0]; exact this
  set A := max ((1 - α) * L) 1
  have hA1 : 1 ≤ A := le_max_right _ _
  have hA2 : A ≤ L / 10000 := by
    apply max_le
    · have : 0 ≤ L := by linarith
      nlinarith
    · rw [le_div_iff₀ (by norm_num)]; linarith
  have hmc := hmain Q T hQ hT (le_trans (le_max_left _ _) hBsmall) A hA1 hA2 Z (fun e ρ hρ => by
    obtain ⟨h0, h1, h2, h3⟩ := hZ e ρ hρ
    refine ⟨h0, h1, ?_, h3⟩
    have : (1 - α) * L ≤ A := le_max_left _ _
    have : 1 - α ≤ A / L := by rw [le_div_iff₀ (by linarith)]; linarith
    linarith)
  have hAexp : Real.exp (3 * c₀ * A) ≤ Real.exp (3 * c₀) * B ^ ((30000 + 3 * c₀) * (1 - α)) := by
    rw [Real.rpow_def_of_pos hB0, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hAle : A ≤ (1 - α) * L + 1 := by
      apply max_le
      · linarith
      · have : 0 ≤ (1 - α) * L := mul_nonneg (by linarith) (by linarith)
        linarith
    have h0 : 0 ≤ (1 - α) * L := mul_nonneg (by linarith) (by linarith)
    have hc0 : 0 ≤ c₀ := by linarith
    have : 3 * c₀ * A ≤ 3 * c₀ * ((1 - α) * L + 1) := by gcongr
    have : 3 * c₀ * ((1 - α) * L) ≤ L * ((30000 + 3 * c₀) * (1 - α)) := by nlinarith
    linarith
  calc S ≤ Cm * Real.exp (3 * c₀ * A) := hmc
    _ ≤ Cm * (Real.exp (3 * c₀) * B ^ ((30000 + 3 * c₀) * (1 - α))) := by gcongr
    _ = Cm * Real.exp (3 * c₀) * B ^ ((30000 + 3 * c₀) * (1 - α)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hC3 (by positivity)
end Gallagher
end

theorem OMA.solution : OMA.R_Erdos10_erdos_10_variants_gallagher_R1_H2_R2.H2 :=
  fun h => Gallagher.shortIntervalK_of_zeros h Gallagher.logFree Gallagher.zero_free
