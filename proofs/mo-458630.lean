import OMAStatements.S_mo_458630
import Mathlib

open OMA.S_mo_458630

namespace OMA.P_mo_458630

open Polynomial

theorem vs_smul_zero {K V : Type} [Field K] [AddCommGroup V] {smul : K → V → V}
    (hV : IsVectorSpace smul) (a : K) : smul a 0 = 0 := by
  have h1 := hV.1 a 0 0
  rw [add_zero] at h1
  have h2 : smul a 0 + 0 = smul a 0 + smul a 0 := by rw [add_zero]; exact h1
  exact (add_left_cancel h2).symm

theorem vs_zero_smul {K V : Type} [Field K] [AddCommGroup V] {smul : K → V → V}
    (hV : IsVectorSpace smul) (x : V) : smul 0 x = 0 := by
  have h1 := hV.2.1 0 0 x
  rw [add_zero] at h1
  have h2 : smul 0 x + 0 = smul 0 x + smul 0 x := by rw [add_zero]; exact h1
  exact (add_left_cancel h2).symm

def mkModule {K V : Type} [Field K] [AddCommGroup V] (smul : K → V → V)
    (hV : IsVectorSpace smul) : Module K V where
  smul := smul
  one_smul := hV.2.2.2
  mul_smul := hV.2.2.1
  smul_zero := vs_smul_zero hV
  smul_add := hV.1
  add_smul := hV.2.1
  zero_smul := vs_zero_smul hV

theorem lin_zero {K V : Type} [Field K] [AddCommGroup V] {smul : K → V → V}
    {G : V → V} (hG : IsLinear smul G) : G 0 = 0 :=
  (AddMonoidHom.mk' G hG.1).map_zero

theorem lin_sub {K V : Type} [Field K] [AddCommGroup V] {smul : K → V → V}
    {G : V → V} (hG : IsLinear smul G) (x y : V) : G (x - y) = G x - G y :=
  (AddMonoidHom.mk' G hG.1).map_sub x y

theorem opPow_comm {V : Type} (T G : V → V) (h : ∀ v, T (G v) = G (T v)) :
    ∀ n v, opPow T n (G v) = G (opPow T n v) := by
  intro n
  induction n with
  | zero => intro v; rfl
  | succ n ih => intro v; show T (opPow T n (G v)) = G (T (opPow T n v)); rw [ih, h]

theorem polyEval_lin {K V : Type} [Field K] [AddCommGroup V] (smul : K → V → V)
    (hV : IsVectorSpace smul) (T : V → V) (hT : IsLinear smul T) :
    ∀ P, IsLinear smul (polyEvalOp smul P T) := by
  intro P
  induction P with
  | nil =>
    refine ⟨fun x y => ?_, fun a x => ?_⟩
    · show (0 : V) = 0 + 0; rw [add_zero]
    · show (0 : V) = smul a 0; rw [vs_smul_zero hV]
  | cons c rest ih =>
    refine ⟨fun x y => ?_, fun a x => ?_⟩
    · show smul c (x + y) + T (polyEvalOp smul rest T (x + y)) =
        (smul c x + T (polyEvalOp smul rest T x)) + (smul c y + T (polyEvalOp smul rest T y))
      rw [ih.1, hT.1, hV.1]; abel
    · show smul c (smul a x) + T (polyEvalOp smul rest T (smul a x)) =
        smul a (smul c x + T (polyEvalOp smul rest T x))
      rw [ih.2, hT.2, hV.1, ← hV.2.2.1, ← hV.2.2.1, mul_comm]

theorem polyEval_comm {K V : Type} [Field K] [AddCommGroup V] (smul : K → V → V)
    (T G : V → V) (hG : IsLinear smul G) (hTG : ∀ v, T (G v) = G (T v)) :
    ∀ P v, polyEvalOp smul P T (G v) = G (polyEvalOp smul P T v) := by
  intro P
  induction P with
  | nil => intro v; show (0 : V) = G 0; rw [lin_zero hG]
  | cons c rest ih =>
    intro v
    show smul c (G v) + T (polyEvalOp smul rest T (G v)) =
      G (smul c v + T (polyEvalOp smul rest T v))
    rw [ih, hG.1, hG.2, hTG]

theorem part1 (K V : Type) [Field K] [AddCommGroup V] (smul : K → V → V)
    (hV : IsVectorSpace smul) (E F H : V → V) (hR : IsSl2Rep smul E F H) :
    IsLinear smul (casimir smul E F H) ∧
    (∀ v, casimir smul E F H (E v) = E (casimir smul E F H v)) ∧
    (∀ v, casimir smul E F H (F v) = F (casimir smul E F H v)) ∧
    (∀ v, casimir smul E F H (H v) = H (casimir smul E F H v)) := by
  letI : Module K V := mkModule smul hV
  obtain ⟨hE, hF, hH, hHE, hHF, hEF⟩ := hR
  let E' : Module.End K V := ⟨⟨E, hE.1⟩, hE.2⟩
  let F' : Module.End K V := ⟨⟨F, hF.1⟩, hF.2⟩
  let H' : Module.End K V := ⟨⟨H, hH.1⟩, hH.2⟩
  have s2 : ∀ x : V, smul 2 x = x + x := fun x => two_smul K x
  have s4 : ∀ x : V, smul 4 x = (x + x) + (x + x) := by
    intro x
    rw [show (4 : K) = 2 + 2 by norm_num, hV.2.1, s2]
  have sm2 : ∀ x : V, smul (-2) x = -(x + x) := by
    intro x
    show ((-2 : K) • x) = _
    rw [neg_smul, two_smul]
  have hX : H' * E' - E' * H' - (E' + E') = 0 := by
    ext v
    show H (E v) - E (H v) - (E v + E v) = 0
    rw [hHE, s2, sub_self]
  have hY : E' * F' - F' * E' - H' = 0 := by
    ext v
    show E (F v) - F (E v) - H v = 0
    rw [hEF, sub_self]
  have hZ : H' * F' - F' * H' + (F' + F') = 0 := by
    ext v
    show H (F v) - F (H v) + (F v + F v) = 0
    rw [hHF, sm2, neg_add_cancel]
  let Ω : Module.End K V := H' * H' + (H' + H') + ((F' * E' + F' * E') + (F' * E' + F' * E'))
  have hΩ : ∀ v, casimir smul E F H v = Ω v := by
    intro v
    show H (H v) + smul 2 (H v) + smul 4 (F (E v)) =
      H (H v) + (H v + H v) + ((F (E v) + F (E v)) + (F (E v) + F (E v)))
    rw [s2, s4]
  have cE : Ω * E' = E' * Ω := by
    have key : Ω * E' - E' * Ω = H' * (H' * E' - E' * H' - (E' + E'))
        + (H' * E' - E' * H' - (E' + E')) * H' - 4 * ((E' * F' - F' * E' - H') * E') := by
      simp only [Ω]; noncomm_ring
    rw [hX, hY] at key
    simp only [mul_zero, zero_mul, add_zero, sub_zero] at key
    exact sub_eq_zero.mp key
  have cF : Ω * F' = F' * Ω := by
    have key : Ω * F' - F' * Ω = H' * (H' * F' - F' * H' + (F' + F'))
        + (H' * F' - F' * H' + (F' + F')) * H' + 4 * (F' * (E' * F' - F' * E' - H')) := by
      simp only [Ω]; noncomm_ring
    rw [hZ, hY] at key
    simp only [mul_zero, zero_mul, add_zero, sub_zero] at key
    exact sub_eq_zero.mp key
  have cH : Ω * H' = H' * Ω := by
    have key : Ω * H' - H' * Ω = -4 * (F' * (H' * E' - E' * H' - (E' + E')))
        - 4 * ((H' * F' - F' * H' + (F' + F')) * E') := by
      simp only [Ω]; noncomm_ring
    rw [hZ, hX] at key
    simp only [mul_zero, zero_mul, add_zero, sub_zero] at key
    exact sub_eq_zero.mp key
  refine ⟨⟨fun x y => ?_, fun a x => ?_⟩, fun v => ?_, fun v => ?_, fun v => ?_⟩
  · rw [hΩ, hΩ, hΩ]; exact map_add Ω x y
  · rw [hΩ, hΩ]; exact map_smul Ω a x
  · rw [hΩ, hΩ]; exact LinearMap.congr_fun cE v
  · rw [hΩ, hΩ]; exact LinearMap.congr_fun cF v
  · rw [hΩ, hΩ]; exact LinearMap.congr_fun cH v

theorem part2 (K V : Type) [Field K] [AddCommGroup V] (smul : K → V → V)
    (hV : IsVectorSpace smul) (E F H : V → V) (hR : IsSl2Rep smul E F H)
    (c₁ c₂ : K) (hc : c₁ ≠ c₂) (a b : ℕ) (T₁ T₂ : V → V)
    (hT₁ : ∀ v, T₁ v = casimir smul E F H v - smul c₁ v)
    (hT₂ : ∀ v, T₂ v = casimir smul E F H v - smul c₂ v)
    (hann : ∀ v, opPow T₁ a (opPow T₂ b v) = 0) :
    (∀ v, opPow T₁ a v = 0 →
      opPow T₁ a (E v) = 0 ∧ opPow T₁ a (F v) = 0 ∧ opPow T₁ a (H v) = 0) ∧
    (∀ v, opPow T₂ b v = 0 →
      opPow T₂ b (E v) = 0 ∧ opPow T₂ b (F v) = 0 ∧ opPow T₂ b (H v) = 0) ∧
    (∀ v, ∃ v₁ v₂, opPow T₁ a v₁ = 0 ∧ opPow T₂ b v₂ = 0 ∧ v = v₁ + v₂ ∧
      ∀ w₁ w₂, opPow T₁ a w₁ = 0 → opPow T₂ b w₂ = 0 → v = w₁ + w₂ →
        w₁ = v₁ ∧ w₂ = v₂) := by
  obtain ⟨hlin, hcE, hcF, hcH⟩ := part1 K V smul hV E F H hR
  have stab : ∀ (T : V → V) (c : K), (∀ v, T v = casimir smul E F H v - smul c v) →
      ∀ G : V → V, IsLinear smul G → (∀ v, casimir smul E F H (G v) = G (casimir smul E F H v)) →
      ∀ n v, opPow T n v = 0 → opPow T n (G v) = 0 := by
    intro T c hT G hG hcG n v h0
    have hTG : ∀ v, T (G v) = G (T v) := by
      intro v; rw [hT, hT, hcG, lin_sub hG, hG.2]
    rw [opPow_comm T G hTG n v, h0, lin_zero hG]
  refine ⟨fun v hv => ⟨stab T₁ c₁ hT₁ E hR.1 hcE a v hv, stab T₁ c₁ hT₁ F hR.2.1 hcF a v hv,
      stab T₁ c₁ hT₁ H hR.2.2.1 hcH a v hv⟩,
    fun v hv => ⟨stab T₂ c₂ hT₂ E hR.1 hcE b v hv, stab T₂ c₂ hT₂ F hR.2.1 hcF b v hv,
      stab T₂ c₂ hT₂ H hR.2.2.1 hcH b v hv⟩, ?_⟩
  letI : Module K V := mkModule smul hV
  let Ω : Module.End K V := ⟨⟨casimir smul E F H, hlin.1⟩, hlin.2⟩
  have hpow : ∀ (T : V → V) (c : K), (∀ v, T v = casimir smul E F H v - smul c v) →
      ∀ n v, opPow T n v = (aeval Ω ((X - C c) ^ n)) v := by
    intro T c hT n
    rw [map_pow, map_sub, aeval_X, aeval_C]
    induction n with
    | zero => intro v; rw [pow_zero]; rfl
    | succ n ih =>
      intro v
      rw [pow_succ', Module.End.mul_apply, ← ih]
      show T (opPow T n v) = _
      rw [hT, LinearMap.sub_apply, Module.algebraMap_end_apply]
      rfl
  have hcomm : ∀ p q : K[X], aeval Ω p * aeval Ω q = aeval Ω q * aeval Ω p := by
    intro p q; rw [← map_mul, ← map_mul, mul_comm]
  have hcop : IsCoprime ((X - C c₁) ^ a) ((X - C c₂) ^ b) :=
    (isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hc).isUnit).pow
  obtain ⟨u₁, u₂, hu⟩ := hcop
  have hu' := congrArg (aeval Ω) hu
  rw [map_add, map_mul, map_mul, map_one] at hu'
  set PA := aeval Ω ((X - C c₁) ^ a) with hPA
  set PB := aeval Ω ((X - C c₂) ^ b) with hPB
  set U₁ := aeval Ω u₁
  set U₂ := aeval Ω u₂
  have hA : ∀ v, opPow T₁ a v = PA v := hpow T₁ c₁ hT₁ a
  have hB : ∀ v, opPow T₂ b v = PB v := hpow T₂ c₂ hT₂ b
  have hAB : ∀ v, PA (PB v) = 0 := by intro v; rw [← hB, ← hA]; exact hann v
  have hBA : ∀ v, PB (PA v) = 0 := by
    intro v
    rw [← Module.End.mul_apply, ← hcomm, Module.End.mul_apply]; exact hAB v
  have hdec : ∀ v, U₁ (PA v) + U₂ (PB v) = v := by
    intro v
    have := LinearMap.congr_fun hu' v
    simpa using this
  intro v
  refine ⟨U₂ (PB v), U₁ (PA v), ?_, ?_, ?_, ?_⟩
  · rw [hA, ← Module.End.mul_apply, hcomm, Module.End.mul_apply, hAB, map_zero]
  · rw [hB, ← Module.End.mul_apply, hcomm, Module.End.mul_apply, hBA, map_zero]
  · rw [add_comm]; exact (hdec v).symm
  · intro w₁ w₂ h1 h2 hv
    rw [hA] at h1
    rw [hB] at h2
    have hv1 : PA (U₂ (PB v)) = 0 := by
      rw [← Module.End.mul_apply, hcomm, Module.End.mul_apply, hAB, map_zero]
    have hv2 : PB (U₁ (PA v)) = 0 := by
      rw [← Module.End.mul_apply, hcomm, Module.End.mul_apply, hBA, map_zero]
    have hsum : U₂ (PB v) + U₁ (PA v) = w₁ + w₂ := by rw [← hv, add_comm]; exact hdec v
    have hd1 : w₁ - U₂ (PB v) = U₁ (PA v) - w₂ := by
      rw [sub_eq_sub_iff_add_eq_add, ← hsum]; exact add_comm _ _
    set d := w₁ - U₂ (PB v) with hd
    have hPAd : PA d = 0 := by rw [hd, map_sub, h1, hv1, sub_self]
    have hPBd : PB d = 0 := by rw [hd1, map_sub, h2, hv2, sub_self]
    have hd0 : d = 0 := by rw [← hdec d, hPAd, hPBd, map_zero, map_zero, add_zero]
    have e1 : w₁ = U₂ (PB v) := by rw [hd] at hd0; exact sub_eq_zero.mp hd0
    refine ⟨e1, ?_⟩
    rw [e1] at hsum
    exact (add_left_cancel hsum).symm

/-! Part 3 -/

section P3

variable {K : Type} [Field K]

theorem elem_zero : IsUnivElem (univZero : ℕ → ℕ → K) :=
  ⟨⟨0, fun _ _ _ => rfl⟩, fun _ => ⟨0, fun _ _ => rfl⟩⟩

theorem elem_v0 : IsUnivElem (univV0 : ℕ → ℕ → K) := by
  refine ⟨⟨1, fun n hn k => ?_⟩, fun n => ⟨1, fun k hk => ?_⟩⟩
  · simp [univV0]; omega
  · simp [univV0]; omega

theorem elem_add {u v : ℕ → ℕ → K} (hu : IsUnivElem u) (hv : IsUnivElem v) :
    IsUnivElem (univAdd u v) := by
  obtain ⟨⟨N1, h1⟩, r1⟩ := hu
  obtain ⟨⟨N2, h2⟩, r2⟩ := hv
  refine ⟨⟨max N1 N2, fun n hn k => ?_⟩, fun n => ?_⟩
  · simp [univAdd, h1 n (le_of_max_le_left hn) k, h2 n (le_of_max_le_right hn) k]
  · obtain ⟨d1, e1⟩ := r1 n
    obtain ⟨d2, e2⟩ := r2 n
    exact ⟨max d1 d2, fun k hk => by
      simp [univAdd, e1 k (le_of_max_le_left hk), e2 k (le_of_max_le_right hk)]⟩

theorem elem_smul (a : K) {u : ℕ → ℕ → K} (hu : IsUnivElem u) : IsUnivElem (univSmul a u) := by
  obtain ⟨⟨N1, h1⟩, r1⟩ := hu
  refine ⟨⟨N1, fun n hn k => ?_⟩, fun n => ?_⟩
  · simp [univSmul, h1 n hn k]
  · obtain ⟨d1, e1⟩ := r1 n
    exact ⟨d1, fun k hk => by simp [univSmul, e1 k hk]⟩

theorem elem_E {u : ℕ → ℕ → K} (hu : IsUnivElem u) : IsUnivElem (univE u) := by
  obtain ⟨⟨N1, h1⟩, r1⟩ := hu
  refine ⟨⟨N1, fun n hn k => ?_⟩, fun n => ?_⟩
  · have hz : ∀ j, u (n + 1) j = 0 := fun j => h1 (n + 1) (by omega) j
    simp [univE, polyMulT, hz]
  · obtain ⟨d1, e1⟩ := r1 (n + 1)
    refine ⟨d1 + 1, fun k hk => ?_⟩
    have hk0 : k ≠ 0 := by omega
    simp [univE, polyMulT, hk0, e1 (k - 1) (by omega), e1 k (by omega)]

theorem elem_F {u : ℕ → ℕ → K} (hu : IsUnivElem u) : IsUnivElem (univF u) := by
  obtain ⟨⟨N1, h1⟩, r1⟩ := hu
  refine ⟨⟨N1 + 1, fun n hn k => ?_⟩, fun n => ?_⟩
  · have hn0 : n ≠ 0 := by omega
    simp [univF, hn0, h1 (n - 1) (by omega) k]
  · rcases n with _ | n
    · exact ⟨0, fun k _ => by simp [univF]⟩
    · obtain ⟨d1, e1⟩ := r1 n
      exact ⟨d1, fun k hk => by simp [univF, e1 k hk]⟩

theorem elem_H {u : ℕ → ℕ → K} (hu : IsUnivElem u) : IsUnivElem (univH u) := by
  obtain ⟨⟨N1, h1⟩, r1⟩ := hu
  refine ⟨⟨N1, fun n hn k => ?_⟩, fun n => ?_⟩
  · have hz : ∀ j, u n j = 0 := fun j => h1 n hn j
    simp [univH, polyMulT, hz]
  · obtain ⟨d1, e1⟩ := r1 n
    refine ⟨d1 + 1, fun k hk => ?_⟩
    have hk0 : k ≠ 0 := by omega
    simp [univH, polyMulT, hk0, e1 (k - 1) (by omega), e1 k (by omega)]

theorem comm_HE (u : ℕ → ℕ → K) (n k : ℕ) :
    univH (univE u) n k - univE (univH u) n k = (2 : K) * univE u n k := by
  rcases k with _ | _ | k <;> simp [univH, univE, polyMulT] <;> ring

theorem comm_HF (u : ℕ → ℕ → K) (n k : ℕ) :
    univH (univF u) n k - univF (univH u) n k = (-2 : K) * univF u n k := by
  rcases n with _ | n <;> rcases k with _ | k <;> simp [univH, univF, polyMulT] <;> ring

theorem comm_EF (u : ℕ → ℕ → K) (n k : ℕ) :
    univE (univF u) n k - univF (univE u) n k = univH u n k := by
  rcases n with _ | n <;> rcases k with _ | k <;> simp [univH, univE, univF, polyMulT] <;> ring

theorem cas_formula (u : ℕ → ℕ → K) (n k : ℕ) :
    univCasimir u n k = polyMulT (polyMulT (u n)) k + (2 : K) * polyMulT (u n) k := by
  rcases n with _ | n <;> rcases k with _ | _ | k <;>
    simp [univCasimir, univH, univE, univF, polyMulT] <;> ring

theorem polyEval_v0 : ∀ (P : List K) (hne : P ≠ []),
    univPolyEval P univV0 0 (2 * (P.length - 1)) = P.getLast hne ∧
    ∀ k, 2 * (P.length - 1) < k → univPolyEval P univV0 0 k = 0 := by
  intro P
  induction P with
  | nil => intro h; exact absurd rfl h
  | cons a rest ih =>
    intro _
    by_cases hr : rest = []
    · subst hr
      refine ⟨?_, fun k hk => ?_⟩
      · simp [univPolyEval, univAdd, univSmul, univV0, cas_formula, univZero, polyMulT]
      · have hk0 : k ≠ 0 := by simp at hk; omega
        simp [univPolyEval, univAdd, univSmul, univV0, cas_formula, univZero, polyMulT, hk0]
    · obtain ⟨h1, h2⟩ := ih hr
      have hpos := List.length_pos_of_ne_nil hr
      obtain ⟨m, hm⟩ : ∃ m, rest.length = m + 1 := ⟨rest.length - 1, by omega⟩
      rw [hm, Nat.add_sub_cancel] at h1 h2
      rw [List.getLast_cons hr]
      have hl : (a :: rest).length - 1 = m + 1 := by simp [hm]
      rw [hl]
      refine ⟨?_, fun k hk => ?_⟩
      · have e : 2 * (m + 1) = 2 * m + 1 + 1 := by ring
        rw [e]
        show univAdd (univSmul a univV0) (univCasimir (univPolyEval rest univV0)) 0 (2 * m + 1 + 1) = _
        simp only [univAdd, univSmul, univV0, cas_formula, polyMulT]
        simp only [Nat.add_one_ne_zero, and_false, if_false, mul_zero, zero_add,
          Nat.add_sub_cancel, ite_false]
        rw [h1, h2 (2 * m + 1) (by omega)]
        simp
      · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 + 1 := ⟨k - 2, by omega⟩
        show univAdd (univSmul a univV0) (univCasimir (univPolyEval rest univV0)) 0 (j + 1 + 1) = 0
        simp only [univAdd, univSmul, univV0, cas_formula, polyMulT]
        simp only [Nat.add_one_ne_zero, and_false, if_false, mul_zero, zero_add,
          Nat.add_sub_cancel, ite_false]
        rw [h2 j (by omega), h2 (j + 1) (by omega)]
        simp

theorem finSum_eq {M : Type} [AddCommMonoid M] : ∀ (n : ℕ) (f : Fin n → M), finSum f = ∑ i, f i
  | 0, f => by simp [finSum]
  | n + 1, f => by
    show finSum (fun i => f i.castSucc) + f (Fin.last n) = _
    rw [finSum_eq n, Fin.sum_univ_castSucc]

theorem polyMul_eq (q : ℕ → K) (u : ℕ → ℕ → K) (n k : ℕ) :
    univPolyMul q u n k = ∑ i ∈ Finset.range (k + 1), q i * u n (k - i) := by
  unfold univPolyMul
  rw [finSum_eq]
  exact Fin.sum_univ_eq_sum_range (fun i => q i * u n (k - i)) (k + 1)

def row0 (p : ℕ → K) : ℕ → ℕ → K := fun n k => if n = 0 then p k else 0

theorem elem_row0 {p : ℕ → K} {d : ℕ} (hp : ∀ k, d ≤ k → p k = 0) : IsUnivElem (row0 p) := by
  refine ⟨⟨1, fun n hn k => ?_⟩, fun n => ⟨d, fun k hk => ?_⟩⟩
  · have : n ≠ 0 := by omega
    simp [row0, this]
  · by_cases hn : n = 0 <;> simp [row0, hn, hp k hk]

theorem conv_zero (q : ℕ → K) : univPolyMul q univZero = univZero := by
  funext n k; simp [polyMul_eq, univZero]

theorem conv_add (q : ℕ → K) (u v : ℕ → ℕ → K) :
    univPolyMul q (univAdd u v) = univAdd (univPolyMul q u) (univPolyMul q v) := by
  funext n k; simp [polyMul_eq, univAdd, mul_add, Finset.sum_add_distrib]

theorem conv_smul (q : ℕ → K) (a : K) (u : ℕ → ℕ → K) :
    univPolyMul q (univSmul a u) = univSmul a (univPolyMul q u) := by
  funext n k
  simp only [polyMul_eq, univSmul, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => by ring)

theorem conv_F (q : ℕ → K) (u : ℕ → ℕ → K) :
    univF (univPolyMul q u) = univPolyMul q (univF u) := by
  funext n k
  rcases n with _ | n <;> simp [univF, polyMul_eq]

theorem conv_H (q : ℕ → K) (u : ℕ → ℕ → K) :
    univH (univPolyMul q u) = univPolyMul q (univH u) := by
  funext n k
  simp only [univH, polyMul_eq, polyMulT, mul_sub, Finset.sum_sub_distrib]
  congr 1
  · rcases k with _ | k
    · simp
    · rw [if_neg (Nat.add_one_ne_zero k), Nat.add_sub_cancel, Finset.sum_range_succ _ (k + 1)]
      simp only [Nat.sub_self, ↓reduceIte, mul_zero, add_zero]
      refine Finset.sum_congr rfl (fun i hi => ?_)
      have hi' : i < k + 1 := Finset.mem_range.mp hi
      have h1 : k + 1 - i ≠ 0 := by omega
      have h2 : k + 1 - i - 1 = k - i := by omega
      rw [if_neg h1, h2]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => by ring)

theorem conv_v0 (q : ℕ → K) : univPolyMul q univV0 = row0 q := by
  funext n k
  rw [polyMul_eq]
  by_cases hn : n = 0
  · subst hn
    simp only [univV0, true_and, row0, if_true]
    rw [Finset.sum_eq_single k]
    · simp
    · intro b hb hbk
      have hb' := Finset.mem_range.mp hb
      have : k - b ≠ 0 := by omega
      simp [this]
    · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self k)) h
  · simp [univV0, row0, hn]

theorem gen (S : (ℕ → ℕ → K) → Prop) (h0 : S univZero) (hv0 : S univV0)
    (hadd : ∀ u v, IsUnivElem u → IsUnivElem v → S u → S v → S (univAdd u v))
    (hsmul : ∀ a u, IsUnivElem u → S u → S (univSmul a u))
    (hF : ∀ u, IsUnivElem u → S u → S (univF u))
    (hH : ∀ u, IsUnivElem u → S u → S (univH u)) :
    ∀ u, IsUnivElem u → S u := by
  have hrow : ∀ d (p : ℕ → K), (∀ k, d ≤ k → p k = 0) → S (row0 p) := by
    intro d
    induction d with
    | zero =>
      intro p hp
      have : row0 p = univZero := by
        funext n k; simp [row0, univZero, hp k (Nat.zero_le k)]
      rw [this]; exact h0
    | succ d ih =>
      intro p hp
      have hp' : ∀ k, d ≤ k → p (k + 1) = 0 := fun k hk => hp (k + 1) (by omega)
      have e : row0 p = univAdd (univSmul (p 0) univV0) (univH (row0 (fun k => p (k + 1)))) := by
        funext n k
        rcases n with _ | n <;> rcases k with _ | k <;>
          simp [row0, univAdd, univSmul, univV0, univH, polyMulT]
      rw [e]
      exact hadd _ _ (elem_smul _ elem_v0) (elem_H (elem_row0 hp')) (hsmul _ _ elem_v0 hv0)
        (hH _ (elem_row0 hp') (ih _ hp'))
  have hN : ∀ N u, IsUnivElem u → (∀ n, N ≤ n → ∀ k, u n k = 0) → S u := by
    intro N
    induction N with
    | zero =>
      intro u _ hu
      have : u = univZero := by funext n k; exact hu n (Nat.zero_le n) k
      rw [this]; exact h0
    | succ N ih =>
      intro u hu hNu
      obtain ⟨⟨N0, hN0⟩, r⟩ := hu
      have hsh : IsUnivElem (fun n k => u (n + 1) k) :=
        ⟨⟨N0, fun n hn k => hN0 (n + 1) (by omega) k⟩, fun n => r (n + 1)⟩
      obtain ⟨d0, hd0⟩ := r 0
      have e : u = univAdd (row0 (u 0)) (univF (fun n k => u (n + 1) k)) := by
        funext n k
        rcases n with _ | n <;> simp [univAdd, row0, univF]
      rw [e]
      exact hadd _ _ (elem_row0 hd0) (elem_F hsh) (hrow _ _ hd0)
        (hF _ hsh (ih _ hsh (fun n hn k => hNu (n + 1) (by omega) k)))
  intro u hu
  obtain ⟨N, hNu⟩ := hu.1
  exact hN N u hu hNu

theorem top_index (q : ℕ → K) : ∀ d, (∀ k, d ≤ k → q k = 0) → (∃ k, q k ≠ 0) →
    ∃ D, q D ≠ 0 ∧ ∀ j, D < j → q j = 0 := by
  intro d
  induction d with
  | zero => intro h ⟨k, hk⟩; exact absurd (h k (Nat.zero_le k)) hk
  | succ d ih =>
    intro h hex
    by_cases hd : q d = 0
    · exact ih (fun k hk => by
        rcases Nat.eq_or_lt_of_le hk with h' | h'
        · rw [← h']; exact hd
        · exact h k h') hex
    · exact ⟨d, hd, fun j hj => h j hj⟩

theorem q_idem (q : ℕ → K) (hq : ∃ d, ∀ k, d ≤ k → q k = 0)
    (hqq : ∀ k, ∑ i ∈ Finset.range (k + 1), q i * q (k - i) = q k) :
    (∀ k, q k = 0) ∨ (∀ k, q k = if k = 0 then 1 else 0) := by
  by_cases hall : ∀ k, q k = 0
  · exact Or.inl hall
  right
  push Not at hall
  obtain ⟨d, hd⟩ := hq
  obtain ⟨D, hqD, hD⟩ := top_index q d hd hall
  have h2D := hqq (2 * D)
  rw [Finset.sum_eq_single D] at h2D
  · have e : 2 * D - D = D := by omega
    rw [e] at h2D
    have hD0 : D = 0 := by
      by_contra hne
      rw [hD (2 * D) (by omega)] at h2D
      exact hqD (mul_self_eq_zero.mp h2D)
    subst hD0
    have hq0 : q 0 = 1 := by
      simp only [Nat.mul_zero] at h2D
      exact mul_right_cancel₀ hqD (h2D.trans (one_mul _).symm)
    intro k
    split_ifs with hk
    · rw [hk]; exact hq0
    · exact hD k (by omega)
  · intro i hi hiD
    have hi' := Finset.mem_range.mp hi
    rcases lt_or_gt_of_ne hiD with h | h
    · rw [hD (2 * D - i) (by omega), mul_zero]
    · rw [hD i h, zero_mul]
  · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h

theorem part3 (hchar : ∀ m : ℕ, ((m + 1 : ℕ) : K) ≠ 0) :
      (IsUnivElem (K := K) univV0 ∧
       (∀ u : ℕ → ℕ → K, IsUnivElem u → IsUnivElem (univE u) ∧ IsUnivElem (univF u) ∧ IsUnivElem (univH u)) ∧
       (∀ (u : ℕ → ℕ → K) n k, univH (univE u) n k - univE (univH u) n k = (2 : K) * univE u n k) ∧
       (∀ (u : ℕ → ℕ → K) n k, univH (univF u) n k - univF (univH u) n k = (-2 : K) * univF u n k) ∧
       (∀ (u : ℕ → ℕ → K) n k, univE (univF u) n k - univF (univE u) n k = univH u n k)) ∧
      ((∀ (u : ℕ → ℕ → K) n k, univCasimir u n k = polyMulT (polyMulT (u n)) k + (2 : K) * polyMulT (u n) k) ∧
       (∀ (P : List K) (hne : P ≠ []), P.getLast hne ≠ 0 →
         univPolyEval P univV0 ≠ univZero)) ∧
      (∀ Φ : (ℕ → ℕ → K) → (ℕ → ℕ → K),
        (∀ u, IsUnivElem u → IsUnivElem (Φ u)) →
        (∀ u v, IsUnivElem u → IsUnivElem v → Φ (univAdd u v) = univAdd (Φ u) (Φ v)) →
        (∀ a u, IsUnivElem u → Φ (univSmul a u) = univSmul a (Φ u)) →
        (∀ u, IsUnivElem u → Φ (univE u) = univE (Φ u)) →
        (∀ u, IsUnivElem u → Φ (univF u) = univF (Φ u)) →
        (∀ u, IsUnivElem u → Φ (univH u) = univH (Φ u)) →
        (∃ q : ℕ → K, (∃ d, ∀ k, d ≤ k → q k = 0) ∧
          ∀ u, IsUnivElem u → Φ u = univPolyMul q u) ∧
        ((∀ u, IsUnivElem u → Φ (Φ u) = Φ u) →
          (∀ u, IsUnivElem u → Φ u = univZero) ∨
          (∀ u, IsUnivElem u → Φ u = u))) := by
  refine ⟨⟨elem_v0, fun u hu => ⟨elem_E hu, elem_F hu, elem_H hu⟩, comm_HE, comm_HF, comm_EF⟩,
    ⟨cas_formula, fun P hne hlast heq => ?_⟩, ?_⟩
  · have h := (polyEval_v0 P hne).1
    rw [heq] at h
    exact hlast h.symm
  intro Φ hΦe hadd hsmul hE hF hH
  have hΦ0 : Φ univZero = univZero := by
    have h := hadd univZero univZero elem_zero elem_zero
    have e : univAdd univZero univZero = (univZero : ℕ → ℕ → K) := by
      funext n k; simp [univAdd, univZero]
    rw [e] at h
    funext n k
    have h1 := congrFun (congrFun h n) k
    simp only [univAdd] at h1
    have h2 : Φ univZero n k + 0 = Φ univZero n k + Φ univZero n k := by rw [add_zero]; exact h1
    exact (add_left_cancel h2).symm
  have hw : IsUnivElem (Φ univV0) := hΦe _ elem_v0
  have hEv0 : univE univV0 = (univZero : ℕ → ℕ → K) := by
    funext n k; simp [univE, univV0, polyMulT, univZero]
  have hEw : ∀ n k, univE (Φ univV0) n k = 0 := by
    intro n k
    have := hE univV0 elem_v0
    rw [hEv0, hΦ0] at this
    rw [← this]; rfl
  have hw1 : ∀ n k, Φ univV0 (n + 1) k = 0 := by
    intro n
    obtain ⟨d, hd⟩ := hw.2 (n + 1)
    have key : ∀ j, polyMulT (Φ univV0 (n + 1)) j - (n : K) * Φ univV0 (n + 1) j = 0 := by
      intro j
      have := hEw n j
      simp only [univE] at this
      exact (mul_eq_zero.mp this).resolve_left (hchar n)
    have hm : ∀ m j, d ≤ j + m → Φ univV0 (n + 1) j = 0 := by
      intro m
      induction m with
      | zero => intro j hj; exact hd j (by omega)
      | succ m ih =>
        intro j hj
        have h1 := key (j + 1)
        simp only [polyMulT, if_neg (Nat.add_one_ne_zero j), Nat.add_sub_cancel] at h1
        rw [ih (j + 1) (by omega), mul_zero, sub_zero] at h1
        exact h1
    intro k
    exact hm d k (by omega)
  have hq : ∃ d, ∀ k, d ≤ k → Φ univV0 0 k = 0 := hw.2 0
  have hS : ∀ u, IsUnivElem u → Φ u = univPolyMul (Φ univV0 0) u := by
    apply gen (fun u => Φ u = univPolyMul (Φ univV0 0) u)
    · show Φ univZero = _
      rw [hΦ0, conv_zero]
    · show Φ univV0 = _
      rw [conv_v0]
      funext n k
      rcases n with _ | n
      · simp [row0]
      · simp [row0, hw1]
    · intro u v hu hv h1 h2
      show Φ (univAdd u v) = _
      rw [hadd u v hu hv, h1, h2, conv_add]
    · intro a u hu h1
      show Φ (univSmul a u) = _
      rw [hsmul a u hu, h1, conv_smul]
    · intro u hu h1
      show Φ (univF u) = _
      rw [hF u hu, h1, conv_F]
    · intro u hu h1
      show Φ (univH u) = _
      rw [hH u hu, h1, conv_H]
  refine ⟨⟨Φ univV0 0, hq, hS⟩, fun hidem => ?_⟩
  have hqq : ∀ k, ∑ i ∈ Finset.range (k + 1), Φ univV0 0 i * Φ univV0 0 (k - i) = Φ univV0 0 k := by
    intro k
    have h := hidem univV0 elem_v0
    rw [hS (Φ univV0) hw] at h
    have h' := congrFun (congrFun h 0) k
    rw [polyMul_eq] at h'
    exact h'
  rcases q_idem _ hq hqq with h | h
  · left
    intro u hu
    rw [hS u hu]
    funext n k
    simp [polyMul_eq, h, univZero]
  · right
    intro u hu
    rw [hS u hu]
    funext n k
    rw [polyMul_eq, Finset.sum_eq_single 0]
    · simp [h]
    · intro b _ hb
      simp [h, hb]
    · intro h'; exact absurd (Finset.mem_range.mpr (Nat.succ_pos k)) h'

end P3

end OMA.P_mo_458630

theorem OMA.solution : type_of% @OMA.S_mo_458630.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro K V _ _ smul hV E F H hR Ω
    obtain ⟨hlin, hcE, hcF, hcH⟩ := OMA.P_mo_458630.part1 K V smul hV E F H hR
    exact ⟨hlin, hcE, hcF, hcH, fun P =>
      ⟨OMA.P_mo_458630.polyEval_lin smul hV _ hlin P,
       OMA.P_mo_458630.polyEval_comm smul _ E hR.1 hcE P,
       OMA.P_mo_458630.polyEval_comm smul _ F hR.2.1 hcF P,
       OMA.P_mo_458630.polyEval_comm smul _ H hR.2.2.1 hcH P⟩⟩
  · intro K V _ _ smul hV E F H hR c₁ c₂ hc a b T₁ T₂ hann
    exact OMA.P_mo_458630.part2 K V smul hV E F H hR c₁ c₂ hc a b T₁ T₂
      (fun _ => rfl) (fun _ => rfl) hann
  · intro K _ hchar
    exact OMA.P_mo_458630.part3 hchar
