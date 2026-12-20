import OMAStatements.S_mo_302628
import Mathlib

namespace OMA.P_mo_302628
open OMA.S_mo_302628

variable {G : Type}

theorem mul_one' (cg : ConjAbGrp G) (a : G) : cg.mul a cg.one = a := by
  rw [cg.mul_comm, cg.one_mul]

theorem conj_one (cg : ConjAbGrp G) : cg.conj cg.one = cg.one := by
  have h : cg.conj cg.one = cg.mul (cg.conj cg.one) (cg.conj cg.one) := by
    rw [← cg.conj_mul, cg.one_mul]
  have := congrArg (cg.mul (cg.inv (cg.conj cg.one))) h
  rw [← cg.mul_assoc, cg.inv_mul, cg.one_mul] at this
  exact this.symm

theorem inv_one (cg : ConjAbGrp G) : cg.inv cg.one = cg.one := by
  have := cg.inv_mul cg.one
  rwa [mul_one'] at this

theorem mul_left_comm' (cg : ConjAbGrp G) (a b c : G) :
    cg.mul a (cg.mul b c) = cg.mul b (cg.mul a c) := by
  rw [← cg.mul_assoc, cg.mul_comm a b, cg.mul_assoc]

theorem part1 (cg : ConjAbGrp G) (u v w : WeilElem G) (z : G) :
      weilMul cg (weilMul cg u v) w = weilMul cg u (weilMul cg v w) ∧
      weilMul cg (weilOne cg) u = u ∧
      weilMul cg (weilInv cg u) u = weilOne cg ∧
      weilMul cg (weilJ cg) (weilJ cg) = weilIncl cg.negOne ∧
      weilMul cg (weilMul cg (weilJ cg) (weilIncl z)) (weilInv cg (weilJ cg)) =
        weilIncl (cg.conj z) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rcases u with ⟨_ | _, a⟩ <;> rcases v with ⟨_ | _, b⟩ <;> rcases w with ⟨_ | _, c⟩ <;>
      simp only [weilMul, cg.conj_mul, cg.conj_invol, cg.conj_negOne, cg.mul_assoc,
        mul_left_comm' cg _ cg.negOne]
  · rcases u with ⟨_ | _, a⟩ <;> simp [weilMul, weilOne, cg.one_mul, conj_one]
  · rcases u with ⟨_ | _, a⟩ <;>
      simp only [weilMul, weilInv, weilOne, cg.inv_mul, cg.conj_mul, cg.conj_invol,
        cg.conj_negOne, cg.mul_assoc, mul_one', cg.negOne_sq]
  · simp [weilMul, weilJ, weilIncl, conj_one, mul_one']
  · simp only [weilMul, weilJ, weilIncl, weilInv, conj_one, inv_one, mul_one', cg.one_mul]
    rw [cg.mul_comm (cg.conj z) cg.negOne, ← cg.mul_assoc, cg.negOne_sq, cg.one_mul]

theorem gMul_comm (a b : GaussInt) : gMul a b = gMul b a := by
  simp only [gMul, Prod.ext_iff]; constructor <;> ring

theorem gMul_assoc (a b c : GaussInt) : gMul (gMul a b) c = gMul a (gMul b c) := by
  simp only [gMul, Prod.ext_iff]; constructor <;> ring

theorem gMul_one (a : GaussInt) : gMul a gOne = a := by
  simp only [gMul, gOne, Prod.ext_iff]; constructor <;> ring

theorem one_gMul (a : GaussInt) : gMul gOne a = a := by
  rw [gMul_comm, gMul_one]

theorem sgn_mul (cg : ConjAbGrp G) (u v : WeilElem G) :
    weilSgn (weilMul cg u v) = gMul (weilSgn u) (weilSgn v) := by
  rcases u with ⟨_ | _, a⟩ <;> rcases v with ⟨_ | _, b⟩ <;> rfl

theorem part2 (cg : ConjAbGrp G) (ψ : WeilElem G → GaussInt) (hψ : IsWRChar cg ψ) :
      (∀ z : G, ψ (weilIncl (cg.conj z)) = ψ (weilIncl z)) ∧
      IsWRChar cg (fun w => gMul (ψ w) (weilSgn w)) ∧
      (∀ z : G, gMul (ψ (weilIncl z)) (weilSgn (weilIncl z)) = ψ (weilIncl z)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro z
    have h := (part1 cg (weilOne cg) (weilOne cg) (weilOne cg) z).2.2.2.2
    have hinv := (part1 cg (weilJ cg) (weilOne cg) (weilOne cg) z).2.2.1
    rw [← h, hψ.2, hψ.2]
    have h2 := hψ.2 (weilInv cg (weilJ cg)) (weilJ cg)
    rw [hinv, hψ.1] at h2
    rw [gMul_comm (ψ (weilJ cg)), gMul_assoc, gMul_comm (ψ (weilJ cg)) (ψ (weilInv cg (weilJ cg))), ← h2, gMul_one]
  · refine ⟨?_, ?_⟩
    · show gMul (ψ (weilOne cg)) gOne = gOne
      rw [hψ.1, gMul_one]
    · intro u v
      simp only
      rw [hψ.2, sgn_mul]
      simp only [gMul, Prod.ext_iff]; constructor <;> ring
  · intro z
    exact gMul_one _

theorem mat_ext {M N : Mat2G} (ha : M.a = N.a) (hb : M.b = N.b) (hc : M.c = N.c)
    (hd : M.d = N.d) : M = N := by
  cases M; cases N; simp_all

theorem gdom (x v : GaussInt) (h : gMul x v = gZero) : x = gZero ∨ v = gZero := by
  obtain ⟨x1, x2⟩ := x
  obtain ⟨v1, v2⟩ := v
  simp only [gMul, gZero, Prod.mk.injEq] at h ⊢
  obtain ⟨h1, h2⟩ := h
  have key : (x1 ^ 2 + x2 ^ 2) * (v1 ^ 2 + v2 ^ 2) = 0 := by
    linear_combination (x1 * v1 - x2 * v2) * h1 + (x1 * v2 + x2 * v1) * h2
  rcases mul_eq_zero.mp key with k | k
  · left; constructor <;> nlinarith [sq_nonneg x1, sq_nonneg x2]
  · right; constructor <;> nlinarith [sq_nonneg v1, sq_nonneg v2]

theorem gcancel (a b v : GaussInt) (hv : v ≠ gZero) (h : gMul a v = gMul b v) : a = b := by
  have : gMul (a.1 - b.1, a.2 - b.2) v = gZero := by
    simp only [gMul, gZero, Prod.ext_iff] at h ⊢
    constructor <;> linarith [h.1, h.2]
  rcases gdom _ _ this with k | k
  · simp only [gZero, Prod.ext_iff] at k
    exact Prod.ext (by linarith [k.1]) (by linarith [k.2])
  · exact absurd k hv

theorem zero_gMul (a : GaussInt) : gMul gZero a = gZero := by
  simp only [gMul, gZero, Prod.ext_iff]; constructor <;> ring

theorem gMul_zero (a : GaussInt) : gMul a gZero = gZero := by
  rw [gMul_comm, zero_gMul]

theorem zero_gAdd (a : GaussInt) : gAdd gZero a = a := by
  simp only [gAdd, gZero, Prod.ext_iff]; constructor <;> ring

theorem gAdd_zero (a : GaussInt) : gAdd a gZero = a := by
  simp only [gAdd, gZero, Prod.ext_iff]; constructor <;> ring

theorem part3 (cg : ConjAbGrp G) (χ : G → GaussInt) (hχ : IsWCChar cg χ) :
      (indRep cg χ (weilOne cg) = matId ∧
        ∀ u v, indRep cg χ (weilMul cg u v) = matMul (indRep cg χ u) (indRep cg χ v)) ∧
      (∀ z : G, indRep cg χ (weilIncl z) = ⟨χ z, gZero, gZero, conjChar cg χ z⟩) ∧
      (let D : Mat2G := ⟨gOne, gZero, gZero, gNeg gOne⟩
       ∀ w, matMul (matMul D (indRep cg χ w)) D = matScale (weilSgn w) (indRep cg χ w)) ∧
      (let P : Mat2G := ⟨gZero, χ cg.negOne, gOne, gZero⟩
       let Pinv : Mat2G := ⟨gZero, gOne, χ cg.negOne, gZero⟩
       matMul P Pinv = matId ∧
       ∀ w, matMul (matMul P (indRep cg χ w)) Pinv = indRep cg (conjChar cg χ) w) ∧
      ((∃ z : G, χ z ≠ conjChar cg χ z) →
        ∀ v : GaussInt × GaussInt, v ≠ (gZero, gZero) →
          ¬ ∀ w : WeilElem G, ∃ lam : GaussInt,
            matApply (indRep cg χ w) v = (gMul lam v.1, gMul lam v.2)) := by
  obtain ⟨h1, hm⟩ := hχ
  have hn : gMul (χ cg.negOne) (χ cg.negOne) = gOne := by rw [← hm, cg.negOne_sq, h1]
  have hn1 : (χ cg.negOne).1 * (χ cg.negOne).1 - (χ cg.negOne).2 * (χ cg.negOne).2 = 1 :=
    congrArg Prod.fst hn
  have hn2 : (χ cg.negOne).1 * (χ cg.negOne).2 + (χ cg.negOne).2 * (χ cg.negOne).1 = 0 :=
    congrArg Prod.snd hn
  refine ⟨⟨?_, ?_⟩, fun z => rfl, ?_, ?_, ?_⟩
  · simp only [indRep, weilOne, conj_one, h1]; rfl
  · intro u v
    rcases u with ⟨_ | _, a⟩ <;> rcases v with ⟨_ | _, b⟩ <;>
      simp only [weilMul, indRep, matMul, hm, cg.conj_mul, cg.conj_invol, cg.conj_negOne] <;>
      refine mat_ext ?_ ?_ ?_ ?_ <;>
      simp only [gMul, gAdd, gZero, Prod.ext_iff] <;> constructor <;> ring
  · intro D w
    rcases w with ⟨_ | _, z⟩ <;> refine mat_ext ?_ ?_ ?_ ?_ <;>
      simp only [D, matMul, matScale, indRep, weilSgn, gMul, gAdd, gZero, gOne, gNeg,
        Prod.ext_iff] <;> constructor <;> ring
  · intro P Pinv
    refine ⟨?_, ?_⟩
    · refine mat_ext ?_ ?_ ?_ ?_ <;>
        simp only [P, Pinv, matMul, matId, gMul, gAdd, gZero, gOne, Prod.ext_iff] <;>
        constructor <;> first | ring1 | linear_combination hn1 | linear_combination hn2
    · intro w
      rcases w with ⟨_ | _, z⟩ <;> refine mat_ext ?_ ?_ ?_ ?_ <;>
        simp only [P, Pinv, matMul, indRep, conjChar, cg.conj_invol, cg.conj_negOne, gMul, gAdd,
          gZero, gOne, Prod.ext_iff] <;> constructor <;>
        first
          | ring1
          | linear_combination (χ (cg.conj z)).1 * hn1 - (χ (cg.conj z)).2 * hn2
          | linear_combination (χ (cg.conj z)).1 * hn2 + (χ (cg.conj z)).2 * hn1
  · rintro ⟨z, hz⟩ ⟨v1, v2⟩ hv hall
    obtain ⟨lam, hl⟩ := hall (true, cg.one)
    obtain ⟨mu, hmu⟩ := hall (false, z)
    simp only [matApply, indRep, conj_one, h1, gMul_one, zero_gMul, zero_gAdd, gAdd_zero,
      one_gMul, Prod.mk.injEq] at hl hmu
    obtain ⟨hl1, hl2⟩ := hl
    obtain ⟨hm1, hm2⟩ := hmu
    by_cases e2 : v2 = gZero
    · apply hv
      rw [e2, gMul_zero] at hl2
      rw [hl2, e2]
    by_cases e1 : v1 = gZero
    · rw [e1, gMul_zero] at hl1
      rcases gdom _ _ hl1 with k | k
      · rw [k, zero_gMul] at hn
        simp [gZero, gOne] at hn
      · exact e2 k
    · apply hz
      simp only [conjChar]
      rw [gcancel _ _ _ e1 hm1, gcancel _ _ _ e2 hm2]

end OMA.P_mo_302628

open OMA.P_mo_302628 in
/-- Case analysis on W_R = G ⊔ jG, explicit 2×2 Gaussian-integer matrix identities, and cancellation in Z[i] for irreducibility. -/
theorem OMA.solution : type_of% @OMA.S_mo_302628.main :=
  ⟨fun cg u v w z => part1 cg u v w z, fun cg ψ h => part2 cg ψ h, fun cg χ h => part3 cg χ h,
    ⟨rfl, by decide +kernel⟩, ⟨1, by decide +kernel⟩⟩
