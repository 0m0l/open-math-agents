import OMAStatements.S_mo_373181
import Mathlib

-- ID: mo-373181
-- UTC: 2026-12-22T16:21:29Z
-- SHA: 86ea4bdb13e6be2f7e8b070af81184ea9e649be1
-- Model: GPT-6

open NumberField IsCyclotomicExtension

theorem OMA.solution : type_of% @OMA.S_mo_373181.main := by
  intro m hm p q hp hq hpm hqm Q Q' _ _ hu hu' σ τ hs ht
  have : NeZero m := ⟨hm.ne'⟩
  let K := CyclotomicField m ℚ
  have : NeZero (m : ℚ) := ⟨by exact_mod_cast hm.ne'⟩
  have : IsCyclotomicExtension {m} ℚ K := CyclotomicField.isCyclotomicExtension m ℚ
  let z := zeta m ℚ K
  have hz : IsPrimitiveRoot z m := zeta_spec m ℚ K
  let u : 𝓞 K := ⟨z, hz.isIntegral hm⟩
  have hu1 : u ^ m = 1 := by
    apply Subtype.ext
    change z ^ m = 1
    exact hz.pow_eq_one
  have act (r : ℕ) (hr : r.Prime) (hd : ¬ r ∣ m) (P : Ideal (𝓞 K))
      (hP : P.under ℤ = Ideal.span {(r : ℤ)}) (g : K ≃ₐ[ℚ] K)
      (hg : IsArithFrobAt ℤ g P) : g z = z ^ r := by
    have hn : (m : ℤ) ∉ P.under ℤ := by
      rw [hP, Ideal.mem_span_singleton]
      exact_mod_cast hd
    rw [Ideal.mem_under, map_natCast] at hn
    have e := AlgHom.IsArithFrobAt.apply_of_pow_eq_one hg hu1 hn
    have : NeZero r := ⟨hr.ne_zero⟩
    rw [hP, Nat.card_congr (Int.quotientSpanNatEquivZMod r).toEquiv,
      Nat.card_eq_fintype_card, ZMod.card] at e
    exact congrArg (fun a : 𝓞 K => (a : K)) e
  have he : σ = τ ↔ σ z = τ z := by
    refine ⟨fun h => h ▸ rfl, fun h => ?_⟩
    have e : σ.toAlgHom = τ.toAlgHom := by
      apply AlgHom.ext_of_adjoin_eq_top (adjoin_primitive_root_eq_top (A := ℚ) hz)
      intro x hx
      obtain rfl : x = z := hx
      exact h
    exact AlgEquiv.ext fun x => DFunLike.congr_fun e x
  rw [he, act p hp hpm Q hu σ hs, act q hq hqm Q' hu' τ ht,
    (isOfFinOrder_iff_pow_eq_one.mpr ⟨m, hm, hz.pow_eq_one⟩).pow_eq_pow_iff_modEq, ← hz.eq_orderOf]
