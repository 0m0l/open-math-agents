import OMAStatements.S_mo_247188
import Mathlib

namespace X247188

abbrev N := Π₀ i : ℕ, ZMod (2 ^ i)

instance instOpN : Module ℤᵐᵒᵖ N :=
  Module.compHom N ((RingEquiv.toOpposite ℤ).symm : ℤᵐᵒᵖ →+* ℤ)

instance instCentralN : IsCentralScalar ℤ N where
  op_smul_eq_smul _ _ := rfl

abbrev R := TrivSqZeroExt ℤ N


lemma tors (m : N) : ∃ k : ℕ, ((2 : ℤ) ^ k) • m = 0 := by
  refine ⟨m.support.sup id, ?_⟩
  ext i
  rw [DFinsupp.smul_apply, DFinsupp.zero_apply]
  by_cases hi : i ∈ m.support
  · have hle : i ≤ m.support.sup id := Finset.le_sup (f := id) hi
    rw [zsmul_eq_mul]
    have : (((2 : ℤ) ^ (m.support.sup id) : ℤ) : ZMod (2 ^ i)) = 0 := by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      exact pow_dvd_pow 2 hle
    rw [this, zero_mul]
  · rw [DFinsupp.notMem_support_iff.mp hi, smul_zero]

lemma faith (f : ℤ) (h : ∀ m : N, f • m = 0) : f = 0 := by
  by_contra hf
  have h1 := congrArg (fun m : N => m f.natAbs) (h (DFinsupp.single f.natAbs 1))
  simp only [DFinsupp.smul_apply, DFinsupp.single_eq_same, DFinsupp.zero_apply,
    zsmul_eq_mul, mul_one] at h1
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h1
  have h2 : 2 ^ f.natAbs ∣ f.natAbs := by
    have := Int.natAbs_dvd_natAbs.mpr h1
    simpa [Int.natAbs_pow] using this
  have h3 := Nat.le_of_dvd (Int.natAbs_pos.mpr hf) h2
  have h4 := Nat.lt_two_pow_self (n := f.natAbs)
  omega


open TrivSqZeroExt

lemma op_smul (z : ℤ) (m : N) : (MulOpposite.op z) • m = z • m := rfl

lemma mul_snd' (x y : R) : (x * y).snd = x.fst • y.snd + y.fst • x.snd := by
  rw [snd_mul, op_smul]

def P : Ideal R where
  carrier := {x | x.fst = 0}
  add_mem' := by intro a b ha hb; simp_all
  zero_mem' := by simp
  smul_mem' := by intro c x hx; simp_all [smul_eq_mul]

lemma memP (x : R) : x ∈ P ↔ x.fst = 0 := Iff.rfl

lemma P_prime : P.IsPrime := by
  rw [Ideal.isPrime_iff]
  refine ⟨?_, ?_⟩
  · intro h
    have : (1 : R) ∈ P := h ▸ Submodule.mem_top
    rw [memP] at this
    simp at this
  · intro x y hxy
    rw [memP, fst_mul] at hxy
    rcases mul_eq_zero.mp hxy with h | h
    · exact Or.inl h
    · exact Or.inr h

lemma inl_pow_mul_inr (k : ℕ) (m : N) : (inl (2 : ℤ) : R) ^ k * inr m = inr (((2 : ℤ) ^ k) • m) := by
  rw [inl_pow, inl_mul_inr]


end X247188

open X247188 TrivSqZeroExt OMA.S_mo_247188 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_247188.main) := by
  intro h
  let a : Ideal R := Ideal.span {inl (2 : ℤ)}
  have hfg : a.FG := ⟨{inl 2}, by simp [a]⟩
  have heq := h R a R hfg
  have hT : ∀ r : R, r ∈ torsion a R ↔ r.fst = 0 := by
    intro r
    constructor
    · rintro ⟨n, hn⟩
      have h1 := hn ((inl (2 : ℤ) : R) ^ n) (Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_singleton _) : (inl (2 : ℤ) : R) ∈ a) n)
      have h2 := congrArg TrivSqZeroExt.fst h1
      rw [smul_eq_mul, fst_mul, fst_pow, fst_inl] at h2
      simpa using h2
    · intro hr
      obtain ⟨k, hk⟩ := tors r.snd
      refine ⟨k, fun s hs => ?_⟩
      rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton'] at hs
      obtain ⟨t, rfl⟩ := hs
      have hr' : r = inr r.snd := TrivSqZeroExt.ext hr rfl
      rw [smul_eq_mul, hr', mul_assoc, inl_pow_mul_inr, hk, inr_zero, mul_zero]
  have hPR : P ∈ Ass R (R ⧸ torsion a R) := by
    refine ⟨P_prime, Submodule.Quotient.mk 1, fun r => ?_⟩
    rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one, Submodule.Quotient.mk_eq_zero, hT,
      memP]
  rw [← heq] at hPR
  obtain ⟨⟨_, y, hy⟩, _⟩ := hPR
  have hy0 : y.fst = 0 := by
    apply faith
    intro m
    have h1 := (hy (inr m)).mp (by rw [memP]; simp)
    have h2 := congrArg TrivSqZeroExt.snd h1
    rw [smul_eq_mul, mul_snd'] at h2
    simpa using h2
  obtain ⟨k, hk⟩ := tors y.snd
  have hy' : y = inr y.snd := TrivSqZeroExt.ext hy0 rfl
  have h3 := (hy ((inl (2 : ℤ) : R) ^ k)).mpr (by
    rw [smul_eq_mul, hy', inl_pow_mul_inr, hk, inr_zero])
  rw [memP, fst_pow, fst_inl] at h3
  simp at h3
