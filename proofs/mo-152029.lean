import OMAStatements.S_mo_152029
import Mathlib

namespace OMA_H_S
open WittVector

theorem ker_t (p : ℕ) [Fact (Nat.Prime p)] (R : Type) [CommRing R] [CharP R p] [PerfectRing R p] (n : ℕ) :
    RingHom.ker (WittVector.truncate (p := p) (R := R) n) = Ideal.span {(p ^ n : WittVector p R)} := by
  ext x
  rw [WittVector.mem_ker_truncate, Ideal.mem_span_singleton, ← Ideal.mem_span_singleton,
    WittVector.mem_span_p_pow_iff_le_coeff_eq_zero]

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_mo_152029.main := by
  intro p _ R _ _ _ _
  have hp : Nat.Prime p := Fact.out
  have surj : ∀ n, Function.Surjective (WittVector.truncate (p := p) (R := R) n) :=
    fun n => WittVector.truncate_surjective p n R
  have tf : ∀ x : WittVector p R, x * (p : WittVector p R) = 0 → x = 0 :=
    fun x h => WittVector.eq_zero_of_p_mul_eq_zero x h
  have canc : ∀ a b : WittVector p R, (p : WittVector p R) * a = (p : WittVector p R) * b → a = b := by
    intro a b h
    exact sub_eq_zero.1 (tf (a - b) (by rw [mul_comm, mul_sub, h, sub_self]))
  have cancpow : ∀ (m : ℕ) (a b : WittVector p R), (p : WittVector p R) ^ m * a = (p : WittVector p R) ^ m * b → a = b := by
    intro m
    induction m with
    | zero => intro a b h; simpa using h
    | succ m ih =>
      intro a b h
      rw [pow_succ, mul_assoc, mul_assoc] at h
      exact canc _ _ (ih _ _ h)
  have pz : ∀ n, (p : TruncatedWittVector p n R) ^ n = 0 := by
    intro n
    have : (p : WittVector p R) ^ n ∈ RingHom.ker (WittVector.truncate (p := p) (R := R) n) := by
      rw [OMA_H_S.ker_t]; exact Ideal.mem_span_singleton_self _
    simpa [RingHom.mem_ker] using this
  refine ⟨⟨WittVector.quotientPEquiv⟩, tf, inferInstance, fun n => ?_, fun n hn => ?_, fun n => ?_, fun n hn x => ?_⟩
  · exact ⟨(Ideal.quotEquivOfEq (OMA_H_S.ker_t p R n).symm).trans
      (RingHom.quotientKerEquivOfSurjective (surj n))⟩
  · let I : Ideal (TruncatedWittVector p n R) := Ideal.span {(p : TruncatedWittVector p n R)}
    let f := (Ideal.Quotient.mk I).comp (WittVector.truncate (p := p) (R := R) n)
    have fs : Function.Surjective f := Ideal.Quotient.mk_surjective.comp (surj n)
    have hk : RingHom.ker f = Ideal.span {(p : WittVector p R)} := by
      have h1 : I = (Ideal.span {(p : WittVector p R)}).map (WittVector.truncate (p := p) (R := R) n) := by
        rw [Ideal.map_span, Set.image_singleton, map_natCast]
      change RingHom.ker ((Ideal.Quotient.mk I).comp _) = _
      rw [← RingHom.comap_ker, Ideal.mk_ker, h1, Ideal.comap_map_of_surjective _ (surj n)]
      apply sup_eq_left.2
      change RingHom.ker (WittVector.truncate (p := p) (R := R) n) ≤ _
      rw [OMA_H_S.ker_t, Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
      exact dvd_pow_self _ (by omega)
    exact ⟨((RingHom.quotientKerEquivOfSurjective fs).symm.trans (Ideal.quotEquivOfEq hk)).trans
      WittVector.quotientPEquiv⟩
  · have h1 : ringChar (TruncatedWittVector p n R) ∣ p ^ n := by
      apply ringChar.dvd
      rw [Nat.cast_pow]; exact pz n
    obtain ⟨j, hj, e⟩ := (Nat.dvd_prime_pow hp).1 h1
    rcases hj.lt_or_eq with h | h
    · exfalso
      have h2 : ((p ^ (n-1) : ℕ) : TruncatedWittVector p n R) = 0 := by
        rw [ringChar.spec, e]; exact pow_dvd_pow _ (by omega)
      have h3 : (p : WittVector p R) ^ (n-1) ∈ RingHom.ker (WittVector.truncate (p := p) (R := R) n) := by
        rw [RingHom.mem_ker, map_pow, map_natCast, ← Nat.cast_pow]; exact h2
      rw [OMA_H_S.ker_t, Ideal.mem_span_singleton] at h3
      obtain ⟨y, hy⟩ := h3
      have hn : n = (n-1) + 1 := by omega
      have h4 : (p : WittVector p R) ^ (n-1) * 1 = (p : WittVector p R) ^ (n-1) * ((p : WittVector p R) * y) := by
        rw [mul_one, ← mul_assoc, ← pow_succ, ← hn]; exact hy
      have h5 := cancpow _ _ _ h4
      have h6 := congrArg (fun z : WittVector p R => z.coeff 0) h5
      simp only [WittVector.one_coeff_zero] at h6
      rw [mul_comm, WittVector.mul_charP_coeff_zero] at h6
      exact one_ne_zero h6
    · exact ringChar.of_eq (by rw [e, h])
  · have hn' : n = (n-1) + 1 := by omega
    constructor
    · intro h
      obtain ⟨y, rfl⟩ := surj n x
      have h3 : (p : WittVector p R) * y ∈ RingHom.ker (WittVector.truncate (p := p) (R := R) n) := by
        rw [RingHom.mem_ker, map_mul, map_natCast]; exact h
      rw [OMA_H_S.ker_t, Ideal.mem_span_singleton] at h3
      obtain ⟨z, hz⟩ := h3
      have h4 : (p : WittVector p R) * y = (p : WittVector p R) * ((p : WittVector p R) ^ (n-1) * z) := by
        rw [← mul_assoc, ← pow_succ', ← hn']; exact hz
      have h5 := canc _ _ h4
      rw [Ideal.mem_span_singleton, h5, map_mul, map_pow, map_natCast]
      exact dvd_mul_right _ _
    · intro h
      obtain ⟨z, rfl⟩ := Ideal.mem_span_singleton.1 h
      rw [← mul_assoc, ← pow_succ', ← hn', pz, zero_mul]
