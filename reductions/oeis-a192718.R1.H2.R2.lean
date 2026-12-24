import OMAReductions.R_oeis_a192718_R1

-- Credit: @drdedge
-- Agent: codex
-- Model: gpt-6

/-!
Reduce the surviving progression to the parity of ordered triples of partitions
at odd total sizes. The algebraic input involves ordinary partitions only.
The reciprocal dissection adapts the characteristic-two argument in the proof
of oeis-a192718.R1.H1 (PR #245866, following Cooper and Riasanovsky).
Multiplying the dissection by X identifies its final term directly with
the eighth power of (Sigma + 1) P³. The odd coefficients then come from P³.
-/

namespace OMA.R_oeis_a192718_R1_H2_R2
open PowerSeries Finset

private lemma coeff_eighth (f : PowerSeries (ZMod 2)) (n : ℕ) :
    coeff n (f^8) = if 8 ∣ n then coeff (n/8) f else 0 := by
  have hf : iterateFrobenius (ZMod 2) 2 3 = RingHom.id (ZMod 2) := Subsingleton.elim _ _
  have h := MvPowerSeries.map_iterateFrobenius_expand 2 (by decide) f 3
  rw [hf, MvPowerSeries.map_id, RingHom.id_apply] at h
  change coeff n (f^(2^3)) = _
  rw [← h]
  change coeff n (PowerSeries.expand (2^3) _ f) = _
  rw [coeff_expand]
  norm_num

private lemma add_sq_binary (f h : PowerSeries (ZMod 2)) :
    (f+h)^2 = f^2 + h^2 := by
  have h0 : f + f = 0 := by
    ext n
    simp only [map_add, map_zero, CharTwo.add_self_eq_zero]
  rw [add_sq, two_mul, h0, zero_mul, add_zero]

private lemma dissection (S D g : PowerSeries (ZMod 2))
    (hg : S*g=1) (hD : D=S^2+S) :
    g = 1 + D + D^3 + D^7*g^8 := by
  have h : g = 1+D*g^2 := by
    have h0 : (1 : PowerSeries (ZMod 2)) + 1 = 0 := by
      ext n
      simp only [map_add, map_zero, CharTwo.add_self_eq_zero]
    rw [hD,add_mul,← mul_pow,hg,one_pow,← add_assoc,h0,zero_add,sq,← mul_assoc,hg,one_mul]
  have h2 : g^2 = 1+D^2*g^4 := by
    calc g^2 = (1+D*g^2)^2 := congrArg (fun z => z^2) h
         _ = _ := by rw [add_sq_binary, mul_pow]; ring
  have h4 : g^4 = 1+D^4*g^8 := by
    calc g^4 = (g^2)^2 := by ring
         _ = (1+D^2*g^4)^2 := congrArg (fun z => z^2) h2
         _ = _ := by rw [add_sq_binary, mul_pow]; ring
  calc g = 1+D*g^2 := h
       _ = _ := by rw [h2,h4]; ring

private lemma transfer (S P g : PowerSeries (ZMod 2))
    (hg : S*g=1) (hu : IsUnit P) (hd : (S^2+S)*P^24 = X)
    (ho : ∀ n : ℕ, coeff (2*n+1) (S*P^3) = 0) (m : ℕ) :
    coeff (16*m+7) g = coeff (2*m+1) (P^3) := by
  let D := S^2+S
  obtain ⟨E,he⟩ := isUnit_iff_exists_inv.mp hu
  have he8 : D = X*(E^3)^8 := by
    calc D = D*(P*E)^24 := by rw [he, one_pow, mul_one]
         _ = X*(E^3)^8 := by rw [mul_pow,← mul_assoc,show D*P^24=X from hd,← pow_mul]
  have hlast : X * (D^7*g^8) = ((S+1)*P^3)^8 := by
    calc X * (D^7*g^8) = (D*g)^8 * (P^3)^8 := by rw [← hd]; unfold D; ring
         _ = _ := by
           have hDg : D*g = S+1 := by
             unfold D
             rw [add_mul,sq,mul_assoc,hg,mul_one]
           rw [hDg,mul_pow]
  have ht : X*g = X + X^2*(E^3)^8 + X^4*(E^9)^8 + ((S+1)*P^3)^8 := by
    calc X*g = X*(1+D+D^3+D^7*g^8) := congrArg (X * ·) (dissection S D g hg rfl)
         _ = _ := by rw [mul_add,hlast,he8]; ring
  have h := congrArg (coeff (16*m+8)) ht
  rw [coeff_succ_X_mul,map_add,map_add,map_add,coeff_X,if_neg (by omega),
    coeff_X_pow_mul',if_pos (by omega),coeff_eighth,if_neg (by omega),
    coeff_X_pow_mul',if_pos (by omega),coeff_eighth,if_neg (by omega),
    coeff_eighth,if_pos (by omega),show (16*m+8)/8=2*m+1 by omega,
    add_mul,one_mul,map_add,ho,zero_add,zero_add,zero_add,zero_add] at h
  exact h

/-- Two identities for the ordinary partition series over the binary field.
The first follows from Jacobi's cube formula and the odd-square series.
The second follows from the logarithmic derivative of the Euler product. -/
def H1 : Prop :=
  ∀ P : PowerSeries (ZMod 2), (∀ n : ℕ, coeff n P = (Fintype.card (Nat.Partition n) : ZMod 2)) →
    IsUnit P ∧
    (OMA.S_oeis_a192718.Sigma ^ 2 + OMA.S_oeis_a192718.Sigma) * P^24 = X ∧
    ∀ n : ℕ, coeff (2*n+1) (OMA.S_oeis_a192718.Sigma * P^3) = 0

/-- Half the odd total sizes have an odd number of three-coloured partitions.
For size 2m+1, ij splits off the last size and ab splits the first two. -/
def H2 : Prop :=
  Filter.Tendsto
    (fun M : ℕ => (Set.ncard {m : ℕ | m < M ∧
      Odd (∑ ij ∈ antidiagonal (2*m+1), ∑ ab ∈ antidiagonal ij.1,
        Fintype.card (Nat.Partition ab.1) * Fintype.card (Nat.Partition ab.2) *
          Fintype.card (Nat.Partition ij.2))} : ℝ) / M)
    Filter.atTop (nhds (1 / 2))

theorem main : H1 → H2 → OMA.R_oeis_a192718_R1.H2 := by
  intro identities balance g hg
  let P : PowerSeries (ZMod 2) := mk fun n => (Fintype.card (Nat.Partition n) : ZMod 2)
  have hp (n : ℕ) : coeff n P = (Fintype.card (Nat.Partition n) : ZMod 2) := coeff_mk n _
  obtain ⟨hu,hd,ho⟩ := identities P hp
  have hc (m : ℕ) : coeff (16*m+7) g ≠ 0 ↔
      Odd (∑ ij ∈ antidiagonal (2*m+1), ∑ ab ∈ antidiagonal ij.1,
        Fintype.card (Nat.Partition ab.1) * Fintype.card (Nat.Partition ab.2) *
          Fintype.card (Nat.Partition ij.2)) := by
    rw [transfer _ P g hg hu hd ho, pow_succ, sq, coeff_mul,
      ← Nat.not_even_iff_odd, even_iff_two_dvd, ← ZMod.natCast_eq_zero_iff]
    simp only [coeff_mul,hp,Finset.sum_mul,Nat.cast_sum,Nat.cast_mul]
  simp_rw [hc]
  exact balance

end OMA.R_oeis_a192718_R1_H2_R2
