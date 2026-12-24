import OMAReductions.R_oeis_a109799_R1
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Totient

/-! If the prime 2p+1 exists, Fermat's theorem forces it to divide
either the Mersenne number or the associated Wagstaff quotient.
For the large exponents in the target this is a proper divisor.
Two explicit factors also remove the prime exponents through 138. -/
namespace OMA.R_oeis_a109799_R1_H2_R1

private def M (p : ℕ) : ℕ := 2^p-1
private def W (p : ℕ) : ℕ := (2^p+1)/3

private theorem noProperFactor {a d : ℕ} (hp : a.Prime) (hl : 1<d) (hu : d<a)
    (div : d∣a) : False := by
  rcases (Nat.dvd_prime hp).mp div with h|h <;> omega

private theorem exponentialBound (p : ℕ) (hp : 6≤p) : 6*p+6≤2^p+1 := by
  induction p, hp using Nat.le_induction with
  | base => decide
  | succ p hp ih =>
      rw [pow_succ]
      omega

private theorem sophieObstruction {p : ℕ} (large : 6≤p) (odd : Odd p)
    (mp : (M p).Prime) (wp : (W p).Prime) : ¬(2*p+1).Prime := by
  intro hq
  let q := 2*p+1
  let : Fact q.Prime := ⟨hq⟩
  have qlarge : 3<q := by dsimp [q]; omega
  have qleft : q<M p := by
    have hp := exponentialBound p large
    unfold M
    dsimp [q] at *
    omega
  have qright : q<W p := by
    unfold W
    apply (Nat.le_div_iff_mul_le (by decide : 0<3)).mpr
    dsimp [q]
    have hp := exponentialBound p large
    omega
  have nz : (2:ZMod q)≠0 := by
    intro h
    exact Nat.not_dvd_of_pos_of_lt (by decide : 0<2) (by omega : 2<q)
      ((ZMod.natCast_eq_zero_iff 2 q).mp h)
  have fermat := ZMod.pow_card_sub_one_eq_one nz
  have exp : q-1=p*2 := by dsimp [q]; omega
  rw [exp,pow_mul] at fermat
  let x := (2:ZMod q)^p
  have roots : (x-1)*(x+1)=0 := by linear_combination fermat
  rcases mul_eq_zero.mp roots with minus|plus
  · apply noProperFactor mp (by omega : 1<q) qleft
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    unfold M
    push_cast [Nat.cast_sub (Nat.one_le_two_pow (n:=p))]
    exact minus
  · have full : q∣2^p+1 := by
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      push_cast
      exact plus
    have three : 3∣2^p+1 := by
      simpa only [one_pow] using odd.nat_add_dvd_pow_add_pow (x:=2) (y:=1)
    have eq : 3*W p=2^p+1 := Nat.mul_div_cancel' three
    rw [← eq] at full
    exact noProperFactor wp (by omega : 1<q) qright
      ((hq.dvd_mul.mp full).resolve_left (Nat.not_dvd_of_pos_of_lt (by decide) qlarge))

private theorem small {p : ℕ} (hp : p.Prime) (lo : 127<p) (hi : p≤138) :
    ¬((M p).Prime ∧ (W p).Prime) := by
  rintro ⟨m,w⟩
  have cases : p=131 ∨ p=137 := by
    interval_cases p <;> norm_num at hp <;> norm_num
  rcases cases with rfl|rfl
  · exact noProperFactor m (by decide : 1<263) (by decide) (by decide +kernel)
  · exact noProperFactor w (by decide : 1<1097) (by decide) (by decide +kernel)

def H1 : Prop := ∀ p : ℕ, p.Prime → 138<p → p%4=1 → ¬(2*p+1).Prime →
  ¬((M p).Prime ∧ (W p).Prime)

def H2 : Prop := ∀ p : ℕ, p.Prime → 138<p → p%4=3 → ¬(2*p+1).Prime →
  ¬((M p).Prime ∧ (W p).Prime)

theorem main : H1 → H2 → OMA.R_oeis_a109799_R1.H2 := by
  intro first second p hp lower mp wp
  by_contra! big
  by_cases lo : p≤138
  · exact small hp big lo ⟨mp,wp⟩
  have op := hp.odd_of_ne_two (by omega)
  have hs := sophieObstruction (by omega) op mp wp
  have odd := Nat.odd_iff.mp op
  rcases (show p%4=1 ∨ p%4=3 by omega) with h|h
  · exact first p hp (by omega) h hs ⟨mp,wp⟩
  · exact second p hp (by omega) h hs ⟨mp,wp⟩

end OMA.R_oeis_a109799_R1_H2_R1
