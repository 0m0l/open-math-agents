import OMAReductions.R_oeis_a233296_R1_H1_R1
import Mathlib

/-! A two-dimensional order certificate for both neighbours of a multiple of an odd prime. -/

namespace MatrixOrder
open Matrix

def certificate (m p : ℕ) : Prop :=
  ∃ A : Matrix (Fin 2) (Fin 2) (ZMod m), A^p = 1 ∧
    ∃ i j, IsUnit (A i j - (1 : Matrix (Fin 2) (Fin 2) (ZMod m)) i j)

theorem group_size (q : ℕ) [Fact (Nat.Prime q)] :
    Nat.card (GL (Fin 2) (ZMod q)) = ((q+1)*(q-1))*(q*(q-1)) := by
  rw [Matrix.card_GL_field,Fin.prod_univ_two]
  simp only [ZMod.card,Fin.val_zero,Fin.val_one,pow_zero,pow_one]
  rw [show q^2-1 = (q+1)*(q-1) by simpa using Nat.sq_sub_sq q 1, Nat.mul_sub_one q q,sq]

theorem local_order {m p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hd : q ∣ m)
    (hc : certificate m p) : p ∣ (q+1)*(q-1)*(q*(q-1)) := by
  let : Fact p.Prime := ⟨hp⟩
  let : Fact q.Prime := ⟨hq⟩
  obtain ⟨A,hA,i,j,hij⟩ := hc
  let f := ZMod.castHom hd (ZMod q)
  let B := f.mapMatrix A
  have hb : B^p = 1 := by rw [show B = f.mapMatrix A by rfl,← map_pow,hA,map_one]
  have hb' : B ≠ 1 := by
    intro he
    have hu := (hij.map f).ne_zero
    rw [map_sub] at hu
    apply hu
    change B i j - f.mapMatrix (1:Matrix (Fin 2) (Fin 2) (ZMod m)) i j = 0
    rw [he,map_one,sub_self]
  obtain ⟨U,hu⟩ := (isUnit_pow_iff hp.ne_zero).mp (show IsUnit (B^p) by rw [hb]; exact isUnit_one)
  have he : U^p = 1 := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val,hu,hb]
    rfl
  have hn : U ≠ 1 := fun he => hb' (by rw [← hu,he]; rfl)
  have hh := orderOf_dvd_natCard U
  rw [orderOf_eq_prime he hn] at hh
  rw [← group_size]
  exact hh

theorem realize {m p : ℕ} (hp : p.Prime) (hm : m.Prime)
    (hd : p ∣ m+1 ∨ p ∣ m-1) : certificate m p := by
  let : Fact p.Prime := ⟨hp⟩
  let : Fact m.Prime := ⟨hm⟩
  have hc : p ∣ Nat.card (GL (Fin 2) (ZMod m)) := by
    rw [group_size]
    exact dvd_mul_of_dvd_left (hp.dvd_mul.mpr hd) _
  obtain ⟨U,hu⟩ := exists_prime_orderOf_dvd_card' p hc
  have h : U ≠ 1 := (orderOf_eq_prime_iff.mp hu).2
  refine ⟨U.val,?_,?_⟩
  · rw [← Units.val_pow_eq_pow_val,(orderOf_eq_prime_iff.mp hu).1]
    rfl
  · by_contra! hne
    apply h
    apply Units.ext
    ext i j
    exact sub_eq_zero.mp (not_ne_iff.mp (fun hn => hne i j (isUnit_iff_ne_zero.mpr hn)))

theorem twice {p x : ℕ} (hx : 0 < x) (h : p ∣ x) (ho : x%2 = 0)
    (hp : p%2 = 1) : 2*p ≤ x := by
  obtain ⟨k,hk⟩ := h
  have hk2 : 2 ≤ k := by
    by_contra! h
    interval_cases k <;> simp at hk <;> omega
  rw [hk,mul_comm]
  exact Nat.mul_le_mul_left _ hk2

theorem criterion (m p : ℕ) (hp : p.Prime) (hp2 : 2 < p)
    (hm : 2 ≤ m) (ho : m%2 = 1) (hd : p ∣ m+1 ∨ p ∣ m-1)
    (hb : m < (2*p-1)^2) : m.Prime ↔ certificate m p := by
  refine ⟨fun h => realize hp h hd,fun hc => ?_⟩
  have hpodd : p%2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
  have hn : ¬ p ∣ m := by
    intro he
    rcases hd with h|h
    · exact hp.not_dvd_one ((Nat.dvd_add_iff_right he).mpr h)
    · exact hp.not_dvd_one ((Nat.dvd_sub_iff_right (by omega : 1 ≤ m) he).mp h)
  by_contra h
  let q := m.minFac
  have hq : q.Prime := Nat.minFac_prime (by omega)
  have hqd : q ∣ m := Nat.minFac_dvd m
  have hq2 := hq.two_le
  have hqodd : q%2 = 1 := by
    rcases hq.eq_two_or_odd with h|h
    · rw [h] at hqd
      omega
    · exact h
  have hsmall : q < 2*p-1 := by
    by_contra! hle
    have := (Nat.pow_le_pow_left hle 2).trans (Nat.minFac_sq_le_self (by omega) h)
    exact hb.not_ge this
  have h₁ : ¬ p ∣ q+1 := fun hd => by
    have := twice (by omega) hd (by omega) hpodd
    omega
  have h₂ : ¬ p ∣ q-1 := fun hd => by
    have := twice (by omega) hd (by omega) hpodd
    omega
  have h₃ : ¬ p ∣ q := fun hd => hn (hd.trans hqd)
  have hloc := local_order hp hq hqd hc
  simp only [hp.dvd_mul,h₁,h₂,h₃,or_self] at hloc

end MatrixOrder

theorem OMA.solution : OMA.R_oeis_a233296_R1_H1_R1.H1 := MatrixOrder.criterion
