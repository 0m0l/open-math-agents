import OMAStatements.S_mo_247014
import Mathlib

open OMA.S_mo_247014

namespace ArtinHelpers

private theorem val_le {p n i j : Nat} (hp : IsPrimeNat p)
    (hi : PadicVal p n i) (hj : PadicVal p n j) : i ≤ j := by
  obtain ⟨a, ha, _⟩ := hi
  obtain ⟨b, hb, hnb⟩ := hj
  have h := hp.1
  by_contra hn
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show j + 1 ≤ i by omega)
  rw [hd, Nat.add_assoc, pow_add, pow_add, pow_one, Nat.mul_assoc,
    Nat.mul_assoc] at ha
  exact hnb ⟨p ^ d * a, Nat.mul_left_cancel (Nat.pow_pos (by omega)) (hb.symm.trans ha)⟩

private theorem val_unique {p n i j : Nat} (hp : IsPrimeNat p)
    (hi : PadicVal p n i) (hj : PadicVal p n j) : i = j :=
  Nat.le_antisymm (val_le hp hi hj) (val_le hp hj hi)

private theorem val_mul {p a b i j : Nat} (hp : IsPrimeNat p)
    (ha : PadicVal p a i) (hb : PadicVal p b j) : PadicVal p (a * b) (i + j) := by
  obtain ⟨u, rfl, hu⟩ := ha
  obtain ⟨v, rfl, hv⟩ := hb
  refine ⟨u * v, ?_, fun h => (hp.2 u v h).elim hu hv⟩
  rw [pow_add]
  ac_rfl

private theorem val_pow {p : Nat} (hp : IsPrimeNat p) (k : Nat) :
    PadicVal p (p ^ k) k := by
  refine ⟨1, (Nat.mul_one _).symm, fun h => ?_⟩
  have := Nat.eq_one_of_dvd_one h
  have := hp.1
  omega

private theorem identities {p : Nat} (X : EllipticSSK3 p) :
    X.mwRank + listSum X.fiberRanks = 20 ∧
    X.torsOrder * X.torsOrder * p ^ (2 * X.sigma) * X.regDen =
      listProd X.fiberDiscs * X.regNum := by
  constructor
  · have := X.shioda_tate_rank
    omega
  · rw [Nat.mul_assoc, X.orth_height_formula, X.index_disc_formula, ← Nat.mul_assoc (X.torsOrder * X.torsOrder)]

private theorem formula {p : Nat} (hp : IsPrimeNat p) (X : EllipticSSK3 p)
    {t r u v : Nat} (ht : PadicVal p (listProd X.fiberDiscs) t)
    (hr : PadicVal p X.torsOrder r) (hu : PadicVal p X.regNum u)
    (hv : PadicVal p X.regDen v) :
    2 * X.sigma + 2 * r + v = t + u ∧ X.sigma = (t + u - v - 2 * r) / 2 := by
  have h := val_mul hp (val_mul hp (val_mul hp hr hr) (val_pow hp (2 * X.sigma))) hv
  rw [(identities X).2] at h
  have := val_unique hp h (val_mul hp ht hu)
  omega

end ArtinHelpers

open ArtinHelpers

theorem OMA.solution : type_of% @OMA.S_mo_247014.main := by
  refine ⟨fun _ _ _ _ => val_unique, fun _ _ _ _ _ => val_mul,
    fun _ X => identities X, fun _ hp X _ _ _ _ => formula hp X, ?_, ?_⟩
  · intro p hp X t r hnum hden ht hr
    have hone : PadicVal p 1 0 := by simpa using val_pow hp 0
    have hu : PadicVal p X.regNum 0 := hnum.symm ▸ hone
    have hv : PadicVal p X.regDen 0 := hden.symm ▸ hone
    exact (formula hp X ht hr hu hv).1
  · refine ⟨⟨1, by decide, [16, 4], [4, 4], 0, 2, 4, 1, 1, rfl, rfl, rfl⟩,
      ⟨1, by decide, [6, 6, 6], [3, 3, 3], 2, 3, 3, 3, 1, rfl, rfl, rfl⟩, ?_⟩
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
