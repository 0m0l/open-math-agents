import OMAStatements.S_mo_507071
import Mathlib.Algebra.Group.End

namespace OMA.PPartProof

open OMA.S_mo_507071

variable {G : Type} [Group G]

private theorem bezout {a b : ℕ} (h : Nat.Coprime a b) :
    (a : ℤ) * Nat.gcdA a b + (b : ℤ) * Nat.gcdB a b = 1 := by
  simpa only [show Nat.gcd a b = 1 from h, Nat.cast_one] using
    (Nat.gcd_eq_gcd_ab a b).symm

private theorem pow_eq_one_of_dvd {x : G} {n : ℕ} (h : orderOf x ∣ n) :
    x ^ n = 1 := by
  obtain ⟨k, rfl⟩ := h
  rw [pow_mul, pow_orderOf_eq_one, one_pow]

private theorem pow_zpow_mul_eq_one {x : G} {a b : ℕ} (i : ℤ)
    (h : x ^ (b * a) = 1) :
    (x ^ ((b : ℤ) * i)) ^ a = 1 := by
  rw [← zpow_natCast, ← zpow_mul, mul_right_comm, zpow_mul, ← Nat.cast_mul,
    zpow_natCast, h, one_zpow]

private theorem exists_parts [Finite G] {p : ℕ} (hp : p.Prime) (x : G) :
    ∃ a b : G, IsPPartDecomp p x a b := by
  let n := orderOf x
  let a := ordProj[p] n
  let b := ordCompl[p] n
  have hab : a * b = n := Nat.ordProj_mul_ordCompl_eq_self n p
  have hb : Nat.Coprime b p := (Nat.coprime_ordCompl hp (orderOf_pos x).ne').symm
  have hc : Nat.Coprime a b := hb.symm.pow_left _
  have hx : x ^ (a * b) = 1 := hab.symm ▸ pow_orderOf_eq_one x
  have hy : x ^ (b * a) = 1 := by simpa only [mul_comm b a] using hx
  let u := (b : ℤ) * Nat.gcdB a b
  let v := (a : ℤ) * Nat.gcdA a b
  have huv : u + v = 1 := by
    rw [add_comm]
    exact bezout hc
  refine ⟨x ^ u, x ^ v, ?_, Commute.zpow_zpow_self x u v, ?_, ?_⟩
  · rw [← zpow_add, huv, zpow_one]
  · have hd : orderOf (x ^ u) ∣ a :=
      orderOf_dvd_of_pow_eq_one (pow_zpow_mul_eq_one (Nat.gcdB a b) hy)
    obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow hp).mp hd
    exact ⟨k, hk⟩
  · exact hb.of_dvd_left
      (orderOf_dvd_of_pow_eq_one (pow_zpow_mul_eq_one (Nat.gcdA a b) hx))

private theorem first_eq_power {x y : G} (h : Commute x y) {a b : ℕ}
    (hc : Nat.Coprime a b) (hx : x ^ a = 1) (hy : y ^ b = 1) :
    (x * y) ^ ((b : ℤ) * Nat.gcdB a b) = x := by
  rw [h.mul_zpow, zpow_mul y, zpow_natCast, hy, one_zpow, mul_one]
  have hz : x ^ ((a : ℤ) * Nat.gcdA a b) = 1 := by
    rw [zpow_mul, zpow_natCast, hx, one_zpow]
  have he := congrArg (fun t : ℤ => x ^ t) (bezout hc)
  rwa [zpow_add, hz, one_mul, zpow_one] at he

private theorem parts_unique {p : ℕ} {x a b c d : G}
    (h : IsPPartDecomp p x a b) (h' : IsPPartDecomp p x c d) :
    (a, b) = (c, d) := by
  obtain ⟨hab, hcomm, ⟨k, hk⟩, hb⟩ := h
  obtain ⟨hcd, hcomm', ⟨l, hl⟩, hd⟩ := h'
  let m := p ^ (k + l)
  let n := orderOf b * orderOf d
  have hcop : Nat.Coprime m n := (hb.mul_left hd).symm.pow_left _
  have ha : a ^ m = 1 := pow_eq_one_of_dvd (by
    rw [hk, show m = p ^ k * p ^ l from pow_add p k l]
    exact dvd_mul_right _ _)
  have hc : c ^ m = 1 := pow_eq_one_of_dvd (by
    rw [hl, show m = p ^ k * p ^ l from pow_add p k l]
    exact dvd_mul_left _ _)
  have he := (first_eq_power hcomm hcop ha (pow_eq_one_of_dvd (dvd_mul_right _ _)))
  have he' := (first_eq_power hcomm' hcop hc (pow_eq_one_of_dvd (dvd_mul_left _ _)))
  rw [← hab] at he
  rw [← hcd] at he'
  have hac : a = c := he.symm.trans he'
  exact Prod.ext hac (mul_left_cancel (hab.symm.trans (hcd.trans (by rw [hac]))))

end OMA.PPartProof

open OMA.S_mo_507071 in
theorem OMA.solution : type_of% @OMA.S_mo_507071.main := by
  intro G _ _ p hp
  constructor
  · intro x
    obtain ⟨a, b, h⟩ := OMA.PPartProof.exists_parts hp x
    exact ⟨(a, b), h, fun q hq => OMA.PPartProof.parts_unique hq h⟩
  · intro g x a b h
    let e := MulAut.conj g
    change IsPPartDecomp p (e x) (e a) (e b)
    obtain ⟨hx, hcomm, ⟨k, hk⟩, hb⟩ := h
    refine ⟨?_, ?_, ⟨k, (e.orderOf_eq a).trans hk⟩, ?_⟩
    · simpa only [map_mul] using congrArg e hx
    · simpa only [map_mul] using congrArg e hcomm
    · rwa [e.orderOf_eq b]
