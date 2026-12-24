import OMAStatements.S_mo_232025
import Mathlib.Algebra.Ring.MinimalAxioms
import Mathlib.Algebra.Ring.Basic
import Mathlib.Tactic.Ring

open OMA.S_mo_232025

namespace OMA.P_mo_232025

instance (D : IntDomainData) : CommRing D.carrier := by
  letI : Add D.carrier := ⟨D.add⟩
  letI : Mul D.carrier := ⟨D.mul⟩
  letI : Neg D.carrier := ⟨D.neg⟩
  letI : Zero D.carrier := ⟨D.zero⟩
  letI : One D.carrier := ⟨D.one⟩
  exact CommRing.ofMinimalAxioms D.add_assoc D.zero_add
    (fun a => (D.add_comm (D.neg a) a).trans (D.add_neg a))
    D.mul_assoc D.mul_comm D.one_mul D.left_distrib

instance (D : IntDomainData) : NoZeroDivisors D.carrier := ⟨fun {a b} => D.no_zero_div a b⟩

lemma dom_pow (D : IntDomainData) (x : D.carrier) (n : Nat) :
    domPow D x n = x ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change domPow D x n * x = x ^ (n + 1)
    rw [ih, pow_succ]

lemma curve (D : IntDomainData) (k : Nat) (p : P2Point D) :
    OnCurveCm D (k + 1) p ↔ p.y ^ k * p.z = p.x ^ (k + 1) := by
  unfold OnCurveCm
  simp only [Nat.add_sub_cancel, dom_pow]
  rfl

def image (D : IntDomainData) (k : Nat) (p : P1Point D) : P2Point D :=
  ⟨p.u ^ k * p.v, p.u ^ (k + 1), p.v ^ (k + 1),
    p.nz.elim (fun h => Or.inr (Or.inl (pow_ne_zero _ h)))
      (fun h => Or.inr (Or.inr (pow_ne_zero _ h)))⟩

lemma coords (D : IntDomainData) (k : Nat) (p : P1Point D) :
    (image D k p).x = nuX D (k + 1) p ∧
    (image D k p).y = nuY D (k + 1) p ∧
    (image D k p).z = nuZ D (k + 1) p := by
  simp [nuX, nuY, nuZ, dom_pow, image]
  rfl

lemma on_image (D : IntDomainData) (k : Nat) (p : P1Point D) :
    OnCurveCm D (k + 1) (image D k p) := by
  rw [curve]
  change (p.u ^ (k + 1)) ^ k * p.v ^ (k + 1) = (p.u ^ k * p.v) ^ (k + 1)
  rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm (k + 1) k]

lemma scale (D : IntDomainData) (k : Nat) (p q : P1Point D)
    (a b : D.carrier) (ha : a ≠ 0) (hb : b ≠ 0)
    (hu : a * p.u = b * q.u) (hv : a * p.v = b * q.v) :
    P2Eq D (image D k p) (image D k q) := by
  refine ⟨a ^ (k + 1), b ^ (k + 1), pow_ne_zero _ ha, pow_ne_zero _ hb, ?_, ?_, ?_⟩
  · change a ^ (k + 1) * (p.u ^ k * p.v) = b ^ (k + 1) * (q.u ^ k * q.v)
    calc
      _ = (a * p.u) ^ k * (a * p.v) := by rw [pow_succ a, mul_pow]; ring
      _ = (b * q.u) ^ k * (b * q.v) := by rw [hu, hv]
      _ = _ := by rw [pow_succ b, mul_pow]; ring
  · change a ^ (k + 1) * p.u ^ (k + 1) = b ^ (k + 1) * q.u ^ (k + 1)
    rw [← mul_pow, ← mul_pow, hu]
  · change a ^ (k + 1) * p.v ^ (k + 1) = b ^ (k + 1) * q.v ^ (k + 1)
    rw [← mul_pow, ← mul_pow, hv]

lemma equivalent (D : IntDomainData) (k : Nat) (p q : P1Point D) :
    P1Eq D p q ↔ P2Eq D (image D k p) (image D k q) := by
  change p.u * q.v = q.u * p.v ↔ _
  constructor
  · intro h
    by_cases hp : p.u = 0
    · have hv := p.nz.resolve_left (fun h => h hp)
      have hq : q.u = 0 := by
        rw [hp, zero_mul] at h
        exact (mul_eq_zero.mp h.symm).resolve_right hv
      exact scale D k p q q.v p.v (q.nz.resolve_left (fun h => h hq)) hv
        (by simp [hp, hq]) (mul_comm _ _)
    · have hq : q.u ≠ 0 := by
        intro hq
        rw [hq, zero_mul] at h
        exact q.nz.elim (fun h' => h' hq) (fun h' => h' ((mul_eq_zero.mp h).resolve_left hp))
      exact scale D k p q q.u p.u hq hp (mul_comm _ _) h.symm
  · rintro ⟨a, b, ha, hb, hx, hy, _⟩
    change a * (p.u ^ k * p.v) = b * (q.u ^ k * q.v) at hx
    change a * p.u ^ (k + 1) = b * q.u ^ (k + 1) at hy
    by_cases hp : p.u = 0
    · rw [hp, zero_pow (Nat.succ_ne_zero k), mul_zero] at hy
      have hq : q.u = 0 := by
        by_contra hq
        exact (mul_ne_zero hb (pow_ne_zero _ hq)) hy.symm
      simp [hp, hq]
    · rw [pow_succ, pow_succ] at hy
      apply mul_left_cancel₀ (mul_ne_zero ha (pow_ne_zero k hp))
      calc
        _ = (a * (p.u ^ k * p.u)) * q.v := by ring
        _ = (b * (q.u ^ k * q.u)) * q.v := by rw [hy]
        _ = (b * (q.u ^ k * q.v)) * q.u := by ring
        _ = (a * (p.u ^ k * p.v)) * q.u := by rw [hx]
        _ = _ := by ring

lemma onto (D : IntDomainData) (k : Nat) (hk : 0 < k) (q : P2Point D)
    (hq : OnCurveCm D (k + 1) q) :
    ∃ p : P1Point D, P2Eq D (image D k p) q := by
  rw [curve] at hq
  by_cases hy : q.y = 0
  · rw [hy, zero_pow hk.ne', zero_mul] at hq
    have hx : q.x = 0 := by
      by_contra hx
      exact (pow_ne_zero (k + 1) hx) hq.symm
    have hz := (q.nz.resolve_left (fun h => h hx)).resolve_left (fun h => h hy)
    refine ⟨⟨0, 1, Or.inr (Ne.symm D.zero_ne_one)⟩, q.z, 1, hz,
      Ne.symm D.zero_ne_one, ?_, ?_, ?_⟩
    · change q.z * (0 ^ k * 1) = 1 * q.x
      simp [hx, zero_pow hk.ne']
    · change q.z * 0 ^ (k + 1) = 1 * q.y
      simp [hy]
    · change q.z * 1 ^ (k + 1) = 1 * q.z
      simp
  · refine ⟨⟨q.y, q.x, Or.inl hy⟩, 1, q.y ^ k, Ne.symm D.zero_ne_one,
      pow_ne_zero _ hy, ?_, ?_, ?_⟩
    · change 1 * (q.y ^ k * q.x) = q.y ^ k * q.x
      rw [one_mul]
    · change 1 * q.y ^ (k + 1) = q.y ^ k * q.y
      rw [one_mul, pow_succ]
    · change 1 * q.x ^ (k + 1) = q.y ^ k * q.z
      rw [one_mul, hq]

lemma kernel_zero {A B : AbGrp} {f : AbHom A B}
    (h : IsExactAt (abZeroHom ZeroAb A) f) : ∀ x, f.toFun x = B.zero → x = A.zero :=
  fun x hx => ((h x).mp hx).choose_spec.symm

lemma injective_of_kernel {A B : AbGrp} (f : AbHom A B)
    (h : ∀ x, f.toFun x = B.zero → x = A.zero) : Function.Injective f.toFun := by
  intro x y he
  have hn := h (A.add x (A.neg y)) (by rw [f.map_add, he, ← f.map_add, A.add_neg, f.map_zero])
  calc
    x = A.add (A.add x (A.neg y)) y := by
      rw [A.add_assoc, A.add_comm (A.neg y) y, A.add_neg, A.add_comm x A.zero, A.zero_add]
    _ = y := by rw [hn, A.zero_add]

lemma point_ext {D : IntDomainData} {p q : P2Point D}
    (hx : p.x = q.x) (hy : p.y = q.y) (hz : p.z = q.z) : p = q := by
  cases p
  cases q
  cases hx
  cases hy
  cases hz
  rfl

end OMA.P_mo_232025

open OMA.P_mo_232025

theorem OMA.solution : type_of% @OMA.S_mo_232025.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro D m hm
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    refine ⟨?_, ?_, ?_⟩
    · exact fun p => ⟨image D k p, (coords D k p).1, (coords D k p).2.1,
        (coords D k p).2.2, on_image D k p⟩
    · intro p q a b hax hay haz hbx hby hbz
      obtain rfl := point_ext (hax.trans (coords D k p).1.symm)
        (hay.trans (coords D k p).2.1.symm) (haz.trans (coords D k p).2.2.symm)
      obtain rfl := point_ext (hbx.trans (coords D k q).1.symm)
        (hby.trans (coords D k q).2.1.symm) (hbz.trans (coords D k q).2.2.symm)
      exact equivalent D k p q
    · intro q hq
      obtain ⟨p, hp⟩ := onto D k (by omega) q hq
      exact ⟨p, image D k p, (coords D k p).1, (coords D k p).2.1, (coords D k p).2.2, hp⟩
  · intro E m _ h D d hd
    have hz : IsZeroAb ZeroAb := by
      intro x
      cases x
      rfl
    have h0 : IsZeroAb (D.Hc 0) := fun x => kernel_zero D.ex_0 x
      ((D.ex_0E (D.j0.toFun x)).mpr ⟨x, rfl⟩)
    have h1 : IsZeroAb (D.Hc 1) := by
      intro x
      obtain ⟨y, rfl⟩ := (D.ex_1 x).mp rfl
      exact (D.ex_0C y).mpr ⟨y, rfl⟩
    have h2 : IsZeroAb (D.Hc 2) := by
      intro x
      apply kernel_zero D.ex_2
      apply h.1
      exact ((D.ex_2E (D.j2.toFun x)).mpr ⟨x, rfl⟩).trans (abNatMulHom E m).map_zero.symm
    have h3 : IsZeroAb (D.Hc 3) := by
      intro x
      obtain ⟨y, rfl⟩ := (D.ex_3 x).mp rfl
      exact (D.ex_2C y).mpr (h.2 y)
    classical
    have hinj := injective_of_kernel D.j4 (kernel_zero D.ex_4L)
    have hsurj : ∀ y, ∃ x, D.j4.toFun x = y := fun y => (D.ex_4R y).mp rfl
    let inv := fun y => (hsurj y).choose
    have hi : ∀ y, D.j4.toFun (inv y) = y := fun y => (hsurj y).choose_spec
    constructor
    · intro i hi'
      unfold kunnethHc
      split
      next hlo =>
        split
        next hlt =>
          have hcases : i - 2 * (d - 2) = 0 ∨ i - 2 * (d - 2) = 1 ∨
              i - 2 * (d - 2) = 2 ∨ i - 2 * (d - 2) = 3 := by omega
          rcases hcases with hval | hval | hval | hval
          · rw [show (⟨_, hlt⟩ : Fin 5) = 0 from Fin.ext hval]
            exact h0
          · rw [show (⟨_, hlt⟩ : Fin 5) = 1 from Fin.ext hval]
            exact h1
          · rw [show (⟨_, hlt⟩ : Fin 5) = 2 from Fin.ext hval]
            exact h2
          · rw [show (⟨_, hlt⟩ : Fin 5) = 3 from Fin.ext hval]
            exact h3
        next => exact hz
      next => exact hz
    · have he : 2 * d - 2 * (d - 2) = 4 := by omega
      have hl : 2 * (d - 2) ≤ 2 * d := by omega
      unfold kunnethHc
      rw [if_pos hl, dif_pos (show 2 * d - 2 * (d - 2) < 5 by omega)]
      rw [show (⟨_, _⟩ : Fin 5) = 4 from Fin.ext he]
      refine ⟨⟨D.j4, ⟨inv, ?_, ?_⟩, ?_, hi⟩⟩
      · exact hinj ((hi _).trans D.j4.map_zero.symm)
      · intro x y
        apply hinj
        rw [hi, D.j4.map_add, hi, hi]
      · intro x
        exact hinj (hi _)
  · refine ⟨⟨abZeroHom _ _, abZeroHom _ _, ?_, ?_⟩⟩
    · intro x
      change (⟨0, by decide⟩ : Fin 1) = x
      exact Subsingleton.elim _ _
    · intro x
      cases x
      rfl
  · rintro m hm ⟨e⟩
    have he : e.toHom.toFun ⟨1, by omega⟩ = e.toHom.toFun ⟨0, by omega⟩ :=
      by
        change (_ : Unit) = _
        exact Subsingleton.elim _ _
    have h := congrArg Fin.val ((e.left_inv _).symm.trans
      ((congrArg e.invHom.toFun he).trans (e.left_inv _)))
    contradiction
  · intro g m
    unfold curveB0c curveB1c
    split <;> omega
