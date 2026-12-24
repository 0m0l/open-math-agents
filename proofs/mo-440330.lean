import OMAStatements.S_mo_440330
import Mathlib.Algebra.Field.MinimalAxioms
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

namespace OMA.Mo440330
open OMA.S_mo_440330
open scoped BigOperators

private noncomputable abbrev asField {K : Type} (F : FieldData K) : Field K := by
  classical
  letI : Add K := ⟨F.add⟩
  letI : Mul K := ⟨F.mul⟩
  letI : Neg K := ⟨F.neg⟩
  letI : Zero K := ⟨F.zero⟩
  letI : One K := ⟨F.one⟩
  letI : Inv K := ⟨fun a => if a = F.zero then F.zero else F.inv a⟩
  refine Field.ofMinimalAxioms K F.add_assoc F.zero_add F.add_left_neg
    F.mul_assoc F.mul_comm F.one_mul ?_ ?_ F.left_distrib ⟨F.one, F.zero, F.one_ne_zero⟩
  · intro a ha
    change F.mul a (if a = F.zero then F.zero else F.inv a) = F.one
    rw [if_neg (show a ≠ F.zero from ha)]
    exact F.mul_inv_cancel a ha
  · change (if F.zero = F.zero then F.zero else F.inv F.zero) = F.zero
    rw [if_pos rfl]

private theorem pow_eq {K : Type} (F : FieldData K) (x : K) (n : Nat) :
    letI := asField F
    powK F x n = x ^ n := by
  letI := asField F
  induction n with
  | zero => rfl
  | succ n ih =>
    change x * powK F x n = x ^ (n + 1)
    rw [ih, pow_succ, mul_comm]

private theorem sum_eq {K : Type} (F : FieldData K) (n : Nat) (g : Fin n → K) :
    letI := asField F
    sumFin F g = ∑ i, g i := by
  letI := asField F
  induction n with
  | zero => exact (Finset.sum_empty : _).symm
  | succ n ih =>
    change sumFin F (fun i => g i.castSucc) + g (Fin.last n) = _
    rw [Fin.sum_univ_castSucc, ih]

private theorem eval_eq {K : Type} (F : FieldData K) {d : Nat} (f : BinaryForm K d) (x y : K) :
    letI := asField F
    evalForm F f x y = ∑ i : Fin (d + 1), f i * (x ^ (d - i.val) * y ^ i.val) := by
  letI := asField F
  unfold evalForm
  rw [sum_eq]
  apply Finset.sum_congr rfl
  intro i _
  change f i * (powK F x _ * powK F y _) = _
  rw [pow_eq, pow_eq]

private def coeff {K : Type} [Zero K] {n : Nat} (q : Fin n → K) (k : Nat) : K :=
  if h : k < n then q ⟨k, h⟩ else 0

private theorem lin_eq {K : Type} (F : FieldData K) {d : Nat}
    (x y : K) (q : BinaryForm K d) (i : Fin (d + 2)) :
    letI := asField F
    mulLinear F x y q i =
      y * coeff q i.val - (if i.val = 0 then 0 else x * coeff q (i.val - 1)) := by
  letI := asField F
  have hi := i.isLt
  have hd : i.val ≠ d + 1 → i.val < d + 1 := by omega
  have hp : i.val - 1 < d + 1 := by omega
  unfold mulLinear subK coeff
  split_ifs with h0 h1 h2 h3 h4
  all_goals first | omega | rfl | skip
  all_goals
    first
    | change _ = _ - (0 : K)
      rw [sub_zero]
      exact congrArg (fun j => y * q j) (Fin.ext h0.symm)
    | change -(_ : K) = (y * 0) - _
      rw [mul_zero, zero_sub]
      exact congrArg (fun j => -(x * q j)) (Fin.ext (by change d = i.val - 1; omega))

private theorem vanishes {K : Type} (F : FieldData K) {d : Nat}
    (x y : K) (q : BinaryForm K d) : evalForm F (mulLinear F x y q) x y = F.zero := by
  letI := asField F
  rw [eval_eq]
  change _ = (0 : K)
  simp_rw [lin_eq, sub_mul, Finset.sum_sub_distrib]
  apply sub_eq_zero.mpr
  rw [Fin.sum_univ_castSucc (fun i : Fin (d + 2) =>
      y * coeff q i.val * (x ^ (d + 1 - i.val) * y ^ i.val)),
    Fin.sum_univ_succ (fun i : Fin (d + 2) =>
      (if i.val = 0 then 0 else x * coeff q (i.val - 1)) *
        (x ^ (d + 1 - i.val) * y ^ i.val))]
  simp only [Fin.val_last, Fin.val_zero, lt_irrefl, coeff, dite_false, mul_zero,
    zero_mul, add_zero, zero_add, if_true]
  apply Finset.sum_congr rfl
  intro i _
  have hi := i.isLt
  have hx : d + 1 - i.val = (d - i.val) + 1 := by omega
  have hs : d + 1 - (i.val + 1) = d - i.val := by omega
  simp only [Fin.val_castSucc, Fin.val_succ, hx, hs, Nat.succ_ne_zero, if_false,
    Nat.add_sub_cancel, dif_pos hi, pow_succ]
  ring


private theorem lin_succ {K : Type} (F : FieldData K) {d : Nat}
    (x y : K) (q : BinaryForm K d) (i : Fin (d + 1)) :
    letI := asField F
    mulLinear F x y q i.succ = y * coeff q (i.val + 1) - x * q i := by
  letI := asField F
  rw [lin_eq]
  simp [coeff, i.isLt]

private theorem eval_agree_last {K : Type} (F : FieldData K) {n : Nat}
    (f g : BinaryForm K n) (x y : K) (hy : y ≠ F.zero)
    (he : evalForm F f x y = evalForm F g x y)
    (ha : ∀ i : Fin n, f i.castSucc = g i.castSucc) :
    ∀ i, f i = g i := by
  letI := asField F
  rw [eval_eq, eval_eq, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc] at he
  simp only [Fin.val_last, Fin.val_castSucc, Nat.sub_self, pow_zero, one_mul] at he
  have hs : (∑ i : Fin n, f i.castSucc * (x ^ (n - i.val) * y ^ i.val)) =
      ∑ i : Fin n, g i.castSucc * (x ^ (n - i.val) * y ^ i.val) :=
    Finset.sum_congr rfl fun i _ => by rw [ha i]
  rw [hs] at he
  have hh : f (Fin.last n) = g (Fin.last n) :=
    mul_right_cancel₀ (pow_ne_zero n hy) (add_left_cancel he)
  intro i
  exact Fin.lastCases hh ha i

private theorem factor {K : Type} (F : FieldData K) (d : Nat) (x y : K)
    (hxy : x ≠ F.zero ∨ y ≠ F.zero) :
    (∀ q : BinaryForm K d, evalForm F (mulLinear F x y q) x y = F.zero) ∧
    (∀ q₁ q₂ : BinaryForm K d,
      (∀ i, mulLinear F x y q₁ i = mulLinear F x y q₂ i) → ∀ j, q₁ j = q₂ j) ∧
    (∀ f : BinaryForm K (d + 1), evalForm F f x y = F.zero →
      ∃ q : BinaryForm K d, ∀ i, f i = mulLinear F x y q i) := by
  letI := asField F
  refine ⟨vanishes F x y, ?_, ?_⟩
  · intro q₁ q₂ h j
    by_cases hy : y = (0 : K)
    · have hx : x ≠ (0 : K) := hxy.resolve_right (fun h => h hy)
      have hh := h j.succ
      rw [lin_succ, lin_succ, hy, zero_mul, zero_mul, zero_sub, zero_sub] at hh
      exact mul_left_cancel₀ hx (neg_injective hh)
    · have hc : ∀ k (hk : k < d + 1), q₁ ⟨k, hk⟩ = q₂ ⟨k, hk⟩ := by
        intro k
        induction k using Nat.strong_induction_on with
        | h k ih =>
          intro hk
          have hh := h (Fin.castSucc ⟨k, hk⟩)
          rw [lin_eq, lin_eq] at hh
          simp only [Fin.val_castSucc, coeff, dif_pos hk] at hh
          have hp : (if k = 0 then 0 else x * coeff q₁ (k - 1)) =
              (if k = 0 then 0 else x * coeff q₂ (k - 1)) := by
            by_cases hz : k = 0
            · simp [hz]
            · have hp : k - 1 < d + 1 := by omega
              simp only [if_neg hz, coeff, dif_pos hp, ih (k - 1) (by omega) hp]
          change y * q₁ ⟨k, hk⟩ - (if k = 0 then 0 else x * coeff q₁ (k - 1)) =
            y * q₂ ⟨k, hk⟩ - (if k = 0 then 0 else x * coeff q₂ (k - 1)) at hh
          rw [hp] at hh
          exact mul_left_cancel₀ hy (sub_left_inj.mp hh)
      exact hc j.val j.isLt
  · intro f hf
    by_cases hy : y = (0 : K)
    · have hx : x ≠ (0 : K) := hxy.resolve_right (fun h => h hy)
      let q : BinaryForm K d := fun j => -(f j.succ / x)
      refine ⟨q, ?_⟩
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · have hh := hf
        rw [eval_eq, Fin.sum_univ_succ] at hh
        change _ = (0 : K) at hh
        simp [hy] at hh
        have h0 : f 0 = (0 : K) := hh.resolve_right hx
        rw [lin_eq]
        simp [hy, h0]
      · rw [lin_succ, hy, zero_mul, zero_sub]
        simp [q, mul_comm x, hx]
    · let seq : Nat → K :=
        Nat.rec (f 0 / y) (fun k a => (coeff f (k + 1) + x * a) / y)
      let q : BinaryForm K d := fun j => seq j.val
      refine ⟨q, eval_agree_last F f _ x y hy (hf.trans (vanishes F x y q).symm) ?_⟩
      intro i
      have hi := i.isLt
      rw [lin_eq]
      simp only [Fin.val_castSucc, coeff, dif_pos hi, q]
      obtain ⟨k, hk⟩ := i
      change f (Fin.castSucc ⟨k, hk⟩) =
        y * seq k - (if k = 0 then 0 else x * coeff q (k - 1))
      cases k with
      | zero =>
        change f 0 = y * (f 0 / y) - (if (0 : Nat) = 0 then 0 else _)
        rw [if_pos rfl, sub_zero, mul_comm, div_mul_cancel₀ _ hy]
      | succ k =>
        have hp : k < d + 1 := by omega
        have hs : k + 1 < d + 2 := by omega
        simp only [seq, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel,
          coeff, dif_pos hp, dif_pos hs, q]
        rw [mul_comm y, div_mul_cancel₀ _ hy, add_sub_cancel_right]
        rfl

private theorem eval_one {K : Type} (F : FieldData K) (f : BinaryForm K 1) (x y : K) :
    letI := asField F
    evalForm F f x y = f 0 * x + f 1 * y := by
  letI := asField F
  rw [eval_eq, Fin.sum_univ_two]
  change f 0 * (x ^ 1 * y ^ 0) + f 1 * (x ^ 0 * y ^ 1) = _
  simp

private theorem eval_two {K : Type} (F : FieldData K) (f : BinaryForm K 2) (x y : K) :
    letI := asField F
    evalForm F f x y = f 0 * x ^ 2 + f 1 * (x * y) + f 2 * y ^ 2 := by
  letI := asField F
  rw [eval_eq, Fin.sum_univ_three]
  change f 0 * (x ^ 2 * y ^ 0) + f 1 * (x ^ 1 * y ^ 1) + f 2 * (x ^ 0 * y ^ 2) = _
  simp

private theorem m0_eq {K : Type} (F : FieldData K) (f g : BinaryForm K 2) :
    letI := asField F
    minor0 F f g = f 1 * g 2 - f 2 * g 1 := rfl

private theorem m1_eq {K : Type} (F : FieldData K) (f g : BinaryForm K 2) :
    letI := asField F
    minor1 F f g = f 2 * g 0 - f 0 * g 2 := rfl

private theorem m2_eq {K : Type} (F : FieldData K) (f g : BinaryForm K 2) :
    letI := asField F
    minor2 F f g = f 0 * g 1 - f 1 * g 0 := rfl

private theorem res_eq {K : Type} (F : FieldData K) (f g : BinaryForm K 2) :
    letI := asField F
    res22 F f g = minor1 F f g ^ 2 - minor0 F f g * minor2 F f g := by
  letI := asField F
  change minor1 F f g * minor1 F f g - minor0 F f g * minor2 F f g = _
  rw [pow_two]

private theorem lin_two {K : Type} (F : FieldData K) (x y : K) (u : BinaryForm K 1) :
    letI := asField F
    (mulLinear F x y u) 0 = y * u 0 ∧
    (mulLinear F x y u) 1 = y * u 1 - x * u 0 ∧
    (mulLinear F x y u) 2 = -(x * u 1) := by
  letI := asField F
  constructor
  · rfl
  constructor <;> rfl

private theorem veronese {K : Type} (F : FieldData K) (x y : K) (u v : BinaryForm K 1) :
    let f := mulLinear F x y u
    let g := mulLinear F x y v
    let delta := subK F (F.mul (u 0) (v 1)) (F.mul (u 1) (v 0))
    minor0 F f g = F.mul delta (F.mul x x) ∧
    minor1 F f g = F.mul delta (F.mul x y) ∧
    minor2 F f g = F.mul delta (F.mul y y) := by
  letI := asField F
  dsimp only
  obtain ⟨hu0, hu1, hu2⟩ := lin_two F x y u
  obtain ⟨hv0, hv1, hv2⟩ := lin_two F x y v
  constructor
  · rw [m0_eq, hu1, hu2, hv1, hv2]
    change _ = (u 0 * v 1 - u 1 * v 0) * (x * x)
    ring
  constructor
  · rw [m1_eq, hu0, hu2, hv0, hv2]
    change _ = (u 0 * v 1 - u 1 * v 0) * (x * y)
    ring
  · rw [m2_eq, hu0, hu1, hv0, hv1]
    change _ = (u 0 * v 1 - u 1 * v 0) * (y * y)
    ring

private theorem sylvester {K : Type} (F : FieldData K) (f g : BinaryForm K 2) (x y : K)
    (hxy : x ≠ F.zero ∨ y ≠ F.zero)
    (hf : evalForm F f x y = F.zero) (hg : evalForm F g x y = F.zero) :
    syl22Apply F f g
      (powK F x 3) (F.mul (powK F x 2) y)
      (F.mul x (powK F y 2)) (powK F y 3) = (F.zero, F.zero, F.zero, F.zero) ∧
    res22 F f g = F.zero := by
  letI := asField F
  constructor
  · simp only [pow_eq]
    change (f 0 * x ^ 3 + f 1 * (x ^ 2 * y) + f 2 * (x * y ^ 2),
      f 0 * (x ^ 2 * y) + f 1 * (x * y ^ 2) + f 2 * y ^ 3,
      g 0 * x ^ 3 + g 1 * (x ^ 2 * y) + g 2 * (x * y ^ 2),
      g 0 * (x ^ 2 * y) + g 1 * (x * y ^ 2) + g 2 * y ^ 3) = (0, 0, 0, 0)
    rw [eval_two] at hf hg
    change _ = (0 : K) at hf hg
    simp only [Prod.mk.injEq]
    exact ⟨by linear_combination x * hf, by linear_combination y * hf,
      by linear_combination x * hg, by linear_combination y * hg⟩
  · obtain ⟨u, hu⟩ := (factor F 1 x y hxy).2.2 f hf
    obtain ⟨v, hv⟩ := (factor F 1 x y hxy).2.2 g hg
    rw [funext hu, funext hv, res_eq]
    obtain ⟨h0, h1, h2⟩ := veronese F x y u v
    rw [h0, h1, h2]
    change (_ * (x * y)) ^ 2 - _ * (x * x) * (_ * (y * y)) = (0 : K)
    ring

private theorem gradient {K : Type} (F : FieldData K) (f g : BinaryForm K 2)
    (hr : res22 F f g = F.zero) :
    res22GradZero F f g ↔
      minor0 F f g = F.zero ∧ minor1 F f g = F.zero ∧ minor2 F f g = F.zero := by
  letI := asField F
  rw [res_eq] at hr
  set a := minor0 F f g with ha
  set b := minor1 F f g with hb
  set c := minor2 F f g with hc
  change b ^ 2 - a * c = (0 : K) at hr
  let t : K := (1 + 1) * b
  change (-(t * g 2) - a * g 1 = 0 ∧ a * g 0 - c * g 2 = 0 ∧
    t * g 0 + c * g 1 = 0 ∧ t * f 2 + a * f 1 = 0 ∧
    c * f 2 - a * f 0 = 0 ∧ -(t * f 0) - c * f 1 = 0) ↔
    a = 0 ∧ b = 0 ∧ c = 0
  constructor
  · rintro ⟨hg1, hg0, hg2, hf1, hf0, hf2⟩
    have hma : a = f 1 * g 2 - f 2 * g 1 := ha.trans (m0_eq F f g)
    have hmc : c = f 0 * g 1 - f 1 * g 0 := hc.trans (m2_eq F f g)
    have haa : a * a = 0 := by
      linear_combination a * hma + g 2 * hf1 + f 2 * hg1
    have haz : a = 0 := (mul_self_eq_zero.mp haa)
    have hbz : b = 0 := by
      rw [haz, zero_mul, sub_zero, pow_two] at hr
      exact mul_self_eq_zero.mp hr
    simp only [t, haz, hbz, mul_zero] at hg2 hf2
    have hcc : c * c = 0 := by
      linear_combination c * hmc + f 0 * hg2 + g 0 * hf2
    exact ⟨haz, hbz, mul_self_eq_zero.mp hcc⟩
  · rintro ⟨h0, h1, h2⟩
    simp [t, h0, h1, h2]

private theorem proportional {K : Type} (F : FieldData K) (f g : BinaryForm K 2)
    (hf : NonzeroForm F f) (hg : NonzeroForm F g) :
    (minor0 F f g = F.zero ∧ minor1 F f g = F.zero ∧ minor2 F f g = F.zero) ↔
      ProjEqForm F f g := by
  letI := asField F
  rw [m0_eq, m1_eq, m2_eq]
  change (_ = (0 : K) ∧ _ = 0 ∧ _ = 0) ↔ ∃ c : K, c ≠ 0 ∧ ∀ i, g i = c * f i
  constructor
  · rintro ⟨h0, h1, h2⟩
    have e0 := sub_eq_zero.mp h0
    have e1 := sub_eq_zero.mp h1
    have e2 := sub_eq_zero.mp h2
    have hdet (i j : Fin 3) : f i * g j = f j * g i := by
      fin_cases i <;> fin_cases j <;>
        first | rfl | exact e0 | exact e0.symm | exact e1 | exact e1.symm |
          exact e2 | exact e2.symm
    obtain ⟨j, hj⟩ := hf
    have hscale (i : Fin 3) : g i = (g j / f j) * f i := by
      rw [mul_comm (g j / f j), ← mul_div_assoc]
      exact (eq_div_iff hj).2 (by simpa only [mul_comm (g i) (f j)] using (hdet i j).symm)
    refine ⟨g j / f j, ?_, hscale⟩
    intro hz
    obtain ⟨i, hi⟩ := hg
    apply hi
    change g i = (0 : K)
    rw [hscale, hz, zero_mul]
  · rintro ⟨c, _, h⟩
    rw [h 0, h 1, h 2]
    exact ⟨by ring, by ring, by ring⟩

private theorem orthogonal {K : Type} (F : FieldData K) (f g : BinaryForm K 2) :
    letI := asField F
    let a := minor0 F f g
    let b := minor1 F f g
    let c := minor2 F f g
    f 0 * a + f 1 * b + f 2 * c = 0 ∧ g 0 * a + g 1 * b + g 2 * c = 0 := by
  letI := asField F
  dsimp only
  rw [m0_eq, m1_eq, m2_eq]
  exact ⟨by ring, by ring⟩

private theorem root_relations {K : Type} (F : FieldData K) (f g : BinaryForm K 2)
    (x y : K) (hf : evalForm F f x y = F.zero) (hg : evalForm F g x y = F.zero) :
    letI := asField F
    minor0 F f g * (x * y) = minor1 F f g * x ^ 2 ∧
    minor0 F f g * y ^ 2 = minor2 F f g * x ^ 2 := by
  letI := asField F
  rw [eval_two] at hf hg
  change _ = (0 : K) at hf hg
  rw [m0_eq, m1_eq, m2_eq]
  exact ⟨by linear_combination g 2 * hf - f 2 * hg,
    by linear_combination f 1 * hg - g 1 * hf⟩

private theorem unique_root {K : Type} (F : FieldData K) (f g : BinaryForm K 2)
    (hr : res22 F f g = F.zero) (hs : ¬ res22GradZero F f g) :
    ∃ x y : K, (x ≠ F.zero ∨ y ≠ F.zero) ∧
      evalForm F f x y = F.zero ∧ evalForm F g x y = F.zero ∧
      ∀ u v : K, (u ≠ F.zero ∨ v ≠ F.zero) →
        evalForm F f u v = F.zero → evalForm F g u v = F.zero → ProjEqP1 F x y u v := by
  letI := asField F
  have hn := fun h => hs ((gradient F f g hr).2 h)
  obtain ⟨hf, hg⟩ := orthogonal F f g
  rw [res_eq] at hr
  set a := minor0 F f g
  set b := minor1 F f g
  set c := minor2 F f g
  change b ^ 2 - a * c = (0 : K) at hr
  change ¬ (a = (0 : K) ∧ b = 0 ∧ c = 0) at hn
  by_cases ha : a = (0 : K)
  · have hb : b = 0 := by
      rw [ha, zero_mul, sub_zero, pow_two] at hr
      exact mul_self_eq_zero.mp hr
    have hc : c ≠ 0 := fun h => hn ⟨ha, hb, h⟩
    simp only [ha, hb, mul_zero, add_zero, zero_add] at hf hg
    have hf2 := (mul_eq_zero.mp hf).resolve_right hc
    have hg2 := (mul_eq_zero.mp hg).resolve_right hc
    refine ⟨0, 1, Or.inr one_ne_zero, ?_, ?_, ?_⟩
    · rw [eval_two]
      change _ = (0 : K)
      simp [hf2]
    · rw [eval_two]
      change _ = (0 : K)
      simp [hg2]
    · intro u v _ hu hv
      have h := (root_relations F f g u v hu hv).2
      change a * v ^ 2 = c * u ^ 2 at h
      rw [ha, zero_mul, eq_comm, pow_two] at h
      have hu0 := mul_self_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hc)
      change (0 : K) * v = 1 * u
      simp [hu0]
  · refine ⟨a, b, Or.inl ha, ?_, ?_, ?_⟩
    · rw [eval_two]
      change _ = (0 : K)
      linear_combination a * hf + f 2 * hr
    · rw [eval_two]
      change _ = (0 : K)
      linear_combination a * hg + g 2 * hr
    · intro u v huv hu hv
      obtain ⟨h1, h2⟩ := root_relations F f g u v hu hv
      change a * (u * v) = b * u ^ 2 at h1
      change a * v ^ 2 = c * u ^ 2 at h2
      have hu0 : u ≠ (0 : K) := by
        intro he
        simp [he, ha, pow_two] at h2
        exact (huv.resolve_left (fun hn => hn he)) h2
      change a * v = b * u
      apply mul_left_cancel₀ hu0
      linear_combination h1

private theorem xy_branch {K : Type} (F : FieldData K) :
    NonzeroForm F (formXY F) ∧
    res22 F (formXY F) (formXY F) = F.zero ∧
    res22GradZero F (formXY F) (formXY F) ∧
    evalForm F (formXY F) F.one F.zero = F.zero ∧
    evalForm F (formXY F) F.zero F.one = F.zero ∧
    ¬ ProjEqP1 F F.one F.zero F.zero F.one := by
  letI := asField F
  have h0 : formXY F 0 = (0 : K) := rfl
  have h1 : formXY F 1 = (1 : K) := rfl
  have h2 : formXY F 2 = (0 : K) := rfl
  have hm0 : minor0 F (formXY F) (formXY F) = (0 : K) := by rw [m0_eq]; ring
  have hm1 : minor1 F (formXY F) (formXY F) = (0 : K) := by rw [m1_eq]; ring
  have hm2 : minor2 F (formXY F) (formXY F) = (0 : K) := by rw [m2_eq]; ring
  have hr : res22 F (formXY F) (formXY F) = F.zero := by
    rw [res_eq, hm0, hm1, hm2]
    change (0 : K) ^ 2 - 0 * 0 = 0
    simp
  refine ⟨⟨1, ?_⟩, hr, (gradient F _ _ hr).2 ⟨hm0, hm1, hm2⟩, ?_, ?_, ?_⟩
  · rw [h1]
    exact one_ne_zero
  · rw [eval_two, h0, h1, h2]
    change (0 : K) * 1 ^ 2 + 1 * (1 * 0) + 0 * 0 ^ 2 = 0
    simp
  · rw [eval_two, h0, h1, h2]
    change (0 : K) * 0 ^ 2 + 1 * (0 * 1) + 0 * 1 ^ 2 = 0
    simp
  · change ¬ ((1 : K) * 1 = 0 * 0)
    simp

private theorem linear_diagonal {K : Type} (F : FieldData K) (r : Nat)
    (fs : Fin r → BinaryForm K 1) (hn : ∀ i, NonzeroForm F (fs i)) :
    (∃ i j : Fin r, i ≠ j ∧ ∃ x y : K, (x ≠ F.zero ∨ y ≠ F.zero) ∧
      evalForm F (fs i) x y = F.zero ∧ evalForm F (fs j) x y = F.zero) ↔
    (∃ i j : Fin r, i ≠ j ∧
      ProjEqP1 F (F.neg (fs i 1)) (fs i 0) (F.neg (fs j 1)) (fs j 0)) := by
  letI := asField F
  constructor
  · rintro ⟨i, j, hij, x, y, hxy, hi, hj⟩
    rw [eval_one] at hi hj
    change _ = (0 : K) at hi hj
    refine ⟨i, j, hij, ?_⟩
    change -(fs i 1) * fs j 0 = fs i 0 * -(fs j 1)
    rcases hxy with hx | hy
    · apply mul_left_cancel₀ hx
      linear_combination fs j 1 * hi - fs i 1 * hj
    · apply mul_left_cancel₀ hy
      linear_combination fs i 0 * hj - fs j 0 * hi
  · rintro ⟨i, j, hij, he⟩
    change -(fs i 1) * fs j 0 = fs i 0 * -(fs j 1) at he
    refine ⟨i, j, hij, -(fs i 1), fs i 0, ?_, ?_, ?_⟩
    · obtain ⟨k, hk⟩ := hn i
      fin_cases k
      · exact Or.inr hk
      · exact Or.inl (neg_ne_zero.mpr hk)
    · rw [eval_one]
      change _ = (0 : K)
      ring
    · rw [eval_one]
      change _ = (0 : K)
      linear_combination he

private theorem sum_offset (q n t : Nat) :
    sumNat n (fun k => q ^ (t + k)) = q ^ t * geomSum q n := by
  induction n with
  | zero => simp [sumNat, geomSum]
  | succ n ih =>
    rw [sumNat, ih, pow_add]
    change _ = q ^ t * (geomSum q n + q ^ n)
    rw [Nat.mul_add]

private theorem weighted (d e q t : Nat) :
    sumNat d (fun b => sumNat e (fun c => q ^ (t + b + c))) =
      q ^ t * geomSum q d * geomSum q e := by
  induction d with
  | zero => simp [sumNat, geomSum]
  | succ d ih =>
    rw [sumNat, ih, sum_offset, pow_add]
    change _ = q ^ t * (geomSum q d + q ^ d) * geomSum q e
    ring

private theorem geom_one (n : Nat) : geomSum 1 n = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change geomSum 1 n + 1 ^ n = n + 1
    rw [ih, one_pow]

private theorem weights (d e q : Nat) :
    cellWeightPoly d e q = (1 + q) * geomSum q d * geomSum q e ∧
    cellWeightPoly d e 1 = 2 * d * e := by
  have h (z : Nat) : cellWeightPoly d e z = (1 + z) * geomSum z d * geomSum z e := by
    change (0 + sumNat d (fun b => sumNat e (fun c => z ^ (1 + b + c)))) +
      sumNat d (fun b => sumNat e (fun c => z ^ (0 + b + c))) = _
    rw [zero_add, weighted, weighted, pow_zero, pow_one]
    ring
  exact ⟨h q, by rw [h, geom_one, geom_one]⟩

end OMA.Mo440330

open OMA.Mo440330

theorem OMA.solution : type_of% @OMA.S_mo_440330.main := by
  refine ⟨@factor, weights, @sylvester, @veronese, ?_, ?_, @xy_branch, @linear_diagonal⟩
  · intro K F f g hf hg hr
    exact ⟨gradient F f g hr, proportional F f g hf hg⟩
  · intro K F f g _ _ hr hs
    exact unique_root F f g hr hs
