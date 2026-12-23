import OMAStatements.S_mo_307436
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

namespace OMA.S_mo_307436

private def myNsmul {α : Type} (z : α) (add : α → α → α) : Nat → α → α
  | 0, _ => z
  | n + 1, a => add (myNsmul z add n a) a

private def myZsmul {α : Type} (z : α) (add : α → α → α) (neg : α → α) : Int → α → α
  | Int.ofNat n, a => myNsmul z add n a
  | Int.negSucc n, a => neg (myNsmul z add (n + 1) a)

private abbrev mkAddCommGroup {R V : Type} (o : R) (addR mulR : R → R → R)
    (zV : V) (addV : V → V → V) (negV : V → V) (smul : R → V → V)
    (h : IsRModule R o addR mulR V zV addV negV smul) : AddCommGroup V :=
  { add := addV
    zero := zV
    neg := negV
    add_assoc := h.1
    zero_add := h.2.2.1
    add_zero := fun a => (h.2.1 a zV).trans (h.2.2.1 a)
    add_comm := h.2.1
    neg_add_cancel := h.2.2.2.1
    nsmul := myNsmul zV addV
    nsmul_zero := fun _ => rfl
    nsmul_succ := fun _ _ => rfl
    zsmul := myZsmul zV addV negV
    zsmul_zero' := fun _ => rfl
    zsmul_succ' := fun _ _ => rfl
    zsmul_neg' := fun _ _ => rfl }

private abbrev mkCommRing {R : Type} (z o : R) (add : R → R → R) (neg : R → R) (mul : R → R → R)
    (h : IsCommRing R z o add neg mul) : CommRing R :=
  { toAddCommGroup :=
      { add := add
        zero := z
        neg := neg
        add_assoc := h.1
        zero_add := h.2.2.1
        add_zero := fun a => (h.2.1 a z).trans (h.2.2.1 a)
        add_comm := h.2.1
        neg_add_cancel := h.2.2.2.1
        nsmul := myNsmul z add
        nsmul_zero := fun _ => rfl
        nsmul_succ := fun _ _ => rfl
        zsmul := myZsmul z add neg
        zsmul_zero' := fun _ => rfl
        zsmul_succ' := fun _ _ => rfl
        zsmul_neg' := fun _ _ => rfl }
    mul := mul
    one := o
    mul_assoc := h.2.2.2.2.1
    mul_comm := h.2.2.2.2.2.1
    one_mul := h.2.2.2.2.2.2.1
    mul_one := fun a => (h.2.2.2.2.2.1 a o).trans (h.2.2.2.2.2.2.1 a)
    left_distrib := h.2.2.2.2.2.2.2
    right_distrib := fun a b c => by
      change mul (add a b) c = add (mul a c) (mul b c)
      rw [h.2.2.2.2.2.1 (add a b) c, h.2.2.2.2.2.2.2 c a b, h.2.2.2.2.2.1 c a, h.2.2.2.2.2.1 c b]
    zero_mul := fun a => by
      have h1 : add (mul z a) (mul z a) = add (mul z a) z := by
        have hr : mul (add z z) a = add (mul z a) (mul z a) := by
          rw [h.2.2.2.2.2.1 (add z z) a, h.2.2.2.2.2.2.2 a z z, h.2.2.2.2.2.1 a z]
        rw [← hr, h.2.2.1, h.2.1, h.2.2.1]
      have h2 := congrArg (add (neg (mul z a))) h1
      rw [← h.1, ← h.1, h.2.2.2.1, h.2.2.1, h.2.2.1] at h2
      exact h2
    mul_zero := fun a => by
      change mul a z = z
      rw [h.2.2.2.2.2.1 a z]
      have h1 : add (mul z a) (mul z a) = add (mul z a) z := by
        have hr : mul (add z z) a = add (mul z a) (mul z a) := by
          rw [h.2.2.2.2.2.1 (add z z) a, h.2.2.2.2.2.2.2 a z z, h.2.2.2.2.2.1 a z]
        rw [← hr, h.2.2.1, h.2.1, h.2.2.1]
      have h2 := congrArg (add (neg (mul z a))) h1
      rw [← h.1, ← h.1, h.2.2.2.1, h.2.2.1, h.2.2.1] at h2
      exact h2 }

private abbrev mkModule {R V : Type} (z o : R) (addR : R → R → R) (negR : R → R) (mulR : R → R → R)
    (zV : V) (addV : V → V → V) (negV : V → V) (smul : R → V → V)
    (hR : IsCommRing R z o addR negR mulR)
    (hV : IsRModule R o addR mulR V zV addV negV smul) :
    @Module R V (mkCommRing z o addR negR mulR hR).toSemiring
                (mkAddCommGroup o addR mulR zV addV negV smul hV).toAddCommMonoid :=
  let _ : CommRing R := mkCommRing z o addR negR mulR hR
  let _ : AddCommGroup V := mkAddCommGroup o addR mulR zV addV negV smul hV
  let _ : SMul R V := ⟨smul⟩
  { smul := smul
    one_smul := hV.2.2.2.2.2.2.2
    mul_smul := hV.2.2.2.2.2.2.1
    smul_zero := fun a =>
      have h1 : addV (smul a zV) (smul a zV) = addV (smul a zV) zV := by
        rw [← hV.2.2.2.2.1 a zV zV, hV.2.2.1, hV.2.1, hV.2.2.1]
      add_left_cancel h1
    smul_add := hV.2.2.2.2.1
    add_smul := hV.2.2.2.2.2.1
    zero_smul := fun u =>
      have h1 : addV (smul z u) (smul z u) = addV (smul z u) zV := by
        rw [← hV.2.2.2.2.2.1 z z u, hR.2.2.1, hV.2.1, hV.2.2.1]
      add_left_cancel h1 }

private lemma rpow_eq_pow {R : Type} [CommRing R] (x : R) (n : Nat) :
    rpow (1 : R) (· * ·) x n = x ^ n := by
  induction n with
  | zero => simp [rpow]
  | succ n ih => simp only [rpow, pow_succ, ih]

private lemma rpow_mul_inv {R : Type} [CommRing R] {x y : R} (hxy : x * y = 1) (n : Nat) :
    x ^ n * y ^ n = 1 := by
  rw [← mul_pow, hxy, one_pow]

private lemma geomSum_shift {R : Type} [CommRing R] (r : R) (n : Nat) :
    geomSum (0 : R) (1 : R) (· + ·) (· * ·) r (n + 1) =
    1 + r * geomSum (0 : R) (1 : R) (· + ·) (· * ·) r n := by
  induction n with
  | zero => simp [geomSum, rpow]
  | succ n ih =>
    change geomSum (0 : R) (1 : R) (· + ·) (· * ·) r (n + 1) + rpow (1 : R) (· * ·) r (n + 1) =
      1 + r * (geomSum (0 : R) (1 : R) (· + ·) (· * ·) r n + rpow (1 : R) (· * ·) r n)
    rw [ih, rpow_eq_pow, rpow_eq_pow]
    ring

private lemma geomSum_mul_sub {R : Type} [CommRing R] (r : R) (n : Nat) :
    (r - 1) * geomSum (0 : R) (1 : R) (· + ·) (· * ·) r n = r ^ n - 1 := by
  induction n with
  | zero => simp [geomSum]
  | succ n ih =>
    simp only [geomSum, rpow_eq_pow]
    rw [mul_add, ih]
    ring

private lemma geomSum_inv_eq {R : Type} [CommRing R] {r rInv : R} (hinv : r * rInv = 1) (n : Nat) :
    r ^ n * geomSum (0 : R) (1 : R) (· + ·) (· * ·) rInv n =
    r * geomSum (0 : R) (1 : R) (· + ·) (· * ·) r n := by
  induction n with
  | zero => simp [geomSum]
  | succ n ih =>
    rw [geomSum_shift r n]
    simp only [geomSum, rpow_eq_pow]
    have h1 : r ^ (n + 1) * rInv ^ n = r := by
      rw [pow_succ', mul_assoc, rpow_mul_inv hinv n, mul_one]
    calc
      r ^ (n + 1) * (geomSum (0 : R) (1 : R) (· + ·) (· * ·) rInv n + rInv ^ n)
          = r * (r ^ n * geomSum (0 : R) (1 : R) (· + ·) (· * ·) rInv n) + r ^ (n + 1) * rInv ^ n := by
            rw [mul_add, pow_succ', mul_assoc]
      _ = r * (r * geomSum (0 : R) (1 : R) (· + ·) (· * ·) r n) + r := by rw [ih, h1]
      _ = r * (1 + r * geomSum (0 : R) (1 : R) (· + ·) (· * ·) r n) := by ring

private lemma part1 :
    ∀ (R V : Type) (z o : R) (addR : R → R → R) (negR : R → R) (mulR : R → R → R)
      (q qInv : R) (zV : V) (addV : V → V → V) (negV : V → V) (smul : R → V → V)
      (E F K KInv : V → V),
      IsCommRing R z o addR negR mulR →
      mulR q qInv = o →
      IsUqSl2Module o addR negR mulR q qInv zV addV negV smul E F K KInv →
      (∀ v, casimirOp addR negR mulR q qInv addV smul E F K KInv v =
            casimirOpAlt addR negR mulR q qInv addV smul E F K KInv v) ∧
      (∀ v, casimirOp addR negR mulR q qInv addV smul E F K KInv (E v) =
            E (casimirOp addR negR mulR q qInv addV smul E F K KInv v)) ∧
      (∀ v, casimirOp addR negR mulR q qInv addV smul E F K KInv (F v) =
            F (casimirOp addR negR mulR q qInv addV smul E F K KInv v)) ∧
      (∀ v, casimirOp addR negR mulR q qInv addV smul E F K KInv (K v) =
            K (casimirOp addR negR mulR q qInv addV smul E F K KInv v)) ∧
      (∀ v, casimirOp addR negR mulR q qInv addV smul E F K KInv (KInv v) =
            KInv (casimirOp addR negR mulR q qInv addV smul E F K KInv v)) ∧
      (∀ (l : Nat), 0 < l →
        rpow o mulR (mulR q q) l = o →
        geomSum z o addR mulR (mulR q q) l = z →
        (∀ v, iterOp K l (E v) = E (iterOp K l v)) ∧
        (∀ v, iterOp K l (F v) = F (iterOp K l v)) ∧
        (∀ v, iterOp K l (K v) = K (iterOp K l v)) ∧
        (∀ v, iterOp K l (KInv v) = KInv (iterOp K l v)) ∧
        (∀ v, K (iterOp E l v) = iterOp E l (K v)) ∧
        (∀ v, K (iterOp F l v) = iterOp F l (K v)) ∧
        (∀ v, smul (addR q (negR qInv))
                (addV (iterOp E l (F v)) (negV (F (iterOp E l v)))) = zV) ∧
        (∀ v, smul (addR q (negR qInv))
                (addV (E (iterOp F l v)) (negV (iterOp F l (E v)))) = zV)) := by
  intro R V z o addR negR mulR q qInv zV addV negV smul E F K KInv hR hqqInv hM
  let _instR : CommRing R := mkCommRing z o addR negR mulR hR
  let _instV : AddCommGroup V := mkAddCommGroup o addR mulR zV addV negV smul hM.1
  let _instM : Module R V := mkModule z o addR negR mulR zV addV negV smul hR hM.1
  rcases hM with ⟨_, hE, hF, hK, hKInv, hKKi, hKiK, hKE, hKF, hEF⟩
  have hqq : q * qInv = 1 := hqqInv
  have hq2inv : (q * q) * (qInv * qInv) = 1 := by
    calc (q * q) * (qInv * qInv) = (q * qInv) * (q * qInv) := by ring
    _ = 1 := by rw [hqq, mul_one]
  have hKiE : ∀ v, KInv (E v) = (qInv * qInv) • E (KInv v) := by
    intro v
    have h1 := congrArg KInv (hKE (KInv v))
    rw [hKiK, hKKi, hKInv.2] at h1
    have h2 : (qInv * qInv) • E (KInv v) = (qInv * qInv) • ((q * q) • KInv (E v)) :=
      congrArg (fun w => (qInv * qInv) • w) h1
    rw [← mul_smul, mul_comm (qInv * qInv), hq2inv, one_smul] at h2
    exact h2.symm
  have hKiF : ∀ v, KInv (F v) = (q * q) • F (KInv v) := by
    intro v
    have h1 := congrArg KInv (hKF (KInv v))
    rw [hKiK, hKKi, hKInv.2] at h1
    have h2 : (q * q) • F (KInv v) = (q * q) • ((qInv * qInv) • KInv (F v)) :=
      congrArg (fun w => (q * q) • w) h1
    rw [← mul_smul, hq2inv, one_smul] at h2
    exact h2.symm
  have hCalt : ∀ v, casimirOp addR negR mulR q qInv addV smul E F K KInv v =
      casimirOpAlt addR negR mulR q qInv addV smul E F K KInv v := by
    intro v
    change ((q + -qInv) * (q + -qInv)) • F (E v) + (q • K v + qInv • KInv v) =
      ((q + -qInv) * (q + -qInv)) • E (F v) + (qInv • K v + q • KInv v)
    have hrel : (q + -qInv) • (E (F v) + -F (E v)) = K v + -KInv v := hEF v
    have hrel2 : ((q + -qInv) * (q + -qInv)) • (E (F v) + -F (E v)) =
        (q + -qInv) • (K v + -KInv v) := by
      rw [mul_smul, hrel]
    have hdiff : (((q + -qInv) * (q + -qInv)) • E (F v) + (qInv • K v + q • KInv v)) -
        (((q + -qInv) * (q + -qInv)) • F (E v) + (q • K v + qInv • KInv v)) = 0 := by
      calc
        (((q + -qInv) * (q + -qInv)) • E (F v) + (qInv • K v + q • KInv v)) -
          (((q + -qInv) * (q + -qInv)) • F (E v) + (q • K v + qInv • KInv v))
            = ((q + -qInv) * (q + -qInv)) • (E (F v) + -F (E v)) -
              (q + -qInv) • (K v + -KInv v) := by module
        _ = 0 := by rw [hrel2, sub_self]
    exact (sub_eq_zero.mp hdiff).symm
  have hCE : ∀ v, casimirOp addR negR mulR q qInv addV smul E F K KInv (E v) =
      E (casimirOp addR negR mulR q qInv addV smul E F K KInv v) := by
    have hE1 : ∀ u w, E (u + w) = E u + E w := hE.1
    have hE2 : ∀ c w, E (c • w) = c • E w := hE.2
    have hKE' : ∀ w, K (E w) = (q * q) • E (K w) := hKE
    intro v
    rw [hCalt (E v)]
    change ((q + -qInv) * (q + -qInv)) • E (F (E v)) + (qInv • K (E v) + q • KInv (E v)) =
      E (((q + -qInv) * (q + -qInv)) • F (E v) + (q • K v + qInv • KInv v))
    rw [hE1, hE1, hE2, hE2, hE2, hKE', hKiE, ← mul_smul, ← mul_smul]
    have h1 : qInv * (q * q) = q := by calc qInv * (q * q) = (q * qInv) * q := by ring
      _ = q := by rw [hqq, one_mul]
    have h2 : q * (qInv * qInv) = qInv := by calc q * (qInv * qInv) = (q * qInv) * qInv := by ring
      _ = qInv := by rw [hqq, one_mul]
    rw [h1, h2]
  have hCF : ∀ v, casimirOp addR negR mulR q qInv addV smul E F K KInv (F v) =
      F (casimirOp addR negR mulR q qInv addV smul E F K KInv v) := by
    have hF1 : ∀ u w, F (u + w) = F u + F w := hF.1
    have hF2 : ∀ c w, F (c • w) = c • F w := hF.2
    have hKF' : ∀ w, K (F w) = (qInv * qInv) • F (K w) := hKF
    intro v
    rw [hCalt v]
    change ((q + -qInv) * (q + -qInv)) • F (E (F v)) + (q • K (F v) + qInv • KInv (F v)) =
      F (((q + -qInv) * (q + -qInv)) • E (F v) + (qInv • K v + q • KInv v))
    rw [hF1, hF1, hF2, hF2, hF2, hKF', hKiF, ← mul_smul, ← mul_smul]
    have h1 : q * (qInv * qInv) = qInv := by calc q * (qInv * qInv) = (q * qInv) * qInv := by ring
      _ = qInv := by rw [hqq, one_mul]
    have h2 : qInv * (q * q) = q := by calc qInv * (q * q) = (q * qInv) * q := by ring
      _ = q := by rw [hqq, one_mul]
    rw [h1, h2]
  have hCK : ∀ v, casimirOp addR negR mulR q qInv addV smul E F K KInv (K v) =
      K (casimirOp addR negR mulR q qInv addV smul E F K KInv v) := by
    have hK1 : ∀ u w, K (u + w) = K u + K w := hK.1
    have hK2 : ∀ c w, K (c • w) = c • K w := hK.2
    have hF2 : ∀ c w, F (c • w) = c • F w := hF.2
    have hKE' : ∀ w, K (E w) = (q * q) • E (K w) := hKE
    have hKF' : ∀ w, K (F w) = (qInv * qInv) • F (K w) := hKF
    intro v
    change ((q + -qInv) * (q + -qInv)) • F (E (K v)) + (q • K (K v) + qInv • KInv (K v)) =
      K (((q + -qInv) * (q + -qInv)) • F (E v) + (q • K v + qInv • KInv v))
    rw [hK1, hK1, hK2, hK2, hK2, hKF', hKE', hF2, ← mul_smul, ← mul_smul]
    have hcoef : (q + -qInv) * (q + -qInv) * (qInv * qInv) * (q * q) = (q + -qInv) * (q + -qInv) := by
      calc (q + -qInv) * (q + -qInv) * (qInv * qInv) * (q * q)
          = (q + -qInv) * (q + -qInv) * (q * q * (qInv * qInv)) := by ring
      _ = (q + -qInv) * (q + -qInv) := by rw [hq2inv, mul_one]
    rw [hcoef, hKKi, hKiK]
  have hCKi : ∀ v, casimirOp addR negR mulR q qInv addV smul E F K KInv (KInv v) =
      KInv (casimirOp addR negR mulR q qInv addV smul E F K KInv v) := by
    intro v
    have h1 := congrArg KInv (hCK (KInv v))
    rw [hKKi, hKiK] at h1
    exact h1.symm
  refine ⟨hCalt, hCE, hCF, hCK, hCKi, ?_⟩
  intro l hl hq2l hgeom
  have hq2l' : (q * q) ^ l = 1 := by rw [← rpow_eq_pow]; exact hq2l
  have hq2il' : (qInv * qInv) ^ l = 1 := by
    have h1 := rpow_mul_inv hq2inv l
    rw [hq2l', one_mul] at h1
    exact h1
  have hgeom_inv : geomSum (0 : R) (1 : R) (· + ·) (· * ·) (qInv * qInv) l = 0 := by
    have h1 := geomSum_inv_eq hq2inv l
    have hg : geomSum (0 : R) (1 : R) (· + ·) (· * ·) (q * q) l = 0 := hgeom
    rw [hq2l', one_mul, hg, mul_zero] at h1
    exact h1
  have hKnE : ∀ n v, iterOp K n (E v) = (q * q) ^ n • E (iterOp K n v) := by
    have hK2 : ∀ c w, K (c • w) = c • K w := hK.2
    have hKE' : ∀ w, K (E w) = (q * q) • E (K w) := hKE
    intro n
    induction n with
    | zero => intro v; simp [iterOp]
    | succ n ih =>
      intro v; simp only [iterOp]
      rw [ih, hK2, hKE', ← mul_smul, pow_succ]
  have hKnF : ∀ n v, iterOp K n (F v) = (qInv * qInv) ^ n • F (iterOp K n v) := by
    have hK2 : ∀ c w, K (c • w) = c • K w := hK.2
    have hKF' : ∀ w, K (F w) = (qInv * qInv) • F (K w) := hKF
    intro n
    induction n with
    | zero => intro v; simp [iterOp]
    | succ n ih =>
      intro v; simp only [iterOp]
      rw [ih, hK2, hKF', ← mul_smul, pow_succ]
  have hKnK : ∀ n v, iterOp K n (K v) = K (iterOp K n v) := by
    intro n
    induction n with
    | zero => intro v; rfl
    | succ n ih => intro v; simp only [iterOp]; rw [ih]
  have hKnKi : ∀ n v, iterOp K n (KInv v) = KInv (iterOp K n v) := by
    intro n
    induction n with
    | zero => intro v; rfl
    | succ n ih =>
      intro v; simp only [iterOp]
      have h1 := congrArg KInv (hKnK n v)
      rw [ih, hKKi, hKiK]
  have hKEn : ∀ n v, K (iterOp E n v) = (q * q) ^ n • iterOp E n (K v) := by
    have hKE' : ∀ w, K (E w) = (q * q) • E (K w) := hKE
    have hE2 : ∀ c w, E (c • w) = c • E w := hE.2
    intro n
    induction n with
    | zero => intro v; simp [iterOp]
    | succ n ih =>
      intro v; simp only [iterOp]
      rw [hKE', ih, hE2, ← mul_smul, pow_succ']
  have hKiEn : ∀ n v, KInv (iterOp E n v) = (qInv * qInv) ^ n • iterOp E n (KInv v) := by
    have hE2 : ∀ c w, E (c • w) = c • E w := hE.2
    intro n
    induction n with
    | zero => intro v; simp [iterOp]
    | succ n ih =>
      intro v; simp only [iterOp]
      rw [hKiE, ih, hE2, ← mul_smul, pow_succ']
  have hKFn : ∀ n v, K (iterOp F n v) = (qInv * qInv) ^ n • iterOp F n (K v) := by
    have hKF' : ∀ w, K (F w) = (qInv * qInv) • F (K w) := hKF
    have hF2 : ∀ c w, F (c • w) = c • F w := hF.2
    intro n
    induction n with
    | zero => intro v; simp [iterOp]
    | succ n ih =>
      intro v; simp only [iterOp]
      rw [hKF', ih, hF2, ← mul_smul, pow_succ']
  have hKiFn : ∀ n v, KInv (iterOp F n v) = (q * q) ^ n • iterOp F n (KInv v) := by
    have hF2 : ∀ c w, F (c • w) = c • F w := hF.2
    intro n
    induction n with
    | zero => intro v; simp [iterOp]
    | succ n ih =>
      intro v; simp only [iterOp]
      rw [hKiF, ih, hF2, ← mul_smul, pow_succ']
  have hEnF : ∀ n v,
      (q + -qInv) • (iterOp E (n + 1) (F v) + -F (iterOp E (n + 1) v)) =
      geomSum (0 : R) (1 : R) (· + ·) (· * ·) (q * q) (n + 1) • iterOp E n (K v) +
      -(geomSum (0 : R) (1 : R) (· + ·) (· * ·) (qInv * qInv) (n + 1) • iterOp E n (KInv v)) := by
    intro n
    induction n with
    | zero =>
      intro v
      simp only [iterOp, geomSum, rpow, zero_add, one_smul]
      exact hEF v
    | succ n ih =>
      intro v
      have hE1 : ∀ u w, E (u + w) = E u + E w := hE.1
      have hE2 : ∀ c w, E (c • w) = c • E w := hE.2
      have hEneg : ∀ w, E (-w) = -E w := fun w => by
        have := hE1 w (-w)
        rw [add_neg_cancel] at this
        have hE0 : E 0 = 0 := by
          have h0 := hE1 0 0; rw [add_zero] at h0
          exact add_left_cancel (h0.symm.trans (add_zero (E 0)).symm)
        rw [hE0] at this
        exact eq_neg_of_add_eq_zero_right this.symm
      have hsplit : (q + -qInv) • (E (iterOp E (n + 1) (F v)) + -F (E (iterOp E (n + 1) v))) =
          E ((q + -qInv) • (iterOp E (n + 1) (F v) + -F (iterOp E (n + 1) v))) +
          (q + -qInv) • (E (F (iterOp E (n + 1) v)) + -F (E (iterOp E (n + 1) v))) := by
        rw [hE2, hE1, hEneg]
        module
      change (q + -qInv) • (E (iterOp E (n + 1) (F v)) + -F (E (iterOp E (n + 1) v))) = _
      have hEF' : ∀ w, (q + -qInv) • (E (F w) + -F (E w)) = K w + -KInv w := hEF
      rw [hsplit, ih v, hEF', hKEn, hKiEn, hE1, hE2, hEneg, hE2]
      simp only [iterOp, geomSum, rpow_eq_pow]
      module
  have hEFn : ∀ n v,
      (q + -qInv) • (E (iterOp F (n + 1) v) + -iterOp F (n + 1) (E v)) =
      geomSum (0 : R) (1 : R) (· + ·) (· * ·) (qInv * qInv) (n + 1) • iterOp F n (K v) +
      -(geomSum (0 : R) (1 : R) (· + ·) (· * ·) (q * q) (n + 1) • iterOp F n (KInv v)) := by
    intro n
    induction n with
    | zero =>
      intro v
      simp only [iterOp, geomSum, rpow, zero_add, one_smul]
      exact hEF v
    | succ n ih =>
      intro v
      have hF1 : ∀ u w, F (u + w) = F u + F w := hF.1
      have hF2 : ∀ c w, F (c • w) = c • F w := hF.2
      have hFneg : ∀ w, F (-w) = -F w := fun w => by
        have := hF1 w (-w)
        rw [add_neg_cancel] at this
        have hF0 : F 0 = 0 := by
          have h0 := hF1 0 0; rw [add_zero] at h0
          exact add_left_cancel (h0.symm.trans (add_zero (F 0)).symm)
        rw [hF0] at this
        exact eq_neg_of_add_eq_zero_right this.symm
      have hsplit : (q + -qInv) • (E (F (iterOp F (n + 1) v)) + -F (iterOp F (n + 1) (E v))) =
          (q + -qInv) • (E (F (iterOp F (n + 1) v)) + -F (E (iterOp F (n + 1) v))) +
          F ((q + -qInv) • (E (iterOp F (n + 1) v) + -iterOp F (n + 1) (E v))) := by
        rw [hF2, hF1, hFneg]
        module
      change (q + -qInv) • (E (F (iterOp F (n + 1) v)) + -F (iterOp F (n + 1) (E v))) = _
      have hEF' : ∀ w, (q + -qInv) • (E (F w) + -F (E w)) = K w + -KInv w := hEF
      rw [hsplit, hEF', ih v, hKFn, hKiFn, hF1, hF2, hFneg, hF2]
      simp only [iterOp, geomSum, rpow_eq_pow]
      module
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v; rw [hKnE, hq2l', one_smul]
  · intro v; rw [hKnF, hq2il', one_smul]
  · intro v; exact hKnK l v
  · intro v; exact hKnKi l v
  · intro v; rw [hKEn, hq2l', one_smul]
  · intro v; rw [hKFn, hq2il', one_smul]
  · intro v
    cases l with
    | zero => omega
    | succ m =>
      have h := hEnF m v
      have hgeom' : geomSum (0 : R) (1 : R) (· + ·) (· * ·) (q * q) (m + 1) = 0 := hgeom
      rw [hgeom', hgeom_inv, zero_smul, zero_smul, neg_zero, add_zero] at h
      exact h
  · intro v
    cases l with
    | zero => omega
    | succ m =>
      have h := hEFn m v
      have hgeom' : geomSum (0 : R) (1 : R) (· + ·) (· * ·) (q * q) (m + 1) = 0 := hgeom
      rw [hgeom', hgeom_inv, zero_smul, zero_smul, neg_zero, add_zero] at h
      exact h

private lemma part2 :
    ∀ (R V1 V2 : Type) (z o : R) (addR : R → R → R) (negR : R → R) (mulR : R → R → R)
      (zV1 : V1) (addV1 : V1 → V1 → V1) (negV1 : V1 → V1) (smul1 : R → V1 → V1)
      (zV2 : V2) (addV2 : V2 → V2 → V2) (negV2 : V2 → V2) (smul2 : R → V2 → V2)
      (Z1 : V1 → V1) (Z2 : V2 → V2) (phi : V1 → V2) (alpha1 alpha2 : R),
      IsIntegralDomain R z o addR negR mulR →
      IsRModule R o addR mulR V1 zV1 addV1 negV1 smul1 →
      IsRModule R o addR mulR V2 zV2 addV2 negV2 smul2 →
      IsRLinear addV1 smul1 addV2 smul2 phi →
      (∀ v, phi (Z1 v) = Z2 (phi v)) →
      (∀ v, Z1 v = smul1 alpha1 v) →
      (∀ v, Z2 v = smul2 alpha2 v) →
      alpha1 ≠ alpha2 →
      (∀ (c : R) (w : V2), smul2 c w = zV2 → c = z ∨ w = zV2) →
      ∀ v, phi v = zV2 := by
  intro R V1 V2 z o addR negR mulR zV1 addV1 negV1 smul1 zV2 addV2 negV2 smul2
        Z1 Z2 phi alpha1 alpha2 hD hV1 hV2 hphi hcomm hZ1 hZ2 hne htors v
  have h1 : smul2 alpha1 (phi v) = smul2 alpha2 (phi v) := by
    calc smul2 alpha1 (phi v) = phi (smul1 alpha1 v) := (hphi.2 alpha1 v).symm
    _ = phi (Z1 v) := by rw [hZ1]
    _ = Z2 (phi v) := hcomm v
    _ = smul2 alpha2 (phi v) := hZ2 (phi v)
  have h2 : smul2 (addR alpha1 (negR alpha2)) (phi v) = zV2 := by
    rw [hV2.2.2.2.2.2.1, h1]
    have hsmul_neg : smul2 (negR alpha2) (phi v) = negV2 (smul2 alpha2 (phi v)) := by
      have h0 : addV2 (smul2 (negR alpha2) (phi v)) (smul2 alpha2 (phi v)) = zV2 := by
        rw [← hV2.2.2.2.2.2.1, hD.1.2.2.2.1]
        have hzero_smul : smul2 z (phi v) = zV2 := by
          have ha : addV2 (smul2 z (phi v)) (smul2 z (phi v)) = addV2 (smul2 z (phi v)) zV2 := by
            rw [← hV2.2.2.2.2.2.1, hD.1.2.2.1, hV2.2.1, hV2.2.2.1]
          have hc := congrArg (addV2 (negV2 (smul2 z (phi v)))) ha
          rw [← hV2.1, ← hV2.1, hV2.2.2.2.1, hV2.2.2.1, hV2.2.2.1] at hc
          exact hc
        exact hzero_smul
      have hc := congrArg (addV2 (negV2 (smul2 alpha2 (phi v)))) h0
      rw [hV2.2.1 (smul2 (negR alpha2) (phi v)), ← hV2.1, hV2.2.2.2.1, hV2.2.2.1, hV2.2.1, hV2.2.2.1] at hc
      exact hc
    rw [hsmul_neg, hV2.2.1, hV2.2.2.2.1]
  rcases htors (addR alpha1 (negR alpha2)) (phi v) h2 with hzero | hphi0
  · exfalso
    have heq : alpha1 = alpha2 := by
      have hc := congrArg (addR alpha2) hzero
      rw [hD.1.2.1 alpha1 (negR alpha2), ← hD.1.1, hD.1.2.1 alpha2 (negR alpha2),
          hD.1.2.2.2.1, hD.1.2.2.1, hD.1.2.1, hD.1.2.2.1] at hc
      exact hc
    exact hne heq
  · exact hphi0

private lemma part3 :
    ∀ (R : Type) (z o : R) (addR : R → R → R) (negR : R → R) (mulR : R → R → R)
      (q qInv d : R) (l : Nat),
      IsIntegralDomain R z o addR negR mulR →
      mulR q qInv = o →
      mulR (addR q (negR qInv)) d = o →
      (hl2 : 2 ≤ l) →
      rpow o mulR (mulR q q) l = o →
      geomSum z o addR mulR (mulR q q) l = z →
      (∀ (i j : Fin l), i ≠ j →
        rpow o mulR (mulR q q) i.val ≠ rpow o mulR (mulR q q) j.val) →
      (∀ (m : Nat), 0 < m → ∀ (lam lamInv a : R),
        mulR lam lamInv = o →
        let hl : 0 < l := Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hl2
        let E := vmlE z o addR negR mulR q qInv d lam lamInv (m := m) (l := l)
        let F := vmlF z addR mulR a hl (m := m)
        let K := vmlK o mulR qInv lam (m := m) (l := l)
        let KInv := vmlKInv o mulR q lamInv (m := m) (l := l)
        IsUqSl2Module o addR negR mulR q qInv
          (vmlZero z m l) (vmlAdd addR) (vmlNeg negR) (vmlSmul mulR) E F K KInv ∧
        (∀ (P : Vml R m l → Vml R m l),
          IsUqSl2Hom (vmlAdd addR) (vmlSmul mulR) E F K KInv
                     (vmlAdd addR) (vmlSmul mulR) E F K KInv P →
          (∀ v, P (P v) = P v) →
          (∀ v, P v = vmlZero z m l) ∨ (∀ v, P v = v)) ∧
        ((a ≠ z ∨ 2 ≤ m) → ∃ v : Vml R m l, iterOp F l v ≠ vmlZero z m l)) ∧
      (∀ (lam1 lamInv1 a1 lam2 lamInv2 a2 : R),
        mulR lam1 lamInv1 = o →
        mulR lam2 lamInv2 = o →
        (a1 ≠ a2 ∨ rpow o mulR lam1 l ≠ rpow o mulR lam2 l) →
        let hl : 0 < l := Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hl2
        ∀ (phi : Vml R 1 l → Vml R 1 l),
          IsUqSl2Hom (vmlAdd addR) (vmlSmul mulR)
            (vmlE z o addR negR mulR q qInv d lam1 lamInv1)
            (vmlF z addR mulR a1 hl)
            (vmlK o mulR qInv lam1)
            (vmlKInv o mulR q lamInv1)
            (vmlAdd addR) (vmlSmul mulR)
            (vmlE z o addR negR mulR q qInv d lam2 lamInv2)
            (vmlF z addR mulR a2 hl)
            (vmlK o mulR qInv lam2)
            (vmlKInv o mulR q lamInv2)
            phi →
          ∀ v, phi v = vmlZero z 1 l) := by
  intro R z o addR negR mulR q qInv d l hD hqqInv hqd hl2 hq2l hgeom hprim
  let _instR : CommRing R := mkCommRing z o addR negR mulR hD.1
  have hz0 : z = (0 : R) := rfl
  have ho1 : o = (1 : R) := rfl
  have hadd_eq : addR = (· + ·) := rfl
  have hneg_eq : negR = (- ·) := rfl
  have hmul_eq : mulR = (· * ·) := rfl
  simp only [hz0, ho1, hadd_eq, hneg_eq, hmul_eq] at hqqInv hqd hq2l hgeom hprim ⊢
  have hfoldl_congr : ∀ {α : Type} (L : List α) (f g : α → R) (init : R),
      (∀ x ∈ L, f x = g x) →
      L.foldl (fun acc x => acc + f x) init = L.foldl (fun acc x => acc + g x) init := by
    intro α L f g init h; induction L generalizing init with
    | nil => rfl
    | cons x L ih =>
      simp only [List.foldl_cons, h x (List.mem_cons_self ..)]
      exact ih _ (fun y hy => h y (List.mem_cons_of_mem x hy))
  have h1ne0 : (1 : R) ≠ 0 := by rw [← ho1, ← hz0]; exact hD.2.1
  have hdom : ∀ x y : R, x * y = 0 → x = 0 ∨ y = 0 := fun x y h => hD.2.2 x y h
  have hqq : q * qInv = 1 := hqqInv
  have hqd' : (q + -qInv) * d = 1 := hqd
  have hq2inv : (q * q) * (qInv * qInv) = 1 := by
    calc (q * q) * (qInv * qInv) = (q * qInv) * (q * qInv) := by ring
    _ = 1 := by rw [hqq, mul_one]
  have hq2l' : (q * q) ^ l = 1 := by rw [← rpow_eq_pow]; exact hq2l
  have hq2il' : (qInv * qInv) ^ l = 1 := by
    have h1 := rpow_mul_inv hq2inv l
    rw [hq2l', one_mul] at h1
    exact h1
  have hgeom_inv : geomSum (0 : R) (1 : R) (· + ·) (· * ·) (qInv * qInv) l = 0 := by
    have h1 := geomSum_inv_eq hq2inv l
    rw [hq2l', one_mul, hgeom, mul_zero] at h1
    exact h1
  have hl : 0 < l := Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hl2
  -- Helper: Vml R m l is an R-module
  have hvmlMod : ∀ (m : Nat),
      IsRModule R o addR mulR (Vml R m l) (vmlZero z m l) (vmlAdd addR) (vmlNeg negR) (vmlSmul mulR) := by
    intro m
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro u v w; funext r j; exact add_assoc _ _ _
    · intro u v; funext r j; exact add_comm _ _
    · intro u; funext r j; exact zero_add _
    · intro u; funext r j; exact neg_add_cancel _
    · intro c u v; funext r j; exact mul_add _ _ _
    · intro a b u; funext r j; exact add_mul _ _ _
    · intro a b u; funext r j; exact mul_assoc _ _ _
    · intro u; funext r j; exact one_mul _
  -- Helper: iterOp (vmlF ...) k v
  have hF_iter_le : ∀ {m : Nat} (a : R) (v : Vml R m l) (k : Nat) (r : Fin m) (j : Fin l),
      k ≤ j.val →
      iterOp (vmlF z addR mulR a hl (m := m)) k v r j = v r ⟨j.val - k, by omega⟩ := by
    intro m a v k
    induction k with
    | zero => intro r j _; rfl
    | succ k ih =>
      intro r j hk
      simp only [iterOp, vmlF]
      have hj0 : j.val ≠ 0 := by omega
      rw [if_neg hj0, ih r ⟨j.val - 1, by omega⟩ (by dsimp; omega)]
      congr 1; apply Fin.ext; dsimp; omega
  have hF_iter_l : ∀ {m : Nat} (a : R) (v : Vml R m l) (r : Fin m) (j : Fin l),
      iterOp (vmlF z addR mulR a hl (m := m)) l v r j =
        a * v r j + (if r.val = 0 then 0 else v ⟨r.val - 1, by omega⟩ j) := by
    intro m a v r j
    -- Split l = j.val + 1 + (l - 1 - j.val)
    have hsplit : ∀ (t1 t2 : Nat) (w : Vml R m l),
        iterOp (vmlF z addR mulR a hl (m := m)) (t1 + t2) w =
        iterOp (vmlF z addR mulR a hl (m := m)) t1 (iterOp (vmlF z addR mulR a hl (m := m)) t2 w) := by
      intro t1 t2 w
      induction t1 with
      | zero => simp [iterOp]
      | succ t1 ih =>
        rw [Nat.succ_add]; simp only [iterOp, ih]
    have hsum : l = j.val + (1 + (l - 1 - j.val)) := by omega
    have hstep : iterOp (vmlF z addR mulR a hl (m := m)) l v =
        iterOp (vmlF z addR mulR a hl (m := m)) (j.val + (1 + (l - 1 - j.val))) v :=
      congrArg (fun k => iterOp (vmlF z addR mulR a hl (m := m)) k v) hsum
    rw [hstep, hsplit, hF_iter_le a _ j.val r j (le_refl _)]
    have h0 : (⟨j.val - j.val, by omega⟩ : Fin l) = ⟨0, hl⟩ := Fin.ext (by simp)
    rw [h0]
    rw [hsplit 1 (l - 1 - j.val)]
    simp only [iterOp, vmlF, ite_true]
    rw [hF_iter_le a v (l - 1 - j.val) r ⟨l - 1, by omega⟩ (by dsimp; omega)]
    have hidx1 : (⟨l - 1 - (l - 1 - j.val), by omega⟩ : Fin l) = j := Fin.ext (by dsimp; omega)
    rw [hidx1]
    split_ifs with hr0
    · rfl
    · rw [hF_iter_le a v (l - 1 - j.val) ⟨r.val - 1, by omega⟩ ⟨l - 1, by omega⟩ (by dsimp; omega)]
      rw [hidx1]; rfl
  -- Helper: iterOp (vmlK ...) l v = lam^l • v
  have hK_iter_l : ∀ {m : Nat} (lam : R) (v : Vml R m l),
      iterOp (vmlK o mulR qInv lam (m := m) (l := l)) l v = vmlSmul mulR (lam ^ l) v := by
    intro m lam v
    have hK_iter : ∀ (k : Nat) (r : Fin m) (j : Fin l),
        iterOp (vmlK o mulR qInv lam (m := m) (l := l)) k v r j =
          (lam * (qInv * qInv) ^ j.val) ^ k * v r j := by
      intro k
      induction k with
      | zero => intro r j; simp [iterOp]
      | succ k ih =>
        intro r j; simp only [iterOp, vmlK]
        rw [ih]
        simp only [ho1, hmul_eq, rpow_eq_pow]
        rw [← mul_assoc, pow_succ']
    funext r j
    rw [hK_iter l r j, mul_pow, ← pow_mul, mul_comm j.val l, pow_mul, hq2il', one_pow, mul_one]
    rfl
  -- Helper: standard basis vector
  let basis : ∀ {m : Nat}, Fin m → Fin l → Vml R m l := fun r0 j0 r j =>
    if r = r0 ∧ j = j0 then 1 else 0
  refine ⟨?_, ?_⟩
  · intro m hm lam lamInv a hlam
    let E := vmlE z o addR negR mulR q qInv d lam lamInv (m := m) (l := l)
    let F := vmlF z addR mulR a hl (m := m)
    let K := vmlK o mulR qInv lam (m := m) (l := l)
    let KInv := vmlKInv o mulR q lamInv (m := m) (l := l)
    have hlam' : lam * lamInv = 1 := hlam
    refine ⟨?_, ?_, ?_⟩
    · -- IsUqSl2Module
      refine ⟨hvmlMod m, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · constructor
        · intro u v; funext r j; simp only [vmlE, vmlAdd]; split_ifs <;> [exact mul_add _ _ _; exact (add_zero _).symm]
        · intro c u; funext r j; simp only [vmlE, vmlSmul]; split_ifs <;> [ring; exact (mul_zero _).symm]
      · constructor
        · intro u v; funext r j; simp only [vmlF, vmlAdd]; split_ifs <;> ring
        · intro c u; funext r j; simp only [vmlF, vmlSmul]; split_ifs <;> ring
      · constructor
        · intro u v; funext r j; simp only [vmlK, vmlAdd]; exact mul_add _ _ _
        · intro c u; funext r j; simp only [vmlK, vmlSmul]; ring
      · constructor
        · intro u v; funext r j; simp only [vmlKInv, vmlAdd]; exact mul_add _ _ _
        · intro c u; funext r j; simp only [vmlKInv, vmlSmul]; ring
      · intro v; funext r j
        simp only [vmlK, vmlKInv, rpow_eq_pow]
        calc lam * (qInv * qInv) ^ j.val * (lamInv * (q * q) ^ j.val * v r j)
            = (lam * lamInv) * ((q * q) ^ j.val * (qInv * qInv) ^ j.val) * v r j := by ring
        _ = v r j := by rw [hlam', rpow_mul_inv hq2inv j.val, mul_one, one_mul]
      · intro v; funext r j
        simp only [vmlK, vmlKInv, rpow_eq_pow]
        calc lamInv * (q * q) ^ j.val * (lam * (qInv * qInv) ^ j.val * v r j)
            = (lam * lamInv) * ((q * q) ^ j.val * (qInv * qInv) ^ j.val) * v r j := by ring
        _ = v r j := by rw [hlam', rpow_mul_inv hq2inv j.val, mul_one, one_mul]
      · intro v; funext r j
        simp only [vmlK, vmlE, vmlSmul, rpow_eq_pow]
        split_ifs with hj
        · have hpow : (q * q) * (qInv * qInv) ^ (j.val + 1) = (qInv * qInv) ^ j.val := by
            rw [pow_succ', ← mul_assoc, hq2inv, one_mul]
          calc lam * (qInv * qInv) ^ j.val * (vmlCoeff z o addR negR mulR q qInv d lam lamInv (j.val + 1) * v r ⟨j.val + 1, hj⟩)
              = lam * ((q * q) * (qInv * qInv) ^ (j.val + 1)) * (vmlCoeff z o addR negR mulR q qInv d lam lamInv (j.val + 1) * v r ⟨j.val + 1, hj⟩) := by rw [hpow]
          _ = q * q * (vmlCoeff z o addR negR mulR q qInv d lam lamInv (j.val + 1) * (lam * (qInv * qInv) ^ (j.val + 1) * v r ⟨j.val + 1, hj⟩)) := by ring
        · ring
      · intro v; funext r j
        simp only [vmlK, vmlF, vmlSmul, rpow_eq_pow]
        split_ifs with hj0 hr0
        · simp only [hj0, pow_zero, mul_one]
          have hpow : (qInv * qInv) * (qInv * qInv) ^ (l - 1) = 1 := by
            rw [← pow_succ', show l - 1 + 1 = l by omega, hq2il']
          calc lam * (a * v r ⟨l - 1, _⟩ + 0)
              = lam * ((qInv * qInv) * (qInv * qInv) ^ (l - 1)) * (a * v r ⟨l - 1, _⟩) := by rw [hpow, mul_one, add_zero]
          _ = qInv * qInv * (a * (lam * (qInv * qInv) ^ (l - 1) * v r ⟨l - 1, _⟩) + 0) := by ring
        · simp only [hj0, pow_zero, mul_one]
          have hpow : (qInv * qInv) * (qInv * qInv) ^ (l - 1) = 1 := by
            rw [← pow_succ', show l - 1 + 1 = l by omega, hq2il']
          calc lam * (a * v r ⟨l - 1, _⟩ + v ⟨r.val - 1, _⟩ ⟨l - 1, _⟩)
              = lam * ((qInv * qInv) * (qInv * qInv) ^ (l - 1)) * (a * v r ⟨l - 1, _⟩ + v ⟨r.val - 1, _⟩ ⟨l - 1, _⟩) := by rw [hpow, mul_one]
          _ = qInv * qInv * (a * (lam * (qInv * qInv) ^ (l - 1) * v r ⟨l - 1, _⟩) + lam * (qInv * qInv) ^ (l - 1) * v ⟨r.val - 1, _⟩ ⟨l - 1, _⟩) := by ring
        · have hpow : (qInv * qInv) * (qInv * qInv) ^ (j.val - 1) = (qInv * qInv) ^ j.val := by
            rw [← pow_succ', show j.val - 1 + 1 = j.val by omega]
          calc lam * (qInv * qInv) ^ j.val * v r ⟨j.val - 1, _⟩
              = lam * ((qInv * qInv) * (qInv * qInv) ^ (j.val - 1)) * v r ⟨j.val - 1, _⟩ := by rw [hpow]
          _ = qInv * qInv * (lam * (qInv * qInv) ^ (j.val - 1) * v r ⟨j.val - 1, _⟩) := by ring
      · intro v; funext r j
        simp only [vmlSmul, vmlAdd, vmlNeg, vmlE, vmlF, vmlK, vmlKInv, rpow_eq_pow]
        have hsum_l : vmlCoeffSum z o addR negR mulR q qInv lam lamInv l = 0 := by
          have hgen : ∀ k, vmlCoeffSum z o addR negR mulR q qInv lam lamInv k =
              lam * geomSum (0 : R) (1 : R) (· + ·) (· * ·) (qInv * qInv) k -
              lamInv * geomSum (0 : R) (1 : R) (· + ·) (· * ·) (q * q) k := by
            intro k; induction k with
            | zero => simp [vmlCoeffSum, geomSum, hz0]
            | succ k ih =>
              simp only [vmlCoeffSum, geomSum]
              rw [ih]
              simp only [ho1, hadd_eq, hneg_eq, hmul_eq, rpow_eq_pow]
              ring
          rw [hgen l, hgeom, hgeom_inv]; ring
        by_cases hj0 : j.val = 0
        · have hj1 : j.val + 1 < l := by omega
          have hnotlast : ¬ (l - 1 + 1 < l) := by omega
          rw [dif_pos hj1, if_pos hj0]
          have hne0 : (⟨j.val + 1, hj1⟩ : Fin l).val ≠ 0 := by dsimp; omega
          rw [if_neg hne0, dif_neg hnotlast, dif_neg hnotlast]
          have hidx : (⟨j.val + 1 - 1, by omega⟩ : Fin l) = j := Fin.ext (by simp)
          rw [hidx]
          have hfe0 : a * (0 : R) + (if r.val = 0 then (0 : R) else 0) = 0 := by split_ifs <;> ring
          rw [hfe0, neg_zero, add_zero]
          simp only [hj0, pow_zero, mul_one, vmlCoeff, vmlCoeffSum, zero_add]
          calc (q + -qInv) * (d * (lam * 1 + -(lamInv * 1)) * v r j)
              = ((q + -qInv) * d) * (lam + -lamInv) * v r j := by ring
          _ = lam * v r j + -(lamInv * v r j) := by rw [hqd']; ring
        · by_cases hj1 : j.val + 1 < l
          · rw [dif_pos hj1, if_neg hj0]
            have hne0 : (⟨j.val + 1, hj1⟩ : Fin l).val ≠ 0 := by dsimp; omega
            have hprev : (⟨j.val - 1, by omega⟩ : Fin l).val + 1 < l := by dsimp; omega
            rw [if_neg hne0, dif_pos hprev]
            have hidx1 : (⟨j.val + 1 - 1, by omega⟩ : Fin l) = j := Fin.ext (by simp)
            have hidx2 : (⟨j.val - 1 + 1, hprev⟩ : Fin l) = j := Fin.ext (by dsimp; omega)
            rw [hidx1, hidx2]
            have hcs : vmlCoeffSum z o addR negR mulR q qInv lam lamInv (j.val + 1) -
                vmlCoeffSum z o addR negR mulR q qInv lam lamInv (j.val - 1 + 1) =
                lam * (qInv * qInv) ^ j.val + -(lamInv * (q * q) ^ j.val) := by
              have : j.val - 1 + 1 = j.val := by omega
              rw [this]; simp only [vmlCoeffSum, hadd_eq, hneg_eq, hmul_eq, ho1, rpow_eq_pow]; ring
            simp only [vmlCoeff]
            calc (q + -qInv) * (d * vmlCoeffSum z o addR negR mulR q qInv lam lamInv (j.val + 1) * v r j +
                  -(d * vmlCoeffSum z o addR negR mulR q qInv lam lamInv (j.val - 1 + 1) * v r j))
                = ((q + -qInv) * d) *
                  (vmlCoeffSum z o addR negR mulR q qInv lam lamInv (j.val + 1) -
                   vmlCoeffSum z o addR negR mulR q qInv lam lamInv (j.val - 1 + 1)) * v r j := by ring
            _ = lam * (qInv * qInv) ^ j.val * v r j + -(lamInv * (q * q) ^ j.val * v r j) := by
                  rw [hqd', hcs]; ring
          · have hjlast : j.val = l - 1 := by omega
            have hprev : (⟨j.val - 1, by omega⟩ : Fin l).val + 1 < l := by dsimp; omega
            rw [dif_neg hj1, if_neg hj0, dif_pos hprev]
            have hidx2 : (⟨j.val - 1 + 1, hprev⟩ : Fin l) = j := Fin.ext (by dsimp; omega)
            rw [hidx2]
            have hcs : -(vmlCoeffSum z o addR negR mulR q qInv lam lamInv (j.val - 1 + 1)) =
                lam * (qInv * qInv) ^ j.val + -(lamInv * (q * q) ^ j.val) := by
              have h1 : j.val - 1 + 1 = j.val := by omega
              have h2 : j.val + 1 = l := by omega
              rw [h1]
              have h3 := hsum_l
              rw [← h2] at h3
              simp only [vmlCoeffSum, hadd_eq, hneg_eq, hmul_eq, ho1, rpow_eq_pow] at h3
              calc -(vmlCoeffSum z o addR negR mulR q qInv lam lamInv j.val)
                  = (lam * (qInv * qInv) ^ j.val + -(lamInv * (q * q) ^ j.val)) -
                    (vmlCoeffSum z o addR negR mulR q qInv lam lamInv j.val +
                     (lam * (qInv * qInv) ^ j.val + -(lamInv * (q * q) ^ j.val))) := by ring
              _ = lam * (qInv * qInv) ^ j.val + -(lamInv * (q * q) ^ j.val) := by
                    simp only [ho1, hadd_eq, hneg_eq, hmul_eq]; rw [h3, sub_zero]
            simp only [vmlCoeff]
            calc (q + -qInv) * (0 + -(d * vmlCoeffSum z o addR negR mulR q qInv lam lamInv (j.val - 1 + 1) * v r j))
                = ((q + -qInv) * d) * (-(vmlCoeffSum z o addR negR mulR q qInv lam lamInv (j.val - 1 + 1))) * v r j := by ring
            _ = lam * (qInv * qInv) ^ j.val * v r j + -(lamInv * (q * q) ^ j.val * v r j) := by
                  rw [hqd', hcs]; ring
    · -- Indecomposability: any idempotent U_q(sl_2)-endomorphism P is 0 or id
      intro P hP hidem
      -- Step 1: P preserves each j-eigenspace (from K-equivariance and distinct eigenvalues)
      have hP_diag : ∀ (r0 : Fin m) (j0 : Fin l) (r' : Fin m) (j' : Fin l),
          j' ≠ j0 → P (basis r0 j0) r' j' = 0 := by
        intro r0 j0 r' j' hne
        have hK_basis : K (basis r0 j0) = vmlSmul mulR (lam * (qInv * qInv) ^ j0.val) (basis r0 j0) := by
          funext r j; simp only [K, vmlK, vmlSmul, basis]
          change lam * rpow (1 : R) (· * ·) (qInv * qInv) j.val * (if r = r0 ∧ j = j0 then 1 else 0) =
            lam * (qInv * qInv) ^ j0.val * (if r = r0 ∧ j = j0 then 1 else 0)
          rw [rpow_eq_pow]
          split_ifs with h
          · rcases h with ⟨rfl, rfl⟩; ring
          · ring
        have h1 := congrFun (congrFun (hP.2.2.2.1 (basis r0 j0)) r') j'
        change P (K (basis r0 j0)) r' j' = K (P (basis r0 j0)) r' j' at h1
        have hsm : P (vmlSmul mulR (lam * (qInv * qInv) ^ j0.val) (basis r0 j0)) =
            vmlSmul mulR (lam * (qInv * qInv) ^ j0.val) (P (basis r0 j0)) :=
          hP.1.2 (lam * (qInv * qInv) ^ j0.val) (basis r0 j0)
        rw [hK_basis, hsm] at h1
        change lam * (qInv * qInv) ^ j0.val * P (basis r0 j0) r' j' =
          lam * rpow (1 : R) (· * ·) (qInv * qInv) j'.val * P (basis r0 j0) r' j' at h1
        rw [rpow_eq_pow] at h1
        have hdiff : (lam * ((qInv * qInv) ^ j0.val - (qInv * qInv) ^ j'.val)) * P (basis r0 j0) r' j' = 0 := by
          calc (lam * ((qInv * qInv) ^ j0.val - (qInv * qInv) ^ j'.val)) * P (basis r0 j0) r' j'
              = lam * (qInv * qInv) ^ j0.val * P (basis r0 j0) r' j' -
                lam * (qInv * qInv) ^ j'.val * P (basis r0 j0) r' j' := by ring
          _ = 0 := by rw [h1, sub_self]
        rcases hdom _ _ hdiff with hcoef | hzero
        · rcases hdom _ _ hcoef with hlam0 | hqdiff
          · have : (1 : R) = 0 := by rw [← hlam', hlam0, zero_mul]
            exact absurd this h1ne0
          · have hqeq : (qInv * qInv) ^ j0.val = (qInv * qInv) ^ j'.val := sub_eq_zero.mp hqdiff
            have hq2eq : (q * q) ^ j'.val = (q * q) ^ j0.val := by
              calc (q * q) ^ j'.val = (q * q) ^ j'.val * ((q * q) ^ j0.val * (qInv * qInv) ^ j0.val) := by
                    rw [rpow_mul_inv hq2inv j0.val, mul_one]
              _ = (q * q) ^ j0.val * ((q * q) ^ j'.val * (qInv * qInv) ^ j'.val) := by rw [hqeq]; ring
              _ = (q * q) ^ j0.val := by rw [rpow_mul_inv hq2inv j'.val, mul_one]
            have hprim' := hprim j' j0 hne
            rw [rpow_eq_pow, rpow_eq_pow] at hprim'
            exact absurd hq2eq hprim'
        · exact hzero
      -- Step 2: P acts on basis r0 j0 independently of j0 (via F-equivariance)
      have hF_basis : ∀ (r0 : Fin m) (j0 : Fin l) (hj : j0.val + 1 < l),
          F (basis r0 j0) = basis r0 ⟨j0.val + 1, hj⟩ := by
        intro r0 j0 hj; funext r j
        simp only [F, vmlF, basis]
        by_cases hj0 : j.val = 0
        · rw [if_pos hj0]
          have hne_last : (⟨l - 1, Nat.sub_lt hl Nat.zero_lt_one⟩ : Fin l) ≠ j0 := by
            intro h; have := congrArg Fin.val h; dsimp at this; omega
          have hne_j : j ≠ ⟨j0.val + 1, hj⟩ := by
            intro h; have := congrArg Fin.val h; dsimp at this; omega
          have h1 : ¬ (r = r0 ∧ (⟨l - 1, Nat.sub_lt hl Nat.zero_lt_one⟩ : Fin l) = j0) := fun h => hne_last h.2
          have h2 : ¬ (r = r0 ∧ j = ⟨j0.val + 1, hj⟩) := fun h => hne_j h.2
          rw [if_neg h1, if_neg h2]
          by_cases hr0 : r.val = 0
          · rw [if_pos hr0]; change a * 0 + 0 = 0; ring
          · rw [if_neg hr0]
            have h3 : ¬ ((⟨r.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) r.isLt⟩ : Fin m) = r0 ∧ (⟨l - 1, Nat.sub_lt hl Nat.zero_lt_one⟩ : Fin l) = j0) := fun h => hne_last h.2
            rw [if_neg h3]; change a * 0 + 0 = 0; ring
        · rw [if_neg hj0]
          have hiff : (r = r0 ∧ (⟨j.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩ : Fin l) = j0) ↔
              (r = r0 ∧ j = ⟨j0.val + 1, hj⟩) := by
            constructor
            · rintro ⟨rfl, h⟩; refine ⟨rfl, Fin.ext ?_⟩; have := congrArg Fin.val h; dsimp at this ⊢; omega
            · rintro ⟨rfl, h⟩; refine ⟨rfl, Fin.ext ?_⟩; have := congrArg Fin.val h; dsimp at this ⊢; omega
          by_cases h : r = r0 ∧ j = ⟨j0.val + 1, hj⟩
          · rw [if_pos (hiff.mpr h), if_pos h]
          · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h]
      have hP_indep : ∀ (r0 r' : Fin m) (j : Fin l),
          P (basis r0 j) r' j = P (basis r0 ⟨0, hl⟩) r' ⟨0, hl⟩ := by
        intro r0 r' ⟨jv, hjv⟩
        induction jv with
        | zero => simp [rpow]
        | succ jv ih =>
          have h1 := congrFun (congrFun (hP.2.2.1 (basis r0 ⟨jv, by omega⟩)) r') ⟨jv + 1, hjv⟩
          change P (F (basis r0 ⟨jv, by omega⟩)) r' ⟨jv + 1, hjv⟩ =
            F (P (basis r0 ⟨jv, by omega⟩)) r' ⟨jv + 1, hjv⟩ at h1
          rw [hF_basis r0 ⟨jv, by omega⟩ hjv] at h1
          simp only [F, vmlF] at h1
          have hne0 : jv + 1 ≠ 0 := by omega
          rw [if_neg hne0] at h1
          exact h1.trans (ih (by omega))
      -- Let A r' r0 = P (basis r0 0) r' 0
      let A : Fin m → Fin m → R := fun r' r0 => P (basis r0 ⟨0, hl⟩) r' ⟨0, hl⟩
      -- Step 3: P commutes with F^l, hence A commutes with the Jordan shift N
      have hP_Fl : ∀ v, P (iterOp F l v) = iterOp F l (P v) := by
        have hgen : ∀ k v, P (iterOp F k v) = iterOp F k (P v) := by
          intro k; induction k with
          | zero => intro v; rfl
          | succ k ih =>
            intro v; simp only [iterOp]
            have hFcomm : P (F (iterOp F k v)) = F (P (iterOp F k v)) := hP.2.2.1 (iterOp F k v)
            rw [hFcomm, ih]
        exact hgen l
      -- Compute P (v) in terms of A using finite linear combination of basis vectors
      have hP_formula : ∀ (v : Vml R m l) (r' : Fin m) (j' : Fin l),
          P v r' j' =
            (List.finRange m).foldl (fun acc r0 => acc + A r' r0 * v r0 j') 0 := by
        intro v r' j'
        -- Write v = sum_{r0, j0} v r0 j0 • basis r0 j0
        have hdecomp : ∀ (v : Vml R m l),
            v = (List.finRange m).foldl (fun acc r0 =>
              vmlAdd addR acc ((List.finRange l).foldl (fun acc2 j0 =>
                vmlAdd addR acc2 (vmlSmul mulR (v r0 j0) (basis r0 j0))) (vmlZero z m l))) (vmlZero z m l) := by
          intro v; funext r j
          have hfold_eval : ∀ {α : Type} (L : List α) (f : α → Vml R m l) (init : Vml R m l),
              (L.foldl (fun acc x => vmlAdd addR acc (f x)) init) r j =
              L.foldl (fun acc x => acc + f x r j) (init r j) := by
            intro α L f init; induction L generalizing init with
            | nil => rfl
            | cons x L ih => simp only [List.foldl_cons]; exact ih (vmlAdd addR init (f x))
          have hfold_single : ∀ {α : Type} [DecidableEq α] (L : List α) (a0 : α) (ha0 : a0 ∈ L)
              (hnodup : L.Nodup) (g : α → R) (init : R),
              L.foldl (fun acc x => acc + if x = a0 then g x else 0) init = init + g a0 := by
            intro α _ L a0 ha0 hnodup g init
            induction L generalizing init with
            | nil => simp at ha0
            | cons x L ih =>
              simp only [List.foldl_cons]
              rw [List.nodup_cons] at hnodup
              by_cases hxa : x = a0
              · subst hxa
                rw [if_pos rfl]
                have hzero : ∀ (L' : List α) (init' : R), x ∉ L' →
                    L'.foldl (fun acc y => acc + if y = x then g y else 0) init' = init' := by
                  intro L' init' hx; induction L' generalizing init' with
                  | nil => rfl
                  | cons y L' ih' =>
                    simp only [List.foldl_cons, List.mem_cons, not_or] at hx ⊢
                    rw [if_neg (Ne.symm hx.1), add_zero]
                    exact ih' init' hx.2
                exact hzero L (init + g x) hnodup.1
              · rw [if_neg hxa, add_zero]
                simp only [List.mem_cons] at ha0
                rcases ha0 with rfl | hmem
                · exact absurd rfl hxa
                · exact ih hmem hnodup.2 init
          rw [hfold_eval]
          have hinner : ∀ r0 : Fin m,
              ((List.finRange l).foldl (fun acc2 j0 =>
                vmlAdd addR acc2 (vmlSmul mulR (v r0 j0) (basis r0 j0))) (vmlZero z m l)) r j =
              if r = r0 then v r0 j else 0 := by
            intro r0
            rw [hfold_eval]
            simp only [vmlZero, vmlSmul, basis, hz0, hmul_eq]
            rw [hfoldl_congr (List.finRange l) _ (fun j0 => if j0 = j then (if r = r0 then v r0 j0 else 0) else 0) 0]
            · rw [hfold_single (List.finRange l) j (List.mem_finRange j) (List.nodup_finRange l), zero_add]
            · intro j0 _
              by_cases h1 : r = r0 <;> by_cases h2 : j0 = j
              · subst h1; subst h2; simp
              · have : j ≠ j0 := Ne.symm h2; simp [h1, h2, this]
              · simp [h1, h2]
              · simp [h1, h2]
          rw [hfoldl_congr (List.finRange m) _ (fun r0 => if r0 = r then v r0 j else 0) (vmlZero z m l r j)]
          · rw [hfold_single (List.finRange m) r (List.mem_finRange r) (List.nodup_finRange m)]
            simp only [vmlZero, hz0, zero_add]
          · intro r0 _
            rw [hinner r0]
            by_cases h : r = r0
            · subst h; simp
            · simp [h, Ne.symm h]
        have hP_zero : P (vmlZero z m l) = vmlZero z m l := by
          have h0 : P (vmlSmul mulR (0 : R) (vmlZero z m l)) = vmlSmul mulR (0 : R) (P (vmlZero z m l)) :=
            hP.1.2 0 (vmlZero z m l)
          have h1 : vmlSmul mulR (0 : R) (vmlZero z m l) = vmlZero z m l := by
            funext r j; simp only [vmlSmul, vmlZero, hz0, hmul_eq, zero_mul]
          rw [h1] at h0
          funext r j
          have := congrFun (congrFun h0 r) j
          simp only [vmlSmul, vmlZero, hz0, hmul_eq, zero_mul] at this ⊢
          exact this
        have hP_fold : ∀ {α : Type} (L : List α) (f : α → Vml R m l) (init : Vml R m l),
            P (L.foldl (fun acc x => vmlAdd addR acc (f x)) init) =
            L.foldl (fun acc x => vmlAdd addR acc (P (f x))) (P init) := by
          intro α L f init; induction L generalizing init with
          | nil => rfl
          | cons x L ih =>
            simp only [List.foldl_cons]
            have hadd : P (vmlAdd addR init (f x)) = vmlAdd addR (P init) (P (f x)) := hP.1.1 init (f x)
            rw [ih, hadd]
        have hfold_eval : ∀ {α : Type} (L : List α) (f : α → Vml R m l) (init : Vml R m l),
            (L.foldl (fun acc x => vmlAdd addR acc (f x)) init) r' j' =
            L.foldl (fun acc x => acc + f x r' j') (init r' j') := by
          intro α L f init; induction L generalizing init with
          | nil => rfl
          | cons x L ih =>
            simp only [List.foldl_cons]
            rw [ih (vmlAdd addR init (f x))]
            rfl
        have hfold_single : ∀ (L : List (Fin l)) (j0 : Fin l), j0 ∈ L → L.Nodup →
            ∀ (g : Fin l → R) (init : R),
            L.foldl (fun acc x => acc + if x = j0 then g x else 0) init = init + g j0 := by
          intro L j0 hj0 hnodup g init
          induction L generalizing init with
          | nil => simp at hj0
          | cons x L ih =>
            simp only [List.foldl_cons]
            rw [List.nodup_cons] at hnodup
            by_cases hxj : x = j0
            · subst hxj; rw [if_pos rfl]
              have hzero : ∀ (L' : List (Fin l)) (init' : R), x ∉ L' →
                  L'.foldl (fun acc y => acc + if y = x then g y else 0) init' = init' := by
                intro L' init' hx; induction L' generalizing init' with
                | nil => rfl
                | cons y L' ih' =>
                  simp only [List.foldl_cons, List.mem_cons, not_or] at hx ⊢
                  rw [if_neg (Ne.symm hx.1), add_zero]
                  exact ih' init' hx.2
              exact hzero L (init + g x) hnodup.1
            · rw [if_neg hxj, add_zero]
              simp only [List.mem_cons] at hj0
              rcases hj0 with rfl | hmem
              · exact absurd rfl hxj
              · exact ih hmem hnodup.2 init
        conv_lhs => rw [hdecomp v]
        rw [hP_fold, hP_zero, hfold_eval]
        simp only [vmlZero, hz0]
        have hinner : ∀ r0 : Fin m,
            P ((List.finRange l).foldl (fun acc2 j0 =>
              vmlAdd addR acc2 (vmlSmul mulR (v r0 j0) (basis r0 j0))) (vmlZero z m l)) r' j' =
            A r' r0 * v r0 j' := by
          intro r0
          rw [hP_fold, hP_zero, hfold_eval]
          simp only [vmlZero, hz0]
          rw [hfoldl_congr (List.finRange l) _ (fun j0 => if j0 = j' then A r' r0 * v r0 j0 else 0) 0]
          · rw [hfold_single (List.finRange l) j' (List.mem_finRange j') (List.nodup_finRange l), zero_add]
          · intro j0 _
            have hsm : P (vmlSmul mulR (v r0 j0) (basis r0 j0)) =
                vmlSmul mulR (v r0 j0) (P (basis r0 j0)) := hP.1.2 (v r0 j0) (basis r0 j0)
            rw [hsm]
            simp only [vmlSmul, hmul_eq]
            by_cases hj : j0 = j'
            · subst hj; rw [if_pos rfl, hP_indep r0 r' j0, mul_comm]
            · rw [if_neg hj, hP_diag r0 j0 r' j' (Ne.symm hj), mul_zero]
        rw [hfoldl_congr (List.finRange m) _ (fun r0 => A r' r0 * v r0 j') 0]
        intro r0 _
        exact hinner r0
      -- Step 4: A commutes with the nilpotent shift N, so A is lower-triangular Toeplitz
      have hA_comm_N : ∀ (r0 r' : Fin m),
          (if h : r0.val + 1 < m then A r' ⟨r0.val + 1, h⟩ else 0) =
          (if r'.val = 0 then 0 else A ⟨r'.val - 1, by omega⟩ r0) := by
        intro r0 r'
        have h1 := congrFun (congrFun (hP_Fl (basis r0 ⟨0, hl⟩)) r') ⟨0, hl⟩
        rw [hF_iter_l a (P (basis r0 ⟨0, hl⟩)) r' ⟨0, hl⟩] at h1
        have hFl_basis : iterOp F l (basis r0 ⟨0, hl⟩) =
            vmlAdd addR (vmlSmul mulR a (basis r0 ⟨0, hl⟩))
              (if h : r0.val + 1 < m then basis ⟨r0.val + 1, h⟩ ⟨0, hl⟩ else vmlZero z m l) := by
          funext r j
          rw [hF_iter_l a (basis r0 ⟨0, hl⟩) r j]
          simp only [vmlAdd, vmlSmul, hadd_eq, hmul_eq]
          congr 1
          by_cases hlt : r0.val + 1 < m
          · rw [dif_pos hlt]
            simp only [basis]
            by_cases hr0 : r.val = 0
            · rw [if_pos hr0]
              have hne : ¬ (r = ⟨r0.val + 1, hlt⟩ ∧ j = ⟨0, hl⟩) := by
                rintro ⟨h, _⟩; have := congrArg Fin.val h; dsimp at this; omega
              rw [if_neg hne]
            · rw [if_neg hr0]
              have hiff : ((⟨r.val - 1, by omega⟩ : Fin m) = r0 ∧ j = ⟨0, hl⟩) ↔
                  (r = ⟨r0.val + 1, hlt⟩ ∧ j = ⟨0, hl⟩) := by
                constructor
                · rintro ⟨h1, h2⟩; refine ⟨Fin.ext ?_, h2⟩; have := congrArg Fin.val h1; dsimp at this ⊢; omega
                · rintro ⟨h1, h2⟩; refine ⟨Fin.ext ?_, h2⟩; have := congrArg Fin.val h1; dsimp at this ⊢; omega
              by_cases h : r = ⟨r0.val + 1, hlt⟩ ∧ j = ⟨0, hl⟩
              · rw [if_pos (hiff.mpr h), if_pos h]
              · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h]
          · rw [dif_neg hlt]
            simp only [vmlZero, hz0, basis]
            by_cases hr0 : r.val = 0
            · rw [if_pos hr0]
            · rw [if_neg hr0]
              have hne : ¬ ((⟨r.val - 1, by omega⟩ : Fin m) = r0 ∧ j = ⟨0, hl⟩) := by
                rintro ⟨h, _⟩; have := congrArg Fin.val h; dsimp at this; omega
              rw [if_neg hne]
        rw [hFl_basis, hadd_eq, hmul_eq, hP.1.1, hP.1.2] at h1
        have hP0 : P (vmlZero z m l) r' ⟨0, hl⟩ = 0 := by
          have := hP_formula (vmlZero z m l) r' ⟨0, hl⟩
          rw [this]
          have hfold0 : ∀ (L : List (Fin m)) (init : R),
              L.foldl (fun acc r0 => acc + A r' r0 * (0 : R)) init = init := by
            intro L init; induction L generalizing init with
            | nil => rfl
            | cons x L ih => simp only [List.foldl_cons]; rw [mul_zero, add_zero]; exact ih init
          exact hfold0 (List.finRange m) 0
        simp only [vmlAdd, vmlSmul] at h1
        have h2 : (if h : r0.val + 1 < m then A r' ⟨r0.val + 1, h⟩ else 0) =
            P (if h : r0.val + 1 < m then basis ⟨r0.val + 1, h⟩ ⟨0, hl⟩ else vmlZero z m l) r' ⟨0, hl⟩ := by
          split_ifs with h
          · rfl
          · exact hP0.symm
        rw [h2]
        have h3 : a * P (basis r0 ⟨0, hl⟩) r' ⟨0, hl⟩ +
            P (if h : r0.val + 1 < m then basis ⟨r0.val + 1, h⟩ ⟨0, hl⟩ else vmlZero z m l) r' ⟨0, hl⟩ =
            a * P (basis r0 ⟨0, hl⟩) r' ⟨0, hl⟩ +
            (if r'.val = 0 then 0 else A ⟨r'.val - 1, by omega⟩ r0) := h1
        exact add_left_cancel h3
      have hA_upper : ∀ (r' r0 : Fin m), r'.val < r0.val → A r' r0 = 0 := by
        intro ⟨r', hr'⟩
        induction r' with
        | zero =>
          intro r0 hlt
          have h := hA_comm_N ⟨r0.val - 1, by omega⟩ ⟨0, hr'⟩
          have hlt1 : r0.val - 1 + 1 < m := by omega
          rw [dif_pos hlt1, if_pos rfl] at h
          have heq : (⟨r0.val - 1 + 1, hlt1⟩ : Fin m) = r0 := Fin.ext (by dsimp; omega)
          rw [heq] at h; exact h
        | succ r' ih =>
          intro r0 hlt
          have h := hA_comm_N ⟨r0.val - 1, by omega⟩ ⟨r' + 1, hr'⟩
          have hlt1 : r0.val - 1 + 1 < m := by omega
          have hne0 : r' + 1 ≠ 0 := by omega
          rw [dif_pos hlt1, if_neg hne0] at h
          have heq : (⟨r0.val - 1 + 1, hlt1⟩ : Fin m) = r0 := Fin.ext (by dsimp; omega)
          rw [heq] at h
          rw [h]
          exact ih (by omega) ⟨r0.val - 1, by omega⟩ (by dsimp at hlt ⊢; omega)
      have hA_toep : ∀ (d0 : Nat) (r1 r2 : Fin m)
          (hr1 : r1.val + d0 < m) (hr2 : r2.val + d0 < m),
          A ⟨r1.val + d0, hr1⟩ r1 = A ⟨r2.val + d0, hr2⟩ r2 := by
        intro d0
        have hstep : ∀ (r : Fin m) (hr : r.val + 1 + d0 < m),
            A ⟨r.val + 1 + d0, hr⟩ ⟨r.val + 1, by omega⟩ = A ⟨r.val + d0, by omega⟩ r := by
          intro r hr
          have h := hA_comm_N r ⟨r.val + 1 + d0, hr⟩
          have h1 : r.val + 1 < m := by omega
          have h2 : r.val + 1 + d0 ≠ 0 := by omega
          rw [dif_pos h1, if_neg h2] at h
          have heq : (⟨r.val + 1 + d0 - 1, by omega⟩ : Fin m) = ⟨r.val + d0, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [heq] at h; exact h
        have hto0 : ∀ (r : Fin m) (hr : r.val + d0 < m),
            A ⟨r.val + d0, hr⟩ r = A ⟨d0, by omega⟩ ⟨0, hm⟩ := by
          intro ⟨rv, hrv⟩
          induction rv with
          | zero => intro _; congr 1; apply Fin.ext; simp
          | succ rv ih =>
            intro hr
            rw [hstep ⟨rv, by omega⟩ hr]
            exact ih (by omega) (by dsimp at hr ⊢; omega)
        intro r1 r2 h1 h2
        rw [hto0 r1 h1, hto0 r2 h2]
      -- Step 5: A^2 = A on lower-triangular Toeplitz => A = 0 or A = I
      have hA_sq : ∀ (r' r0 : Fin m),
          (List.finRange m).foldl (fun acc t => acc + A r' t * A t r0) 0 = A r' r0 := by
        intro r' r0
        have h1 := congrFun (congrFun (hidem (basis r0 ⟨0, hl⟩)) r') ⟨0, hl⟩
        rw [hP_formula (P (basis r0 ⟨0, hl⟩)) r' ⟨0, hl⟩] at h1
        exact h1
      -- Diagonal entry c0 = A 0 0 satisfies c0^2 = c0
      have hc0_sq : A ⟨0, hm⟩ ⟨0, hm⟩ * A ⟨0, hm⟩ ⟨0, hm⟩ = A ⟨0, hm⟩ ⟨0, hm⟩ := by
        have h := hA_sq ⟨0, hm⟩ ⟨0, hm⟩
        have hfold_single : ∀ (L : List (Fin m)) (init : R),
            ⟨0, hm⟩ ∈ L → L.Nodup →
            L.foldl (fun acc t => acc + A ⟨0, hm⟩ t * A t ⟨0, hm⟩) init =
            init + A ⟨0, hm⟩ ⟨0, hm⟩ * A ⟨0, hm⟩ ⟨0, hm⟩ := by
          intro L init hmem hnodup
          induction L generalizing init with
          | nil => simp at hmem
          | cons x L ih =>
            simp only [List.foldl_cons]
            rw [List.nodup_cons] at hnodup
            by_cases hx : x = ⟨0, hm⟩
            · subst hx
              have hzero : ∀ (L' : List (Fin m)) (init' : R), ⟨0, hm⟩ ∉ L' →
                  L'.foldl (fun acc t => acc + A ⟨0, hm⟩ t * A t ⟨0, hm⟩) init' = init' := by
                intro L' init' hnot; induction L' generalizing init' with
                | nil => rfl
                | cons y L' ih' =>
                  simp only [List.foldl_cons, List.mem_cons, not_or] at hnot ⊢
                  have hy : 0 < y.val := by
                    have : y.val ≠ 0 := fun hv => hnot.1 (Fin.ext hv).symm
                    omega
                  rw [hA_upper ⟨0, hm⟩ y hy, zero_mul, add_zero]
                  exact ih' init' hnot.2
              exact hzero L _ hnodup.1
            · have hxpos : 0 < x.val := by
                have : x.val ≠ 0 := fun hv => hx (Fin.ext hv)
                omega
              rw [hA_upper ⟨0, hm⟩ x hxpos, zero_mul, add_zero]
              simp only [List.mem_cons] at hmem
              rcases hmem with rfl | hm'
              · exact absurd rfl hx
              · exact ih init hm' hnodup.2
        rw [hfold_single (List.finRange m) 0 (List.mem_finRange _) (List.nodup_finRange _), zero_add] at h
        exact h
      have hc0_cases : A ⟨0, hm⟩ ⟨0, hm⟩ = 0 ∨ A ⟨0, hm⟩ ⟨0, hm⟩ = 1 := by
        have h1 : A ⟨0, hm⟩ ⟨0, hm⟩ * (A ⟨0, hm⟩ ⟨0, hm⟩ - 1) = 0 := by
          rw [mul_sub, mul_one, hc0_sq, sub_self]
        rcases hdom _ _ h1 with h0 | h1'
        · exact Or.inl h0
        · exact Or.inr (sub_eq_zero.mp h1')
      rcases hc0_cases with hc0 | hc1
      · -- Case c0 = 0: prove A ⟨d0, _⟩ ⟨0, hm⟩ = 0 for all d0 < m by strong induction
        have hA_zero_col : ∀ (d0 : Nat) (hd0 : d0 < m), A ⟨d0, hd0⟩ ⟨0, hm⟩ = 0 := by
          intro d0
          induction d0 using Nat.strong_induction_on with
          | _ d0 ih =>
            intro hd0
            cases d0 with
            | zero => exact hc0
            | succ d0 =>
              have h := hA_sq ⟨d0 + 1, hd0⟩ ⟨0, hm⟩
              have hzero : ∀ (L : List (Fin m)) (init : R),
                  L.foldl (fun acc t => acc + A ⟨d0 + 1, hd0⟩ t * A t ⟨0, hm⟩) init = init := by
                intro L init; induction L generalizing init with
                | nil => rfl
                | cons t L ihL =>
                  simp only [List.foldl_cons]
                  have hterm : A ⟨d0 + 1, hd0⟩ t * A t ⟨0, hm⟩ = 0 := by
                    by_cases ht : t.val < d0 + 1
                    · rw [ih t.val ht t.isLt, mul_zero]
                    · by_cases hteq : t.val = d0 + 1
                      · have hte : t = ⟨d0 + 1, hd0⟩ := Fin.ext hteq
                        rw [hte]
                        have hd := hA_toep 0 ⟨d0 + 1, hd0⟩ ⟨0, hm⟩ (by omega) (by omega)
                        simp only [Nat.add_zero] at hd
                        rw [hd, hc0, zero_mul]
                      · rw [hA_upper ⟨d0 + 1, hd0⟩ t (by dsimp; omega), zero_mul]
                  rw [hterm, add_zero]
                  exact ihL init
              rw [hzero] at h
              exact h.symm
        left
        intro v; funext r' j'
        rw [hP_formula v r' j']
        have hzero : ∀ (L : List (Fin m)) (init : R),
            L.foldl (fun acc r0 => acc + A r' r0 * v r0 j') init = init := by
          intro L init; induction L generalizing init with
          | nil => rfl
          | cons r0 L ihL =>
            simp only [List.foldl_cons]
            have hAr : A r' r0 = 0 := by
              by_cases hlt : r'.val < r0.val
              · exact hA_upper r' r0 hlt
              · have hd := hA_toep (r'.val - r0.val) r0 ⟨0, hm⟩ (by omega) (by dsimp; omega)
                have heq1 : (⟨r0.val + (r'.val - r0.val), by omega⟩ : Fin m) = r' := Fin.ext (by dsimp; omega)
                have heq2 : (⟨0 + (r'.val - r0.val), by omega⟩ : Fin m) = ⟨r'.val - r0.val, by omega⟩ := Fin.ext (by dsimp; omega)
                rw [heq1, heq2] at hd
                rw [hd]
                exact hA_zero_col (r'.val - r0.val) (by omega)
            rw [hAr, zero_mul, add_zero]
            exact ihL init
        exact hzero (List.finRange m) 0
      · -- Case c0 = 1: prove A ⟨d0, _⟩ ⟨0, hm⟩ = 0 for all 0 < d0 < m by strong induction
        have hA_off_zero : ∀ (d0 : Nat) (hd0 : d0 < m), 0 < d0 → A ⟨d0, hd0⟩ ⟨0, hm⟩ = 0 := by
          intro d0
          induction d0 using Nat.strong_induction_on with
          | _ d0 ih =>
            intro hd0 hd0_pos
            have h := hA_sq ⟨d0, hd0⟩ ⟨0, hm⟩
            -- Sum has two nonzero terms: t = 0 (gives A d0 0 * 1) and t = d0 (gives 1 * A d0 0)
            -- So 2 * A d0 0 = A d0 0 => A d0 0 = 0!
            have hsum_two : ∀ (L : List (Fin m)) (init : R),
                ⟨0, hm⟩ ∈ L → ⟨d0, hd0⟩ ∈ L → L.Nodup →
                L.foldl (fun acc t => acc + A ⟨d0, hd0⟩ t * A t ⟨0, hm⟩) init =
                init + A ⟨d0, hd0⟩ ⟨0, hm⟩ + A ⟨d0, hd0⟩ ⟨0, hm⟩ := by
              have hterm : ∀ t : Fin m,
                  A ⟨d0, hd0⟩ t * A t ⟨0, hm⟩ =
                  (if t = ⟨0, hm⟩ then A ⟨d0, hd0⟩ ⟨0, hm⟩ else 0) +
                  (if t = ⟨d0, hd0⟩ then A ⟨d0, hd0⟩ ⟨0, hm⟩ else 0) := by
                intro t
                have hne : (⟨0, hm⟩ : Fin m) ≠ ⟨d0, hd0⟩ := by
                  intro heq; have := congrArg Fin.val heq; dsimp at this; omega
                by_cases ht0 : t = ⟨0, hm⟩
                · subst ht0; rw [if_pos rfl, if_neg hne, hc1, mul_one, add_zero]
                · by_cases htd : t = ⟨d0, hd0⟩
                  · subst htd; rw [if_neg hne.symm, if_pos rfl, zero_add]
                    have hd := hA_toep 0 ⟨d0, hd0⟩ ⟨0, hm⟩ (by omega) (by omega)
                    simp only [Nat.add_zero] at hd
                    rw [hd, hc1, one_mul]
                  · rw [if_neg ht0, if_neg htd, add_zero]
                    by_cases hlt : t.val < d0
                    · have htpos : 0 < t.val := by
                        have : t.val ≠ 0 := fun hv => ht0 (Fin.ext hv)
                        omega
                      rw [ih t.val hlt t.isLt htpos, mul_zero]
                    · have hgt : d0 < t.val := by
                        have : t.val ≠ d0 := fun hv => htd (Fin.ext hv)
                        omega
                      rw [hA_upper ⟨d0, hd0⟩ t hgt, zero_mul]
              intro L init hmem0 hmemd hnodup
              have hsplit : ∀ (L' : List (Fin m)) (init' : R),
                  L'.foldl (fun acc t => acc + A ⟨d0, hd0⟩ t * A t ⟨0, hm⟩) init' =
                  init' + L'.foldl (fun acc t => acc + if t = ⟨0, hm⟩ then A ⟨d0, hd0⟩ ⟨0, hm⟩ else 0) 0 +
                          L'.foldl (fun acc t => acc + if t = ⟨d0, hd0⟩ then A ⟨d0, hd0⟩ ⟨0, hm⟩ else 0) 0 := by
                intro L' init'; induction L' generalizing init' with
                | nil => simp
                | cons t L' ih' =>
                  simp only [List.foldl_cons, hterm t]
                  rw [ih' (init' + ((if t = ⟨0, hm⟩ then A ⟨d0, hd0⟩ ⟨0, hm⟩ else 0) +
                                   (if t = ⟨d0, hd0⟩ then A ⟨d0, hd0⟩ ⟨0, hm⟩ else 0)))]
                  have hshift : ∀ (f : Fin m → R) (L'' : List (Fin m)) (a0 : R),
                      L''.foldl (fun acc x => acc + f x) a0 = a0 + L''.foldl (fun acc x => acc + f x) 0 := by
                    intro f L'' a0; induction L'' generalizing a0 with
                    | nil => simp
                    | cons x L'' ih'' =>
                      simp only [List.foldl_cons, zero_add]
                      rw [ih'' (a0 + f x), ih'' (f x)]; ring
                  rw [hshift _ L' (0 + _), hshift _ L' (0 + _)]
                  ring
              have hsingle : ∀ (a0 : Fin m) (ha0 : a0 ∈ L),
                  L.foldl (fun acc t => acc + if t = a0 then A ⟨d0, hd0⟩ ⟨0, hm⟩ else 0) 0 =
                  A ⟨d0, hd0⟩ ⟨0, hm⟩ := by
                intro a0 ha0
                have hgen : ∀ (L' : List (Fin m)) (init' : R), a0 ∈ L' → L'.Nodup →
                    L'.foldl (fun acc t => acc + if t = a0 then A ⟨d0, hd0⟩ ⟨0, hm⟩ else 0) init' =
                    init' + A ⟨d0, hd0⟩ ⟨0, hm⟩ := by
                  intro L' init' hmem' hnd'
                  induction L' generalizing init' with
                  | nil => simp at hmem'
                  | cons x L' ih' =>
                    simp only [List.foldl_cons]
                    rw [List.nodup_cons] at hnd'
                    by_cases hxa : x = a0
                    · subst hxa; rw [if_pos rfl]
                      have hzero : ∀ (L'' : List (Fin m)) (init'' : R), x ∉ L'' →
                          L''.foldl (fun acc y => acc + if y = x then A ⟨d0, hd0⟩ ⟨0, hm⟩ else 0) init'' = init'' := by
                        intro L'' init'' hx; induction L'' generalizing init'' with
                        | nil => rfl
                        | cons y L'' ih'' =>
                          simp only [List.foldl_cons, List.mem_cons, not_or] at hx ⊢
                          rw [if_neg (Ne.symm hx.1), add_zero]; exact ih'' init'' hx.2
                      exact hzero L' _ hnd'.1
                    · rw [if_neg hxa, add_zero]
                      simp only [List.mem_cons] at hmem'
                      rcases hmem' with rfl | hm'
                      · exact absurd rfl hxa
                      · exact ih' init' hm' hnd'.2
                rw [hgen L 0 ha0 hnodup, zero_add]
              rw [hsplit, hsingle ⟨0, hm⟩ hmem0, hsingle ⟨d0, hd0⟩ hmemd]
            rw [hsum_two (List.finRange m) 0 (List.mem_finRange _) (List.mem_finRange _) (List.nodup_finRange _),
                zero_add] at h
            have hcancel : A ⟨d0, hd0⟩ ⟨0, hm⟩ + A ⟨d0, hd0⟩ ⟨0, hm⟩ = A ⟨d0, hd0⟩ ⟨0, hm⟩ + 0 := by
              rw [add_zero]; exact h
            exact add_left_cancel hcancel
        right
        intro v; funext r' j'
        rw [hP_formula v r' j']
        have hA_id : ∀ r0 : Fin m, A r' r0 = if r0 = r' then 1 else 0 := by
          intro r0
          by_cases hlt : r'.val < r0.val
          · have hne : r0 ≠ r' := by intro heq; subst heq; omega
            rw [if_neg hne]; exact hA_upper r' r0 hlt
          · by_cases heq : r0 = r'
            · subst heq; rw [if_pos rfl]
              have hd := hA_toep 0 r0 ⟨0, hm⟩ (by omega) (by omega)
              simp only [Nat.add_zero] at hd
              rw [hd, hc1]
            · rw [if_neg heq]
              have hpos : 0 < r'.val - r0.val := by
                have : r0.val ≠ r'.val := fun hv => heq (Fin.ext hv)
                omega
              have hd := hA_toep (r'.val - r0.val) r0 ⟨0, hm⟩ (by omega) (by dsimp; omega)
              have heq1 : (⟨r0.val + (r'.val - r0.val), by omega⟩ : Fin m) = r' := Fin.ext (by dsimp; omega)
              have heq2 : (⟨0 + (r'.val - r0.val), by omega⟩ : Fin m) = ⟨r'.val - r0.val, by omega⟩ := Fin.ext (by dsimp; omega)
              rw [heq1, heq2] at hd
              rw [hd]
              exact hA_off_zero (r'.val - r0.val) (by omega) hpos
        have hsingle : ∀ (L : List (Fin m)) (init : R), r' ∈ L → L.Nodup →
            L.foldl (fun acc r0 => acc + A r' r0 * v r0 j') init = init + v r' j' := by
          intro L init hmem hnd
          induction L generalizing init with
          | nil => simp at hmem
          | cons r0 L ih =>
            simp only [List.foldl_cons, hA_id r0]
            rw [List.nodup_cons] at hnd
            by_cases hr : r0 = r'
            · subst hr; rw [if_pos rfl, one_mul]
              have hzero : ∀ (L' : List (Fin m)) (init' : R), r0 ∉ L' →
                  L'.foldl (fun acc x => acc + A r0 x * v x j') init' = init' := by
                intro L' init' hnot; induction L' generalizing init' with
                | nil => rfl
                | cons x L' ih' =>
                  simp only [List.foldl_cons, List.mem_cons, not_or, hA_id x] at hnot ⊢
                  rw [if_neg (Ne.symm hnot.1), zero_mul, add_zero]
                  exact ih' init' hnot.2
              exact hzero L _ hnd.1
            · rw [if_neg hr, zero_mul, add_zero]
              simp only [List.mem_cons] at hmem
              rcases hmem with rfl | hm'
              · exact absurd rfl hr
              · exact ih init hm' hnd.2
        rw [hsingle (List.finRange m) 0 (List.mem_finRange _) (List.nodup_finRange _), zero_add]
    · -- Non-restrictedness: a != 0 or 2 <= m => exists v, F^l v != 0
      intro hcond
      refine ⟨basis ⟨0, hm⟩ ⟨0, hl⟩, ?_⟩
      intro hzero
      rcases hcond with ha | hm2
      · have h0 := congrFun (congrFun hzero ⟨0, hm⟩) ⟨0, hl⟩
        rw [← hz0, ← hadd_eq, ← hmul_eq] at h0
        rw [hF_iter_l a (basis ⟨0, hm⟩ ⟨0, hl⟩) ⟨0, hm⟩ ⟨0, hl⟩] at h0
        simp only [basis, vmlZero, hz0, ite_true, and_self, mul_one, add_zero] at h0
        exact ha h0
      · have h1 := congrFun (congrFun hzero ⟨1, by omega⟩) ⟨0, hl⟩
        rw [← hz0, ← hadd_eq, ← hmul_eq] at h1
        rw [hF_iter_l a (basis ⟨0, hm⟩ ⟨0, hl⟩) ⟨1, by omega⟩ ⟨0, hl⟩] at h1
        have hne : (⟨1, by omega⟩ : Fin m) ≠ ⟨0, hm⟩ := by
          intro h; have := congrArg Fin.val h; dsimp at this; omega
        have hne0 : (1 : Nat) ≠ 0 := by omega
        simp only [basis, vmlZero, hz0, hne, hne0, false_and, ite_false, mul_zero, zero_add] at h1
        simp only [ite_true, and_self] at h1
        exact h1ne0 h1
  · -- m = 1: Hom = 0 whenever a1 != a2 or lam1^l != lam2^l
    intro lam1 lamInv1 a1 lam2 lamInv2 a2 _ _ hsep phi hphi v
    have htors : ∀ (c : R) (w : Vml R 1 l), vmlSmul mulR c w = vmlZero z 1 l → c = z ∨ w = vmlZero z 1 l := by
      intro c w hc
      by_cases hc0 : c = z
      · exact Or.inl hc0
      · right; funext r j
        have h := congrFun (congrFun hc r) j
        rcases hdom c (w r j) h with h1 | h2
        · exact absurd h1 hc0
        · exact h2
    rcases hsep with ha | hlam
    · have hcommF : ∀ w, phi (iterOp (vmlF (0 : R) (· + ·) (· * ·) a1 hl (m := 1)) l w) =
          iterOp (vmlF (0 : R) (· + ·) (· * ·) a2 hl (m := 1)) l (phi w) := by
        have hgen : ∀ k w, phi (iterOp (vmlF (0 : R) (· + ·) (· * ·) a1 hl (m := 1)) k w) =
            iterOp (vmlF (0 : R) (· + ·) (· * ·) a2 hl (m := 1)) k (phi w) := by
          intro k; induction k with
          | zero => intro w; rfl
          | succ k ih => intro w; simp only [iterOp]; rw [hphi.2.2.1, ih]
        exact hgen l
      have hZ1 : ∀ w, iterOp (vmlF (0 : R) (· + ·) (· * ·) a1 hl (m := 1)) l w = vmlSmul (· * ·) a1 w := by
        intro w; funext r j
        have h := hF_iter_l a1 w r j
        rw [hz0, hadd_eq, hmul_eq] at h
        rw [h]
        have hr0 : r.val = 0 := by omega
        simp [hr0, vmlSmul]
      have hZ2 : ∀ w, iterOp (vmlF (0 : R) (· + ·) (· * ·) a2 hl (m := 1)) l w = vmlSmul (· * ·) a2 w := by
        intro w; funext r j
        have h := hF_iter_l a2 w r j
        rw [hz0, hadd_eq, hmul_eq] at h
        rw [h]
        have hr0 : r.val = 0 := by omega
        simp [hr0, vmlSmul]
      have hD' : IsIntegralDomain R (0 : R) (1 : R) (· + ·) (- ·) (· * ·) := by
        rw [← hz0, ← ho1, ← hadd_eq, ← hneg_eq, ← hmul_eq]; exact hD
      have hmod1 : IsRModule R (1 : R) (· + ·) (· * ·) (Vml R 1 l) (vmlZero (0 : R) 1 l)
          (vmlAdd (· + ·)) (vmlNeg (- ·)) (vmlSmul (· * ·)) := by
        rw [← hz0, ← ho1, ← hadd_eq, ← hneg_eq, ← hmul_eq]; exact hvmlMod 1
      have htors' : ∀ (c : R) (w : Vml R 1 l),
          vmlSmul (· * ·) c w = vmlZero (0 : R) 1 l → c = (0 : R) ∨ w = vmlZero (0 : R) 1 l := by
        rw [← hz0, ← hmul_eq]; exact htors
      exact part2 R (Vml R 1 l) (Vml R 1 l) (0 : R) (1 : R) (· + ·) (- ·) (· * ·)
        (vmlZero (0 : R) 1 l) (vmlAdd (· + ·)) (vmlNeg (- ·)) (vmlSmul (· * ·))
        (vmlZero (0 : R) 1 l) (vmlAdd (· + ·)) (vmlNeg (- ·)) (vmlSmul (· * ·))
        (iterOp (vmlF (0 : R) (· + ·) (· * ·) a1 hl (m := 1)) l)
        (iterOp (vmlF (0 : R) (· + ·) (· * ·) a2 hl (m := 1)) l)
        phi a1 a2 hD' hmod1 hmod1 hphi.1 hcommF hZ1 hZ2 ha htors' v
    · have hcommK : ∀ w, phi (iterOp (vmlK (1 : R) (· * ·) qInv lam1 (m := 1) (l := l)) l w) =
          iterOp (vmlK (1 : R) (· * ·) qInv lam2 (m := 1) (l := l)) l (phi w) := by
        have hgen : ∀ k w, phi (iterOp (vmlK (1 : R) (· * ·) qInv lam1 (m := 1) (l := l)) k w) =
            iterOp (vmlK (1 : R) (· * ·) qInv lam2 (m := 1) (l := l)) k (phi w) := by
          intro k; induction k with
          | zero => intro w; rfl
          | succ k ih => intro w; simp only [iterOp]; rw [hphi.2.2.2.1, ih]
        exact hgen l
      have hlam' : lam1 ^ l ≠ lam2 ^ l := by
        rw [← rpow_eq_pow, ← rpow_eq_pow]; exact hlam
      have hD' : IsIntegralDomain R (0 : R) (1 : R) (· + ·) (- ·) (· * ·) := by
        rw [← hz0, ← ho1, ← hadd_eq, ← hneg_eq, ← hmul_eq]; exact hD
      have hmod1 : IsRModule R (1 : R) (· + ·) (· * ·) (Vml R 1 l) (vmlZero (0 : R) 1 l)
          (vmlAdd (· + ·)) (vmlNeg (- ·)) (vmlSmul (· * ·)) := by
        rw [← hz0, ← ho1, ← hadd_eq, ← hneg_eq, ← hmul_eq]; exact hvmlMod 1
      have htors' : ∀ (c : R) (w : Vml R 1 l),
          vmlSmul (· * ·) c w = vmlZero (0 : R) 1 l → c = (0 : R) ∨ w = vmlZero (0 : R) 1 l := by
        rw [← hz0, ← hmul_eq]; exact htors
      have hK1 : ∀ w, iterOp (vmlK (1 : R) (· * ·) qInv lam1 (m := 1) (l := l)) l w = vmlSmul (· * ·) (lam1 ^ l) w := by
        rw [← ho1, ← hmul_eq]; exact hK_iter_l lam1
      have hK2 : ∀ w, iterOp (vmlK (1 : R) (· * ·) qInv lam2 (m := 1) (l := l)) l w = vmlSmul (· * ·) (lam2 ^ l) w := by
        rw [← ho1, ← hmul_eq]; exact hK_iter_l lam2
      exact part2 R (Vml R 1 l) (Vml R 1 l) (0 : R) (1 : R) (· + ·) (- ·) (· * ·)
        (vmlZero (0 : R) 1 l) (vmlAdd (· + ·)) (vmlNeg (- ·)) (vmlSmul (· * ·))
        (vmlZero (0 : R) 1 l) (vmlAdd (· + ·)) (vmlNeg (- ·)) (vmlSmul (· * ·))
        (iterOp (vmlK (1 : R) (· * ·) qInv lam1 (m := 1) (l := l)) l)
        (iterOp (vmlK (1 : R) (· * ·) qInv lam2 (m := 1) (l := l)) l)
        phi (lam1 ^ l) (lam2 ^ l) hD' hmod1 hmod1 hphi.1 hcommK
        hK1 hK2 hlam' htors' v

end OMA.S_mo_307436

theorem OMA.solution : type_of% @OMA.S_mo_307436.main :=
  ⟨OMA.S_mo_307436.part1,
   OMA.S_mo_307436.part2,
   OMA.S_mo_307436.part3⟩
