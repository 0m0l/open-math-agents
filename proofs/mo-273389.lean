import OMAStatements.S_mo_273389
import Mathlib

namespace OMA.P_mo_273389

open OMA.S_mo_273389

private lemma qExt {a b : QuatC} (h1 : a.1 = b.1) (h2 : a.2.1 = b.2.1)
    (h3 : a.2.2.1 = b.2.2.1) (h4 : a.2.2.2 = b.2.2.2) : a = b :=
  Prod.ext h1 (Prod.ext h2 (Prod.ext h3 h4))

private lemma qMul_assoc (a b c : QuatC) : qMul (qMul a b) c = qMul a (qMul b c) := by
  apply qExt <;> simp only [qMul] <;> ring

private lemma qConj_conj (a : QuatC) : qConj (qConj a) = a := by
  apply qExt <;> simp only [qConj] <;> ring

private lemma qConj_mul (a b : QuatC) : qConj (qMul a b) = qMul (qConj b) (qConj a) := by
  apply qExt <;> simp only [qConj, qMul] <;> ring

private lemma qConj_add (a b : QuatC) : qConj (a + b) = qConj a + qConj b := by
  apply qExt <;> simp only [qConj, Prod.fst_add, Prod.snd_add] <;> ring

private lemma qConj_sub (a b : QuatC) : qConj (a - b) = qConj a - qConj b := by
  apply qExt <;> simp only [qConj, Prod.fst_sub, Prod.snd_sub] <;> ring

private lemma qConj_neg (a : QuatC) : qConj (-a) = -qConj a := by
  apply qExt <;> simp only [qConj, Prod.fst_neg, Prod.snd_neg] <;> ring

private lemma qConj_smul (c : ℂ) (a : QuatC) : qConj (c • a) = c • qConj a := by
  apply qExt <;> simp only [qConj, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring

private lemma qMul_add_left (a b c : QuatC) : qMul (a + b) c = qMul a c + qMul b c := by
  apply qExt <;> simp only [qMul, Prod.fst_add, Prod.snd_add] <;> ring

private lemma qMul_add_right (a b c : QuatC) : qMul a (b + c) = qMul a b + qMul a c := by
  apply qExt <;> simp only [qMul, Prod.fst_add, Prod.snd_add] <;> ring

private lemma qMul_sub_left (a b c : QuatC) : qMul (a - b) c = qMul a c - qMul b c := by
  apply qExt <;> simp only [qMul, Prod.fst_sub, Prod.snd_sub] <;> ring

private lemma qMul_sub_right (a b c : QuatC) : qMul a (b - c) = qMul a b - qMul a c := by
  apply qExt <;> simp only [qMul, Prod.fst_sub, Prod.snd_sub] <;> ring

private lemma qMul_neg_left (a b : QuatC) : qMul (-a) b = -qMul a b := by
  apply qExt <;> simp only [qMul, Prod.fst_neg, Prod.snd_neg] <;> ring

private lemma qMul_neg_right (a b : QuatC) : qMul a (-b) = -qMul a b := by
  apply qExt <;> simp only [qMul, Prod.fst_neg, Prod.snd_neg] <;> ring

private lemma qMul_smul_left (c : ℂ) (a b : QuatC) : qMul (c • a) b = c • qMul a b := by
  apply qExt <;> simp only [qMul, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring

private lemma qMul_smul_right (c : ℂ) (a b : QuatC) : qMul a (c • b) = c • qMul a b := by
  apply qExt <;> simp only [qMul, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring

private lemma qMul_zero_left (a : QuatC) : qMul 0 a = 0 := by
  apply qExt <;> simp [qMul]

private lemma qMul_zero_right (a : QuatC) : qMul a 0 = 0 := by
  apply qExt <;> simp [qMul]

private lemma qConj_zero : qConj 0 = 0 := by
  apply qExt <;> simp [qConj]

private lemma qNormSq_mul (a b : QuatC) : qNormSq (qMul a b) = qNormSq a * qNormSq b := by
  simp only [qNormSq, qMul]; ring

private lemma qNormSq_conj (a : QuatC) : qNormSq (qConj a) = qNormSq a := by
  simp only [qNormSq, qConj]; ring

private lemma qNormSq_neg (a : QuatC) : qNormSq (-a) = qNormSq a := by
  simp only [qNormSq, Prod.fst_neg, Prod.snd_neg]; ring

private lemma qMul_conj_left_self (a : QuatC) : qMul (qConj a) a = (qNormSq a, 0, 0, 0) := by
  apply qExt <;> simp only [qMul, qConj, qNormSq] <;> ring

private lemma qMul_conj_right_self (a : QuatC) : qMul a (qConj a) = (qNormSq a, 0, 0, 0) := by
  apply qExt <;> simp only [qMul, qConj, qNormSq] <;> ring

private lemma qMul_scalar_left (c : ℂ) (a : QuatC) : qMul (c, 0, 0, 0) a = c • a := by
  apply qExt <;> simp only [qMul, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring

private lemma qMul_scalar_right (a : QuatC) (c : ℂ) : qMul a (c, 0, 0, 0) = c • a := by
  apply qExt <;> simp only [qMul, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring

private lemma qAdd_conj (a : QuatC) : a + qConj a = (2 * a.1, 0, 0, 0) := by
  apply qExt <;> simp only [qConj, Prod.fst_add, Prod.snd_add] <;> ring

private lemma qRe_mul_comm (a b : QuatC) : (qMul a b).1 = (qMul b a).1 := by
  simp only [qMul]; ring

private lemma qRe_conj (a : QuatC) : (qConj a).1 = a.1 := rfl

private lemma qDot_comm (a b : QuatC) : qDot a b = qDot b a := by
  simp only [qDot]; ring

private lemma qDot_self (a : QuatC) : qDot a a = qNormSq a := by
  simp only [qDot, qNormSq]; ring

private lemma qDot_conj_conj (a b : QuatC) : qDot (qConj a) (qConj b) = qDot a b := by
  simp only [qDot, qConj]; ring

private lemma qDot_mul_left (a b c : QuatC) : qDot (qMul a b) c = qDot b (qMul (qConj a) c) := by
  simp only [qDot, qMul, qConj]; ring

private lemma qDot_mul_right (a b c : QuatC) : qDot (qMul a b) c = qDot a (qMul c (qConj b)) := by
  simp only [qDot, qMul, qConj]; ring

private lemma qDot_add_left (a b c : QuatC) : qDot (a + b) c = qDot a c + qDot b c := by
  simp only [qDot, Prod.fst_add, Prod.snd_add]; ring

private lemma qDot_add_right (a b c : QuatC) : qDot a (b + c) = qDot a b + qDot a c := by
  simp only [qDot, Prod.fst_add, Prod.snd_add]; ring

private lemma qDot_sub_left (a b c : QuatC) : qDot (a - b) c = qDot a c - qDot b c := by
  simp only [qDot, Prod.fst_sub, Prod.snd_sub]; ring

private lemma qDot_neg_left (a b : QuatC) : qDot (-a) b = -qDot a b := by
  simp only [qDot, Prod.fst_neg, Prod.snd_neg]; ring

private lemma qDot_neg_right (a b : QuatC) : qDot a (-b) = -qDot a b := by
  simp only [qDot, Prod.fst_neg, Prod.snd_neg]; ring

private lemma qDot_smul_left (c : ℂ) (a b : QuatC) : qDot (c • a) b = c * qDot a b := by
  simp only [qDot, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

private lemma qDot_smul_right (c : ℂ) (a b : QuatC) : qDot a (c • b) = c * qDot a b := by
  simp only [qDot, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

private lemma octCStar_star (x : OctC) : octCStar (octCStar x) = x := by
  exact Prod.ext (qConj_conj x.1) (neg_neg x.2)

private lemma octCStar_mul (x y : OctC) :
    octCStar (octCMul x y) = octCMul (octCStar y) (octCStar x) := by
  refine Prod.ext ?_ ?_
  · simp only [octCStar, octCMul, qConj_sub, qConj_mul, qConj_conj, qConj_neg, qMul_neg_left, qMul_neg_right, neg_neg]
  · simp only [octCStar, octCMul, qConj_conj, qMul_neg_left, qMul_neg_right]; abel

private lemma octCStar_add (x y : OctC) : octCStar (x + y) = octCStar x + octCStar y :=
  Prod.ext (qConj_add x.1 y.1) (by simp only [octCStar, Prod.snd_add]; abel)

private lemma octCStar_sub (x y : OctC) : octCStar (x - y) = octCStar x - octCStar y :=
  Prod.ext (qConj_sub x.1 y.1) (by simp only [octCStar, Prod.snd_sub]; abel)

private lemma octCStar_neg (x : OctC) : octCStar (-x) = -octCStar x :=
  Prod.ext (qConj_neg x.1) (by simp only [octCStar, Prod.snd_neg])

private lemma octCStar_smul (c : ℂ) (x : OctC) : octCStar (c • x) = c • octCStar x :=
  Prod.ext (qConj_smul c x.1) (by simp only [octCStar, Prod.smul_snd, smul_neg])

private lemma octCMul_add_left (x y z : OctC) :
    octCMul (x + y) z = octCMul x z + octCMul y z := by
  refine Prod.ext ?_ ?_
  · simp only [octCMul, Prod.fst_add, Prod.snd_add, qMul_add_left, qMul_add_right]; abel
  · simp only [octCMul, Prod.fst_add, Prod.snd_add, qMul_add_left, qMul_add_right]; abel

private lemma octCMul_add_right (x y z : OctC) :
    octCMul x (y + z) = octCMul x y + octCMul x z := by
  refine Prod.ext ?_ ?_
  · simp only [octCMul, Prod.fst_add, Prod.snd_add, qConj_add, qMul_add_left, qMul_add_right]; abel
  · simp only [octCMul, Prod.fst_add, Prod.snd_add, qConj_add, qMul_add_left, qMul_add_right]; abel

private lemma octCMul_sub_left (x y z : OctC) :
    octCMul (x - y) z = octCMul x z - octCMul y z := by
  refine Prod.ext ?_ ?_
  · simp only [octCMul, Prod.fst_sub, Prod.snd_sub, qMul_sub_left, qMul_sub_right]; abel
  · simp only [octCMul, Prod.fst_sub, Prod.snd_sub, qMul_sub_left, qMul_sub_right]; abel

private lemma octCMul_sub_right (x y z : OctC) :
    octCMul x (y - z) = octCMul x y - octCMul x z := by
  refine Prod.ext ?_ ?_
  · simp only [octCMul, Prod.fst_sub, Prod.snd_sub, qConj_sub, qMul_sub_left, qMul_sub_right]; abel
  · simp only [octCMul, Prod.fst_sub, Prod.snd_sub, qConj_sub, qMul_sub_left, qMul_sub_right]; abel

private lemma octCMul_smul_left (c : ℂ) (x y : OctC) :
    octCMul (c • x) y = c • octCMul x y := by
  refine Prod.ext ?_ ?_
  · simp only [octCMul, Prod.smul_fst, Prod.smul_snd, qMul_smul_left, qMul_smul_right, smul_sub]
  · simp only [octCMul, Prod.smul_fst, Prod.smul_snd, qMul_smul_left, qMul_smul_right, smul_add]

private lemma octCMul_smul_right (c : ℂ) (x y : OctC) :
    octCMul x (c • y) = c • octCMul x y := by
  refine Prod.ext ?_ ?_
  · simp only [octCMul, Prod.smul_fst, Prod.smul_snd, qConj_smul, qMul_smul_left, qMul_smul_right, smul_sub]
  · simp only [octCMul, Prod.smul_fst, Prod.smul_snd, qConj_smul, qMul_smul_left, qMul_smul_right, smul_add]

private lemma octCMul_neg_left (x y : OctC) : octCMul (-x) y = -octCMul x y := by
  simpa using octCMul_smul_left (-1) x y

private lemma octCMul_neg_right (x y : OctC) : octCMul x (-y) = -octCMul x y := by
  simpa using octCMul_smul_right (-1) x y

private lemma octCMul_zero_left (y : OctC) : octCMul 0 y = 0 := by
  simpa using octCMul_smul_left 0 0 y

private lemma octCMul_zero_right (x : OctC) : octCMul x 0 = 0 := by
  simpa using octCMul_smul_right 0 x 0

private lemma octCStar_zero : octCStar 0 = 0 := Prod.ext qConj_zero neg_zero

private lemma octCNormSq_star (x : OctC) : octCNormSq (octCStar x) = octCNormSq x := by
  simp only [octCNormSq, octCStar, qNormSq_conj, qNormSq_neg]

private lemma octCNormSq_neg (x : OctC) : octCNormSq (-x) = octCNormSq x := by
  simp only [octCNormSq, Prod.fst_neg, Prod.snd_neg, qNormSq_neg]

private lemma octCNormSq_smul (c : ℂ) (x : OctC) :
    octCNormSq (c • x) = c ^ 2 * octCNormSq x := by
  simp only [octCNormSq, qNormSq, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

private lemma octCDot_comm (x y : OctC) : octCDot x y = octCDot y x := by
  simp only [octCDot, qDot_comm]

private lemma octCDot_self (x : OctC) : octCDot x x = octCNormSq x := by
  simp only [octCDot, octCNormSq, qDot_self]

private lemma octCDot_star_star (x y : OctC) :
    octCDot (octCStar x) (octCStar y) = octCDot x y := by
  simp only [octCDot, octCStar, qDot_conj_conj, qDot_neg_left, qDot_neg_right, neg_neg]

private lemma octCDot_star_symm (x y : OctC) :
    octCDot (octCStar x) y = octCDot x (octCStar y) := by
  rw [← octCDot_star_star (octCStar x) y, octCStar_star]

private lemma octCDot_add_left (x y z : OctC) :
    octCDot (x + y) z = octCDot x z + octCDot y z := by
  simp only [octCDot, Prod.fst_add, Prod.snd_add, qDot_add_left]; ring

private lemma octCDot_add_right (x y z : OctC) :
    octCDot x (y + z) = octCDot x y + octCDot x z := by
  simp only [octCDot, Prod.fst_add, Prod.snd_add, qDot_add_right]; ring

private lemma octCDot_sub_left (x y z : OctC) :
    octCDot (x - y) z = octCDot x z - octCDot y z := by
  simp only [octCDot, Prod.fst_sub, Prod.snd_sub, qDot_sub_left]; ring

private lemma octCDot_neg_left (x y : OctC) : octCDot (-x) y = -octCDot x y := by
  simp only [octCDot, Prod.fst_neg, Prod.snd_neg, qDot_neg_left]; ring

private lemma octCDot_neg_right (x y : OctC) : octCDot x (-y) = -octCDot x y := by
  simp only [octCDot, Prod.fst_neg, Prod.snd_neg, qDot_neg_right]; ring

private lemma octCDot_smul_left (c : ℂ) (x y : OctC) :
    octCDot (c • x) y = c * octCDot x y := by
  simp only [octCDot, Prod.smul_fst, Prod.smul_snd, qDot_smul_left]; ring

private lemma octCDot_smul_right (c : ℂ) (x y : OctC) :
    octCDot x (c • y) = c * octCDot x y := by
  simp only [octCDot, Prod.smul_fst, Prod.smul_snd, qDot_smul_right]; ring

private lemma octCDot_zero_left (y : OctC) : octCDot 0 y = 0 := by
  simp [octCDot, qDot]

private lemma octCDot_zero_right (x : OctC) : octCDot x 0 = 0 := by
  simp [octCDot, qDot]

private lemma octCNormSq_mul (x y : OctC) :
    octCNormSq (octCMul x y) = octCNormSq x * octCNormSq y := by
  rcases x with ⟨a, b⟩; rcases y with ⟨c, d⟩
  have h1 : qNormSq (qMul a c - qMul (qConj d) b) =
      qNormSq a * qNormSq c + qNormSq d * qNormSq b -
        2 * qDot (qMul a c) (qMul (qConj d) b) := by
    have hx := qNormSq_mul a c
    have hy := qNormSq_mul (qConj d) b
    rw [qNormSq_conj] at hy
    calc qNormSq (qMul a c - qMul (qConj d) b)
        = qNormSq (qMul a c) + qNormSq (qMul (qConj d) b) -
            2 * qDot (qMul a c) (qMul (qConj d) b) := by
          simp only [qNormSq, qDot, Prod.fst_sub, Prod.snd_sub]; ring
      _ = _ := by rw [hx, hy]
  have h2 : qNormSq (qMul d a + qMul b (qConj c)) =
      qNormSq d * qNormSq a + qNormSq b * qNormSq c +
        2 * qDot (qMul d a) (qMul b (qConj c)) := by
    have hx := qNormSq_mul d a
    have hy := qNormSq_mul b (qConj c)
    rw [qNormSq_conj] at hy
    calc qNormSq (qMul d a + qMul b (qConj c))
        = qNormSq (qMul d a) + qNormSq (qMul b (qConj c)) +
            2 * qDot (qMul d a) (qMul b (qConj c)) := by
          simp only [qNormSq, qDot, Prod.fst_add, Prod.snd_add]; ring
      _ = _ := by rw [hx, hy]
  have hcross : qDot (qMul a c) (qMul (qConj d) b) = qDot (qMul d a) (qMul b (qConj c)) := by
    simp only [qDot, qMul, qConj]; ring
  simp only [octCNormSq, octCMul, h1, h2, hcross]; ring

private lemma octCDot_mul_left (x y z : OctC) :
    octCDot (octCMul x y) z = octCDot y (octCMul (octCStar x) z) := by
  rcases x with ⟨a, b⟩; rcases y with ⟨c, d⟩; rcases z with ⟨e, f⟩
  simp only [octCDot, octCMul, octCStar, qDot, qMul, qConj,
    Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg]; ring

private lemma octCDot_mul_right (x y z : OctC) :
    octCDot (octCMul x y) z = octCDot x (octCMul z (octCStar y)) := by
  rw [← octCDot_star_star (octCMul x y) z, octCStar_mul, octCDot_mul_left, octCStar_star,
      octCDot_star_symm, octCStar_mul, octCStar_star]

private lemma octCDot_cyclic (x y z : OctC) :
    octCDot x (octCMul (octCStar z) (octCStar y)) =
      octCDot y (octCMul (octCStar x) (octCStar z)) := by
  rw [octCDot_comm, octCDot_mul_left, octCStar_star, octCDot_star_symm, octCStar_mul]

private lemma octC_alt_left (x y : OctC) :
    octCMul (octCMul x x) y = octCMul x (octCMul x y) := by
  rcases x with ⟨a, b⟩; rcases y with ⟨c, d⟩
  refine Prod.ext ?_ ?_ <;>
    (apply qExt <;> simp only [octCMul, qMul, qConj, Prod.fst_add, Prod.snd_add,
      Prod.fst_sub, Prod.snd_sub] <;> ring)

private lemma octC_alt_right (x y : OctC) :
    octCMul (octCMul y x) x = octCMul y (octCMul x x) := by
  have h := octC_alt_left (octCStar x) (octCStar y)
  have h' := congrArg octCStar h
  simpa only [octCStar_mul, octCStar_star] using h'.symm

private lemma octC_star_mul_cancel_left (x y : OctC) :
    octCMul (octCStar x) (octCMul x y) = octCNormSq x • y := by
  have h2 : octCStar x = (2 * x.1.1) • ((1, 0, 0, 0), 0) - x := by
    refine Prod.ext ?_ ?_
    · apply qExt <;> simp only [octCStar, qConj, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst,
        Prod.smul_snd, smul_eq_mul] <;> ring
    · simp only [octCStar, Prod.snd_sub, Prod.smul_snd, smul_zero, zero_sub]
  have hone : ∀ u : OctC, octCMul ((1, 0, 0, 0), 0) u = u := by
    intro u; refine Prod.ext ?_ ?_
    · simp only [octCMul, qMul_scalar_left, qMul_zero_right, sub_zero, one_smul]
    · simp only [octCMul, qConj, neg_zero, qMul_scalar_right, qMul_zero_left, add_zero, one_smul]
  have hsq : octCMul (octCStar x) x = octCNormSq x • ((1, 0, 0, 0), 0) := by
    rcases x with ⟨a, b⟩
    refine Prod.ext ?_ ?_
    · simp only [octCMul, octCStar, qMul_neg_left, qMul_neg_right, neg_neg, sub_neg_eq_add,
        qMul_conj_left_self, qMul_conj_right_self, octCNormSq]
      apply qExt <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul] <;> ring
    · simp only [octCMul, octCStar, qMul_neg_left, qMul_neg_right, qConj_conj, add_neg_cancel]
      simp
  have hsub : octCMul (octCMul (octCStar x) x) y = octCMul (octCStar x) (octCMul x y) := by
    calc octCMul (octCMul (octCStar x) x) y
        = (2 * x.1.1) • octCMul x y - octCMul (octCMul x x) y := by
          rw [h2, octCMul_sub_left, octCMul_smul_left, hone, octCMul_sub_left, octCMul_smul_left]
      _ = (2 * x.1.1) • octCMul x y - octCMul x (octCMul x y) := by rw [octC_alt_left]
      _ = octCMul (octCStar x) (octCMul x y) := by
          rw [h2, octCMul_sub_left, octCMul_smul_left, hone]
  rw [← hsub, hsq, octCMul_smul_left, hone]

private lemma octC_star_mul_cancel_right (x y : OctC) :
    octCMul (octCMul y x) (octCStar x) = octCNormSq x • y := by
  have h := congrArg octCStar (octC_star_mul_cancel_left (octCStar x) (octCStar y))
  simpa only [octCStar_mul, octCStar_star, octCStar_smul, octCNormSq_star] using h

private lemma octC_mul_add_conj (x y : OctC) :
    octCMul x y + octCMul (octCStar y) (octCStar x) =
      (2 * octCDot x (octCStar y)) • ((1, 0, 0, 0), 0) := by
  rcases x with ⟨a, b⟩; rcases y with ⟨c, d⟩
  refine Prod.ext ?_ ?_
  · apply qExt <;> simp only [octCMul, octCStar, octCDot, qMul, qConj, qDot,
      Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, Prod.fst_neg, Prod.snd_neg,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
  · apply qExt <;> simp only [octCMul, octCStar, octCDot, qMul, qConj, qDot,
      Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, Prod.fst_neg, Prod.snd_neg,
      Prod.smul_fst, Prod.smul_snd, Prod.fst_zero, Prod.snd_zero, smul_eq_mul] <;> ring

private lemma octC_flex (x y : OctC) :
    octCMul (octCMul x y) x = octCMul x (octCMul y x) := by
  have hone_l : ∀ u : OctC, octCMul ((1, 0, 0, 0), 0) u = u := by
    intro u; refine Prod.ext ?_ ?_
    · simp only [octCMul, qMul_scalar_left, qMul_zero_right, sub_zero, one_smul]
    · simp only [octCMul, qConj, neg_zero, qMul_scalar_right, qMul_zero_left, add_zero, one_smul]
  have hone_r : ∀ u : OctC, octCMul u ((1, 0, 0, 0), 0) = u := by
    intro u; refine Prod.ext ?_ ?_
    · simp only [octCMul, qMul_scalar_right, qConj_zero, qMul_zero_left, sub_zero, one_smul]
    · simp only [octCMul, qConj, neg_zero, qMul_zero_left, zero_add, qMul_scalar_right, one_smul]
  have h := octC_star_mul_cancel_left x (octCMul y x)
  have h' := congrArg (fun u => octCMul (octCMul x y) x + u) (by rfl : octCMul (octCStar x) (octCMul y x) = octCMul (octCStar x) (octCMul y x))
  have hm := congrArg (fun u => octCMul u x) (octC_mul_add_conj x y)
  simp only [octCMul_add_left, octCMul_smul_left, hone_l] at hm
  have hsum := octC_mul_add_conj (octCStar y) x
  have h0 : octCMul (octCMul x y) x - octCMul x (octCMul y x) = 0 := by
    have ha : octCMul (octCMul x y) x + octCMul (octCMul (octCStar y) (octCStar x)) x =
        (2 * octCDot x (octCStar y)) • x := hm
    have hb : octCMul (octCMul (octCStar y) (octCStar x)) x =
        octCNormSq x • octCStar y := by
      have := octC_star_mul_cancel_right (octCStar x) (octCStar y)
      simpa only [octCStar_star, octCNormSq_star] using this
    rw [hb] at ha
    have hc : octCMul x (octCMul y x) + octCMul x (octCMul (octCStar x) (octCStar y)) =
        (2 * octCDot y (octCStar x)) • x := by
      have := congrArg (fun u => octCMul x u) (octC_mul_add_conj y x)
      simpa only [octCMul_add_right, octCMul_smul_right, hone_r] using this
    have hd : octCMul x (octCMul (octCStar x) (octCStar y)) = octCNormSq x • octCStar y := by
      have := octC_star_mul_cancel_left (octCStar x) (octCStar y)
      simpa only [octCStar_star, octCNormSq_star] using this
    rw [hd] at hc
    have heq : octCDot x (octCStar y) = octCDot y (octCStar x) := by
      rw [octCDot_comm, octCDot_star_symm]
    rw [heq] at ha
    have : octCMul (octCMul x y) x = octCMul x (octCMul y x) :=
      add_right_cancel (ha.trans hc.symm)
    rw [this, sub_self]
  exact sub_eq_zero.mp h0

private lemma q_scalar_comm (p : QuatC) (u : QuatC) :
    qMul (p + qConj p) u = qMul u (p + qConj p) := by
  rw [qAdd_conj, qMul_scalar_left, qMul_scalar_right]

private lemma octC_moufang_mid_core (x y z : OctC) :
    octCMul (octCMul x y) (octCMul z x) = octCMul x (octCMul (octCMul y z) x) := by
  rcases x with ⟨a, b⟩; rcases y with ⟨c, d⟩; rcases z with ⟨e, f⟩
  have hcyc : ∀ p q r : QuatC, (qMul (qMul p q) r).1 = (qMul (qMul r p) q).1 := by
    intro p q r; simp only [qMul]; ring
  have hre_s : ∀ p q r : QuatC, (qMul p (qMul q r)).1 = (qMul r (qMul p q)).1 := by
    intro p q r; simp only [qMul]; ring
  have hre_c : ∀ p : QuatC, (qConj p).1 = p.1 := fun _ => rfl
  have hre_eq : ∀ u v : QuatC, u.1 = v.1 → u + qConj u = v + qConj v := by
    intro u v h; rw [qAdd_conj, qAdd_conj, h]
  refine Prod.ext ?_ ?_
  · have h1 := hre_eq (qMul (qConj d) (qMul b e)) (qMul e (qMul (qConj d) b))
      (by simp only [qMul, qConj]; ring)
    have h2 := hre_eq (qMul (qConj b) (qMul f c)) (qMul c (qMul (qConj b) f))
      (by simp only [qMul, qConj]; ring)
    have h1' : qMul (qMul (qConj d) (qMul b e) + qConj (qMul (qConj d) (qMul b e))) a =
        qMul a (qMul e (qMul (qConj d) b) + qConj (qMul e (qMul (qConj d) b))) := by
      rw [h1, q_scalar_comm]
    have h2' : qMul a (qMul (qConj b) (qMul f c) + qConj (qMul (qConj b) (qMul f c))) =
        qMul a (qMul c (qMul (qConj b) f) + qConj (qMul c (qMul (qConj b) f))) := by
      rw [h2]
    have hbb : qMul (qMul (qConj d) (qMul b (qConj b))) f =
        qMul (qConj d) (qMul f (qMul (qConj b) b)) := by
      rw [qMul_conj_right_self, qMul_conj_left_self, qMul_scalar_right, qMul_scalar_right,
          qMul_smul_right, qMul_smul_left]
    have hbb2 : qMul (qMul (qConj e) (qMul (qConj b) b)) (qConj c) =
        qMul (qConj e) (qMul (qConj c) (qMul (qConj b) b)) := by
      rw [qMul_conj_left_self, qMul_scalar_right, qMul_scalar_right,
          qMul_smul_right, qMul_smul_left]
    have hdiff :
        qMul (qMul a c - qMul (qConj d) b) (qMul e a - qMul (qConj b) f) -
          qMul (qConj (qMul b e + qMul f (qConj a))) (qMul d a + qMul b (qConj c)) -
        (qMul a (qMul (qMul c e - qMul (qConj f) d) a - qMul (qConj b) (qMul f c + qMul d (qConj e))) -
          qMul (qConj (qMul b (qMul c e - qMul (qConj f) d) + qMul (qMul f c + qMul d (qConj e)) (qConj a))) b) = 0 := by
      have key1 : qMul (qMul (qConj d) (qMul b e)) a + qMul (qMul (qConj e) (qMul (qConj b) d)) a =
          qMul a (qMul (qMul e (qConj d)) b) + qMul a (qMul (qConj b) (qMul d (qConj e))) := by
        simpa only [qMul_add_left, qMul_add_right, qConj_mul, qConj_conj, qMul_assoc] using h1'
      have key2 : qMul a (qMul (qConj b) (qMul f c)) + qMul a (qMul (qConj c) (qMul (qConj f) b)) =
          qMul a (qMul c (qMul (qConj b) f)) + qMul a (qMul (qConj f) (qMul b (qConj c))) := by
        simpa only [qMul_add_right, qConj_mul, qConj_conj, qMul_assoc] using h2'
      simp only [qMul_sub_left, qMul_sub_right, qMul_add_left, qMul_add_right,
        qConj_add, qConj_sub, qConj_mul, qConj_conj, qMul_assoc] at key1 key2 hbb hbb2 ⊢
      have h1a : qMul (qConj d) (qMul b (qMul e a)) + qMul (qConj e) (qMul (qConj b) (qMul d a)) =
          qMul a (qMul e (qMul (qConj d) b)) + qMul a (qMul (qConj b) (qMul d (qConj e))) := key1
      have h2a : qMul a (qMul (qConj b) (qMul f c)) + qMul a (qMul (qConj c) (qMul (qConj f) b)) =
          qMul a (qMul c (qMul (qConj b) f)) + qMul a (qMul (qConj f) (qMul b (qConj c))) := key2
      have h2b : qMul a (qMul c (qMul (qConj b) f)) + qMul a (qMul (qConj f) (qMul b (qConj c))) =
          qMul a (qMul (qConj b) (qMul f c)) + qMul a (qMul (qConj c) (qMul (qConj f) b)) := h2a.symm
      calc _ = -(qMul (qConj d) (qMul b (qMul e a)) + qMul (qConj e) (qMul (qConj b) (qMul d a))) +
                (qMul a (qMul e (qMul (qConj d) b)) + qMul a (qMul (qConj b) (qMul d (qConj e)))) +
                (-(qMul a (qMul c (qMul (qConj b) f)) + qMul a (qMul (qConj f) (qMul b (qConj c)))) +
                (qMul a (qMul (qConj b) (qMul f c)) + qMul a (qMul (qConj c) (qMul (qConj f) b)))) +
                (qMul (qConj d) (qMul b (qMul (qConj b) f)) - qMul (qConj d) (qMul f (qMul (qConj b) b))) +
                (-(qMul (qConj e) (qMul (qConj b) (qMul b (qConj c)))) + qMul (qConj e) (qMul (qConj c) (qMul (qConj b) b))) := by
              abel
        _ = 0 := by rw [h1a, h2b, hbb, hbb2]; abel
    simpa only [octCMul] using sub_eq_zero.mp hdiff
  · have h3 := hre_eq (qMul e (qMul a c)) (qMul c (qMul e a))
      (by simp only [qMul]; ring)
    have h4 := hre_eq (qMul f (qMul (qConj a) (qConj d))) (qMul (qConj f) (qMul d a))
      (by simp only [qMul, qConj]; ring)
    have h3' : qMul b (qMul e (qMul a c) + qConj (qMul e (qMul a c))) =
        qMul b (qMul c (qMul e a) + qConj (qMul c (qMul e a))) := by rw [h3]
    have h4' : qMul (qMul f (qMul (qConj a) (qConj d)) + qConj (qMul f (qMul (qConj a) (qConj d)))) b =
        qMul b (qMul (qConj f) (qMul d a) + qConj (qMul (qConj f) (qMul d a))) := by
      rw [h4, q_scalar_comm]
    have haa1 : qMul (qMul f (qMul (qConj a) a)) c = qMul (qMul f c) (qMul (qConj a) a) := by
      rw [qMul_conj_left_self, qMul_scalar_right, qMul_scalar_right, qMul_smul_left]
    have haa2 : qMul (qMul d (qMul a (qConj a))) (qConj e) =
        qMul (qMul d (qConj e)) (qMul (qConj a) a) := by
      rw [qMul_conj_right_self, qMul_conj_left_self, qMul_scalar_right, qMul_scalar_right,
          qMul_smul_left]
    have hdiff :
        qMul (qMul b e + qMul f (qConj a)) (qMul a c - qMul (qConj d) b) +
          qMul (qMul d a + qMul b (qConj c)) (qConj (qMul e a - qMul (qConj b) f)) -
        (qMul (qMul b (qMul c e - qMul (qConj f) d) + qMul (qMul f c + qMul d (qConj e)) (qConj a)) a +
          qMul b (qConj (qMul (qMul c e - qMul (qConj f) d) a - qMul (qConj b) (qMul f c + qMul d (qConj e))))) = 0 := by
      simp only [qMul_add_right, qMul_add_left, qConj_mul, qConj_conj, qMul_assoc] at h3' h4' haa1 haa2 ⊢
      simp only [qMul_sub_left, qMul_sub_right, qMul_add_left, qMul_add_right,
        qConj_add, qConj_sub, qConj_mul, qConj_conj, qMul_assoc]
      calc _ = (qMul b (qMul e (qMul a c)) + qMul b (qMul (qConj c) (qMul (qConj a) (qConj e)))) -
                (qMul b (qMul c (qMul e a)) + qMul b (qMul (qConj a) (qMul (qConj e) (qConj c)))) +
                (-(qMul f (qMul (qConj a) (qMul (qConj d) b)) + qMul d (qMul a (qMul (qConj f) b))) +
                (qMul b (qMul (qConj f) (qMul d a)) + qMul b (qMul (qConj a) (qMul (qConj d) f)))) +
                (qMul f (qMul (qConj a) (qMul a c)) - qMul f (qMul c (qMul (qConj a) a))) +
                (qMul d (qMul a (qMul (qConj a) (qConj e))) - qMul d (qMul (qConj e) (qMul (qConj a) a))) := by
              abel
        _ = 0 := by rw [h3', h4', haa1, haa2]; abel
    simpa only [octCMul] using sub_eq_zero.mp hdiff

private lemma octC_moufang_mid (x y z : OctC) :
    octCMul (octCMul x y) (octCMul z x) =
      (2 * octCDot x (octCMul (octCStar z) (octCStar y))) • x -
        octCNormSq x • octCMul (octCStar z) (octCStar y) := by
  rw [octC_moufang_mid_core]
  have h := congrArg (fun u => octCMul u x) (octC_mul_add_conj x (octCMul y z))
  have hone : octCMul ((1, 0, 0, 0), 0) x = x := by
    refine Prod.ext ?_ ?_
    · simp only [octCMul, qMul_scalar_left, qMul_zero_right, sub_zero, one_smul]
    · simp only [octCMul, qConj, neg_zero, qMul_scalar_right, qMul_zero_left, add_zero, one_smul]
  simp only [octCMul_add_left, octCMul_smul_left, hone, octCStar_mul] at h
  have h2 : octCMul (octCMul (octCMul (octCStar z) (octCStar y)) (octCStar x)) x =
      octCNormSq x • octCMul (octCStar z) (octCStar y) := by
    have := octC_star_mul_cancel_right (octCStar x) (octCMul (octCStar z) (octCStar y))
    simpa only [octCStar_star, octCNormSq_star] using this
  rw [h2, octC_flex] at h
  exact eq_sub_of_add_eq h

private lemma jTraceMul_comm (A B : J3OC) : jTraceMul A B = jTraceMul B A := by
  simp only [jTraceMul, octCDot_comm]; ring

private lemma jTraceMul_add_left (A B C : J3OC) :
    jTraceMul (A + B) C = jTraceMul A C + jTraceMul B C := by
  simp only [jTraceMul, Prod.fst_add, Prod.snd_add, octCDot_add_left]; ring

private lemma jTraceMul_add_right (A B C : J3OC) :
    jTraceMul A (B + C) = jTraceMul A B + jTraceMul A C := by
  rw [jTraceMul_comm, jTraceMul_add_left, jTraceMul_comm B A, jTraceMul_comm C A]

private lemma jTraceMul_sub_left (A B C : J3OC) :
    jTraceMul (A - B) C = jTraceMul A C - jTraceMul B C := by
  simp only [jTraceMul, Prod.fst_sub, Prod.snd_sub, octCDot_sub_left]; ring

private lemma jTraceMul_sub_right (A B C : J3OC) :
    jTraceMul A (B - C) = jTraceMul A B - jTraceMul A C := by
  rw [jTraceMul_comm, jTraceMul_sub_left, jTraceMul_comm B A, jTraceMul_comm C A]

private lemma jTraceMul_smul_left (c : ℂ) (A B : J3OC) :
    jTraceMul (c • A) B = c * jTraceMul A B := by
  simp only [jTraceMul, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, octCDot_smul_left]; ring

private lemma jTraceMul_smul_right (c : ℂ) (A B : J3OC) :
    jTraceMul A (c • B) = c * jTraceMul A B := by
  rw [jTraceMul_comm, jTraceMul_smul_left, jTraceMul_comm]

private lemma jTraceMul_zero_left (B : J3OC) : jTraceMul 0 B = 0 := by
  simp [jTraceMul, octCDot_zero_left]

private lemma jTraceMul_zero_right (A : J3OC) : jTraceMul A 0 = 0 := by
  simp [jTraceMul, octCDot_zero_right]

private lemma jDet_smul (t : ℂ) (A : J3OC) : jDet (t • A) = t ^ 3 * jDet A := by
  rcases A with ⟨⟨r1, r2, r3⟩, ⟨x1, x2, x3⟩⟩
  simp only [jDet, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, octCNormSq_smul,
    octCStar_smul, octCMul_smul_left, octCMul_smul_right, octCDot_smul_left, octCDot_smul_right]
  ring

private lemma jSharp_smul (t : ℂ) (A : J3OC) : jSharp (t • A) = t ^ 2 • jSharp A := by
  rcases A with ⟨⟨r1, r2, r3⟩, ⟨x1, x2, x3⟩⟩
  refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ ?_)) (Prod.ext ?_ (Prod.ext ?_ ?_)) <;>
    simp only [jSharp, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, octCNormSq_smul,
      octCStar_smul, octCMul_smul_left, octCMul_smul_right, smul_sub, smul_smul]
  · ring
  · ring
  · ring
  · rw [pow_two]; module
  · rw [pow_two]; module
  · rw [pow_two]; module

private lemma jSharp_zero : jSharp 0 = 0 := by
  simpa using jSharp_smul 0 0

private lemma jDet_zero : jDet 0 = 0 := by
  simpa using jDet_smul 0 0

private lemma jCross_zero_left (B : J3OC) : jCross 0 B = 0 := by
  simp [jCross, jSharp_zero]

private lemma jCross_zero_right (A : J3OC) : jCross A 0 = 0 := by
  simp [jCross, jSharp_zero]

private lemma jCross_smul_left (t : ℂ) (A B : J3OC) :
    jCross (t • A) B = t • jCross A B := by
  rcases A with ⟨⟨r1, r2, r3⟩, ⟨x1, x2, x3⟩⟩
  rcases B with ⟨⟨s1, s2, s3⟩, ⟨y1, y2, y3⟩⟩
  have hnorm_add : ∀ x y : OctC,
      octCNormSq (x + y) = octCNormSq x + 2 * octCDot x y + octCNormSq y := by
    intro x y; simp only [octCNormSq, qNormSq, octCDot, qDot, Prod.fst_add, Prod.snd_add]; ring
  refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ ?_)) (Prod.ext ?_ (Prod.ext ?_ ?_))
  · simp only [jCross, jSharp, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul, hnorm_add, octCDot_smul_left, octCNormSq_smul]; ring
  · simp only [jCross, jSharp, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul, hnorm_add, octCDot_smul_left, octCNormSq_smul]; ring
  · simp only [jCross, jSharp, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul, hnorm_add, octCDot_smul_left, octCNormSq_smul]; ring
  · simp only [jCross, jSharp, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul, octCStar_add, octCStar_smul,
      octCMul_add_left, octCMul_add_right, octCMul_smul_left, octCMul_smul_right]; module
  · simp only [jCross, jSharp, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul, octCStar_add, octCStar_smul,
      octCMul_add_left, octCMul_add_right, octCMul_smul_left, octCMul_smul_right]; module
  · simp only [jCross, jSharp, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul, octCStar_add, octCStar_smul,
      octCMul_add_left, octCMul_add_right, octCMul_smul_left, octCMul_smul_right]; module

private lemma jCross_comm (A B : J3OC) : jCross A B = jCross B A := by
  simp only [jCross, add_comm A B]; abel

private lemma jCross_smul_right (t : ℂ) (A B : J3OC) :
    jCross A (t • B) = t • jCross A B := by
  rw [jCross_comm, jCross_smul_left, jCross_comm]

private lemma jCross_self (A : J3OC) : jCross A A = (2 : ℂ) • jSharp A := by
  simp only [jCross, show A + A = (2 : ℂ) • A by module, jSharp_smul]
  module

private lemma jSharp_add_smul (A B : J3OC) (s : ℂ) :
    jSharp (A + s • B) = jSharp A + s • jCross A B + s ^ 2 • jSharp B := by
  have h1 : jSharp (A + s • B) = jSharp A + jCross A (s • B) + jSharp (s • B) := by
    simp only [jCross]; abel
  rw [h1, jCross_smul_right, jSharp_smul]

private lemma jTraceMul_jSharp_self (A : J3OC) : jTraceMul (jSharp A) A = 3 * jDet A := by
  rcases A with ⟨⟨r1, r2, r3⟩, ⟨x1, x2, x3⟩⟩
  simp only [jTraceMul, jSharp, jDet, octCDot_sub_left, octCDot_smul_left, octCDot_self]
  have hc1 := octCDot_cyclic x2 x3 x1
  have hc2 := octCDot_cyclic x3 x1 x2
  rw [octCDot_comm (octCMul (octCStar x3) (octCStar x2)) x1,
      octCDot_comm (octCMul (octCStar x1) (octCStar x3)) x2,
      octCDot_comm (octCMul (octCStar x2) (octCStar x1)) x3, ← hc2, ← hc1]
  ring

private lemma jDet_add_smul (A B : J3OC) (t : ℂ) :
    jDet (A + t • B) = jDet A + t * jTraceMul (jSharp A) B +
      t ^ 2 * jTraceMul (jSharp B) A + t ^ 3 * jDet B := by
  rcases A with ⟨⟨r1, r2, r3⟩, ⟨x1, x2, x3⟩⟩
  rcases B with ⟨⟨s1, s2, s3⟩, ⟨y1, y2, y3⟩⟩
  have hn : ∀ (x y : OctC),
      octCNormSq (x + t • y) = octCNormSq x + 2 * t * octCDot x y + t ^ 2 * octCNormSq y := by
    intro x y
    rw [← octCDot_self, octCDot_add_left, octCDot_add_right, octCDot_add_right,
        octCDot_smul_left, octCDot_smul_right, octCDot_smul_left, octCDot_smul_right,
        octCDot_comm y x, octCDot_self, octCDot_self]; ring
  have hc_a : octCDot x1 (octCMul (octCStar y3) (octCStar x2)) =
      octCDot (octCMul (octCStar x2) (octCStar x1)) y3 := by
    rw [octCDot_cyclic x1 x2 y3, octCDot_cyclic x2 y3 x1, octCDot_comm]
  have hc_b : octCDot x1 (octCMul (octCStar x3) (octCStar y2)) =
      octCDot (octCMul (octCStar x1) (octCStar x3)) y2 := by
    rw [octCDot_cyclic x1 y2 x3, octCDot_comm]
  have hc_c : octCDot y1 (octCMul (octCStar y3) (octCStar x2)) =
      octCDot (octCMul (octCStar x2) (octCStar y1)) y3 := by
    rw [octCDot_cyclic y1 x2 y3, octCDot_cyclic x2 y3 y1, octCDot_comm]
  have hc_c' : octCDot (octCMul (octCStar x2) (octCStar y1)) y3 =
      octCDot (octCMul (octCStar y1) (octCStar y3)) x2 := by
    rw [octCDot_comm, octCDot_cyclic y3 y1 x2, octCDot_cyclic y1 x2 y3, octCDot_comm]
  have hc_d : octCDot y1 (octCMul (octCStar x3) (octCStar y2)) =
      octCDot (octCMul (octCStar y2) (octCStar y1)) x3 := by
    rw [octCDot_cyclic y1 y2 x3, octCDot_cyclic y2 x3 y1, octCDot_comm]
  have hc_e : octCDot x1 (octCMul (octCStar y3) (octCStar y2)) =
      octCDot (octCMul (octCStar y3) (octCStar y2)) x1 := octCDot_comm _ _
  simp only [jDet, jTraceMul, jSharp, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul, hn, octCStar_add, octCStar_smul, octCMul_add_left, octCMul_add_right,
    octCMul_smul_left, octCMul_smul_right, octCDot_add_left, octCDot_add_right,
    octCDot_sub_left, octCDot_smul_left, octCDot_smul_right, hc_a, hc_b, hc_c, hc_c', hc_d, hc_e]
  rw [octCDot_comm (octCMul (octCStar x3) (octCStar x2)) y1, octCDot_comm y1 x1,
      octCDot_comm y2 x2, octCDot_comm y3 x3,
      octCDot_comm (octCMul (octCStar y2) (octCStar y1)) x3,
      octCDot_comm (octCMul (octCStar y1) (octCStar y3)) x2,
      octCDot_comm (octCMul (octCStar y3) (octCStar y2)) x1]
  ring

private lemma jTraceMul_jCross_symm (A B C : J3OC) :
    jTraceMul (jCross A B) C = jTraceMul (jCross B C) A := by
  have h1 := jDet_add_smul (A + B) C 1
  simp only [one_smul, one_pow, one_mul] at h1
  have hcross_eq : ∀ X Y Z : J3OC,
      jTraceMul (jCross X Y) Z =
        jDet (X + Y + Z) - jDet (X + Y) - jDet (Y + Z) - jDet (Z + X) +
          jDet X + jDet Y + jDet Z := by
    intro X Y Z
    have hA : jDet (X + Y + Z) = jDet (X + Y) + jTraceMul (jSharp (X + Y)) Z +
        jTraceMul (jSharp Z) (X + Y) + jDet Z := by
      simpa using jDet_add_smul (X + Y) Z 1
    have hX : jDet (Z + X) = jDet Z + jTraceMul (jSharp Z) X + jTraceMul (jSharp X) Z + jDet X := by
      simpa using jDet_add_smul Z X 1
    have hY : jDet (Y + Z) = jDet Y + jTraceMul (jSharp Y) Z + jTraceMul (jSharp Z) Y + jDet Z := by
      simpa using jDet_add_smul Y Z 1
    rw [hA, hX, hY, jTraceMul_add_right, show jCross X Y = jSharp (X + Y) - jSharp X - jSharp Y from rfl,
        jTraceMul_sub_left, jTraceMul_sub_left]
    ring
  rw [hcross_eq A B C, hcross_eq B C A]
  rw [show A + B + C = B + C + A by abel,
      show C + A = A + C by abel, show A + B = B + A by abel]
  ring

private lemma jSharp_sharp (A : J3OC) : jSharp (jSharp A) = jDet A • A := by
  rcases A with ⟨⟨r1, r2, r3⟩, ⟨x1, x2, x3⟩⟩
  have hnorm_sub : ∀ (u v : OctC),
      octCNormSq (u - v) = octCNormSq u - 2 * octCDot u v + octCNormSq v := by
    intro u v; simp only [octCNormSq, qNormSq, octCDot, qDot, Prod.fst_sub, Prod.snd_sub]; ring
  have hdiag : ∀ (a b c : ℂ) (x y z : OctC),
      (c * a - octCNormSq y) * (a * b - octCNormSq z) -
        octCNormSq (octCMul (octCStar z) (octCStar y) - a • x) =
      a * (a * b * c - a * octCNormSq x - b * octCNormSq y - c * octCNormSq z +
        2 * octCDot x (octCMul (octCStar z) (octCStar y))) := by
    intro a b c x y z
    rw [hnorm_sub, octCNormSq_mul, octCNormSq_star, octCNormSq_star, octCNormSq_smul,
        octCDot_smul_right, octCDot_comm (octCMul (octCStar z) (octCStar y)) x]
    ring
  have hoff : ∀ (a b c : ℂ) (x y z : OctC),
      octCMul (octCStar (octCMul (octCStar y) (octCStar x) - c • z))
              (octCStar (octCMul (octCStar x) (octCStar z) - b • y)) -
        (b * c - octCNormSq x) • (octCMul (octCStar z) (octCStar y) - a • x) =
      (a * b * c - a * octCNormSq x - b * octCNormSq y - c * octCNormSq z +
        2 * octCDot x (octCMul (octCStar z) (octCStar y))) • x := by
    intro a b c x y z
    simp only [octCStar_sub, octCStar_mul, octCStar_star, octCStar_smul,
      octCMul_sub_left, octCMul_sub_right, octCMul_smul_left, octCMul_smul_right]
    rw [octC_moufang_mid x y z, octC_star_mul_cancel_right y x, octC_star_mul_cancel_left z x]
    module
  have hc1 := octCDot_cyclic x2 x3 x1
  have hc2 := octCDot_cyclic x3 x1 x2
  refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ ?_)) (Prod.ext ?_ (Prod.ext ?_ ?_))
  · simp only [jSharp, jDet, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    have h := hdiag r1 r2 r3 x1 x2 x3; linear_combination h
  · simp only [jSharp, jDet, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    have h := hdiag r2 r3 r1 x2 x3 x1; rw [hc1, hc2] at h; linear_combination h
  · simp only [jSharp, jDet, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    have h := hdiag r3 r1 r2 x3 x1 x2; rw [hc2] at h; linear_combination h
  · simpa only [jSharp, jDet, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] using hoff r1 r2 r3 x1 x2 x3
  · have h := hoff r2 r3 r1 x2 x3 x1
    simp only [jSharp, jDet, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    rw [hc1, hc2] at h
    convert h using 2; ring
  · have h := hoff r3 r1 r2 x3 x1 x2
    simp only [jSharp, jDet, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    rw [hc2] at h
    convert h using 2; ring

private lemma jDet_jSharp (A : J3OC) : jDet (jSharp A) = jDet A ^ 2 := by
  have h := jTraceMul_jSharp_self (jSharp A)
  rw [jSharp_sharp, jTraceMul_smul_left, jTraceMul_comm, jTraceMul_jSharp_self] at h
  have h3 : (3 : ℂ) ≠ 0 := by norm_num
  apply mul_left_cancel₀ h3
  linear_combination -h

private lemma jMul_comm (A B : J3OC) : jMul A B = jMul B A := by
  rcases A with ⟨⟨r1, r2, r3⟩, ⟨x1, x2, x3⟩⟩
  rcases B with ⟨⟨s1, s2, s3⟩, ⟨y1, y2, y3⟩⟩
  refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ ?_)) (Prod.ext ?_ (Prod.ext ?_ ?_))
  · simp only [jMul, octCDot_comm]; ring
  · simp only [jMul, octCDot_comm]; ring
  · simp only [jMul, octCDot_comm]; ring
  · simp only [jMul]; module
  · simp only [jMul]; module
  · simp only [jMul]; module

private lemma jMul_one (A : J3OC) : jMul jOne A = A := by
  rcases A with ⟨⟨r1, r2, r3⟩, ⟨x1, x2, x3⟩⟩
  refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ ?_)) (Prod.ext ?_ (Prod.ext ?_ ?_)) <;>
    simp only [jMul, jOne, octCDot_zero_left, octCStar_zero, octCMul_zero_left, octCMul_zero_right,
      add_zero, zero_add, smul_zero, one_mul]
  · norm_num
  · norm_num
  · norm_num

private lemma finrank_octC : Module.finrank ℂ OctC = 8 := by
  simp [OctC, QuatC, Module.finrank_prod, Module.finrank_self]

private lemma finrank_j3oc : Module.finrank ℂ J3OC = 27 := by
  simp [J3OC, Module.finrank_prod, Module.finrank_self, finrank_octC]

private lemma finrank_freud : Module.finrank ℂ Freud = 56 := by
  haveI : Module.Finite ℂ QuatC := by
    change Module.Finite ℂ (ℂ × ℂ × ℂ × ℂ); infer_instance
  haveI : Module.Finite ℂ OctC := Module.Finite.prod
  haveI : Module.Finite ℂ (OctC × OctC) := Module.Finite.prod
  haveI : Module.Finite ℂ (OctC × OctC × OctC) := Module.Finite.prod
  haveI : Module.Finite ℂ (ℂ × ℂ) := inferInstance
  haveI : Module.Finite ℂ (ℂ × ℂ × ℂ) := inferInstance
  haveI : Module.Finite ℂ J3OC := Module.Finite.prod
  haveI : Module.Finite ℂ (J3OC × J3OC) := Module.Finite.prod
  haveI : Module.Finite ℂ (ℂ × J3OC × J3OC) := Module.Finite.prod
  change Module.finrank ℂ (ℂ × ℂ × J3OC × J3OC) = 56
  rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_prod,
      Module.finrank_self, finrank_j3oc]

private lemma fSymp_nondeg (u : Freud) (h : ∀ w : Freud, fSymp u w = 0) : u = 0 := by
  rcases u with ⟨α, β, A, B⟩
  have hα : α = 0 := by
    have := h (0, 1, 0, 0)
    simpa [fSymp, jTraceMul_zero_left, jTraceMul_zero_right] using this
  have hβ : β = 0 := by
    have := h (1, 0, 0, 0)
    simpa [fSymp, jTraceMul_zero_left, jTraceMul_zero_right] using this
  have htr : ∀ X : J3OC, (∀ Y : J3OC, jTraceMul X Y = 0) → X = 0 := by
    rintro ⟨⟨r1, r2, r3⟩, ⟨x1, x2, x3⟩⟩ hX
    have hq0 : ∀ q : QuatC, qDot q q = 0 → True := fun _ _ => trivial
    have hoct0 : ∀ x : OctC, (∀ y : OctC, octCDot x y = 0) → x = 0 := by
      rintro ⟨⟨a1, a2, a3, a4⟩, ⟨b1, b2, b3, b4⟩⟩ hx
      have ha1 : a1 = 0 := by simpa [octCDot, qDot] using hx ((1, 0, 0, 0), 0)
      have ha2 : a2 = 0 := by simpa [octCDot, qDot] using hx ((0, 1, 0, 0), 0)
      have ha3 : a3 = 0 := by simpa [octCDot, qDot] using hx ((0, 0, 1, 0), 0)
      have ha4 : a4 = 0 := by simpa [octCDot, qDot] using hx ((0, 0, 0, 1), 0)
      have hb1 : b1 = 0 := by simpa [octCDot, qDot] using hx (0, (1, 0, 0, 0))
      have hb2 : b2 = 0 := by simpa [octCDot, qDot] using hx (0, (0, 1, 0, 0))
      have hb3 : b3 = 0 := by simpa [octCDot, qDot] using hx (0, (0, 0, 1, 0))
      have hb4 : b4 = 0 := by simpa [octCDot, qDot] using hx (0, (0, 0, 0, 1))
      exact Prod.ext (qExt ha1 ha2 ha3 ha4) (qExt hb1 hb2 hb3 hb4)
    have hr1 : r1 = 0 := by simpa [jTraceMul, octCDot_zero_right] using hX ((1, 0, 0), (0, 0, 0))
    have hr2 : r2 = 0 := by simpa [jTraceMul, octCDot_zero_right] using hX ((0, 1, 0), (0, 0, 0))
    have hr3 : r3 = 0 := by simpa [jTraceMul, octCDot_zero_right] using hX ((0, 0, 1), (0, 0, 0))
    have hx1 : x1 = 0 := hoct0 x1 fun y => by
      have := hX ((0, 0, 0), (y, 0, 0))
      simp [jTraceMul, octCDot_zero_right] at this
      exact this
    have hx2 : x2 = 0 := hoct0 x2 fun y => by
      have := hX ((0, 0, 0), (0, y, 0))
      simp [jTraceMul, octCDot_zero_right] at this
      exact this
    have hx3 : x3 = 0 := hoct0 x3 fun y => by
      have := hX ((0, 0, 0), (0, 0, y))
      simp [jTraceMul, octCDot_zero_right] at this
      exact this
    exact Prod.ext (Prod.ext hr1 (Prod.ext hr2 hr3)) (Prod.ext hx1 (Prod.ext hx2 hx3))
  have hA : A = 0 := htr A fun Y => by
    have := h (0, 0, 0, Y)
    simpa [fSymp, jTraceMul_zero_left] using this
  have hB : B = 0 := htr B fun Y => by
    have := h (0, 0, Y, 0)
    simp [fSymp, jTraceMul_zero_right] at this
    rw [jTraceMul_comm] at this
    exact this
  exact Prod.ext hα (Prod.ext hβ (Prod.ext hA hB))

private lemma hasDerivAt_poly4 (c0 c1 c2 c3 c4 : ℂ) :
    HasDerivAt (fun s : ℂ => c0 + c1 * s + c2 * s ^ 2 + c3 * s ^ 3 + c4 * s ^ 4) c1 0 := by
  have hd : HasDerivAt (fun s : ℂ => c0 + c1 * s + c2 * s ^ 2 + c3 * s ^ 3 + c4 * s ^ 4)
      ((((0 + c1 * 1) + c2 * ((2 : ℕ) * (0 : ℂ) ^ 1)) + c3 * ((3 : ℕ) * (0 : ℂ) ^ 2)) +
        c4 * ((4 : ℕ) * (0 : ℂ) ^ 3)) 0 := by
    have h0 := hasDerivAt_const (0 : ℂ) c0
    have h1 := (hasDerivAt_id (0 : ℂ)).const_mul c1
    have h2 := ((hasDerivAt_id (0 : ℂ)).pow 2).const_mul c2
    have h3 := ((hasDerivAt_id (0 : ℂ)).pow 3).const_mul c3
    have h4 := ((hasDerivAt_id (0 : ℂ)).pow 4).const_mul c4
    have hall := (((h0.add h1).add h2).add h3).add h4
    simpa [Pi.add_def] using hall
  convert hd using 1; norm_num

private lemma fQuartic_hasDerivAt (u v : Freud) :
    HasDerivAt (fun s : ℂ => fQuartic (u + s • v)) (fDQ u v) 0 := by
  rcases u with ⟨α, β, A, B⟩
  rcases v with ⟨α', β', A', B'⟩
  set s0 := α * β - jTraceMul A B
  set s1 := α' * β + α * β' - jTraceMul A' B - jTraceMul A B'
  set s2 := α' * β' - jTraceMul A' B'
  have hfn : (fun s : ℂ => fQuartic ((α, β, A, B) + s • (α', β', A', B'))) =
      fun s : ℂ =>
        (s0 ^ 2 + 4 * (α * jDet B + β * jDet A - jTraceMul (jSharp A) (jSharp B))) +
        fDQ (α, β, A, B) (α', β', A', B') * s +
        (s1 ^ 2 + 2 * s0 * s2 +
          4 * (α' * jTraceMul (jSharp B) B' + α * jTraceMul (jSharp B') B +
               β' * jTraceMul (jSharp A) A' + β * jTraceMul (jSharp A') A -
               jTraceMul (jSharp A) (jSharp B') - jTraceMul (jSharp A') (jSharp B) -
               jTraceMul (jCross A A') (jCross B B'))) * s ^ 2 +
        (2 * s1 * s2 +
          4 * (α' * jTraceMul (jSharp B') B + α * jDet B' +
               β' * jTraceMul (jSharp A') A + β * jDet A' -
               jTraceMul (jCross A A') (jSharp B') - jTraceMul (jSharp A') (jCross B B'))) * s ^ 3 +
        (s2 ^ 2 + 4 * (α' * jDet B' + β' * jDet A' - jTraceMul (jSharp A') (jSharp B'))) * s ^ 4 := by
    funext s
    simp only [fQuartic, fDQ, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      jTraceMul_add_left, jTraceMul_add_right, jTraceMul_smul_left, jTraceMul_smul_right,
      jDet_add_smul, jSharp_add_smul, s0, s1, s2]
    ring
  rw [hfn]
  exact hasDerivAt_poly4 _ _ _ _ _

end OMA.P_mo_273389

open OMA.P_mo_273389 OMA.S_mo_273389 in
theorem OMA.solution : type_of% @OMA.S_mo_273389.main := by
  intro x y A B t u v
  refine ⟨finrank_octC, ⟨octCNormSq_mul x y, octC_alt_left x y, octC_alt_right x y⟩,
    ?_, ?_, finrank_j3oc, ⟨jMul_comm A B, jMul_one A⟩,
    ⟨jDet_smul t A, jSharp_smul t A, jTraceMul_jSharp_self A, jDet_add_smul A B t,
      jSharp_sharp A, jDet_jSharp A⟩,
    ?_, ?_, ?_, ?_, finrank_freud,
    ⟨by simp [fSymp]; ring, fSymp_nondeg u⟩,
    ?_, fQuartic_hasDerivAt u v, ?_, ?_, ?_⟩
  · let e1 : OctC := ((0, 1, 0, 0), 0)
    let e2 : OctC := ((0, 0, 1, 0), 0)
    let e4 : OctC := (0, (1, 0, 0, 0))
    refine ⟨e1, e2, e4, fun h => ?_⟩
    have hk := congrArg (fun w : OctC => w.2.2.2.2) h
    simp only [octCMul, qMul, qConj, e1, e2, e4, Prod.fst_zero, Prod.snd_zero] at hk
    norm_num at hk
  · refine ⟨((1, 0, 0, 0), (Complex.I, 0, 0, 0)), ?_, ?_⟩
    · intro h
      have := congrArg (fun w : OctC => w.1.1) h
      norm_num at this
    · simp only [octCNormSq, qNormSq, Complex.I_sq]; norm_num
  · intro C hC
    have h := jTraceMul_jSharp_self C
    rw [hC, jTraceMul_zero_left] at h
    have h3 : (3 : ℂ) ≠ 0 := by norm_num
    exact (mul_eq_zero.mp h.symm).resolve_left h3
  · rintro ⟨r, x2, x3⟩ hr
    refine ⟨?_, hr⟩
    have h11 : r⁻¹ * octCNormSq x3 * (r⁻¹ * octCNormSq x2) -
        octCNormSq (r⁻¹ • octCMul (octCStar x3) (octCStar x2)) = 0 := by
      rw [octCNormSq_smul, octCNormSq_mul, octCNormSq_star, octCNormSq_star]; ring
    have h22 : r⁻¹ * octCNormSq x2 * r - octCNormSq x2 = 0 := by field_simp [hr]; ring
    have h33 : r * (r⁻¹ * octCNormSq x3) - octCNormSq x3 = 0 := by field_simp [hr]; ring
    have hx1 : octCMul (octCStar x3) (octCStar x2) -
        r • (r⁻¹ • octCMul (octCStar x3) (octCStar x2)) = 0 := by
      rw [smul_smul, mul_inv_cancel₀ hr, one_smul, sub_self]
    have hx2 : octCMul (octCStar (r⁻¹ • octCMul (octCStar x3) (octCStar x2))) (octCStar x3) -
        (r⁻¹ * octCNormSq x3) • x2 = 0 := by
      rw [octCStar_smul, octCStar_mul, octCStar_star, octCStar_star, octCMul_smul_left,
          octC_star_mul_cancel_right x3 x2, smul_smul, sub_self]
    have hx3 : octCMul (octCStar x2) (octCStar (r⁻¹ • octCMul (octCStar x3) (octCStar x2))) -
        (r⁻¹ * octCNormSq x2) • x3 = 0 := by
      rw [octCStar_smul, octCStar_mul, octCStar_star, octCStar_star, octCMul_smul_right,
          octC_star_mul_cancel_left x2 x3, smul_smul, sub_self]
    exact Prod.ext (Prod.ext h11 (Prod.ext h22 h33)) (Prod.ext hx1 (Prod.ext hx2 hx3))
  · rintro ⟨⟨r1, r2, r3⟩, ⟨x1, x2, x3⟩⟩ hS hr1
    have h22 : r3 * r1 - octCNormSq x2 = 0 := congrArg (fun C : J3OC => C.1.2.1) hS
    have h33 : r1 * r2 - octCNormSq x3 = 0 := congrArg (fun C : J3OC => C.1.2.2) hS
    have hx1 : octCMul (octCStar x3) (octCStar x2) - r1 • x1 = 0 :=
      congrArg (fun C : J3OC => C.2.1) hS
    have hr2 : r1⁻¹ * octCNormSq x3 = r2 := by
      have : r1 * r2 = octCNormSq x3 := sub_eq_zero.mp h33
      field_simp [hr1]; linear_combination -this
    have hr3 : r1⁻¹ * octCNormSq x2 = r3 := by
      have : r3 * r1 = octCNormSq x2 := sub_eq_zero.mp h22
      field_simp [hr1]; linear_combination -this
    have hx1' : r1⁻¹ • octCMul (octCStar x3) (octCStar x2) = x1 := by
      have : octCMul (octCStar x3) (octCStar x2) = r1 • x1 := sub_eq_zero.mp hx1
      rw [this, smul_smul, inv_mul_cancel₀ hr1, one_smul]
    exact Prod.ext (Prod.ext rfl (Prod.ext hr2 hr3)) (Prod.ext hx1' (Prod.ext rfl rfl))
  · rintro ⟨r1, x2, x3⟩ ⟨r2, y2, y3⟩ h
    exact Prod.ext (congrArg (fun C : J3OC => C.1.1) h)
      (Prod.ext (congrArg (fun C : J3OC => C.2.2.1) h) (congrArg (fun C : J3OC => C.2.2.2) h))
  · rcases u with ⟨α, β, C, D⟩
    simp only [fQuartic, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      jTraceMul_smul_left, jTraceMul_smul_right, jDet_smul, jSharp_smul]
    ring
  · rintro ⟨α, C⟩ hα
    dsimp only at hα
    have hs : α * ((α⁻¹) ^ 2 * jDet C) - jTraceMul C (α⁻¹ • jSharp C) = -2 * α⁻¹ * jDet C := by
      rw [jTraceMul_smul_right, jTraceMul_comm, jTraceMul_jSharp_self]
      field_simp [hα]; ring
    refine ⟨?_, ?_⟩
    · simp only [freudCone, fQuartic]
      rw [hs]
      simp only [jSharp_smul, jDet_smul, jDet_jSharp,
        jTraceMul_smul_right, jSharp_sharp, jTraceMul_smul_left]
      rw [jTraceMul_jSharp_self]
      field_simp [hα]; ring
    · rintro ⟨α', β', C', D'⟩
      simp only [freudCone, fDQ]
      rw [hs]
      simp only [jSharp_smul, jDet_smul, jDet_jSharp, jSharp_sharp,
        jCross_smul_left, jTraceMul_smul_left, jTraceMul_smul_right]
      have hT1 : jTraceMul (jCross C C') C = 2 * jTraceMul (jSharp C) C' := by
        rw [jTraceMul_jCross_symm, jTraceMul_jCross_symm, jCross_self, jTraceMul_smul_left]
      have hT2 : jTraceMul (jSharp C) (jCross (jSharp C) D') = 2 * jDet C * jTraceMul C D' := by
        rw [jTraceMul_comm, jTraceMul_jCross_symm, jTraceMul_jCross_symm, jCross_self,
            jSharp_sharp, jTraceMul_smul_left, jTraceMul_smul_left, jTraceMul_comm C D']
        ring
      rw [hT1, hT2, jTraceMul_comm C' (jSharp C)]
      field_simp [hα]; ring
  · rintro ⟨α1, C1⟩ ⟨α2, C2⟩ h
    exact Prod.ext (congrArg (fun w : Freud => w.1) h) (congrArg (fun w : Freud => w.2.2.1) h)
  · refine ⟨?_, ?_, ?_⟩
    · simp [fQuartic, jDet_zero, jSharp_zero, jTraceMul_zero_left]
    · rintro ⟨α', β', C', D'⟩
      simp [fDQ, jDet_zero, jSharp_zero, jCross_zero_left, jTraceMul_zero_left, jTraceMul_zero_right]
    · have hfn : (fun s : ℂ => fDQ ((1, 0, 0, 0) + s • (0, 1, 0, 0)) (0, 1, 0, 0)) =
          fun s : ℂ => 2 * s := by
        funext s
        simp [fDQ, jDet_zero, jSharp_zero, jCross_zero_left, jTraceMul_zero_left, jTraceMul_zero_right]
      rw [hfn]
      simpa using (hasDerivAt_id (0 : ℂ)).const_mul (2 : ℂ)
