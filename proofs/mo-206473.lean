import OMAStatements.S_mo_206473

/-!
# Proof of MathOverflow 206473: Graded rings of degree-4 divisors on a genus 2 curve

Zero extra imports beyond `OMAStatements.S_mo_206473`.
-/

namespace OMA.S_mo_206473

open Polynomial MvPolynomial

/-! ## Section 1: Concrete model `QR f ≃ₐ[k] HyperellipticCoordRing f` and point ideals -/

section ConcreteModel

variable {k : Type*} [Field k]

/-- Concrete model `k[x] ⊕ k[x] · y` of `k[x, y] / (y^2 - f(x))`. -/
structure QR (f : Polynomial k) where
  p : Polynomial k
  q : Polynomial k

lemma QR.ext {f : Polynomial k} {a b : QR f}
    (hp : a.p = b.p) (hq : a.q = b.q) : a = b := by
  cases a; cases b; congr

private noncomputable instance (f : Polynomial k) : Zero (QR f) := ⟨⟨0, 0⟩⟩
private noncomputable instance (f : Polynomial k) : One (QR f) := ⟨⟨1, 0⟩⟩
private noncomputable instance (f : Polynomial k) : Add (QR f) := ⟨fun a b => ⟨a.p + b.p, a.q + b.q⟩⟩
private noncomputable instance (f : Polynomial k) : Neg (QR f) := ⟨fun a => ⟨-a.p, -a.q⟩⟩
private noncomputable instance (f : Polynomial k) : Sub (QR f) := ⟨fun a b => ⟨a.p - b.p, a.q - b.q⟩⟩
private noncomputable instance (f : Polynomial k) : Mul (QR f) :=
  ⟨fun a b => ⟨a.p * b.p + a.q * b.q * f, a.p * b.q + a.q * b.p⟩⟩
private noncomputable instance (f : Polynomial k) : SMul k (QR f) :=
  ⟨fun c a => ⟨Polynomial.C c * a.p, Polynomial.C c * a.q⟩⟩

lemma qr_zero_p (f : Polynomial k) : (0 : QR f).p = 0 := rfl
lemma qr_zero_q (f : Polynomial k) : (0 : QR f).q = 0 := rfl
lemma qr_one_p (f : Polynomial k) : (1 : QR f).p = 1 := rfl
lemma qr_one_q (f : Polynomial k) : (1 : QR f).q = 0 := rfl
lemma qr_add_p {f : Polynomial k} (a b : QR f) : (a + b).p = a.p + b.p := rfl
lemma qr_add_q {f : Polynomial k} (a b : QR f) : (a + b).q = a.q + b.q := rfl
lemma qr_neg_p {f : Polynomial k} (a : QR f) : (-a).p = -a.p := rfl
lemma qr_neg_q {f : Polynomial k} (a : QR f) : (-a).q = -a.q := rfl
lemma qr_sub_p {f : Polynomial k} (a b : QR f) : (a - b).p = a.p - b.p := rfl
lemma qr_sub_q {f : Polynomial k} (a b : QR f) : (a - b).q = a.q - b.q := rfl
lemma qr_mul_p {f : Polynomial k} (a b : QR f) :
    (a * b).p = a.p * b.p + a.q * b.q * f := rfl
lemma qr_mul_q {f : Polynomial k} (a b : QR f) :
    (a * b).q = a.p * b.q + a.q * b.p := rfl
lemma qr_smul_p {f : Polynomial k} (c : k) (a : QR f) :
    (c • a).p = Polynomial.C c * a.p := rfl
lemma qr_smul_q {f : Polynomial k} (c : k) (a : QR f) :
    (c • a).q = Polynomial.C c * a.q := rfl

private noncomputable instance (f : Polynomial k) : CommRing (QR f) where
  add := (· + ·)
  add_assoc a b c := by apply QR.ext <;> simp [qr_add_p, qr_add_q, add_assoc]
  zero := 0
  zero_add a := by apply QR.ext <;> simp [qr_add_p, qr_add_q, qr_zero_p, qr_zero_q]
  add_zero a := by apply QR.ext <;> simp [qr_add_p, qr_add_q, qr_zero_p, qr_zero_q]
  nsmul := nsmulRec
  neg := (- ·)
  sub := (· - ·)
  sub_eq_add_neg a b := by apply QR.ext <;> simp [qr_sub_p, qr_sub_q, qr_add_p, qr_add_q, qr_neg_p, qr_neg_q, sub_eq_add_neg]
  zsmul := zsmulRec
  neg_add_cancel a := by apply QR.ext <;> simp [qr_add_p, qr_add_q, qr_neg_p, qr_neg_q, qr_zero_p, qr_zero_q]
  add_comm a b := by apply QR.ext <;> simp [qr_add_p, qr_add_q, add_comm]
  mul := (· * ·)
  left_distrib a b c := by apply QR.ext <;> simp [qr_mul_p, qr_mul_q, qr_add_p, qr_add_q] <;> ring
  right_distrib a b c := by apply QR.ext <;> simp [qr_mul_p, qr_mul_q, qr_add_p, qr_add_q] <;> ring
  zero_mul a := by apply QR.ext <;> simp [qr_mul_p, qr_mul_q, qr_zero_p, qr_zero_q]
  mul_zero a := by apply QR.ext <;> simp [qr_mul_p, qr_mul_q, qr_zero_p, qr_zero_q]
  mul_assoc a b c := by apply QR.ext <;> simp [qr_mul_p, qr_mul_q] <;> ring
  one := 1
  one_mul a := by apply QR.ext <;> simp [qr_mul_p, qr_mul_q, qr_one_p, qr_one_q]
  mul_one a := by apply QR.ext <;> simp [qr_mul_p, qr_mul_q, qr_one_p, qr_one_q]
  mul_comm a b := by apply QR.ext <;> simp [qr_mul_p, qr_mul_q] <;> ring

private noncomputable instance (f : Polynomial k) : Algebra k (QR f) where
  algebraMap :=
    { toFun := fun c => ⟨Polynomial.C c, 0⟩
      map_one' := by apply QR.ext <;> simp [qr_one_p, qr_one_q]
      map_mul' := fun a b => by apply QR.ext <;> simp [qr_mul_p, qr_mul_q]
      map_zero' := by apply QR.ext <;> simp [qr_zero_p, qr_zero_q]
      map_add' := fun a b => by apply QR.ext <;> simp [qr_add_p, qr_add_q] }
  commutes' c a := mul_comm _ _
  smul_def' c a := by apply QR.ext <;> simp [qr_smul_p, qr_smul_q, qr_mul_p, qr_mul_q]

lemma qr_algebraMap (f : Polynomial k) (c : k) :
    algebraMap k (QR f) c = ⟨Polynomial.C c, 0⟩ := rfl

lemma qr_aeval_X (f : Polynomial k) (P : Polynomial k) :
    Polynomial.aeval (⟨Polynomial.X, 0⟩ : QR f) P = ⟨P, 0⟩ := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, hp, hq]
    apply QR.ext <;> simp [qr_add_p, qr_add_q]
  | monomial n a =>
    rw [Polynomial.aeval_monomial, qr_algebraMap]
    have hpow : (⟨Polynomial.X, 0⟩ : QR f) ^ n = ⟨Polynomial.X ^ n, 0⟩ := by
      induction n with
      | zero => apply QR.ext <;> simp [qr_one_p, qr_one_q]
      | succ n ih =>
        rw [pow_succ, ih, pow_succ]
        apply QR.ext <;> simp [qr_mul_p, qr_mul_q]
    rw [hpow]
    apply QR.ext <;> simp [qr_mul_p, qr_mul_q, Polynomial.C_mul_X_pow_eq_monomial]

lemma coordY_sq (f : Polynomial k) :
    coordY f ^ 2 = Polynomial.aeval (coordX f) f := by
  have hmem :
      MvPolynomial.X 1 ^ 2 -
        Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) k) f ∈
      Ideal.span
        ({MvPolynomial.X 1 ^ 2 - Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) k) f} :
          Set (MvPolynomial (Fin 2) k)) :=
    Ideal.subset_span rfl
  have hzero := (Ideal.Quotient.eq_zero_iff_mem).mpr hmem
  have hmk : Ideal.Quotient.mk
      (Ideal.span
        ({MvPolynomial.X 1 ^ 2 - Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) k) f} :
          Set (MvPolynomial (Fin 2) k)))
      (Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) k) f) =
      Polynomial.aeval (coordX f) f := by
    have h1 := Polynomial.aeval_algHom_apply
      (Ideal.Quotient.mkₐ k (Ideal.span
        ({MvPolynomial.X 1 ^ 2 - Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) k) f} :
          Set (MvPolynomial (Fin 2) k))))
      (MvPolynomial.X 0 : MvPolynomial (Fin 2) k) f
    exact h1.symm
  rw [map_sub, map_pow, hmk] at hzero
  exact sub_eq_zero.mp hzero

noncomputable def coordToQR (f : Polynomial k) :
    HyperellipticCoordRing f →ₐ[k] QR f :=
  Ideal.Quotient.liftₐ _
    (MvPolynomial.aeval ![(⟨Polynomial.X, 0⟩ : QR f), ⟨0, 1⟩])
    (fun a ha => by
      have hgen :
          MvPolynomial.aeval ![(⟨Polynomial.X, 0⟩ : QR f), ⟨0, 1⟩]
            (MvPolynomial.X 1 ^ 2 -
              Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) k) f) = 0 := by
        rw [map_sub, map_pow, MvPolynomial.aeval_X,
          ← Polynomial.aeval_algHom_apply, MvPolynomial.aeval_X]
        change (⟨0, 1⟩ : QR f) ^ 2 - Polynomial.aeval (⟨Polynomial.X, 0⟩ : QR f) f = 0
        rw [qr_aeval_X, sq]
        apply QR.ext <;> simp [qr_sub_p, qr_sub_q, qr_mul_p, qr_mul_q, qr_zero_p, qr_zero_q]
      have hle : Ideal.span
          ({MvPolynomial.X 1 ^ 2 - Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) k) f} :
            Set (MvPolynomial (Fin 2) k)) ≤
          RingHom.ker (MvPolynomial.aeval ![(⟨Polynomial.X, 0⟩ : QR f), ⟨0, 1⟩]).toRingHom := by
        rw [Ideal.span_le, Set.singleton_subset_iff]
        exact hgen
      exact hle ha)

noncomputable def qrToCoord (f : Polynomial k) :
    QR f →ₐ[k] HyperellipticCoordRing f where
  toFun a := Polynomial.aeval (coordX f) a.p + Polynomial.aeval (coordX f) a.q * coordY f
  map_one' := by simp [qr_one_p, qr_one_q]
  map_mul' a b := by
    simp only [qr_mul_p, qr_mul_q, map_add, map_mul]
    calc Polynomial.aeval (coordX f) a.p * Polynomial.aeval (coordX f) b.p +
          Polynomial.aeval (coordX f) a.q * Polynomial.aeval (coordX f) b.q *
            Polynomial.aeval (coordX f) f +
          (Polynomial.aeval (coordX f) a.p * Polynomial.aeval (coordX f) b.q +
            Polynomial.aeval (coordX f) a.q * Polynomial.aeval (coordX f) b.p) * coordY f
        = Polynomial.aeval (coordX f) a.p * Polynomial.aeval (coordX f) b.p +
          Polynomial.aeval (coordX f) a.q * Polynomial.aeval (coordX f) b.q * coordY f ^ 2 +
          (Polynomial.aeval (coordX f) a.p * Polynomial.aeval (coordX f) b.q +
            Polynomial.aeval (coordX f) a.q * Polynomial.aeval (coordX f) b.p) * coordY f := by
          rw [coordY_sq]
      _ = (Polynomial.aeval (coordX f) a.p + Polynomial.aeval (coordX f) a.q * coordY f) *
          (Polynomial.aeval (coordX f) b.p + Polynomial.aeval (coordX f) b.q * coordY f) := by
          ring
  map_zero' := by simp [qr_zero_p, qr_zero_q]
  map_add' a b := by simp only [qr_add_p, qr_add_q, map_add]; ring
  commutes' c := by simp [qr_algebraMap]

lemma coordToQR_coordX (f : Polynomial k) :
    coordToQR f (coordX f) = ⟨Polynomial.X, 0⟩ := by
  dsimp only [coordToQR, coordX]
  change MvPolynomial.aeval ![(⟨Polynomial.X, 0⟩ : QR f), ⟨0, 1⟩] (MvPolynomial.X 0) = _
  simp

lemma coordToQR_coordY (f : Polynomial k) :
    coordToQR f (coordY f) = ⟨0, 1⟩ := by
  dsimp only [coordToQR, coordY]
  change MvPolynomial.aeval ![(⟨Polynomial.X, 0⟩ : QR f), ⟨0, 1⟩] (MvPolynomial.X 1) = _
  simp

lemma coordToQR_qrToCoord (f : Polynomial k) (a : QR f) :
    coordToQR f (qrToCoord f a) = a := by
  change coordToQR f (Polynomial.aeval (coordX f) a.p + Polynomial.aeval (coordX f) a.q * coordY f) = a
  rw [map_add, map_mul, ← Polynomial.aeval_algHom_apply, ← Polynomial.aeval_algHom_apply,
    coordToQR_coordX, coordToQR_coordY, qr_aeval_X, qr_aeval_X]
  apply QR.ext <;> simp [qr_add_p, qr_add_q, qr_mul_p, qr_mul_q]

lemma qrToCoord_coordToQR (f : Polynomial k) (g : HyperellipticCoordRing f) :
    qrToCoord f (coordToQR f g) = g := by
  have heq : (qrToCoord f).comp (coordToQR f) = AlgHom.id k (HyperellipticCoordRing f) := by
    apply Ideal.Quotient.algHom_ext
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i
    · change qrToCoord f (coordToQR f (coordX f)) = coordX f
      rw [coordToQR_coordX]
      simp [qrToCoord]
    · change qrToCoord f (coordToQR f (coordY f)) = coordY f
      rw [coordToQR_coordY]
      simp [qrToCoord]
  exact AlgHom.congr_fun heq g

noncomputable def coordEquiv (f : Polynomial k) :
    HyperellipticCoordRing f ≃ₐ[k] QR f :=
  AlgEquiv.ofAlgHom (coordToQR f) (qrToCoord f)
    (AlgHom.ext (coordToQR_qrToCoord f))
    (AlgHom.ext (qrToCoord_coordToQR f))

lemma coordEquiv_coordX (f : Polynomial k) :
    coordEquiv f (coordX f) = ⟨Polynomial.X, 0⟩ := coordToQR_coordX f

lemma coordEquiv_coordY (f : Polynomial k) :
    coordEquiv f (coordY f) = ⟨0, 1⟩ := coordToQR_coordY f

lemma coordEquiv_aeval_X (f : Polynomial k) (P : Polynomial k) :
    coordEquiv f (Polynomial.aeval (coordX f) P) = ⟨P, 0⟩ := by
  rw [← Polynomial.aeval_algHom_apply, coordEquiv_coordX, qr_aeval_X]

lemma coordEquiv_symm_apply (f : Polynomial k) (a : QR f) :
    (coordEquiv f).symm a =
      Polynomial.aeval (coordX f) a.p + Polynomial.aeval (coordX f) a.q * coordY f := rfl

lemma mem_degBound_iff (f : Polynomial k) (m : ℕ) (g : HyperellipticCoordRing f) :
    g ∈ degBound f m ↔
      (coordEquiv f g).p.natDegree ≤ m ∧
      (m < 3 → (coordEquiv f g).q = 0) ∧
      (3 ≤ m → (coordEquiv f g).q.natDegree ≤ m - 3) := by
  constructor
  · rintro ⟨P, Q, rfl, hP, hQ0, hQ⟩
    have h : coordEquiv f (Polynomial.aeval (coordX f) P + Polynomial.aeval (coordX f) Q * coordY f) =
        ⟨P, Q⟩ := coordToQR_qrToCoord f ⟨P, Q⟩
    rw [h]
    exact ⟨hP, hQ0, hQ⟩
  · rintro ⟨hP, hQ0, hQ⟩
    refine ⟨(coordEquiv f g).p, (coordEquiv f g).q, ?_, hP, hQ0, hQ⟩
    exact (qrToCoord_coordToQR f g).symm

lemma degBound_mul_mem {f : Polynomial k} (hf_deg : f.natDegree = 6)
    {m n : ℕ} {g₁ g₂ : HyperellipticCoordRing f}
    (hg₁ : g₁ ∈ degBound f m) (hg₂ : g₂ ∈ degBound f n) :
    g₁ * g₂ ∈ degBound f (m + n) := by
  rw [mem_degBound_iff] at hg₁ hg₂ ⊢
  rw [map_mul, qr_mul_p, qr_mul_q]
  set a := coordEquiv f g₁
  set b := coordEquiv f g₂
  refine ⟨?_, ?_, ?_⟩
  · refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
    · exact le_trans Polynomial.natDegree_mul_le (Nat.add_le_add hg₁.1 hg₂.1)
    · by_cases hq1 : a.q = 0
      · simp [hq1]
      · by_cases hq2 : b.q = 0
        · simp [hq2]
        · have hm3 : 3 ≤ m := by by_contra h; exact hq1 (hg₁.2.1 (by omega))
          have hn3 : 3 ≤ n := by by_contra h; exact hq2 (hg₂.2.1 (by omega))
          have h1 := hg₁.2.2 hm3
          have h2 := hg₂.2.2 hn3
          calc (a.q * b.q * f).natDegree
              ≤ (a.q * b.q).natDegree + f.natDegree := Polynomial.natDegree_mul_le
            _ ≤ (a.q.natDegree + b.q.natDegree) + f.natDegree :=
                Nat.add_le_add_right Polynomial.natDegree_mul_le _
            _ ≤ ((m - 3) + (n - 3)) + 6 := by omega
            _ = m + n := by omega
  · intro hmn
    have hm : m < 3 := by omega
    have hn : n < 3 := by omega
    simp [hg₁.2.1 hm, hg₂.2.1 hn]
  · intro hmn
    refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
    · by_cases hq2 : b.q = 0
      · simp [hq2]
      · have hn3 : 3 ≤ n := by by_contra h; exact hq2 (hg₂.2.1 (by omega))
        have h2 := hg₂.2.2 hn3
        calc (a.p * b.q).natDegree
            ≤ a.p.natDegree + b.q.natDegree := Polynomial.natDegree_mul_le
          _ ≤ m + (n - 3) := Nat.add_le_add hg₁.1 h2
          _ = m + n - 3 := by omega
    · by_cases hq1 : a.q = 0
      · simp [hq1]
      · have hm3 : 3 ≤ m := by by_contra h; exact hq1 (hg₁.2.1 (by omega))
        have h1 := hg₁.2.2 hm3
        calc (a.q * b.p).natDegree
            ≤ a.q.natDegree + b.p.natDegree := Polynomial.natDegree_mul_le
          _ ≤ (m - 3) + n := Nat.add_le_add h1 hg₂.1
          _ = m + n - 3 := by omega

/-- Hensel lifting: for `f(a) = b^2` with `2 ≠ 0` and `b ≠ 0`, construct `s ∈ k[X]` with
`s(a) = b` and `(X - a)^n ∣ s^2 - f`. -/
lemma exists_hensel_sqrt (hchar : (2 : k) ≠ 0) (f : Polynomial k) (a b : k)
    (hb : b ≠ 0) (hfa : f.eval a = b ^ 2) (n : ℕ) :
    ∃ s : Polynomial k, s.eval a = b ∧ (Polynomial.X - Polynomial.C a) ^ n ∣ (s ^ 2 - f) := by
  induction n with
  | zero =>
    exact ⟨Polynomial.C b, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨s, hsa, ⟨r, hr⟩⟩ := ih
    let c : k := r.eval a / (2 * b)
    let s' : Polynomial k := s - Polynomial.C c * (Polynomial.X - Polynomial.C a) ^ n
    refine ⟨s', ?_, ?_⟩
    · by_cases hn : n = 0
      · subst hn
        have hr0 : r.eval a = 0 := by
          have := congr_arg (Polynomial.eval a) hr
          simp [hsa, hfa] at this
          exact this.symm
        simp [s', c, hr0, hsa]
      · simp [s', hsa, zero_pow hn]
    · have h2b : (2 : k) * b ≠ 0 := mul_ne_zero hchar hb
      have hexp : s' ^ 2 - f =
          (Polynomial.X - Polynomial.C a) ^ n *
            (r - Polynomial.C (2 * c) * s +
              Polynomial.C (c ^ 2) * (Polynomial.X - Polynomial.C a) ^ n) := by
        have h1 : s' ^ 2 - f = (s ^ 2 - f) -
            Polynomial.C (2 * c) * s * (Polynomial.X - Polynomial.C a) ^ n +
            Polynomial.C (c ^ 2) * ((Polynomial.X - Polynomial.C a) ^ n) ^ 2 := by
          dsimp only [s']
          simp only [map_mul, map_ofNat, sq]
          ring
        rw [h1, hr]
        ring
      rw [hexp, pow_succ]
      apply mul_dvd_mul_left
      rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot]
      by_cases hn : n = 0
      · subst hn
        have hr0 : r.eval a = 0 := by
          have := congr_arg (Polynomial.eval a) hr
          simp [hsa, hfa] at this
          exact this.symm
        simp [c, hr0]
      · simp [hsa, zero_pow hn]
        have h2c : (2 : k) * c * b = r.eval a := by
          dsimp only [c]
          calc (2 : k) * (r.eval a / (2 * b)) * b
              = (r.eval a / (2 * b)) * (2 * b) := by ring
            _ = r.eval a := div_mul_cancel₀ _ h2b
        rw [h2c, sub_self]

lemma pointIdeal_eq_nonWeierstrass (hchar : (2 : k) ≠ 0) (f : Polynomial k) (a b : k)
    (hb : b ≠ 0) (n : ℕ) (s : Polynomial k)
    (hsa : s.eval a = b) (hsf : (Polynomial.X - Polynomial.C a) ^ n ∣ (s ^ 2 - f))
    (g : HyperellipticCoordRing f) :
    g ∈ pointIdeal f a (-b) ^ n ↔
      (Polynomial.X - Polynomial.C a) ^ n ∣ ((coordEquiv f g).p - (coordEquiv f g).q * s) := by
  let I : Ideal (Polynomial k) := Ideal.span {(Polynomial.X - Polynomial.C a) ^ n}
  let ψ : QR f →+* Polynomial k ⧸ I :=
    { toFun := fun u => Ideal.Quotient.mk I (u.p - u.q * s)
      map_one' := by simp [qr_one_p, qr_one_q]
      map_mul' := fun u₁ u₂ => by
        rw [← map_mul, Ideal.Quotient.eq]
        rw [qr_mul_p, qr_mul_q]
        have hdiff : u₁.p * u₂.p + u₁.q * u₂.q * f - (u₁.p * u₂.q + u₁.q * u₂.p) * s -
            (u₁.p - u₁.q * s) * (u₂.p - u₂.q * s) = -(u₁.q * u₂.q * (s ^ 2 - f)) := by ring
        rw [hdiff]
        exact neg_mem (Ideal.mul_mem_left I _ (Ideal.mem_span_singleton.mpr hsf))
      map_zero' := by simp [qr_zero_p, qr_zero_q]
      map_add' := fun u₁ u₂ => by
        rw [← map_add]
        congr 1
        rw [qr_add_p, qr_add_q]
        ring }
  let φ : HyperellipticCoordRing f →+* Polynomial k ⧸ I := ψ.comp (coordEquiv f).toRingHom
  constructor
  · intro hg
    have hmap : pointIdeal f a (-b) ≤
        (Ideal.span {Ideal.Quotient.mk I (Polynomial.X - Polynomial.C a)}).comap φ := by
      rw [pointIdeal, Ideal.span_le]
      intro u hu
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
      rcases hu with rfl | rfl
      · rw [SetLike.mem_coe, Ideal.mem_comap]
        have h1 : φ (coordX f - algebraMap k _ a) = Ideal.Quotient.mk I (Polynomial.X - Polynomial.C a) := by
          simp [φ, ψ, coordEquiv_coordX, qr_algebraMap, qr_sub_p, qr_sub_q]
        rw [h1]
        exact Ideal.subset_span rfl
      · rw [SetLike.mem_coe, Ideal.mem_comap]
        have h1 : φ (coordY f - algebraMap k _ (-b)) = Ideal.Quotient.mk I (Polynomial.C b - s) := by
          simp [φ, ψ, coordEquiv_coordY, qr_algebraMap, qr_add_p, qr_add_q]
        rw [h1]
        have hdvd : Polynomial.X - Polynomial.C a ∣ Polynomial.C b - s := by
          rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot]
          simp [hsa]
        obtain ⟨r, hr⟩ := hdvd
        rw [hr, map_mul]
        exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
    have hpow : pointIdeal f a (-b) ^ n ≤
        (Ideal.span {Ideal.Quotient.mk I (Polynomial.X - Polynomial.C a)} ^ n).comap φ := by
      rw [← Ideal.map_le_iff_le_comap, Ideal.map_pow]
      exact Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.mpr hmap) n
    have hmem := hpow hg
    rw [Ideal.mem_comap, Ideal.span_singleton_pow, ← map_pow] at hmem
    have hzero : Ideal.Quotient.mk I ((Polynomial.X - Polynomial.C a) ^ n) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
    rw [hzero, Ideal.span_singleton_zero, Ideal.mem_bot] at hmem
    exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hmem)
  · intro hdvd
    obtain ⟨r, hr⟩ := hdvd
    have hg_eq : g = Polynomial.aeval (coordX f) (coordEquiv f g).q *
        (coordY f + Polynomial.aeval (coordX f) s) +
        (coordX f - algebraMap k _ a) ^ n * Polynomial.aeval (coordX f) r := by
      apply (coordEquiv f).injective
      rw [map_add, map_mul, map_mul, map_pow, map_sub, map_add,
        coordEquiv_coordX, coordEquiv_coordY, coordEquiv_aeval_X, coordEquiv_aeval_X,
        coordEquiv_aeval_X, AlgEquiv.commutes, qr_algebraMap]
      have hpowX : ∀ m : ℕ, (⟨Polynomial.X, 0⟩ - ⟨Polynomial.C a, 0⟩ : QR f) ^ m =
          ⟨(Polynomial.X - Polynomial.C a) ^ m, 0⟩ := by
        intro m
        have hsub : (⟨Polynomial.X, 0⟩ - ⟨Polynomial.C a, 0⟩ : QR f) = ⟨Polynomial.X - Polynomial.C a, 0⟩ := by
          apply QR.ext <;> simp [qr_sub_p, qr_sub_q]
        rw [hsub]
        induction m with
        | zero => apply QR.ext <;> simp [qr_one_p, qr_one_q]
        | succ m ih =>
          rw [pow_succ, ih, pow_succ]
          apply QR.ext <;> simp [qr_mul_p, qr_mul_q]
      rw [hpowX n]
      apply QR.ext
      · simp only [qr_add_p, qr_mul_p, mul_zero, zero_mul, add_zero, zero_add]
        rw [← hr]; ring
      · simp [qr_add_q, qr_mul_q]
    rw [hg_eq]
    refine Ideal.add_mem _ (Ideal.mul_mem_left _ _ ?_) (Ideal.mul_mem_right _ _ ?_)
    · -- Show `coordY f + aeval (coordX f) s ∈ pointIdeal f a (-b) ^ n`
      have hprod : (coordY f + Polynomial.aeval (coordX f) s) *
          (coordY f - Polynomial.aeval (coordX f) s) ∈ pointIdeal f a (-b) ^ n := by
        obtain ⟨t, ht⟩ := hsf
        have heq : (coordY f + Polynomial.aeval (coordX f) s) *
            (coordY f - Polynomial.aeval (coordX f) s) =
            -(coordX f - algebraMap k _ a) ^ n * Polynomial.aeval (coordX f) t := by
          have h1 : (coordY f + Polynomial.aeval (coordX f) s) *
              (coordY f - Polynomial.aeval (coordX f) s) =
              -(Polynomial.aeval (coordX f) (s ^ 2 - f)) := by
            rw [map_sub, map_pow, ← coordY_sq]
            ring
          rw [h1, ht, map_mul, map_pow, map_sub, Polynomial.aeval_X, Polynomial.aeval_C]
          ring
        rw [heq]
        exact Ideal.mul_mem_right _ _ (neg_mem (Ideal.pow_mem_pow
          (Ideal.subset_span (Set.mem_insert _ _)) n))
      have h2b : (2 : k) * b ≠ 0 := mul_ne_zero hchar hb
      have hdiv : Polynomial.X - Polynomial.C a ∣ (s + Polynomial.C b - Polynomial.C (2 * b)) := by
        rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot]
        simp [hsa]; ring
      obtain ⟨w, hw⟩ := hdiv
      let v : HyperellipticCoordRing f :=
        algebraMap k _ (-(2 * b))⁻¹ *
          ((coordX f - algebraMap k _ a) * Polynomial.aeval (coordX f) w -
            (coordY f - algebraMap k _ (-b)))
      have hv_mem : v ∈ pointIdeal f a (-b) := by
        apply Ideal.mul_mem_left
        apply Ideal.sub_mem
        · exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert _ _))
        · exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
      have hcop : IsCoprime (coordY f - Polynomial.aeval (coordX f) s) v := by
        refine ⟨algebraMap k _ (-(2 * b))⁻¹, 1, ?_⟩
        rw [one_mul]
        have hs_eq : Polynomial.aeval (coordX f) s =
            algebraMap k _ b + (coordX f - algebraMap k _ a) * Polynomial.aeval (coordX f) w := by
          have h1 : s = Polynomial.C b + (Polynomial.X - Polynomial.C a) * w := by
            have h3 : Polynomial.C (2 * b) = Polynomial.C b + Polynomial.C b := by rw [← map_add]; congr 1; ring
            rw [h3] at hw
            rw [← hw]; ring
          conv_lhs => rw [h1]
          rw [map_add, map_mul, map_sub, Polynomial.aeval_C, Polynomial.aeval_X, Polynomial.aeval_C]
        dsimp only [v]
        rw [hs_eq, map_neg]
        have hinv : algebraMap k (HyperellipticCoordRing f) (-(2 * b))⁻¹ *
            algebraMap k (HyperellipticCoordRing f) (-(2 * b)) = 1 := by
          rw [← map_mul, inv_mul_cancel₀ (neg_ne_zero.mpr h2b), map_one]
        calc algebraMap k _ (-(2 * b))⁻¹ *
              (coordY f - (algebraMap k _ b + (coordX f - algebraMap k _ a) * Polynomial.aeval (coordX f) w)) +
            algebraMap k _ (-(2 * b))⁻¹ *
              ((coordX f - algebraMap k _ a) * Polynomial.aeval (coordX f) w -
                (coordY f - -algebraMap k _ b))
            = algebraMap k _ (-(2 * b))⁻¹ * algebraMap k _ (-(2 * b)) := by
              rw [map_neg, map_mul, map_ofNat]; ring
          _ = 1 := hinv
      obtain ⟨A, B, hAB⟩ := hcop.pow_right (n := n)
      have hmul := congr_arg (fun z => (coordY f + Polynomial.aeval (coordX f) s) * z) hAB
      rw [mul_one, mul_add] at hmul
      rw [← hmul]
      refine Ideal.add_mem _ ?_ ?_
      · have hre : (coordY f + Polynomial.aeval (coordX f) s) * (A * (coordY f - Polynomial.aeval (coordX f) s)) =
            A * ((coordY f + Polynomial.aeval (coordX f) s) * (coordY f - Polynomial.aeval (coordX f) s)) := by
          ring
        rw [hre]
        exact Ideal.mul_mem_left _ _ hprod
      · exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow hv_mem n))
    · exact Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_insert _ _)) n

lemma pointIdeal_eq_Weierstrass (f : Polynomial k) (a : k)
    (hfa : f.eval a = 0) (hsmooth : ¬ ((Polynomial.X - Polynomial.C a) ^ 2 ∣ f))
    (n : ℕ) (g : HyperellipticCoordRing f) :
    g ∈ pointIdeal f a 0 ^ n ↔
      (Polynomial.X - Polynomial.C a) ^ ((n + 1) / 2) ∣ (coordEquiv f g).p ∧
      (Polynomial.X - Polynomial.C a) ^ (n / 2) ∣ (coordEquiv f g).q := by
  have hdiv1 : Polynomial.X - Polynomial.C a ∣ f := Polynomial.dvd_iff_isRoot.mpr hfa
  obtain ⟨r, hr⟩ := hdiv1
  have hra : r.eval a ≠ 0 := by
    intro hr0
    have hdiv2 : Polynomial.X - Polynomial.C a ∣ r := Polynomial.dvd_iff_isRoot.mpr hr0
    obtain ⟨t, ht⟩ := hdiv2
    apply hsmooth
    exact ⟨t, by rw [hr, ht]; ring⟩
  constructor
  · intro hg
    induction n generalizing g with
    | zero => simp
    | succ n ih =>
      have hg' : g ∈ pointIdeal f a 0 ^ n * pointIdeal f a 0 := by
        rwa [← pow_succ (pointIdeal f a 0) n]
      refine Submodule.mul_induction_on hg' ?_ ?_
      · intro u₁ hu₁ u₂ hu₂
        obtain ⟨hp1, hq1⟩ := ih u₁ hu₁
        have hu₂_char : (Polynomial.X - Polynomial.C a) ∣ (coordEquiv f u₂).p := by
          let ev : HyperellipticCoordRing f →+* k :=
            { toFun := fun v => (coordEquiv f v).p.eval a
              map_one' := by simp [qr_one_p]
              map_mul' := fun v₁ v₂ => by simp [qr_mul_p, hfa]
              map_zero' := by simp [qr_zero_p]
              map_add' := fun v₁ v₂ => by simp [qr_add_p] }
          have hle : pointIdeal f a 0 ≤ RingHom.ker ev := by
            rw [pointIdeal, Ideal.span_le]
            intro v hv
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
            rcases hv with rfl | rfl
            · change ((coordEquiv f (coordX f - algebraMap k _ a)).p).eval a = 0
              simp [coordEquiv_coordX, qr_algebraMap, qr_sub_p]
            · change ((coordEquiv f (coordY f - algebraMap k _ 0)).p).eval a = 0
              simp [coordEquiv_coordY]
          exact Polynomial.dvd_iff_isRoot.mpr (hle hu₂)
        rw [map_mul, qr_mul_p, qr_mul_q]
        constructor
        · apply dvd_add
          · have h1 := mul_dvd_mul hp1 hu₂_char
            rw [← pow_succ] at h1
            exact dvd_trans (pow_dvd_pow _ (by omega)) h1
          · have h1 : (Polynomial.X - Polynomial.C a) ^ (n / 2 + 1) ∣
                (coordEquiv f u₁).q * (coordEquiv f u₂).q * f := by
              rw [pow_succ]
              exact mul_dvd_mul (dvd_mul_of_dvd_left hq1 _) ⟨r, hr⟩
            exact dvd_trans (pow_dvd_pow _ (by omega)) h1
        · apply dvd_add
          · exact dvd_trans (pow_dvd_pow _ (by omega)) (dvd_mul_of_dvd_left hp1 _)
          · have h1 : (Polynomial.X - Polynomial.C a) ^ (n / 2 + 1) ∣
                (coordEquiv f u₁).q * (coordEquiv f u₂).p := by
              rw [pow_succ]
              exact mul_dvd_mul hq1 hu₂_char
            exact dvd_trans (pow_dvd_pow _ (by omega)) h1
      · intro u₁ u₂ h₁ h₂
        rw [map_add, qr_add_p, qr_add_q]
        exact ⟨dvd_add h₁.1 h₂.1, dvd_add h₁.2 h₂.2⟩
  · rintro ⟨hp, hq⟩
    -- First show `coordX f - algebraMap k _ a ∈ pointIdeal f a 0 ^ 2`
    have hx_mem2 : coordX f - algebraMap k _ a ∈ pointIdeal f a 0 ^ 2 := by
      have hdivr : Polynomial.X - Polynomial.C a ∣ (r - Polynomial.C (r.eval a)) := by
        rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot]; simp
      obtain ⟨w, hw⟩ := hdivr
      have hr_eq : Polynomial.aeval (coordX f) r =
          algebraMap k _ (r.eval a) + (coordX f - algebraMap k _ a) * Polynomial.aeval (coordX f) w := by
        have h1 : r = Polynomial.C (r.eval a) + (Polynomial.X - Polynomial.C a) * w := by
          rw [← hw]; ring
        conv_lhs => rw [h1]
        rw [map_add, map_mul, map_sub, Polynomial.aeval_C, Polynomial.aeval_X, Polynomial.aeval_C]
      have hsq : coordY f ^ 2 = (coordX f - algebraMap k _ a) * Polynomial.aeval (coordX f) r := by
        rw [coordY_sq, hr, map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C]
      have hlin : algebraMap k _ (r.eval a) * (coordX f - algebraMap k _ a) =
          coordY f ^ 2 - (coordX f - algebraMap k _ a) ^ 2 * Polynomial.aeval (coordX f) w := by
        rw [hsq, hr_eq]; ring
      have hmem_scaled : algebraMap k _ (r.eval a) * (coordX f - algebraMap k _ a) ∈ pointIdeal f a 0 ^ 2 := by
        rw [hlin]
        refine Ideal.sub_mem _ ?_ (Ideal.mul_mem_right _ _ ?_)
        · have hy : coordY f ∈ pointIdeal f a 0 := by
            have h : coordY f - algebraMap k _ 0 ∈ pointIdeal f a 0 :=
              Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
            rwa [map_zero, sub_zero] at h
          exact Ideal.pow_mem_pow hy 2
        · exact Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_insert _ _)) 2
      have hinv : algebraMap k (HyperellipticCoordRing f) (r.eval a)⁻¹ *
          (algebraMap k _ (r.eval a) * (coordX f - algebraMap k _ a)) = coordX f - algebraMap k _ a := by
        rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hra, map_one, one_mul]
      rw [← hinv]
      exact Ideal.mul_mem_left _ _ hmem_scaled
    have hg_eq : g = Polynomial.aeval (coordX f) (coordEquiv f g).p +
        Polynomial.aeval (coordX f) (coordEquiv f g).q * coordY f :=
      (qrToCoord_coordToQR f g).symm
    rw [hg_eq]
    obtain ⟨p', hp'⟩ := hp
    obtain ⟨q', hq'⟩ := hq
    rw [hp', hq', map_mul, map_mul, map_pow, map_pow, map_sub, Polynomial.aeval_X, Polynomial.aeval_C]
    refine Ideal.add_mem _ (Ideal.mul_mem_right _ _ ?_) ?_
    · have h1 : (coordX f - algebraMap k _ a) ^ ((n + 1) / 2) ∈ pointIdeal f a 0 ^ (2 * ((n + 1) / 2)) := by
        have hpm : pointIdeal f a 0 ^ (2 * ((n + 1) / 2)) = (pointIdeal f a 0 ^ 2) ^ ((n + 1) / 2) :=
          pow_mul (pointIdeal f a 0) 2 ((n + 1) / 2)
        rw [hpm]
        exact Ideal.pow_mem_pow hx_mem2 ((n + 1) / 2)
      exact Ideal.pow_le_pow_right (by omega) h1
    · have h1 : (coordX f - algebraMap k _ a) ^ (n / 2) ∈ pointIdeal f a 0 ^ (2 * (n / 2)) := by
        have hpm : pointIdeal f a 0 ^ (2 * (n / 2)) = (pointIdeal f a 0 ^ 2) ^ (n / 2) :=
          pow_mul (pointIdeal f a 0) 2 (n / 2)
        rw [hpm]
        exact Ideal.pow_mem_pow hx_mem2 (n / 2)
      have hy : coordY f ∈ pointIdeal f a 0 := by
        have h : coordY f - algebraMap k _ 0 ∈ pointIdeal f a 0 :=
          Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
        rwa [map_zero, sub_zero] at h
      have hre : (coordX f - algebraMap k _ a) ^ (n / 2) * Polynomial.aeval (coordX f) q' * coordY f =
          Polynomial.aeval (coordX f) q' * ((coordX f - algebraMap k _ a) ^ (n / 2) * coordY f) := by ring
      rw [hre]
      apply Ideal.mul_mem_left
      have hmul : (coordX f - algebraMap k _ a) ^ (n / 2) * coordY f ∈
          pointIdeal f a 0 ^ (2 * (n / 2) + 1) := by
        have hps : pointIdeal f a 0 ^ (2 * (n / 2) + 1) =
            pointIdeal f a 0 ^ (2 * (n / 2)) * pointIdeal f a 0 :=
          pow_succ (pointIdeal f a 0) (2 * (n / 2))
        rw [hps]
        exact Ideal.mul_mem_mul h1 hy
      exact Ideal.pow_le_pow_right (by omega) hmul

end ConcreteModel

/-! ## Section 2: Case 1 (`D = 2K`, the 2nd Veronese of the canonical ring) -/

section Case1

variable {k : Type*} [Field k]

lemma case1Map_X0 (f : Polynomial k) :
    case1Map f (MvPolynomial.X 0) = Polynomial.X := by
  simp [case1Map]

lemma case1Map_X1 (f : Polynomial k) :
    case1Map f (MvPolynomial.X 1) = Polynomial.C (coordX f) * Polynomial.X := by
  simp [case1Map]

lemma case1Map_X2 (f : Polynomial k) :
    case1Map f (MvPolynomial.X 2) = Polynomial.C (coordX f ^ 2) * Polynomial.X := by
  simp [case1Map]

lemma case1Map_X3 (f : Polynomial k) :
    case1Map f (MvPolynomial.X 3) = Polynomial.C (coordY f) * Polynomial.X ^ 2 := by
  simp [case1Map]

lemma case1Map_X4 (f : Polynomial k) :
    case1Map f (MvPolynomial.X 4) = Polynomial.C (coordX f * coordY f) * Polynomial.X ^ 2 := by
  simp [case1Map]

lemma poly_eq_sum_six {f : Polynomial k} (hf_monic : f.Monic) (hf_deg : f.natDegree = 6) :
    f = Polynomial.X ^ 6 +
      Polynomial.C (f.coeff 5) * Polynomial.X ^ 5 +
      Polynomial.C (f.coeff 4) * Polynomial.X ^ 4 +
      Polynomial.C (f.coeff 3) * Polynomial.X ^ 3 +
      Polynomial.C (f.coeff 2) * Polynomial.X ^ 2 +
      Polynomial.C (f.coeff 1) * Polynomial.X +
      Polynomial.C (f.coeff 0) := by
  ext n
  have h6 : f.coeff 6 = 1 := by
    rw [← hf_deg]
    exact hf_monic.leadingCoeff
  have hgt : ∀ m > 6, f.coeff m = 0 := fun m hm =>
    Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  rcases n with _ | _ | _ | _ | _ | _ | _ | n <;> simp [h6, hgt]

lemma case1Map_cubic {f : Polynomial k} (hf_monic : f.Monic) (hf_deg : f.natDegree = 6) :
    case1Map f (case1Cubic f) = Polynomial.C (Polynomial.aeval (coordX f) f) * Polynomial.X ^ 3 := by
  unfold case1Cubic
  simp only [map_add, map_mul, map_pow, case1Map_X0, case1Map_X1, case1Map_X2]
  have hfa : Polynomial.aeval (coordX f) f =
      coordX f ^ 6 +
      algebraMap k _ (f.coeff 5) * coordX f ^ 5 +
      algebraMap k _ (f.coeff 4) * coordX f ^ 4 +
      algebraMap k _ (f.coeff 3) * coordX f ^ 3 +
      algebraMap k _ (f.coeff 2) * coordX f ^ 2 +
      algebraMap k _ (f.coeff 1) * coordX f +
      algebraMap k _ (f.coeff 0) := by
    have h1 := congr_arg (Polynomial.aeval (coordX f)) (poly_eq_sum_six hf_monic hf_deg)
    simpa only [map_add, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C] using h1
  rw [hfa]
  simp only [Polynomial.C_add, Polynomial.C_mul, Polynomial.C_pow]
  have hC : ∀ c : k, (case1Map f) (MvPolynomial.C c) =
      Polynomial.C (algebraMap k (HyperellipticCoordRing f) c) := fun c => by
    unfold case1Map
    rw [MvPolynomial.aeval_C]
    rfl
  simp only [hC]
  ring

lemma case1Ideal_le_ker {f : Polynomial k} (hf_monic : f.Monic) (hf_deg : f.natDegree = 6) :
    case1Ideal f ≤ RingHom.ker (case1Map f).toRingHom := by
  rw [case1Ideal, Ideal.span_le]
  intro p hp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · change case1Map f _ = 0
    simp only [map_sub, map_mul, map_pow, case1Map_X0, case1Map_X1, case1Map_X2]; ring
  · change case1Map f _ = 0
    simp only [map_sub, map_mul, case1Map_X0, case1Map_X1, case1Map_X3, case1Map_X4]; ring
  · change case1Map f _ = 0
    simp only [map_sub, map_mul, case1Map_X1, case1Map_X2, case1Map_X3, case1Map_X4,
      Polynomial.C_pow]; ring
  · change case1Map f _ = 0
    rw [map_sub, map_pow, map_mul, case1Map_X3, case1Map_X0, case1Map_cubic hf_monic hf_deg,
      ← coordY_sq, Polynomial.C_pow]; ring
  · change case1Map f _ = 0
    rw [map_sub, map_mul, map_mul, case1Map_X3, case1Map_X4, case1Map_X1,
      case1Map_cubic hf_monic hf_deg, ← coordY_sq, Polynomial.C_mul, Polynomial.C_pow]; ring
  · change case1Map f _ = 0
    rw [map_sub, map_pow, map_mul, case1Map_X4, case1Map_X2, case1Map_cubic hf_monic hf_deg,
      ← coordY_sq]
    simp only [Polynomial.C_mul, Polynomial.C_pow]
    ring

lemma case1Map_conic (f : Polynomial k) :
    case1Map f (MvPolynomial.X 0 * MvPolynomial.X 2 - MvPolynomial.X 1 ^ 2) = 0 := by
  simp only [map_sub, map_mul, map_pow, case1Map_X0, case1Map_X1, case1Map_X2]
  ring

lemma case1Map_mem_carrier {f : Polynomial k} (hf_deg : f.natDegree = 6)
    (P : MvPolynomial (Fin 5) k) :
    case1Map f P ∈ gradedSectionCarrier f (H0_2K f) := by
  have hmul : ∀ p q : Polynomial (HyperellipticCoordRing f),
      p ∈ gradedSectionCarrier f (H0_2K f) → q ∈ gradedSectionCarrier f (H0_2K f) →
      p * q ∈ gradedSectionCarrier f (H0_2K f) := by
    intro p q hp hq n
    rw [Polynomial.coeff_mul]
    refine Submodule.sum_mem _ (fun ij hij => ?_)
    have hsum : ij.1 + ij.2 = n := Finset.mem_antidiagonal.mp hij
    have h1 := degBound_mul_mem hf_deg (hp ij.1) (hq ij.2)
    have heq : 2 * ij.1 + 2 * ij.2 = 2 * n := by omega
    rwa [heq] at h1
  induction P using MvPolynomial.induction_on with
  | C c =>
    intro n
    have hC : case1Map f (MvPolynomial.C c) =
        Polynomial.C (algebraMap k (HyperellipticCoordRing f) c) := by
      unfold case1Map; rw [MvPolynomial.aeval_C]; rfl
    rw [hC]
    by_cases hn : n = 0
    · subst hn
      rw [Polynomial.coeff_C_zero, H0_2K, mem_degBound_iff, AlgEquiv.commutes, qr_algebraMap]
      exact ⟨by simp, fun _ => rfl, fun h => by omega⟩
    · rw [Polynomial.coeff_C_of_ne_zero hn]
      exact Submodule.zero_mem _
  | add p q hp hq =>
    intro n
    rw [map_add, Polynomial.coeff_add]
    exact Submodule.add_mem _ (hp n) (hq n)
  | mul_X p i hp =>
    rw [map_mul]
    apply hmul _ _ hp
    fin_cases i
    · intro n
      change ((case1Map f) (MvPolynomial.X 0)).coeff n ∈ H0_2K f n
      rw [case1Map_X0, Polynomial.coeff_X]
      split_ifs with hn
      · subst hn; rw [H0_2K, mem_degBound_iff, map_one]
        exact ⟨by simp [qr_one_p], fun _ => rfl, fun h => by omega⟩
      · exact Submodule.zero_mem _
    · intro n
      change ((case1Map f) (MvPolynomial.X 1)).coeff n ∈ H0_2K f n
      rw [case1Map_X1, Polynomial.coeff_C_mul_X]
      split_ifs with hn
      · subst hn; rw [H0_2K, mem_degBound_iff, coordEquiv_coordX]
        exact ⟨by simp, fun _ => rfl, fun h => by omega⟩
      · exact Submodule.zero_mem _
    · intro n
      change ((case1Map f) (MvPolynomial.X 2)).coeff n ∈ H0_2K f n
      rw [case1Map_X2, Polynomial.coeff_C_mul_X]
      split_ifs with hn
      · subst hn; rw [H0_2K, mem_degBound_iff, map_pow, coordEquiv_coordX]
        have hsq : (⟨Polynomial.X, 0⟩ : QR f) ^ 2 = ⟨Polynomial.X ^ 2, 0⟩ := by
          rw [sq]; apply QR.ext <;> simp [qr_mul_p, qr_mul_q, sq]
        rw [hsq]
        exact ⟨by simp, fun _ => rfl, fun h => by omega⟩
      · exact Submodule.zero_mem _
    · intro n
      change ((case1Map f) (MvPolynomial.X 3)).coeff n ∈ H0_2K f n
      rw [case1Map_X3, Polynomial.coeff_C_mul_X_pow]
      split_ifs with hn
      · subst hn; rw [H0_2K, mem_degBound_iff, coordEquiv_coordY]
        exact ⟨by simp, fun h => by omega, fun _ => by simp⟩
      · exact Submodule.zero_mem _
    · intro n
      change ((case1Map f) (MvPolynomial.X 4)).coeff n ∈ H0_2K f n
      rw [case1Map_X4, Polynomial.coeff_C_mul_X_pow]
      split_ifs with hn
      · subst hn; rw [H0_2K, mem_degBound_iff, map_mul, coordEquiv_coordX, coordEquiv_coordY]
        have hxy : (⟨Polynomial.X, 0⟩ * ⟨0, 1⟩ : QR f) = ⟨0, Polynomial.X⟩ := by
          apply QR.ext <;> simp [qr_mul_p, qr_mul_q]
        rw [hxy]
        exact ⟨by simp, fun h => by omega, fun _ => by simp⟩
      · exact Submodule.zero_mem _

/-- Weighted degree on `k[u, v, w, a, b]`: `deg(u, v, w) = 1`, `deg(a, b) = 2`. -/
def wdeg5 (m : Fin 5 →₀ ℕ) : ℕ :=
  m 0 + m 1 + m 2 + 2 * m 3 + 2 * m 4

/-- Normal-form `P`-monomial of degree `n` mapping to `x^j U^n` (for `j ≤ 2n`). -/
noncomputable def case1MonP (n j : ℕ) : MvPolynomial (Fin 5) k :=
  if j % 2 = 0 then
    MvPolynomial.X 0 ^ (n - j / 2) * MvPolynomial.X 2 ^ (j / 2)
  else
    MvPolynomial.X 0 ^ (n - 1 - j / 2) * MvPolynomial.X 1 * MvPolynomial.X 2 ^ (j / 2)

/-- Normal-form `Q`-monomial of degree `n ≥ 2` mapping to `x^j y U^n` (for `j ≤ 2n - 3`). -/
noncomputable def case1MonQ (n j : ℕ) : MvPolynomial (Fin 5) k :=
  if j < 2 * n - 3 then
    case1MonP (n - 2) j * MvPolynomial.X 3
  else
    MvPolynomial.X 2 ^ (n - 2) * MvPolynomial.X 4

lemma case1Map_monP (f : Polynomial k) {n j : ℕ} (hj : j ≤ 2 * n) :
    case1Map f (case1MonP n j) = Polynomial.C (coordX f ^ j) * Polynomial.X ^ n := by
  unfold case1MonP
  split_ifs with hpar
  · simp only [map_mul, map_pow, case1Map_X0, case1Map_X2]
    rw [mul_pow (Polynomial.C (coordX f) ^ 2) Polynomial.X (j / 2), ← pow_mul]
    have h1 : Polynomial.X ^ (n - j / 2) * (Polynomial.C (coordX f) ^ (2 * (j / 2)) * Polynomial.X ^ (j / 2)) =
        Polynomial.C (coordX f) ^ (2 * (j / 2)) * (Polynomial.X ^ (n - j / 2) * Polynomial.X ^ (j / 2)) := by ring
    rw [h1, ← pow_add]
    have h2 : 2 * (j / 2) = j := by omega
    have h3 : n - j / 2 + j / 2 = n := by omega
    rw [h2, h3]
  · simp only [map_mul, map_pow, case1Map_X0, case1Map_X1, case1Map_X2]
    rw [mul_pow (Polynomial.C (coordX f) ^ 2) Polynomial.X (j / 2), ← pow_mul]
    have h1 : Polynomial.X ^ (n - 1 - j / 2) * (Polynomial.C (coordX f) * Polynomial.X) *
        (Polynomial.C (coordX f) ^ (2 * (j / 2)) * Polynomial.X ^ (j / 2)) =
        (Polynomial.C (coordX f) * Polynomial.C (coordX f) ^ (2 * (j / 2))) *
          (Polynomial.X ^ (n - 1 - j / 2) * Polynomial.X * Polynomial.X ^ (j / 2)) := by ring
    rw [h1, ← pow_succ', ← pow_succ, ← pow_add]
    have h2 : 2 * (j / 2) + 1 = j := by omega
    have h3 : n - 1 - j / 2 + 1 + j / 2 = n := by omega
    rw [h2, h3]

lemma case1Map_monQ (f : Polynomial k) {n j : ℕ} (hn : 2 ≤ n) (hj : j ≤ 2 * n - 3) :
    case1Map f (case1MonQ n j) = Polynomial.C (coordX f ^ j * coordY f) * Polynomial.X ^ n := by
  unfold case1MonQ
  split_ifs with hlt
  · rw [map_mul, case1Map_monP f (by omega), case1Map_X3]
    have h1 : Polynomial.C (coordX f ^ j) * Polynomial.X ^ (n - 2) *
        (Polynomial.C (coordY f) * Polynomial.X ^ 2) =
        Polynomial.C (coordX f ^ j * coordY f) * (Polynomial.X ^ (n - 2) * Polynomial.X ^ 2) := by
      rw [Polynomial.C_mul]; ring
    rw [h1, ← pow_add]
    have h2 : n - 2 + 2 = n := by omega
    rw [h2]
  · have hj_eq : j = 2 * n - 3 := by omega
    subst hj_eq
    simp only [map_mul, map_pow, case1Map_X2, case1Map_X4]
    rw [mul_pow (Polynomial.C (coordX f) ^ 2) Polynomial.X (n - 2), ← pow_mul]
    have h1 : (Polynomial.C (coordX f) ^ (2 * (n - 2)) * Polynomial.X ^ (n - 2)) *
        (Polynomial.C (coordX f) * Polynomial.C (coordY f) * Polynomial.X ^ 2) =
        (Polynomial.C (coordX f) ^ (2 * (n - 2)) * Polynomial.C (coordX f)) *
          Polynomial.C (coordY f) * (Polynomial.X ^ (n - 2) * Polynomial.X ^ 2) := by ring
    rw [h1, ← pow_succ, ← pow_add]
    have h2 : 2 * (n - 2) + 1 = 2 * n - 3 := by omega
    have h3 : n - 2 + 2 = n := by omega
    rw [h2, h3]

def case1InNF (f : Polynomial k) (n : ℕ) (P : MvPolynomial (Fin 5) k) : Prop :=
  ∃ (cP : Fin (2 * n + 1) → k) (cQ : Fin (2 * n - 2) → k),
    P - ((∑ j : Fin (2 * n + 1), MvPolynomial.C (cP j) * case1MonP n j.val) +
         (if 2 ≤ n then ∑ j : Fin (2 * n - 2), MvPolynomial.C (cQ j) * case1MonQ n j.val else 0)) ∈
      case1Ideal f

lemma case1InNF_add {f : Polynomial k} {n : ℕ} {P Q : MvPolynomial (Fin 5) k}
    (hP : case1InNF f n P) (hQ : case1InNF f n Q) : case1InNF f n (P + Q) := by
  obtain ⟨cP1, cQ1, h1⟩ := hP
  obtain ⟨cP2, cQ2, h2⟩ := hQ
  refine ⟨cP1 + cP2, cQ1 + cQ2, ?_⟩
  have hsum := Ideal.add_mem (case1Ideal f) h1 h2
  convert hsum using 1
  simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
  split_ifs <;> ring

lemma case1InNF_C_mul {f : Polynomial k} {n : ℕ} (c : k) {P : MvPolynomial (Fin 5) k}
    (hP : case1InNF f n P) : case1InNF f n (MvPolynomial.C c * P) := by
  obtain ⟨cP, cQ, h⟩ := hP
  refine ⟨fun j => c * cP j, fun j => c * cQ j, ?_⟩
  have hmul := Ideal.mul_mem_left (case1Ideal f) (MvPolynomial.C c) h
  convert hmul using 1
  simp only [map_mul, mul_assoc, ← Finset.mul_sum]
  split_ifs <;> ring

lemma case1_uvw_mod (f : Polynomial k) (a b c : ℕ) :
    MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b * MvPolynomial.X 2 ^ c -
      case1MonP (a + b + c) (b + 2 * c) ∈ case1Ideal f := by
  have hrel : MvPolynomial.X 0 * MvPolynomial.X 2 - MvPolynomial.X 1 ^ 2 ∈ case1Ideal f :=
    Ideal.subset_span (Set.mem_insert _ _)
  induction b using Nat.strong_induction_on generalizing a c with
  | _ b ih =>
    by_cases hb : b < 2
    · rcases b with _ | _ | b
      · unfold case1MonP
        have hpar : (0 + 2 * c) % 2 = 0 := by omega
        have h1 : a + 0 + c - (0 + 2 * c) / 2 = a := by omega
        have h2 : (0 + 2 * c) / 2 = c := by omega
        rw [if_pos hpar, h1, h2]; simp
      · unfold case1MonP
        have hpar : ¬ (1 + 2 * c) % 2 = 0 := by omega
        have h1 : a + 1 + c - 1 - (1 + 2 * c) / 2 = a := by omega
        have h2 : (1 + 2 * c) / 2 = c := by omega
        rw [if_neg hpar, h1, h2]; simp
      · omega
    · have hb2 : (MvPolynomial.X 1 : MvPolynomial (Fin 5) k) ^ b =
          MvPolynomial.X 1 ^ (b - 2) * MvPolynomial.X 1 ^ 2 := by
        rw [← pow_add, Nat.sub_add_cancel (by omega)]
      have hstep : MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b * MvPolynomial.X 2 ^ c -
          MvPolynomial.X 0 ^ (a + 1) * MvPolynomial.X 1 ^ (b - 2) * MvPolynomial.X 2 ^ (c + 1) ∈
          case1Ideal f := by
        have heq : (MvPolynomial.X 0 : MvPolynomial (Fin 5) k) ^ a * MvPolynomial.X 1 ^ b * MvPolynomial.X 2 ^ c -
            MvPolynomial.X 0 ^ (a + 1) * MvPolynomial.X 1 ^ (b - 2) * MvPolynomial.X 2 ^ (c + 1) =
            -(MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ (b - 2) * MvPolynomial.X 2 ^ c) *
              (MvPolynomial.X 0 * MvPolynomial.X 2 - MvPolynomial.X 1 ^ 2) := by
          rw [hb2]; ring
        rw [heq]
        exact Ideal.mul_mem_left _ _ hrel
      have hrec := ih (b - 2) (by omega) (a + 1) (c + 1)
      have hn1 : a + 1 + (b - 2) + (c + 1) = a + b + c := by omega
      have hn2 : (b - 2) + 2 * (c + 1) = b + 2 * c := by omega
      rw [hn1, hn2] at hrec
      have hadd := Ideal.add_mem (case1Ideal f) hstep hrec
      convert hadd using 1
      ring

lemma case1_monomial_nf (f : Polynomial k) (a b c d e : ℕ) :
    case1InNF f (a + b + c + 2 * d + 2 * e)
      (MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b * MvPolynomial.X 2 ^ c *
       MvPolynomial.X 3 ^ d * MvPolynomial.X 4 ^ e) := by
  generalize hde : d + e = s
  induction s using Nat.strong_induction_on generalizing a b c d e with
  | _ s ih =>
    by_cases hs0 : s = 0
    · have hd0 : d = 0 := by omega
      have he0 : e = 0 := by omega
      subst hd0; subst he0
      have hmod := case1_uvw_mod f a b c
      set n := a + b + c + 2 * 0 + 2 * 0
      let j0 : Fin (2 * n + 1) := ⟨b + 2 * c, by omega⟩
      refine ⟨fun j => if j = j0 then 1 else 0, 0, ?_⟩
      simp only [Pi.zero_apply, map_zero, zero_mul, Finset.sum_const_zero, ite_self, add_zero]
      have hsum : (∑ j : Fin (2 * n + 1), MvPolynomial.C (if j = j0 then (1 : k) else 0) * case1MonP n j.val) =
          case1MonP (a + b + c) (b + 2 * c) := by
        rw [Finset.sum_eq_single j0]
        · simp [j0, n]
        · intro j _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_univ j0) h
      rw [hsum]
      simpa using hmod
    · by_cases hs1 : s = 1
      · by_cases hd1 : d = 1
        · have he0 : e = 0 := by omega
          subst hd1; subst he0
          set n := a + b + c + 2 * 1 + 2 * 0
          have hn2 : 2 ≤ n := by omega
          have hmod := case1_uvw_mod f a b c
          have hmul : (MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b * MvPolynomial.X 2 ^ c -
              case1MonP (a + b + c) (b + 2 * c)) * MvPolynomial.X 3 ∈ case1Ideal f :=
            Ideal.mul_mem_right _ _ hmod
          let j0 : Fin (2 * n - 2) := ⟨b + 2 * c, by omega⟩
          refine ⟨0, fun j => if j = j0 then 1 else 0, ?_⟩
          simp only [Pi.zero_apply, map_zero, zero_mul, Finset.sum_const_zero, zero_add, if_pos hn2]
          have hsum : (∑ j : Fin (2 * n - 2), MvPolynomial.C (if j = j0 then (1 : k) else 0) * case1MonQ n j.val) =
              case1MonP (a + b + c) (b + 2 * c) * MvPolynomial.X 3 := by
            rw [Finset.sum_eq_single j0]
            · unfold case1MonQ
              have hlt : b + 2 * c < 2 * n - 3 := by omega
              have hsub : n - 2 = a + b + c := by omega
              simp [j0, hlt, hsub]
            · intro j _ hne; simp [hne]
            · intro h; exact absurd (Finset.mem_univ j0) h
          rw [hsum]
          convert hmul using 1
          ring
        · have hd0 : d = 0 := by omega
          have he1 : e = 1 := by omega
          subst hd0; subst he1
          by_cases ha : 0 < a
          · have hrel : MvPolynomial.X 1 * MvPolynomial.X 3 - MvPolynomial.X 0 * MvPolynomial.X 4 ∈ case1Ideal f :=
              Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
            have ha' : (MvPolynomial.X 0 : MvPolynomial (Fin 5) k) ^ a =
                MvPolynomial.X 0 ^ (a - 1) * MvPolynomial.X 0 := by
              rw [← pow_succ, Nat.sub_add_cancel ha]
            have hdiff : MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b * MvPolynomial.X 2 ^ c *
                MvPolynomial.X 3 ^ 0 * MvPolynomial.X 4 ^ 1 -
                MvPolynomial.X 0 ^ (a - 1) * MvPolynomial.X 1 ^ (b + 1) * MvPolynomial.X 2 ^ c *
                MvPolynomial.X 3 ^ 1 * MvPolynomial.X 4 ^ 0 ∈ case1Ideal f := by
              have heq : (MvPolynomial.X 0 : MvPolynomial (Fin 5) k) ^ a * MvPolynomial.X 1 ^ b * MvPolynomial.X 2 ^ c *
                  MvPolynomial.X 3 ^ 0 * MvPolynomial.X 4 ^ 1 -
                  MvPolynomial.X 0 ^ (a - 1) * MvPolynomial.X 1 ^ (b + 1) * MvPolynomial.X 2 ^ c *
                  MvPolynomial.X 3 ^ 1 * MvPolynomial.X 4 ^ 0 =
                  -(MvPolynomial.X 0 ^ (a - 1) * MvPolynomial.X 1 ^ b * MvPolynomial.X 2 ^ c) *
                    (MvPolynomial.X 1 * MvPolynomial.X 3 - MvPolynomial.X 0 * MvPolynomial.X 4) := by
                rw [ha']; ring
              rw [heq]
              exact Ideal.mul_mem_left _ _ hrel
            set n := a + b + c + 2 * 0 + 2 * 1
            have hn2 : 2 ≤ n := by omega
            have hmod := case1_uvw_mod f (a - 1) (b + 1) c
            have hmul : (MvPolynomial.X 0 ^ (a - 1) * MvPolynomial.X 1 ^ (b + 1) * MvPolynomial.X 2 ^ c -
                case1MonP (a - 1 + (b + 1) + c) ((b + 1) + 2 * c)) * MvPolynomial.X 3 ∈ case1Ideal f :=
              Ideal.mul_mem_right _ _ hmod
            let j0 : Fin (2 * n - 2) := ⟨(b + 1) + 2 * c, by omega⟩
            refine ⟨0, fun j => if j = j0 then 1 else 0, ?_⟩
            simp only [Pi.zero_apply, map_zero, zero_mul, Finset.sum_const_zero, zero_add, if_pos hn2]
            have hsum : (∑ j : Fin (2 * n - 2), MvPolynomial.C (if j = j0 then (1 : k) else 0) * case1MonQ n j.val) =
                case1MonP (a - 1 + (b + 1) + c) ((b + 1) + 2 * c) * MvPolynomial.X 3 := by
              rw [Finset.sum_eq_single j0]
              · unfold case1MonQ
                have hlt : (b + 1) + 2 * c < 2 * n - 3 := by omega
                have hsub : n - 2 = a - 1 + (b + 1) + c := by omega
                simp [j0, hlt, hsub]
              · intro j _ hne; simp [hne]
              · intro h; exact absurd (Finset.mem_univ j0) h
            rw [hsum]
            have htot := Ideal.add_mem (case1Ideal f) hdiff hmul
            convert htot using 1
            ring
          · by_cases hb : 0 < b
            · have hrel : MvPolynomial.X 2 * MvPolynomial.X 3 - MvPolynomial.X 1 * MvPolynomial.X 4 ∈ case1Ideal f :=
                Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
              have hb' : (MvPolynomial.X 1 : MvPolynomial (Fin 5) k) ^ b =
                  MvPolynomial.X 1 ^ (b - 1) * MvPolynomial.X 1 := by
                rw [← pow_succ, Nat.sub_add_cancel hb]
              have hdiff : MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b * MvPolynomial.X 2 ^ c *
                  MvPolynomial.X 3 ^ 0 * MvPolynomial.X 4 ^ 1 -
                  MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ (b - 1) * MvPolynomial.X 2 ^ (c + 1) *
                  MvPolynomial.X 3 ^ 1 * MvPolynomial.X 4 ^ 0 ∈ case1Ideal f := by
                have heq : (MvPolynomial.X 0 : MvPolynomial (Fin 5) k) ^ a * MvPolynomial.X 1 ^ b * MvPolynomial.X 2 ^ c *
                    MvPolynomial.X 3 ^ 0 * MvPolynomial.X 4 ^ 1 -
                    MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ (b - 1) * MvPolynomial.X 2 ^ (c + 1) *
                    MvPolynomial.X 3 ^ 1 * MvPolynomial.X 4 ^ 0 =
                    -(MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ (b - 1) * MvPolynomial.X 2 ^ c) *
                      (MvPolynomial.X 2 * MvPolynomial.X 3 - MvPolynomial.X 1 * MvPolynomial.X 4) := by
                  rw [hb']; ring
                rw [heq]
                exact Ideal.mul_mem_left _ _ hrel
              set n := a + b + c + 2 * 0 + 2 * 1
              have hn2 : 2 ≤ n := by omega
              have hmod := case1_uvw_mod f a (b - 1) (c + 1)
              have hmul : (MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ (b - 1) * MvPolynomial.X 2 ^ (c + 1) -
                  case1MonP (a + (b - 1) + (c + 1)) ((b - 1) + 2 * (c + 1))) * MvPolynomial.X 3 ∈ case1Ideal f :=
                Ideal.mul_mem_right _ _ hmod
              let j0 : Fin (2 * n - 2) := ⟨(b - 1) + 2 * (c + 1), by omega⟩
              refine ⟨0, fun j => if j = j0 then 1 else 0, ?_⟩
              simp only [Pi.zero_apply, map_zero, zero_mul, Finset.sum_const_zero, zero_add, if_pos hn2]
              have hsum : (∑ j : Fin (2 * n - 2), MvPolynomial.C (if j = j0 then (1 : k) else 0) * case1MonQ n j.val) =
                  case1MonP (a + (b - 1) + (c + 1)) ((b - 1) + 2 * (c + 1)) * MvPolynomial.X 3 := by
                rw [Finset.sum_eq_single j0]
                · unfold case1MonQ
                  have hlt : (b - 1) + 2 * (c + 1) < 2 * n - 3 := by omega
                  have hsub : n - 2 = a + (b - 1) + (c + 1) := by omega
                  simp [j0, hlt, hsub]
                · intro j _ hne; simp [hne]
                · intro h; exact absurd (Finset.mem_univ j0) h
              rw [hsum]
              have htot := Ideal.add_mem (case1Ideal f) hdiff hmul
              convert htot using 1
              ring
            · have ha0 : a = 0 := by omega
              have hb0 : b = 0 := by omega
              subst ha0; subst hb0
              set n := 0 + 0 + c + 2 * 0 + 2 * 1
              have hn2 : 2 ≤ n := by omega
              let j0 : Fin (2 * n - 2) := ⟨2 * n - 3, by omega⟩
              refine ⟨0, fun j => if j = j0 then 1 else 0, ?_⟩
              simp only [Pi.zero_apply, map_zero, zero_mul, Finset.sum_const_zero, zero_add, if_pos hn2]
              have hsum : (∑ j : Fin (2 * n - 2), MvPolynomial.C (if j = j0 then (1 : k) else 0) * case1MonQ n j.val) =
                  MvPolynomial.X 2 ^ c * MvPolynomial.X 4 := by
                rw [Finset.sum_eq_single j0]
                · unfold case1MonQ
                  have hsub : n - 2 = c := by omega
                  simp [j0, hsub]
                · intro j _ hne; simp [hne]
                · intro h; exact absurd (Finset.mem_univ j0) h
              rw [hsum]
              simp
      · have hmul_cubic : ∀ a' b' c' d' e' : ℕ, d' + e' = s - 2 →
            case1InNF f (a' + b' + c' + 3 + 2 * d' + 2 * e')
              (MvPolynomial.X 0 ^ a' * MvPolynomial.X 1 ^ b' * MvPolynomial.X 2 ^ c' *
               MvPolynomial.X 3 ^ d' * MvPolynomial.X 4 ^ e' * case1Cubic f) := by
          intro a' b' c' d' e' hde'
          have h0 := ih (s - 2) (by omega) a' b' (c' + 3) d' e' hde'
          have h1 := case1InNF_C_mul (f.coeff 5) (ih (s - 2) (by omega) a' (b' + 1) (c' + 2) d' e' hde')
          have h2 := case1InNF_C_mul (f.coeff 4) (ih (s - 2) (by omega) (a' + 1) b' (c' + 2) d' e' hde')
          have h3 := case1InNF_C_mul (f.coeff 3) (ih (s - 2) (by omega) (a' + 1) (b' + 1) (c' + 1) d' e' hde')
          have h4 := case1InNF_C_mul (f.coeff 2) (ih (s - 2) (by omega) (a' + 2) b' (c' + 1) d' e' hde')
          have h5 := case1InNF_C_mul (f.coeff 1) (ih (s - 2) (by omega) (a' + 2) (b' + 1) c' d' e' hde')
          have h6 := case1InNF_C_mul (f.coeff 0) (ih (s - 2) (by omega) (a' + 3) b' c' d' e' hde')
          have heq0 : a' + b' + (c' + 3) + 2 * d' + 2 * e' = a' + b' + c' + 3 + 2 * d' + 2 * e' := by omega
          have heq1 : a' + (b' + 1) + (c' + 2) + 2 * d' + 2 * e' = a' + b' + c' + 3 + 2 * d' + 2 * e' := by omega
          have heq2 : (a' + 1) + b' + (c' + 2) + 2 * d' + 2 * e' = a' + b' + c' + 3 + 2 * d' + 2 * e' := by omega
          have heq3 : (a' + 1) + (b' + 1) + (c' + 1) + 2 * d' + 2 * e' = a' + b' + c' + 3 + 2 * d' + 2 * e' := by omega
          have heq4 : (a' + 2) + b' + (c' + 1) + 2 * d' + 2 * e' = a' + b' + c' + 3 + 2 * d' + 2 * e' := by omega
          have heq5 : (a' + 2) + (b' + 1) + c' + 2 * d' + 2 * e' = a' + b' + c' + 3 + 2 * d' + 2 * e' := by omega
          have heq6 : (a' + 3) + b' + c' + 2 * d' + 2 * e' = a' + b' + c' + 3 + 2 * d' + 2 * e' := by omega
          rw [heq0] at h0; rw [heq1] at h1; rw [heq2] at h2; rw [heq3] at h3
          rw [heq4] at h4; rw [heq5] at h5; rw [heq6] at h6
          have hsum := case1InNF_add (case1InNF_add (case1InNF_add (case1InNF_add (case1InNF_add
            (case1InNF_add h0 h1) h2) h3) h4) h5) h6
          convert hsum using 1
          unfold case1Cubic
          ring
        by_cases hd2 : 2 ≤ d
        · have hrel : MvPolynomial.X 3 ^ 2 - MvPolynomial.X 0 * case1Cubic f ∈ case1Ideal f :=
            Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
              (Set.mem_insert_of_mem _ (Set.mem_insert _ _))))
          have hd' : (MvPolynomial.X 3 : MvPolynomial (Fin 5) k) ^ d =
              MvPolynomial.X 3 ^ (d - 2) * MvPolynomial.X 3 ^ 2 := by
            rw [← pow_add, Nat.sub_add_cancel hd2]
          have hred := hmul_cubic (a + 1) b c (d - 2) e (by omega)
          have hdeg : (a + 1) + b + c + 3 + 2 * (d - 2) + 2 * e = a + b + c + 2 * d + 2 * e := by omega
          rw [hdeg] at hred
          obtain ⟨cP, cQ, hmem⟩ := hred
          refine ⟨cP, cQ, ?_⟩
          have hdiff : MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b * MvPolynomial.X 2 ^ c *
              MvPolynomial.X 3 ^ d * MvPolynomial.X 4 ^ e -
              MvPolynomial.X 0 ^ (a + 1) * MvPolynomial.X 1 ^ b * MvPolynomial.X 2 ^ c *
              MvPolynomial.X 3 ^ (d - 2) * MvPolynomial.X 4 ^ e * case1Cubic f ∈ case1Ideal f := by
            have heq : MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b * MvPolynomial.X 2 ^ c *
                MvPolynomial.X 3 ^ d * MvPolynomial.X 4 ^ e -
                MvPolynomial.X 0 ^ (a + 1) * MvPolynomial.X 1 ^ b * MvPolynomial.X 2 ^ c *
                MvPolynomial.X 3 ^ (d - 2) * MvPolynomial.X 4 ^ e * case1Cubic f =
                (MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b * MvPolynomial.X 2 ^ c *
                  MvPolynomial.X 3 ^ (d - 2) * MvPolynomial.X 4 ^ e) *
                (MvPolynomial.X 3 ^ 2 - MvPolynomial.X 0 * case1Cubic f) := by
              rw [hd']; ring
            rw [heq]
            exact Ideal.mul_mem_left _ _ hrel
          have htot := Ideal.add_mem (case1Ideal f) hdiff hmem
          convert htot using 1
          ring
        · by_cases he2 : 2 ≤ e
          · have hrel : MvPolynomial.X 4 ^ 2 - MvPolynomial.X 2 * case1Cubic f ∈ case1Ideal f :=
              Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
                (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
                  (Set.mem_insert_of_mem _ rfl)))))
            have he' : (MvPolynomial.X 4 : MvPolynomial (Fin 5) k) ^ e =
                MvPolynomial.X 4 ^ (e - 2) * MvPolynomial.X 4 ^ 2 := by
              rw [← pow_add, Nat.sub_add_cancel he2]
            have hred := hmul_cubic a b (c + 1) d (e - 2) (by omega)
            have hdeg : a + b + (c + 1) + 3 + 2 * d + 2 * (e - 2) = a + b + c + 2 * d + 2 * e := by omega
            rw [hdeg] at hred
            obtain ⟨cP, cQ, hmem⟩ := hred
            refine ⟨cP, cQ, ?_⟩
            have hdiff : MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b * MvPolynomial.X 2 ^ c *
                MvPolynomial.X 3 ^ d * MvPolynomial.X 4 ^ e -
                MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b * MvPolynomial.X 2 ^ (c + 1) *
                MvPolynomial.X 3 ^ d * MvPolynomial.X 4 ^ (e - 2) * case1Cubic f ∈ case1Ideal f := by
              have heq : MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b * MvPolynomial.X 2 ^ c *
                  MvPolynomial.X 3 ^ d * MvPolynomial.X 4 ^ e -
                  MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b * MvPolynomial.X 2 ^ (c + 1) *
                  MvPolynomial.X 3 ^ d * MvPolynomial.X 4 ^ (e - 2) * case1Cubic f =
                  (MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b * MvPolynomial.X 2 ^ c *
                    MvPolynomial.X 3 ^ d * MvPolynomial.X 4 ^ (e - 2)) *
                  (MvPolynomial.X 4 ^ 2 - MvPolynomial.X 2 * case1Cubic f) := by
                rw [he']; ring
              rw [heq]
              exact Ideal.mul_mem_left _ _ hrel
            have htot := Ideal.add_mem (case1Ideal f) hdiff hmem
            convert htot using 1
            ring
          · have hd1 : d = 1 := by omega
            have he1 : e = 1 := by omega
            subst hd1; subst he1
            have hrel : MvPolynomial.X 3 * MvPolynomial.X 4 - MvPolynomial.X 1 * case1Cubic f ∈ case1Ideal f :=
              Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
                (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))))
            have hred := hmul_cubic a (b + 1) c 0 0 (by omega)
            have hdeg : a + (b + 1) + c + 3 + 2 * 0 + 2 * 0 = a + b + c + 2 * 1 + 2 * 1 := by omega
            rw [hdeg] at hred
            obtain ⟨cP, cQ, hmem⟩ := hred
            refine ⟨cP, cQ, ?_⟩
            have hdiff : MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b * MvPolynomial.X 2 ^ c *
                MvPolynomial.X 3 ^ 1 * MvPolynomial.X 4 ^ 1 -
                MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ (b + 1) * MvPolynomial.X 2 ^ c *
                MvPolynomial.X 3 ^ 0 * MvPolynomial.X 4 ^ 0 * case1Cubic f ∈ case1Ideal f := by
              have heq : MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b * MvPolynomial.X 2 ^ c *
                  MvPolynomial.X 3 ^ 1 * MvPolynomial.X 4 ^ 1 -
                  MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ (b + 1) * MvPolynomial.X 2 ^ c *
                  MvPolynomial.X 3 ^ 0 * MvPolynomial.X 4 ^ 0 * case1Cubic f =
                  (MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b * MvPolynomial.X 2 ^ c) *
                  (MvPolynomial.X 3 * MvPolynomial.X 4 - MvPolynomial.X 1 * case1Cubic f) := by ring
              rw [heq]
              exact Ideal.mul_mem_left _ _ hrel
            have htot := Ideal.add_mem (case1Ideal f) hdiff hmem
            convert htot using 1
            ring

lemma fin5_monomial_eq (m : Fin 5 →₀ ℕ) (c : k) :
    MvPolynomial.monomial m c =
      MvPolynomial.C c *
        (MvPolynomial.X 0 ^ m 0 * MvPolynomial.X 1 ^ m 1 * MvPolynomial.X 2 ^ m 2 *
         MvPolynomial.X 3 ^ m 3 * MvPolynomial.X 4 ^ m 4) := by
  rw [MvPolynomial.monomial_eq]
  congr 1
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  rw [Fin.prod_univ_five]

lemma case1_ker_eq {f : Polynomial k} (hf_monic : f.Monic) (hf_deg : f.natDegree = 6) :
    RingHom.ker (case1Map f).toRingHom = case1Ideal f := by
  refine le_antisymm ?_ (case1Ideal_le_ker hf_monic hf_deg)
  intro P hP
  change case1Map f P = 0 at hP
  let degs : Finset ℕ := P.support.image wdeg5
  let Pdeg : ℕ → MvPolynomial (Fin 5) k := fun n =>
    ∑ m ∈ P.support.filter (fun m => wdeg5 m = n),
      MvPolynomial.monomial m (MvPolynomial.coeff m P)
  have hP_sum : P = ∑ n ∈ degs, Pdeg n := by
    rw [MvPolynomial.as_sum P]
    symm
    exact Finset.sum_fiberwise_of_maps_to (fun m hm => Finset.mem_image_of_mem wdeg5 hm) _
  have hnf_sum : ∀ (S : Finset (Fin 5 →₀ ℕ)) (n : ℕ),
      (∀ m ∈ S, wdeg5 m = n) →
      case1InNF f n (∑ m ∈ S, MvPolynomial.monomial m (MvPolynomial.coeff m P)) := by
    intro S n
    induction S using Finset.induction_on with
    | empty => intro _; exact ⟨0, 0, by simp⟩
    | insert m S hmS ih =>
      intro hdeg
      rw [Finset.sum_insert hmS]
      refine case1InNF_add ?_ (ih (fun m' hm' => hdeg m' (Finset.mem_insert_of_mem hm')))
      rw [fin5_monomial_eq]
      have hm_deg : wdeg5 m = n := hdeg m (Finset.mem_insert_self m S)
      rw [← hm_deg]
      exact case1InNF_C_mul _ (case1_monomial_nf f (m 0) (m 1) (m 2) (m 3) (m 4))
  have hnf : ∀ n : ℕ, case1InNF f n (Pdeg n) := fun n =>
    hnf_sum _ n (fun m hm => (Finset.mem_filter.mp hm).2)
  choose cP cQ hmem using hnf
  let NF : ℕ → MvPolynomial (Fin 5) k := fun n =>
    (∑ j : Fin (2 * n + 1), MvPolynomial.C (cP n j) * case1MonP n j.val) +
    (if 2 ≤ n then ∑ j : Fin (2 * n - 2), MvPolynomial.C (cQ n j) * case1MonQ n j.val else 0)
  have hmap_NF : ∀ n : ℕ,
      case1Map f (NF n) =
        Polynomial.C ((coordEquiv f).symm
          ⟨∑ j : Fin (2 * n + 1), Polynomial.C (cP n j) * Polynomial.X ^ j.val,
           if 2 ≤ n then ∑ j : Fin (2 * n - 2), Polynomial.C (cQ n j) * Polynomial.X ^ j.val else 0⟩) *
          Polynomial.X ^ n := by
    intro n
    dsimp only [NF]
    have hC : ∀ c : k, (case1Map f) (MvPolynomial.C c) =
        Polynomial.C (algebraMap k (HyperellipticCoordRing f) c) := fun c => by
      unfold case1Map; rw [MvPolynomial.aeval_C]; rfl
    rw [map_add, map_sum]
    have hPpart : (∑ j : Fin (2 * n + 1), case1Map f (MvPolynomial.C (cP n j) * case1MonP n j.val)) =
        Polynomial.C (Polynomial.aeval (coordX f)
          (∑ j : Fin (2 * n + 1), Polynomial.C (cP n j) * Polynomial.X ^ j.val)) * Polynomial.X ^ n := by
      rw [map_sum, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [map_mul, hC, case1Map_monP f (by omega)]
      simp only [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
      ring
    rw [hPpart]
    split_ifs with hn2
    · have hQpart : (∑ j : Fin (2 * n - 2), case1Map f (MvPolynomial.C (cQ n j) * case1MonQ n j.val)) =
          Polynomial.C (Polynomial.aeval (coordX f)
            (∑ j : Fin (2 * n - 2), Polynomial.C (cQ n j) * Polynomial.X ^ j.val) * coordY f) *
            Polynomial.X ^ n := by
        rw [map_sum, Finset.sum_mul, map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [map_mul, hC, case1Map_monQ f hn2 (by omega)]
        simp only [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
        ring
      conv_lhs => arg 2; rw [map_sum]
      rw [hQpart, coordEquiv_symm_apply]
      simp only [Polynomial.C_add, add_mul]
    · simp only [map_zero, add_zero, coordEquiv_symm_apply, map_zero, zero_mul, add_zero]
  have hNF_zero : case1Map f (∑ n ∈ degs, NF n) = 0 := by
    have hdiff : P - ∑ n ∈ degs, NF n ∈ case1Ideal f := by
      rw [hP_sum, ← Finset.sum_sub_distrib]
      exact Submodule.sum_mem _ (fun n _ => hmem n)
    have hker := case1Ideal_le_ker hf_monic hf_deg hdiff
    change case1Map f (P - ∑ n ∈ degs, NF n) = 0 at hker
    rw [map_sub, hP, zero_sub, neg_eq_zero] at hker
    exact hker
  have hNF_each : ∀ n ∈ degs, NF n = 0 := by
    intro n hn
    have hcoeff : (case1Map f (∑ m ∈ degs, NF m)).coeff n = 0 := by rw [hNF_zero, Polynomial.coeff_zero]
    rw [map_sum, Polynomial.finsetSum_coeff] at hcoeff
    have hsingle : (∑ m ∈ degs, (case1Map f (NF m)).coeff n) =
        (coordEquiv f).symm
          ⟨∑ j : Fin (2 * n + 1), Polynomial.C (cP n j) * Polynomial.X ^ j.val,
           if 2 ≤ n then ∑ j : Fin (2 * n - 2), Polynomial.C (cQ n j) * Polynomial.X ^ j.val else 0⟩ := by
      rw [Finset.sum_eq_single n]
      · rw [hmap_NF n, Polynomial.coeff_C_mul_X_pow, if_pos rfl]
      · intro m _ hmn
        rw [hmap_NF m, Polynomial.coeff_C_mul_X_pow, if_neg (Ne.symm hmn)]
      · intro h; exact absurd hn h
    rw [hsingle] at hcoeff
    have hqr : (⟨∑ j : Fin (2 * n + 1), Polynomial.C (cP n j) * Polynomial.X ^ j.val,
        if 2 ≤ n then ∑ j : Fin (2 * n - 2), Polynomial.C (cQ n j) * Polynomial.X ^ j.val else 0⟩ : QR f) = 0 := by
      have := congr_arg (coordEquiv f) hcoeff
      simpa using this
    have hcP0 : ∀ j : Fin (2 * n + 1), cP n j = 0 := by
      intro j
      have hp := congr_arg (fun u : QR f => u.p.coeff j.val) hqr
      simp only [qr_zero_p, Polynomial.coeff_zero, Polynomial.finsetSum_coeff,
        Polynomial.coeff_C_mul_X_pow] at hp
      rw [Finset.sum_eq_single j] at hp
      · simpa using hp
      · intro j' _ hne; exact if_neg (Fin.val_ne_of_ne (Ne.symm hne))
      · intro h; exact absurd (Finset.mem_univ j) h
    dsimp only [NF]
    have hsumP : (∑ j : Fin (2 * n + 1), MvPolynomial.C (cP n j) * case1MonP n j.val) = 0 := by
      simp [hcP0]
    rw [hsumP, zero_add]
    split_ifs with hn2
    · have hcQ0 : ∀ j : Fin (2 * n - 2), cQ n j = 0 := by
        intro j
        have hq := congr_arg (fun u : QR f => u.q.coeff j.val) hqr
        simp only [if_pos hn2, qr_zero_q, Polynomial.coeff_zero, Polynomial.finsetSum_coeff,
          Polynomial.coeff_C_mul_X_pow] at hq
        rw [Finset.sum_eq_single j] at hq
        · simpa using hq
        · intro j' _ hne; exact if_neg (Fin.val_ne_of_ne (Ne.symm hne))
        · intro h; exact absurd (Finset.mem_univ j) h
      simp [hcQ0]
    · rfl
  rw [hP_sum]
  refine Submodule.sum_mem _ (fun n hn => ?_)
  have h1 := hmem n
  change Pdeg n - NF n ∈ case1Ideal f at h1
  rwa [hNF_each n hn, sub_zero] at h1

lemma case1_range_eq {f : Polynomial k} (hf_deg : f.natDegree = 6) :
    Set.range (case1Map f) = gradedSectionCarrier f (H0_2K f) := by
  ext h
  constructor
  · rintro ⟨P, rfl⟩
    exact case1Map_mem_carrier hf_deg P
  · intro hh
    have hpiece : ∀ n : ℕ, ∃ P : MvPolynomial (Fin 5) k,
        case1Map f P = Polynomial.C (h.coeff n) * Polynomial.X ^ n := by
      intro n
      have hn := hh n
      rw [H0_2K, mem_degBound_iff] at hn
      set a := coordEquiv f (h.coeff n)
      let P : MvPolynomial (Fin 5) k :=
        (∑ j : Fin (2 * n + 1), MvPolynomial.C (a.p.coeff j.val) * case1MonP n j.val) +
        (if 2 ≤ n then ∑ j : Fin (2 * n - 2), MvPolynomial.C (a.q.coeff j.val) * case1MonQ n j.val else 0)
      refine ⟨P, ?_⟩
      have hC : ∀ c : k, (case1Map f) (MvPolynomial.C c) =
          Polynomial.C (algebraMap k (HyperellipticCoordRing f) c) := fun c => by
        unfold case1Map; rw [MvPolynomial.aeval_C]; rfl
      have hp_eq : ∑ j : Fin (2 * n + 1), Polynomial.C (a.p.coeff j.val) * Polynomial.X ^ j.val = a.p := by
        ext m
        rw [Polynomial.finsetSum_coeff]
        by_cases hm : m < 2 * n + 1
        · rw [Finset.sum_eq_single (⟨m, hm⟩ : Fin (2 * n + 1))]
          · simp
          · intro j _ hne; rw [Polynomial.coeff_C_mul_X_pow]; exact if_neg (by intro heq; exact hne (Fin.ext heq.symm))
          · intro h0; exact absurd (Finset.mem_univ _) h0
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
          exact Finset.sum_eq_zero (fun j _ => by simp [show m ≠ j.val by omega])
      have hq_eq : (if 2 ≤ n then ∑ j : Fin (2 * n - 2), Polynomial.C (a.q.coeff j.val) * Polynomial.X ^ j.val else 0) = a.q := by
        split_ifs with hn2
        · ext m
          rw [Polynomial.finsetSum_coeff]
          by_cases hm : m < 2 * n - 2
          · rw [Finset.sum_eq_single (⟨m, hm⟩ : Fin (2 * n - 2))]
            · simp
            · intro j _ hne; rw [Polynomial.coeff_C_mul_X_pow]; exact if_neg (by intro heq; exact hne (Fin.ext heq.symm))
            · intro h0; exact absurd (Finset.mem_univ _) h0
          · have hqdeg := hn.2.2 (by omega)
            rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
            exact Finset.sum_eq_zero (fun j _ => by simp [show m ≠ j.val by omega])
        · exact (hn.2.1 (by omega)).symm
      dsimp only [P]
      rw [map_add, map_sum]
      have hPpart : (∑ j : Fin (2 * n + 1), case1Map f (MvPolynomial.C (a.p.coeff j.val) * case1MonP n j.val)) =
          Polynomial.C (Polynomial.aeval (coordX f) a.p) * Polynomial.X ^ n := by
        conv_rhs => rw [← hp_eq]
        rw [map_sum, map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [map_mul, hC, case1Map_monP f (by omega)]
        simp only [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
        ring
      rw [hPpart]
      have hQpart : case1Map f
          (if 2 ≤ n then ∑ j : Fin (2 * n - 2), MvPolynomial.C (a.q.coeff j.val) * case1MonQ n j.val else 0) =
          Polynomial.C (Polynomial.aeval (coordX f) a.q * coordY f) * Polynomial.X ^ n := by
        split_ifs with hn2
        · rw [map_sum]
          conv_rhs => rw [← hq_eq, if_pos hn2]
          rw [map_sum, Finset.sum_mul, map_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl (fun j _ => ?_)
          rw [map_mul, hC, case1Map_monQ f hn2 (by omega)]
          simp only [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
          ring
        · rw [map_zero, ← hq_eq, if_neg hn2, map_zero, zero_mul, map_zero, zero_mul]
      rw [hQpart, ← add_mul, ← Polynomial.C_add]
      congr 1
      congr 1
      exact qrToCoord_coordToQR f (h.coeff n)
    choose Pn hPn using hpiece
    refine ⟨∑ n ∈ h.support, Pn n, ?_⟩
    rw [map_sum]
    calc ∑ n ∈ h.support, case1Map f (Pn n)
        = ∑ n ∈ h.support, Polynomial.C (h.coeff n) * Polynomial.X ^ n :=
          Finset.sum_congr rfl (fun n _ => hPn n)
      _ = h := by
          ext m
          rw [Polynomial.finsetSum_coeff]
          by_cases hm : m ∈ h.support
          · rw [Finset.sum_eq_single m]
            · simp
            · intro n _ hne; simp [Ne.symm hne]
            · intro h0; exact absurd hm h0
          · rw [Polynomial.notMem_support_iff.mp hm]
            exact Finset.sum_eq_zero (fun n hn => by
              have hne : m ≠ n := fun heq => hm (heq ▸ hn)
              simp [hne])

noncomputable def case1ToQR (f : Polynomial k) (n : ℕ) (hn : 1 ≤ n)
    (v : Fin (4 * n - 1) → k) : QR f :=
  ⟨∑ j : Fin (2 * n + 1), Polynomial.C (v ⟨j.val, by omega⟩) * Polynomial.X ^ j.val,
   if h2 : 2 ≤ n then
     ∑ j : Fin (2 * n - 2), Polynomial.C (v ⟨2 * n + 1 + j.val, by omega⟩) * Polynomial.X ^ j.val
   else 0⟩

lemma case1ToQR_mem (f : Polynomial k) (n : ℕ) (hn : 1 ≤ n) (v : Fin (4 * n - 1) → k) :
    (coordEquiv f).symm (case1ToQR f n hn v) ∈ H0_2K f n := by
  rw [H0_2K, mem_degBound_iff, AlgEquiv.apply_symm_apply]
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [case1ToQR]
    exact Polynomial.natDegree_sum_le_of_forall_le _ _ (fun j _ =>
      le_trans (Polynomial.natDegree_C_mul_X_pow_le _ _) (by omega))
  · intro hlt; dsimp only [case1ToQR]; rw [dif_neg (by omega)]
  · intro hge; dsimp only [case1ToQR]; rw [dif_pos (by omega)]
    exact Polynomial.natDegree_sum_le_of_forall_le _ _ (fun j _ =>
      le_trans (Polynomial.natDegree_C_mul_X_pow_le _ _) (by omega))

lemma case1_dim (f : Polynomial k) (n : ℕ) (hn : 1 ≤ n) :
    Nonempty ((Fin (4 * n - 1) → k) ≃ₗ[k] H0_2K f n) := by
  let toFun : (Fin (4 * n - 1) → k) → H0_2K f n := fun v =>
    ⟨(coordEquiv f).symm (case1ToQR f n hn v), case1ToQR_mem f n hn v⟩
  let invFun : H0_2K f n → (Fin (4 * n - 1) → k) := fun g i =>
    if hi : i.val < 2 * n + 1 then
      (coordEquiv f g.1).p.coeff i.val
    else
      (coordEquiv f g.1).q.coeff (i.val - (2 * n + 1))
  refine ⟨{
    toFun := toFun
    map_add' := fun v w => by
      apply Subtype.ext
      dsimp only [toFun, Submodule.coe_add]
      rw [← map_add]
      congr 1
      apply QR.ext
      · dsimp only [case1ToQR]; simp [qr_add_p, add_mul, Finset.sum_add_distrib]
      · dsimp only [case1ToQR]; split_ifs <;> simp [qr_add_q, add_mul, Finset.sum_add_distrib]
    map_smul' := fun c v => by
      apply Subtype.ext
      dsimp only [toFun, SetLike.val_smul, RingHom.id_apply]
      rw [← map_smul]
      congr 1
      apply QR.ext
      · dsimp only [case1ToQR]; simp [qr_smul_p, Finset.mul_sum, mul_assoc]
      · dsimp only [case1ToQR]; split_ifs <;> simp [qr_smul_q, Finset.mul_sum, mul_assoc]
    invFun := invFun
    left_inv := fun v => by
      ext i
      dsimp only [invFun, toFun]
      rw [AlgEquiv.apply_symm_apply]
      dsimp only [case1ToQR]
      by_cases hi : i.val < 2 * n + 1
      · rw [dif_pos hi]
        simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
        rw [Finset.sum_eq_single (⟨i.val, hi⟩ : Fin (2 * n + 1))]
        · simp
        · intro j _ hne; exact if_neg (by intro h; exact hne (Fin.ext h.symm))
        · intro h0; exact absurd (Finset.mem_univ _) h0
      · rw [dif_neg hi]
        have h2 : 2 ≤ n := by have := i.isLt; omega
        rw [dif_pos h2]
        simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
        have hjlt : i.val - (2 * n + 1) < 2 * n - 2 := by have := i.isLt; omega
        rw [Finset.sum_eq_single (⟨i.val - (2 * n + 1), hjlt⟩ : Fin (2 * n - 2))]
        · simp only [ite_true]
          congr 1
          exact Fin.ext (by dsimp only; omega)
        · intro j _ hne; exact if_neg (by intro h; exact hne (Fin.ext h.symm))
        · intro h0; exact absurd (Finset.mem_univ _) h0
    right_inv := fun g => by
      apply Subtype.ext
      dsimp only [toFun, invFun]
      have hg : g.1 ∈ degBound f (2 * n) := g.2
      rw [mem_degBound_iff] at hg
      apply (coordEquiv f).injective
      rw [AlgEquiv.apply_symm_apply]
      apply QR.ext
      · dsimp only [case1ToQR]
        ext m
        rw [Polynomial.finsetSum_coeff]
        by_cases hm : m < 2 * n + 1
        · rw [Finset.sum_eq_single (⟨m, hm⟩ : Fin (2 * n + 1))]
          · simp [hm]
          · intro j _ hne; rw [Polynomial.coeff_C_mul_X_pow]; exact if_neg (by intro h; exact hne (Fin.ext h.symm))
          · intro h0; exact absurd (Finset.mem_univ _) h0
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
          exact Finset.sum_eq_zero (fun j _ => by simp [show m ≠ j.val by omega])
      · dsimp only [case1ToQR]
        split_ifs with h2
        · ext m
          rw [Polynomial.finsetSum_coeff]
          by_cases hm : m < 2 * n - 2
          · rw [Finset.sum_eq_single (⟨m, hm⟩ : Fin (2 * n - 2))]
            · simp [show ¬ (2 * n + 1 + m < 2 * n + 1) by omega]
            · intro j _ hne; rw [Polynomial.coeff_C_mul_X_pow]; exact if_neg (by intro h; exact hne (Fin.ext h.symm))
            · intro h0; exact absurd (Finset.mem_univ _) h0
          · have hqdeg := hg.2.2 (by omega)
            rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
            exact Finset.sum_eq_zero (fun j _ => by simp [show m ≠ j.val by omega])
        · exact (hg.2.1 (by omega)).symm
  }⟩

end Case1

end OMA.S_mo_206473

namespace OMA.S_mo_206473

section Helpers

variable {k : Type*} [Field k]

/-! ## Section 3: Elementary Linear Algebra & Unified Degree-4 Relations / Normal Form -/

section LinearAlgHelper

variable {k : Type*} [Field k]

lemma not_surjective_fin_lt :
    ∀ {m n : ℕ}, m < n → ∀ (L : (Fin m → k) →ₗ[k] (Fin n → k)), ¬ Function.Surjective L
  | 0, n, hmn, L, hsurj => by
    obtain ⟨v, hv⟩ := hsurj (fun _ => (1 : k))
    have hv0 : v = 0 := funext (fun i => Fin.elim0 i)
    rw [hv0, map_zero] at hv
    have h1 := congr_fun hv ⟨0, hmn⟩
    exact zero_ne_one h1
  | m + 1, n, hmn, L, hsurj => by
    let e0 : Fin (m + 1) → k := fun i => if i = 0 then 1 else 0
    by_cases he0 : L e0 = 0
    · let L' : (Fin m → k) →ₗ[k] (Fin n → k) :=
        { toFun := fun u => L (Fin.cons (α := fun _ => k) 0 u)
          map_add' := fun u v => by
            rw [← map_add]; congr 1; funext i
            refine Fin.cases ?_ ?_ i <;> simp [Fin.cons]
          map_smul' := fun c u => by
            simp only [RingHom.id_apply, ← map_smul]; congr 1; funext i
            refine Fin.cases ?_ ?_ i <;> simp [Fin.cons] }
      have hsurj' : Function.Surjective L' := by
        intro y
        obtain ⟨w, hw⟩ := hsurj y
        refine ⟨fun i => w i.succ, ?_⟩
        change L (Fin.cons (α := fun _ => k) 0 (fun i => w i.succ)) = y
        have hw_eq : w = w 0 • e0 + Fin.cons (α := fun _ => k) 0 (fun i => w i.succ) := by
          funext i
          refine Fin.cases ?_ ?_ i
          · simp [e0, Fin.cons]
          · intro j; simp [e0, Fin.cons, Fin.succ_ne_zero]
        rw [hw_eq, map_add, map_smul, he0, smul_zero, zero_add] at hw
        exact hw
      exact not_surjective_fin_lt (by omega : m < n) L' hsurj'
    · have hex : ∃ j0 : Fin n, L e0 j0 ≠ 0 := by
        by_contra hall
        push Not at hall
        exact he0 (funext hall)
      obtain ⟨j0, hj0⟩ := hex
      obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
      let L' : (Fin m → k) →ₗ[k] (Fin n' → k) :=
        { toFun := fun u j =>
            L (Fin.cons (α := fun _ => k) 0 u) (j0.succAbove j) -
              (L (Fin.cons (α := fun _ => k) 0 u) j0 * (L e0 j0)⁻¹) * L e0 (j0.succAbove j)
          map_add' := fun u v => by
            funext j
            have hcons : Fin.cons (α := fun _ => k) (0 : k) (u + v) =
                Fin.cons (α := fun _ => k) 0 u + Fin.cons (α := fun _ => k) 0 v := by
              funext i; refine Fin.cases ?_ ?_ i <;> simp [Fin.cons]
            rw [hcons, map_add]
            simp only [Pi.add_apply]
            ring
          map_smul' := fun c u => by
            funext j
            have hcons : Fin.cons (α := fun _ => k) (0 : k) (c • u) =
                c • Fin.cons (α := fun _ => k) 0 u := by
              funext i; refine Fin.cases ?_ ?_ i <;> simp [Fin.cons]
            rw [hcons, map_smul]
            simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
            ring }
      have hsurj' : Function.Surjective L' := by
        intro y
        obtain ⟨w, hw⟩ := hsurj (Fin.insertNth (α := fun _ => k) j0 (0 : k) y)
        refine ⟨fun i => w i.succ, ?_⟩
        funext j
        change L (Fin.cons (α := fun _ => k) 0 (fun i => w i.succ)) (j0.succAbove j) - (L (Fin.cons (α := fun _ => k) 0 (fun i => w i.succ)) j0 * (L e0 j0)⁻¹) * L e0 (j0.succAbove j) = y j
        have hw_eq : w = w 0 • e0 + Fin.cons (α := fun _ => k) 0 (fun i => w i.succ) := by
          funext i
          refine Fin.cases ?_ ?_ i
          · simp [e0, Fin.cons]
          · intro j'; simp [e0, Fin.cons, Fin.succ_ne_zero]
        rw [hw_eq, map_add, map_smul] at hw
        have hj0_eq := congr_fun hw j0
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.insertNth_apply_same] at hj0_eq
        have hw0 : w 0 = -(L (Fin.cons (α := fun _ => k) 0 (fun i => w i.succ)) j0 * (L e0 j0)⁻¹) := by
          have h1 : w 0 * L e0 j0 = -L (Fin.cons (α := fun _ => k) 0 (fun i => w i.succ)) j0 := by
            have := congr_arg (fun z => z - L (Fin.cons (α := fun _ => k) 0 (fun i => w i.succ)) j0) hj0_eq
            simpa [add_sub_cancel_right] using this
          calc w 0 = (w 0 * L e0 j0) * (L e0 j0)⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ hj0, mul_one]
            _ = (-L (Fin.cons (α := fun _ => k) 0 (fun i => w i.succ)) j0) * (L e0 j0)⁻¹ := by rw [h1]
            _ = -(L (Fin.cons (α := fun _ => k) 0 (fun i => w i.succ)) j0 * (L e0 j0)⁻¹) := by ring
        have hjj := congr_fun hw (j0.succAbove j)
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.insertNth_apply_succAbove] at hjj
        rw [hw0] at hjj
        rw [← hjj]; ring
      exact not_surjective_fin_lt (by omega : m < n') L' hsurj'

lemma surjective_fin_linearMap_injective {m : ℕ}
    (L : (Fin m → k) →ₗ[k] (Fin m → k)) (hsurj : Function.Surjective L) :
    Function.Injective L := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  by_contra hv0
  have hex : ∃ i0 : Fin m, v i0 ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hv0 (funext hall)
  obtain ⟨i0, hi0⟩ := hex
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by have := i0.isLt; omega⟩
  let L' : (Fin m' → k) →ₗ[k] (Fin (m' + 1) → k) :=
    { toFun := fun u => L (Fin.insertNth (α := fun _ => k) i0 0 u)
      map_add' := fun u w => by
        rw [← map_add]; congr 1; funext j
        refine Fin.succAboveCases i0 ?_ ?_ j
        · simp [Fin.insertNth_apply_same]
        · intro j'; simp [Fin.insertNth_apply_succAbove]
      map_smul' := fun c u => by
        simp only [RingHom.id_apply, ← map_smul]; congr 1; funext j
        refine Fin.succAboveCases i0 ?_ ?_ j
        · simp [Fin.insertNth_apply_same]
        · intro j'; simp [Fin.insertNth_apply_succAbove] }
  have hsurj' : Function.Surjective L' := by
    intro y
    obtain ⟨w, hw⟩ := hsurj y
    let c : k := w i0 * (v i0)⁻¹
    let w' : Fin (m' + 1) → k := w - c • v
    have hw'0 : w' i0 = 0 := by
      dsimp only [w', c]
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      rw [mul_assoc, inv_mul_cancel₀ hi0, mul_one, sub_self]
    refine ⟨fun j => w' (i0.succAbove j), ?_⟩
    change L (Fin.insertNth (α := fun _ => k) i0 0 (fun j => w' (i0.succAbove j))) = y
    have hins : Fin.insertNth (α := fun _ => k) i0 (0 : k) (fun j => w' (i0.succAbove j)) = w' := by
      funext j
      refine Fin.succAboveCases i0 ?_ ?_ j
      · simp [hw'0]
      · intro j'; simp
    rw [hins]
    dsimp only [w']
    rw [map_sub, map_smul, hv, smul_zero, sub_zero, hw]
  exact not_surjective_fin_lt (by omega : m' < m' + 1) L' hsurj'

end LinearAlgHelper

section Deg4Unified

variable {k : Type*} [Field k]

lemma deg4Map_X0 (f : Polynomial k) (δ l₀ l₁ : k) :
    deg4Map f δ l₀ l₁ (MvPolynomial.X 0) =
      Polynomial.C (coordX f * (coordX f - algebraMap k _ δ)) * Polynomial.X := by
  unfold deg4Map; simp

lemma deg4Map_X1 (f : Polynomial k) (δ l₀ l₁ : k) :
    deg4Map f δ l₀ l₁ (MvPolynomial.X 1) =
      Polynomial.C (coordX f * (coordX f * (coordX f - algebraMap k _ δ))) * Polynomial.X := by
  unfold deg4Map; simp

lemma deg4Map_X2 (f : Polynomial k) (δ l₀ l₁ : k) :
    deg4Map f δ l₀ l₁ (MvPolynomial.X 2) =
      Polynomial.C (algebraMap k _ l₀ + algebraMap k _ l₁ * coordX f + coordY f) * Polynomial.X := by
  unfold deg4Map; simp

lemma deg4Map_X3 (f : Polynomial k) (δ l₀ l₁ : k) :
    deg4Map f δ l₀ l₁ (MvPolynomial.X 3) =
      Polynomial.C (coordX f * ((algebraMap k _ l₀ + algebraMap k _ l₁ * coordX f + coordY f) ^ 2 -
        coordX f ^ 2 * (coordX f * (coordX f - algebraMap k _ δ)) ^ 2)) * Polynomial.X ^ 2 := by
  unfold deg4Map; simp

lemma deg4Map_C (f : Polynomial k) (δ l₀ l₁ c : k) :
    deg4Map f δ l₀ l₁ (MvPolynomial.C c) =
      Polynomial.C (algebraMap k (HyperellipticCoordRing f) c) := by
  unfold deg4Map; rw [MvPolynomial.aeval_C]; rfl

lemma deg4_rel3_ring_id {R : Type*} [CommRing R]
    (x y d a₀ a₁ c₀ c₁ c₂ c₃ : R)
    (hy2 : y ^ 2 = (a₀ + a₁ * x) ^ 2 + (x * (x - d)) * (x ^ 4 + c₃ * x ^ 3 + c₂ * x ^ 2 + c₁ * x + c₀)) :
    let D0 := x * (x - d)
    let L := a₀ + a₁ * x
    let T := x * ((L + y) ^ 2 - x ^ 2 * D0 ^ 2)
    T ^ 2 -
      (d * T * (L + y) ^ 2 +
        2 * (a₁ * (x * D0) + a₀ * D0) * (L + y) ^ 3 +
        c₃ * (x * D0) ^ 2 * T +
        c₂ * (x * D0) * D0 * T +
        c₁ * D0 ^ 2 * T +
        c₀ * D0 ^ 2 * (L + y) ^ 2 -
        2 * (x * D0) ^ 2 * (a₁ * (x * D0) + a₀ * D0) * (L + y) -
        c₀ * (x * D0) ^ 2 * D0 ^ 2) = 0 := by
  intro D0 L T
  set G := x ^ 4 + c₃ * x ^ 3 + c₂ * x ^ 2 + c₁ * x + c₀
  set K := (c₃ + d) * x ^ 3 + c₂ * x ^ 2 + c₁ * x + c₀
  have hly2 : (L + y) ^ 2 = 2 * L * (L + y) + D0 * G := by
    calc (L + y) ^ 2 = L ^ 2 + 2 * L * y + y ^ 2 := by ring
      _ = L ^ 2 + 2 * L * y + (L ^ 2 + D0 * G) := by rw [hy2]
      _ = 2 * L * (L + y) + D0 * G := by ring
  have hT : T = x * (2 * L * (L + y) + D0 * K) := by
    dsimp only [T]; rw [hly2]; dsimp only [G, K, D0]; ring
  have hL : a₁ * (x * D0) + a₀ * D0 = L * D0 := by dsimp only [L]; ring
  have hly3 : (L + y) ^ 3 = (L + y) * (L + y) ^ 2 := by ring
  rw [hL, hly3, hT, hly2]
  dsimp only [G, K, D0]
  ring

lemma deg4Ideal_le_ker {f : Polynomial k} {δ l₀ l₁ g₀ g₁ g₂ g₃ : k}
    (hf_eq : f = (Polynomial.C l₀ + Polynomial.C l₁ * Polynomial.X) ^ 2 +
      (Polynomial.X * (Polynomial.X - Polynomial.C δ)) *
        (Polynomial.X ^ 4 + Polynomial.C g₃ * Polynomial.X ^ 3 + Polynomial.C g₂ * Polynomial.X ^ 2 +
          Polynomial.C g₁ * Polynomial.X + Polynomial.C g₀)) :
    deg4Ideal δ l₀ l₁ g₀ g₁ g₂ g₃ ≤ RingHom.ker (deg4Map f δ l₀ l₁).toRingHom := by
  rw [deg4Ideal, Ideal.span_le]
  intro p hp
  change deg4Map f δ l₀ l₁ p = 0
  have hy2 : coordY f ^ 2 =
      (algebraMap k _ l₀ + algebraMap k _ l₁ * coordX f) ^ 2 +
      (coordX f * (coordX f - algebraMap k _ δ)) *
        (coordX f ^ 4 + algebraMap k _ g₃ * coordX f ^ 3 + algebraMap k _ g₂ * coordX f ^ 2 +
          algebraMap k _ g₁ * coordX f + algebraMap k _ g₀) := by
    rw [coordY_sq, hf_eq]
    simp only [map_add, map_mul, map_sub, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
  have hX0 := deg4Map_X0 f δ l₀ l₁
  have hX1 := deg4Map_X1 f δ l₀ l₁
  have hX2 := deg4Map_X2 f δ l₀ l₁
  have hX3 := deg4Map_X3 f δ l₀ l₁
  have hC := deg4Map_C f δ l₀ l₁
  rcases hp with rfl | rfl | rfl
  · unfold deg4Rel1
    simp only [map_sub, map_mul, map_pow, hX0, hX1, hX2, hX3]
    ring
  · have h0 : (coordX f * (coordX f * (coordX f - algebraMap k _ δ)) -
        algebraMap k _ δ * (coordX f * (coordX f - algebraMap k _ δ))) *
      (coordX f * ((algebraMap k _ l₀ + algebraMap k _ l₁ * coordX f + coordY f) ^ 2 -
        coordX f ^ 2 * (coordX f * (coordX f - algebraMap k _ δ)) ^ 2)) -
      (2 * (algebraMap k _ l₁ * (coordX f * (coordX f * (coordX f - algebraMap k _ δ))) +
          algebraMap k _ l₀ * (coordX f * (coordX f - algebraMap k _ δ))) *
        (coordX f * (coordX f - algebraMap k _ δ)) *
        (algebraMap k _ l₀ + algebraMap k _ l₁ * coordX f + coordY f) +
        (algebraMap k _ g₃ + algebraMap k _ δ) * (coordX f * (coordX f * (coordX f - algebraMap k _ δ))) ^ 3 +
        algebraMap k _ g₂ * (coordX f * (coordX f * (coordX f - algebraMap k _ δ))) ^ 2 *
          (coordX f * (coordX f - algebraMap k _ δ)) +
        algebraMap k _ g₁ * (coordX f * (coordX f * (coordX f - algebraMap k _ δ))) *
          (coordX f * (coordX f - algebraMap k _ δ)) ^ 2 +
        algebraMap k _ g₀ * (coordX f * (coordX f - algebraMap k _ δ)) ^ 3) = 0 := by
      have hfac : (coordX f * (coordX f * (coordX f - algebraMap k _ δ)) -
          algebraMap k _ δ * (coordX f * (coordX f - algebraMap k _ δ))) *
        (coordX f * ((algebraMap k _ l₀ + algebraMap k _ l₁ * coordX f + coordY f) ^ 2 -
          coordX f ^ 2 * (coordX f * (coordX f - algebraMap k _ δ)) ^ 2)) -
        (2 * (algebraMap k _ l₁ * (coordX f * (coordX f * (coordX f - algebraMap k _ δ))) +
            algebraMap k _ l₀ * (coordX f * (coordX f - algebraMap k _ δ))) *
          (coordX f * (coordX f - algebraMap k _ δ)) *
          (algebraMap k _ l₀ + algebraMap k _ l₁ * coordX f + coordY f) +
          (algebraMap k _ g₃ + algebraMap k _ δ) * (coordX f * (coordX f * (coordX f - algebraMap k _ δ))) ^ 3 +
          algebraMap k _ g₂ * (coordX f * (coordX f * (coordX f - algebraMap k _ δ))) ^ 2 *
            (coordX f * (coordX f - algebraMap k _ δ)) +
          algebraMap k _ g₁ * (coordX f * (coordX f * (coordX f - algebraMap k _ δ))) *
            (coordX f * (coordX f - algebraMap k _ δ)) ^ 2 +
          algebraMap k _ g₀ * (coordX f * (coordX f - algebraMap k _ δ)) ^ 3) =
        (coordX f * (coordX f - algebraMap k _ δ)) ^ 2 *
          (coordY f ^ 2 -
            ((algebraMap k _ l₀ + algebraMap k _ l₁ * coordX f) ^ 2 +
              (coordX f * (coordX f - algebraMap k _ δ)) *
                (coordX f ^ 4 + algebraMap k _ g₃ * coordX f ^ 3 + algebraMap k _ g₂ * coordX f ^ 2 +
                  algebraMap k _ g₁ * coordX f + algebraMap k _ g₀))) := by ring
      rw [hfac, hy2, sub_self, mul_zero]
    calc deg4Map f δ l₀ l₁ (deg4Rel2 δ l₀ l₁ g₀ g₁ g₂ g₃)
        = Polynomial.C ((coordX f * (coordX f * (coordX f - algebraMap k _ δ)) -
            algebraMap k _ δ * (coordX f * (coordX f - algebraMap k _ δ))) *
          (coordX f * ((algebraMap k _ l₀ + algebraMap k _ l₁ * coordX f + coordY f) ^ 2 -
            coordX f ^ 2 * (coordX f * (coordX f - algebraMap k _ δ)) ^ 2)) -
          (2 * (algebraMap k _ l₁ * (coordX f * (coordX f * (coordX f - algebraMap k _ δ))) +
              algebraMap k _ l₀ * (coordX f * (coordX f - algebraMap k _ δ))) *
            (coordX f * (coordX f - algebraMap k _ δ)) *
            (algebraMap k _ l₀ + algebraMap k _ l₁ * coordX f + coordY f) +
            (algebraMap k _ g₃ + algebraMap k _ δ) * (coordX f * (coordX f * (coordX f - algebraMap k _ δ))) ^ 3 +
            algebraMap k _ g₂ * (coordX f * (coordX f * (coordX f - algebraMap k _ δ))) ^ 2 *
              (coordX f * (coordX f - algebraMap k _ δ)) +
            algebraMap k _ g₁ * (coordX f * (coordX f * (coordX f - algebraMap k _ δ))) *
              (coordX f * (coordX f - algebraMap k _ δ)) ^ 2 +
            algebraMap k _ g₀ * (coordX f * (coordX f - algebraMap k _ δ)) ^ 3)) * Polynomial.X ^ 3 := by
          unfold deg4Rel2
          simp only [map_sub, map_add, map_mul, map_pow, hX0, hX1, hX2, hX3, hC, map_ofNat]
          ring
      _ = 0 := by rw [h0, map_zero, zero_mul]
  · have h0 := deg4_rel3_ring_id (coordX f) (coordY f) (algebraMap k _ δ) (algebraMap k _ l₀)
      (algebraMap k _ l₁) (algebraMap k _ g₀) (algebraMap k _ g₁) (algebraMap k _ g₂)
      (algebraMap k _ g₃) hy2
    dsimp only at h0
    calc deg4Map f δ l₀ l₁ (deg4Rel3 δ l₀ l₁ g₀ g₁ g₂ g₃)
        = Polynomial.C ((coordX f * ((algebraMap k _ l₀ + algebraMap k _ l₁ * coordX f + coordY f) ^ 2 -
            coordX f ^ 2 * (coordX f * (coordX f - algebraMap k _ δ)) ^ 2)) ^ 2 -
          (algebraMap k _ δ *
              (coordX f * ((algebraMap k _ l₀ + algebraMap k _ l₁ * coordX f + coordY f) ^ 2 -
                coordX f ^ 2 * (coordX f * (coordX f - algebraMap k _ δ)) ^ 2)) *
              (algebraMap k _ l₀ + algebraMap k _ l₁ * coordX f + coordY f) ^ 2 +
            2 * (algebraMap k _ l₁ * (coordX f * (coordX f * (coordX f - algebraMap k _ δ))) +
                algebraMap k _ l₀ * (coordX f * (coordX f - algebraMap k _ δ))) *
              (algebraMap k _ l₀ + algebraMap k _ l₁ * coordX f + coordY f) ^ 3 +
            algebraMap k _ g₃ * (coordX f * (coordX f * (coordX f - algebraMap k _ δ))) ^ 2 *
              (coordX f * ((algebraMap k _ l₀ + algebraMap k _ l₁ * coordX f + coordY f) ^ 2 -
                coordX f ^ 2 * (coordX f * (coordX f - algebraMap k _ δ)) ^ 2)) +
            algebraMap k _ g₂ * (coordX f * (coordX f * (coordX f - algebraMap k _ δ))) *
              (coordX f * (coordX f - algebraMap k _ δ)) *
              (coordX f * ((algebraMap k _ l₀ + algebraMap k _ l₁ * coordX f + coordY f) ^ 2 -
                coordX f ^ 2 * (coordX f * (coordX f - algebraMap k _ δ)) ^ 2)) +
            algebraMap k _ g₁ * (coordX f * (coordX f - algebraMap k _ δ)) ^ 2 *
              (coordX f * ((algebraMap k _ l₀ + algebraMap k _ l₁ * coordX f + coordY f) ^ 2 -
                coordX f ^ 2 * (coordX f * (coordX f - algebraMap k _ δ)) ^ 2)) +
            algebraMap k _ g₀ * (coordX f * (coordX f - algebraMap k _ δ)) ^ 2 *
              (algebraMap k _ l₀ + algebraMap k _ l₁ * coordX f + coordY f) ^ 2 -
            2 * (coordX f * (coordX f * (coordX f - algebraMap k _ δ))) ^ 2 *
              (algebraMap k _ l₁ * (coordX f * (coordX f * (coordX f - algebraMap k _ δ))) +
                algebraMap k _ l₀ * (coordX f * (coordX f - algebraMap k _ δ))) *
              (algebraMap k _ l₀ + algebraMap k _ l₁ * coordX f + coordY f) -
            algebraMap k _ g₀ * (coordX f * (coordX f * (coordX f - algebraMap k _ δ))) ^ 2 *
              (coordX f * (coordX f - algebraMap k _ δ)) ^ 2)) * Polynomial.X ^ 4 := by
          unfold deg4Rel3; dsimp only
          simp only [map_sub, map_add, map_mul, map_pow, hX0, hX1, hX2, hX3, hC, map_ofNat]
          ring
      _ = 0 := by rw [h0, map_zero, zero_mul]

lemma deg4_elim (δ l₀ l₁ g₀ g₁ g₂ g₃ : k) :
    (MvPolynomial.X 1 - MvPolynomial.C δ * MvPolynomial.X 0) * deg4Rel1 -
      MvPolynomial.X 0 * deg4Rel2 δ l₀ l₁ g₀ g₁ g₂ g₃ =
      -embed3to4 (deg4Quartic δ l₀ l₁ g₀ g₁ g₂ g₃) := by
  unfold deg4Rel1 deg4Rel2 embed3to4 deg4Quartic
  simp only [map_sub, map_add, map_mul, map_pow, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, MvPolynomial.algebraMap_eq]
  ring

lemma deg4Quartic_mem_ideal (δ l₀ l₁ g₀ g₁ g₂ g₃ : k) :
    embed3to4 (deg4Quartic δ l₀ l₁ g₀ g₁ g₂ g₃) ∈ deg4Ideal δ l₀ l₁ g₀ g₁ g₂ g₃ := by
  have h1 : deg4Rel1 ∈ deg4Ideal δ l₀ l₁ g₀ g₁ g₂ g₃ :=
    Ideal.subset_span (Set.mem_insert _ _)
  have h2 : deg4Rel2 δ l₀ l₁ g₀ g₁ g₂ g₃ ∈ deg4Ideal δ l₀ l₁ g₀ g₁ g₂ g₃ :=
    Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  have hsub := Ideal.sub_mem _ (Ideal.mul_mem_left _ (MvPolynomial.X 1 - MvPolynomial.C δ * MvPolynomial.X 0) h1)
    (Ideal.mul_mem_left _ (MvPolynomial.X 0) h2)
  rw [deg4_elim] at hsub
  exact neg_mem_iff.mp hsub

lemma coeff_monomial_pair {a b c d : ℕ} (r : k) :
    MvPolynomial.coeff (Finsupp.single (0 : Fin 2) a + Finsupp.single (1 : Fin 2) b)
      (MvPolynomial.monomial (Finsupp.single (0 : Fin 2) c + Finsupp.single (1 : Fin 2) d) r) =
      if a = c ∧ b = d then r else 0 := by
  rw [MvPolynomial.coeff_monomial]
  have hiff : (Finsupp.single (0 : Fin 2) c + Finsupp.single (1 : Fin 2) d =
      Finsupp.single (0 : Fin 2) a + Finsupp.single (1 : Fin 2) b) ↔ (a = c ∧ b = d) := by
    constructor
    · intro h
      have h0 := congr_arg (fun f : Fin 2 →₀ ℕ => f 0) h
      have h1 := congr_arg (fun f : Fin 2 →₀ ℕ => f 1) h
      simp at h0 h1
      exact ⟨h0.symm, h1.symm⟩
    · rintro ⟨rfl, rfl⟩; rfl
  by_cases h : a = c ∧ b = d
  · rw [if_pos (hiff.mpr h), if_pos h]
  · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h]

lemma deg4Quartic_aff_coeffs (δ l₀ l₁ g₀ g₁ g₂ g₃ : k) :
    let qAff := affineChartAt001 (deg4Quartic δ l₀ l₁ g₀ g₁ g₂ g₃)
    MvPolynomial.coeff 0 qAff = 0 ∧
    MvPolynomial.coeff (Finsupp.single 0 1) qAff = 0 ∧
    MvPolynomial.coeff (Finsupp.single 1 1) qAff = 0 ∧
    MvPolynomial.coeff (Finsupp.single 0 2) qAff = 0 ∧
    MvPolynomial.coeff (Finsupp.single 0 1 + Finsupp.single 1 1) qAff = -δ ∧
    MvPolynomial.coeff (Finsupp.single 1 2) qAff = 1 ∧
    MvPolynomial.coeff (Finsupp.single 0 3) qAff = -2 * l₀ := by
  have hq : affineChartAt001 (deg4Quartic δ l₀ l₁ g₀ g₁ g₂ g₃) =
      MvPolynomial.monomial (Finsupp.single 0 0 + Finsupp.single 1 2) (1 : k) +
      MvPolynomial.monomial (Finsupp.single 0 1 + Finsupp.single 1 1) (-δ) +
      MvPolynomial.monomial (Finsupp.single 0 2 + Finsupp.single 1 1) (-2 * l₁) +
      MvPolynomial.monomial (Finsupp.single 0 3 + Finsupp.single 1 0) (-2 * l₀) +
      MvPolynomial.monomial (Finsupp.single 0 0 + Finsupp.single 1 4) (-1 : k) +
      MvPolynomial.monomial (Finsupp.single 0 1 + Finsupp.single 1 3) (-g₃) +
      MvPolynomial.monomial (Finsupp.single 0 2 + Finsupp.single 1 2) (-g₂) +
      MvPolynomial.monomial (Finsupp.single 0 3 + Finsupp.single 1 1) (-g₁) +
      MvPolynomial.monomial (Finsupp.single 0 4 + Finsupp.single 1 0) (-g₀) := by
    unfold affineChartAt001 deg4Quartic
    simp only [map_sub, map_add, map_mul, map_pow, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, MvPolynomial.algebraMap_eq]
    simp [MvPolynomial.monomial_eq, Finsupp.prod_single_index]
    ring
  dsimp only
  rw [hq]
  have e0 : (0 : Fin 2 →₀ ℕ) = Finsupp.single 0 0 + Finsupp.single 1 0 := by simp
  have e1 : Finsupp.single (0 : Fin 2) 1 = Finsupp.single 0 1 + Finsupp.single 1 0 := by simp
  have e2 : Finsupp.single (1 : Fin 2) 1 = Finsupp.single 0 0 + Finsupp.single 1 1 := by simp
  have e3 : Finsupp.single (0 : Fin 2) 2 = Finsupp.single 0 2 + Finsupp.single 1 0 := by simp
  have e5 : Finsupp.single (1 : Fin 2) 2 = Finsupp.single 0 0 + Finsupp.single 1 2 := by simp
  have e6 : Finsupp.single (0 : Fin 2) 3 = Finsupp.single 0 3 + Finsupp.single 1 0 := by simp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [e0]; simp only [MvPolynomial.coeff_add, coeff_monomial_pair]; norm_num
  · rw [e1]; simp only [MvPolynomial.coeff_add, coeff_monomial_pair]; norm_num
  · rw [e2]; simp only [MvPolynomial.coeff_add, coeff_monomial_pair]; norm_num
  · rw [e3]; simp only [MvPolynomial.coeff_add, coeff_monomial_pair]; norm_num
  · simp only [MvPolynomial.coeff_add, coeff_monomial_pair]; norm_num
  · rw [e5]; simp only [MvPolynomial.coeff_add, coeff_monomial_pair]; norm_num
  · rw [e6]; simp only [MvPolynomial.coeff_add, coeff_monomial_pair]; norm_num

/-! ### Normal-form basis & reduction modulo `deg4Ideal` -/

def wdeg4 (m : Fin 4 →₀ ℕ) : ℕ :=
  m 0 + m 1 + m 2 + 2 * m 3

noncomputable def deg4NFMon (n : ℕ) (i : Fin (4 * n - 1)) : MvPolynomial (Fin 4) k :=
  if i.val < n + 1 then
    MvPolynomial.X 0 ^ (n - i.val) * MvPolynomial.X 1 ^ i.val
  else if i.val < 2 * n + 1 then
    let j := i.val - (n + 1)
    MvPolynomial.X 0 ^ (n - 1 - j) * MvPolynomial.X 1 ^ j * MvPolynomial.X 2
  else if i.val < 3 * n then
    let k' := i.val - (2 * n + 1) + 2
    MvPolynomial.X 0 ^ (n - k') * MvPolynomial.X 2 ^ k'
  else if i.val < 4 * n - 2 then
    let k' := i.val - 3 * n + 2
    MvPolynomial.X 0 ^ (n - 1 - k') * MvPolynomial.X 1 * MvPolynomial.X 2 ^ k'
  else
    MvPolynomial.X 2 ^ (n - 2) * MvPolynomial.X 3

def deg4InNF (δ l₀ l₁ g₀ g₁ g₂ g₃ : k) (n : ℕ) (P : MvPolynomial (Fin 4) k) : Prop :=
  if n = 0 then
    ∃ c : k, P - MvPolynomial.C c ∈ deg4Ideal δ l₀ l₁ g₀ g₁ g₂ g₃
  else
    ∃ c : Fin (4 * n - 1) → k,
      P - ∑ i : Fin (4 * n - 1), MvPolynomial.C (c i) * deg4NFMon n i ∈
        deg4Ideal δ l₀ l₁ g₀ g₁ g₂ g₃

lemma deg4InNF_add {δ l₀ l₁ g₀ g₁ g₂ g₃ : k} {n : ℕ} {P Q : MvPolynomial (Fin 4) k}
    (hP : deg4InNF δ l₀ l₁ g₀ g₁ g₂ g₃ n P) (hQ : deg4InNF δ l₀ l₁ g₀ g₁ g₂ g₃ n Q) :
    deg4InNF δ l₀ l₁ g₀ g₁ g₂ g₃ n (P + Q) := by
  unfold deg4InNF at hP hQ ⊢
  by_cases hn : n = 0
  · rw [if_pos hn] at hP hQ ⊢
    obtain ⟨c1, h1⟩ := hP; obtain ⟨c2, h2⟩ := hQ
    refine ⟨c1 + c2, ?_⟩
    have hsum := Ideal.add_mem _ h1 h2
    convert hsum using 1; rw [map_add]; ring
  · rw [if_neg hn] at hP hQ ⊢
    obtain ⟨c1, h1⟩ := hP; obtain ⟨c2, h2⟩ := hQ
    refine ⟨c1 + c2, ?_⟩
    have hsum := Ideal.add_mem _ h1 h2
    convert hsum using 1
    simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]; ring

lemma deg4InNF_C_mul {δ l₀ l₁ g₀ g₁ g₂ g₃ : k} {n : ℕ} (a : k) {P : MvPolynomial (Fin 4) k}
    (hP : deg4InNF δ l₀ l₁ g₀ g₁ g₂ g₃ n P) :
    deg4InNF δ l₀ l₁ g₀ g₁ g₂ g₃ n (MvPolynomial.C a * P) := by
  unfold deg4InNF at hP ⊢
  by_cases hn : n = 0
  · rw [if_pos hn] at hP ⊢
    obtain ⟨c, h⟩ := hP
    refine ⟨a * c, ?_⟩
    have hmul := Ideal.mul_mem_left _ (MvPolynomial.C a) h
    convert hmul using 1; rw [map_mul]; ring
  · rw [if_neg hn] at hP ⊢
    obtain ⟨c, h⟩ := hP
    refine ⟨fun i => a * c i, ?_⟩
    have hmul := Ideal.mul_mem_left _ (MvPolynomial.C a) h
    convert hmul using 1
    simp only [map_mul, mul_assoc, ← Finset.mul_sum]; ring

lemma deg4InNF_of_sub_mem {δ l₀ l₁ g₀ g₁ g₂ g₃ : k} {n : ℕ} {P Q : MvPolynomial (Fin 4) k}
    (hdiff : P - Q ∈ deg4Ideal δ l₀ l₁ g₀ g₁ g₂ g₃)
    (hQ : deg4InNF δ l₀ l₁ g₀ g₁ g₂ g₃ n Q) :
    deg4InNF δ l₀ l₁ g₀ g₁ g₂ g₃ n P := by
  unfold deg4InNF at hQ ⊢
  by_cases hn : n = 0
  · rw [if_pos hn] at hQ ⊢
    obtain ⟨c, hc⟩ := hQ
    refine ⟨c, ?_⟩
    have hsum := Ideal.add_mem _ hdiff hc
    convert hsum using 1; ring
  · rw [if_neg hn] at hQ ⊢
    obtain ⟨c, hc⟩ := hQ
    refine ⟨c, ?_⟩
    have hsum := Ideal.add_mem _ hdiff hc
    convert hsum using 1; ring

lemma deg4InNF_single {δ l₀ l₁ g₀ g₁ g₂ g₃ : k} {n : ℕ} (hn : 1 ≤ n)
    (i0 : Fin (4 * n - 1)) :
    deg4InNF δ l₀ l₁ g₀ g₁ g₂ g₃ n (deg4NFMon n i0) := by
  unfold deg4InNF
  rw [if_neg (by omega)]
  refine ⟨fun i => if i = i0 then 1 else 0, ?_⟩
  have hsum : (∑ i : Fin (4 * n - 1), MvPolynomial.C (if i = i0 then (1 : k) else 0) * deg4NFMon n i) =
      deg4NFMon n i0 := by
    rw [Finset.sum_eq_single i0]
    · simp
    · intro i _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_univ i0) h
  rw [hsum, sub_self]
  exact Ideal.zero_mem _

lemma deg4_d0_nf (δ l₀ l₁ g₀ g₁ g₂ g₃ : k) (c b a : ℕ) :
    deg4InNF δ l₀ l₁ g₀ g₁ g₂ g₃ (a + b + c)
      (MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b * MvPolynomial.X 2 ^ c) := by
  induction c using Nat.strong_induction_on generalizing b a with
  | _ c ihc =>
    induction b using Nat.strong_induction_on generalizing a with
    | _ b ihb =>
      by_cases h0 : a + b + c = 0
      · have ha : a = 0 := by omega
        have hb : b = 0 := by omega
        have hc : c = 0 := by omega
        subst ha; subst hb; subst hc
        unfold deg4InNF; rw [if_pos rfl]
        exact ⟨1, by simp⟩
      · have hn : 1 ≤ a + b + c := by omega
        by_cases hc0 : c = 0
        · subst hc0
          let i0 : Fin (4 * (a + b + 0) - 1) := ⟨b, by omega⟩
          have hmon : (deg4NFMon (k := k) (a + b + 0) i0) =
              MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b * MvPolynomial.X 2 ^ 0 := by
            unfold deg4NFMon
            have hi : i0.val < a + b + 0 + 1 := by dsimp only [i0]; omega
            rw [if_pos hi]
            have hsub : a + b + 0 - i0.val = a := by dsimp only [i0]; omega
            rw [hsub]; simp [i0]
          rw [← hmon]
          exact deg4InNF_single hn i0
        · by_cases hc1 : c = 1
          · subst hc1
            let i0 : Fin (4 * (a + b + 1) - 1) := ⟨(a + b + 1) + 1 + b, by omega⟩
            have hmon : (deg4NFMon (k := k) (a + b + 1) i0) =
                MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b * MvPolynomial.X 2 ^ 1 := by
              unfold deg4NFMon
              have hi1 : ¬ i0.val < a + b + 1 + 1 := by dsimp only [i0]; omega
              have hi2 : i0.val < 2 * (a + b + 1) + 1 := by dsimp only [i0]; omega
              rw [if_neg hi1, if_pos hi2]
              have h1 : i0.val - (a + b + 1 + 1) = b := by dsimp only [i0]; omega
              have h2 : a + b + 1 - 1 - (i0.val - (a + b + 1 + 1)) = a := by omega
              dsimp only; rw [h2, h1, pow_one]
            rw [← hmon]
            exact deg4InNF_single hn i0
          · by_cases hb0 : b = 0
            · subst hb0
              let i0 : Fin (4 * (a + 0 + c) - 1) := ⟨2 * (a + 0 + c) + 1 + (c - 2), by omega⟩
              have hmon : (deg4NFMon (k := k) (a + 0 + c) i0) =
                  MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ 0 * MvPolynomial.X 2 ^ c := by
                unfold deg4NFMon
                have hi1 : ¬ i0.val < a + 0 + c + 1 := by dsimp only [i0]; omega
                have hi2 : ¬ i0.val < 2 * (a + 0 + c) + 1 := by dsimp only [i0]; omega
                have hi3 : i0.val < 3 * (a + 0 + c) := by dsimp only [i0]; omega
                rw [if_neg hi1, if_neg hi2, if_pos hi3]
                have h1 : i0.val - (2 * (a + 0 + c) + 1) + 2 = c := by dsimp only [i0]; omega
                have h2 : a + 0 + c - (i0.val - (2 * (a + 0 + c) + 1) + 2) = a := by omega
                dsimp only; rw [h2, h1]; simp
              rw [← hmon]
              exact deg4InNF_single hn i0
            · by_cases hb1 : b = 1
              · subst hb1
                let i0 : Fin (4 * (a + 1 + c) - 1) := ⟨3 * (a + 1 + c) + (c - 2), by omega⟩
                have hmon : (deg4NFMon (k := k) (a + 1 + c) i0) =
                    MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ 1 * MvPolynomial.X 2 ^ c := by
                  unfold deg4NFMon
                  have hi1 : ¬ i0.val < a + 1 + c + 1 := by dsimp only [i0]; omega
                  have hi2 : ¬ i0.val < 2 * (a + 1 + c) + 1 := by dsimp only [i0]; omega
                  have hi3 : ¬ i0.val < 3 * (a + 1 + c) := by dsimp only [i0]; omega
                  have hi4 : i0.val < 4 * (a + 1 + c) - 2 := by dsimp only [i0]; omega
                  rw [if_neg hi1, if_neg hi2, if_neg hi3, if_pos hi4]
                  have h1 : i0.val - 3 * (a + 1 + c) + 2 = c := by dsimp only [i0]; omega
                  have h2 : a + 1 + c - 1 - (i0.val - 3 * (a + 1 + c) + 2) = a := by omega
                  dsimp only; rw [h2, h1, pow_one]
                rw [← hmon]
                exact deg4InNF_single hn i0
              · have hQmem := deg4Quartic_mem_ideal δ l₀ l₁ g₀ g₁ g₂ g₃
                have hb2 : (MvPolynomial.X 1 : MvPolynomial (Fin 4) k) ^ b =
                    MvPolynomial.X 1 ^ (b - 2) * MvPolynomial.X 1 ^ 2 := by
                  rw [← pow_add, Nat.sub_add_cancel (by omega)]
                have hc2 : (MvPolynomial.X 2 : MvPolynomial (Fin 4) k) ^ c =
                    MvPolynomial.X 2 ^ (c - 2) * MvPolynomial.X 2 ^ 2 := by
                  rw [← pow_add, Nat.sub_add_cancel (by omega)]
                have h1 := deg4InNF_C_mul δ (ihb (b - 1) (by omega) (a + 1))
                have h2 := deg4InNF_C_mul (2 * l₁) (ihc (c - 1) (by omega) (b - 1) (a + 2))
                have h3 := deg4InNF_C_mul (2 * l₀) (ihc (c - 1) (by omega) (b - 2) (a + 3))
                have h4 := ihc (c - 2) (by omega) (b + 2) a
                have h5 := deg4InNF_C_mul g₃ (ihc (c - 2) (by omega) (b + 1) (a + 1))
                have h6 := deg4InNF_C_mul g₂ (ihc (c - 2) (by omega) b (a + 2))
                have h7 := deg4InNF_C_mul g₁ (ihc (c - 2) (by omega) (b - 1) (a + 3))
                have h8 := deg4InNF_C_mul g₀ (ihc (c - 2) (by omega) (b - 2) (a + 4))
                have e1 : a + 1 + (b - 1) + c = a + b + c := by omega
                have e2 : a + 2 + (b - 1) + (c - 1) = a + b + c := by omega
                have e3 : a + 3 + (b - 2) + (c - 1) = a + b + c := by omega
                have e4 : a + (b + 2) + (c - 2) = a + b + c := by omega
                have e5 : a + 1 + (b + 1) + (c - 2) = a + b + c := by omega
                have e6 : a + 2 + b + (c - 2) = a + b + c := by omega
                have e7 : a + 3 + (b - 1) + (c - 2) = a + b + c := by omega
                have e8 : a + 4 + (b - 2) + (c - 2) = a + b + c := by omega
                rw [e1] at h1; rw [e2] at h2; rw [e3] at h3; rw [e4] at h4
                rw [e5] at h5; rw [e6] at h6; rw [e7] at h7; rw [e8] at h8
                have hsum := deg4InNF_add (deg4InNF_add (deg4InNF_add (deg4InNF_add
                  (deg4InNF_add (deg4InNF_add (deg4InNF_add h1 h2) h3) h4) h5) h6) h7) h8
                refine deg4InNF_of_sub_mem ?_ hsum
                have hmul := Ideal.mul_mem_left _
                  (MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ (b - 2) * MvPolynomial.X 2 ^ (c - 2)) hQmem
                convert hmul using 1
                unfold embed3to4 deg4Quartic
                simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, MvPolynomial.aeval_C,
                  MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
                  MvPolynomial.algebraMap_eq]
                have hb1' : (MvPolynomial.X 1 : MvPolynomial (Fin 4) k) ^ (b - 1) =
                    MvPolynomial.X 1 ^ (b - 2) * MvPolynomial.X 1 := by
                  rw [← pow_succ, show b - 2 + 1 = b - 1 by omega]
                have hc1' : (MvPolynomial.X 2 : MvPolynomial (Fin 4) k) ^ (c - 1) =
                    MvPolynomial.X 2 ^ (c - 2) * MvPolynomial.X 2 := by
                  rw [← pow_succ, show c - 2 + 1 = c - 1 by omega]
                simp only [pow_add, pow_one]
                rw [hb2, hc2, hb1', hc1']
                ring

lemma deg4_monomial_nf (δ l₀ l₁ g₀ g₁ g₂ g₃ : k) (d a b c : ℕ) :
    deg4InNF δ l₀ l₁ g₀ g₁ g₂ g₃ (a + b + c + 2 * d)
      (MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b * MvPolynomial.X 2 ^ c * MvPolynomial.X 3 ^ d) := by
  induction d using Nat.strong_induction_on generalizing a b c with
  | _ d ih =>
    by_cases hd0 : d = 0
    · subst hd0
      simpa using deg4_d0_nf δ l₀ l₁ g₀ g₁ g₂ g₃ c b a
    · by_cases hd1 : d = 1
      · subst hd1
        by_cases ha : 0 < a
        · have hR1 : deg4Rel1 ∈ deg4Ideal δ l₀ l₁ g₀ g₁ g₂ g₃ :=
            Ideal.subset_span (Set.mem_insert _ _)
          have h1 := deg4_d0_nf δ l₀ l₁ g₀ g₁ g₂ g₃ (c + 2) (b + 1) (a - 1)
          have h2 := deg4InNF_C_mul (-1 : k) (deg4_d0_nf δ l₀ l₁ g₀ g₁ g₂ g₃ c (b + 3) (a - 1))
          have e1 : a - 1 + (b + 1) + (c + 2) = a + b + c + 2 * 1 := by omega
          have e2 : a - 1 + (b + 3) + c = a + b + c + 2 * 1 := by omega
          rw [e1] at h1; rw [e2] at h2
          refine deg4InNF_of_sub_mem ?_ (deg4InNF_add h1 h2)
          have hmul := Ideal.mul_mem_left _
            (MvPolynomial.X 0 ^ (a - 1) * MvPolynomial.X 1 ^ b * MvPolynomial.X 2 ^ c) hR1
          convert hmul using 1
          unfold deg4Rel1
          have ha' : (MvPolynomial.X 0 : MvPolynomial (Fin 4) k) ^ a =
              MvPolynomial.X 0 ^ (a - 1) * MvPolynomial.X 0 := by
            rw [← pow_succ, Nat.sub_add_cancel ha]
          rw [ha']; simp only [map_neg, map_one]; ring
        · have ha0 : a = 0 := by omega
          subst ha0
          by_cases hb : 0 < b
          · have hR1 : deg4Rel1 ∈ deg4Ideal δ l₀ l₁ g₀ g₁ g₂ g₃ :=
              Ideal.subset_span (Set.mem_insert _ _)
            have hR2 : deg4Rel2 δ l₀ l₁ g₀ g₁ g₂ g₃ ∈ deg4Ideal δ l₀ l₁ g₀ g₁ g₂ g₃ :=
              Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
            have hcomb := Ideal.add_mem _ hR2 (Ideal.mul_mem_left _ (MvPolynomial.C δ) hR1)
            have h1 := deg4InNF_C_mul δ (deg4_d0_nf δ l₀ l₁ g₀ g₁ g₂ g₃ (c + 2) b 0)
            have h2 := deg4InNF_C_mul (2 * l₁) (deg4_d0_nf δ l₀ l₁ g₀ g₁ g₂ g₃ (c + 1) b 1)
            have h3 := deg4InNF_C_mul (2 * l₀) (deg4_d0_nf δ l₀ l₁ g₀ g₁ g₂ g₃ (c + 1) (b - 1) 2)
            have h4 := deg4InNF_C_mul g₃ (deg4_d0_nf δ l₀ l₁ g₀ g₁ g₂ g₃ c (b + 2) 0)
            have h5 := deg4InNF_C_mul g₂ (deg4_d0_nf δ l₀ l₁ g₀ g₁ g₂ g₃ c (b + 1) 1)
            have h6 := deg4InNF_C_mul g₁ (deg4_d0_nf δ l₀ l₁ g₀ g₁ g₂ g₃ c b 2)
            have h7 := deg4InNF_C_mul g₀ (deg4_d0_nf δ l₀ l₁ g₀ g₁ g₂ g₃ c (b - 1) 3)
            have e1 : 0 + b + (c + 2) = 0 + b + c + 2 * 1 := by omega
            have e2 : 1 + b + (c + 1) = 0 + b + c + 2 * 1 := by omega
            have e3 : 2 + (b - 1) + (c + 1) = 0 + b + c + 2 * 1 := by omega
            have e4 : 0 + (b + 2) + c = 0 + b + c + 2 * 1 := by omega
            have e5 : 1 + (b + 1) + c = 0 + b + c + 2 * 1 := by omega
            have e6 : 2 + b + c = 0 + b + c + 2 * 1 := by omega
            have e7 : 3 + (b - 1) + c = 0 + b + c + 2 * 1 := by omega
            rw [e1] at h1; rw [e2] at h2; rw [e3] at h3; rw [e4] at h4
            rw [e5] at h5; rw [e6] at h6; rw [e7] at h7
            have hsum := deg4InNF_add (deg4InNF_add (deg4InNF_add (deg4InNF_add
              (deg4InNF_add (deg4InNF_add h1 h2) h3) h4) h5) h6) h7
            refine deg4InNF_of_sub_mem ?_ hsum
            have hmul := Ideal.mul_mem_left _ (MvPolynomial.X 1 ^ (b - 1) * MvPolynomial.X 2 ^ c) hcomb
            convert hmul using 1
            unfold deg4Rel1 deg4Rel2
            have hb' : (MvPolynomial.X 1 : MvPolynomial (Fin 4) k) ^ b =
                MvPolynomial.X 1 ^ (b - 1) * MvPolynomial.X 1 := by
              rw [← pow_succ, Nat.sub_add_cancel hb]
            have hb2' : (MvPolynomial.X 1 : MvPolynomial (Fin 4) k) ^ (b + 1) =
                MvPolynomial.X 1 ^ (b - 1) * MvPolynomial.X 1 ^ 2 := by
              rw [← pow_add]; congr 1; omega
            have hb3' : (MvPolynomial.X 1 : MvPolynomial (Fin 4) k) ^ (b + 2) =
                MvPolynomial.X 1 ^ (b - 1) * MvPolynomial.X 1 ^ 3 := by
              rw [← pow_add]; congr 1; omega
            rw [hb', hb2', hb3']; simp only [map_add, map_mul, map_ofNat]; ring
          · have hb0 : b = 0 := by omega
            subst hb0
            set n := 0 + 0 + c + 2 * 1
            have hn : 1 ≤ n := by omega
            let i0 : Fin (4 * n - 1) := ⟨4 * n - 2, by omega⟩
            have hmon : (deg4NFMon (k := k) n i0) =
                MvPolynomial.X 0 ^ 0 * MvPolynomial.X 1 ^ 0 * MvPolynomial.X 2 ^ c * MvPolynomial.X 3 ^ 1 := by
              unfold deg4NFMon
              have hi1 : ¬ i0.val < n + 1 := by dsimp only [i0, n]; omega
              have hi2 : ¬ i0.val < 2 * n + 1 := by dsimp only [i0, n]; omega
              have hi3 : ¬ i0.val < 3 * n := by dsimp only [i0, n]; omega
              have hi4 : ¬ i0.val < 4 * n - 2 := by dsimp only [i0, n]; omega
              rw [if_neg hi1, if_neg hi2, if_neg hi3, if_neg hi4]
              have hsub : n - 2 = c := by omega
              simp [hsub]
            rw [← hmon]
            exact deg4InNF_single hn i0
      · have hR3 : deg4Rel3 δ l₀ l₁ g₀ g₁ g₂ g₃ ∈ deg4Ideal δ l₀ l₁ g₀ g₁ g₂ g₃ :=
          Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))
        have h1 := deg4InNF_C_mul δ (ih (d - 1) (by omega) a b (c + 2))
        have h2 := deg4InNF_C_mul (2 * l₁) (ih (d - 2) (by omega) a (b + 1) (c + 3))
        have h3 := deg4InNF_C_mul (2 * l₀) (ih (d - 2) (by omega) (a + 1) b (c + 3))
        have h4 := deg4InNF_C_mul g₃ (ih (d - 1) (by omega) a (b + 2) c)
        have h5 := deg4InNF_C_mul g₂ (ih (d - 1) (by omega) (a + 1) (b + 1) c)
        have h6 := deg4InNF_C_mul g₁ (ih (d - 1) (by omega) (a + 2) b c)
        have h7 := deg4InNF_C_mul g₀ (ih (d - 2) (by omega) (a + 2) b (c + 2))
        have h8 := deg4InNF_C_mul (-2 * l₁) (ih (d - 2) (by omega) a (b + 3) (c + 1))
        have h9 := deg4InNF_C_mul (-2 * l₀) (ih (d - 2) (by omega) (a + 1) (b + 2) (c + 1))
        have h10 := deg4InNF_C_mul (-g₀) (ih (d - 2) (by omega) (a + 2) (b + 2) c)
        have e1 : a + b + (c + 2) + 2 * (d - 1) = a + b + c + 2 * d := by omega
        have e2 : a + (b + 1) + (c + 3) + 2 * (d - 2) = a + b + c + 2 * d := by omega
        have e3 : a + 1 + b + (c + 3) + 2 * (d - 2) = a + b + c + 2 * d := by omega
        have e4 : a + (b + 2) + c + 2 * (d - 1) = a + b + c + 2 * d := by omega
        have e5 : a + 1 + (b + 1) + c + 2 * (d - 1) = a + b + c + 2 * d := by omega
        have e6 : a + 2 + b + c + 2 * (d - 1) = a + b + c + 2 * d := by omega
        have e7 : a + 2 + b + (c + 2) + 2 * (d - 2) = a + b + c + 2 * d := by omega
        have e8 : a + (b + 3) + (c + 1) + 2 * (d - 2) = a + b + c + 2 * d := by omega
        have e9 : a + 1 + (b + 2) + (c + 1) + 2 * (d - 2) = a + b + c + 2 * d := by omega
        have e10 : a + 2 + (b + 2) + c + 2 * (d - 2) = a + b + c + 2 * d := by omega
        rw [e1] at h1; rw [e2] at h2; rw [e3] at h3; rw [e4] at h4; rw [e5] at h5
        rw [e6] at h6; rw [e7] at h7; rw [e8] at h8; rw [e9] at h9; rw [e10] at h10
        have hsum := deg4InNF_add (deg4InNF_add (deg4InNF_add (deg4InNF_add (deg4InNF_add
          (deg4InNF_add (deg4InNF_add (deg4InNF_add (deg4InNF_add h1 h2) h3) h4) h5) h6) h7) h8) h9) h10
        refine deg4InNF_of_sub_mem ?_ hsum
        have hmul := Ideal.mul_mem_left _
          (MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b * MvPolynomial.X 2 ^ c * MvPolynomial.X 3 ^ (d - 2)) hR3
        convert hmul using 1
        unfold deg4Rel3
        dsimp only
        have hd2 : (MvPolynomial.X 3 : MvPolynomial (Fin 4) k) ^ d =
            MvPolynomial.X 3 ^ (d - 2) * MvPolynomial.X 3 ^ 2 := by
          rw [← pow_add, Nat.sub_add_cancel (by omega)]
        have hd1' : (MvPolynomial.X 3 : MvPolynomial (Fin 4) k) ^ (d - 1) =
            MvPolynomial.X 3 ^ (d - 2) * MvPolynomial.X 3 := by
          rw [← pow_succ, show d - 2 + 1 = d - 1 by omega]
        rw [hd2, hd1']
        simp only [map_neg, map_mul, map_ofNat]
        ring

end Deg4Unified


/-! ## Section 4: Unified Degree-4 Structure Theorem, Point-Valuation Lemmas & Cases 2 & 3 -/

section Deg4Structure

variable {k : Type*} [Field k]

lemma fin4_monomial_eq (m : Fin 4 →₀ ℕ) (c : k) :
    MvPolynomial.monomial m c =
      MvPolynomial.C c *
        (MvPolynomial.X 0 ^ m 0 * MvPolynomial.X 1 ^ m 1 *
         MvPolynomial.X 2 ^ m 2 * MvPolynomial.X 3 ^ m 3) := by
  rw [MvPolynomial.monomial_eq]
  congr 1
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  rw [Fin.prod_univ_four]

lemma fin3_monomial_eq (m : Fin 3 →₀ ℕ) (c : k) :
    MvPolynomial.monomial m c =
      MvPolynomial.C c *
        (MvPolynomial.X 0 ^ m 0 * MvPolynomial.X 1 ^ m 1 * MvPolynomial.X 2 ^ m 2) := by
  rw [MvPolynomial.monomial_eq]
  congr 1
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  rw [Fin.prod_univ_three]

lemma deg4Map_monomial_pow (f : Polynomial k) (δ l₀ l₁ : k) (a b c d : ℕ) :
    let D0 : HyperellipticCoordRing f := coordX f * (coordX f - algebraMap k _ δ)
    let Ly : HyperellipticCoordRing f := algebraMap k _ l₀ + algebraMap k _ l₁ * coordX f + coordY f
    let T0 : HyperellipticCoordRing f := coordX f * (Ly ^ 2 - coordX f ^ 2 * D0 ^ 2)
    deg4Map f δ l₀ l₁ (MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b * MvPolynomial.X 2 ^ c * MvPolynomial.X 3 ^ d) =
      Polynomial.C (D0 ^ a * (coordX f * D0) ^ b * Ly ^ c * T0 ^ d) * Polynomial.X ^ (a + b + c + 2 * d) := by
  dsimp only
  simp only [map_mul, map_pow, deg4Map_X0, deg4Map_X1, deg4Map_X2, deg4Map_X3, mul_pow]
  have hpow : (Polynomial.X : Polynomial (HyperellipticCoordRing f)) ^ (a + b + c + 2 * d) =
      Polynomial.X ^ a * Polynomial.X ^ b * Polynomial.X ^ c * Polynomial.X ^ (2 * d) := by
    simp only [pow_add]
  rw [hpow]
  ring

lemma deg4Map_NFMon_eq_C_mul_X_pow (f : Polynomial k) (δ l₀ l₁ : k) {n : ℕ} (hn : 1 ≤ n)
    (i : Fin (4 * n - 1)) :
    deg4Map f δ l₀ l₁ (deg4NFMon n i) =
      Polynomial.C ((deg4Map f δ l₀ l₁ (deg4NFMon n i)).coeff n) * Polynomial.X ^ n := by
  have haux : ∀ a b c d : ℕ, a + b + c + 2 * d = n →
      deg4Map f δ l₀ l₁ (MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b * MvPolynomial.X 2 ^ c * MvPolynomial.X 3 ^ d) =
        Polynomial.C ((deg4Map f δ l₀ l₁ (MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b *
          MvPolynomial.X 2 ^ c * MvPolynomial.X 3 ^ d)).coeff n) * Polynomial.X ^ n := by
    intro a b c d habcd
    rw [deg4Map_monomial_pow, habcd, Polynomial.coeff_C_mul_X_pow, if_pos rfl]
  unfold deg4NFMon
  split_ifs with h1 h2 h3 h4
  · have h := haux (n - i.val) i.val 0 0 (by omega)
    simpa using h
  · have h := haux (n - 1 - (i.val - (n + 1))) (i.val - (n + 1)) 1 0 (by omega)
    simpa using h
  · have h := haux (n - (i.val - (2 * n + 1) + 2)) 0 (i.val - (2 * n + 1) + 2) 0 (by omega)
    simpa using h
  · have h := haux (n - 1 - (i.val - 3 * n + 2)) 1 (i.val - 3 * n + 2) 0 (by omega)
    simpa using h
  · have h := haux 0 0 (n - 2) 1 (by have := i.isLt; omega)
    simpa using h

lemma coordEquiv_D0 (f : Polynomial k) (δ : k) :
    coordEquiv f (coordX f * (coordX f - algebraMap k _ δ)) =
      ⟨Polynomial.X * (Polynomial.X - Polynomial.C δ), 0⟩ := by
  rw [map_mul, map_sub, coordEquiv_coordX, AlgEquiv.commutes, qr_algebraMap]
  apply QR.ext <;> simp [qr_mul_p, qr_mul_q, qr_sub_p, qr_sub_q]

lemma coordEquiv_xD0 (f : Polynomial k) (δ : k) :
    coordEquiv f (coordX f * (coordX f * (coordX f - algebraMap k _ δ))) =
      ⟨Polynomial.X * (Polynomial.X * (Polynomial.X - Polynomial.C δ)), 0⟩ := by
  rw [map_mul, coordEquiv_coordX, coordEquiv_D0]
  apply QR.ext <;> simp [qr_mul_p, qr_mul_q]

lemma coordEquiv_Ly (f : Polynomial k) (l₀ l₁ : k) :
    coordEquiv f (algebraMap k _ l₀ + algebraMap k _ l₁ * coordX f + coordY f) =
      ⟨Polynomial.C l₀ + Polynomial.C l₁ * Polynomial.X, 1⟩ := by
  rw [map_add, map_add, map_mul, AlgEquiv.commutes, AlgEquiv.commutes, qr_algebraMap, qr_algebraMap,
    coordEquiv_coordX, coordEquiv_coordY]
  apply QR.ext <;> simp [qr_add_p, qr_add_q, qr_mul_p, qr_mul_q]

lemma coordEquiv_pure_pow (f : Polynomial k) (P : Polynomial k) (n : ℕ) :
    (⟨P, 0⟩ : QR f) ^ n = ⟨P ^ n, 0⟩ := by
  induction n with
  | zero => apply QR.ext <;> simp [qr_one_p, qr_one_q]
  | succ m ih =>
    rw [pow_succ, ih, pow_succ]
    apply QR.ext <;> simp [qr_mul_p, qr_mul_q]

lemma deg4_D0_mul_inj (f : Polynomial k) (δ : k) {h₁ h₂ : HyperellipticCoordRing f}
    (heq : (coordX f * (coordX f - algebraMap k _ δ)) * h₁ =
           (coordX f * (coordX f - algebraMap k _ δ)) * h₂) : h₁ = h₂ := by
  have hD0_ne : (Polynomial.X * (Polynomial.X - Polynomial.C δ) : Polynomial k) ≠ 0 :=
    (Polynomial.monic_X.mul (Polynomial.monic_X_sub_C δ)).ne_zero
  have h1 := map_mul (coordEquiv f) (coordX f * (coordX f - algebraMap k _ δ)) h₁
  have h2 := map_mul (coordEquiv f) (coordX f * (coordX f - algebraMap k _ δ)) h₂
  have hqr : coordEquiv f (coordX f * (coordX f - algebraMap k _ δ)) * coordEquiv f h₁ =
      coordEquiv f (coordX f * (coordX f - algebraMap k _ δ)) * coordEquiv f h₂ := by
    rw [← h1, ← h2, heq]
  rw [coordEquiv_D0] at hqr
  apply (coordEquiv f).injective
  apply QR.ext
  · have hp := congr_arg QR.p hqr
    simp only [qr_mul_p, zero_mul, add_zero] at hp
    exact mul_left_cancel₀ hD0_ne hp
  · have hq := congr_arg QR.q hqr
    simp only [qr_mul_q, zero_mul, add_zero] at hq
    exact mul_left_cancel₀ hD0_ne hq

lemma deg4_v1_top (f : Polynomial k) (δ : k) (n : ℕ) :
    let v1 : HyperellipticCoordRing f := (coordX f * (coordX f * (coordX f - algebraMap k _ δ))) ^ n
    (coordEquiv f v1).p.coeff (3 * n) = 1 ∧ (coordEquiv f v1).q = 0 := by
  dsimp only
  rw [map_pow, coordEquiv_xD0, coordEquiv_pure_pow]
  refine ⟨?_, rfl⟩
  have hbase_monic : (Polynomial.X * (Polynomial.X * (Polynomial.X - Polynomial.C δ)) : Polynomial k).Monic :=
    Polynomial.monic_X.mul (Polynomial.monic_X.mul (Polynomial.monic_X_sub_C δ))
  have hbase_deg : (Polynomial.X * (Polynomial.X * (Polynomial.X - Polynomial.C δ)) : Polynomial k).natDegree = 3 := by
    rw [Polynomial.natDegree_mul Polynomial.X_ne_zero
          (Polynomial.monic_X.mul (Polynomial.monic_X_sub_C δ)).ne_zero,
        Polynomial.natDegree_mul Polynomial.X_ne_zero (Polynomial.monic_X_sub_C δ).ne_zero,
        Polynomial.natDegree_X, Polynomial.natDegree_X_sub_C]
  have hpow_monic := hbase_monic.pow n
  have hpow_deg : ((Polynomial.X * (Polynomial.X * (Polynomial.X - Polynomial.C δ))) ^ n : Polynomial k).natDegree = 3 * n := by
    rw [hbase_monic.natDegree_pow, hbase_deg]; ring
  rw [← hpow_deg]
  exact hpow_monic.coeff_natDegree

lemma deg4_v2_top (f : Polynomial k) (δ l₀ l₁ : k) {n : ℕ} (hn : 1 ≤ n) :
    let v2 : HyperellipticCoordRing f :=
      (coordX f * (coordX f * (coordX f - algebraMap k _ δ))) ^ (n - 1) *
        (algebraMap k _ l₀ + algebraMap k _ l₁ * coordX f + coordY f)
    (coordEquiv f v2).p.coeff (3 * n) = 0 ∧ (coordEquiv f v2).q.coeff (3 * n - 3) = 1 := by
  dsimp only
  rw [map_mul, map_pow, coordEquiv_xD0, coordEquiv_pure_pow, coordEquiv_Ly]
  have hbase_monic : (Polynomial.X * (Polynomial.X * (Polynomial.X - Polynomial.C δ)) : Polynomial k).Monic :=
    Polynomial.monic_X.mul (Polynomial.monic_X.mul (Polynomial.monic_X_sub_C δ))
  have hbase_deg : (Polynomial.X * (Polynomial.X * (Polynomial.X - Polynomial.C δ)) : Polynomial k).natDegree = 3 := by
    rw [Polynomial.natDegree_mul Polynomial.X_ne_zero
          (Polynomial.monic_X.mul (Polynomial.monic_X_sub_C δ)).ne_zero,
        Polynomial.natDegree_mul Polynomial.X_ne_zero (Polynomial.monic_X_sub_C δ).ne_zero,
        Polynomial.natDegree_X, Polynomial.natDegree_X_sub_C]
  have hpow_monic := hbase_monic.pow (n - 1)
  have hpow_deg : ((Polynomial.X * (Polynomial.X * (Polynomial.X - Polynomial.C δ))) ^ (n - 1) : Polynomial k).natDegree =
      3 * n - 3 := by
    rw [hbase_monic.natDegree_pow, hbase_deg]; omega
  constructor
  · simp only [qr_mul_p, zero_mul, add_zero]
    apply Polynomial.coeff_eq_zero_of_natDegree_lt
    have hLdeg : (Polynomial.C l₀ + Polynomial.C l₁ * Polynomial.X).natDegree ≤ 1 := by
      refine le_trans (Polynomial.natDegree_add_le _ _) (max_le (by simp) ?_)
      exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
    refine lt_of_le_of_lt (Polynomial.natDegree_mul_le) ?_
    omega
  · simp only [qr_mul_q, mul_one, zero_mul, add_zero]
    rw [← hpow_deg]
    exact hpow_monic.coeff_natDegree

noncomputable def finProdLinearEquiv (a b : ℕ) :
    ((Fin a → k) × (Fin b → k)) ≃ₗ[k] (Fin (a + b) → k) where
  toFun p i := if h : i.val < a then p.1 ⟨i.val, h⟩ else p.2 ⟨i.val - a, by have := i.isLt; omega⟩
  map_add' p q := by funext i; by_cases h : i.val < a <;> simp [h]
  map_smul' c p := by funext i; by_cases h : i.val < a <;> simp [h]
  invFun v := (fun i => v ⟨i.val, by have := i.isLt; omega⟩, fun j => v ⟨a + j.val, by have := j.isLt; omega⟩)
  left_inv p := by
    ext i
    · dsimp only; rw [dif_pos i.isLt]
    · dsimp only
      have h : ¬ (a + i.val < a) := by omega
      rw [dif_neg h]
      exact congrArg p.2 (Fin.ext (by dsimp only; omega))
  right_inv v := by
    funext i
    dsimp only
    by_cases h : i.val < a
    · rw [dif_pos h]
    · rw [dif_neg h]; congr 1; exact Fin.ext (by dsimp only; omega)


end Deg4Structure

end Helpers

end OMA.S_mo_206473

namespace OMA.S_mo_206473

section Deg4Structure

variable {k : Type*} [Field k]


lemma C_mul_X_pow_eq (R : Type*) [CommRing R] (a : R) (n : ℕ) :
    (Polynomial.C a * Polynomial.X) ^ n = Polynomial.C (a ^ n) * Polynomial.X ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_succ, pow_succ, ih, Polynomial.C_mul]; ring

lemma C_mul_X_pow_mul {R : Type*} [CommRing R] (a b : R) (m n : ℕ) :
    (Polynomial.C a * Polynomial.X ^ m) * (Polynomial.C b * Polynomial.X ^ n) =
      Polynomial.C (a * b) * Polynomial.X ^ (m + n) := by
  rw [map_mul Polynomial.C a b, pow_add]; ring

lemma C_mul_X_pow_mul_X {R : Type*} [CommRing R] (a b : R) (m : ℕ) :
    (Polynomial.C a * Polynomial.X ^ m) * (Polynomial.C b * Polynomial.X) =
      Polynomial.C (a * b) * Polynomial.X ^ (m + 1) := by
  rw [map_mul Polynomial.C a b, pow_succ]; ring

lemma C_mul_X_mul_X_pow {R : Type*} [CommRing R] (a b : R) (m : ℕ) :
    (Polynomial.C a * Polynomial.X) * (Polynomial.C b * Polynomial.X ^ m) =
      Polynomial.C (a * b) * Polynomial.X ^ (m + 1) := by
  rw [map_mul Polynomial.C a b, pow_succ]; ring

lemma deg4Map_X1_pow (f : Polynomial k) (δ l₀ l₁ : k) (n : ℕ) :
    deg4Map f δ l₀ l₁ (MvPolynomial.X 1 ^ n) =
      Polynomial.C ((coordX f * (coordX f * (coordX f - algebraMap k _ δ))) ^ n) * Polynomial.X ^ n := by
  rw [map_pow, deg4Map_X1, C_mul_X_pow_eq]

lemma deg4Map_X2_pow (f : Polynomial k) (δ l₀ l₁ : k) (n : ℕ) :
    deg4Map f δ l₀ l₁ (MvPolynomial.X 2 ^ n) =
      Polynomial.C ((algebraMap k _ l₀ + algebraMap k _ l₁ * coordX f + coordY f) ^ n) * Polynomial.X ^ n := by
  rw [map_pow, deg4Map_X2, C_mul_X_pow_eq]

noncomputable def deg4BasisMap (f : Polynomial k) (δ l₀ l₁ : k)
    (H : ℕ → Submodule k (HyperellipticCoordRing f))
    (hH_mem : ∀ P : MvPolynomial (Fin 4) k, deg4Map f δ l₀ l₁ P ∈ gradedSectionCarrier f H)
    (n : ℕ) : (Fin (4 * n - 1) → k) →ₗ[k] H n where
  toFun c :=
    ⟨∑ i : Fin (4 * n - 1), c i • (deg4Map f δ l₀ l₁ (deg4NFMon n i)).coeff n,
      Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (hH_mem (deg4NFMon n i) n))⟩
  map_add' c₁ c₂ := by
    apply Subtype.ext
    simp only [Submodule.coe_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' a c := by
    apply Subtype.ext
    simp only [SetLike.val_smul, RingHom.id_apply, Pi.smul_apply, smul_eq_mul, Finset.smul_sum, mul_smul]

lemma deg4BasisMap_eq (f : Polynomial k) (δ l₀ l₁ : k)
    (H : ℕ → Submodule k (HyperellipticCoordRing f))
    (hH_mem : ∀ P : MvPolynomial (Fin 4) k, deg4Map f δ l₀ l₁ P ∈ gradedSectionCarrier f H)
    (n : ℕ) (c : Fin (4 * n - 1) → k) :
    (deg4BasisMap f δ l₀ l₁ H hH_mem n c).1 =
      (deg4Map f δ l₀ l₁ (∑ i : Fin (4 * n - 1), MvPolynomial.C (c i) * deg4NFMon n i)).coeff n := by
  change (∑ i : Fin (4 * n - 1), c i • (deg4Map f δ l₀ l₁ (deg4NFMon n i)).coeff n) = _
  rw [map_sum, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [map_mul, deg4Map_C, Polynomial.coeff_C_mul]
  exact Algebra.smul_def (c i) ((deg4Map f δ l₀ l₁ (deg4NFMon n i)).coeff n)

lemma deg4_step_nf (δ l₀ l₁ g₀ g₁ g₂ g₃ : k) {m : ℕ} (hm1 : 1 ≤ m)
    (cPrev : Fin (4 * m - 1) → k) (a : Fin 4 → k) :
    let P_h : MvPolynomial (Fin 4) k := ∑ i : Fin (4 * m - 1), MvPolynomial.C (cPrev i) * deg4NFMon m i
    let P : MvPolynomial (Fin 4) k :=
      MvPolynomial.X 0 * P_h +
      MvPolynomial.C (a 0) * MvPolynomial.X 2 ^ (m + 1) +
      MvPolynomial.C (a 1) * (MvPolynomial.X 2 ^ (m + 1 - 2) * MvPolynomial.X 3) +
      MvPolynomial.C (a 2) * MvPolynomial.X 1 ^ (m + 1) +
      MvPolynomial.C (a 3) * (MvPolynomial.X 1 ^ (m + 1 - 1) * MvPolynomial.X 2)
    deg4InNF δ l₀ l₁ g₀ g₁ g₂ g₃ (m + 1) P := by
  intro P_h P
  have hX0_Ph : deg4InNF δ l₀ l₁ g₀ g₁ g₂ g₃ (m + 1) (MvPolynomial.X 0 * P_h) := by
    dsimp only [P_h]
    rw [Finset.mul_sum]
    have hzero : deg4InNF δ l₀ l₁ g₀ g₁ g₂ g₃ (m + 1) 0 := by
      unfold deg4InNF; rw [if_neg (by omega)]; exact ⟨0, by simp⟩
    refine Finset.induction_on Finset.univ hzero ?_
    intro i S hiS ihS
    rw [Finset.sum_insert hiS]
    refine deg4InNF_add ?_ ihS
    have hre : MvPolynomial.X 0 * (MvPolynomial.C (cPrev i) * deg4NFMon m i) =
        MvPolynomial.C (cPrev i) * (MvPolynomial.X 0 * deg4NFMon m i) := by ring
    rw [hre]
    apply deg4InNF_C_mul
    have hX0_mon : deg4InNF δ l₀ l₁ g₀ g₁ g₂ g₃ (m + 1) (MvPolynomial.X 0 * deg4NFMon m i) := by
      unfold deg4NFMon
      split_ifs with h1 h2 h3 h4
      · have h := deg4_monomial_nf δ l₀ l₁ g₀ g₁ g₂ g₃ 0 (m - i.val + 1) i.val 0
        have he : m - i.val + 1 + i.val + 0 + 2 * 0 = m + 1 := by omega
        rw [he] at h; convert h using 1; ring
      · have h := deg4_monomial_nf δ l₀ l₁ g₀ g₁ g₂ g₃ 0 (m - 1 - (i.val - (m + 1)) + 1) (i.val - (m + 1)) 1
        have he : m - 1 - (i.val - (m + 1)) + 1 + (i.val - (m + 1)) + 1 + 2 * 0 = m + 1 := by omega
        rw [he] at h; convert h using 1; ring
      · have h := deg4_monomial_nf δ l₀ l₁ g₀ g₁ g₂ g₃ 0 (m - (i.val - (2 * m + 1) + 2) + 1) 0 (i.val - (2 * m + 1) + 2)
        have he : m - (i.val - (2 * m + 1) + 2) + 1 + 0 + (i.val - (2 * m + 1) + 2) + 2 * 0 = m + 1 := by omega
        rw [he] at h; convert h using 1; ring
      · have h := deg4_monomial_nf δ l₀ l₁ g₀ g₁ g₂ g₃ 0 (m - 1 - (i.val - 3 * m + 2) + 1) 1 (i.val - 3 * m + 2)
        have he : m - 1 - (i.val - 3 * m + 2) + 1 + 1 + (i.val - 3 * m + 2) + 2 * 0 = m + 1 := by omega
        rw [he] at h; convert h using 1; ring
      · have h := deg4_monomial_nf δ l₀ l₁ g₀ g₁ g₂ g₃ 1 1 0 (m - 2)
        have he : 1 + 0 + (m - 2) + 2 * 1 = m + 1 := by have := i.isLt; omega
        rw [he] at h; convert h using 1; ring
    exact hX0_mon
  have ht0 : deg4InNF δ l₀ l₁ g₀ g₁ g₂ g₃ (m + 1) (MvPolynomial.C (a 0) * MvPolynomial.X 2 ^ (m + 1)) := by
    apply deg4InNF_C_mul
    have h := deg4_monomial_nf δ l₀ l₁ g₀ g₁ g₂ g₃ 0 0 0 (m + 1)
    simpa using h
  have ht1 : deg4InNF δ l₀ l₁ g₀ g₁ g₂ g₃ (m + 1) (MvPolynomial.C (a 1) * (MvPolynomial.X 2 ^ (m + 1 - 2) * MvPolynomial.X 3)) := by
    apply deg4InNF_C_mul
    have h := deg4_monomial_nf δ l₀ l₁ g₀ g₁ g₂ g₃ 1 0 0 (m + 1 - 2)
    have he : 0 + 0 + (m + 1 - 2) + 2 * 1 = m + 1 := by omega
    rw [he] at h; convert h using 1; ring
  have ht2 : deg4InNF δ l₀ l₁ g₀ g₁ g₂ g₃ (m + 1) (MvPolynomial.C (a 2) * MvPolynomial.X 1 ^ (m + 1)) := by
    apply deg4InNF_C_mul
    have h := deg4_monomial_nf δ l₀ l₁ g₀ g₁ g₂ g₃ 0 0 (m + 1) 0
    simpa using h
  have ht3 : deg4InNF δ l₀ l₁ g₀ g₁ g₂ g₃ (m + 1) (MvPolynomial.C (a 3) * (MvPolynomial.X 1 ^ (m + 1 - 1) * MvPolynomial.X 2)) := by
    apply deg4InNF_C_mul
    have h := deg4_monomial_nf δ l₀ l₁ g₀ g₁ g₂ g₃ 0 0 (m + 1 - 1) 1
    have he : 0 + (m + 1 - 1) + 1 + 2 * 0 = m + 1 := by omega
    rw [he] at h; convert h using 1; ring
  exact deg4InNF_add (deg4InNF_add (deg4InNF_add (deg4InNF_add hX0_Ph ht0) ht1) ht2) ht3

lemma deg4_dim_and_surj {f : Polynomial k} {δ l₀ l₁ g₀ g₁ g₂ g₃ : k}
    (hf_eq : f = (Polynomial.C l₀ + Polynomial.C l₁ * Polynomial.X) ^ 2 +
      (Polynomial.X * (Polynomial.X - Polynomial.C δ)) *
        (Polynomial.X ^ 4 + Polynomial.C g₃ * Polynomial.X ^ 3 + Polynomial.C g₂ * Polynomial.X ^ 2 +
          Polynomial.C g₁ * Polynomial.X + Polynomial.C g₀))
    (H : ℕ → Submodule k (HyperellipticCoordRing f))
    (hH_deg : ∀ n, H n ≤ degBound f (3 * n))
    (hH_mem : ∀ P : MvPolynomial (Fin 4) k, deg4Map f δ l₀ l₁ P ∈ gradedSectionCarrier f H)
    (hH_mul_D0 : ∀ n, ∀ g ∈ H n, (coordX f * (coordX f - algebraMap k _ δ)) * g ∈ H (n + 1))
    (hH1 : ∀ g ∈ H 1, ∃ c₀ c₁ c₂ : k,
      g = algebraMap k _ c₀ * (coordX f * (coordX f - algebraMap k _ δ)) +
          algebraMap k _ c₁ * (coordX f * (coordX f * (coordX f - algebraMap k _ δ))) +
          algebraMap k _ c₂ * (algebraMap k _ l₀ + algebraMap k _ l₁ * coordX f + coordY f))
    (hH_step : ∀ n : ℕ, 2 ≤ n →
      let D0 : HyperellipticCoordRing f := coordX f * (coordX f - algebraMap k _ δ)
      let Ly : HyperellipticCoordRing f := algebraMap k _ l₀ + algebraMap k _ l₁ * coordX f + coordY f
      let T0 : HyperellipticCoordRing f := coordX f * (Ly ^ 2 - coordX f ^ 2 * D0 ^ 2)
      ∃ (φ₁ φ₂ : HyperellipticCoordRing f →ₗ[k] k),
        φ₁ (Ly ^ n) ≠ 0 ∧
        φ₁ (T0 * Ly ^ (n - 2)) = 0 ∧
        φ₂ (T0 * Ly ^ (n - 2)) ≠ 0 ∧
        φ₁ ((coordX f * D0) ^ n) = 0 ∧ φ₂ ((coordX f * D0) ^ n) = 0 ∧
        φ₁ ((coordX f * D0) ^ (n - 1) * Ly) = 0 ∧ φ₂ ((coordX f * D0) ^ (n - 1) * Ly) = 0 ∧
        (∀ h ∈ H (n - 1), φ₁ (D0 * h) = 0 ∧ φ₂ (D0 * h) = 0) ∧
        (∀ g ∈ H n, φ₁ g = 0 → φ₂ g = 0 →
          (coordEquiv f g).p.coeff (3 * n) = 0 → (coordEquiv f g).q.coeff (3 * n - 3) = 0 →
          ∃ h ∈ H (n - 1), g = D0 * h)) :
    ∀ n : ℕ, 1 ≤ n →
      Nonempty ((Fin (4 * n - 1) → k) ≃ₗ[k] H n) ∧
      Function.Bijective (deg4BasisMap f δ l₀ l₁ H hH_mem n) := by
  let D0 : HyperellipticCoordRing f := coordX f * (coordX f - algebraMap k _ δ)
  let Ly : HyperellipticCoordRing f := algebraMap k _ l₀ + algebraMap k _ l₁ * coordX f + coordY f
  let T0 : HyperellipticCoordRing f := coordX f * (Ly ^ 2 - coordX f ^ 2 * D0 ^ 2)
  have hker_le : deg4Ideal δ l₀ l₁ g₀ g₁ g₂ g₃ ≤ RingHom.ker (deg4Map f δ l₀ l₁).toRingHom :=
    deg4Ideal_le_ker hf_eq
  have hNF_surj : ∀ {n : ℕ} (hn : 1 ≤ n) (P : MvPolynomial (Fin 4) k),
      deg4InNF δ l₀ l₁ g₀ g₁ g₂ g₃ n P →
      ∃ c : Fin (4 * n - 1) → k, (deg4BasisMap f δ l₀ l₁ H hH_mem n c).1 = (deg4Map f δ l₀ l₁ P).coeff n := by
    intro n hn P hnf
    unfold deg4InNF at hnf
    rw [if_neg (by omega)] at hnf
    obtain ⟨c, hc⟩ := hnf
    refine ⟨c, ?_⟩
    rw [deg4BasisMap_eq f δ l₀ l₁ H hH_mem n c]
    have h0 : deg4Map f δ l₀ l₁ (P - ∑ i : Fin (4 * n - 1), MvPolynomial.C (c i) * deg4NFMon n i) = 0 :=
      hker_le hc
    rw [map_sub, sub_eq_zero] at h0
    rw [h0]
  have hind : ∀ n : ℕ, (hn : 1 ≤ n) →
      Nonempty ((Fin (4 * n - 1) → k) ≃ₗ[k] H n) ∧ Function.Surjective (deg4BasisMap f δ l₀ l₁ H hH_mem n) := by
    intro n
    induction n with
    | zero => intro h; omega
    | succ m ih =>
      intro _
      by_cases hm : m = 0
      · subst hm
        have hsurj1 : Function.Surjective (deg4BasisMap f δ l₀ l₁ H hH_mem 1) := by
          intro ⟨g, hg⟩
          obtain ⟨c0, c1, c2, hgc⟩ := hH1 g hg
          refine ⟨![c0, c1, c2], Subtype.ext ?_⟩
          change (deg4BasisMap f δ l₀ l₁ H hH_mem 1 ![c0, c1, c2]).1 = g
          rw [deg4BasisMap_eq f δ l₀ l₁ H hH_mem 1 ![c0, c1, c2], Fin.sum_univ_three]
          have hm0 : deg4NFMon (k := k) 1 ⟨0, by omega⟩ = MvPolynomial.X 0 := by
            unfold deg4NFMon; simp
          have hm1 : deg4NFMon (k := k) 1 ⟨1, by omega⟩ = MvPolynomial.X 1 := by
            unfold deg4NFMon; simp
          have hm2 : deg4NFMon (k := k) 1 ⟨2, by omega⟩ = MvPolynomial.X 2 := by
            unfold deg4NFMon; simp
          change (deg4Map f δ l₀ l₁ (MvPolynomial.C c0 * deg4NFMon 1 ⟨0, by omega⟩ +
            MvPolynomial.C c1 * deg4NFMon 1 ⟨1, by omega⟩ +
            MvPolynomial.C c2 * deg4NFMon 1 ⟨2, by omega⟩)).coeff 1 = g
          rw [hm0, hm1, hm2, map_add, map_add, map_mul, map_mul, map_mul,
            deg4Map_C, deg4Map_C, deg4Map_C, deg4Map_X0, deg4Map_X1, deg4Map_X2]
          simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_one, mul_one]
          exact hgc.symm
        have hinj1 : Function.Injective (deg4BasisMap f δ l₀ l₁ H hH_mem 1) := by
          rw [injective_iff_map_eq_zero]
          intro v hv
          have hv1 : (deg4BasisMap f δ l₀ l₁ H hH_mem 1 v).1 = 0 := congr_arg Subtype.val hv
          rw [deg4BasisMap_eq f δ l₀ l₁ H hH_mem _ v, Fin.sum_univ_three] at hv1
          have hm0 : deg4NFMon (k := k) 1 ⟨0, by omega⟩ = MvPolynomial.X 0 := by unfold deg4NFMon; simp
          have hm1 : deg4NFMon (k := k) 1 ⟨1, by omega⟩ = MvPolynomial.X 1 := by unfold deg4NFMon; simp
          have hm2 : deg4NFMon (k := k) 1 ⟨2, by omega⟩ = MvPolynomial.X 2 := by unfold deg4NFMon; simp
          change (deg4Map f δ l₀ l₁ (MvPolynomial.C (v 0) * deg4NFMon 1 ⟨0, by omega⟩ +
            MvPolynomial.C (v 1) * deg4NFMon 1 ⟨1, by omega⟩ +
            MvPolynomial.C (v 2) * deg4NFMon 1 ⟨2, by omega⟩)).coeff 1 = 0 at hv1
          rw [hm0, hm1, hm2, map_add, map_add, map_mul, map_mul, map_mul,
            deg4Map_C, deg4Map_C, deg4Map_C, deg4Map_X0, deg4Map_X1, deg4Map_X2] at hv1
          simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_one, mul_one] at hv1
          have hqr := congr_arg (coordEquiv f) hv1
          rw [map_zero, map_add, map_add] at hqr
          rw [map_mul (coordEquiv f) (algebraMap k _ (v 0)),
            map_mul (coordEquiv f) (algebraMap k _ (v 1)),
            map_mul (coordEquiv f) (algebraMap k _ (v 2)),
            AlgEquiv.commutes, AlgEquiv.commutes, AlgEquiv.commutes,
            qr_algebraMap, qr_algebraMap, qr_algebraMap,
            coordEquiv_D0, coordEquiv_xD0, coordEquiv_Ly] at hqr
          have hv2 : v 2 = 0 := by
            have hq := congr_arg QR.q hqr
            simp only [qr_add_q, qr_mul_q, qr_zero_q, mul_zero, zero_mul, add_zero, zero_add, mul_one] at hq
            have hc := congr_arg (fun p : Polynomial k => p.coeff 0) hq
            simpa using hc
          have hp := congr_arg QR.p hqr
          simp only [hv2, map_zero, qr_add_p, qr_mul_p, qr_zero_p, zero_mul, mul_zero, add_zero] at hp
          have hfac : (Polynomial.C (v 0) + Polynomial.C (v 1) * Polynomial.X) *
              (Polynomial.X * (Polynomial.X - Polynomial.C δ)) = 0 := by
            rw [← hp]; ring
          have hD0_ne : (Polynomial.X * (Polynomial.X - Polynomial.C δ) : Polynomial k) ≠ 0 :=
            (Polynomial.monic_X.mul (Polynomial.monic_X_sub_C δ)).ne_zero
          have hlin : Polynomial.C (v 0) + Polynomial.C (v 1) * Polynomial.X = 0 :=
            (mul_eq_zero.mp hfac).resolve_right hD0_ne
          have hv0 : v 0 = 0 := by
            have hc := congr_arg (fun p : Polynomial k => p.coeff 0) hlin
            simpa using hc
          have hv1' : v 1 = 0 := by
            have hc := congr_arg (fun p : Polynomial k => p.coeff 1) hlin
            simpa using hc
          funext i; fin_cases i
          · exact hv0
          · exact hv1'
          · exact hv2
        exact ⟨⟨LinearEquiv.ofBijective (deg4BasisMap f δ l₀ l₁ H hH_mem 1) ⟨hinj1, hsurj1⟩⟩, hsurj1⟩
      · -- Inductive step: n = m + 1 ≥ 2
        have hm1 : 1 ≤ m := by omega
        obtain ⟨⟨ePrev⟩, hsurjPrev⟩ := ih hm1
        obtain ⟨φ₁, φ₂, hφ1u1, hφ1u2, hφ2u2, hφ1v1, hφ2v1, hφ1v2, hφ2v2, hφD0, hstep⟩ :=
          hH_step (m + 1) (by omega)
        set u1 : HyperellipticCoordRing f := Ly ^ (m + 1)
        set u2 : HyperellipticCoordRing f := T0 * Ly ^ (m + 1 - 2)
        set v1 : HyperellipticCoordRing f := (coordX f * D0) ^ (m + 1)
        set v2 : HyperellipticCoordRing f := (coordX f * D0) ^ (m + 1 - 1) * Ly
        have hu1_mem : u1 ∈ H (m + 1) := by
          have h := hH_mem (MvPolynomial.X 2 ^ (m + 1)) (m + 1)
          rw [deg4Map_X2_pow, Polynomial.coeff_C_mul_X_pow, if_pos rfl] at h
          exact h
        have hu2_mem : u2 ∈ H (m + 1) := by
          have h := hH_mem (MvPolynomial.X 3 * MvPolynomial.X 2 ^ (m + 1 - 2)) (m + 1)
          rw [map_mul, deg4Map_X3, deg4Map_X2_pow] at h
          have heq : (Polynomial.C T0 * Polynomial.X ^ 2) *
              (Polynomial.C (Ly ^ (m + 1 - 2)) * Polynomial.X ^ (m + 1 - 2)) =
              Polynomial.C u2 * Polynomial.X ^ (m + 1) := by
            rw [C_mul_X_pow_mul, show 2 + (m + 1 - 2) = m + 1 by omega]
          change ((Polynomial.C T0 * Polynomial.X ^ 2) *
              (Polynomial.C (Ly ^ (m + 1 - 2)) * Polynomial.X ^ (m + 1 - 2))).coeff (m + 1) ∈ H (m + 1) at h
          rw [heq, Polynomial.coeff_C_mul_X_pow, if_pos rfl] at h
          exact h
        have hv1_mem : v1 ∈ H (m + 1) := by
          have h := hH_mem (MvPolynomial.X 1 ^ (m + 1)) (m + 1)
          rw [deg4Map_X1_pow, Polynomial.coeff_C_mul_X_pow, if_pos rfl] at h
          exact h
        have hv2_mem : v2 ∈ H (m + 1) := by
          have h := hH_mem (MvPolynomial.X 1 ^ (m + 1 - 1) * MvPolynomial.X 2) (m + 1)
          rw [map_mul, deg4Map_X1_pow, deg4Map_X2] at h
          have heq : (Polynomial.C ((coordX f * D0) ^ (m + 1 - 1)) * Polynomial.X ^ (m + 1 - 1)) *
              (Polynomial.C Ly * Polynomial.X) =
              Polynomial.C v2 * Polynomial.X ^ (m + 1) := by
            rw [C_mul_X_pow_mul_X, show (m + 1 - 1) + 1 = m + 1 by omega]
          change ((Polynomial.C ((coordX f * D0) ^ (m + 1 - 1)) * Polynomial.X ^ (m + 1 - 1)) *
              (Polynomial.C Ly * Polynomial.X)).coeff (m + 1) ∈ H (m + 1) at h
          rw [heq, Polynomial.coeff_C_mul_X_pow, if_pos rfl] at h
          exact h
        have hD0_top : ∀ h ∈ H m,
            (coordEquiv f (D0 * h)).p.coeff (3 * (m + 1)) = 0 ∧
            (coordEquiv f (D0 * h)).q.coeff (3 * (m + 1) - 3) = 0 := by
          intro h hh
          have hdeg := hH_deg m hh
          rw [mem_degBound_iff] at hdeg
          rw [map_mul, coordEquiv_D0]
          have hD0_deg : (Polynomial.X * (Polynomial.X - Polynomial.C δ) : Polynomial k).natDegree = 2 := by
            rw [Polynomial.natDegree_mul Polynomial.X_ne_zero (Polynomial.monic_X_sub_C δ).ne_zero,
              Polynomial.natDegree_X, Polynomial.natDegree_X_sub_C]
          constructor
          · simp only [qr_mul_p, zero_mul, add_zero]
            apply Polynomial.coeff_eq_zero_of_natDegree_lt
            refine lt_of_le_of_lt Polynomial.natDegree_mul_le ?_
            omega
          · simp only [qr_mul_q, zero_mul, add_zero]
            apply Polynomial.coeff_eq_zero_of_natDegree_lt
            refine lt_of_le_of_lt Polynomial.natDegree_mul_le ?_
            have hqdeg := hdeg.2.2 (by omega)
            omega
        have hv1_top := deg4_v1_top f δ (m + 1)
        have hv2_top := deg4_v2_top f δ l₀ l₁ (by omega : 1 ≤ m + 1)
        have hv1_p : (coordEquiv f v1).p.coeff (3 * (m + 1)) = 1 := hv1_top.1
        have hv2_p : (coordEquiv f v2).p.coeff (3 * (m + 1)) = 0 := hv2_top.1
        have hv2_q : (coordEquiv f v2).q.coeff (3 * (m + 1) - 3) = 1 := hv2_top.2
        let stepFwd : (H m × (Fin 4 → k)) →ₗ[k] H (m + 1) :=
          { toFun := fun p =>
              ⟨D0 * p.1.1 + p.2 0 • u1 + p.2 1 • u2 + p.2 2 • v1 + p.2 3 • v2,
                Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
                  (hH_mul_D0 m p.1.1 p.1.2) (Submodule.smul_mem _ _ hu1_mem))
                  (Submodule.smul_mem _ _ hu2_mem)) (Submodule.smul_mem _ _ hv1_mem))
                  (Submodule.smul_mem _ _ hv2_mem)⟩
            map_add' := fun p q => by
              apply Subtype.ext
              simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, Pi.add_apply, add_smul, mul_add]
              ring
            map_smul' := fun c p => by
              apply Subtype.ext
              simp only [Prod.smul_fst, Prod.smul_snd, SetLike.val_smul, RingHom.id_apply,
                Pi.smul_apply, smul_eq_mul, smul_add, mul_smul, mul_smul_comm] }
        have hstep_inj : Function.Injective stepFwd := by
          rw [injective_iff_map_eq_zero]
          rintro ⟨⟨h, hh⟩, a⟩ heq
          have hv : D0 * h + a 0 • u1 + a 1 • u2 + a 2 • v1 + a 3 • v2 = 0 := congr_arg Subtype.val heq
          have hD0_1 : φ₁ (D0 * h) = 0 := (hφD0 h hh).1
          have hD0_2 : φ₂ (D0 * h) = 0 := (hφD0 h hh).2
          have ha0 : a 0 = 0 := by
            have h1 := congr_arg φ₁ hv
            simp only [map_add, map_smul, map_zero, smul_eq_mul, hD0_1, hφ1u2, hφ1v1, hφ1v2,
              mul_zero, zero_add, add_zero] at h1
            exact (mul_eq_zero.mp h1).resolve_right hφ1u1
          have ha1 : a 1 = 0 := by
            have h2 := congr_arg φ₂ hv
            simp only [ha0, zero_smul, add_zero, map_add, map_smul, map_zero, smul_eq_mul,
              hD0_2, hφ2v1, hφ2v2, mul_zero, zero_add] at h2
            exact (mul_eq_zero.mp h2).resolve_right hφ2u2
          have hv' : D0 * h + a 2 • v1 + a 3 • v2 = 0 := by
            simpa [ha0, ha1] using hv
          have ha2 : a 2 = 0 := by
            have hp := congr_arg (fun z => (coordEquiv f z).p.coeff (3 * (m + 1))) hv'
            simp only [map_add, map_smul, map_zero, qr_add_p, qr_smul_p, qr_zero_p,
              Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_zero,
              (hD0_top h hh).1, hv1_p, hv2_p, mul_zero, mul_one, zero_add, add_zero] at hp
            exact hp
          have ha3 : a 3 = 0 := by
            have hq := congr_arg (fun z => (coordEquiv f z).q.coeff (3 * (m + 1) - 3)) hv'
            simp only [ha2, zero_smul, add_zero, map_add, map_smul, map_zero, qr_add_q, qr_smul_q,
              qr_zero_q, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_zero,
              (hD0_top h hh).2, hv2_q, mul_one, zero_add] at hq
            exact hq
          have hh0 : h = 0 := by
            have hdh : D0 * h = D0 * 0 := by simpa [ha2, ha3] using hv'
            exact deg4_D0_mul_inj f δ hdh
          ext
          · exact hh0
          · rename_i i; fin_cases i
            · exact ha0
            · exact ha1
            · exact ha2
            · exact ha3
        have hstep_surj : Function.Surjective stepFwd := by
          intro ⟨g, hg⟩
          let a0 : k := φ₁ g * (φ₁ u1)⁻¹
          let g1 : HyperellipticCoordRing f := g - a0 • u1
          have hg1 : g1 ∈ H (m + 1) := Submodule.sub_mem _ hg (Submodule.smul_mem _ _ hu1_mem)
          have hφ1_g1 : φ₁ g1 = 0 := by
            dsimp only [g1, a0]
            rw [map_sub, map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hφ1u1, mul_one, sub_self]
          let a1 : k := φ₂ g1 * (φ₂ u2)⁻¹
          let g2 : HyperellipticCoordRing f := g1 - a1 • u2
          have hg2 : g2 ∈ H (m + 1) := Submodule.sub_mem _ hg1 (Submodule.smul_mem _ _ hu2_mem)
          have hφ1_g2 : φ₁ g2 = 0 := by
            dsimp only [g2]; rw [map_sub, map_smul, smul_eq_mul, hφ1_g1, hφ1u2, mul_zero, sub_zero]
          have hφ2_g2 : φ₂ g2 = 0 := by
            dsimp only [g2, a1]
            rw [map_sub, map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hφ2u2, mul_one, sub_self]
          let a2 : k := (coordEquiv f g2).p.coeff (3 * (m + 1))
          let g3 : HyperellipticCoordRing f := g2 - a2 • v1
          have hg3 : g3 ∈ H (m + 1) := Submodule.sub_mem _ hg2 (Submodule.smul_mem _ _ hv1_mem)
          have hφ1_g3 : φ₁ g3 = 0 := by
            dsimp only [g3]; rw [map_sub, map_smul, smul_eq_mul, hφ1_g2, hφ1v1, mul_zero, sub_zero]
          have hφ2_g3 : φ₂ g3 = 0 := by
            dsimp only [g3]; rw [map_sub, map_smul, smul_eq_mul, hφ2_g2, hφ2v1, mul_zero, sub_zero]
          have hp_g3 : (coordEquiv f g3).p.coeff (3 * (m + 1)) = 0 := by
            dsimp only [g3, a2]
            simp only [map_sub, map_smul, qr_sub_p, qr_smul_p, Polynomial.coeff_sub,
              Polynomial.coeff_C_mul, hv1_p, mul_one, sub_self]
          let a3 : k := (coordEquiv f g3).q.coeff (3 * (m + 1) - 3)
          let g4 : HyperellipticCoordRing f := g3 - a3 • v2
          have hg4 : g4 ∈ H (m + 1) := Submodule.sub_mem _ hg3 (Submodule.smul_mem _ _ hv2_mem)
          have hφ1_g4 : φ₁ g4 = 0 := by
            dsimp only [g4]; rw [map_sub, map_smul, smul_eq_mul, hφ1_g3, hφ1v2, mul_zero, sub_zero]
          have hφ2_g4 : φ₂ g4 = 0 := by
            dsimp only [g4]; rw [map_sub, map_smul, smul_eq_mul, hφ2_g3, hφ2v2, mul_zero, sub_zero]
          have hp_g4 : (coordEquiv f g4).p.coeff (3 * (m + 1)) = 0 := by
            dsimp only [g4]
            simp only [map_sub, map_smul, qr_sub_p, qr_smul_p, Polynomial.coeff_sub,
              Polynomial.coeff_C_mul, hp_g3, hv2_p, mul_zero, sub_zero]
          have hq_g4 : (coordEquiv f g4).q.coeff (3 * (m + 1) - 3) = 0 := by
            dsimp only [g4, a3]
            simp only [map_sub, map_smul, qr_sub_q, qr_smul_q, Polynomial.coeff_sub,
              Polynomial.coeff_C_mul, hv2_q, mul_one, sub_self]
          obtain ⟨h, hh, hg4_eq⟩ := hstep g4 hg4 hφ1_g4 hφ2_g4 hp_g4 hq_g4
          refine ⟨(⟨h, hh⟩, ![a0, a1, a2, a3]), Subtype.ext ?_⟩
          change D0 * h + a0 • u1 + a1 • u2 + a2 • v1 + a3 • v2 = g
          rw [← hg4_eq]
          dsimp only [g4, g3, g2, g1]
          abel
        have hstepEquiv : (H m × (Fin 4 → k)) ≃ₗ[k] H (m + 1) :=
          LinearEquiv.ofBijective stepFwd ⟨hstep_inj, hstep_surj⟩
        have hdim_eq : 4 * m - 1 + 4 = 4 * (m + 1) - 1 := by omega
        have heq_fin : (Fin (4 * (m + 1) - 1) → k) ≃ₗ[k] H (m + 1) :=
          ((LinearEquiv.funCongrLeft k k (finCongr hdim_eq)).trans
            (finProdLinearEquiv (4 * m - 1) 4).symm).trans
            ((ePrev.prodCongr (LinearEquiv.refl k (Fin 4 → k))).trans hstepEquiv)
        have hsurj_succ : Function.Surjective (deg4BasisMap f δ l₀ l₁ H hH_mem (m + 1)) := by
          intro g
          obtain ⟨⟨h, a⟩, hga⟩ := hstep_surj g
          obtain ⟨cPrev, hcPrev⟩ := hsurjPrev h
          let P_h : MvPolynomial (Fin 4) k :=
            ∑ i : Fin (4 * m - 1), MvPolynomial.C (cPrev i) * deg4NFMon m i
          let P : MvPolynomial (Fin 4) k :=
            MvPolynomial.X 0 * P_h +
            MvPolynomial.C (a 0) * MvPolynomial.X 2 ^ (m + 1) +
            MvPolynomial.C (a 1) * (MvPolynomial.X 2 ^ (m + 1 - 2) * MvPolynomial.X 3) +
            MvPolynomial.C (a 2) * MvPolynomial.X 1 ^ (m + 1) +
            MvPolynomial.C (a 3) * (MvPolynomial.X 1 ^ (m + 1 - 1) * MvPolynomial.X 2)
          have hP_nf : deg4InNF δ l₀ l₁ g₀ g₁ g₂ g₃ (m + 1) P := deg4_step_nf δ l₀ l₁ g₀ g₁ g₂ g₃ hm1 cPrev a
          obtain ⟨c, hc⟩ := hNF_surj (by omega : 1 ≤ m + 1) P hP_nf
          refine ⟨c, Subtype.ext ?_⟩
          rw [hc, ← hga]
          change (deg4Map f δ l₀ l₁ P).coeff (m + 1) = D0 * h.1 + a 0 • u1 + a 1 • u2 + a 2 • v1 + a 3 • v2
          have hPh_val : deg4Map f δ l₀ l₁ P_h = Polynomial.C h.1 * Polynomial.X ^ m := by
            dsimp only [P_h]
            rw [map_sum]
            have h1 : ∑ i : Fin (4 * m - 1), deg4Map f δ l₀ l₁ (MvPolynomial.C (cPrev i) * deg4NFMon m i) =
                ∑ i : Fin (4 * m - 1),
                  Polynomial.C (cPrev i • (deg4Map f δ l₀ l₁ (deg4NFMon m i)).coeff m) * Polynomial.X ^ m := by
              refine Finset.sum_congr rfl (fun i _ => ?_)
              rw [map_mul, deg4Map_C, deg4Map_NFMon_eq_C_mul_X_pow f δ l₀ l₁ hm1 i, ← mul_assoc,
                ← Polynomial.C_mul, Polynomial.coeff_C_mul_X_pow, if_pos rfl]
              exact congrArg (fun z => Polynomial.C z * Polynomial.X ^ m) (Algebra.smul_def (cPrev i) ((deg4Map f δ l₀ l₁ (deg4NFMon m i)).coeff m)).symm
            rw [h1, ← Finset.sum_mul, ← map_sum]
            congr 2
            exact congr_arg Subtype.val hcPrev
          have hm0' : deg4Map f δ l₀ l₁ (MvPolynomial.X 2 ^ (m + 1)) = Polynomial.C u1 * Polynomial.X ^ (m + 1) :=
            deg4Map_X2_pow f δ l₀ l₁ (m + 1)
          have hm1' : deg4Map f δ l₀ l₁ (MvPolynomial.X 2 ^ (m + 1 - 2) * MvPolynomial.X 3) =
              Polynomial.C u2 * Polynomial.X ^ (m + 1) := by
            rw [map_mul, deg4Map_X2_pow, deg4Map_X3, C_mul_X_pow_mul,
              show (m + 1 - 2) + 2 = m + 1 by omega, mul_comm (Ly ^ (m + 1 - 2)) T0]
          have hm2' : deg4Map f δ l₀ l₁ (MvPolynomial.X 1 ^ (m + 1)) = Polynomial.C v1 * Polynomial.X ^ (m + 1) :=
            deg4Map_X1_pow f δ l₀ l₁ (m + 1)
          have hm3' : deg4Map f δ l₀ l₁ (MvPolynomial.X 1 ^ (m + 1 - 1) * MvPolynomial.X 2) =
              Polynomial.C v2 * Polynomial.X ^ (m + 1) := by
            rw [map_mul, deg4Map_X1_pow, deg4Map_X2,
              C_mul_X_pow_mul_X, show (m + 1 - 1) + 1 = m + 1 by omega]
          have ht0 : deg4Map f δ l₀ l₁ (MvPolynomial.X 0 * P_h) = Polynomial.C (D0 * h.1) * Polynomial.X ^ (m + 1) := by
            rw [map_mul, deg4Map_X0, hPh_val]; exact C_mul_X_mul_X_pow D0 h.1 m
          have ht1 : deg4Map f δ l₀ l₁ (MvPolynomial.C (a 0) * MvPolynomial.X 2 ^ (m + 1)) =
              Polynomial.C (a 0 • u1) * Polynomial.X ^ (m + 1) := by
            rw [map_mul, deg4Map_C, hm0', ← mul_assoc, ← Polynomial.C_mul]
            exact congrArg (fun z => Polynomial.C z * Polynomial.X ^ (m + 1)) (Algebra.smul_def (a 0) u1).symm
          have ht2 : deg4Map f δ l₀ l₁ (MvPolynomial.C (a 1) * (MvPolynomial.X 2 ^ (m + 1 - 2) * MvPolynomial.X 3)) =
              Polynomial.C (a 1 • u2) * Polynomial.X ^ (m + 1) := by
            rw [map_mul (deg4Map f δ l₀ l₁) (MvPolynomial.C (a 1)), deg4Map_C, hm1', ← mul_assoc, ← Polynomial.C_mul]
            exact congrArg (fun z => Polynomial.C z * Polynomial.X ^ (m + 1)) (Algebra.smul_def (a 1) u2).symm
          have ht3 : deg4Map f δ l₀ l₁ (MvPolynomial.C (a 2) * MvPolynomial.X 1 ^ (m + 1)) =
              Polynomial.C (a 2 • v1) * Polynomial.X ^ (m + 1) := by
            rw [map_mul, deg4Map_C, hm2', ← mul_assoc, ← Polynomial.C_mul]
            exact congrArg (fun z => Polynomial.C z * Polynomial.X ^ (m + 1)) (Algebra.smul_def (a 2) v1).symm
          have ht4 : deg4Map f δ l₀ l₁ (MvPolynomial.C (a 3) * (MvPolynomial.X 1 ^ (m + 1 - 1) * MvPolynomial.X 2)) =
              Polynomial.C (a 3 • v2) * Polynomial.X ^ (m + 1) := by
            rw [map_mul (deg4Map f δ l₀ l₁) (MvPolynomial.C (a 3)), deg4Map_C, hm3', ← mul_assoc, ← Polynomial.C_mul]
            exact congrArg (fun z => Polynomial.C z * Polynomial.X ^ (m + 1)) (Algebra.smul_def (a 3) v2).symm
          have hP_eval : deg4Map f δ l₀ l₁ P =
              Polynomial.C (D0 * h.1) * Polynomial.X ^ (m + 1) +
              Polynomial.C (a 0 • u1) * Polynomial.X ^ (m + 1) +
              Polynomial.C (a 1 • u2) * Polynomial.X ^ (m + 1) +
              Polynomial.C (a 2 • v1) * Polynomial.X ^ (m + 1) +
              Polynomial.C (a 3 • v2) * Polynomial.X ^ (m + 1) := by
            dsimp only [P]
            rw [map_add, map_add, map_add, map_add, ht0, ht1, ht2, ht3, ht4]
          rw [hP_eval]
          simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, ite_true]
        exact ⟨⟨heq_fin⟩, hsurj_succ⟩
  -- Deduce injectivity of deg4BasisMap f δ l₀ l₁ H hH_mem n for all n ≥ 1!
  have hbasis_inj : ∀ n : ℕ, (hn : 1 ≤ n) → Function.Injective (deg4BasisMap f δ l₀ l₁ H hH_mem n) := by
    intro n hn
    obtain ⟨⟨e⟩, hsurj⟩ := hind n hn
    have hcomp_surj : Function.Surjective (e.symm.toLinearMap.comp (deg4BasisMap f δ l₀ l₁ H hH_mem n)) :=
      e.symm.surjective.comp hsurj
    have hcomp_inj := surjective_fin_linearMap_injective _ hcomp_surj
    intro x y hxy
    exact hcomp_inj (by simp [hxy])
  intro n hn
  exact ⟨(hind n hn).1, hbasis_inj n hn, (hind n hn).2⟩

lemma deg4_all_results {f : Polynomial k} {δ l₀ l₁ g₀ g₁ g₂ g₃ : k}
    (hf_eq : f = (Polynomial.C l₀ + Polynomial.C l₁ * Polynomial.X) ^ 2 +
      (Polynomial.X * (Polynomial.X - Polynomial.C δ)) *
        (Polynomial.X ^ 4 + Polynomial.C g₃ * Polynomial.X ^ 3 + Polynomial.C g₂ * Polynomial.X ^ 2 +
          Polynomial.C g₁ * Polynomial.X + Polynomial.C g₀))
    (H : ℕ → Submodule k (HyperellipticCoordRing f))
    (hH_deg : ∀ n, H n ≤ degBound f (3 * n))
    (hH0 : ∀ g, g ∈ H 0 ↔ ∃ c : k, g = algebraMap k _ c)
    (hH_mem : ∀ P : MvPolynomial (Fin 4) k, deg4Map f δ l₀ l₁ P ∈ gradedSectionCarrier f H)
    (hH_mul_D0 : ∀ n, ∀ g ∈ H n, (coordX f * (coordX f - algebraMap k _ δ)) * g ∈ H (n + 1))
    (hH1 : ∀ g ∈ H 1, ∃ c₀ c₁ c₂ : k,
      g = algebraMap k _ c₀ * (coordX f * (coordX f - algebraMap k _ δ)) +
          algebraMap k _ c₁ * (coordX f * (coordX f * (coordX f - algebraMap k _ δ))) +
          algebraMap k _ c₂ * (algebraMap k _ l₀ + algebraMap k _ l₁ * coordX f + coordY f))
    (hH_step : ∀ n : ℕ, 2 ≤ n →
      let D0 : HyperellipticCoordRing f := coordX f * (coordX f - algebraMap k _ δ)
      let Ly : HyperellipticCoordRing f := algebraMap k _ l₀ + algebraMap k _ l₁ * coordX f + coordY f
      let T0 : HyperellipticCoordRing f := coordX f * (Ly ^ 2 - coordX f ^ 2 * D0 ^ 2)
      ∃ (φ₁ φ₂ : HyperellipticCoordRing f →ₗ[k] k),
        φ₁ (Ly ^ n) ≠ 0 ∧
        φ₁ (T0 * Ly ^ (n - 2)) = 0 ∧
        φ₂ (T0 * Ly ^ (n - 2)) ≠ 0 ∧
        φ₁ ((coordX f * D0) ^ n) = 0 ∧ φ₂ ((coordX f * D0) ^ n) = 0 ∧
        φ₁ ((coordX f * D0) ^ (n - 1) * Ly) = 0 ∧ φ₂ ((coordX f * D0) ^ (n - 1) * Ly) = 0 ∧
        (∀ h ∈ H (n - 1), φ₁ (D0 * h) = 0 ∧ φ₂ (D0 * h) = 0) ∧
        (∀ g ∈ H n, φ₁ g = 0 → φ₂ g = 0 →
          (coordEquiv f g).p.coeff (3 * n) = 0 → (coordEquiv f g).q.coeff (3 * n - 3) = 0 →
          ∃ h ∈ H (n - 1), g = D0 * h)) :
    RingHom.ker (deg4Map f δ l₀ l₁).toRingHom = deg4Ideal δ l₀ l₁ g₀ g₁ g₂ g₃ ∧
    Set.range (deg4Map f δ l₀ l₁) = gradedSectionCarrier f H ∧
    (∀ n : ℕ, 1 ≤ n → Nonempty ((Fin (4 * n - 1) → k) ≃ₗ[k] H n)) ∧
    (∀ P : MvPolynomial (Fin 3) k, P.totalDegree ≤ 3 →
      deg4Map f δ l₀ l₁ (embed3to4 P) = 0 → P = 0) := by
  have hker_le : deg4Ideal δ l₀ l₁ g₀ g₁ g₂ g₃ ≤ RingHom.ker (deg4Map f δ l₀ l₁).toRingHom :=
    deg4Ideal_le_ker hf_eq
  let D0 : HyperellipticCoordRing f := coordX f * (coordX f - algebraMap k _ δ)
  let Ly : HyperellipticCoordRing f := algebraMap k _ l₀ + algebraMap k _ l₁ * coordX f + coordY f
  have hdim_bij := deg4_dim_and_surj hf_eq H hH_deg hH_mem hH_mul_D0 hH1 hH_step
  have hind : ∀ n : ℕ, 1 ≤ n →
      Nonempty ((Fin (4 * n - 1) → k) ≃ₗ[k] H n) ∧
      Function.Surjective (deg4BasisMap f δ l₀ l₁ H hH_mem n) :=
    fun n hn => ⟨(hdim_bij n hn).1, (hdim_bij n hn).2.2⟩
  have hbasis_inj : ∀ n : ℕ, 1 ≤ n → Function.Injective (deg4BasisMap f δ l₀ l₁ H hH_mem n) :=
    fun n hn => (hdim_bij n hn).2.1
  -- Assemble all 4 conclusions!
  refine ⟨?_, ?_, fun n hn => (hind n hn).1, ?_⟩
  · -- 1. RingHom.ker = deg4Ideal
    refine le_antisymm ?_ hker_le
    intro P hP
    change deg4Map f δ l₀ l₁ P = 0 at hP
    let degs : Finset ℕ := P.support.image wdeg4
    let Pdeg : ℕ → MvPolynomial (Fin 4) k := fun n =>
      ∑ m ∈ P.support.filter (fun m => wdeg4 m = n),
        MvPolynomial.monomial m (MvPolynomial.coeff m P)
    have hP_sum : P = ∑ n ∈ degs, Pdeg n := by
      rw [MvPolynomial.as_sum P]
      symm
      exact Finset.sum_fiberwise_of_maps_to (fun m hm => Finset.mem_image_of_mem wdeg4 hm) _
    have hnf_sum : ∀ (S : Finset (Fin 4 →₀ ℕ)) (n : ℕ),
        (∀ m ∈ S, wdeg4 m = n) →
        deg4InNF δ l₀ l₁ g₀ g₁ g₂ g₃ n (∑ m ∈ S, MvPolynomial.monomial m (MvPolynomial.coeff m P)) := by
      intro S n
      induction S using Finset.induction_on with
      | empty =>
        intro _
        unfold deg4InNF; split_ifs
        · exact ⟨0, by simp⟩
        · exact ⟨0, by simp⟩
      | insert m S hmS ih =>
        intro hdeg
        rw [Finset.sum_insert hmS]
        refine deg4InNF_add ?_ (ih (fun m' hm' => hdeg m' (Finset.mem_insert_of_mem hm')))
        rw [fin4_monomial_eq]
        have hm_deg : wdeg4 m = n := hdeg m (Finset.mem_insert_self m S)
        rw [← hm_deg]
        exact deg4InNF_C_mul _ (deg4_monomial_nf δ l₀ l₁ g₀ g₁ g₂ g₃ (m 3) (m 0) (m 1) (m 2))
    have hnf : ∀ n : ℕ, deg4InNF δ l₀ l₁ g₀ g₁ g₂ g₃ n (Pdeg n) := fun n =>
      hnf_sum _ n (fun m hm => (Finset.mem_filter.mp hm).2)
    have hNF_ex : ∀ n : ℕ, ∃ NF : MvPolynomial (Fin 4) k,
        Pdeg n - NF ∈ deg4Ideal δ l₀ l₁ g₀ g₁ g₂ g₃ ∧
        (if n = 0 then ∃ c : k, NF = MvPolynomial.C c
         else ∃ c : Fin (4 * n - 1) → k, NF = ∑ i : Fin (4 * n - 1), MvPolynomial.C (c i) * deg4NFMon n i) := by
      intro n
      have h := hnf n
      unfold deg4InNF at h
      by_cases hn0 : n = 0
      · rw [if_pos hn0] at h
        obtain ⟨c, hc⟩ := h
        exact ⟨MvPolynomial.C c, hc, by rw [if_pos hn0]; exact ⟨c, rfl⟩⟩
      · rw [if_neg hn0] at h
        obtain ⟨c, hc⟩ := h
        exact ⟨∑ i : Fin (4 * n - 1), MvPolynomial.C (c i) * deg4NFMon n i, hc,
          by rw [if_neg hn0]; exact ⟨c, rfl⟩⟩
    choose NF hNF_mem hNF_form using hNF_ex
    have hNF_map_eq : ∀ n : ℕ, deg4Map f δ l₀ l₁ (NF n) =
        Polynomial.C ((deg4Map f δ l₀ l₁ (NF n)).coeff n) * Polynomial.X ^ n := by
      intro n
      have hf := hNF_form n
      by_cases hn0 : n = 0
      · rw [if_pos hn0] at hf
        obtain ⟨c, hc⟩ := hf
        subst hn0
        rw [hc, deg4Map_C, Polynomial.coeff_C_zero, pow_zero, mul_one]
      · rw [if_neg hn0] at hf
        obtain ⟨c, hc⟩ := hf
        rw [hc, map_sum]
        have h1 : ∑ i : Fin (4 * n - 1), deg4Map f δ l₀ l₁ (MvPolynomial.C (c i) * deg4NFMon n i) =
            Polynomial.C (∑ i : Fin (4 * n - 1), c i • (deg4Map f δ l₀ l₁ (deg4NFMon n i)).coeff n) *
              Polynomial.X ^ n := by
          rw [map_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [map_mul, deg4Map_C, deg4Map_NFMon_eq_C_mul_X_pow f δ l₀ l₁ (by omega) i,
            ← mul_assoc, ← Polynomial.C_mul, Polynomial.coeff_C_mul_X_pow, if_pos rfl]
          exact congrArg (fun z => Polynomial.C z * Polynomial.X ^ n) (Algebra.smul_def (c i) ((deg4Map f δ l₀ l₁ (deg4NFMon n i)).coeff n)).symm
        rw [h1, Polynomial.coeff_C_mul_X_pow, if_pos rfl]
    have hNF_sum_zero : deg4Map f δ l₀ l₁ (∑ n ∈ degs, NF n) = 0 := by
      have hdiff : P - ∑ n ∈ degs, NF n ∈ deg4Ideal δ l₀ l₁ g₀ g₁ g₂ g₃ := by
        rw [hP_sum, ← Finset.sum_sub_distrib]
        exact Submodule.sum_mem _ (fun n _ => hNF_mem n)
      have h0 : deg4Map f δ l₀ l₁ (P - ∑ n ∈ degs, NF n) = 0 := hker_le hdiff
      rw [map_sub, hP, zero_sub, neg_eq_zero] at h0
      exact h0
    have hNF_each_zero : ∀ n ∈ degs, NF n = 0 := by
      intro n hn
      have hcoeff : (deg4Map f δ l₀ l₁ (∑ m ∈ degs, NF m)).coeff n = 0 := by
        rw [hNF_sum_zero, Polynomial.coeff_zero]
      rw [map_sum, Polynomial.finsetSum_coeff] at hcoeff
      have hsingle : (∑ m ∈ degs, (deg4Map f δ l₀ l₁ (NF m)).coeff n) =
          (deg4Map f δ l₀ l₁ (NF n)).coeff n := by
        rw [Finset.sum_eq_single n]
        · intro m _ hmn
          rw [hNF_map_eq m, Polynomial.coeff_C_mul_X_pow, if_neg (Ne.symm hmn)]
        · intro h; exact absurd hn h
      rw [hsingle] at hcoeff
      have hf := hNF_form n
      by_cases hn0 : n = 0
      · rw [if_pos hn0] at hf
        obtain ⟨c, hc⟩ := hf
        subst hn0
        rw [hc, deg4Map_C, Polynomial.coeff_C_zero] at hcoeff
        have hc0 : c = 0 := by
          have hqr := congr_arg (coordEquiv f) hcoeff
          rw [AlgEquiv.commutes, qr_algebraMap, map_zero] at hqr
          have hp := congr_arg (fun u : QR f => u.p.coeff 0) hqr
          simpa [qr_zero_p] using hp
        rw [hc, hc0, map_zero]
      · rw [if_neg hn0] at hf
        obtain ⟨c, hc⟩ := hf
        have hbn : deg4BasisMap f δ l₀ l₁ H hH_mem n c = 0 := by
          apply Subtype.ext
          rw [deg4BasisMap_eq f δ l₀ l₁ H hH_mem _ c, ← hc, hcoeff]
          rfl
        have hc0 : c = 0 := (injective_iff_map_eq_zero _).mp (hbasis_inj n (by omega)) c hbn
        rw [hc, hc0]
        simp
    rw [hP_sum]
    refine Submodule.sum_mem _ (fun n hn => ?_)
    have h1 := hNF_mem n
    rwa [hNF_each_zero n hn, sub_zero] at h1
  · -- 2. Set.range = gradedSectionCarrier f H
    ext h
    constructor
    · rintro ⟨P, rfl⟩
      exact hH_mem P
    · intro hh
      have hpiece : ∀ n : ℕ, ∃ P : MvPolynomial (Fin 4) k,
          deg4Map f δ l₀ l₁ P = Polynomial.C (h.coeff n) * Polynomial.X ^ n := by
        intro n
        by_cases hn0 : n = 0
        · subst hn0
          obtain ⟨c, hc⟩ := (hH0 (h.coeff 0)).mp (hh 0)
          refine ⟨MvPolynomial.C c, ?_⟩
          rw [deg4Map_C, ← hc, pow_zero, mul_one]
        · obtain ⟨c, hc⟩ := (hind n (by omega)).2 ⟨h.coeff n, hh n⟩
          refine ⟨∑ i : Fin (4 * n - 1), MvPolynomial.C (c i) * deg4NFMon n i, ?_⟩
          rw [map_sum]
          have h1 : ∑ i : Fin (4 * n - 1), deg4Map f δ l₀ l₁ (MvPolynomial.C (c i) * deg4NFMon n i) =
              Polynomial.C (∑ i : Fin (4 * n - 1), c i • (deg4Map f δ l₀ l₁ (deg4NFMon n i)).coeff n) *
                Polynomial.X ^ n := by
            rw [map_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl (fun i _ => ?_)
            rw [map_mul, deg4Map_C, deg4Map_NFMon_eq_C_mul_X_pow f δ l₀ l₁ (by omega) i,
              ← mul_assoc, ← Polynomial.C_mul, Polynomial.coeff_C_mul_X_pow, if_pos rfl]
            exact congrArg (fun z => Polynomial.C z * Polynomial.X ^ n) (Algebra.smul_def (c i) ((deg4Map f δ l₀ l₁ (deg4NFMon n i)).coeff n)).symm
          rw [h1]
          congr 2
          exact congr_arg Subtype.val hc
      choose Pn hPn using hpiece
      refine ⟨∑ n ∈ h.support, Pn n, ?_⟩
      rw [map_sum]
      calc ∑ n ∈ h.support, deg4Map f δ l₀ l₁ (Pn n)
          = ∑ n ∈ h.support, Polynomial.C (h.coeff n) * Polynomial.X ^ n :=
            Finset.sum_congr rfl (fun n _ => hPn n)
        _ = h := by
            ext m
            rw [Polynomial.finsetSum_coeff]
            by_cases hm : m ∈ h.support
            · rw [Finset.sum_eq_single m]
              · simp
              · intro n _ hne; simp [Ne.symm hne]
              · intro h0; exact absurd hm h0
            · rw [Polynomial.notMem_support_iff.mp hm]
              exact Finset.sum_eq_zero (fun n hn => by
                have hne : m ≠ n := fun heq => hm (heq ▸ hn)
                simp [hne])
  · -- 4. No nonzero cubic relations in X₀, X₁, X₂ alone
    intro P hPdeg hP0
    -- Embed each monomial m of total degree n ≤ 3 directly to a unique index in deg4NFMon n!
    have hm_le : ∀ m ∈ P.support, m 0 + m 1 + m 2 ≤ 3 := by
      intro m hm
      have h1 : (m.sum fun _ e => e) ≤ P.totalDegree := MvPolynomial.le_totalDegree hm
      have h2 : (m.sum fun _ e => e) = m 0 + m 1 + m 2 := by
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_three]
      omega
    -- Show coeff m P = 0 for every m ∈ P.support
    by_contra hPne
    have hsupp_ne : P.support.Nonempty := MvPolynomial.support_nonempty.mpr hPne
    -- Split by degree n ∈ {0, 1, 2, 3}
    have hdeg_zero : ∀ n : ℕ, n ≤ 3 → ∀ m ∈ P.support, m 0 + m 1 + m 2 = n → MvPolynomial.coeff m P = 0 := by
      intro n hn
      -- Map m with m 0 + m 1 + m 2 = n to Fin (4 * n - 1) (for n ≥ 1)
      have hcoeff_n : (deg4Map f δ l₀ l₁ (embed3to4 P)).coeff n = 0 := by
        rw [hP0, Polynomial.coeff_zero]
      have hP_expand : deg4Map f δ l₀ l₁ (embed3to4 P) =
          ∑ m ∈ P.support,
            Polynomial.C (algebraMap k _ (MvPolynomial.coeff m P) *
              (D0 ^ m 0 * (coordX f * D0) ^ m 1 * Ly ^ m 2)) * Polynomial.X ^ (m 0 + m 1 + m 2) := by
        conv_lhs => rw [MvPolynomial.as_sum P]
        rw [map_sum, map_sum]
        refine Finset.sum_congr rfl (fun m _ => ?_)
        rw [fin3_monomial_eq]
        have hemb : embed3to4 (MvPolynomial.C (MvPolynomial.coeff m P) *
            (MvPolynomial.X 0 ^ m 0 * MvPolynomial.X 1 ^ m 1 * MvPolynomial.X 2 ^ m 2)) =
            MvPolynomial.C (MvPolynomial.coeff m P) *
              (MvPolynomial.X 0 ^ m 0 * MvPolynomial.X 1 ^ m 1 * MvPolynomial.X 2 ^ m 2 * MvPolynomial.X 3 ^ 0) := by
          unfold embed3to4
          simp only [map_mul, map_pow, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, MvPolynomial.algebraMap_eq,
            pow_zero, mul_one]
        rw [hemb, map_mul, deg4Map_C, deg4Map_monomial_pow]
        simp only [pow_zero, mul_one, mul_zero, add_zero, ← mul_assoc, ← Polynomial.C_mul]
        congr 2; dsimp only [D0, Ly]; ring
      rw [hP_expand, Polynomial.finsetSum_coeff] at hcoeff_n
      have hfilt : (∑ m ∈ P.support.filter (fun m => m 0 + m 1 + m 2 = n),
          algebraMap k _ (MvPolynomial.coeff m P) *
            (D0 ^ m 0 * (coordX f * D0) ^ m 1 * Ly ^ m 2)) = 0 := by
        rw [← hcoeff_n]
        symm
        rw [← Finset.sum_filter_add_sum_filter_not P.support (fun m => m 0 + m 1 + m 2 = n)]
        have hnot : (∑ m ∈ P.support.filter (fun m => ¬ m 0 + m 1 + m 2 = n),
            (Polynomial.C (algebraMap k _ (MvPolynomial.coeff m P) *
              (D0 ^ m 0 * (coordX f * D0) ^ m 1 * Ly ^ m 2)) * Polynomial.X ^ (m 0 + m 1 + m 2)).coeff n) = 0 :=
          Finset.sum_eq_zero (fun m hm => by
            rw [Polynomial.coeff_C_mul_X_pow, if_neg (Ne.symm (Finset.mem_filter.mp hm).2)])
        rw [hnot, add_zero]
        refine Finset.sum_congr rfl (fun m hm => ?_)
        rw [Polynomial.coeff_C_mul_X_pow, if_pos (Finset.mem_filter.mp hm).2.symm]
      by_cases hn0 : n = 0
      · subst hn0
        intro m hm hdeg0
        have hm0 : m = 0 := by
          ext i; fin_cases i
          · exact show m 0 = 0 by omega
          · exact show m 1 = 0 by omega
          · exact show m 2 = 0 by omega
        subst hm0
        have hsingle : P.support.filter (fun m => m 0 + m 1 + m 2 = 0) = {0} := by
          ext m'; simp only [Finset.mem_filter, Finset.mem_singleton]
          constructor
          · rintro ⟨_, h0⟩; ext i; fin_cases i
            · exact show m' 0 = 0 by omega
            · exact show m' 1 = 0 by omega
            · exact show m' 2 = 0 by omega
          · rintro rfl; exact ⟨hm, by simp⟩
        rw [hsingle, Finset.sum_singleton] at hfilt
        simp only [Finsupp.coe_zero, Pi.zero_apply, pow_zero, mul_one] at hfilt
        have hqr := congr_arg (coordEquiv f) hfilt
        rw [AlgEquiv.commutes, qr_algebraMap, map_zero] at hqr
        have hp := congr_arg (fun u : QR f => u.p.coeff 0) hqr
        simpa [qr_zero_p] using hp
      · -- 1 ≤ n ≤ 3: every m with m 0 + m 1 + m 2 = n has m 1 < 2 ∨ m 2 < 2, so maps into Fin (4 * n - 1) injectively!
        let idx : ∀ (m : Fin 3 →₀ ℕ), m 0 + m 1 + m 2 = n → Fin (4 * n - 1) := fun m h =>
          if h2 : m 2 = 0 then ⟨m 1, by omega⟩
          else if h21 : m 2 = 1 then ⟨n + 1 + m 1, by omega⟩
          else if h10 : m 1 = 0 then ⟨2 * n + 1 + (m 2 - 2), by omega⟩
          else ⟨3 * n + (m 2 - 2), by omega⟩
        have hidx_mon : ∀ (m : Fin 3 →₀ ℕ) (h : m 0 + m 1 + m 2 = n),
            deg4NFMon (k := k) n (idx m h) =
              MvPolynomial.X 0 ^ m 0 * MvPolynomial.X 1 ^ m 1 * MvPolynomial.X 2 ^ m 2 := by
          intro m h
          dsimp only [idx]
          split_ifs with h2 h21 h10
          · unfold deg4NFMon
            rw [if_pos (by dsimp only; omega)]
            have hs : n - m 1 = m 0 := by omega
            rw [hs, h2, pow_zero, mul_one]
          · unfold deg4NFMon
            rw [if_neg (by dsimp only; omega), if_pos (by dsimp only; omega)]
            have h1 : n + 1 + m 1 - (n + 1) = m 1 := by omega
            have h2' : n - 1 - (n + 1 + m 1 - (n + 1)) = m 0 := by omega
            dsimp only; rw [h2', h1, h21, pow_one]
          · unfold deg4NFMon
            rw [if_neg (by dsimp only; omega), if_neg (by dsimp only; omega), if_pos (by dsimp only; omega)]
            have h1 : 2 * n + 1 + (m 2 - 2) - (2 * n + 1) + 2 = m 2 := by omega
            have h2' : n - (2 * n + 1 + (m 2 - 2) - (2 * n + 1) + 2) = m 0 := by omega
            dsimp only; rw [h2', h1, h10, pow_zero, mul_one]
          · have hm1_eq : m 1 = 1 := by omega
            unfold deg4NFMon
            rw [if_neg (by dsimp only; omega), if_neg (by dsimp only; omega),
                if_neg (by dsimp only; omega), if_pos (by dsimp only; omega)]
            have h1 : 3 * n + (m 2 - 2) - 3 * n + 2 = m 2 := by omega
            have h2' : n - 1 - (3 * n + (m 2 - 2) - 3 * n + 2) = m 0 := by omega
            dsimp only; rw [h2', h1, hm1_eq, pow_one]
        have hidx_inj : ∀ (m₁ m₂ : Fin 3 →₀ ℕ) (h₁ : m₁ 0 + m₁ 1 + m₁ 2 = n) (h₂ : m₂ 0 + m₂ 1 + m₂ 2 = n),
            idx m₁ h₁ = idx m₂ h₂ → m₁ = m₂ := by
          intro m₁ m₂ h₁ h₂ heq
          have hv := congr_arg Fin.val heq
          dsimp only [idx] at hv
          have h012 : m₁ 0 = m₂ 0 ∧ m₁ 1 = m₂ 1 ∧ m₁ 2 = m₂ 2 := by
            split_ifs at hv <;> dsimp only at hv <;> exact ⟨by omega, by omega, by omega⟩
          ext i; fin_cases i
          · exact h012.1
          · exact h012.2.1
          · exact h012.2.2
        -- Build the coefficient vector c : Fin (4 * n - 1) → k
        let S := P.support.filter (fun m => m 0 + m 1 + m 2 = n)
        let c : Fin (4 * n - 1) → k := fun i =>
          ∑ m ∈ S, if h : m 0 + m 1 + m 2 = n then if idx m h = i then MvPolynomial.coeff m P else 0 else 0
        have hbm : (deg4BasisMap f δ l₀ l₁ H hH_mem n c).1 = 0 := by
          rw [← hfilt]
          change (∑ i : Fin (4 * n - 1), c i • (deg4Map f δ l₀ l₁ (deg4NFMon n i)).coeff n) = _
          dsimp only [c]
          simp only [Finset.sum_smul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun m hm => ?_)
          have hmdeg : m 0 + m 1 + m 2 = n := (Finset.mem_filter.mp hm).2
          rw [Finset.sum_eq_single (idx m hmdeg)]
          · rw [dif_pos hmdeg, if_pos rfl, hidx_mon m hmdeg]
            have hm' := deg4Map_monomial_pow f δ l₀ l₁ (m 0) (m 1) (m 2) 0
            simp only [pow_zero, mul_one, mul_zero, add_zero, hmdeg] at hm'
            rw [hm', Polynomial.coeff_C_mul_X_pow, if_pos rfl]; exact Algebra.smul_def (MvPolynomial.coeff m P) (D0 ^ m 0 * (coordX f * D0) ^ m 1 * Ly ^ m 2)
          · intro i _ hne
            rw [dif_pos hmdeg, if_neg (Ne.symm hne), zero_smul]
          · intro h; exact absurd (Finset.mem_univ _) h
        have hc0 : c = 0 := (injective_iff_map_eq_zero _).mp (hbasis_inj n (by omega)) c (Subtype.ext hbm)
        intro m hm hmdeg
        have hci := congr_fun hc0 (idx m hmdeg)
        dsimp only [c] at hci
        rw [Finset.sum_eq_single m] at hci
        · simpa [hmdeg] using hci
        · intro m' hm' hne
          have hm'deg : m' 0 + m' 1 + m' 2 = n := (Finset.mem_filter.mp hm').2
          rw [dif_pos hm'deg, if_neg (fun heq => hne (hidx_inj m' m hm'deg hmdeg heq))]
        · intro h; exact absurd (Finset.mem_filter.mpr ⟨hm, hmdeg⟩) h
    obtain ⟨m, hm⟩ := hsupp_ne
    exact MvPolynomial.mem_support_iff.mp hm (hdeg_zero (m 0 + m 1 + m 2) (hm_le m hm) m hm rfl)

end Deg4Structure

end OMA.S_mo_206473

namespace OMA.S_mo_206473

section Cases23

variable {k : Type*} [Field k]

/-! ## Section 4B: Power-Valuation Helpers, Sextic Factorizations & Point-Ideal Lemmas -/

lemma pow_L_add_y_nonWeierstrass (f L : Polynomial k) (a b : k)
    (hfa : f.eval a = b ^ 2) (hLa : L.eval a = b) :
    ∀ m : ℕ, 1 ≤ m →
      let u : HyperellipticCoordRing f := (coordEquiv f).symm ⟨L, 1⟩
      (coordEquiv f (u ^ m)).p.eval a = b * (2 * b) ^ (m - 1) ∧
      (coordEquiv f (u ^ m)).q.eval a = (2 * b) ^ (m - 1) := by
  intro m hm
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hm0 : m = 0
    · subst hm0
      dsimp only
      rw [pow_one, AlgEquiv.apply_symm_apply]
      simp [hLa]
    · obtain ⟨hp, hq⟩ := ih (by omega)
      dsimp only at hp hq ⊢
      rw [pow_succ ((coordEquiv f).symm ⟨L, 1⟩) m, map_mul, AlgEquiv.apply_symm_apply]
      simp only [qr_mul_p, qr_mul_q, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one,
        hLa, hfa, hp, hq]
      have hpow : (2 * b) ^ (m + 1 - 1) = (2 * b) ^ (m - 1) * (2 * b) := by
        rw [← pow_succ]; congr 1; omega
      rw [hpow]
      constructor <;> ring

lemma pow_L_add_y_Weierstrass (f L r s : Polynomial k) (a : k)
    (hf : f = (Polynomial.X - Polynomial.C a) * r)
    (hL : L = (Polynomial.X - Polynomial.C a) * s) :
    ∀ m : ℕ,
      let u : HyperellipticCoordRing f := (coordEquiv f).symm ⟨L, 1⟩
      let t : Polynomial k := Polynomial.X - Polynomial.C a
      (∃ A B : Polynomial k,
        (coordEquiv f (u ^ (2 * m))).p = t ^ m * A ∧
        A.eval a = (r.eval a) ^ m ∧
        (coordEquiv f (u ^ (2 * m))).q = t ^ m * B) ∧
      (∃ A B : Polynomial k,
        (coordEquiv f (u ^ (2 * m + 1))).p = t ^ (m + 1) * A ∧
        (coordEquiv f (u ^ (2 * m + 1))).q = t ^ m * B ∧
        B.eval a = (r.eval a) ^ m) := by
  intro m
  induction m with
  | zero =>
    constructor
    · refine ⟨1, 0, ?_, ?_, ?_⟩ <;> simp [qr_one_p, qr_one_q]
    · refine ⟨s, 1, ?_, ?_, ?_⟩
      · rw [pow_one, AlgEquiv.apply_symm_apply]; simp [hL]
      · rw [pow_one, AlgEquiv.apply_symm_apply]; simp
      · simp
  | succ m ih =>
    obtain ⟨_, ⟨A₁, B₁, hp₁, hq₁, hB₁⟩⟩ := ih
    dsimp only at hp₁ hq₁ hB₁ ⊢
    let u : HyperellipticCoordRing f := (coordEquiv f).symm ⟨L, 1⟩
    let t : Polynomial k := Polynomial.X - Polynomial.C a
    have h2 : ∃ A B : Polynomial k,
        (coordEquiv f (u ^ (2 * (m + 1)))).p = t ^ (m + 1) * A ∧
        A.eval a = (r.eval a) ^ (m + 1) ∧
        (coordEquiv f (u ^ (2 * (m + 1)))).q = t ^ (m + 1) * B := by
      have he : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
      rw [he, pow_succ u (2 * m + 1), map_mul, AlgEquiv.apply_symm_apply]
      simp only [qr_mul_p, qr_mul_q]
      dsimp only [u]
      rw [hp₁, hq₁, hL, hf]
      refine ⟨t * s * A₁ + B₁ * r, A₁ + B₁ * s, ?_, ?_, ?_⟩
      · dsimp only [t]; ring
      · simp [t, hB₁, pow_succ]
      · dsimp only [t]; ring
    obtain ⟨A₂, B₂, hp₂, hA₂, hq₂⟩ := h2
    refine ⟨⟨A₂, B₂, hp₂, hA₂, hq₂⟩, ?_⟩
    rw [pow_succ u (2 * (m + 1)), map_mul, AlgEquiv.apply_symm_apply]
    simp only [qr_mul_p, qr_mul_q, hp₂, hq₂, hL, hf]
    refine ⟨A₂ * s + B₂ * r, A₂ + t * B₂ * s, ?_, ?_, ?_⟩
    · dsimp only [t]; ring
    · dsimp only [t]; ring
    · simp [t, hA₂]

lemma monic_deg6_factor_node {f : Polynomial k} (hf_monic : f.Monic) (hf_deg : f.natDegree = 6)
    (α β : k) (h0 : f.eval 0 = α ^ 2) (h1 : f.eval 1 = β ^ 2) :
    ∃ g₀ g₁ g₂ g₃ : k,
      f = (Polynomial.C α + Polynomial.C (β - α) * Polynomial.X) ^ 2 +
        (Polynomial.X * (Polynomial.X - Polynomial.C 1)) *
          (Polynomial.X ^ 4 + Polynomial.C g₃ * Polynomial.X ^ 3 + Polynomial.C g₂ * Polynomial.X ^ 2 +
            Polynomial.C g₁ * Polynomial.X + Polynomial.C g₀) := by
  let L : Polynomial k := Polynomial.C α + Polynomial.C (β - α) * Polynomial.X
  let H : Polynomial k := f - L ^ 2
  have hL2_deg : (L ^ 2).natDegree ≤ 2 := by
    have hL_deg : L.natDegree ≤ 1 := by
      refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
      · simp
      · exact le_trans Polynomial.natDegree_mul_le (by rw [Polynomial.natDegree_C, Polynomial.natDegree_X])
    exact le_trans Polynomial.natDegree_pow_le (by omega)
  have hH_monic : H.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff]
    have hH_deg : H.natDegree = 6 := by
      have h1' : (L ^ 2).natDegree < f.natDegree := by omega
      rw [show H = f + -(L ^ 2) by ring, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
      · exact hf_deg
      · rw [Polynomial.natDegree_neg]; exact h1'
    rw [hH_deg]
    dsimp only [H]
    rw [Polynomial.coeff_sub, Polynomial.coeff_eq_zero_of_natDegree_lt (show (L ^ 2).natDegree < 6 by omega), sub_zero]
    rw [← hf_deg]; exact hf_monic.leadingCoeff
  have hH_deg : H.natDegree = 6 := by
    have h1' : (L ^ 2).natDegree < f.natDegree := by omega
    rw [show H = f + -(L ^ 2) by ring, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
    · exact hf_deg
    · rw [Polynomial.natDegree_neg]; exact h1'
  have hH0 : H.eval 0 = 0 := by
    dsimp only [H, L]; simp [h0]
  have hH1 : H.eval 1 = 0 := by
    dsimp only [H, L]; simp [h1]
  have hdvd0 : Polynomial.X ∣ H := by
    rw [← sub_zero Polynomial.X, ← map_zero Polynomial.C]
    exact Polynomial.dvd_iff_isRoot.mpr hH0
  obtain ⟨H₁, hH₁⟩ := hdvd0
  have hH₁_eval1 : H₁.eval 1 = 0 := by
    have := congr_arg (Polynomial.eval 1) hH₁
    simp only [hH1, Polynomial.eval_mul, Polynomial.eval_X, one_mul] at this
    exact this.symm
  have hdvd1 : Polynomial.X - Polynomial.C 1 ∣ H₁ := Polynomial.dvd_iff_isRoot.mpr hH₁_eval1
  obtain ⟨G, hG⟩ := hdvd1
  have hH_eq : H = (Polynomial.X * (Polynomial.X - Polynomial.C 1)) * G := by
    rw [hH₁, hG]; ring
  have hD_monic : (Polynomial.X * (Polynomial.X - Polynomial.C (1 : k))).Monic :=
    Polynomial.monic_X.mul (Polynomial.monic_X_sub_C 1)
  have hD_deg : (Polynomial.X * (Polynomial.X - Polynomial.C (1 : k))).natDegree = 2 := by
    rw [Polynomial.natDegree_mul Polynomial.X_ne_zero (Polynomial.monic_X_sub_C 1).ne_zero,
      Polynomial.natDegree_X, Polynomial.natDegree_X_sub_C]
  have hG_ne : G ≠ 0 := by
    intro h0'; rw [h0', mul_zero] at hH_eq; exact hH_monic.ne_zero hH_eq
  have hG_deg : G.natDegree = 4 := by
    have := congr_arg Polynomial.natDegree hH_eq
    rw [hH_deg, Polynomial.natDegree_mul hD_monic.ne_zero hG_ne, hD_deg] at this
    omega
  have hG_monic : G.Monic := by
    rw [Polynomial.Monic]
    have := congr_arg Polynomial.leadingCoeff hH_eq
    rw [hH_monic.leadingCoeff, Polynomial.leadingCoeff_mul, hD_monic.leadingCoeff, one_mul] at this
    exact this.symm
  refine ⟨G.coeff 0, G.coeff 1, G.coeff 2, G.coeff 3, ?_⟩
  have hG_expand : G = Polynomial.X ^ 4 + Polynomial.C (G.coeff 3) * Polynomial.X ^ 3 +
      Polynomial.C (G.coeff 2) * Polynomial.X ^ 2 + Polynomial.C (G.coeff 1) * Polynomial.X +
      Polynomial.C (G.coeff 0) := by
    ext n
    match n with
    | 0 => simp
    | 1 => simp
    | 2 => simp
    | 3 => simp
    | 4 =>
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C]
      simp only [ite_true, show (4 : ℕ) ≠ 3 by omega, show (4 : ℕ) ≠ 2 by omega,
        show (1 : ℕ) ≠ 4 by omega, show (4 : ℕ) ≠ 0 by omega, ite_false, mul_zero, add_zero]
      rw [← hG_deg]; exact hG_monic.leadingCoeff
    | n + 5 =>
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C, if_neg (show n + 5 ≠ 4 by omega),
        if_neg (show n + 5 ≠ 3 by omega), if_neg (show n + 5 ≠ 2 by omega),
        if_neg (show 1 ≠ n + 5 by omega), if_neg (show n + 5 ≠ 0 by omega), mul_zero, add_zero]
  rw [← hG_expand, ← hH_eq]
  dsimp only [H, L]
  ring

lemma monic_deg6_factor_cusp (hchar : (2 : k) ≠ 0) {f : Polynomial k}
    (hf_monic : f.Monic) (hf_deg : f.natDegree = 6) (α : k) (h0 : f.eval 0 = α ^ 2) (hα : α ≠ 0) :
    ∃ g₀ g₁ g₂ g₃ : k,
      f = (Polynomial.C α + Polynomial.C (f.coeff 1 / (2 * α)) * Polynomial.X) ^ 2 +
        (Polynomial.X * (Polynomial.X - Polynomial.C 0)) *
          (Polynomial.X ^ 4 + Polynomial.C g₃ * Polynomial.X ^ 3 + Polynomial.C g₂ * Polynomial.X ^ 2 +
            Polynomial.C g₁ * Polynomial.X + Polynomial.C g₀) := by
  let l₁ : k := f.coeff 1 / (2 * α)
  let L : Polynomial k := Polynomial.C α + Polynomial.C l₁ * Polynomial.X
  let H : Polynomial k := f - L ^ 2
  have hL2_deg : (L ^ 2).natDegree ≤ 2 := by
    have hL_deg : L.natDegree ≤ 1 := by
      refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
      · simp
      · exact le_trans Polynomial.natDegree_mul_le (by rw [Polynomial.natDegree_C, Polynomial.natDegree_X])
    exact le_trans Polynomial.natDegree_pow_le (by omega)
  have hH_deg : H.natDegree = 6 := by
    have h1' : (L ^ 2).natDegree < f.natDegree := by omega
    rw [show H = f + -(L ^ 2) by ring, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
    · exact hf_deg
    · rw [Polynomial.natDegree_neg]; exact h1'
  have hH_monic : H.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hH_deg]
    dsimp only [H]
    rw [Polynomial.coeff_sub, Polynomial.coeff_eq_zero_of_natDegree_lt (show (L ^ 2).natDegree < 6 by omega), sub_zero]
    rw [← hf_deg]; exact hf_monic.leadingCoeff
  have hH_c0 : H.coeff 0 = 0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero]
    dsimp only [H, L]; simp [h0]
  have hH_c1 : H.coeff 1 = 0 := by
    have hL2 : L ^ 2 = Polynomial.C (α ^ 2) + Polynomial.C (2 * α * l₁) * Polynomial.X +
        Polynomial.C (l₁ ^ 2) * Polynomial.X ^ 2 := by
      dsimp only [L]; simp only [map_pow, map_mul, map_ofNat]; ring
    dsimp only [H]
    rw [hL2, Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_add,
      Polynomial.coeff_C, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
      Polynomial.coeff_X, Polynomial.coeff_X_pow]
    simp only [one_ne_zero, show (1 : ℕ) ≠ 2 by omega, ite_true, ite_false, mul_one, mul_zero,
      zero_add, add_zero]
    have h2α : (2 : k) * α ≠ 0 := mul_ne_zero hchar hα
    have hl : (2 : k) * α * l₁ = f.coeff 1 := by
      dsimp only [l₁]; rw [mul_div_cancel₀ _ h2α]
    rw [hl, sub_self]
  have hdvd : Polynomial.X ^ 2 ∣ H := by
    rw [Polynomial.X_pow_dvd_iff]
    intro d hd
    match d with
    | 0 => exact hH_c0
    | 1 => exact hH_c1
    | d + 2 => omega
  obtain ⟨G, hG⟩ := hdvd
  have hH_eq : H = (Polynomial.X * (Polynomial.X - Polynomial.C 0)) * G := by
    rw [hG]; simp [sq]
  have hD_monic : (Polynomial.X * (Polynomial.X - Polynomial.C (0 : k))).Monic :=
    Polynomial.monic_X.mul (Polynomial.monic_X_sub_C 0)
  have hD_deg : (Polynomial.X * (Polynomial.X - Polynomial.C (0 : k))).natDegree = 2 := by
    rw [Polynomial.natDegree_mul Polynomial.X_ne_zero (Polynomial.monic_X_sub_C 0).ne_zero,
      Polynomial.natDegree_X, Polynomial.natDegree_X_sub_C]
  have hG_ne : G ≠ 0 := by
    intro h0'; rw [h0', mul_zero] at hH_eq; exact hH_monic.ne_zero hH_eq
  have hG_deg : G.natDegree = 4 := by
    have := congr_arg Polynomial.natDegree hH_eq
    rw [hH_deg, Polynomial.natDegree_mul hD_monic.ne_zero hG_ne, hD_deg] at this
    omega
  have hG_monic : G.Monic := by
    rw [Polynomial.Monic]
    have := congr_arg Polynomial.leadingCoeff hH_eq
    rw [hH_monic.leadingCoeff, Polynomial.leadingCoeff_mul, hD_monic.leadingCoeff, one_mul] at this
    exact this.symm
  refine ⟨G.coeff 0, G.coeff 1, G.coeff 2, G.coeff 3, ?_⟩
  have hG_expand : G = Polynomial.X ^ 4 + Polynomial.C (G.coeff 3) * Polynomial.X ^ 3 +
      Polynomial.C (G.coeff 2) * Polynomial.X ^ 2 + Polynomial.C (G.coeff 1) * Polynomial.X +
      Polynomial.C (G.coeff 0) := by
    ext n
    match n with
    | 0 => simp
    | 1 => simp
    | 2 => simp
    | 3 => simp
    | 4 =>
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C]
      simp only [ite_true, show (4 : ℕ) ≠ 3 by omega, show (4 : ℕ) ≠ 2 by omega,
        show (1 : ℕ) ≠ 4 by omega, show (4 : ℕ) ≠ 0 by omega, ite_false, mul_zero, add_zero]
      rw [← hG_deg]; exact hG_monic.leadingCoeff
    | n + 5 =>
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C, if_neg (show n + 5 ≠ 4 by omega),
        if_neg (show n + 5 ≠ 3 by omega), if_neg (show n + 5 ≠ 2 by omega),
        if_neg (show 1 ≠ n + 5 by omega), if_neg (show n + 5 ≠ 0 by omega), mul_zero, add_zero]
  rw [← hG_expand, ← hH_eq]
  dsimp only [H, L, l₁]
  ring

lemma deg4_T0_mem_degBound {f : Polynomial k} {δ l₀ l₁ g₀ g₁ g₂ g₃ : k}
    (hf_eq : f = (Polynomial.C l₀ + Polynomial.C l₁ * Polynomial.X) ^ 2 +
      (Polynomial.X * (Polynomial.X - Polynomial.C δ)) *
        (Polynomial.X ^ 4 + Polynomial.C g₃ * Polynomial.X ^ 3 + Polynomial.C g₂ * Polynomial.X ^ 2 +
          Polynomial.C g₁ * Polynomial.X + Polynomial.C g₀)) :
    let D0 : HyperellipticCoordRing f := coordX f * (coordX f - algebraMap k _ δ)
    let Ly : HyperellipticCoordRing f := algebraMap k _ l₀ + algebraMap k _ l₁ * coordX f + coordY f
    let T0 : HyperellipticCoordRing f := coordX f * (Ly ^ 2 - coordX f ^ 2 * D0 ^ 2)
    T0 ∈ degBound f 6 := by
  dsimp only
  rw [mem_degBound_iff]
  have hT_qr : coordEquiv f (coordX f * ((algebraMap k _ l₀ + algebraMap k _ l₁ * coordX f + coordY f) ^ 2 -
      coordX f ^ 2 * (coordX f * (coordX f - algebraMap k _ δ)) ^ 2)) =
      ⟨Polynomial.X * (2 * (Polynomial.C l₀ + Polynomial.C l₁ * Polynomial.X) ^ 2 +
        (Polynomial.X * (Polynomial.X - Polynomial.C δ)) *
          (Polynomial.C (g₃ + δ) * Polynomial.X ^ 3 +
            Polynomial.C g₂ * Polynomial.X ^ 2 + Polynomial.C g₁ * Polynomial.X + Polynomial.C g₀)),
       Polynomial.X * (2 * (Polynomial.C l₀ + Polynomial.C l₁ * Polynomial.X))⟩ := by
    have hLy := coordEquiv_Ly f l₀ l₁
    have hD0 := coordEquiv_D0 f δ
    rw [map_mul, map_sub, map_pow, map_mul, map_pow, map_pow, coordEquiv_coordX, hLy, hD0]
    apply QR.ext
    · simp only [sq, qr_mul_p, qr_sub_p, qr_mul_q, qr_sub_q, map_add]
      rw [hf_eq]; ring
    · simp only [sq, qr_mul_q, qr_sub_q, qr_mul_p, qr_sub_p]
      ring
  have hT_p : (coordEquiv f (coordX f * ((algebraMap k _ l₀ + algebraMap k _ l₁ * coordX f + coordY f) ^ 2 -
      coordX f ^ 2 * (coordX f * (coordX f - algebraMap k _ δ)) ^ 2))).p =
      Polynomial.X * (2 * (Polynomial.C l₀ + Polynomial.C l₁ * Polynomial.X) ^ 2 +
        (Polynomial.X * (Polynomial.X - Polynomial.C δ)) *
          (Polynomial.C (g₃ + δ) * Polynomial.X ^ 3 +
            Polynomial.C g₂ * Polynomial.X ^ 2 + Polynomial.C g₁ * Polynomial.X + Polynomial.C g₀)) := by
    rw [hT_qr]
  have hT_q : (coordEquiv f (coordX f * ((algebraMap k _ l₀ + algebraMap k _ l₁ * coordX f + coordY f) ^ 2 -
      coordX f ^ 2 * (coordX f * (coordX f - algebraMap k _ δ)) ^ 2))).q =
      Polynomial.X * (2 * (Polynomial.C l₀ + Polynomial.C l₁ * Polynomial.X)) := by
    rw [hT_qr]
  refine ⟨?_, fun h => by omega, fun _ => ?_⟩
  · rw [hT_p]
    have hd1 : (2 * (Polynomial.C l₀ + Polynomial.C l₁ * Polynomial.X) ^ 2).natDegree ≤ 5 := by
      have hL : (Polynomial.C l₀ + Polynomial.C l₁ * Polynomial.X).natDegree ≤ 1 :=
        le_trans (Polynomial.natDegree_add_le _ _)
          (max_le (by simp) (le_trans Polynomial.natDegree_mul_le (by rw [Polynomial.natDegree_C, Polynomial.natDegree_X])))
      exact le_trans Polynomial.natDegree_mul_le (by
        have := Polynomial.natDegree_pow_le (p := Polynomial.C l₀ + Polynomial.C l₁ * Polynomial.X) (n := 2)
        have h2d : (2 : Polynomial k).natDegree ≤ 0 := by simp
        omega)
    have hd2 : ((Polynomial.X * (Polynomial.X - Polynomial.C δ)) *
        (Polynomial.C (g₃ + δ) * Polynomial.X ^ 3 +
          Polynomial.C g₂ * Polynomial.X ^ 2 + Polynomial.C g₁ * Polynomial.X + Polynomial.C g₀)).natDegree ≤ 5 := by
      have hD : (Polynomial.X * (Polynomial.X - Polynomial.C δ)).natDegree ≤ 2 :=
        le_trans Polynomial.natDegree_mul_le (by simp)
      have hR : (Polynomial.C (g₃ + δ) * Polynomial.X ^ 3 +
          Polynomial.C g₂ * Polynomial.X ^ 2 + Polynomial.C g₁ * Polynomial.X + Polynomial.C g₀).natDegree ≤ 3 := by
        refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ (by simp))
        refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ (le_trans Polynomial.natDegree_mul_le (by rw [Polynomial.natDegree_C, Polynomial.natDegree_X]; omega)))
        exact le_trans (Polynomial.natDegree_add_le _ _) (max_le
          (le_trans Polynomial.natDegree_mul_le (by simp))
          (le_trans Polynomial.natDegree_mul_le (by simp)))
      exact le_trans Polynomial.natDegree_mul_le (by omega)
    exact le_trans Polynomial.natDegree_mul_le (by
      have := le_trans (Polynomial.natDegree_add_le _ _) (max_le hd1 hd2)
      simp only [Polynomial.natDegree_X]; omega)
  · rw [hT_q]
    have hL : (Polynomial.C l₀ + Polynomial.C l₁ * Polynomial.X).natDegree ≤ 1 :=
      le_trans (Polynomial.natDegree_add_le _ _)
        (max_le (by simp) (le_trans Polynomial.natDegree_mul_le (by rw [Polynomial.natDegree_C, Polynomial.natDegree_X])))
    have h2L : (2 * (Polynomial.C l₀ + Polynomial.C l₁ * Polynomial.X)).natDegree ≤ 1 := by
      refine le_trans Polynomial.natDegree_mul_le ?_
      have h2d : (2 : Polynomial k).natDegree ≤ 0 := by simp
      omega
    exact le_trans Polynomial.natDegree_mul_le (by simp only [Polynomial.natDegree_X]; omega)

lemma mem_gradedSectionCarrier_of_mul_closed {f : Polynomial k}
    (H : ℕ → Submodule k (HyperellipticCoordRing f))
    (hmul : ∀ m n, ∀ a ∈ H m, ∀ b ∈ H n, a * b ∈ H (m + n))
    {p q : Polynomial (HyperellipticCoordRing f)}
    (hp : p ∈ gradedSectionCarrier f H) (hq : q ∈ gradedSectionCarrier f H) :
    p * q ∈ gradedSectionCarrier f H := by
  intro n
  rw [Polynomial.coeff_mul]
  refine Submodule.sum_mem _ (fun ij hij => ?_)
  have hsum : ij.1 + ij.2 = n := Finset.mem_antidiagonal.mp hij
  rw [← hsum]
  exact hmul ij.1 ij.2 _ (hp ij.1) _ (hq ij.2)

lemma deg4Map_mem_gradedSectionCarrier {f : Polynomial k} {δ l₀ l₁ : k}
    (H : ℕ → Submodule k (HyperellipticCoordRing f))
    (h1 : (1 : HyperellipticCoordRing f) ∈ H 0)
    (hmul : ∀ m n, ∀ a ∈ H m, ∀ b ∈ H n, a * b ∈ H (m + n))
    (hX0 : coordX f * (coordX f - algebraMap k _ δ) ∈ H 1)
    (hX1 : coordX f * (coordX f * (coordX f - algebraMap k _ δ)) ∈ H 1)
    (hX2 : algebraMap k _ l₀ + algebraMap k _ l₁ * coordX f + coordY f ∈ H 1)
    (hX3 : coordX f * ((algebraMap k _ l₀ + algebraMap k _ l₁ * coordX f + coordY f) ^ 2 -
      coordX f ^ 2 * (coordX f * (coordX f - algebraMap k _ δ)) ^ 2) ∈ H 2)
    (P : MvPolynomial (Fin 4) k) :
    deg4Map f δ l₀ l₁ P ∈ gradedSectionCarrier f H := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    rw [deg4Map_C]
    intro n
    by_cases hn : n = 0
    · subst hn
      rw [Polynomial.coeff_C_zero, ← mul_one (algebraMap k _ c), ← Algebra.smul_def]
      exact Submodule.smul_mem _ c h1
    · rw [Polynomial.coeff_C, if_neg hn]; exact (H n).zero_mem
  | add P Q hP hQ =>
    rw [map_add]
    intro n
    rw [Polynomial.coeff_add]
    exact Submodule.add_mem _ (hP n) (hQ n)
  | mul_X P i hP =>
    rw [map_mul]
    refine mem_gradedSectionCarrier_of_mul_closed H hmul hP ?_
    fin_cases i
    · change deg4Map f δ l₀ l₁ (MvPolynomial.X 0) ∈ _; rw [deg4Map_X0]
      intro n
      by_cases hn : n = 1
      · subst hn; rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_one, mul_one]; exact hX0
      · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X, if_neg (Ne.symm hn), mul_zero]; exact (H n).zero_mem
    · change deg4Map f δ l₀ l₁ (MvPolynomial.X 1) ∈ _; rw [deg4Map_X1]
      intro n
      by_cases hn : n = 1
      · subst hn; rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_one, mul_one]; exact hX1
      · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X, if_neg (Ne.symm hn), mul_zero]; exact (H n).zero_mem
    · change deg4Map f δ l₀ l₁ (MvPolynomial.X 2) ∈ _; rw [deg4Map_X2]
      intro n
      by_cases hn : n = 1
      · subst hn; rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_one, mul_one]; exact hX2
      · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X, if_neg (Ne.symm hn), mul_zero]; exact (H n).zero_mem
    · change deg4Map f δ l₀ l₁ (MvPolynomial.X 3) ∈ _; rw [deg4Map_X3]
      intro n
      by_cases hn : n = 2
      · subst hn; rw [Polynomial.coeff_C_mul_X_pow, if_pos rfl]; exact hX3
      · rw [Polynomial.coeff_C_mul_X_pow, if_neg hn]; exact (H n).zero_mem

/-- Helper: `P = (X - C a)^m * A` implies `(P.comp (X + C a)).coeff m = A.eval a` and lower coeffs vanish. -/
lemma coeff_comp_X_add_C_mul_sub_pow (a : k) (m : ℕ) (A : Polynomial k) :
    (((Polynomial.X - Polynomial.C a) ^ m * A).comp (Polynomial.X + Polynomial.C a)).coeff m = A.eval a := by
  rw [Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.sub_comp, Polynomial.X_comp,
    Polynomial.C_comp, add_sub_cancel_right, Polynomial.coeff_X_pow_mul']
  simp [Polynomial.coeff_zero_eq_eval_zero]

lemma coeff_comp_X_add_C_mul_sub_pow_lt (a : k) {m d : ℕ} (hd : d < m) (A : Polynomial k) :
    (((Polynomial.X - Polynomial.C a) ^ m * A).comp (Polynomial.X + Polynomial.C a)).coeff d = 0 := by
  rw [Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.sub_comp, Polynomial.X_comp,
    Polynomial.C_comp, add_sub_cancel_right, Polynomial.coeff_X_pow_mul']
  exact if_neg (by omega)

lemma X_sub_C_pow_succ_dvd_of_coeff_zero (a : k) (m : ℕ) {P : Polynomial k}
    (hdvd : (Polynomial.X - Polynomial.C a) ^ m ∣ P)
    (hcoeff : (P.comp (Polynomial.X + Polynomial.C a)).coeff m = 0) :
    (Polynomial.X - Polynomial.C a) ^ (m + 1) ∣ P := by
  obtain ⟨A, rfl⟩ := hdvd
  have hA0 : A.eval a = 0 := by
    rw [← coeff_comp_X_add_C_mul_sub_pow a m A]; exact hcoeff
  obtain ⟨B, rfl⟩ := Polynomial.dvd_iff_isRoot.mpr hA0
  refine ⟨B, ?_⟩; ring

lemma dvd_X_mul_X_sub_one_of_dvd {P : Polynomial k}
    (h0 : Polynomial.X ∣ P) (h1 : Polynomial.X - Polynomial.C 1 ∣ P) :
    Polynomial.X * (Polynomial.X - Polynomial.C 1) ∣ P := by
  obtain ⟨Q, rfl⟩ := h0
  have hQ1 : Q.eval 1 = 0 := by
    have hP1 : (Polynomial.X * Q).eval 1 = 0 := Polynomial.dvd_iff_isRoot.mp h1
    simpa using hP1
  obtain ⟨R, rfl⟩ := Polynomial.dvd_iff_isRoot.mpr hQ1
  refine ⟨R, ?_⟩; ring

lemma poly_cancel_coprime_X_sub (a : k) {D : Polynomial k} (hD_ne : D.eval a ≠ 0) :
    ∀ (r : ℕ) (U : Polynomial k),
      (Polynomial.X - Polynomial.C a) ^ r ∣ D * U → (Polynomial.X - Polynomial.C a) ^ r ∣ U := by
  intro r
  induction r with
  | zero => intro _ _; exact one_dvd _
  | succ r ihr =>
    intro U hU
    have hU0 : U.eval a = 0 := by
      have hd1 : Polynomial.X - Polynomial.C a ∣ D * U :=
        dvd_trans (dvd_pow_self _ (Nat.succ_ne_zero r)) hU
      have hev : (D * U).eval a = 0 := Polynomial.dvd_iff_isRoot.mp hd1
      rw [Polynomial.eval_mul] at hev
      exact (mul_eq_zero.mp hev).resolve_left hD_ne
    obtain ⟨V, rfl⟩ := Polynomial.dvd_iff_isRoot.mpr hU0
    have hmul' : D * ((Polynomial.X - Polynomial.C a) * V) = (Polynomial.X - Polynomial.C a) * (D * V) := by ring
    rw [hmul', pow_succ' (Polynomial.X - Polynomial.C a) r] at hU
    have hV := ihr V ((mul_dvd_mul_iff_left (Polynomial.monic_X_sub_C a).ne_zero).mp hU)
    rw [pow_succ' (Polynomial.X - Polynomial.C a) r]
    exact mul_dvd_mul_left _ hV

lemma pointIdeal_nonWeierstrass_cancel_X_sub {hchar : (2 : k) ≠ 0} {f : Polynomial k}
    {a b : k} (hb : b ≠ 0) {n : ℕ} (hn : 1 ≤ n)
    (s : Polynomial k) (hsa : s.eval a = b) (hsf : (Polynomial.X - Polynomial.C a) ^ n ∣ (s ^ 2 - f))
    {D : Polynomial k} (hD_ne : D.eval a ≠ 0) {h : HyperellipticCoordRing f}
    (hmem : Polynomial.aeval (coordX f) ((Polynomial.X - Polynomial.C a) * D) * h ∈ pointIdeal f a (-b) ^ n) :
    h ∈ pointIdeal f a (-b) ^ (n - 1) := by
  have hsf' : (Polynomial.X - Polynomial.C a) ^ (n - 1) ∣ (s ^ 2 - f) :=
    dvd_trans (pow_dvd_pow _ (by omega)) hsf
  rw [pointIdeal_eq_nonWeierstrass hchar f a b hb n s hsa hsf] at hmem
  rw [pointIdeal_eq_nonWeierstrass hchar f a b hb (n - 1) s hsa hsf']
  rw [map_mul, coordEquiv_aeval_X] at hmem
  simp only [qr_mul_p, qr_mul_q, zero_mul, add_zero] at hmem
  have hfac : ((Polynomial.X - Polynomial.C a) * D) * (coordEquiv f h).p -
      ((Polynomial.X - Polynomial.C a) * D) * (coordEquiv f h).q * s =
      (Polynomial.X - Polynomial.C a) * (D * ((coordEquiv f h).p - (coordEquiv f h).q * s)) := by ring
  rw [hfac] at hmem
  have hpow : (Polynomial.X - Polynomial.C a) ^ n =
      (Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C a) ^ (n - 1) := by
    rw [← pow_succ' (Polynomial.X - Polynomial.C a) (n - 1)]; congr 1; omega
  rw [hpow] at hmem
  have hdvd1 : (Polynomial.X - Polynomial.C a) ^ (n - 1) ∣
      D * ((coordEquiv f h).p - (coordEquiv f h).q * s) :=
    (mul_dvd_mul_iff_left (Polynomial.monic_X_sub_C a).ne_zero).mp hmem
  exact poly_cancel_coprime_X_sub a hD_ne (n - 1) _ hdvd1

/-- Point-level linear functional `φ` for a single point `(a, b)` on `y^2 = f(x)` (works for both
Weierstrass `b = 0` and non-Weierstrass `b ≠ 0`, and for both `a = 0` and `a = 1`). -/
lemma exists_node_point_functional (hchar : (2 : k) ≠ 0) {f L : Polynomial k} {a b : k}
    (hfa : f.eval a = b ^ 2) (hLa : L.eval a = b)
    (hsmooth : b = 0 → ¬ ((Polynomial.X - Polynomial.C a) ^ 2 ∣ f))
    (n : ℕ) (hn : 2 ≤ n) :
    let Ly : HyperellipticCoordRing f := (coordEquiv f).symm ⟨L, 1⟩
    let xa : HyperellipticCoordRing f := coordX f - algebraMap k _ a
    ∃ φ : HyperellipticCoordRing f →ₗ[k] k,
      φ (Ly ^ n) ≠ 0 ∧
      (∀ g : HyperellipticCoordRing f,
        ((Polynomial.X - Polynomial.C a) ^ ((n + 1) / 2 + 1) ∣ (coordEquiv f g).p ∧
         (Polynomial.X - Polynomial.C a) ^ (n / 2 + 1) ∣ (coordEquiv f g).q) → φ g = 0) ∧
      (∀ h ∈ pointIdeal f a (-b) ^ (n - 1), φ (xa * h) = 0) ∧
      (∀ g ∈ pointIdeal f a (-b) ^ n, φ g = 0 →
        Polynomial.X - Polynomial.C a ∣ (coordEquiv f g).p ∧
        Polynomial.X - Polynomial.C a ∣ (coordEquiv f g).q) ∧
      (∀ (D : Polynomial k), D.eval a ≠ 0 →
        ∀ g ∈ pointIdeal f a (-b) ^ n, φ g = 0 →
        ∀ h : HyperellipticCoordRing f,
          g = Polynomial.aeval (coordX f) ((Polynomial.X - Polynomial.C a) * D) * h →
          h ∈ pointIdeal f a (-b) ^ (n - 1)) ∧
      (∀ (w : HyperellipticCoordRing f),
        φ (Polynomial.aeval (coordX f) (Polynomial.X - Polynomial.C a) * Ly ^ n + w) = φ w → False → True) ∧
      (∀ (D : Polynomial k),
        φ (Polynomial.aeval (coordX f) D * Ly ^ n) = D.eval a * φ (Ly ^ n)) := by
  dsimp only
  let Ly : HyperellipticCoordRing f := (coordEquiv f).symm ⟨L, 1⟩
  let xa : HyperellipticCoordRing f := coordX f - algebraMap k _ a
  by_cases hb : b ≠ 0
  · -- Non-Weierstrass case: φ(g) = (coordEquiv f g).q.eval a
    let φ : HyperellipticCoordRing f →ₗ[k] k :=
      { toFun := fun g => (coordEquiv f g).q.eval a
        map_add' := fun g₁ g₂ => by simp [qr_add_q]
        map_smul' := fun c g => by simp [qr_smul_q] }
    obtain ⟨s, hsa, hsf⟩ := exists_hensel_sqrt hchar f a b hb hfa n
    refine ⟨φ, ?_, ?_, ?_, ?_, ?_, fun _ _ _ => trivial, ?_⟩
    · change (coordEquiv f _).q.eval a ≠ 0
      rw [(pow_L_add_y_nonWeierstrass f L a b hfa hLa n (by omega)).2]
      exact pow_ne_zero _ (mul_ne_zero hchar hb)
    · intro g ⟨_, hq⟩
      change (coordEquiv f g).q.eval a = 0
      exact Polynomial.dvd_iff_isRoot.mp (dvd_trans (dvd_pow_self _ (by omega)) hq)
    · intro h _
      change (coordEquiv f ((coordX f - algebraMap k _ a) * h)).q.eval a = 0
      rw [map_mul, map_sub, coordEquiv_coordX, AlgEquiv.commutes, qr_algebraMap]
      simp [qr_mul_q, qr_sub_p, qr_sub_q]
    · intro g hg hφ0
      change (coordEquiv f g).q.eval a = 0 at hφ0
      rw [pointIdeal_eq_nonWeierstrass hchar f a b hb n s hsa hsf] at hg
      have hd1 : Polynomial.X - Polynomial.C a ∣ (coordEquiv f g).p - (coordEquiv f g).q * s :=
        dvd_trans (dvd_pow_self _ (by omega)) hg
      have hev : ((coordEquiv f g).p - (coordEquiv f g).q * s).eval a = 0 := Polynomial.dvd_iff_isRoot.mp hd1
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, hφ0, zero_mul, sub_zero] at hev
      exact ⟨Polynomial.dvd_iff_isRoot.mpr hev, Polynomial.dvd_iff_isRoot.mpr hφ0⟩
    · intro D hD g hg _ h hgh
      rw [hgh] at hg
      exact pointIdeal_nonWeierstrass_cancel_X_sub (hchar := hchar) hb (by omega) s hsa hsf hD hg
    · intro D
      change (coordEquiv f (Polynomial.aeval (coordX f) D * _)).q.eval a = D.eval a * (coordEquiv f _).q.eval a
      rw [map_mul, coordEquiv_aeval_X]
      simp [qr_mul_q, Polynomial.eval_mul]
  · -- Weierstrass case: b = 0
    push Not at hb
    subst hb
    have hfa0 : f.eval a = 0 := by simpa using hfa
    have hLa0 : L.eval a = 0 := hLa
    have hsm : ¬ ((Polynomial.X - Polynomial.C a) ^ 2 ∣ f) := hsmooth rfl
    obtain ⟨r, hr⟩ := Polynomial.dvd_iff_isRoot.mpr hfa0
    obtain ⟨sL, hsL⟩ := Polynomial.dvd_iff_isRoot.mpr hLa0
    have hra : r.eval a ≠ 0 := by
      intro hr0
      obtain ⟨w, hw⟩ := Polynomial.dvd_iff_isRoot.mpr hr0
      apply hsm; refine ⟨w, ?_⟩; rw [hr, hw]; ring
    by_cases heven : n % 2 = 0
    · -- n = 2 * m: φ(g) = ((coordEquiv f g).p.comp (X + C a)).coeff (n / 2)
      let m : ℕ := n / 2
      have hn_eq : n = 2 * m := by omega
      have hm1 : 1 ≤ m := by omega
      let φ : HyperellipticCoordRing f →ₗ[k] k :=
        { toFun := fun g => ((coordEquiv f g).p.comp (Polynomial.X + Polynomial.C a)).coeff m
          map_add' := fun g₁ g₂ => by simp [qr_add_p, Polynomial.add_comp]
          map_smul' := fun c g => by simp [qr_smul_p, Polynomial.mul_comp] }
      refine ⟨φ, ?_, ?_, ?_, ?_, ?_, fun _ _ _ => trivial, ?_⟩
      · change ((coordEquiv f _).p.comp (Polynomial.X + Polynomial.C a)).coeff m ≠ 0
        obtain ⟨⟨A, B, hp, hA, _⟩, _⟩ := pow_L_add_y_Weierstrass f L r sL a hr hsL m
        rw [hn_eq, hp, coeff_comp_X_add_C_mul_sub_pow, hA]
        exact pow_ne_zero _ hra
      · intro g ⟨hp, _⟩
        change ((coordEquiv f g).p.comp (Polynomial.X + Polynomial.C a)).coeff m = 0
        obtain ⟨A, hA⟩ := hp
        rw [hA]
        exact coeff_comp_X_add_C_mul_sub_pow_lt a (by omega) A
      · intro h hh
        change ((coordEquiv f ((coordX f - algebraMap k _ a) * h)).p.comp (Polynomial.X + Polynomial.C a)).coeff m = 0
        rw [neg_zero, pointIdeal_eq_Weierstrass f a hfa0 hsm (n - 1)] at hh
        obtain ⟨A, hA⟩ := hh.1
        rw [map_mul, map_sub, coordEquiv_coordX, AlgEquiv.commutes, qr_algebraMap]
        simp only [qr_mul_p, qr_sub_p, qr_sub_q, sub_self, zero_mul, add_zero, hA]
        rw [show (Polynomial.X - Polynomial.C a) * ((Polynomial.X - Polynomial.C a) ^ ((n - 1 + 1) / 2) * A) =
            (Polynomial.X - Polynomial.C a) ^ ((n - 1 + 1) / 2 + 1) * A by ring]
        exact coeff_comp_X_add_C_mul_sub_pow_lt a (by dsimp only [m]; omega) A
      · intro g hg _
        rw [neg_zero, pointIdeal_eq_Weierstrass f a hfa0 hsm n] at hg
        exact ⟨dvd_trans (dvd_pow_self _ (by omega)) hg.1, dvd_trans (dvd_pow_self _ (by omega)) hg.2⟩
      · intro D hD g hg hφ0 h hgh
        rw [neg_zero, pointIdeal_eq_Weierstrass f a hfa0 hsm n] at hg
        rw [neg_zero, pointIdeal_eq_Weierstrass f a hfa0 hsm (n - 1)]
        have hp_succ : (Polynomial.X - Polynomial.C a) ^ (m + 1) ∣ (coordEquiv f g).p := by
          have hp0 : (Polynomial.X - Polynomial.C a) ^ m ∣ (coordEquiv f g).p := by
            convert hg.1 using 2; omega
          exact X_sub_C_pow_succ_dvd_of_coeff_zero a m hp0 hφ0
        rw [hgh, map_mul, coordEquiv_aeval_X] at hp_succ hg
        simp only [qr_mul_p, qr_mul_q, zero_mul, add_zero] at hp_succ hg
        have hp' : (Polynomial.X - Polynomial.C a) ^ m ∣ D * (coordEquiv f h).p := by
          rw [mul_assoc, pow_succ' (Polynomial.X - Polynomial.C a) m] at hp_succ
          exact (mul_dvd_mul_iff_left (Polynomial.monic_X_sub_C a).ne_zero).mp hp_succ
        have hq' : (Polynomial.X - Polynomial.C a) ^ (m - 1) ∣ D * (coordEquiv f h).q := by
          have hq0 : (Polynomial.X - Polynomial.C a) ^ m ∣ ((Polynomial.X - Polynomial.C a) * D) * (coordEquiv f h).q := by
            convert hg.2 using 2
          rw [mul_assoc, show (Polynomial.X - Polynomial.C a) ^ m =
              (Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C a) ^ (m - 1) by
              rw [← pow_succ']; congr 1; omega] at hq0
          exact (mul_dvd_mul_iff_left (Polynomial.monic_X_sub_C a).ne_zero).mp hq0
        exact ⟨by convert poly_cancel_coprime_X_sub a hD m _ hp' using 2; omega,
               by convert poly_cancel_coprime_X_sub a hD (m - 1) _ hq' using 2; omega⟩
      · intro D
        change ((coordEquiv f (Polynomial.aeval (coordX f) D * _)).p.comp (Polynomial.X + Polynomial.C a)).coeff m =
          D.eval a * ((coordEquiv f _).p.comp (Polynomial.X + Polynomial.C a)).coeff m
        obtain ⟨⟨A, B, hp, _, _⟩, _⟩ := pow_L_add_y_Weierstrass f L r sL a hr hsL m
        rw [map_mul, coordEquiv_aeval_X]
        simp only [qr_mul_p, zero_mul, add_zero, hn_eq, hp]
        rw [show D * ((Polynomial.X - Polynomial.C a) ^ m * A) =
            (Polynomial.X - Polynomial.C a) ^ m * (D * A) by ring,
          coeff_comp_X_add_C_mul_sub_pow, coeff_comp_X_add_C_mul_sub_pow, Polynomial.eval_mul]
    · -- n = 2 * m + 1: φ(g) = ((coordEquiv f g).q.comp (X + C a)).coeff (n / 2)
      let m : ℕ := n / 2
      have hn_eq : n = 2 * m + 1 := by omega
      have hm1 : 1 ≤ m := by omega
      let φ : HyperellipticCoordRing f →ₗ[k] k :=
        { toFun := fun g => ((coordEquiv f g).q.comp (Polynomial.X + Polynomial.C a)).coeff m
          map_add' := fun g₁ g₂ => by simp [qr_add_q, Polynomial.add_comp]
          map_smul' := fun c g => by simp [qr_smul_q, Polynomial.mul_comp] }
      refine ⟨φ, ?_, ?_, ?_, ?_, ?_, fun _ _ _ => trivial, ?_⟩
      · change ((coordEquiv f _).q.comp (Polynomial.X + Polynomial.C a)).coeff m ≠ 0
        obtain ⟨_, ⟨A, B, _, hq, hB⟩⟩ := pow_L_add_y_Weierstrass f L r sL a hr hsL m
        rw [hn_eq, hq, coeff_comp_X_add_C_mul_sub_pow, hB]
        exact pow_ne_zero _ hra
      · intro g ⟨_, hq⟩
        change ((coordEquiv f g).q.comp (Polynomial.X + Polynomial.C a)).coeff m = 0
        obtain ⟨B, hB⟩ := hq
        rw [hB]
        exact coeff_comp_X_add_C_mul_sub_pow_lt a (by omega) B
      · intro h hh
        change ((coordEquiv f ((coordX f - algebraMap k _ a) * h)).q.comp (Polynomial.X + Polynomial.C a)).coeff m = 0
        rw [neg_zero, pointIdeal_eq_Weierstrass f a hfa0 hsm (n - 1)] at hh
        obtain ⟨B, hB⟩ := hh.2
        rw [map_mul, map_sub, coordEquiv_coordX, AlgEquiv.commutes, qr_algebraMap]
        simp only [qr_mul_q, qr_sub_p, qr_sub_q, sub_self, zero_mul, add_zero, hB]
        rw [show (Polynomial.X - Polynomial.C a) * ((Polynomial.X - Polynomial.C a) ^ ((n - 1) / 2) * B) =
            (Polynomial.X - Polynomial.C a) ^ ((n - 1) / 2 + 1) * B by ring]
        exact coeff_comp_X_add_C_mul_sub_pow_lt a (by dsimp only [m]; omega) B
      · intro g hg _
        rw [neg_zero, pointIdeal_eq_Weierstrass f a hfa0 hsm n] at hg
        exact ⟨dvd_trans (dvd_pow_self _ (by omega)) hg.1, dvd_trans (dvd_pow_self _ (by omega)) hg.2⟩
      · intro D hD g hg hφ0 h hgh
        rw [neg_zero, pointIdeal_eq_Weierstrass f a hfa0 hsm n] at hg
        rw [neg_zero, pointIdeal_eq_Weierstrass f a hfa0 hsm (n - 1)]
        have hq_succ : (Polynomial.X - Polynomial.C a) ^ (m + 1) ∣ (coordEquiv f g).q := by
          have hq0 : (Polynomial.X - Polynomial.C a) ^ m ∣ (coordEquiv f g).q := by
            convert hg.2 using 2
          exact X_sub_C_pow_succ_dvd_of_coeff_zero a m hq0 hφ0
        rw [hgh, map_mul, coordEquiv_aeval_X] at hq_succ hg
        simp only [qr_mul_p, qr_mul_q, zero_mul, add_zero] at hq_succ hg
        have hp' : (Polynomial.X - Polynomial.C a) ^ m ∣ D * (coordEquiv f h).p := by
          have hp0 : (Polynomial.X - Polynomial.C a) ^ (m + 1) ∣ ((Polynomial.X - Polynomial.C a) * D) * (coordEquiv f h).p := by
            convert hg.1 using 2; omega
          rw [mul_assoc, pow_succ' (Polynomial.X - Polynomial.C a) m] at hp0
          exact (mul_dvd_mul_iff_left (Polynomial.monic_X_sub_C a).ne_zero).mp hp0
        have hq' : (Polynomial.X - Polynomial.C a) ^ m ∣ D * (coordEquiv f h).q := by
          rw [mul_assoc, pow_succ' (Polynomial.X - Polynomial.C a) m] at hq_succ
          exact (mul_dvd_mul_iff_left (Polynomial.monic_X_sub_C a).ne_zero).mp hq_succ
        exact ⟨by convert poly_cancel_coprime_X_sub a hD m _ hp' using 2; omega,
               by convert poly_cancel_coprime_X_sub a hD m _ hq' using 2; omega⟩
      · intro D
        change ((coordEquiv f (Polynomial.aeval (coordX f) D * _)).q.comp (Polynomial.X + Polynomial.C a)).coeff m =
          D.eval a * ((coordEquiv f _).q.comp (Polynomial.X + Polynomial.C a)).coeff m
        obtain ⟨_, ⟨A, B, _, hq, _⟩⟩ := pow_L_add_y_Weierstrass f L r sL a hr hsL m
        rw [map_mul, coordEquiv_aeval_X]
        simp only [qr_mul_q, zero_mul, add_zero, hn_eq, hq]
        rw [show D * ((Polynomial.X - Polynomial.C a) ^ m * B) =
            (Polynomial.X - Polynomial.C a) ^ m * (D * B) by ring,
          coeff_comp_X_add_C_mul_sub_pow, coeff_comp_X_add_C_mul_sub_pow, Polynomial.eval_mul]

/-! ## Section 4C: Case 2 (`D = K + p + q`, Nodal Quartic) & Case 3 (`D = K + 2p`, Cuspidal Quartic) -/

lemma case2_node_proof (hchar : (2 : k) ≠ 0) {f : Polynomial k}
    (hf_monic : f.Monic) (hf_deg : f.natDegree = 6)
    (α β : k) (h0 : f.eval 0 = α ^ 2) (h1 : f.eval 1 = β ^ 2)
    (hs0 : α = 0 → ¬ (Polynomial.X ^ 2 ∣ f))
    (hs1 : β = 0 → ¬ ((Polynomial.X - 1) ^ 2 ∣ f)) :
    ∃ g₀ g₁ g₂ g₃ : k,
      let l₀ : k := α
      let l₁ : k := β - α
      let Q := deg4Quartic (1 : k) l₀ l₁ g₀ g₁ g₂ g₃
      RingHom.ker (deg4Map f 1 l₀ l₁).toRingHom = deg4Ideal 1 l₀ l₁ g₀ g₁ g₂ g₃ ∧
      Set.range (deg4Map f 1 l₀ l₁) = gradedSectionCarrier f (H0_node f α β) ∧
      (∀ n : ℕ, 1 ≤ n → Nonempty ((Fin (4 * n - 1) → k) ≃ₗ[k] H0_node f α β n)) ∧
      (∀ P : MvPolynomial (Fin 3) k, P.totalDegree ≤ 3 →
        deg4Map f 1 l₀ l₁ (embed3to4 P) = 0 → P = 0) ∧
      ((MvPolynomial.X 1 - MvPolynomial.X 0) * deg4Rel1 -
          MvPolynomial.X 0 * deg4Rel2 1 l₀ l₁ g₀ g₁ g₂ g₃ = -embed3to4 Q) ∧
      deg4Map f 1 l₀ l₁ (embed3to4 Q) = 0 ∧
      (let qAff := affineChartAt001 Q;
        MvPolynomial.coeff 0 qAff = 0 ∧
        MvPolynomial.coeff (Finsupp.single 0 1) qAff = 0 ∧
        MvPolynomial.coeff (Finsupp.single 1 1) qAff = 0 ∧
        MvPolynomial.coeff (Finsupp.single 0 2) qAff = 0 ∧
        MvPolynomial.coeff (Finsupp.single 0 1 + Finsupp.single 1 1) qAff = -1 ∧
        MvPolynomial.coeff (Finsupp.single 1 2) qAff = 1) := by
  obtain ⟨g₀, g₁, g₂, g₃, hf_eq⟩ := monic_deg6_factor_node hf_monic hf_deg α β h0 h1
  refine ⟨g₀, g₁, g₂, g₃, ?_⟩
  let l₀ : k := α
  let l₁ : k := β - α
  let L : Polynomial k := Polynomial.C l₀ + Polynomial.C l₁ * Polynomial.X
  let D0 : HyperellipticCoordRing f := coordX f * (coordX f - algebraMap k _ 1)
  let Ly : HyperellipticCoordRing f := algebraMap k _ l₀ + algebraMap k _ l₁ * coordX f + coordY f
  let T0 : HyperellipticCoordRing f := coordX f * (Ly ^ 2 - coordX f ^ 2 * D0 ^ 2)
  have hLy_eq : Ly = (coordEquiv f).symm ⟨L, 1⟩ := by
    apply (coordEquiv f).injective
    rw [AlgEquiv.apply_symm_apply, coordEquiv_Ly]
  have hx_mem_m0 : coordX f ∈ pointIdeal f 0 (-α) := by
    have h : coordX f - algebraMap k _ 0 ∈ pointIdeal f 0 (-α) := Ideal.subset_span (Set.mem_insert _ _)
    simpa [pointIdeal] using h
  have hx1_mem_m1 : coordX f - algebraMap k _ 1 ∈ pointIdeal f 1 (-β) :=
    Ideal.subset_span (Set.mem_insert _ _)
  have hD0_m0 : D0 ∈ pointIdeal f 0 (-α) := Ideal.mul_mem_right _ _ hx_mem_m0
  have hD0_m1 : D0 ∈ pointIdeal f 1 (-β) := Ideal.mul_mem_left _ _ hx1_mem_m1
  have hLy_m0 : Ly ∈ pointIdeal f 0 (-α) := by
    have hy0 : coordY f - algebraMap k _ (-α) ∈ pointIdeal f 0 (-α) :=
      Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    have heq : Ly = (coordY f - algebraMap k _ (-α)) + algebraMap k _ l₁ * coordX f := by
      dsimp only [Ly, l₀]; rw [map_neg]; ring
    rw [heq]
    exact Ideal.add_mem _ hy0 (Ideal.mul_mem_left _ _ hx_mem_m0)
  have hLy_m1 : Ly ∈ pointIdeal f 1 (-β) := by
    have hy1 : coordY f - algebraMap k _ (-β) ∈ pointIdeal f 1 (-β) :=
      Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    have heq : Ly = (coordY f - algebraMap k _ (-β)) + algebraMap k _ l₁ * (coordX f - algebraMap k _ 1) := by
      dsimp only [Ly, l₀, l₁]; rw [map_neg, map_sub, map_one]; ring
    rw [heq]
    exact Ideal.add_mem _ hy1 (Ideal.mul_mem_left _ _ hx1_mem_m1)
  have hD0_deg3 : D0 ∈ degBound f 3 := by
    rw [mem_degBound_iff, coordEquiv_D0]
    refine ⟨le_trans Polynomial.natDegree_mul_le (by rw [Polynomial.natDegree_X, Polynomial.natDegree_X_sub_C]; omega),
      fun h => by omega, fun _ => by simp⟩
  have hxD0_deg3 : coordX f * D0 ∈ degBound f 3 := by
    rw [mem_degBound_iff, coordEquiv_xD0]
    refine ⟨le_trans Polynomial.natDegree_mul_le (by
      have h1' : (Polynomial.X * (Polynomial.X - Polynomial.C (1 : k))).natDegree ≤ 2 :=
        le_trans Polynomial.natDegree_mul_le (by rw [Polynomial.natDegree_X, Polynomial.natDegree_X_sub_C])
      rw [Polynomial.natDegree_X]; omega), fun h => by omega, fun _ => by simp⟩
  have hLy_deg3 : Ly ∈ degBound f 3 := by
    rw [mem_degBound_iff, coordEquiv_Ly]
    refine ⟨le_trans (Polynomial.natDegree_add_le _ _)
      (max_le (by simp) (le_trans Polynomial.natDegree_mul_le (by simp))),
      fun h => by omega, fun _ => by simp⟩
  have hH_mul : ∀ m n, ∀ a ∈ H0_node f α β m, ∀ b ∈ H0_node f α β n, a * b ∈ H0_node f α β (m + n) := by
    intro m n a ha b hb
    refine ⟨?_, ?_, ?_⟩
    · have h := degBound_mul_mem hf_deg ha.1 hb.1
      rwa [show 3 * m + 3 * n = 3 * (m + n) by omega] at h
    · change a * b ∈ pointIdeal f 0 (-α) ^ (m + n)
      rw [pow_add (pointIdeal f 0 (-α)) m n]; exact Ideal.mul_mem_mul ha.2.1 hb.2.1
    · change a * b ∈ pointIdeal f 1 (-β) ^ (m + n)
      rw [pow_add (pointIdeal f 1 (-β)) m n]; exact Ideal.mul_mem_mul ha.2.2 hb.2.2
  have h1_mem : (1 : HyperellipticCoordRing f) ∈ H0_node f α β 0 := by
    refine ⟨?_, ?_, ?_⟩
    · change (1 : HyperellipticCoordRing f) ∈ degBound f (3 * 0); rw [mem_degBound_iff, map_one]; simp [qr_one_p, qr_one_q]
    · change (1 : HyperellipticCoordRing f) ∈ pointIdeal f 0 (-α) ^ 0; rw [pow_zero (pointIdeal f 0 (-α)), Ideal.one_eq_top]; trivial
    · change (1 : HyperellipticCoordRing f) ∈ pointIdeal f 1 (-β) ^ 0; rw [pow_zero (pointIdeal f 1 (-β)), Ideal.one_eq_top]; trivial
  have hT0_mem : T0 ∈ H0_node f α β 2 := by
    refine ⟨deg4_T0_mem_degBound hf_eq, ?_, ?_⟩
    · have hsq : Ly ^ 2 - coordX f ^ 2 * D0 ^ 2 ∈ pointIdeal f 0 (-α) ^ 2 := by
        rw [sq Ly, sq D0, sq (pointIdeal f 0 (-α))]
        exact Ideal.sub_mem _ (Ideal.mul_mem_mul hLy_m0 hLy_m0)
          (Ideal.mul_mem_left _ _ (Ideal.mul_mem_mul hD0_m0 hD0_m0))
      exact Ideal.mul_mem_left _ _ hsq
    · have hsq : Ly ^ 2 - coordX f ^ 2 * D0 ^ 2 ∈ pointIdeal f 1 (-β) ^ 2 := by
        rw [sq Ly, sq D0, sq (pointIdeal f 1 (-β))]
        exact Ideal.sub_mem _ (Ideal.mul_mem_mul hLy_m1 hLy_m1)
          (Ideal.mul_mem_left _ _ (Ideal.mul_mem_mul hD0_m1 hD0_m1))
      exact Ideal.mul_mem_left _ _ hsq
  have hH_mem : ∀ P : MvPolynomial (Fin 4) k, deg4Map f 1 l₀ l₁ P ∈ gradedSectionCarrier f (H0_node f α β) :=
    deg4Map_mem_gradedSectionCarrier (H0_node f α β) h1_mem hH_mul
      ⟨hD0_deg3, by change D0 ∈ pointIdeal f 0 (-α) ^ 1; rwa [pow_one (pointIdeal f 0 (-α))], by change D0 ∈ pointIdeal f 1 (-β) ^ 1; rwa [pow_one (pointIdeal f 1 (-β))]⟩
      ⟨hxD0_deg3, by change coordX f * D0 ∈ pointIdeal f 0 (-α) ^ 1; rw [pow_one (pointIdeal f 0 (-α))]; exact Ideal.mul_mem_left _ _ hD0_m0,
        by change coordX f * D0 ∈ pointIdeal f 1 (-β) ^ 1; rw [pow_one (pointIdeal f 1 (-β))]; exact Ideal.mul_mem_left _ _ hD0_m1⟩
      ⟨hLy_deg3, by change Ly ∈ pointIdeal f 0 (-α) ^ 1; rwa [pow_one (pointIdeal f 0 (-α))], by change Ly ∈ pointIdeal f 1 (-β) ^ 1; rwa [pow_one (pointIdeal f 1 (-β))]⟩
      hT0_mem
  have hH0 : ∀ g, g ∈ H0_node f α β 0 ↔ ∃ c : k, g = algebraMap k _ c := by
    intro g
    constructor
    · intro hg
      have hd : g ∈ degBound f (3 * 0) := hg.1
      rw [mem_degBound_iff] at hd
      refine ⟨(coordEquiv f g).p.coeff 0, ?_⟩
      apply (coordEquiv f).injective
      rw [AlgEquiv.commutes, qr_algebraMap]
      apply QR.ext
      · exact Polynomial.eq_C_of_natDegree_le_zero hd.1
      · exact hd.2.1 (by omega)
    · rintro ⟨c, rfl⟩
      rw [← mul_one (algebraMap k (HyperellipticCoordRing f) c), ← Algebra.smul_def c (1 : HyperellipticCoordRing f)]
      exact Submodule.smul_mem _ c h1_mem
  have hH_mul_D0 : ∀ n, ∀ g ∈ H0_node f α β n, D0 * g ∈ H0_node f α β (n + 1) := by
    intro n g hg
    have h := hH_mul 1 n D0 ⟨hD0_deg3, by change D0 ∈ pointIdeal f 0 (-α) ^ 1; rwa [pow_one (pointIdeal f 0 (-α))], by change D0 ∈ pointIdeal f 1 (-β) ^ 1; rwa [pow_one (pointIdeal f 1 (-β))]⟩ g hg
    rwa [add_comm 1 n] at h
  have hH1 : ∀ g ∈ H0_node f α β 1, ∃ c₀ c₁ c₂ : k,
      g = algebraMap k _ c₀ * D0 + algebraMap k _ c₁ * (coordX f * D0) + algebraMap k _ c₂ * Ly := by
    intro g hg
    have hdeg : g ∈ degBound f (3 * 1) := hg.1
    rw [mem_degBound_iff] at hdeg
    let c₂ : k := (coordEquiv f g).q.coeff 0
    have hq_eq : (coordEquiv f g).q = Polynomial.C c₂ :=
      Polynomial.eq_C_of_natDegree_le_zero (hdeg.2.2 (by omega))
    let g' : HyperellipticCoordRing f := g - algebraMap k _ c₂ * Ly
    have hg'_mem : g' ∈ H0_node f α β 1 := by
      have hLy1 : Ly ∈ H0_node f α β 1 := ⟨hLy_deg3, by change Ly ∈ pointIdeal f 0 (-α) ^ 1; rwa [pow_one (pointIdeal f 0 (-α))], by change Ly ∈ pointIdeal f 1 (-β) ^ 1; rwa [pow_one (pointIdeal f 1 (-β))]⟩
      exact Submodule.sub_mem _ hg (by rw [← Algebra.smul_def c₂ Ly]; exact Submodule.smul_mem _ c₂ hLy1)
    have hg'_q : (coordEquiv f g').q = 0 := by
      dsimp only [g']
      rw [map_sub, map_mul, AlgEquiv.commutes, qr_algebraMap, coordEquiv_Ly]
      simp [qr_sub_q, qr_mul_q, hq_eq]
    have hg'_p_deg : (coordEquiv f g').p.natDegree ≤ 3 := (mem_degBound_iff f 3 g').mp hg'_mem.1 |>.1
    have hval0 : (coordEquiv f g').p.eval 0 = 0 := by
      have hm0 : g' ∈ pointIdeal f 0 (-α) ^ 1 := hg'_mem.2.1
      by_cases hα : α ≠ 0
      · obtain ⟨s, hsa, hsf⟩ := exists_hensel_sqrt hchar f 0 α hα h0 1
        rw [pointIdeal_eq_nonWeierstrass hchar f 0 α hα 1 s hsa hsf] at hm0
        rw [hg'_q, zero_mul, sub_zero, pow_one] at hm0
        exact Polynomial.dvd_iff_isRoot.mp hm0
      · push Not at hα; subst hα
        rw [neg_zero, pointIdeal_eq_Weierstrass f 0 (by simpa using h0) (by simpa using hs0 rfl) 1] at hm0
        exact Polynomial.dvd_iff_isRoot.mp (by simpa using hm0.1)
    have hval1 : (coordEquiv f g').p.eval 1 = 0 := by
      have hm1 : g' ∈ pointIdeal f 1 (-β) ^ 1 := hg'_mem.2.2
      by_cases hβ : β ≠ 0
      · obtain ⟨s, hsa, hsf⟩ := exists_hensel_sqrt hchar f 1 β hβ h1 1
        rw [pointIdeal_eq_nonWeierstrass hchar f 1 β hβ 1 s hsa hsf] at hm1
        rw [hg'_q, zero_mul, sub_zero, pow_one] at hm1
        exact Polynomial.dvd_iff_isRoot.mp hm1
      · push Not at hβ; subst hβ
        rw [neg_zero, pointIdeal_eq_Weierstrass f 1 (by simpa using h1) (by simpa using hs1 rfl) 1] at hm1
        exact Polynomial.dvd_iff_isRoot.mp (by simpa using hm1.1)
    have hdvd : Polynomial.X * (Polynomial.X - Polynomial.C 1) ∣ (coordEquiv f g').p :=
      dvd_X_mul_X_sub_one_of_dvd (by rw [← sub_zero Polynomial.X, ← map_zero Polynomial.C]; exact Polynomial.dvd_iff_isRoot.mpr hval0)
        (Polynomial.dvd_iff_isRoot.mpr hval1)
    obtain ⟨Q, hQ⟩ := hdvd
    have hQ_deg : Q.natDegree ≤ 1 := by
      by_cases hQ0 : Q = 0
      · simp [hQ0]
      · have hD_mon : (Polynomial.X * (Polynomial.X - Polynomial.C (1 : k))).Monic :=
          Polynomial.monic_X.mul (Polynomial.monic_X_sub_C 1)
        have hD_d : (Polynomial.X * (Polynomial.X - Polynomial.C (1 : k))).natDegree = 2 := by
          rw [Polynomial.natDegree_mul Polynomial.X_ne_zero (Polynomial.monic_X_sub_C 1).ne_zero,
            Polynomial.natDegree_X, Polynomial.natDegree_X_sub_C]
        rw [hQ, Polynomial.natDegree_mul hD_mon.ne_zero hQ0, hD_d] at hg'_p_deg
        omega
    have hQ_lin : Q = Polynomial.C (Q.coeff 0) + Polynomial.C (Q.coeff 1) * Polynomial.X := by
      ext m
      match m with
      | 0 => simp
      | 1 => simp
      | m + 2 =>
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
        simp
    refine ⟨Q.coeff 0, Q.coeff 1, c₂, ?_⟩
    have hg'_eq : g' = algebraMap k _ (Q.coeff 0) * D0 + algebraMap k _ (Q.coeff 1) * (coordX f * D0) := by
      apply (coordEquiv f).injective
      rw [map_add, map_mul (coordEquiv f) (algebraMap k _ (Q.coeff 0)),
        map_mul (coordEquiv f) (algebraMap k _ (Q.coeff 1)),
        AlgEquiv.commutes, AlgEquiv.commutes, qr_algebraMap, qr_algebraMap,
        coordEquiv_D0, coordEquiv_xD0]
      apply QR.ext
      · simp only [qr_add_p, qr_mul_p, zero_mul, add_zero]; conv_lhs => rw [hQ, hQ_lin]
        ring
      · simp only [qr_add_q, qr_mul_q, zero_mul, add_zero, mul_zero, hg'_q]
    dsimp only [g'] at hg'_eq
    rw [← hg'_eq]; ring
  have hH_step : ∀ n : ℕ, 2 ≤ n →
      ∃ (φ₁ φ₂ : HyperellipticCoordRing f →ₗ[k] k),
        φ₁ (Ly ^ n) ≠ 0 ∧
        φ₁ (T0 * Ly ^ (n - 2)) = 0 ∧
        φ₂ (T0 * Ly ^ (n - 2)) ≠ 0 ∧
        φ₁ ((coordX f * D0) ^ n) = 0 ∧ φ₂ ((coordX f * D0) ^ n) = 0 ∧
        φ₁ ((coordX f * D0) ^ (n - 1) * Ly) = 0 ∧ φ₂ ((coordX f * D0) ^ (n - 1) * Ly) = 0 ∧
        (∀ h ∈ H0_node f α β (n - 1), φ₁ (D0 * h) = 0 ∧ φ₂ (D0 * h) = 0) ∧
        (∀ g ∈ H0_node f α β n, φ₁ g = 0 → φ₂ g = 0 →
          (coordEquiv f g).p.coeff (3 * n) = 0 → (coordEquiv f g).q.coeff (3 * n - 3) = 0 →
          ∃ h ∈ H0_node f α β (n - 1), g = D0 * h) := by
    intro n hn
    have hL0 : L.eval 0 = α := by dsimp only [L, l₀]; simp
    have hL1 : L.eval 1 = β := by dsimp only [L, l₀, l₁]; simp
    obtain ⟨φ₁, hφ₁_u1, hφ₁_high, hφ₁_x, hφ₁_dvd, hφ₁_cancel, _, _⟩ :=
      exists_node_point_functional hchar h0 hL0 (fun hα => by simpa using hs0 hα) n hn
    obtain ⟨φ₂, hφ₂_u1, hφ₂_high, hφ₂_x, hφ₂_dvd, hφ₂_cancel, _, hφ₂_D⟩ :=
      exists_node_point_functional hchar h1 hL1 (fun hβ => by simpa using hs1 hβ) n hn
    refine ⟨φ₁, φ₂, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rwa [hLy_eq]
    · -- φ₁ (T0 * Ly^(n-2)) = 0 since T0 = x * (Ly^2 - x^2 D0^2) and (Ly^2 - x^2 D0^2) * Ly^(n-2) ∈ m_0^(n-1)!
      have hfac : T0 * Ly ^ (n - 2) = (coordX f - algebraMap k _ 0) * ((Ly ^ 2 - coordX f ^ 2 * D0 ^ 2) * Ly ^ (n - 2)) := by
        dsimp only [T0]; simp [mul_assoc]
      rw [hfac]
      refine hφ₁_x _ ?_
      have hmem2 : Ly ^ 2 - coordX f ^ 2 * D0 ^ 2 ∈ pointIdeal f 0 (-α) ^ 2 := by
        rw [sq Ly, sq D0, sq (pointIdeal f 0 (-α))]
        exact Ideal.sub_mem _ (Ideal.mul_mem_mul hLy_m0 hLy_m0)
          (Ideal.mul_mem_left _ _ (Ideal.mul_mem_mul hD0_m0 hD0_m0))
      have hmem_n2 : Ly ^ (n - 2) ∈ pointIdeal f 0 (-α) ^ (n - 2) := Ideal.pow_mem_pow hLy_m0 (n - 2)
      have hmem_n : (Ly ^ 2 - coordX f ^ 2 * D0 ^ 2) * Ly ^ (n - 2) ∈ pointIdeal f 0 (-α) ^ n := by
        have h := Ideal.mul_mem_mul hmem2 hmem_n2
        rwa [← pow_add, show 2 + (n - 2) = n by omega] at h
      exact Ideal.pow_le_pow_right (by omega) hmem_n
    · -- φ₂ (T0 * Ly^(n-2)) = φ₂(x * Ly^n) - φ₂(x^3 D0^2 Ly^(n-2)) = 1 * φ₂(Ly^n) - 0 ≠ 0!
      have hsplit : T0 * Ly ^ (n - 2) =
          Polynomial.aeval (coordX f) (Polynomial.X : Polynomial k) * Ly ^ n -
          (coordX f - algebraMap k _ 1) * (coordX f ^ 3 * (coordX f ^ 2 * (coordX f - algebraMap k _ 1)) * Ly ^ (n - 2)) := by
        dsimp only [T0, D0]
        rw [Polynomial.aeval_X]
        have hpow : Ly ^ 2 * Ly ^ (n - 2) = Ly ^ n := by
          rw [← pow_add]; congr 1; omega
        calc coordX f * (Ly ^ 2 - coordX f ^ 2 * (coordX f * (coordX f - algebraMap k _ 1)) ^ 2) * Ly ^ (n - 2)
            = coordX f * (Ly ^ 2 * Ly ^ (n - 2)) -
              coordX f * (coordX f ^ 2 * (coordX f * (coordX f - algebraMap k _ 1)) ^ 2) * Ly ^ (n - 2) := by ring
          _ = coordX f * Ly ^ n -
              (coordX f - algebraMap k _ 1) * (coordX f ^ 3 * (coordX f ^ 2 * (coordX f - algebraMap k _ 1)) * Ly ^ (n - 2)) := by
            rw [hpow]; ring
      rw [hsplit, map_sub]
      have hterm2 : φ₂ ((coordX f - algebraMap k _ 1) *
          (coordX f ^ 3 * (coordX f ^ 2 * (coordX f - algebraMap k _ 1)) * Ly ^ (n - 2))) = 0 := by
        refine hφ₂_x _ ?_
        have h1' : coordX f - algebraMap k _ 1 ∈ pointIdeal f 1 (-β) ^ 1 := by simpa using hx1_mem_m1
        have h2' : Ly ^ (n - 2) ∈ pointIdeal f 1 (-β) ^ (n - 2) := Ideal.pow_mem_pow hLy_m1 (n - 2)
        have h3' := Ideal.mul_mem_mul h1' h2'
        rw [← pow_add, show 1 + (n - 2) = n - 1 by omega] at h3'
        have heq : coordX f ^ 3 * (coordX f ^ 2 * (coordX f - algebraMap k _ 1)) * Ly ^ (n - 2) =
            (coordX f ^ 3 * coordX f ^ 2) * ((coordX f - algebraMap k _ 1) * Ly ^ (n - 2)) := by ring
        rw [heq]
        exact Ideal.mul_mem_left _ _ h3'
      rw [hterm2, sub_zero, hLy_eq, hφ₂_D Polynomial.X, Polynomial.eval_X, one_mul]
      exact hφ₂_u1
    · -- φ₁ ((x * D0)^n) = 0
      refine hφ₁_high _ ?_
      rw [map_pow, coordEquiv_xD0, coordEquiv_pure_pow]
      refine ⟨?_, dvd_zero _⟩
      have hX : Polynomial.X - Polynomial.C (0 : k) = Polynomial.X := by simp
      rw [hX]
      have hfac : (Polynomial.X * (Polynomial.X * (Polynomial.X - Polynomial.C (1 : k)))) ^ n =
          Polynomial.X ^ (2 * n) * (Polynomial.X - Polynomial.C 1) ^ n := by
        rw [show Polynomial.X * (Polynomial.X * (Polynomial.X - Polynomial.C (1 : k))) =
            Polynomial.X ^ 2 * (Polynomial.X - Polynomial.C 1) by ring, mul_pow, ← pow_mul]
      rw [hfac]
      exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _
    · -- φ₂ ((x * D0)^n) = 0
      refine hφ₂_high _ ?_
      rw [map_pow, coordEquiv_xD0, coordEquiv_pure_pow]
      refine ⟨?_, dvd_zero _⟩
      have hfac : (Polynomial.X * (Polynomial.X * (Polynomial.X - Polynomial.C (1 : k)))) ^ n =
          (Polynomial.X - Polynomial.C 1) ^ n * Polynomial.X ^ (2 * n) := by
        rw [show Polynomial.X * (Polynomial.X * (Polynomial.X - Polynomial.C (1 : k))) =
            (Polynomial.X - Polynomial.C 1) * Polynomial.X ^ 2 by ring, mul_pow, ← pow_mul]
      rw [hfac]
      exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _
    · -- φ₁ ((x * D0)^(n-1) * Ly) = 0
      refine hφ₁_high _ ?_
      rw [map_mul, map_pow, coordEquiv_xD0, coordEquiv_pure_pow, coordEquiv_Ly]
      simp only [qr_mul_p, qr_mul_q, zero_mul, add_zero, mul_one]
      have hX : Polynomial.X - Polynomial.C (0 : k) = Polynomial.X := by simp
      rw [hX]
      have hfac : (Polynomial.X * (Polynomial.X * (Polynomial.X - Polynomial.C (1 : k)))) ^ (n - 1) =
          Polynomial.X ^ (2 * (n - 1)) * (Polynomial.X - Polynomial.C 1) ^ (n - 1) := by
        rw [show Polynomial.X * (Polynomial.X * (Polynomial.X - Polynomial.C (1 : k))) =
            Polynomial.X ^ 2 * (Polynomial.X - Polynomial.C 1) by ring, mul_pow, ← pow_mul]
      rw [hfac]
      exact ⟨dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _) _,
             dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _⟩
    · -- φ₂ ((x * D0)^(n-1) * Ly) = 0
      have hfac : (coordX f * D0) ^ (n - 1) * Ly =
          (coordX f - algebraMap k _ 1) * ((coordX f ^ 2) * (coordX f * D0) ^ (n - 2) * Ly) := by
        have hp : (coordX f * D0) ^ (n - 1) = (coordX f * D0) * (coordX f * D0) ^ (n - 2) := by
          rw [← pow_succ']; congr 1; omega
        rw [hp]; dsimp only [D0]; ring
      rw [hfac]
      refine hφ₂_x _ ?_
      have h1' : (coordX f * D0) ^ (n - 2) ∈ pointIdeal f 1 (-β) ^ (n - 2) :=
        Ideal.pow_mem_pow (Ideal.mul_mem_left _ _ hD0_m1) (n - 2)
      have h2' : Ly ∈ pointIdeal f 1 (-β) ^ 1 := by simpa using hLy_m1
      have h3' := Ideal.mul_mem_mul h1' h2'
      rw [← pow_add (pointIdeal f 1 (-β)), show (n - 2) + 1 = n - 1 by omega] at h3'
      rw [mul_assoc]
      exact Ideal.mul_mem_left _ _ h3'
    · -- ∀ h ∈ H0_node (n-1), φ₁ (D0 * h) = 0 ∧ φ₂ (D0 * h) = 0
      intro h hh
      constructor
      · have hfac : D0 * h = (coordX f - algebraMap k _ 0) * ((coordX f - algebraMap k _ 1) * h) := by
          dsimp only [D0]; simp [mul_assoc]
        rw [hfac]
        exact hφ₁_x _ (Ideal.mul_mem_left _ _ hh.2.1)
      · have hfac : D0 * h = (coordX f - algebraMap k _ 1) * (coordX f * h) := by
          dsimp only [D0]; ring
        rw [hfac]
        exact hφ₂_x _ (Ideal.mul_mem_left _ _ hh.2.2)
    · -- Step divisibility: g ∈ H0_node n, φ₁ g = 0, φ₂ g = 0, top coeffs 0 → ∃ h ∈ H0_node (n-1), g = D0 * h
      intro g hg hφ₁0 hφ₂0 hp_top hq_top
      have h0_dvd := hφ₁_dvd g hg.2.1 hφ₁0
      have h1_dvd := hφ₂_dvd g hg.2.2 hφ₂0
      have hp_dvd : Polynomial.X * (Polynomial.X - Polynomial.C 1) ∣ (coordEquiv f g).p :=
        dvd_X_mul_X_sub_one_of_dvd (by simpa using h0_dvd.1) h1_dvd.1
      have hq_dvd : Polynomial.X * (Polynomial.X - Polynomial.C 1) ∣ (coordEquiv f g).q :=
        dvd_X_mul_X_sub_one_of_dvd (by simpa using h0_dvd.2) h1_dvd.2
      obtain ⟨p₁, hp₁⟩ := hp_dvd
      obtain ⟨q₁, hq₁⟩ := hq_dvd
      let h : HyperellipticCoordRing f := (coordEquiv f).symm ⟨p₁, q₁⟩
      have hgh : g = D0 * h := by
        apply (coordEquiv f).injective
        rw [map_mul, coordEquiv_D0, AlgEquiv.apply_symm_apply]
        apply QR.ext
        · simp [qr_mul_p, hp₁]
        · simp [qr_mul_q, hq₁]
      refine ⟨h, ⟨?_, ?_, ?_⟩, hgh⟩
      · -- h ∈ degBound f (3 * (n - 1))
        have hdeg : g ∈ degBound f (3 * n) := hg.1
        change h ∈ degBound f (3 * (n - 1))
        rw [mem_degBound_iff] at hdeg ⊢
        rw [AlgEquiv.apply_symm_apply]
        dsimp only
        have hD_mon : (Polynomial.X * (Polynomial.X - Polynomial.C (1 : k))).Monic :=
          Polynomial.monic_X.mul (Polynomial.monic_X_sub_C 1)
        have hD_d : (Polynomial.X * (Polynomial.X - Polynomial.C (1 : k))).natDegree = 2 := by
          rw [Polynomial.natDegree_mul Polynomial.X_ne_zero (Polynomial.monic_X_sub_C 1).ne_zero,
            Polynomial.natDegree_X, Polynomial.natDegree_X_sub_C]
        have hp_le : (coordEquiv f g).p.natDegree ≤ 3 * n - 1 := by
          by_cases hle : (coordEquiv f g).p.natDegree = 3 * n
          · have hlc : (coordEquiv f g).p.leadingCoeff = 0 := by
              rw [Polynomial.leadingCoeff, hle]; exact hp_top
            have h0' : (coordEquiv f g).p = 0 := Polynomial.leadingCoeff_eq_zero.mp hlc
            rw [h0']; simp
          · have := hdeg.1; omega
        have hq_le : (coordEquiv f g).q.natDegree ≤ 3 * n - 4 := by
          have hq_le0 := hdeg.2.2 (by omega)
          by_cases hle : (coordEquiv f g).q.natDegree = 3 * n - 3
          · have hlc : (coordEquiv f g).q.leadingCoeff = 0 := by
              rw [Polynomial.leadingCoeff, hle]; exact hq_top
            have h0' : (coordEquiv f g).q = 0 := Polynomial.leadingCoeff_eq_zero.mp hlc
            rw [h0']; simp
          · omega
        refine ⟨?_, fun hlt => by omega, fun _ => ?_⟩
        · by_cases hp₁0 : p₁ = 0
          · simp [hp₁0]
          · rw [hp₁, Polynomial.natDegree_mul hD_mon.ne_zero hp₁0, hD_d] at hp_le; omega
        · by_cases hq₁0 : q₁ = 0
          · simp [hq₁0]
          · rw [hq₁, Polynomial.natDegree_mul hD_mon.ne_zero hq₁0, hD_d] at hq_le; omega
      · -- h ∈ pointIdeal f 0 (-α) ^ (n - 1)
        refine hφ₁_cancel (Polynomial.X - Polynomial.C 1) (by simp) g hg.2.1 hφ₁0 h ?_
        rw [hgh]; congr 1
        simp only [map_mul, map_sub, Polynomial.aeval_X, map_zero, sub_zero, Polynomial.aeval_C]
        dsimp only [D0]
      · -- h ∈ pointIdeal f 1 (-β) ^ (n - 1)
        refine hφ₂_cancel Polynomial.X (by simp) g hg.2.2 hφ₂0 h ?_
        rw [hgh]; congr 1
        simp only [map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C]
        dsimp only [D0]; ring
  -- Apply deg4_all_results!
  obtain ⟨hker, hrange, hdim, hnocubic⟩ :=
    deg4_all_results hf_eq (H0_node f α β) (fun _ => inf_le_left) hH0 hH_mem hH_mul_D0 hH1 hH_step
  have helim := deg4_elim (1 : k) l₀ l₁ g₀ g₁ g₂ g₃
  simp only [map_one, one_mul] at helim
  have hQ0 : deg4Map f 1 l₀ l₁ (embed3to4 (deg4Quartic (1 : k) l₀ l₁ g₀ g₁ g₂ g₃)) = 0 :=
    deg4Ideal_le_ker hf_eq (deg4Quartic_mem_ideal (1 : k) l₀ l₁ g₀ g₁ g₂ g₃)
  have haff := deg4Quartic_aff_coeffs (1 : k) l₀ l₁ g₀ g₁ g₂ g₃
  exact ⟨hker, hrange, hdim, hnocubic, helim, hQ0,
    haff.1, haff.2.1, haff.2.2.1, haff.2.2.2.1, haff.2.2.2.2.1, haff.2.2.2.2.2.1⟩

lemma case3_cusp_proof (hchar : (2 : k) ≠ 0) {f : Polynomial k}
    (hf_monic : f.Monic) (hf_deg : f.natDegree = 6)
    (α : k) (h0 : f.eval 0 = α ^ 2) (hα : α ≠ 0) :
    ∃ g₀ g₁ g₂ g₃ : k,
      let l₀ : k := α
      let l₁ : k := f.coeff 1 / (2 * α)
      let Q := deg4Quartic (0 : k) l₀ l₁ g₀ g₁ g₂ g₃
      RingHom.ker (deg4Map f 0 l₀ l₁).toRingHom = deg4Ideal 0 l₀ l₁ g₀ g₁ g₂ g₃ ∧
      Set.range (deg4Map f 0 l₀ l₁) = gradedSectionCarrier f (H0_cusp f α) ∧
      (∀ n : ℕ, 1 ≤ n → Nonempty ((Fin (4 * n - 1) → k) ≃ₗ[k] H0_cusp f α n)) ∧
      (∀ P : MvPolynomial (Fin 3) k, P.totalDegree ≤ 3 →
        deg4Map f 0 l₀ l₁ (embed3to4 P) = 0 → P = 0) ∧
      (MvPolynomial.X 1 * deg4Rel1 -
          MvPolynomial.X 0 * deg4Rel2 0 l₀ l₁ g₀ g₁ g₂ g₃ = -embed3to4 Q) ∧
      deg4Map f 0 l₀ l₁ (embed3to4 Q) = 0 ∧
      (let qAff := affineChartAt001 Q;
        MvPolynomial.coeff 0 qAff = 0 ∧
        MvPolynomial.coeff (Finsupp.single 0 1) qAff = 0 ∧
        MvPolynomial.coeff (Finsupp.single 1 1) qAff = 0 ∧
        MvPolynomial.coeff (Finsupp.single 0 2) qAff = 0 ∧
        MvPolynomial.coeff (Finsupp.single 0 1 + Finsupp.single 1 1) qAff = 0 ∧
        MvPolynomial.coeff (Finsupp.single 1 2) qAff = 1 ∧
        MvPolynomial.coeff (Finsupp.single 0 3) qAff = -2 * α) := by
  obtain ⟨g₀, g₁, g₂, g₃, hf_eq⟩ := monic_deg6_factor_cusp hchar hf_monic hf_deg α h0 hα
  refine ⟨g₀, g₁, g₂, g₃, ?_⟩
  let l₀ : k := α
  let l₁ : k := f.coeff 1 / (2 * α)
  let L : Polynomial k := Polynomial.C l₀ + Polynomial.C l₁ * Polynomial.X
  let D0 : HyperellipticCoordRing f := coordX f * (coordX f - algebraMap k _ 0)
  let Ly : HyperellipticCoordRing f := algebraMap k _ l₀ + algebraMap k _ l₁ * coordX f + coordY f
  let T0 : HyperellipticCoordRing f := coordX f * (Ly ^ 2 - coordX f ^ 2 * D0 ^ 2)
  have hD0_eq : D0 = coordX f ^ 2 := by dsimp only [D0]; simp [sq]
  have hLy_eq : Ly = (coordEquiv f).symm ⟨L, 1⟩ := by
    apply (coordEquiv f).injective
    rw [AlgEquiv.apply_symm_apply, coordEquiv_Ly]
  have hx_mem_m0 : coordX f ∈ pointIdeal f 0 (-α) := by
    have h : coordX f - algebraMap k _ 0 ∈ pointIdeal f 0 (-α) := Ideal.subset_span (Set.mem_insert _ _)
    simpa [pointIdeal] using h
  have hD0_m2 : D0 ∈ pointIdeal f 0 (-α) ^ 2 := by
    rw [hD0_eq, sq (coordX f), sq (pointIdeal f 0 (-α))]; exact Ideal.mul_mem_mul hx_mem_m0 hx_mem_m0
  have hLy_m2 : Ly ∈ pointIdeal f 0 (-α) ^ 2 := by
    have hX2_dvd : (Polynomial.X - Polynomial.C (0 : k)) ^ 2 ∣ L ^ 2 - f := by
      have heq : L ^ 2 - f = -(Polynomial.X * (Polynomial.X - Polynomial.C 0)) *
          (Polynomial.X ^ 4 + Polynomial.C g₃ * Polynomial.X ^ 3 + Polynomial.C g₂ * Polynomial.X ^ 2 +
            Polynomial.C g₁ * Polynomial.X + Polynomial.C g₀) := by
        rw [hf_eq]; dsimp only [L]; ring
      rw [heq]
      refine ⟨-(Polynomial.X ^ 4 + Polynomial.C g₃ * Polynomial.X ^ 3 + Polynomial.C g₂ * Polynomial.X ^ 2 +
        Polynomial.C g₁ * Polynomial.X + Polynomial.C g₀), ?_⟩
      simp [sq]; ring
    rw [pointIdeal_eq_nonWeierstrass hchar f 0 α hα 2 L (by dsimp only [L, l₀]; simp) hX2_dvd]
    rw [coordEquiv_Ly]; simp [L]
  have hD0_deg3 : D0 ∈ degBound f 3 := by
    rw [mem_degBound_iff, coordEquiv_D0]
    refine ⟨le_trans Polynomial.natDegree_mul_le (by simp),
      fun h => by omega, fun _ => by simp⟩
  have hxD0_deg3 : coordX f * D0 ∈ degBound f 3 := by
    rw [mem_degBound_iff, coordEquiv_xD0]
    refine ⟨le_trans Polynomial.natDegree_mul_le (by
      have h1' : (Polynomial.X * (Polynomial.X - Polynomial.C (0 : k))).natDegree ≤ 2 :=
        le_trans Polynomial.natDegree_mul_le (by rw [Polynomial.natDegree_X, Polynomial.natDegree_X_sub_C])
      rw [Polynomial.natDegree_X]; omega), fun h => by omega, fun _ => by simp⟩
  have hLy_deg3 : Ly ∈ degBound f 3 := by
    rw [mem_degBound_iff, coordEquiv_Ly]
    refine ⟨le_trans (Polynomial.natDegree_add_le _ _)
      (max_le (by simp) (le_trans Polynomial.natDegree_mul_le (by simp))),
      fun h => by omega, fun _ => by simp⟩
  have hH_mul : ∀ m n, ∀ a ∈ H0_cusp f α m, ∀ b ∈ H0_cusp f α n, a * b ∈ H0_cusp f α (m + n) := by
    intro m n a ha b hb
    refine ⟨?_, ?_⟩
    · have h := degBound_mul_mem hf_deg ha.1 hb.1
      rwa [show 3 * m + 3 * n = 3 * (m + n) by omega] at h
    · change a * b ∈ pointIdeal f 0 (-α) ^ (2 * (m + n))
      rw [show 2 * (m + n) = 2 * m + 2 * n by omega, pow_add (pointIdeal f 0 (-α))]
      exact Ideal.mul_mem_mul ha.2 hb.2
  have h1_mem : (1 : HyperellipticCoordRing f) ∈ H0_cusp f α 0 := by
    refine ⟨?_, ?_⟩
    · change (1 : HyperellipticCoordRing f) ∈ degBound f (3 * 0); rw [mem_degBound_iff, map_one]; simp [qr_one_p, qr_one_q]
    · change (1 : HyperellipticCoordRing f) ∈ pointIdeal f 0 (-α) ^ (2 * 0); rw [mul_zero, pow_zero (pointIdeal f 0 (-α)), Ideal.one_eq_top]; trivial
  have hT0_mem : T0 ∈ H0_cusp f α 2 := by
    refine ⟨deg4_T0_mem_degBound hf_eq, ?_⟩
    have hsq : Ly ^ 2 - coordX f ^ 2 * D0 ^ 2 ∈ pointIdeal f 0 (-α) ^ 4 := by
      have h1' : Ly ^ 2 ∈ pointIdeal f 0 (-α) ^ 4 := by
        rw [sq Ly, show (4 : ℕ) = 2 + 2 by rfl, pow_add (pointIdeal f 0 (-α))]
        exact Ideal.mul_mem_mul hLy_m2 hLy_m2
      have h2' : coordX f ^ 2 * D0 ^ 2 ∈ pointIdeal f 0 (-α) ^ 4 := by
        rw [sq D0, show (4 : ℕ) = 2 + 2 by rfl, pow_add (pointIdeal f 0 (-α))]
        exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_mul hD0_m2 hD0_m2)
      exact Ideal.sub_mem _ h1' h2'
    exact Ideal.mul_mem_left _ _ hsq
  have hH_mem : ∀ P : MvPolynomial (Fin 4) k, deg4Map f 0 l₀ l₁ P ∈ gradedSectionCarrier f (H0_cusp f α) :=
    deg4Map_mem_gradedSectionCarrier (H0_cusp f α) h1_mem hH_mul
      ⟨hD0_deg3, hD0_m2⟩
      ⟨hxD0_deg3, Ideal.mul_mem_left _ _ hD0_m2⟩
      ⟨hLy_deg3, hLy_m2⟩
      hT0_mem
  have hH0 : ∀ g, g ∈ H0_cusp f α 0 ↔ ∃ c : k, g = algebraMap k _ c := by
    intro g
    constructor
    · intro hg
      have hd : g ∈ degBound f (3 * 0) := hg.1
      rw [mem_degBound_iff] at hd
      refine ⟨(coordEquiv f g).p.coeff 0, ?_⟩
      apply (coordEquiv f).injective
      rw [AlgEquiv.commutes, qr_algebraMap]
      apply QR.ext
      · exact Polynomial.eq_C_of_natDegree_le_zero hd.1
      · exact hd.2.1 (by omega)
    · rintro ⟨c, rfl⟩
      rw [← mul_one (algebraMap k (HyperellipticCoordRing f) c), ← Algebra.smul_def c (1 : HyperellipticCoordRing f)]
      exact Submodule.smul_mem _ c h1_mem
  have hH_mul_D0 : ∀ n, ∀ g ∈ H0_cusp f α n, D0 * g ∈ H0_cusp f α (n + 1) := by
    intro n g hg
    have h := hH_mul 1 n D0 ⟨hD0_deg3, hD0_m2⟩ g hg
    rwa [add_comm 1 n] at h
  have hH1 : ∀ g ∈ H0_cusp f α 1, ∃ c₀ c₁ c₂ : k,
      g = algebraMap k _ c₀ * D0 + algebraMap k _ c₁ * (coordX f * D0) + algebraMap k _ c₂ * Ly := by
    intro g hg
    have hdeg : g ∈ degBound f (3 * 1) := hg.1
    rw [mem_degBound_iff] at hdeg
    let c₂ : k := (coordEquiv f g).q.coeff 0
    have hq_eq : (coordEquiv f g).q = Polynomial.C c₂ :=
      Polynomial.eq_C_of_natDegree_le_zero (hdeg.2.2 (by omega))
    let g' : HyperellipticCoordRing f := g - algebraMap k _ c₂ * Ly
    have hg'_mem : g' ∈ H0_cusp f α 1 := by
      have hLy1 : Ly ∈ H0_cusp f α 1 := ⟨hLy_deg3, hLy_m2⟩
      exact Submodule.sub_mem _ hg (by rw [← Algebra.smul_def c₂ Ly]; exact Submodule.smul_mem _ c₂ hLy1)
    have hg'_q : (coordEquiv f g').q = 0 := by
      dsimp only [g']
      rw [map_sub, map_mul, AlgEquiv.commutes, qr_algebraMap, coordEquiv_Ly]
      simp [qr_sub_q, qr_mul_q, hq_eq]
    have hg'_p_deg : (coordEquiv f g').p.natDegree ≤ 3 := (mem_degBound_iff f 3 g').mp hg'_mem.1 |>.1
    have hX2_dvd_f : (Polynomial.X - Polynomial.C (0 : k)) ^ 2 ∣ L ^ 2 - f := by
      have heq : L ^ 2 - f = -(Polynomial.X * (Polynomial.X - Polynomial.C 0)) *
          (Polynomial.X ^ 4 + Polynomial.C g₃ * Polynomial.X ^ 3 + Polynomial.C g₂ * Polynomial.X ^ 2 +
            Polynomial.C g₁ * Polynomial.X + Polynomial.C g₀) := by
        rw [hf_eq]; dsimp only [L]; ring
      rw [heq]
      refine ⟨-(Polynomial.X ^ 4 + Polynomial.C g₃ * Polynomial.X ^ 3 + Polynomial.C g₂ * Polynomial.X ^ 2 +
        Polynomial.C g₁ * Polynomial.X + Polynomial.C g₀), ?_⟩
      simp [sq]; ring
    have hdvd : Polynomial.X ^ 2 ∣ (coordEquiv f g').p := by
      have hm2 : g' ∈ pointIdeal f 0 (-α) ^ 2 := hg'_mem.2
      rw [pointIdeal_eq_nonWeierstrass hchar f 0 α hα 2 L (by dsimp only [L, l₀]; simp) hX2_dvd_f] at hm2
      simpa [hg'_q] using hm2
    obtain ⟨Q, hQ⟩ := hdvd
    have hQ_deg : Q.natDegree ≤ 1 := by
      by_cases hQ0 : Q = 0
      · simp [hQ0]
      · rw [hQ, Polynomial.natDegree_mul (pow_ne_zero 2 Polynomial.X_ne_zero) hQ0,
          Polynomial.natDegree_X_pow] at hg'_p_deg
        omega
    have hQ_lin : Q = Polynomial.C (Q.coeff 0) + Polynomial.C (Q.coeff 1) * Polynomial.X := by
      ext m
      match m with
      | 0 => simp
      | 1 => simp
      | m + 2 =>
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
        simp
    refine ⟨Q.coeff 0, Q.coeff 1, c₂, ?_⟩
    have hg'_eq : g' = algebraMap k _ (Q.coeff 0) * D0 + algebraMap k _ (Q.coeff 1) * (coordX f * D0) := by
      apply (coordEquiv f).injective
      rw [map_add, map_mul (coordEquiv f) (algebraMap k _ (Q.coeff 0)),
        map_mul (coordEquiv f) (algebraMap k _ (Q.coeff 1)),
        AlgEquiv.commutes, AlgEquiv.commutes, qr_algebraMap, qr_algebraMap,
        coordEquiv_D0, coordEquiv_xD0]
      apply QR.ext
      · simp only [qr_add_p, qr_mul_p, zero_mul, add_zero, map_zero, sub_zero]; conv_lhs => rw [hQ, hQ_lin]
        ring
      · simp only [qr_add_q, qr_mul_q, zero_mul, add_zero, mul_zero, hg'_q]
    dsimp only [g'] at hg'_eq
    rw [← hg'_eq]; ring
  have hH_step : ∀ n : ℕ, 2 ≤ n →
      ∃ (φ₁ φ₂ : HyperellipticCoordRing f →ₗ[k] k),
        φ₁ (Ly ^ n) ≠ 0 ∧
        φ₁ (T0 * Ly ^ (n - 2)) = 0 ∧
        φ₂ (T0 * Ly ^ (n - 2)) ≠ 0 ∧
        φ₁ ((coordX f * D0) ^ n) = 0 ∧ φ₂ ((coordX f * D0) ^ n) = 0 ∧
        φ₁ ((coordX f * D0) ^ (n - 1) * Ly) = 0 ∧ φ₂ ((coordX f * D0) ^ (n - 1) * Ly) = 0 ∧
        (∀ h ∈ H0_cusp f α (n - 1), φ₁ (D0 * h) = 0 ∧ φ₂ (D0 * h) = 0) ∧
        (∀ g ∈ H0_cusp f α n, φ₁ g = 0 → φ₂ g = 0 →
          (coordEquiv f g).p.coeff (3 * n) = 0 → (coordEquiv f g).q.coeff (3 * n - 3) = 0 →
          ∃ h ∈ H0_cusp f α (n - 1), g = D0 * h) := by
    intro n hn
    let φ₁ : HyperellipticCoordRing f →ₗ[k] k :=
      { toFun := fun g => (coordEquiv f g).q.coeff 0
        map_add' := fun g₁ g₂ => by simp [qr_add_q]
        map_smul' := fun c g => by simp [qr_smul_q] }
    let φ₂ : HyperellipticCoordRing f →ₗ[k] k :=
      { toFun := fun g => (coordEquiv f g).q.coeff 1
        map_add' := fun g₁ g₂ => by simp [qr_add_q]
        map_smul' := fun c g => by simp [qr_smul_q] }
    have hL0 : L.eval 0 = α := by dsimp only [L, l₀]; simp
    have hLyn_q0 : (coordEquiv f (Ly ^ n)).q.coeff 0 = (2 * α) ^ (n - 1) := by
      rw [Polynomial.coeff_zero_eq_eval_zero, hLy_eq]
      exact (pow_L_add_y_nonWeierstrass f L 0 α h0 hL0 n (by omega)).2
    have hT0_split : T0 * Ly ^ (n - 2) = coordX f * Ly ^ n - coordX f ^ 7 * Ly ^ (n - 2) := by
      dsimp only [T0]
      rw [hD0_eq]
      have hpow : Ly ^ 2 * Ly ^ (n - 2) = Ly ^ n := by rw [← pow_add]; congr 1; omega
      calc coordX f * (Ly ^ 2 - coordX f ^ 2 * (coordX f ^ 2) ^ 2) * Ly ^ (n - 2)
          = coordX f * (Ly ^ 2 * Ly ^ (n - 2)) - coordX f ^ 7 * Ly ^ (n - 2) := by ring
        _ = coordX f * Ly ^ n - coordX f ^ 7 * Ly ^ (n - 2) := by rw [hpow]
    refine ⟨φ₁, φ₂, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · change (coordEquiv f (Ly ^ n)).q.coeff 0 ≠ 0; rw [hLyn_q0]; exact pow_ne_zero _ (mul_ne_zero hchar hα)
    · change (coordEquiv f (T0 * Ly ^ (n - 2))).q.coeff 0 = 0
      rw [hT0_split, map_sub, map_mul, map_mul, map_pow (coordEquiv f) (coordX f) 7, coordEquiv_coordX, coordEquiv_pure_pow]
      simp [qr_sub_q, qr_mul_q]
    · change (coordEquiv f (T0 * Ly ^ (n - 2))).q.coeff 1 ≠ 0
      rw [hT0_split, map_sub, map_mul, map_mul, map_pow (coordEquiv f) (coordX f) 7, coordEquiv_coordX, coordEquiv_pure_pow]
      simp only [qr_sub_q, qr_mul_q, zero_mul, add_zero, Polynomial.coeff_sub,
        Polynomial.coeff_X_mul, Polynomial.coeff_X_pow_mul']
      rw [if_neg (by omega), sub_zero, hLyn_q0]
      exact pow_ne_zero _ (mul_ne_zero hchar hα)
    · change (coordEquiv f ((coordX f * D0) ^ n)).q.coeff 0 = 0; rw [map_pow, coordEquiv_xD0, coordEquiv_pure_pow]; simp
    · change (coordEquiv f ((coordX f * D0) ^ n)).q.coeff 1 = 0; rw [map_pow, coordEquiv_xD0, coordEquiv_pure_pow]; simp
    · change (coordEquiv f ((coordX f * D0) ^ (n - 1) * Ly)).q.coeff 0 = 0
      rw [map_mul, map_pow, coordEquiv_xD0, coordEquiv_pure_pow, coordEquiv_Ly]
      simp only [qr_mul_q, zero_mul, add_zero, mul_one, map_zero, sub_zero]
      rw [show (Polynomial.X * (Polynomial.X * Polynomial.X)) ^ (n - 1) =
          Polynomial.X ^ (3 * (n - 1)) by ring, Polynomial.coeff_X_pow]
      exact if_neg (by omega)
    · change (coordEquiv f ((coordX f * D0) ^ (n - 1) * Ly)).q.coeff 1 = 0
      rw [map_mul, map_pow, coordEquiv_xD0, coordEquiv_pure_pow, coordEquiv_Ly]
      simp only [qr_mul_q, zero_mul, add_zero, mul_one, map_zero, sub_zero]
      rw [show (Polynomial.X * (Polynomial.X * Polynomial.X)) ^ (n - 1) =
          Polynomial.X ^ (3 * (n - 1)) by ring, Polynomial.coeff_X_pow]
      exact if_neg (by omega)
    · intro h _
      constructor
      · change (coordEquiv f (D0 * h)).q.coeff 0 = 0
        rw [map_mul, coordEquiv_D0]
        simp only [qr_mul_q, zero_mul, add_zero, map_zero, sub_zero, ← sq, Polynomial.coeff_X_pow_mul']
        exact if_neg (by omega)
      · change (coordEquiv f (D0 * h)).q.coeff 1 = 0
        rw [map_mul, coordEquiv_D0]
        simp only [qr_mul_q, zero_mul, add_zero, map_zero, sub_zero, ← sq, Polynomial.coeff_X_pow_mul']
        exact if_neg (by omega)
    · intro g hg hq0 hq1 hp_top hq_top
      dsimp only [φ₁, φ₂] at hq0 hq1
      obtain ⟨s, hsa, hsf⟩ := exists_hensel_sqrt hchar f 0 α hα h0 (2 * n)
      have hsf_prev : (Polynomial.X - Polynomial.C 0) ^ (2 * (n - 1)) ∣ (s ^ 2 - f) :=
        dvd_trans (pow_dvd_pow _ (by omega)) hsf
      have hm_g : (Polynomial.X - Polynomial.C 0) ^ (2 * n) ∣ (coordEquiv f g).p - (coordEquiv f g).q * s :=
        (pointIdeal_eq_nonWeierstrass hchar f 0 α hα (2 * n) s hsa hsf g).mp hg.2
      simp only [map_zero, sub_zero] at hm_g
      have hq_dvd : Polynomial.X ^ 2 ∣ (coordEquiv f g).q := by
        rw [Polynomial.X_pow_dvd_iff]
        intro d hd
        match d with
        | 0 => exact hq0
        | 1 => exact hq1
        | d + 2 => omega
      have hp_dvd : Polynomial.X ^ 2 ∣ (coordEquiv f g).p := by
        have hd2 : Polynomial.X ^ 2 ∣ (coordEquiv f g).p - (coordEquiv f g).q * s :=
          dvd_trans (pow_dvd_pow _ (by omega)) hm_g
        have hqs : Polynomial.X ^ 2 ∣ (coordEquiv f g).q * s := dvd_mul_of_dvd_left hq_dvd s
        simpa using dvd_add hd2 hqs
      obtain ⟨p₁, hp₁⟩ := hp_dvd
      obtain ⟨q₁, hq₁⟩ := hq_dvd
      let h : HyperellipticCoordRing f := (coordEquiv f).symm ⟨p₁, q₁⟩
      have hgh : g = D0 * h := by
        apply (coordEquiv f).injective
        rw [map_mul, coordEquiv_D0, AlgEquiv.apply_symm_apply]
        apply QR.ext
        · simp [qr_mul_p, hp₁, sq]
        · simp [qr_mul_q, hq₁, sq]
      refine ⟨h, ⟨?_, ?_⟩, hgh⟩
      · have hdeg : g ∈ degBound f (3 * n) := hg.1
        change h ∈ degBound f (3 * (n - 1))
        rw [mem_degBound_iff] at hdeg ⊢
        rw [AlgEquiv.apply_symm_apply]
        dsimp only
        have hp_le : (coordEquiv f g).p.natDegree ≤ 3 * n - 1 := by
          by_cases hle : (coordEquiv f g).p.natDegree = 3 * n
          · have hlc : (coordEquiv f g).p.leadingCoeff = 0 := by
              rw [Polynomial.leadingCoeff, hle]; exact hp_top
            rw [Polynomial.leadingCoeff_eq_zero.mp hlc]; simp
          · have := hdeg.1; omega
        have hq_le : (coordEquiv f g).q.natDegree ≤ 3 * n - 4 := by
          have hq_le0 := hdeg.2.2 (by omega)
          by_cases hle : (coordEquiv f g).q.natDegree = 3 * n - 3
          · have hlc : (coordEquiv f g).q.leadingCoeff = 0 := by
              rw [Polynomial.leadingCoeff, hle]; exact hq_top
            rw [Polynomial.leadingCoeff_eq_zero.mp hlc]; simp
          · omega
        refine ⟨?_, fun hlt => by omega, fun _ => ?_⟩
        · by_cases hp₁0 : p₁ = 0
          · simp [hp₁0]
          · rw [hp₁, Polynomial.natDegree_mul (pow_ne_zero 2 Polynomial.X_ne_zero) hp₁0,
              Polynomial.natDegree_X_pow] at hp_le; omega
        · by_cases hq₁0 : q₁ = 0
          · simp [hq₁0]
          · rw [hq₁, Polynomial.natDegree_mul (pow_ne_zero 2 Polynomial.X_ne_zero) hq₁0,
              Polynomial.natDegree_X_pow] at hq_le; omega
      · change h ∈ pointIdeal f 0 (-α) ^ (2 * (n - 1))
        rw [pointIdeal_eq_nonWeierstrass hchar f 0 α hα (2 * (n - 1)) s hsa hsf_prev]
        rw [AlgEquiv.apply_symm_apply]
        simp only [map_zero, sub_zero]
        rw [hp₁, hq₁, show Polynomial.X ^ 2 * p₁ - Polynomial.X ^ 2 * q₁ * s =
            Polynomial.X ^ 2 * (p₁ - q₁ * s) by ring,
          show Polynomial.X ^ (2 * n) = Polynomial.X ^ 2 * Polynomial.X ^ (2 * (n - 1)) by
            rw [← pow_add]; congr 1; omega] at hm_g
        exact (mul_dvd_mul_iff_left (pow_ne_zero 2 Polynomial.X_ne_zero)).mp hm_g
  -- Apply deg4_all_results!
  obtain ⟨hker, hrange, hdim, hnocubic⟩ :=
    deg4_all_results hf_eq (H0_cusp f α) (fun _ => inf_le_left) hH0 hH_mem hH_mul_D0 hH1 hH_step
  have helim := deg4_elim (0 : k) l₀ l₁ g₀ g₁ g₂ g₃
  simp only [map_zero, zero_mul, sub_zero] at helim
  have hQ0 : deg4Map f 0 l₀ l₁ (embed3to4 (deg4Quartic (0 : k) l₀ l₁ g₀ g₁ g₂ g₃)) = 0 :=
    deg4Ideal_le_ker hf_eq (deg4Quartic_mem_ideal (0 : k) l₀ l₁ g₀ g₁ g₂ g₃)
  have haff := deg4Quartic_aff_coeffs (0 : k) l₀ l₁ g₀ g₁ g₂ g₃
  simp only [neg_zero] at haff
  exact ⟨hker, hrange, hdim, hnocubic, helim, hQ0,
    haff.1, haff.2.1, haff.2.2.1, haff.2.2.2.1, haff.2.2.2.2.1, haff.2.2.2.2.2.1, haff.2.2.2.2.2.2⟩

end Cases23

end OMA.S_mo_206473

/-! ## Section 4D: Final Solution Theorem -/

theorem OMA.solution : type_of% @OMA.S_mo_206473.main := by
  intro k _ hchar f hf_monic hf_deg
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨OMA.S_mo_206473.case1_ker_eq hf_monic hf_deg,
      OMA.S_mo_206473.case1_range_eq hf_deg,
      fun n hn => OMA.S_mo_206473.case1_dim f n hn,
      OMA.S_mo_206473.case1Map_conic f⟩
  · intro α β h0 h1 hs0 hs1
    exact OMA.S_mo_206473.case2_node_proof hchar hf_monic hf_deg α β h0 h1 hs0 hs1
  · intro α h0 hα
    exact OMA.S_mo_206473.case3_cusp_proof hchar hf_monic hf_deg α h0 hα
