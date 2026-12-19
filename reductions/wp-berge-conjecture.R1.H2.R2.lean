-- Credit: @MBimrose
import OMAReductions.R_wp_berge_conjecture_R1

/-!
# Berge conjecture R1.H2, reciprocal normalization R2

Using the coordinate-swap homeomorphism `LensSpace p q ≃ₜ LensSpace p qinv` for
`q * qinv ≡ 1 (mod p)`, every higher-order lens-space surgery parameter can be
normalized to one of two classes:
* `Hself`: the parameter is self-inverse, `q * q ≡ 1 (mod p)`;
* `Hcanon`: there is a modular inverse `qinv` with `q < qinv`.

This is complementary to the `p - q` reflection reduction (R1.H2.R1); it uses
the inverse-parameter symmetry rather than conjugation. It does not prove the
open Berge conjecture.
-/

open Set Topology OMA.S_wp_berge_conjecture

namespace OMA.R_wp_berge_conjecture_R1_H2_R2

/-- Swap the two complex coordinates of the unit three-sphere. -/
private def swapS3 (x : Sphere3) : Sphere3 :=
  ⟨(x.val.2, x.val.1), by simpa [add_comm] using x.2⟩

private lemma continuous_swapS3 : Continuous swapS3 :=
  Continuous.subtype_mk
    ((continuous_snd.comp continuous_subtype_val).prodMk
      (continuous_fst.comp continuous_subtype_val))
    _

private lemma swapS3_invol (x : Sphere3) : swapS3 (swapS3 x) = x :=
  Subtype.ext (Prod.ext rfl rfl)

private lemma pow_eq_pow_mod {p : ℕ} {u : Circle} (hu : u ^ p = 1) (n : ℕ) :
    (u : ℂ) ^ n = (u : ℂ) ^ (n % p) := by
  have huc : (u : ℂ) ^ p = 1 := by
    simpa using congrArg (fun z : Circle => (z : ℂ)) hu
  conv_lhs => rw [← Nat.div_add_mod n p]
  rw [pow_add, pow_mul, huc, one_pow, one_mul]

private lemma pow_inv_eq {p q qinv : ℕ}
    (hmod : (q * qinv) % p = 1 % p) {u : Circle} (hu : u ^ p = 1) :
    (u : ℂ) ^ (q * qinv) = (u : ℂ) := by
  have h1 := pow_eq_pow_mod hu (q * qinv)
  have h2 := pow_eq_pow_mod hu 1
  rw [h1, hmod, ← h2, pow_one]

private lemma swap_relation_forward {p q qinv : ℕ}
    (hmod : (q * qinv) % p = 1 % p) {x y : Sphere3}
    (hxy : ∃ u : Circle, u ^ p = 1 ∧ y.val.1 = (u : ℂ) * x.val.1 ∧
      y.val.2 = (u : ℂ) ^ q * x.val.2) :
    Quot.mk (fun a b : Sphere3 => ∃ u : Circle, u ^ p = 1 ∧
      b.val.1 = (u : ℂ) * a.val.1 ∧ b.val.2 = (u : ℂ) ^ qinv * a.val.2)
      (swapS3 x) =
    Quot.mk (fun a b : Sphere3 => ∃ u : Circle, u ^ p = 1 ∧
      b.val.1 = (u : ℂ) * a.val.1 ∧ b.val.2 = (u : ℂ) ^ qinv * a.val.2)
      (swapS3 y) := by
  obtain ⟨u, hu, h1, h2⟩ := hxy
  apply Quot.sound
  refine ⟨u ^ q, ?_, ?_, ?_⟩
  · rw [← pow_mul, mul_comm q p, pow_mul, hu, one_pow]
  · change y.val.2 = ((u ^ q : Circle) : ℂ) * x.val.2
    rw [h2]
    norm_cast
  · change y.val.1 = ((u ^ q : Circle) : ℂ) ^ qinv * x.val.1
    rw [h1]
    congr 1
    have hcirc : (((u ^ q : Circle)) : ℂ) = (u : ℂ) ^ q := by norm_cast
    rw [hcirc, ← pow_mul]
    exact (pow_inv_eq hmod hu).symm

private lemma swap_relation_backward {p q qinv : ℕ}
    (hmod : (q * qinv) % p = 1 % p) {x y : Sphere3}
    (hxy : ∃ u : Circle, u ^ p = 1 ∧ y.val.1 = (u : ℂ) * x.val.1 ∧
      y.val.2 = (u : ℂ) ^ qinv * x.val.2) :
    Quot.mk (fun a b : Sphere3 => ∃ u : Circle, u ^ p = 1 ∧
      b.val.1 = (u : ℂ) * a.val.1 ∧ b.val.2 = (u : ℂ) ^ q * a.val.2)
      (swapS3 x) =
    Quot.mk (fun a b : Sphere3 => ∃ u : Circle, u ^ p = 1 ∧
      b.val.1 = (u : ℂ) * a.val.1 ∧ b.val.2 = (u : ℂ) ^ q * a.val.2)
      (swapS3 y) := by
  obtain ⟨u, hu, h1, h2⟩ := hxy
  apply Quot.sound
  refine ⟨u ^ qinv, ?_, ?_, ?_⟩
  · rw [← pow_mul, mul_comm qinv p, pow_mul, hu, one_pow]
  · change y.val.2 = ((u ^ qinv : Circle) : ℂ) * x.val.2
    rw [h2]
    norm_cast
  · change y.val.1 = ((u ^ qinv : Circle) : ℂ) ^ q * x.val.1
    rw [h1]
    congr 1
    have hcirc : (((u ^ qinv : Circle)) : ℂ) = (u : ℂ) ^ qinv := by norm_cast
    rw [hcirc, ← pow_mul, mul_comm qinv q]
    exact (pow_inv_eq hmod hu).symm

/-- Coordinate swap gives a homeomorphism `LensSpace p q ≃ₜ LensSpace p qinv` whenever
`q * qinv ≡ 1 (mod p)`. -/
private lemma lensSpace_inv_homeo (p q qinv : ℕ)
    (hmod : (q * qinv) % p = 1 % p) :
    Nonempty (LensSpace p q ≃ₜ LensSpace p qinv) := by
  let r1 : Sphere3 → Sphere3 → Prop := fun a b =>
    ∃ u : Circle, u ^ p = 1 ∧ b.val.1 = (u : ℂ) * a.val.1 ∧
      b.val.2 = (u : ℂ) ^ q * a.val.2
  let r2 : Sphere3 → Sphere3 → Prop := fun a b =>
    ∃ u : Circle, u ^ p = 1 ∧ b.val.1 = (u : ℂ) * a.val.1 ∧
      b.val.2 = (u : ℂ) ^ qinv * a.val.2
  let f : LensSpace p q → LensSpace p qinv :=
    Quot.lift (fun x => Quot.mk r2 (swapS3 x))
      (fun x y hxy => swap_relation_forward hmod hxy)
  let g : LensSpace p qinv → LensSpace p q :=
    Quot.lift (fun x => Quot.mk r1 (swapS3 x))
      (fun x y hxy => swap_relation_backward hmod hxy)
  have hf : Continuous f :=
    continuous_quot_lift _ (continuous_quot_mk.comp continuous_swapS3)
  have hg : Continuous g :=
    continuous_quot_lift _ (continuous_quot_mk.comp continuous_swapS3)
  have hgf : ∀ z : LensSpace p q, g (f z) = z := by
    intro z
    induction z using Quot.ind with
    | _ x => change Quot.mk r1 (swapS3 (swapS3 x)) = Quot.mk r1 x
             rw [swapS3_invol]
  have hfg : ∀ z : LensSpace p qinv, f (g z) = z := by
    intro z
    induction z using Quot.ind with
    | _ x => change Quot.mk r2 (swapS3 (swapS3 x)) = Quot.mk r2 x
             rw [swapS3_invol]
  exact ⟨{ toFun := f, invFun := g, left_inv := hgf, right_inv := hfg,
           continuous_toFun := hf, continuous_invFun := hg }⟩

private lemma exists_inv_mod_lt {p q : ℕ} (hp : 0 < p) (hcop : p.Coprime q) :
    ∃ qinv : ℕ, (q * qinv) % p = 1 % p ∧ qinv < p := by
  refine ⟨((q : ZMod p)⁻¹).val, ?_, ?_⟩
  · have h := ZMod.mul_val_inv hcop.symm
    exact (ZMod.natCast_eq_natCast_iff' _ _ _).mp (by simpa using h)
  · have : NeZero p := ⟨by omega⟩
    exact ZMod.val_lt ((q : ZMod p)⁻¹)

private lemma coprime_inv_of_mod {p q qinv : ℕ} (hp : 3 ≤ p)
    (hmod : (q * qinv) % p = 1 % p) : p.Coprime qinv := by
  unfold Nat.Coprime
  let d := Nat.gcd p qinv
  have hdp : d ∣ p := Nat.gcd_dvd_left p qinv
  have hdq : d ∣ qinv := Nat.gcd_dvd_right p qinv
  have hdqprod : d ∣ q * qinv := dvd_mul_of_dvd_right hdq q
  have hdecomp : p * ((q * qinv) / p) + (q * qinv) % p = q * qinv :=
    Nat.div_add_mod (q * qinv) p
  have hdmod : d ∣ (q * qinv) % p := by
    have hsum : d ∣ p * ((q * qinv) / p) + (q * qinv) % p := by
      rw [hdecomp]
      exact hdqprod
    have hda : d ∣ p * ((q * qinv) / p) := dvd_mul_of_dvd_left hdp _
    exact (Nat.dvd_add_right hda).mp hsum
  have hd1 : d ∣ 1 % p := by
    rw [← hmod]
    exact hdmod
  have h1mod : 1 % p = 1 := Nat.mod_eq_of_lt (by omega)
  rw [h1mod] at hd1
  change d = 1
  exact Nat.dvd_one.mp hd1

/-- Self-inverse parameter case: surgeries to `L(p,q)` with `q * q ≡ 1 (mod p)`. -/
def H1 : Prop :=
  ∀ k : C(Circle, Sphere3),
    Function.Injective k →
    (∃ (tube : Tube) (g : Torus ≃ₜ Torus) (p q : ℕ),
      IsOpenEmbedding tube ∧
      (∀ t, tube (t, 0) = k t) ∧
      ChangesMeridian g ∧
      3 ≤ p ∧
      1 ≤ q ∧
      q < p ∧
      p.Coprime q ∧
      (q * q) % p = 1 % p ∧
      Nonempty (Quot (fillingRelation tube g) ≃ₜ LensSpace p q)) →
    IsBergeKnot k

/-- Canonical reciprocal parameter case: some inverse `qinv` satisfies `q < qinv`. -/
def H2 : Prop :=
  ∀ k : C(Circle, Sphere3),
    Function.Injective k →
    (∃ (tube : Tube) (g : Torus ≃ₜ Torus) (p q qinv : ℕ),
      IsOpenEmbedding tube ∧
      (∀ t, tube (t, 0) = k t) ∧
      ChangesMeridian g ∧
      3 ≤ p ∧
      1 ≤ q ∧
      q < p ∧
      p.Coprime q ∧
      (q * qinv) % p = 1 % p ∧
      q < qinv ∧
      qinv < p ∧
      Nonempty (Quot (fillingRelation tube g) ≃ₜ LensSpace p q)) →
    IsBergeKnot k

/-- `R1.H2` reduces to the self-inverse case and the canonical reciprocal case. -/
theorem main : H1 → H2 → OMA.R_wp_berge_conjecture_R1.H2 := by
  intro h1 h2 k hinj h
  obtain ⟨tube, g, p, q, htube, hcore, hmer, hp3, hq1, hqlt, hcop, hhomeo⟩ := h
  obtain ⟨qinv, hmod, hqinvlt⟩ := exists_inv_mod_lt (by omega) hcop
  have hqinv1 : 1 ≤ qinv := by
    by_contra hlt
    have hzero : qinv = 0 := by omega
    subst hzero
    rw [mul_zero, Nat.zero_mod] at hmod
    have h1mod : 1 % p = 1 := Nat.mod_eq_of_lt (by omega)
    rw [h1mod] at hmod
    omega
  have hcopinv : p.Coprime qinv := coprime_inv_of_mod hp3 hmod
  by_cases hle : q ≤ qinv
  · by_cases heq : q = qinv
    · have hmodself : (q * q) % p = 1 % p := by
        rw [← heq] at hmod
        exact hmod
      exact h1 k hinj ⟨tube, g, p, q, htube, hcore, hmer, hp3, hq1, hqlt,
        hcop, hmodself, hhomeo⟩
    · have hlt : q < qinv := lt_of_le_of_ne hle heq
      exact h2 k hinj ⟨tube, g, p, q, qinv, htube, hcore, hmer, hp3, hq1, hqlt,
        hcop, hmod, hlt, hqinvlt, hhomeo⟩
  · have hlt : qinv < q := by omega
    have hmod' : (qinv * q) % p = 1 % p := by
      rw [mul_comm]
      exact hmod
    have hhomeo' : Nonempty (Quot (fillingRelation tube g) ≃ₜ LensSpace p qinv) := by
      obtain ⟨e1⟩ := hhomeo
      obtain ⟨e2⟩ := lensSpace_inv_homeo p q qinv hmod
      exact ⟨e1.trans e2⟩
    exact h2 k hinj ⟨tube, g, p, qinv, q, htube, hcore, hmer, hp3, hqinv1,
      hqinvlt, hcopinv, hmod', hlt, hqlt, hhomeo'⟩

end OMA.R_wp_berge_conjecture_R1_H2_R2
