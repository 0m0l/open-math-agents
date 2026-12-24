import OMAStatements.S_mo_484201
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

open Complex Filter Polynomial Set Topology
open scoped BigOperators

namespace Mathoverflow484201

/-- Additive map `D : K → K` satisfying the Leibniz rule. -/
def IsFieldDeriv {K : Type*} [CommRing K] (D : K → K) : Prop :=
  (∀ x y : K, D (x + y) = D x + D y) ∧ ∀ x y : K, D (x * y) = D x * y + x * D y

/-- Liouville form `g = D v₀ + ∑ i, c i * (D (v i) / v i)`. -/
def HasLiouvilleForm {K : Type*} [Field K] (D : K → K) (g : K) : Prop :=
  ∃ (v₀ : K) (m : ℕ) (c v : Fin m → K), (∀ i, D (c i) = 0) ∧ (∀ i, v i ≠ 0) ∧
    g = D v₀ + ∑ i : Fin m, c i * (D (v i) / v i)

/-- Subfield `K ≤ Ω` closed under the derivation `D`. -/
def IsDiffSubfield {Ω : Type*} [Field Ω] (D : Ω → Ω) (K : Subfield Ω) : Prop :=
  ∀ x ∈ K, D x ∈ K

/-- Finite constant-preserving tower of algebraic, log, and exp steps. -/
inductive IsElemTower {Ω : Type*} [Field Ω] (D : Ω → Ω) : Subfield Ω → Subfield Ω → Prop
  | refl {K : Subfield Ω} (hK : IsDiffSubfield D K) : IsElemTower D K K
  | step_alg {K L : Subfield Ω} (hK : IsDiffSubfield D K) (θ : Ω)
      (hL : L = Subfield.closure ((K : Set Ω) ∪ {θ})) (hLD : IsDiffSubfield D L)
      (hconst : ∀ x ∈ L, D x = 0 → x ∈ K)
      (halg : ∃ P : K[X], P ≠ 0 ∧ eval₂ K.subtype θ P = 0) : IsElemTower D K L
  | step_log {K L : Subfield Ω} (hK : IsDiffSubfield D K) (θ u : Ω)
      (hL : L = Subfield.closure ((K : Set Ω) ∪ {θ})) (hconst : ∀ x ∈ L, D x = 0 → x ∈ K)
      (hu : u ∈ K) (hu0 : u ≠ 0) (hθ : D θ = D u / u) : IsElemTower D K L
  | step_exp {K L : Subfield Ω} (hK : IsDiffSubfield D K) (θ u : Ω)
      (hL : L = Subfield.closure ((K : Set Ω) ∪ {θ})) (hconst : ∀ x ∈ L, D x = 0 → x ∈ K)
      (hu : u ∈ K) (hθ0 : θ ≠ 0) (hθ : D θ / θ = D u) : IsElemTower D K L
  | trans {K M L : Subfield Ω} : IsElemTower D K M → IsElemTower D M L → IsElemTower D K L

section DerivBasics
variable {R : Type*} [CommRing R] {D : R → R}

private lemma IsFieldDeriv.map_zero (hD : IsFieldDeriv D) : D 0 = 0 := by
  simpa using (hD.1 0 0).symm
private lemma IsFieldDeriv.map_one (hD : IsFieldDeriv D) : D 1 = 0 := by
  simpa using (hD.2 1 1).symm
private lemma IsFieldDeriv.map_neg (hD : IsFieldDeriv D) (x : R) : D (-x) = -D x :=
  eq_neg_of_add_eq_zero_left <| by rw [← hD.1, neg_add_cancel, hD.map_zero]
private lemma IsFieldDeriv.map_sub (hD : IsFieldDeriv D) (x y : R) : D (x - y) = D x - D y := by
  simp only [sub_eq_add_neg, hD.1, hD.map_neg]
private lemma IsFieldDeriv.map_natCast (hD : IsFieldDeriv D) : ∀ n : ℕ, D (n : R) = 0
  | 0 => by simp [hD.map_zero]
  | n + 1 => by simp [hD.1, hD.map_natCast n, hD.map_one]
private lemma IsFieldDeriv.map_sum {ι : Type*} (hD : IsFieldDeriv D) (s : Finset ι) (f : ι → R) :
    D (∑ i ∈ s, f i) = ∑ i ∈ s, D (f i) :=
  s.cons_induction (by simp [hD.map_zero]) fun _ _ _ ih => by simp [hD.1, ih]
private lemma IsFieldDeriv.map_pow (hD : IsFieldDeriv D) (x : R) :
    ∀ n : ℕ, D (x ^ n) = (n : R) * x ^ (n - 1) * D x
  | 0 => by simp [hD.map_one]
  | 1 => by simp
  | n + 2 => by
    rw [pow_succ, hD.2, hD.map_pow x (n + 1)]; change _ = ((n + 2 : ℕ) : R) * x ^ (n + 1) * D x
    rw [Nat.add_sub_cancel, pow_succ x n]; push_cast; ring
private lemma IsFieldDeriv.map_const_mul (hD : IsFieldDeriv D) {c : R} (hc : D c = 0) (x : R) :
    D (c * x) = c * D x := by rw [hD.2, hc, zero_mul, zero_add]
private noncomputable def fracDeriv [IsDomain R] (D : R → R) (r : FractionRing R) :
    FractionRing R :=
  let p := (IsLocalization.mk'_surjective (nonZeroDivisors R) r).choose
  let ι := algebraMap R (FractionRing R)
  (ι (D p.1) * ι p.2.1 - ι p.1 * ι (D p.2.1)) / ι p.2.1 ^ 2
private lemma fracDeriv_div [IsDomain R] (hD : IsFieldDeriv D) (A B : R) (hB : B ≠ 0) :
    let ι := algebraMap R (FractionRing R)
    fracDeriv D (ι A / ι B) = (ι (D A) * ι B - ι A * ι (D B)) / ι B ^ 2 := by
  intro ι; have hinj := IsFractionRing.injective R (FractionRing R)
  have hne {x} (hx : x ≠ 0) : ι x ≠ 0 := fun h => hx (hinj (h.trans (map_zero ι).symm))
  let s := IsLocalization.mk'_surjective (nonZeroDivisors R) (ι A / ι B); let p := s.choose
  have h1 := hne (mem_nonZeroDivisors_iff_ne_zero.mp p.2.2); have h2 := hne hB
  have hp : ι p.1 * ι B = ι A * ι p.2.1 :=
    (div_eq_div_iff h1 h2).mp ((IsFractionRing.mk'_eq_div p.2).symm.trans s.choose_spec)
  have hDc : ι (D p.1) * ι B + ι p.1 * ι (D B) = ι (D A) * ι p.2.1 + ι A * ι (D p.2.1) := by
    have h := congrArg (fun x => ι (D x)) (hinj (by simpa only [ι, ← map_mul] using hp))
    rwa [hD.2, hD.2, map_add, map_add, map_mul, map_mul, map_mul, map_mul] at h
  exact (div_eq_div_iff (pow_ne_zero 2 h1) (pow_ne_zero 2 h2)).mpr <| by
    linear_combination ι B * ι p.2.1 * hDc - (ι (D B) * ι p.2.1 + ι B * ι (D p.2.1)) * hp
private lemma fracDeriv_of [IsDomain R] (hD : IsFieldDeriv D) (A : R) : fracDeriv D (algebraMap R
    (FractionRing R) A) = algebraMap R (FractionRing R) (D A) := by
  simpa [hD.map_one] using fracDeriv_div hD A 1 one_ne_zero
private lemma fracDeriv_isFieldDeriv [IsDomain R] (hD : IsFieldDeriv D) : IsFieldDeriv (fracDeriv D)
    := by
  have hne {x} (hx : x ≠ 0) : algebraMap R (FractionRing R) x ≠ 0 :=
    fun h => hx (IsFractionRing.injective R (FractionRing R) (h.trans (map_zero _).symm))
  refine ⟨fun x y => ?_, fun x y => ?_⟩ <;>
    obtain ⟨⟨a, b, hb⟩, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors R) x <;>
    obtain ⟨⟨c, d, hd⟩, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors R) y <;>
    rw [mem_nonZeroDivisors_iff_ne_zero] at hb hd <;>
    have h1 := hne hb <;> have h2 := hne hd <;> simp only [IsFractionRing.mk'_eq_div] <;>
    [rw [div_add_div _ _ h1 h2, ← map_mul, ← map_mul, ← map_add]; rw [div_mul_div_comm, ← map_mul]]
    <;> rw [← map_mul, fracDeriv_div hD _ _ (mul_ne_zero hb hd), fracDeriv_div hD a b hb,
      fracDeriv_div hD c d hd] <;> simp only [hD.1, hD.2, map_add, map_mul] <;> field_simp <;> ring

end DerivBasics

section FieldDerivBasics
variable {K : Type*} [Field K] {D : K → K}

private lemma IsFieldDeriv.map_inv (hD : IsFieldDeriv D) (x : K) : D x⁻¹ = -D x / x ^ 2 := by
  by_cases hx : x = 0; · simp [hx, hD.map_zero]
  rw [eq_div_iff (pow_ne_zero 2 hx)]
  linear_combination x * ((hD.2 x x⁻¹).symm.trans
    ((congrArg D (mul_inv_cancel₀ hx)).trans hD.map_one)) - D x * inv_mul_cancel₀ hx
private lemma IsFieldDeriv.map_div (hD : IsFieldDeriv D) (x y : K) : D (x / y) = (D x * y - x * D y)
    / y ^ 2 := by
  by_cases hy : y = 0
  · simp [hy, hD.map_zero]
  · rw [div_eq_mul_inv, hD.2, hD.map_inv]; field_simp; ring
private lemma IsFieldDeriv.logDeriv_mul (hD : IsFieldDeriv D) {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    D (x * y) / (x * y) = D x / x + D y / y := by rw [hD.2]; field_simp
private lemma IsFieldDeriv.logDeriv_inv (hD : IsFieldDeriv D) (x : K) : D x⁻¹ / x⁻¹ = -(D x / x)
    := by
  by_cases hx : x = 0 <;> [simp [hx]; (rw [hD.map_inv]; field_simp)]
private lemma IsFieldDeriv.map_inv_pow (hD : IsFieldDeriv D) {x : K} (hx : x ≠ 0) :
    ∀ n : ℕ, D (x ^ n)⁻¹ = -(n : K) * D x / x ^ (n + 1)
  | 0 => by simp [hD.map_one]
  | n + 1 => by rw [hD.map_inv, hD.map_pow, Nat.add_sub_cancel]; field_simp; ring
private lemma IsFieldDeriv.restrict {Ω : Type*} [Field Ω] {D : Ω → Ω} (hD : IsFieldDeriv D)
    {K : Subfield Ω} (hK : IsDiffSubfield D K) :
    IsFieldDeriv (fun x : K => (⟨D x.1, hK x.1 x.2⟩ : K)) :=
  ⟨fun x y => Subtype.ext (hD.1 x.1 y.1), fun x y => Subtype.ext (hD.2 x.1 y.1)⟩
private lemma hasLiouvilleForm_of_deriv (D : K → K) (v₀ : K) : HasLiouvilleForm D (D v₀) :=
  ⟨v₀, 0, Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, by simp⟩
private lemma hasLiouvilleForm_add (hD : IsFieldDeriv D) {g₁ g₂ : K} (h₁ : HasLiouvilleForm D g₁)
    (h₂ : HasLiouvilleForm D g₂) : HasLiouvilleForm D (g₁ + g₂) := by
  rcases h₁ with ⟨v₁, m₁, c₁, u₁, hc₁, hu₁, rfl⟩
  rcases h₂ with ⟨v₂, m₂, c₂, u₂, hc₂, hu₂, rfl⟩
  refine ⟨v₁ + v₂, m₁ + m₂, Fin.append c₁ c₂, Fin.append u₁ u₂,
    Fin.addCases (by simp [hc₁]) (by simp [hc₂]), Fin.addCases (by simp [hu₁]) (by simp [hu₂]), ?_⟩
  simp only [hD.1, Fin.sum_univ_add, Fin.append_left, Fin.append_right]; ring
private lemma isDiffSubfield_closure {Ω : Type*} [Field Ω] {D : Ω → Ω} (hD : IsFieldDeriv D) {s :
    Set Ω} (hs : ∀ y ∈ s, D y ∈ Subfield.closure s) : IsDiffSubfield D (Subfield.closure s) := by
  let L := Subfield.closure s
  let S : Subfield Ω :=
    { carrier := {y | y ∈ L ∧ D y ∈ L}
      mul_mem' := fun {a b} ha hb =>
        ⟨L.mul_mem ha.1 hb.1, hD.2 a b ▸ L.add_mem (L.mul_mem ha.2 hb.1) (L.mul_mem ha.1 hb.2)⟩
      one_mem' := ⟨L.one_mem, hD.map_one.symm ▸ L.zero_mem⟩
      add_mem' := fun {a b} ha hb => ⟨L.add_mem ha.1 hb.1, hD.1 a b ▸ L.add_mem ha.2 hb.2⟩
      zero_mem' := ⟨L.zero_mem, hD.map_zero.symm ▸ L.zero_mem⟩
      neg_mem' := fun {a} ha => ⟨L.neg_mem ha.1, (hD.map_neg a).symm ▸ L.neg_mem ha.2⟩
      inv_mem' := fun {a} ha =>
        ⟨L.inv_mem ha.1, (hD.map_inv a).symm ▸ L.div_mem (L.neg_mem ha.2) (L.pow_mem ha.1 2)⟩ }
  exact fun _ hx => (Subfield.closure_le.mpr (fun y h => ⟨Subfield.subset_closure h, hs y h⟩) :
    L ≤ S) hx |>.2

end FieldDerivBasics

section PolyDeriv
variable {K : Type*} [Field K]

private noncomputable def mapCoeffs (D : K → K) (_hD0 : D 0 = 0) (P : K[X]) : K[X] :=
  P.sum fun n a => Polynomial.monomial n (D a)
private lemma coeff_mapCoeffs {D : K → K} (hD : IsFieldDeriv D) (P : K[X]) (n : ℕ) : (mapCoeffs D
    hD.map_zero P).coeff n = D (P.coeff n) := by
  simp only [mapCoeffs, Polynomial.sum, finsetSum_coeff, coeff_monomial]
  by_cases hn : n ∈ P.support
  · rw [Finset.sum_eq_single n (fun _ _ hb => if_neg hb) (absurd hn), if_pos rfl]
  · rw [Finset.sum_eq_zero fun _ hb => if_neg (fun h : _ = n => hn (h ▸ hb)),
      notMem_support_iff.mp hn, hD.map_zero]
private lemma mapCoeffs_add {D : K → K} (hD : IsFieldDeriv D) (P Q : K[X]) : mapCoeffs D hD.map_zero
    (P + Q) = mapCoeffs D hD.map_zero P + mapCoeffs D hD.map_zero Q := by
  ext n; simp [coeff_mapCoeffs hD, hD.1]
private lemma mapCoeffs_C {D : K → K} (hD : IsFieldDeriv D) (a : K) : mapCoeffs D hD.map_zero (C a)
    = C (D a) := by
  ext; simp only [coeff_mapCoeffs hD, coeff_C]; split_ifs <;> [rfl; exact hD.map_zero]
private lemma mapCoeffs_mul {D : K → K} (hD : IsFieldDeriv D) (P Q : K[X]) : mapCoeffs D hD.map_zero
    (P * Q) = mapCoeffs D hD.map_zero P * Q + P * mapCoeffs D hD.map_zero Q := by
  ext; simp [coeff_mapCoeffs hD, coeff_mul, hD.map_sum, hD.2, Finset.sum_add_distrib]
private lemma natDegree_lt_of_coeffs {P : K[X]} {n : ℕ} (hn : 0 < n) (h : ∀ m, n ≤ m → P.coeff m =
    0) : P.natDegree < n :=
  Nat.lt_of_le_pred hn (natDegree_le_iff_coeff_eq_zero.mpr fun _ hm => h _ (Nat.le_of_pred_lt hm))
private noncomputable def polyDeriv (D : K → K) (hD : IsFieldDeriv D) (dx : K[X]) (P : K[X]) : K[X]
    :=
  mapCoeffs D hD.map_zero P + derivative P * dx
private lemma polyDeriv_isFieldDeriv {D : K → K} (hD : IsFieldDeriv D) (dx : K[X]) : IsFieldDeriv
    (polyDeriv D hD dx) :=
  ⟨fun _ _ => by simp only [polyDeriv, mapCoeffs_add hD, derivative_add]; ring,
   fun _ _ => by simp only [polyDeriv, mapCoeffs_mul hD, derivative_mul]; ring⟩
private lemma polyDeriv_C {D : K → K} (hD : IsFieldDeriv D) (dx : K[X]) (a : K) :
    polyDeriv D hD dx (C a) = C (D a) := by simp [polyDeriv, mapCoeffs_C hD]
private lemma polyDeriv_X {D : K → K} (hD : IsFieldDeriv D) (dx : K[X]) :
    polyDeriv D hD dx X = dx := by
  suffices mapCoeffs D hD.map_zero X = 0 by simp [polyDeriv, this]
  ext; rw [coeff_mapCoeffs hD, coeff_zero, coeff_X]; split_ifs <;> simp [hD.map_one, hD.map_zero]
private lemma eval₂_polyDeriv {L : Type*} [Field L] {DK : K → K} {DL : L → L} (hDK : IsFieldDeriv
    DK) (hDL : IsFieldDeriv DL) (ι : K →+* L) (hcomm : ∀ a : K, DL (ι a) = ι (DK a)) (θ : L) (P :
    K[X]) : DL (eval₂ ι θ P) = eval₂ ι θ (mapCoeffs DK hDK.map_zero P) + eval₂ ι θ (derivative P) *
    DL θ := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp only [eval₂_add, hDL.1, hp, hq, mapCoeffs_add hDK, derivative_add]; ring
  | monomial n a =>
    have hmc : mapCoeffs DK hDK.map_zero (monomial n a) = monomial n (DK a) := by
      ext m; simp only [coeff_mapCoeffs hDK, coeff_monomial]
      split_ifs <;> [rfl; exact hDK.map_zero]
    simp only [eval₂_monomial, hDL.2, hcomm, hDL.map_pow, derivative_monomial, hmc, map_mul,
      map_natCast]; ring

end PolyDeriv

section TranscendentalStep
variable {K : Type*} [Field K]

private noncomputable abbrev frMap : K[X] →+* FractionRing K[X] :=
  algebraMap K[X] (FractionRing K[X])
private lemma frMap_inj : Function.Injective (frMap (K := K)) :=
  IsFractionRing.injective K[X] (FractionRing K[X])
private lemma frMap_ne {P : K[X]} (hP : P ≠ 0) : frMap P ≠ 0 :=
  fun h => hP (frMap_inj (h.trans (map_zero _).symm))
private lemma frMap_ne_of_ndvd {P B : K[X]} (h : ¬ P ∣ B) : frMap B ≠ 0 :=
  frMap_ne fun h0 => h (h0 ▸ dvd_zero P)
private lemma fr_div_rep (r : FractionRing K[X]) : ∃ A B : K[X], B ≠ 0 ∧ r = frMap A / frMap B := by
  obtain ⟨⟨A, B⟩, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors K[X]) r
  exact ⟨A, B.1, mem_nonZeroDivisors_iff_ne_zero.mp B.2, by dsimp; rw [IsFractionRing.mk'_eq_div]⟩
private noncomputable def ratFuncDeriv (DK : K → K) (hDK : IsFieldDeriv DK) (dx : K[X]) (r :
    FractionRing K[X]) : FractionRing K[X] :=
  let pair := (IsLocalization.mk'_surjective (nonZeroDivisors K[X]) r).choose
  let Dp := polyDeriv DK hDK dx
  (algebraMap K[X] (FractionRing K[X]) (Dp pair.1) *
      algebraMap K[X] (FractionRing K[X]) pair.2.1 -
    algebraMap K[X] (FractionRing K[X]) pair.1 *
      algebraMap K[X] (FractionRing K[X]) (Dp pair.2.1)) /
    (algebraMap K[X] (FractionRing K[X]) pair.2.1) ^ 2
private lemma ratFuncDeriv_of_poly {DK : K → K} (hDK : IsFieldDeriv DK) (dx : K[X]) (P : K[X]) :
    ratFuncDeriv DK hDK dx (algebraMap K[X] (FractionRing K[X]) P) = algebraMap K[X] (FractionRing
    K[X]) (polyDeriv DK hDK dx P) :=
  fracDeriv_of (polyDeriv_isFieldDeriv hDK dx) P
private lemma ratFuncDeriv_div {DK : K → K} (hDK : IsFieldDeriv DK) (dx A B : K[X]) (hB : B ≠ 0) :
    ratFuncDeriv DK hDK dx (frMap A / frMap B) = (frMap (polyDeriv DK hDK dx A) * frMap B - frMap A
    * frMap (polyDeriv DK hDK dx B)) / frMap B ^ 2 :=
  fracDeriv_div (polyDeriv_isFieldDeriv hDK dx) A B hB
private lemma ratFuncDeriv_isFieldDeriv {DK : K → K} (hDK : IsFieldDeriv DK) (dx : K[X]) :
    IsFieldDeriv (ratFuncDeriv DK hDK dx) :=
  fracDeriv_isFieldDeriv (polyDeriv_isFieldDeriv hDK dx)
private def IsLocalAt (P : K[X]) (r : FractionRing K[X]) : Prop :=
  ∃ A B : K[X], ¬ (P ∣ B) ∧
    r = algebraMap K[X] (FractionRing K[X]) A / algebraMap K[X] (FractionRing K[X]) B
private lemma isLocalAt_add {P : K[X]} (hP : Irreducible P) {r₁ r₂ : FractionRing K[X]} (h₁ :
    IsLocalAt P r₁) (h₂ : IsLocalAt P r₂) : IsLocalAt P (r₁ + r₂) := by
  rcases h₁ with ⟨A₁, B₁, hB₁, rfl⟩; rcases h₂ with ⟨A₂, B₂, hB₂, rfl⟩
  exact ⟨A₁ * B₂ + B₁ * A₂, B₁ * B₂, fun h => (hP.prime.dvd_or_dvd h).elim hB₁ hB₂, by
    simp [div_add_div _ _ (frMap_ne_of_ndvd hB₁) (frMap_ne_of_ndvd hB₂)]⟩
private lemma isLocalAt_sub {P : K[X]} (hP : Irreducible P) {r₁ r₂ : FractionRing K[X]} (h₁ :
    IsLocalAt P r₁) (h₂ : IsLocalAt P r₂) : IsLocalAt P (r₁ - r₂) :=
  let ⟨A, B, hB, e⟩ := h₂; isLocalAt_add hP h₁ ⟨-A, B, hB, by simp [e, neg_div]⟩
private lemma isLocalAt_mul {P : K[X]} (hP : Irreducible P) {r₁ r₂ : FractionRing K[X]} (h₁ :
    IsLocalAt P r₁) (h₂ : IsLocalAt P r₂) : IsLocalAt P (r₁ * r₂) := by
  rcases h₁ with ⟨A₁, B₁, hB₁, rfl⟩; rcases h₂ with ⟨A₂, B₂, hB₂, rfl⟩
  exact ⟨A₁ * A₂, B₁ * B₂, fun h => (hP.prime.dvd_or_dvd h).elim hB₁ hB₂,
    by simp [div_mul_div_comm]⟩
private lemma isLocalAt_poly {P : K[X]} (hP : Irreducible P) (A : K[X]) : IsLocalAt P (algebraMap
    K[X] (FractionRing K[X]) A) :=
  ⟨A, 1, hP.not_isUnit ∘ isUnit_of_dvd_one, by simp⟩
private lemma isLocalAt_deriv {DK : K → K} (hDK : IsFieldDeriv DK) {dx P : K[X]} (hP : Irreducible
    P) {r : FractionRing K[X]} (hr : IsLocalAt P r) : IsLocalAt P (ratFuncDeriv DK hDK dx r) := by
  rcases hr with ⟨A, B, hB, rfl⟩
  exact ⟨polyDeriv DK hDK dx A * B - A * polyDeriv DK hDK dx B, B ^ 2, hB ∘ hP.prime.dvd_of_dvd_pow,
    by simp [ratFuncDeriv_div hDK dx A B fun h => hB (h ▸ dvd_zero P)]⟩
private lemma isLocalAt_sum {ι : Type*} {P : K[X]} (hP : Irreducible P) (s : Finset ι) (f : ι →
    FractionRing K[X]) (hf : ∀ i ∈ s, IsLocalAt P (f i)) : IsLocalAt P (∑ i ∈ s, f i) := by
  induction s using Finset.cons_induction with
  | empty => simpa using isLocalAt_poly hP 0
  | cons a s h ih =>
    rw [Finset.sum_cons h]; exact isLocalAt_add hP (hf a (s.mem_cons_self a))
      (ih fun _ m => hf _ (Finset.mem_cons_of_mem m))
private lemma factor_out_irred {P : K[X]} (hP : Irreducible P) {A : K[X]} (hA : A ≠ 0) : ∃ (k : ℕ)
    (A₀ : K[X]), A = P ^ k * A₀ ∧ ¬ P ∣ A₀ := by
  induction hn : A.natDegree using Nat.strong_induction_on generalizing A with
  | h n ih =>
    by_cases hd : P ∣ A
    · obtain ⟨Q, rfl⟩ := hd; have hQ := right_ne_zero_of_mul hA
      obtain ⟨k, A₀, rfl, hnd⟩ := ih Q.natDegree
        (by have := hP.natDegree_pos; rw [← hn, natDegree_mul hP.ne_zero hQ]; omega) hQ rfl
      exact ⟨k + 1, A₀, by rw [pow_succ', mul_assoc], hnd⟩
    · exact ⟨0, A, (one_mul A).symm, hd⟩
private lemma isLocalAt_of_pole_ode [CharZero K] {DK : K → K} (hDK : IsFieldDeriv DK) {dx P : K[X]}
    (hP : Irreducible P) (hnd : ¬ P ∣ polyDeriv DK hDK dx P) {U A : FractionRing K[X]}
    (hA : IsLocalAt P A) (hB : IsLocalAt P (frMap P * (ratFuncDeriv DK hDK dx U + A * U))) :
    IsLocalAt P U := by
  by_contra hn; have hD := ratFuncDeriv_isFieldDeriv hDK dx; have hιP := frMap_ne hP.ne_zero
  obtain ⟨N₀, D₀, hD₀, rfl⟩ := fr_div_rep U
  obtain ⟨a, M, rfl, hM⟩ := factor_out_irred hP fun h : N₀ = 0 =>
    hn (by simpa [h] using isLocalAt_poly hP 0)
  obtain ⟨b, N, rfl, hN⟩ := factor_out_irred hP hD₀
  have : a < b := not_le.mp fun h => hn ⟨P ^ (a - b) * M, N, hN, by
    rw [show P ^ a = P ^ (a - b) * P ^ b by rw [← pow_add, Nat.sub_add_cancel h]]
    simp only [map_mul, map_pow]; field_simp [frMap_ne_of_ndvd hN]⟩
  obtain ⟨j, rfl⟩ : ∃ j, b = a + (j + 1) := ⟨b - a - 1, by omega⟩
  set q := frMap M / frMap N; have hqL : IsLocalAt P q := ⟨M, N, hN, rfl⟩
  obtain ⟨R, S, hS, hRS⟩ := isLocalAt_sub hP (isLocalAt_mul hP (isLocalAt_poly hP (P ^ j)) hB)
    (isLocalAt_add hP (isLocalAt_deriv hDK hP hqL) (isLocalAt_mul hP hA hqL))
  have heq : frMap (C (-((j + 1 : ℕ) : K)) * polyDeriv DK hDK dx P) * q =
      frMap P * (frMap R / frMap S) := by
    rw [← hRS, map_pow, show frMap (P ^ a * M) / frMap (P ^ (a + (j + 1)) * N) =
        (frMap P ^ (j + 1))⁻¹ * q by
      simp only [map_mul, map_pow, pow_add, q]; field_simp [frMap_ne_of_ndvd hN], hD.2,
      hD.map_inv_pow hιP, ratFuncDeriv_of_poly]; field_simp
    simp only [map_mul, map_neg, map_natCast]; ring
  rw [← mul_div_assoc, ← mul_div_assoc, div_eq_div_iff (frMap_ne_of_ndvd hN) (frMap_ne_of_ndvd hS),
    ← map_mul, ← map_mul, ← map_mul, ← map_mul] at heq
  have hk : -((j + 1 : ℕ) : K) ≠ 0 := neg_ne_zero.mpr (Nat.cast_ne_zero.mpr j.succ_ne_zero)
  exact (((hP.prime.dvd_or_dvd ⟨R * N, by linear_combination frMap_inj heq⟩).resolve_right hS
    |> hP.prime.dvd_or_dvd).resolve_right hM |> hP.prime.dvd_or_dvd).elim
    (fun c => hP.not_isUnit (isUnit_of_dvd_unit c (isUnit_C.mpr hk.isUnit))) hnd
private lemma isLocalAt_of_linear_ode [CharZero K] {DK : K → K} (hDK : IsFieldDeriv DK) {dx P :
    K[X]} (hP : Irreducible P) (hndvd : ¬ (P ∣ polyDeriv DK hDK dx P)) {U A B : FractionRing K[X]}
    (hA : IsLocalAt P A) (hB : IsLocalAt P B) (hode : ratFuncDeriv DK hDK dx U + A * U = B) :
    IsLocalAt P U :=
  isLocalAt_of_pole_ode hDK hP hndvd hA (hode.symm ▸ isLocalAt_mul hP (isLocalAt_poly hP P) hB)
private lemma exists_monic_irred_mul {D : K[X]} (h : 0 < D.natDegree) : ∃ P Q : K[X], P.Monic ∧
    Irreducible P ∧ D = P * Q := by
  obtain ⟨R, hi, Q, rfl⟩ := exists_irreducible_of_natDegree_pos h
  have hc := leadingCoeff_ne_zero.mpr hi.ne_zero
  exact ⟨C R.leadingCoeff⁻¹ * R, C R.leadingCoeff * Q,
    by rw [Monic, leadingCoeff_mul, leadingCoeff_C, inv_mul_cancel₀ hc],
    Associated.irreducible ⟨Units.map C.toMonoidHom (.mk0 _ (inv_ne_zero hc)), by simp [mul_comm]⟩
      hi, by rw [mul_mul_mul_comm, ← C_mul, inv_mul_cancel₀ hc, C_1, one_mul]⟩
private lemma poly_of_forall_isLocalAt {r : FractionRing K[X]} (hr : ∀ P : K[X], P.Monic →
    Irreducible P → IsLocalAt P r) : ∃ Q : K[X], r = algebraMap K[X] (FractionRing K[X]) Q := by
  obtain ⟨A, D, hD0, rfl⟩ := fr_div_rep r
  induction hn : D.natDegree using Nat.strong_induction_on generalizing A D with | h n ih => ?_
  rcases Nat.eq_zero_or_pos D.natDegree with h0 | hpos
  · obtain ⟨a, rfl⟩ := natDegree_eq_zero.mp h0
    exact ⟨C a⁻¹ * A, by rw [map_mul, div_eq_iff (frMap_ne hD0), mul_right_comm, ← map_mul, ← C_mul,
      inv_mul_cancel₀ (C_ne_zero.mp hD0), C_1, map_one, one_mul]⟩
  · obtain ⟨P, D₁, hPm, hPi, rfl⟩ := exists_monic_irred_mul hpos
    obtain ⟨A₁, B₁, hB₁, heq⟩ := hr P hPm hPi
    rw [div_eq_div_iff (frMap_ne hD0) (frMap_ne_of_ndvd hB₁), ← map_mul, ← map_mul] at heq
    obtain ⟨A₂, rfl⟩ : P ∣ A :=
      (hPi.prime.dvd_or_dvd ⟨A₁ * D₁, by linear_combination frMap_inj heq⟩).resolve_right hB₁
    have hD₁ := right_ne_zero_of_mul hD0
    have hc : frMap (P * A₂) / frMap (P * D₁) = frMap A₂ / frMap D₁ := by
      simp [mul_div_mul_left _ _ (frMap_ne hPi.ne_zero)]
    exact hc ▸ ih D₁.natDegree (by have := hPi.natDegree_pos; rw [← hn,
      natDegree_mul hPi.ne_zero hD₁]; omega) A₂ D₁ hD₁ (fun R hm hi => hc ▸ hr R hm hi) rfl
private lemma laurent_of_forall_ne_X_isLocalAt {r : FractionRing K[X]} (hr : ∀ P : K[X], P.Monic →
    Irreducible P → P ≠ X → IsLocalAt P r) : ∃ (Q : K[X]) (N : ℕ), r = frMap Q / frMap X ^ N := by
  classical
  obtain ⟨A, B, hB0, rfl⟩ := fr_div_rep r
  obtain ⟨N, D, rfl, hXD⟩ := factor_out_irred irreducible_X hB0
  obtain ⟨Q, hQ⟩ := poly_of_forall_isLocalAt (r := frMap A / frMap D) fun P hm hi =>
    if hPX : P = X then ⟨A, D, hPX ▸ hXD, rfl⟩ else
      let ⟨A₁, B₁, hB₁, e⟩ := hr P hm hi hPX; ⟨X ^ N * A₁, B₁, hB₁, by
        rw [map_mul, map_pow, ← div_div, div_right_comm,
          div_eq_iff (pow_ne_zero N (frMap_ne (K := K) X_ne_zero))] at e
        rw [e, map_mul, map_pow]; ring⟩
  exact ⟨Q, N, by rw [map_mul, map_pow, ← div_div, div_right_comm, hQ]⟩
private lemma ndvd_of_monic_irred_ne {P Q : K[X]} (hPm : P.Monic) (hPi : Irreducible P) (hQm :
    Q.Monic) (hQi : Irreducible Q) (hne : Q ≠ P) : ¬ P ∣ Q :=
  fun h => hne (eq_of_monic_of_associated hPm hQm (hPi.associated_of_dvd hQi h)).symm
private lemma eq_zero_of_isLocalAt_div {P Q : K[X]} (hPi : Irreducible P) (hnd : ¬ P ∣ Q) {c : K} (h
    : IsLocalAt P (frMap (C c * Q) / frMap P)) : c = 0 := by
  by_contra hc; obtain ⟨A, B, hB, heq⟩ := h
  rw [div_eq_div_iff (frMap_ne hPi.ne_zero) (frMap_ne_of_ndvd hB), ← map_mul, ← map_mul] at heq
  exact ((hPi.prime.dvd_or_dvd ⟨A, by linear_combination frMap_inj heq⟩).resolve_right hB
    |> hPi.prime.dvd_or_dvd).elim
    (fun h => hPi.not_isUnit (isUnit_of_dvd_unit h (isUnit_C.mpr (Ne.isUnit hc)))) hnd
private lemma liouville_ratFunc_decomp [CharZero K] [DecidableEq K[X]] {DK : K → K}
    (hDK : IsFieldDeriv DK) {dx : K[X]}
    (hconst : ∀ r, ratFuncDeriv DK hDK dx r = 0 → ∃ c, r = frMap (C c)) {g : FractionRing K[X]}
    (hg : HasLiouvilleForm (ratFuncDeriv DK hDK dx) g) :
    let ld (P : K[X]) := frMap (polyDeriv DK hDK dx P) / frMap P
    ∃ (v₀ : FractionRing K[X]) (m : ℕ) (c u : Fin m → K) (S : Finset K[X]) (γ : K[X] → K),
      (∀ i, DK (c i) = 0) ∧ (∀ i, u i ≠ 0) ∧ (∀ P ∈ S, P.Monic ∧ Irreducible P ∧ DK (γ P) = 0) ∧
      g = ratFuncDeriv DK hDK dx v₀ + frMap (C (∑ i, c i * (DK (u i) / u i))) +
        ∑ P ∈ S, frMap (C (γ P)) * ld P ∧
      (∀ P, P.Monic → Irreducible P → IsLocalAt P (frMap (C (∑ i, c i * (DK (u i) / u i))) +
        ∑ R ∈ S.erase P, frMap (C (γ R)) * ld R)) ∧
      ∀ P, P.Monic → Irreducible P → ¬ P ∣ polyDeriv DK hDK dx P → IsLocalAt P g →
        IsLocalAt P v₀ ∧ (P ∈ S → γ P = 0) := by
  intro ld; let D := ratFuncDeriv DK hDK dx; have hD := ratFuncDeriv_isFieldDeriv hDK dx
  open Finset in
  have hpoly (A : K[X]) (hA : A ≠ 0) : ∃ (T : Finset K[X]) (e : K[X] → ℕ),
      (∀ P ∈ T, P.Monic ∧ Irreducible P) ∧ (∀ P ∉ T, e P = 0) ∧
      D (frMap A) / frMap A = frMap (C (DK A.leadingCoeff / A.leadingCoeff)) +
        ∑ P ∈ T, (e P : FractionRing K[X]) * ld P := by
    induction hn : A.natDegree using Nat.strong_induction_on generalizing A with | h n ih => ?_
    rcases Nat.eq_zero_or_pos A.natDegree with h0 | hpos
    · obtain ⟨a, rfl⟩ := natDegree_eq_zero.mp h0
      exact ⟨∅, 0, by simp, by simp, by simp [D, ratFuncDeriv_of_poly, polyDeriv_C,
        div_eq_iff (frMap_ne hA), ← map_mul, div_mul_cancel₀ _ (C_ne_zero.mp hA)]⟩
    · obtain ⟨P, Q, hPm, hPi, rfl⟩ := exists_monic_irred_mul hpos
      have hQ := right_ne_zero_of_mul hA
      obtain ⟨T, e, hT, he0, hQe⟩ := ih Q.natDegree
        (by have := hPi.natDegree_pos; rw [← hn, natDegree_mul hPi.ne_zero hQ]; omega) Q hQ rfl
      refine ⟨insert P T, fun R => e R + if R = P then 1 else 0,
        fun R hR => (Finset.mem_insert.mp hR).elim (· ▸ ⟨hPm, hPi⟩) (hT R),
        fun R hR => by simp_all [Finset.mem_insert], ?_⟩
      rw [map_mul, hD.logDeriv_mul (frMap_ne hPi.ne_zero) (frMap_ne hQ), hQe, leadingCoeff_mul,
        hPm.leadingCoeff, one_mul, show D (frMap P) / frMap P = ld P by
          dsimp only [D, ld]; rw [ratFuncDeriv_of_poly]]
      simp only [Nat.cast_add, add_mul, sum_add_distrib, apply_ite Nat.cast, Nat.cast_one,
        Nat.cast_zero, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_insert_self, ↓reduceIte]
      rw [← sum_subset (Finset.subset_insert P T) fun R _ h => by simp [he0 R h]]; ring
  rcases hg with ⟨v₀, m, cL, v, hcL, hv, hgeq⟩
  choose c hc using fun i => hconst (cL i) (hcL i)
  have hc0 (i) : DK (c i) = 0 := C_eq_zero.mp <| frMap_inj <| by
    simpa [hc i, ratFuncDeriv_of_poly, polyDeriv_C] using hcL i
  have hrat (r) (hr : r ≠ 0) : ∃ (u : K) (T : Finset K[X]) (e : K[X] → K), u ≠ 0 ∧
      (∀ P ∈ T, P.Monic ∧ Irreducible P) ∧ (∀ P ∉ T, e P = 0) ∧ (∀ P, DK (e P) = 0) ∧
      D r / r = frMap (C (DK u / u)) + ∑ P ∈ T, frMap (C (e P)) * ld P := by
    obtain ⟨A, B, hB, rfl⟩ := fr_div_rep r; have hA : A ≠ 0 := fun h => hr (by simp [h])
    obtain ⟨TA, eA, hTA, hA0, hAe⟩ := hpoly A hA; obtain ⟨TB, eB, hTB, hB0, hBe⟩ := hpoly B hB
    have hAl := leadingCoeff_ne_zero.mpr hA; have hBl := leadingCoeff_ne_zero.mpr hB
    refine ⟨A.leadingCoeff * B.leadingCoeff⁻¹, TA ∪ TB, fun P => eA P - eB P,
      mul_ne_zero hAl (inv_ne_zero hBl),
      fun P h => (Finset.mem_union.mp h).elim (hTA P) (hTB P),
      fun P h => by simp [Finset.notMem_union.mp h, hA0, hB0],
      fun _ => by simp [hDK.map_sub, hDK.map_natCast], ?_⟩
    rw [div_eq_mul_inv (frMap A), hD.logDeriv_mul (frMap_ne hA) (inv_ne_zero (frMap_ne hB)),
      hD.logDeriv_inv, hAe, hBe, hDK.logDeriv_mul hAl (inv_ne_zero hBl), hDK.logDeriv_inv,
      sum_subset (s₂ := TA ∪ TB) Finset.subset_union_left fun P _ h => by simp [hA0 P h],
      sum_subset (s₂ := TA ∪ TB) Finset.subset_union_right fun P _ h => by simp [hB0 P h]]
    simp only [map_add, map_neg, map_sub, map_natCast, sub_mul, sum_sub_distrib]; ring
  choose u T e hu hT he0 heD heq using fun i => hrat (v i) (hv i)
  let S := Finset.univ.biUnion T; let γ (P) := ∑ i, c i * e i P
  have hS (P) (hP : P ∈ S) : P.Monic ∧ Irreducible P ∧ DK (γ P) = 0 := by
    obtain ⟨i, -, hi⟩ := mem_biUnion.mp hP
    exact ⟨(hT i P hi).1, (hT i P hi).2, (hDK.map_sum _ _).trans <|
      sum_eq_zero fun j _ => by simp [hDK.2, hc0 j, heD j P]⟩
  have hge : g = D v₀ + frMap (C (∑ i, c i * (DK (u i) / u i))) +
      ∑ P ∈ S, frMap (C (γ P)) * ld P := by
    have hsub (i) := sum_subset (subset_biUnion_of_mem T (Finset.mem_univ i))
      fun P _ h => by simp [he0 i P h] (f := fun P => frMap (C (e i P)) * ld P)
    simp only [hgeq, hc, show ∀ i, ratFuncDeriv DK hDK dx (v i) = D (v i) from fun _ => rfl, heq,
      hsub, mul_add, sum_add_distrib, map_sum, map_mul, mul_sum, ← mul_assoc, ← add_assoc]
    congr 1; rw [sum_comm]
    exact sum_congr rfl fun _ _ => by simp only [γ, map_sum, map_mul, sum_mul]
  let g₀ := ∑ i, c i * (DK (u i) / u i)
  have her (P) (hPm : P.Monic) (hPi : Irreducible P) :
      IsLocalAt P (frMap (C g₀) + ∑ R ∈ S.erase P, frMap (C (γ R)) * ld R) :=
    isLocalAt_add hPi (isLocalAt_poly hPi _) (isLocalAt_sum hPi _ _ fun R hR =>
      let ⟨hm, hi, _⟩ := hS R (mem_of_mem_erase hR)
      ⟨C (γ R) * polyDeriv DK hDK dx R, R, ndvd_of_monic_irred_ne hPm hPi hm hi
        (ne_of_mem_erase hR), by simp [ld, mul_div_assoc]⟩)
  refine ⟨v₀, m, c, u, S, γ, hc0, hu, hS, hge, her, fun P hPm hPi hnd hgl => ?_⟩
  have hv₀ := isLocalAt_of_pole_ode hDK hPi hnd (by simpa using isLocalAt_poly hPi 0) <| by
    have hPs : IsLocalAt P (frMap P * (frMap (C g₀) + ∑ R ∈ S, frMap (C (γ R)) * ld R)) :=
      if hP : P ∈ S then by
        rw [← add_sum_erase S _ hP, add_left_comm, mul_add, show frMap P * (_ * ld P) =
          frMap (C (γ P) * polyDeriv DK hDK dx P) by
            rw [map_mul, mul_left_comm, mul_div_cancel₀ _ (frMap_ne hPi.ne_zero)]]
        exact isLocalAt_add hPi (isLocalAt_poly hPi _)
          (isLocalAt_mul hPi (isLocalAt_poly hPi P) (her P hPm hPi))
      else by simpa [erase_eq_of_notMem hP] using
        isLocalAt_mul hPi (isLocalAt_poly hPi P) (her P hPm hPi)
    convert isLocalAt_sub hPi (isLocalAt_mul hPi (isLocalAt_poly hPi P) hgl) hPs using 1
    rw [zero_mul, add_zero]; linear_combination -frMap P * hge
  refine ⟨hv₀, fun hP => eq_zero_of_isLocalAt_div hPi hnd ?_⟩
  convert isLocalAt_sub hPi (isLocalAt_sub hPi hgl (isLocalAt_deriv hDK hPi hv₀)) (her P hPm hPi)
    using 1
  rw [← add_sum_erase S _ hP] at hge; rw [map_mul, mul_div_assoc]; linear_combination -hge
private lemma natDegree_log_polyDeriv_lt {DK : K → K} (hDK : IsFieldDeriv DK) (d : K) {P : K[X]}
    (hPm : P.Monic) (hpos : 0 < P.natDegree) : (polyDeriv DK hDK (C d) P).natDegree < P.natDegree :=
  (natDegree_add_le _ _).trans_lt <| max_lt (natDegree_lt_of_coeffs hpos fun m hm =>
    (coeff_mapCoeffs hDK P m).trans <| (eq_or_lt_of_le hm).elim
      (fun e => by rw [← e, hPm.coeff_natDegree, hDK.map_one])
      fun h => by rw [coeff_eq_zero_of_natDegree_lt h, hDK.map_zero]) <|
    (natDegree_mul_C_le _ d).trans_lt (natDegree_derivative_lt hpos.ne')
private lemma log_step_not_dvd_polyDeriv {DK : K → K} (hDK : IsFieldDeriv DK) (d : K)
    (hconst : ∀ r : FractionRing K[X], ratFuncDeriv DK hDK (C d) r = 0 →
      ∃ c : K, r = algebraMap K[X] (FractionRing K[X]) (C c))
    {P : K[X]} (hPmon : P.Monic) (hPirr : Irreducible P) :
    ¬ (P ∣ polyDeriv DK hDK (C d) P) := fun hd =>
  let ⟨_, hc⟩ := hconst (frMap P) (by simp [ratFuncDeriv_of_poly, Classical.byContradiction fun h =>
    (natDegree_log_polyDeriv_lt hDK d hPmon hPirr.natDegree_pos).not_ge (natDegree_le_of_dvd hd h)])
  hPirr.natDegree_pos.ne' (by rw [frMap_inj hc, natDegree_C])
private lemma log_trans_poly_liouville [CharZero K] {DK : K → K} (hDK : IsFieldDeriv DK) (d : K)
    (hconst : ∀ r : FractionRing K[X], ratFuncDeriv DK hDK (C d) r = 0 → ∃ c : K, r = algebraMap
    K[X] (FractionRing K[X]) (C c)) {G : K[X]} (hG : HasLiouvilleForm (ratFuncDeriv DK hDK (C d))
    (algebraMap K[X] (FractionRing K[X]) G)) : ∃ (Q : K[X]) (m : ℕ) (c u : Fin m → K), (∀ i, DK (c
    i) = 0) ∧ (∀ i, u i ≠ 0) ∧ G = polyDeriv DK hDK (C d) Q + C (∑ i : Fin m, c i * (DK (u i) / u
    i)) := by
  classical
  obtain ⟨v₀, m, c, u, S, γ, hc, hu, hS, hge, -, hloc⟩ := liouville_ratFunc_decomp hDK hconst hG
  have hl (P) (hm : P.Monic) (hi : Irreducible P) :=
    hloc P hm hi (log_step_not_dvd_polyDeriv hDK d hconst hm hi) (isLocalAt_poly hi G)
  obtain ⟨Q, rfl⟩ := poly_of_forall_isLocalAt fun P hm hi => (hl P hm hi).1
  rw [Finset.sum_eq_zero (s := S) fun P hP => by simp [(hl P (hS P hP).1 (hS P hP).2.1).2 hP],
    add_zero, ratFuncDeriv_of_poly, ← map_add] at hge
  exact ⟨Q, m, c, u, hc, hu, frMap_inj hge⟩
private lemma log_trans_linear_pole_relations [CharZero K] {DK : K → K} (hDK : IsFieldDeriv DK) (d b
    : K) (hconst : ∀ r : FractionRing K[X], ratFuncDeriv DK hDK (C d) r = 0 → ∃ c : K, r =
    algebraMap K[X] (FractionRing K[X]) (C c)) {M : ℕ} (hM : 1 ≤ M) (a : ℕ → K) {greg : FractionRing
    K[X]} (hgreg : IsLocalAt (X + C b) greg) (hg : HasLiouvilleForm (ratFuncDeriv DK hDK (C d)) ((∑
    j ∈ Finset.Icc 1 M, algebraMap K[X] (FractionRing K[X]) (C (a j)) / (algebraMap K[X]
    (FractionRing K[X]) (X + C b)) ^ j) + greg)) : ∃ (γ : K) (u : ℕ → K), DK γ = 0 ∧ u 0 = 0 ∧ u M =
    0 ∧ a 1 = DK (u 1) + γ * (d + DK b) ∧ ∀ j ∈ Finset.Icc 1 (M - 1), a (j + 1) = DK (u (j + 1)) -
    (j : K) * (d + DK b) * u j := by
  classical
  open Finset in
  have hD := ratFuncDeriv_isFieldDeriv hDK (C d); let P : K[X] := X + C b
  have hPm := monic_X_add_C b
  have hPi : Irreducible P := irreducible_of_degree_eq_one (degree_X_add_C b)
  have hnd := log_step_not_dvd_polyDeriv hDK d hconst hPm hPi; have hιP := frMap_ne hPi.ne_zero
  have hDP : polyDeriv DK hDK (C d) P = C (d + DK b) := by
    simp [P, (polyDeriv_isFieldDeriv hDK (C d)).1, polyDeriv_X, polyDeriv_C, C_add]
  have hπ0 : d + DK b ≠ 0 := fun h => hnd (by rw [hDP, h, C_0]; exact dvd_zero P)
  induction M, hM using Nat.le_induction generalizing a with
  | base =>
    simp only [Finset.Icc_self, sum_singleton, pow_one, Nat.sub_self,
      Finset.Icc_eq_empty_of_lt one_pos] at hg ⊢
    obtain ⟨v₀, _, c, uL, S, γf, -, -, hS, hge, her, -⟩ := liouville_ratFunc_decomp hDK hconst hg
    let γ := if P ∈ S then γf P else 0; let r₀ := frMap (C (∑ i, c i * (DK (uL i) / uL i))) +
      ∑ R ∈ S.erase P, frMap (C (γf R)) * (frMap (polyDeriv DK hDK (C d) R) / frMap R)
    have hreg : IsLocalAt P (greg - r₀) := isLocalAt_sub hPi hgreg (her P hPm hPi)
    have hDv : ratFuncDeriv DK hDK (C d) v₀ =
        frMap (C (a 1 - γ * (d + DK b))) / frMap P + (greg - r₀) := by
      change frMap (C (a 1)) / frMap P + greg = _ at hge; dsimp only [r₀] at hge ⊢
      rw [C_sub, map_sub, sub_div]
      by_cases hPS : P ∈ S
      · rw [← add_sum_erase S _ hPS, hDP, ← mul_div_assoc, ← map_mul, ← C_mul] at hge
        simp only [γ, if_pos hPS]; linear_combination -hge
      · simp only [erase_eq_of_notMem hPS, γ, if_neg hPS, zero_mul, map_zero, zero_div]
        linear_combination -hge
    have hv := isLocalAt_of_pole_ode hDK hPi hnd (by simpa using isLocalAt_poly hPi 0) <| by
      rw [zero_mul, add_zero, hDv, mul_add, mul_div_cancel₀ _ hιP]
      exact isLocalAt_add hPi (isLocalAt_poly hPi _) (isLocalAt_mul hPi (isLocalAt_poly hPi P) hreg)
    refine ⟨γ, 0, by dsimp [γ]; split_ifs with h <;> [exact (hS P h).2.2; exact hDK.map_zero],
      rfl, rfl, ?_, by simp⟩
    change a 1 = DK 0 + _; rw [hDK.map_zero, zero_add, ← sub_eq_zero]
    exact eq_zero_of_isLocalAt_div hPi (hPi.not_isUnit ∘ isUnit_of_dvd_one) (Q := 1)
      ((show frMap (C (a 1 - γ * (d + DK b)) * 1) / frMap P =
        ratFuncDeriv DK hDK (C d) v₀ - (greg - r₀) by rw [mul_one]; linear_combination -hDv) ▸
          isLocalAt_sub hPi (isLocalAt_deriv hDK hPi hv) hreg)
  | succ k hk ih =>
    have hk0 : (k : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    let w := -a (k + 1) / (k * (d + DK b)); let a' (j) := if j = k then a k - DK w else a j
    obtain ⟨γ, u', hγ0, hu'0, hu'k, ha'1, ha'j⟩ := ih a' <| by
      convert hasLiouvilleForm_add hD hg
        (hasLiouvilleForm_of_deriv _ (-(frMap (C w) / frMap P ^ k))) using 1
      change (∑ j ∈ Finset.Icc 1 k, frMap (C (a' j)) / frMap P ^ j) + greg =
        (∑ j ∈ Finset.Icc 1 (k + 1), frMap (C (a j)) / frMap P ^ j) + greg + _
      rw [show Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) by ext; simp; omega,
        sum_insert (by simp), hD.map_neg, div_eq_mul_inv (frMap (C w)), hD.2,
        hD.map_inv_pow hιP, ratFuncDeriv_of_poly, ratFuncDeriv_of_poly, polyDeriv_C, hDP]
      simp only [show ∀ j, frMap (C (a' j)) / frMap P ^ j = frMap (C (a j)) / frMap P ^ j -
        if j = k then frMap (C (DK w)) / frMap P ^ k else 0 from fun j => by
          dsimp [a']; split_ifs with h <;> simp [h, sub_div], sum_sub_distrib, sum_ite_eq',
        Finset.mem_Icc, hk, le_rfl, and_self, ↓reduceIte,
        show a (k + 1) = -(w * (k * (d + DK b))) by dsimp [w]; field_simp, map_neg, map_mul,
        map_natCast, div_eq_mul_inv]; ring
    refine ⟨γ, fun j => if j = k then w else if j < k then u' j else 0, hγ0,
      by simp [show 0 ≠ k by omega, show 0 < k from hk, hu'0], by simp, ?_, fun j hj => ?_⟩
    · rcases eq_or_lt_of_le hk with rfl | h
      · simp only [a', ↓reduceIte, hu'k, hDK.map_zero, zero_add] at ha'1 ⊢; linear_combination ha'1
      · simpa [a', h.ne, h] using ha'1
    · obtain ⟨hj1, hjk⟩ := Finset.mem_Icc.mp hj
      rcases eq_or_lt_of_le (show j ≤ k by omega) with rfl | h
      · simp only [Nat.succ_ne_self, not_lt_of_ge j.le_succ, ↓reduceIte, hDK.map_zero, zero_sub, w]
        field_simp
      · have hj' := ha'j j (Finset.mem_Icc.mpr ⟨hj1, by omega⟩)
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt h) with rfl | h2
        · simp only [a', ↓reduceIte, if_neg h.ne, if_pos h, hu'k, hDK.map_zero] at hj' ⊢
          linear_combination hj'
        · simpa [a', h2.ne, h2, h.ne, h] using hj'
private lemma coeff_exp_laurent_num {DK : K → K} (hDK : IsFieldDeriv DK) (du : K) (Q : K[X]) (M k :
    ℕ) : (polyDeriv DK hDK (C du * X) Q - C ((M : K) * du) * Q).coeff k = DK (Q.coeff k) + (((k : ℤ)
    - (M : ℤ) : ℤ) : K) * du * Q.coeff k := by
  rw [coeff_sub, polyDeriv, coeff_add, coeff_mapCoeffs hDK, coeff_C_mul,
    show derivative Q * (C du * X) = C du * (derivative Q * X) by ring, coeff_C_mul]
  cases k <;> simp [coeff_derivative, sub_mul] <;> ring
private lemma natDegree_exp_num_lt {DK : K → K} (hDK : IsFieldDeriv DK) (du : K) {P : K[X]} (hPm :
    P.Monic) (hpos : 0 < P.natDegree) : (polyDeriv DK hDK (C du * X) P - C ((P.natDegree : K) * du)
    * P).natDegree < P.natDegree :=
  natDegree_lt_of_coeffs hpos fun k hk => by
    rw [coeff_exp_laurent_num]
    rcases eq_or_lt_of_le hk with rfl | hgt
    · simp [show P.coeff P.natDegree = 1 from hPm.leadingCoeff, hDK.map_one]
    · simp [coeff_eq_zero_of_natDegree_lt hgt, hDK.map_zero]
private lemma exp_laurent_deriv_poly {DK : K → K} (hDK : IsFieldDeriv DK) (du : K) (Q : K[X]) (M :
    ℕ) : ratFuncDeriv DK hDK (C du * X) (algebraMap K[X] (FractionRing K[X]) Q / (algebraMap K[X]
    (FractionRing K[X]) X) ^ M) = algebraMap K[X] (FractionRing K[X]) (polyDeriv DK hDK (C du * X) Q
    - C ((M : K) * du) * Q) / (algebraMap K[X] (FractionRing K[X]) X) ^ M := by
  have hX := frMap_ne (K := K) X_ne_zero; have hD := ratFuncDeriv_isFieldDeriv hDK (C du * X)
  change ratFuncDeriv DK hDK (C du * X) (frMap Q / frMap X ^ M) = _
  rw [div_eq_mul_inv, hD.2, hD.map_inv_pow hX, ratFuncDeriv_of_poly, ratFuncDeriv_of_poly,
    polyDeriv_X, pow_succ]; field_simp; simp only [map_sub, map_mul, map_natCast]; ring
private lemma exp_step_not_dvd_polyDeriv [CharZero K] {DK : K → K} (hDK : IsFieldDeriv DK) (du : K)
    (hconst : ∀ r, ratFuncDeriv DK hDK (C du * X) r = 0 → ∃ c, r = frMap (C c))
    {P : K[X]} (hPm : P.Monic) (hPi : Irreducible P) (hPX : P ≠ X) :
    ¬ P ∣ polyDeriv DK hDK (C du * X) P := fun ⟨Q, hQ⟩ => by
  set n := P.natDegree
  obtain ⟨c, hc⟩ := hconst (frMap P / frMap X ^ n) <| by
    rw [exp_laurent_deriv_poly, Classical.byContradiction fun h =>
      (natDegree_exp_num_lt hDK du hPm hPi.natDegree_pos).not_ge
        (natDegree_le_of_dvd ⟨Q - C ((n : K) * du), by rw [hQ]; ring⟩ h), map_zero, zero_div]
  have hPc : P = C c * X ^ n := frMap_inj <| by
    rwa [div_eq_iff (pow_ne_zero n (frMap_ne X_ne_zero)), ← map_pow, ← map_mul] at hc
  have h1 : P = X ^ n := by
    simpa [show c = 1 by simpa [hPm.leadingCoeff] using (congrArg leadingCoeff hPc).symm] using hPc
  exact (eq_or_ne n 1).elim (fun e => hPX (by rwa [e, pow_one] at h1))
    (not_irreducible_pow · (h1 ▸ hPi))
private lemma exp_trans_laurent_liouville [CharZero K] {DK : K → K} (hDK : IsFieldDeriv DK) (du : K)
    (hconst : ∀ r : FractionRing K[X], ratFuncDeriv DK hDK (C du * X) r = 0 → ∃ c : K, r =
    algebraMap K[X] (FractionRing K[X]) (C c)) (A : K[X]) (N : ℕ) (hg : HasLiouvilleForm
    (ratFuncDeriv DK hDK (C du * X)) (algebraMap K[X] (FractionRing K[X]) A / (algebraMap K[X]
    (FractionRing K[X]) X) ^ N)) : ∃ (Q : K[X]) (M : ℕ) (γ : K) (m : ℕ) (c u : Fin m → K), DK γ = 0
    ∧ (∀ i, DK (c i) = 0) ∧ (∀ i, u i ≠ 0) ∧ algebraMap K[X] (FractionRing K[X]) A / (algebraMap
    K[X] (FractionRing K[X]) X) ^ N = ratFuncDeriv DK hDK (C du * X) (algebraMap K[X] (FractionRing
    K[X]) Q / (algebraMap K[X] (FractionRing K[X]) X) ^ M) + algebraMap K[X] (FractionRing K[X]) (C
    (γ * du + ∑ i : Fin m, c i * (DK (u i) / u i))) := by
  classical
  obtain ⟨v₀, m, c, u, S, γf, hc, hu, hS, hge, -, hloc⟩ := liouville_ratFunc_decomp hDK hconst hg
  have hl (P) (hm : P.Monic) (hi : Irreducible P) (hX : P ≠ X) :=
    hloc P hm hi (exp_step_not_dvd_polyDeriv hDK du hconst hm hi hX)
      ⟨A, X ^ N, ndvd_of_monic_irred_ne hm hi monic_X irreducible_X hX.symm ∘
        hi.prime.dvd_of_dvd_pow, by simp⟩
  obtain ⟨Q, M, rfl⟩ := laurent_of_forall_ne_X_isLocalAt fun P hm hi hX => (hl P hm hi hX).1
  let γ := if X ∈ S then γf X else 0
  have hSe : ∑ P ∈ S, frMap (C (γf P)) * (frMap (polyDeriv DK hDK (C du * X) P) / frMap P) =
      frMap (C (γ * du)) := by
    by_cases h : X ∈ S
    · rw [Finset.sum_eq_single X (fun P m hX => by simp [(hl P (hS P m).1 (hS P m).2.1 hX).2 m])
        (absurd h)]
      simp [γ, h, polyDeriv_X, mul_div_cancel_right₀ _ (frMap_ne (K := K) X_ne_zero)]
    · rw [Finset.sum_eq_zero fun P m =>
        by simp [(hl P (hS P m).1 (hS P m).2.1 fun e => h (e ▸ m)).2 m]]; simp [γ, h]
  refine ⟨Q, M, γ, m, c, u, ?_, hc, hu, by dsimp only at hge; rw [hge, hSe, C_add, map_add]; ring⟩
  dsimp [γ]; split_ifs with h <;> [exact (hS X h).2.2; exact hDK.map_zero]
private lemma laurent_of_exp_linear_ode [CharZero K] {DK : K → K} (hDK : IsFieldDeriv DK) (du : K)
    (hconst : ∀ r : FractionRing K[X], ratFuncDeriv DK hDK (C du * X) r = 0 → ∃ c : K, r =
    algebraMap K[X] (FractionRing K[X]) (C c)) {U : FractionRing K[X]} (PA PB : K[X]) (NA NB : ℕ)
    (hode : ratFuncDeriv DK hDK (C du * X) U + (algebraMap K[X] (FractionRing K[X]) PA / (algebraMap
    K[X] (FractionRing K[X]) X) ^ NA) * U = algebraMap K[X] (FractionRing K[X]) PB / (algebraMap
    K[X] (FractionRing K[X]) X) ^ NB) : ∃ (Q : K[X]) (M : ℕ), U = algebraMap K[X] (FractionRing
    K[X]) Q / (algebraMap K[X] (FractionRing K[X]) X) ^ M :=
  laurent_of_forall_ne_X_isLocalAt fun P hm hi hX =>
    have hnd (k : ℕ) : ¬ P ∣ X ^ k :=
      ndvd_of_monic_irred_ne hm hi monic_X irreducible_X hX.symm ∘ hi.prime.dvd_of_dvd_pow
    isLocalAt_of_linear_ode hDK hi (exp_step_not_dvd_polyDeriv hDK du hconst hm hi hX)
      ⟨PA, X ^ NA, hnd NA, by simp⟩ ⟨PB, X ^ NB, hnd NB, by simp⟩ hode
private lemma ratFunc_equiv_of_trans {Ω : Type*} [Field Ω] [CharZero Ω] {D : Ω → Ω}
    (hD : IsFieldDeriv D) {K : Subfield Ω} (hK : IsDiffSubfield D K)
    {θ : Ω} (htrans : ∀ P : K[X], eval₂ K.subtype θ P = 0 → P = 0)
    (dx : K[X]) (hθ : D θ = eval₂ K.subtype θ dx) :
    let L := Subfield.closure ((K : Set Ω) ∪ {θ})
    let DK : K → K := fun x => ⟨D x.1, hK x.1 x.2⟩
    ∃ e : FractionRing K[X] ≃+* L,
      (∀ P : K[X], (e (algebraMap K[X] (FractionRing K[X]) P)).1 = eval₂ K.subtype θ P) ∧
      (∀ r : FractionRing K[X], D (e r).1 = (e (ratFuncDeriv DK (hD.restrict hK) dx r)).1) := by
  intro L DK
  let evL : K[X] →+* L := eval₂RingHom
    (Subfield.inclusion fun _ h => Subfield.subset_closure (Or.inl h))
    ⟨θ, Subfield.subset_closure (Or.inr rfl)⟩
  have hev (P) : (evL P).1 = eval₂ K.subtype θ P := P.induction_on' (fun _ _ p q => by simp [p, q])
    fun _ _ => by simp only [evL, coe_eval₂RingHom, eval₂_monomial]; rfl
  let φ : FractionRing K[X] →+* L := IsLocalization.lift fun y => Ne.isUnit fun h =>
    mem_nonZeroDivisors_iff_ne_zero.mp y.2 (htrans y.1 (hev y.1 ▸ congrArg Subtype.val h))
  have hφ (P) : (φ (frMap P)).1 = eval₂ K.subtype θ P := by rw [IsLocalization.lift_eq]; exact hev P
  refine ⟨.ofBijective φ ⟨φ.injective, fun y => by
    obtain ⟨_, ⟨r, rfl⟩, e⟩ := (Subfield.closure_le.mpr (by
      rintro z (h | rfl) <;> [exact ⟨φ (frMap (C ⟨z, h⟩)), ⟨_, rfl⟩, by simp [hφ]⟩;
        exact ⟨φ (frMap X), ⟨_, rfl⟩, by simp [hφ]⟩]) : L ≤ φ.fieldRange.map L.subtype) y.2
    exact ⟨r, Subtype.ext e⟩⟩, hφ, fun r => ?_⟩
  have hpD (P) : D (eval₂ K.subtype θ P) = eval₂ K.subtype θ (polyDeriv DK (hD.restrict hK) dx P) :=
    by rw [eval₂_polyDeriv (hD.restrict hK) hD _ (fun _ => rfl) θ P, hθ, polyDeriv, eval₂_add,
      eval₂_mul]
  obtain ⟨A, B, hB0, rfl⟩ := fr_div_rep r; change D (φ (frMap A / frMap B)).1 = (φ _).1
  simp only [ratFuncDeriv_div (DK := DK) (hD.restrict hK) dx A B hB0, map_div₀, map_sub, map_mul,
    map_pow, Subfield.coe_div, Subfield.coe_sub, Subfield.coe_mul, SubmonoidClass.coe_pow,
    hD.map_div, hφ, hpD]

end TranscendentalStep

private lemma hasLiouvilleForm_subfield_alg {Ω : Type*} [Field Ω] [CharZero Ω] {D : Ω → Ω}
    (hD : IsFieldDeriv D) {K : Subfield Ω} (hK : IsDiffSubfield D K) {θ g : Ω}
    (hLD : IsDiffSubfield D (Subfield.closure ((K : Set Ω) ∪ {θ})))
    (hconst : ∀ x ∈ Subfield.closure ((K : Set Ω) ∪ {θ}), D x = 0 → x ∈ K)
    (halg : ∃ P : K[X], P ≠ 0 ∧ eval₂ K.subtype θ P = 0) (hg : g ∈ K)
    (hf : HasLiouvilleForm (fun x : Subfield.closure ((K : Set Ω) ∪ {θ}) => ⟨D x.1, hLD x.1 x.2⟩)
      ⟨g, Subfield.subset_closure (Or.inl hg)⟩) :
    HasLiouvilleForm (fun x : K => ⟨D x.1, hK x.1 x.2⟩) ⟨g, hg⟩ := by
  classical
  open IntermediateField in
  let L := Subfield.closure ((K : Set Ω) ∪ {θ})
  let _ : Algebra K L :=
    (Subfield.inclusion fun _ h => Subfield.subset_closure (Or.inl h)).toAlgebra
  let DK (x : K) : K := ⟨D x.1, hK _ x.2⟩; have hDK : IsFieldDeriv DK := hD.restrict hK
  let DL (x : L) : L := ⟨D x.1, hLD _ x.2⟩; have hDL : IsFieldDeriv DL := hD.restrict hLD
  let θL : L := ⟨θ, Subfield.subset_closure (Or.inr rfl)⟩; obtain ⟨P, hP0, hPev⟩ := halg
  have hθi : IsIntegral K θL := isAlgebraic_iff_isIntegral.mp ⟨P, hP0, Subtype.ext <|
    (show (aeval θL P).1 = eval₂ K.subtype θ P from P.induction_on'
      (fun _ _ p q => by simp [p, q]) fun _ _ => by rw [aeval_monomial, eval₂_monomial]; rfl).trans
      hPev⟩
  have hadj : adjoin K {θL} = ⊤ := eq_top_iff.mpr fun y _ =>
    let ⟨_, hw, e⟩ := (Subfield.closure_le.mpr (union_subset
      (fun z h => ⟨algebraMap K L ⟨z, h⟩, Subalgebra.algebraMap_mem _ _, rfl⟩)
      (singleton_subset_iff.mpr ⟨θL, mem_adjoin_simple_self K θL, rfl⟩)) :
      L ≤ (adjoin K {θL}).toSubfield.map L.subtype) y.2; Subtype.ext e ▸ hw
  have := adjoin.finiteDimensional hθi
  have := Module.Finite.equiv ((equivOfEq hadj).trans topEquiv).toLinearEquiv
  let E := (minpoly K θL).SplittingField; have := Algebra.IsSeparable.of_integral K E
  have : Normal K E := Normal.of_isSplittingField (minpoly K θL); have : IsGalois K E := IsGalois.mk
  have hdm {F} [Field F] [Algebra K F] {x : F} (hx : IsIntegral K x) :
      aeval x (derivative (minpoly K x)) ≠ 0 := fun h0 => (minpoly.natDegree_pos hx).ne' <|
    derivative_eq_zero.mp <| Classical.byContradiction fun h =>
      (degree_derivative_lt (minpoly.ne_zero hx)).not_ge (degree_le_of_dvd (minpoly.dvd K x h0) h)
  obtain ⟨DE, hDE, hDEc⟩ : ∃ DE : E → E, IsFieldDeriv DE ∧
      ∀ a : K, DE (algebraMap K E a) = algebraMap K E (DK a) := by
    obtain ⟨β, hβ⟩ := Field.exists_primitive_element K E
    let pb := (adjoin.powerBasis (Algebra.IsIntegral.isIntegral (R := K) β)).map
      ((equivOfEq hβ).trans topEquiv)
    let M := mapCoeffs DK hDK.map_zero; let μ := minpoly K pb.gen
    let evD (Q) := aeval pb.gen (M Q) -
      aeval pb.gen (derivative Q) * (aeval pb.gen (M μ) / aeval pb.gen (derivative μ))
    have hs (x) : ∃ Q : K[X], aeval pb.gen Q = x := ⟨∑ i, C (pb.basis.repr x i) * X ^ (i : ℕ),
      by simpa [pb.basis_eq_pow, Algebra.smul_def] using pb.basis.sum_repr x⟩
    have hA (A B) : evD (A + B) = evD A + evD B := by
      simp only [evD, M, mapCoeffs_add hDK, map_add]; ring
    have hM (A B) : evD (A * B) = evD A * aeval pb.gen B + aeval pb.gen A * evD B := by
      simp only [evD, M, mapCoeffs_mul hDK, derivative_mul, map_add, map_mul]; ring
    have hsp (Q : K[X]) : evD (hs (aeval pb.gen Q)).choose = evD Q := by
      let S := (hs (aeval pb.gen Q)).choose
      obtain ⟨R, hR⟩ := minpoly.dvd K pb.gen
        (show aeval pb.gen (S - Q) = 0 by rw [map_sub, (hs (aeval pb.gen Q)).choose_spec, sub_self])
      have h := hA (S - Q) Q; rw [sub_add_cancel, hR, hM, minpoly.aeval, show evD μ = 0 from
        sub_eq_zero.mpr (mul_div_cancel₀ _ (hdm (Algebra.IsIntegral.isIntegral pb.gen))).symm] at h
      simpa using h
    refine ⟨fun x => evD (hs x).choose, ⟨fun x y => ?_, fun x y => ?_⟩, fun a => by
      simpa [evD, M, mapCoeffs_C hDK] using hsp (C a)⟩ <;>
      obtain ⟨A, rfl⟩ := hs x <;> obtain ⟨B, rfl⟩ := hs y <;> dsimp only <;>
      [rw [← map_add, hsp, hsp, hsp, hA]; rw [← map_mul, hsp, hsp, hsp, hM]]
  have hσ (σ : L →ₐ[K] E) (x : L) : DE (σ x) = σ (DL x) := by
    have h1 := congrArg σ (eval₂_polyDeriv hDK hDL (algebraMap K L) (fun _ => rfl) x (minpoly K x))
    have h2 := eval₂_polyDeriv hDK hDE (algebraMap K E) hDEc (σ x) (minpoly K x)
    simp only [show ∀ Q : K[X], eval₂ (algebraMap K L) x Q = aeval x Q from fun _ => rfl,
      ← aeval_def, aeval_algHom_apply, minpoly.aeval, hDL.map_zero, hDE.map_zero, map_zero,
      map_add, map_mul] at h1 h2
    exact mul_left_cancel₀ ((map_ne_zero_iff σ σ.injective).mpr
      (hdm (Algebra.IsIntegral.isIntegral x))) (by linear_combination h1 - h2)
  let pm (τ : E ≃ₐ[K] E) : (L →ₐ[K] E) ≃ (L →ₐ[K] E) :=
    ⟨τ.toAlgHom.comp, τ.symm.toAlgHom.comp, fun _ => by ext; simp, fun _ => by ext; simp⟩
  have hfix {y : E} (h : ∀ τ : E ≃ₐ[K] E, τ y = y) : ∃ a, algebraMap K E a = y :=
    mem_bot.mp ((IsGalois.mem_bot_iff_fixed y).mpr h)
  obtain ⟨α, hα⟩ := (SplittingField.splits (minpoly K θL)).exists_eval_eq_zero <|
    (degree_map_eq_of_injective (algebraMap K E).injective _).trans_ne (minpoly.degree_pos hθi).ne'
  have : Nonempty (L →ₐ[K] E) := ⟨((algHomAdjoinIntegralEquiv K hθi).symm
    ⟨α, mem_aroots.mpr ⟨minpoly.ne_zero hθi, by rwa [aeval_def, ← eval_map]⟩⟩).comp
    (topEquiv.symm.trans (equivOfEq hadj.symm)).toAlgHom⟩
  open Finset in
  let d := Fintype.card (L →ₐ[K] E)
  have hd0 : DK (d : K)⁻¹ = 0 := by rw [hDK.map_inv, hDK.map_natCast, neg_zero, zero_div]
  rcases hf with ⟨v₀, m, cL, v, hcL, hv, hgeq⟩
  let cK (i) : K := ⟨(cL i).1, hconst _ (cL i).2 (congrArg Subtype.val (hcL i))⟩
  obtain ⟨w₀, hw₀⟩ := hfix (y := ∑ σ : L →ₐ[K] E, σ v₀) fun τ =>
    (map_sum τ _ _).trans (Fintype.sum_equiv (pm τ) _ _ fun _ => rfl)
  choose w hw using fun i => hfix (y := ∏ σ : L →ₐ[K] E, σ (v i)) fun τ =>
    (map_prod τ _ _).trans (Fintype.prod_equiv (pm τ) _ _ fun _ => rfl)
  refine ⟨(d : K)⁻¹ * w₀, m, fun i => (d : K)⁻¹ * cK i, w, fun i => by
      change DK _ = 0; have hc0 : D (cL i).1 = 0 := congrArg Subtype.val (hcL i)
      rw [hDK.map_const_mul hd0, show DK (cK i) = 0 from Subtype.ext hc0, mul_zero],
    fun i h0 => by
      obtain ⟨σ, -, h⟩ := prod_eq_zero_iff.mp ((hw i).symm.trans (by simp [h0]))
      exact hv i ((map_eq_zero_iff σ σ.injective).mp h), ?_⟩
  have := charZero_of_injective_algebraMap (algebraMap K E).injective
  have hdE : (d : E) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hlp (i) (s : Finset (L →ₐ[K] E)) : DE (∏ σ ∈ s, σ (v i)) / ∏ σ ∈ s, σ (v i) =
      ∑ σ ∈ s, σ (DL (v i) / v i) :=
    s.cons_induction (by simp [hDE.map_one]) fun σ t _ ih => by
    rw [prod_cons, sum_cons, hDE.logDeriv_mul ((map_ne_zero_iff σ σ.injective).mpr (hv i))
      (prod_ne_zero_iff.mpr fun ρ _ => (map_ne_zero_iff ρ ρ.injective).mpr (hv i)), ih, hσ,
      map_div₀]
  refine (algebraMap K E).injective (mul_left_cancel₀ hdE ?_)
  have hl : (d : E) * algebraMap K E ⟨g, hg⟩ = ∑ σ : L →ₐ[K] E, σ (algebraMap K L ⟨g, hg⟩) := by
    simp [AlgHom.commutes, d]
  have hcK (i) : cL i = algebraMap K L (cK i) := rfl
  have hge : algebraMap K L ⟨g, hg⟩ = DL v₀ + ∑ i, cL i * (DL (v i) / v i) := hgeq
  change _ = (d : E) * algebraMap K E (DK _ + ∑ i, _ * (DK (w i) / w i))
  simp only [hl, hge, hcK, map_add, map_sum, map_mul, AlgHom.commutes, hDK.map_const_mul hd0,
    map_inv₀, map_natCast, mul_add, mul_sum, ← mul_assoc, mul_inv_cancel₀ hdE, one_mul,
    sum_add_distrib, ← hDEc, hw₀, hDE.map_sum, hσ, map_div₀, hw, hlp]
  exact congrArg (_ + ·) sum_comm

/-- Every elementary differential tower satisfies `K ≤ L`. -/
lemma isElemTower_le {Ω : Type*} [Field Ω] {D : Ω → Ω} {K L : Subfield Ω}
    (h : IsElemTower D K L) : K ≤ L := by
  induction h with
  | refl => exact le_rfl
  | step_alg _ _ hL | step_log _ _ _ hL | step_exp _ _ _ hL =>
    exact hL ▸ fun _ hx => Subfield.subset_closure (Or.inl hx)
  | trans _ _ h1 h2 => exact h1.trans h2

/-- Both endpoints of `IsElemTower D K L` are closed under `D`. -/
lemma isElemTower_diffSubfield {Ω : Type*} [Field Ω] {D : Ω → Ω} (hD : IsFieldDeriv D)
    {K L : Subfield Ω} (h : IsElemTower D K L) : IsDiffSubfield D K ∧ IsDiffSubfield D L := by
  have hadj {K : Subfield Ω} (hK : IsDiffSubfield D K) {θ}
      (hθ : D θ ∈ Subfield.closure ((K : Set Ω) ∪ {θ})) :
      IsDiffSubfield D (Subfield.closure ((K : Set Ω) ∪ {θ})) :=
    isDiffSubfield_closure hD <| by
      rintro y (m | rfl); exacts [Subfield.subset_closure (Or.inl (hK y m)), hθ]
  induction h with
  | refl hK => exact ⟨hK, hK⟩
  | step_alg hK _ _ hLD => exact ⟨hK, hLD⟩
  | step_log hK _ u hL _ hu _ hθ =>
    exact ⟨hK, hL ▸ hadj hK (hθ ▸ Subfield.div_mem _
      (Subfield.subset_closure (Or.inl (hK u hu))) (Subfield.subset_closure (Or.inl hu)))⟩
  | step_exp hK _ u hL _ hu hθ0 hθ =>
    exact ⟨hK, hL ▸ hadj hK ((div_eq_iff hθ0).mp hθ ▸ Subfield.mul_mem _
      (Subfield.subset_closure (Or.inl (hK u hu))) (Subfield.subset_closure (Or.inr rfl)))⟩
  | trans _ _ h1 h2 => exact ⟨h1.1, h2.2⟩

/-- Liouville representations of `g ∈ K` descend along `IsElemTower D K L`. -/
theorem liouville_theorem_form {Ω : Type*} [Field Ω] [CharZero Ω] {D : Ω → Ω}
    (hD : IsFieldDeriv D) {K L : Subfield Ω} (htower : IsElemTower D K L)
    {g : Ω} (hg : g ∈ K)
    (hLform : HasLiouvilleForm
      (fun x : L => (⟨D x.1, (isElemTower_diffSubfield hD htower).2 x.1 x.2⟩ : L))
      ⟨g, isElemTower_le htower hg⟩) :
    HasLiouvilleForm
      (fun x : K => (⟨D x.1, (isElemTower_diffSubfield hD htower).1 x.1 x.2⟩ : K))
      ⟨g, hg⟩ := by
  have pull {K : Subfield Ω} (hK : IsDiffSubfield D K) {θ}
      (hLD : IsDiffSubfield D (Subfield.closure ((K : Set Ω) ∪ {θ})))
      (hc0 : ∀ x ∈ Subfield.closure ((K : Set Ω) ∪ {θ}), D x = 0 → x ∈ K)
      (hna : ¬ ∃ P : K[X], P ≠ 0 ∧ eval₂ K.subtype θ P = 0) (dx : K[X])
      (hdx : D θ = eval₂ K.subtype θ dx) {g} (hg : g ∈ K)
      (hf : HasLiouvilleForm (fun x : Subfield.closure ((K : Set Ω) ∪ {θ}) => ⟨D x.1, hLD x.1 x.2⟩)
        ⟨g, Subfield.subset_closure (Or.inl hg)⟩) :
      (∀ r, ratFuncDeriv _ (hD.restrict hK) dx r = 0 → ∃ c, r = frMap (C c)) ∧
        HasLiouvilleForm (ratFuncDeriv _ (hD.restrict hK) dx) (frMap (C ⟨g, hg⟩)) := by
    obtain ⟨e, ep, eD⟩ := ratFunc_equiv_of_trans hD hK
      (fun P h => Classical.byContradiction fun n => hna ⟨P, n, h⟩) dx hdx
    have cD (r) : e (ratFuncDeriv _ (hD.restrict hK) dx r) = ⟨D (e r).1, hLD _ (e r).2⟩ :=
      Subtype.ext (eD r).symm
    refine ⟨fun r hr => ⟨⟨(e r).1, hc0 _ (e r).2 (by rw [eD, hr, map_zero]; rfl)⟩,
      e.injective (Subtype.ext (by simp [ep]))⟩, let ⟨v₀, m, c, v, hc, hv, he⟩ := hf
      ⟨e.symm v₀, m, e.symm ∘ c, e.symm ∘ v, fun i => e.injective (by simp [cD, hc i]),
        fun i h => hv i (by simpa using congrArg e h), e.injective <| by
          have eg : e (frMap (C ⟨g, hg⟩)) = ⟨g, Subfield.subset_closure (Or.inl hg)⟩ :=
            Subtype.ext (by rw [ep, eval₂_C]; rfl)
          simpa [eg, cD] using he⟩⟩
  induction htower generalizing g with
  | refl => exact hLform
  | step_alg hK _ hL hLD hconst halg =>
    subst hL; exact hasLiouvilleForm_subfield_alg hD hK hLD hconst halg hg hLform
  | @step_log K L hK θ u hL hconst hu hu0 hθ =>
    have hLD := (isElemTower_diffSubfield hD (.step_log hK θ u hL hconst hu hu0 hθ)).2
    have hf : HasLiouvilleForm (fun x : L => ⟨D x.1, hLD x.1 x.2⟩) ⟨g, _⟩ := hLform
    subst hL; by_cases halg : ∃ P : K[X], P ≠ 0 ∧ eval₂ K.subtype θ P = 0
    · exact hasLiouvilleForm_subfield_alg hD hK hLD hconst halg hg hf
    · have hDK := hD.restrict hK; let d : K := ⟨D u, hK u hu⟩ / ⟨u, hu⟩
      obtain ⟨hcr, hgf⟩ := pull hK hLD hconst halg (C d) (by rw [eval₂_C]; exact hθ) hg hf
      obtain ⟨Q, m, c, w, hc, hw, hQ⟩ := log_trans_poly_liouville hDK d hcr hgf
      have hcf (k) : (polyDeriv _ hDK (C d) Q).coeff k =
          (hD.restrict hK |> fun _ => (⟨D (Q.coeff k).1, hK _ (Q.coeff k).2⟩ : K)) +
            (k + 1 : K) * Q.coeff (k + 1) * d := by
        simp only [polyDeriv, coeff_add, coeff_mapCoeffs hDK, coeff_mul_C, coeff_derivative]; ring
      have hle : Q.natDegree ≤ 1 := not_lt.mp fun hgt => by
        obtain ⟨k, hk⟩ : ∃ k, Q.natDegree = k + 2 := ⟨Q.natDegree - 2, by omega⟩
        have hcn : (⟨D (Q.coeff (k + 2)).1, hK _ (Q.coeff (k + 2)).2⟩ : K) = 0 := by
          simpa [hcf, coeff_eq_zero_of_natDegree_lt (by omega : Q.natDegree < k + 3)] using
            (congrArg (coeff · (k + 2)) hQ).symm
        have h1 := (congrArg (coeff · (k + 1)) hQ).symm
        simp only [coeff_add, coeff_C_succ, add_zero, hcf] at h1; push_cast at h1
        have hDp := polyDeriv_isFieldDeriv hDK (C d)
        obtain ⟨a, ha⟩ := hcr (frMap (C ((k + 2 : K) * Q.coeff (k + 2)) * X + C (Q.coeff (k + 1))))
          (by rw [ratFuncDeriv_of_poly, hDp.1, hDp.2, polyDeriv_C, polyDeriv_X, polyDeriv_C,
                hDK.map_const_mul (by simpa using hDK.map_natCast (k + 2)), hcn, mul_zero, C_0,
                zero_mul, zero_add, ← C_mul, ← C_add, show _ + _ = (0 : K) by
                  linear_combination h1, C_0, map_zero])
        exact (hk ▸ leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hgt) : Q.coeff (k + 2) ≠ 0)
          ((by simpa using congrArg (coeff · 1) (frMap_inj ha) : _ ∨ _).resolve_left
            (by exact_mod_cast (show k + 2 ≠ 0 by omega)))
      have hc1 := (congrArg (coeff · 1) hQ).symm
      simp only [coeff_add, coeff_C_succ, hcf,
        coeff_eq_zero_of_natDegree_lt (by omega : Q.natDegree < 2), mul_zero, zero_mul,
        add_zero] at hc1
      have hc0 := congrArg (coeff · 0) hQ; simp only [coeff_C_zero, coeff_add, hcf] at hc0
      exact add_sub_cancel (Q.coeff 1 * d) ⟨g, hg⟩ ▸ hasLiouvilleForm_add hDK
        ⟨0, 1, fun _ => Q.coeff 1, fun _ => ⟨u, hu⟩, fun _ => hc1,
          fun _ => Subtype.coe_ne_coe.mp hu0, by simp [hD.map_zero, d]; rfl⟩
        ⟨Q.coeff 0, m, c, w, hc, hw, by push_cast at hc0; linear_combination hc0⟩
  | @step_exp K L hK θ u hL hconst hu hθ0 hθ =>
    have hLD := (isElemTower_diffSubfield hD (.step_exp hK θ u hL hconst hu hθ0 hθ)).2
    have hf : HasLiouvilleForm (fun x : L => ⟨D x.1, hLD x.1 x.2⟩) ⟨g, _⟩ := hLform
    subst hL; by_cases halg : ∃ P : K[X], P ≠ 0 ∧ eval₂ K.subtype θ P = 0
    · exact hasLiouvilleForm_subfield_alg hD hK hLD hconst halg hg hf
    · have hDK := hD.restrict hK; let du : K := ⟨D u, hK u hu⟩
      obtain ⟨hcr, hgf⟩ := pull hK hLD hconst halg (C du * X)
        (by simp [(div_eq_iff hθ0).mp hθ, du]) hg hf
      obtain ⟨Q, M, γ, m, c, w, hγ, hc, hw, heq⟩ :=
        exp_trans_laurent_liouville hDK du hcr (C ⟨g, hg⟩) 0 (by simpa using hgf)
      have hX := pow_ne_zero M (frMap_ne (K := K) X_ne_zero)
      rw [pow_zero, div_one, exp_laurent_deriv_poly, div_add' _ _ _ hX, eq_div_iff hX, ← map_pow,
        ← map_mul, ← map_mul, ← map_add] at heq
      have hcm := congrArg (coeff · M) (frMap_inj heq)
      simp only [coeff_C_mul_X_pow, ↓reduceIte, coeff_add, coeff_exp_laurent_num, sub_self,
        Int.cast_zero, zero_mul, add_zero] at hcm
      exact ⟨Q.coeff M + γ * ⟨u, hu⟩, m, c, w, hc, hw, by
        rw [hDK.1]; dsimp only; rw [hDK.map_const_mul hγ]; linear_combination hcm⟩
  | trans h1 _ ih1 ih2 => exact ih1 hg (ih2 (isElemTower_le h1 hg) hLform)

/-- Liouville's theorem on elementary integrals in characteristic zero. -/
theorem liouville_theorem {Ω : Type*} [Field Ω] [CharZero Ω] {D : Ω → Ω}
    (hD : IsFieldDeriv D) {K L : Subfield Ω} (htower : IsElemTower D K L)
    {g y : Ω} (hg : g ∈ K) (hy : y ∈ L) (hgy : D y = g) :
    ∃ (v₀ : Ω) (m : ℕ) (c v : Fin m → Ω),
      v₀ ∈ K ∧ (∀ i, c i ∈ K ∧ D (c i) = 0) ∧ (∀ i, v i ∈ K ∧ v i ≠ 0) ∧
      g = D v₀ + ∑ i : Fin m, c i * (D (v i) / v i) := by
  let DL (x : L) : L := ⟨D x.1, (isElemTower_diffSubfield hD htower).2 x.1 x.2⟩
  have he : (⟨g, isElemTower_le htower hg⟩ : L) = DL ⟨y, hy⟩ := Subtype.ext hgy.symm
  rcases liouville_theorem_form hD htower hg (he ▸ hasLiouvilleForm_of_deriv DL ⟨y, hy⟩) with
    ⟨v₀, m, c, v, hc, hv, hgeq⟩
  exact ⟨v₀, m, fun i => c i, fun i => v i, v₀.2, fun i => ⟨(c i).2, congrArg Subtype.val (hc i)⟩,
    fun i => ⟨(v i).2, fun h => hv i (Subtype.ext h)⟩, by simpa using congrArg Subtype.val hgeq⟩
private lemma exists_min_monic_ann {Ω : Type*} [Field Ω] {K : Subfield Ω} {θ : Ω}
    (hex : ∃ P : K[X], P ≠ 0 ∧ eval₂ K.subtype θ P = 0) :
    ∃ P : K[X], P.Monic ∧ 0 < P.natDegree ∧ eval₂ K.subtype θ P = 0 ∧
      ∀ Q : K[X], Q.natDegree < P.natDegree → eval₂ K.subtype θ Q = 0 → Q = 0 :=
  have hi : IsIntegral K θ := isAlgebraic_iff_isIntegral.mp hex
  ⟨minpoly K θ, minpoly.monic hi, minpoly.natDegree_pos hi, minpoly.aeval K θ, fun _ h hQ =>
    Classical.byContradiction fun h0 => h.not_ge (natDegree_le_of_dvd (minpoly.dvd K θ hQ) h0)⟩
private lemma isDiffSubfield_of_alg {Ω : Type*} [Field Ω] [CharZero Ω] {D : Ω → Ω}
    (hD : IsFieldDeriv D) {K : Subfield Ω} (hK : IsDiffSubfield D K) {θ : Ω}
    (halg : ∃ P : K[X], P ≠ 0 ∧ eval₂ K.subtype θ P = 0) :
    IsDiffSubfield D (Subfield.closure ((K : Set Ω) ∪ {θ})) := by
  obtain ⟨P, -, hpos, hPev, hmin⟩ := exists_min_monic_ann halg; have hDK := hD.restrict hK
  have hdP : eval₂ K.subtype θ (derivative P) ≠ 0 :=
    fun h => hpos.ne' (derivative_eq_zero.mp (hmin _ (natDegree_derivative_lt hpos.ne') h))
  have hrel := eval₂_polyDeriv hDK hD K.subtype (fun _ => rfl) θ P; rw [hPev, hD.map_zero] at hrel
  let L := Subfield.closure ((K : Set Ω) ∪ {θ})
  open Subfield in
  have hmem (Q : K[X]) : eval₂ K.subtype θ Q ∈ L :=
    Q.induction_on' (fun _ _ a b => by rw [eval₂_add]; exact L.add_mem a b) fun k a => by
      rw [eval₂_monomial]; exact L.mul_mem (subset_closure (Or.inl a.2))
        (L.pow_mem (subset_closure (Or.inr rfl)) k)
  refine isDiffSubfield_closure hD fun y hy =>
    hy.elim (fun m => subset_closure (Or.inl (hK y m))) ?_
  rintro rfl
  rw [show D y = -eval₂ K.subtype y (mapCoeffs _ hDK.map_zero P) / eval₂ K.subtype y (derivative P)
    from (eq_div_iff hdP).mpr (by linear_combination -hrel)]
  exact L.div_mem (L.neg_mem (hmem _)) (hmem _)
private lemma isElemTower_sup_right {Ω : Type*} [Field Ω] [CharZero Ω] {D : Ω → Ω} (hD :
    IsFieldDeriv D) {K₀ L M : Subfield Ω} (hconst : ∀ x, D x = 0 → x ∈ K₀) (hKM : K₀ ≤ M) (hMD :
    IsDiffSubfield D M) (ht : IsElemTower D K₀ L) : IsElemTower D M (M ⊔ L) := by
  open Subfield in
  have hcl {X A : Subfield Ω} (θ : Ω) (h : A ≤ X) :
      X ⊔ Subfield.closure ((A : Set Ω) ∪ {θ}) = Subfield.closure ((X : Set Ω) ∪ {θ}) :=
    le_antisymm (sup_le (fun _ m => subset_closure (Or.inl m)) <| closure_le.mpr <|
      union_subset (fun _ m => subset_closure (Or.inl (h m)))
        (singleton_subset_iff.mpr (subset_closure (Or.inr rfl))))
      (closure_le.mpr <| union_subset (le_sup_left : X ≤ _) <| singleton_subset_iff.mpr <|
        le_sup_right (a := X) (subset_closure (Or.inr rfl)))
  induction ht generalizing M with
  | refl => simpa only [sup_of_le_left hKM] using .refl hMD
  | step_alg _ θ hB _ _ halg =>
    obtain ⟨P, hP0, hPev⟩ := halg
    have hM : ∃ Q : M[X], Q ≠ 0 ∧ eval₂ M.subtype θ Q = 0 :=
      ⟨P.map (inclusion hKM), Polynomial.map_ne_zero hP0, by rwa [eval₂_map]⟩
    exact hB ▸ hcl θ hKM ▸ .step_alg hMD θ rfl (isDiffSubfield_of_alg hD hMD hM)
      (fun _ _ h => hKM (hconst _ h)) hM
  | step_log _ θ u hB _ hu hu0 hθ =>
    exact hB ▸ hcl θ hKM ▸ .step_log hMD θ u rfl (fun _ _ h => hKM (hconst _ h)) (hKM hu) hu0 hθ
  | step_exp _ θ u hB _ hu hθ0 hθ =>
    exact hB ▸ hcl θ hKM ▸ .step_exp hMD θ u rfl (fun _ _ h => hKM (hconst _ h)) (hKM hu) hθ0 hθ
  | trans h1 h2 ih1 ih2 =>
    have h1' := ih1 hconst hKM hMD
    simpa [sup_assoc, sup_of_le_right (isElemTower_le h2)] using h1'.trans
      (ih2 (fun _ h => isElemTower_le h1 (hconst _ h)) le_sup_right
        (isElemTower_diffSubfield hD h1').2)
private lemma hasLiouvilleForm_of_elem_primitive {Ω : Type*} [Field Ω] [CharZero Ω] {D : Ω → Ω} (hD
    : IsFieldDeriv D) {K₀ K L : Subfield Ω} (hconst_all : ∀ x : Ω, D x = 0 → x ∈ K₀) (hK₀K : K₀ ≤ K)
    (hKD : IsDiffSubfield D K) (hL : IsElemTower D K₀ L) {g y : Ω} (hg : g ∈ K) (hy : y ∈ L) (hgy :
    D y = g) : HasLiouvilleForm (fun x : K => (⟨D x.1, hKD x.1 x.2⟩ : K)) ⟨g, hg⟩ := by
  have hKL := isElemTower_sup_right hD hconst_all hK₀K hKD hL
  let DM (x : (K ⊔ L : Subfield Ω)) : (K ⊔ L : Subfield Ω) :=
    ⟨D x.1, (isElemTower_diffSubfield hD hKL).2 x.1 x.2⟩
  exact liouville_theorem_form hD hKL hg ((Subtype.ext hgy.symm :
    (⟨g, isElemTower_le hKL hg⟩ : (K ⊔ L : Subfield Ω)) = DM ⟨y, le_sup_right (a := K) hy⟩) ▸
      hasLiouvilleForm_of_deriv DM _)
private lemma log_transcendental_of_no_deriv {Ω : Type*} [Field Ω] [CharZero Ω] {D : Ω → Ω}
    (hD : IsFieldDeriv D) {K : Subfield Ω} (hK : IsDiffSubfield D K)
    {θ d : Ω} (hd : d ∈ K) (hθ : D θ = d) (hno : ¬ ∃ y ∈ K, D y = d) :
    ∀ P : K[X], eval₂ K.subtype θ P = 0 → P = 0 := fun P₀ hP₀ =>
  Classical.byContradiction fun h0 => by
    obtain ⟨P, hPm, hpos, hPev, hmin⟩ := exists_min_monic_ann ⟨P₀, h0, hP₀⟩
    have hDK := hD.restrict hK
    obtain ⟨k, hk⟩ : ∃ k, P.natDegree = k + 1 := ⟨P.natDegree - 1, by omega⟩
    have hc := congrArg (fun R : K[X] => (R.coeff k).1) <| hmin _
      (natDegree_log_polyDeriv_lt hDK ⟨d, hd⟩ hPm hpos) <| by
        simpa [polyDeriv, hPev, hD.map_zero, hθ] using
          (eval₂_polyDeriv hDK hD K.subtype (fun _ => rfl) θ P).symm
    have h1 : P.coeff (k + 1) = 1 := hk ▸ hPm.leadingCoeff
    simp only [polyDeriv, coeff_zero, ZeroMemClass.coe_zero, coeff_add, coeff_mapCoeffs hDK,
      coeff_mul_C, coeff_derivative, h1, one_mul, Subfield.coe_add, Subfield.coe_mul,
      OneMemClass.coe_one] at hc
    have hn0 : (k + 1 : Ω) ≠ 0 := by exact_mod_cast k.succ_ne_zero
    exact hno ⟨-(k + 1 : Ω)⁻¹ * (P.coeff k).1,
      K.mul_mem (K.neg_mem (K.inv_mem (K.add_mem (natCast_mem K k) K.one_mem))) (P.coeff k).2, by
      rw [hD.map_const_mul (by simp [hD.map_neg, hD.map_inv, hD.1, hD.map_natCast, hD.map_one])]
      exact mul_left_cancel₀ hn0 (by rw [← mul_assoc, mul_neg, mul_inv_cancel₀ hn0]
                                     linear_combination -hc)⟩
private lemma exp_transcendental_of_no_logDeriv {Ω : Type*} [Field Ω] [CharZero Ω] {D : Ω → Ω}
    (hD : IsFieldDeriv D) {K : Subfield Ω} (hK : IsDiffSubfield D K)
    {θ du : Ω} (hdu : du ∈ K) (hθ0 : θ ≠ 0) (hθ : D θ = du * θ)
    (hno : ∀ n : ℕ, 1 ≤ n → ¬ ∃ y ∈ K, y ≠ 0 ∧ D y / y = (n : Ω) * du) :
    ∀ P : K[X], eval₂ K.subtype θ P = 0 → P = 0 := fun P₀ hP₀ =>
  Classical.byContradiction fun h0 => by
    obtain ⟨P, hPm, hpos, hPev, hmin⟩ := exists_min_monic_ann ⟨P₀, h0, hP₀⟩
    have hDK := hD.restrict hK; set n := P.natDegree
    have hy0 : (P.coeff 0).1 ≠ 0 := fun hc0 => by
      obtain ⟨R, hR⟩ := X_dvd_iff.mpr (Subtype.ext hc0)
      have hR0 := right_ne_zero_of_mul (hR ▸ hPm.ne_zero)
      exact hR0 <| hmin R (by have := natDegree_mul X_ne_zero hR0; simp [← hR] at this; omega)
        ((mul_eq_zero.mp (by simpa [hR] using hPev)).resolve_left hθ0)
    have hc := (congrArg (fun R : K[X] => (R.coeff 0).1) <| hmin _
      (natDegree_exp_num_lt hDK ⟨du, hdu⟩ hPm hpos) (by
        simpa [polyDeriv, hPev, hD.map_zero, hθ] using
          (eval₂_polyDeriv hDK hD K.subtype (fun _ => rfl) θ P).symm)).symm.trans
      (congrArg Subtype.val (coeff_exp_laurent_num hDK ⟨du, hdu⟩ P n 0))
    simp only [coeff_zero, ZeroMemClass.coe_zero, Nat.cast_zero, zero_sub, Int.cast_neg,
      Int.cast_natCast, Subfield.coe_add, Subfield.coe_mul, Subfield.coe_neg] at hc
    rw [show ((n : K) : Ω) = n from map_natCast K.subtype n] at hc
    exact hno n hpos ⟨_, (P.coeff 0).2, hy0, (div_eq_iff hy0).mpr (by linear_combination -hc)⟩

/-- One-variable elementary holomorphic germs at `z₀`. -/
inductive IsElementaryAt : (ℂ → ℂ) → ℂ → Prop
  | const (c : ℂ) (z₀ : ℂ) : IsElementaryAt (fun _ => c) z₀
  | id (z₀ : ℂ) : IsElementaryAt (fun z => z) z₀
  | exp (z₀ : ℂ) : IsElementaryAt Complex.exp z₀
  | log {z₀ : ℂ} (hz₀ : z₀ ∈ Complex.slitPlane) : IsElementaryAt Complex.log z₀
  | add {g h : ℂ → ℂ} {z₀ : ℂ} :
      IsElementaryAt g z₀ → IsElementaryAt h z₀ → IsElementaryAt (fun z => g z + h z) z₀
  | sub {g h : ℂ → ℂ} {z₀ : ℂ} :
      IsElementaryAt g z₀ → IsElementaryAt h z₀ → IsElementaryAt (fun z => g z - h z) z₀
  | mul {g h : ℂ → ℂ} {z₀ : ℂ} :
      IsElementaryAt g z₀ → IsElementaryAt h z₀ → IsElementaryAt (fun z => g z * h z) z₀
  | div {g h : ℂ → ℂ} {z₀ : ℂ} :
      IsElementaryAt g z₀ → IsElementaryAt h z₀ → h z₀ ≠ 0 →
      IsElementaryAt (fun z => g z / h z) z₀
  | comp {f g : ℂ → ℂ} {z₀ : ℂ} :
      IsElementaryAt f (g z₀) → IsElementaryAt g z₀ → IsElementaryAt (fun z => f (g z)) z₀
  | congr {g h : ℂ → ℂ} {z₀ : ℂ} :
      IsElementaryAt g z₀ → g =ᶠ[𝓝 z₀] h → IsElementaryAt h z₀

/-- Two-variable elementary holomorphic germs at `p₀`. -/
inductive IsElementary2At : (ℂ × ℂ → ℂ) → ℂ × ℂ → Prop
  | const (c : ℂ) (p₀ : ℂ × ℂ) : IsElementary2At (fun _ => c) p₀
  | fst (p₀ : ℂ × ℂ) : IsElementary2At Prod.fst p₀
  | snd (p₀ : ℂ × ℂ) : IsElementary2At Prod.snd p₀
  | add {f g : ℂ × ℂ → ℂ} {p₀ : ℂ × ℂ} :
      IsElementary2At f p₀ → IsElementary2At g p₀ → IsElementary2At (fun p => f p + g p) p₀
  | sub {f g : ℂ × ℂ → ℂ} {p₀ : ℂ × ℂ} :
      IsElementary2At f p₀ → IsElementary2At g p₀ → IsElementary2At (fun p => f p - g p) p₀
  | mul {f g : ℂ × ℂ → ℂ} {p₀ : ℂ × ℂ} :
      IsElementary2At f p₀ → IsElementary2At g p₀ → IsElementary2At (fun p => f p * g p) p₀
  | div {f g : ℂ × ℂ → ℂ} {p₀ : ℂ × ℂ} :
      IsElementary2At f p₀ → IsElementary2At g p₀ → g p₀ ≠ 0 →
      IsElementary2At (fun p => f p / g p) p₀
  | comp₁ {φ : ℂ → ℂ} {f : ℂ × ℂ → ℂ} {p₀ : ℂ × ℂ} :
      IsElementaryAt φ (f p₀) → IsElementary2At f p₀ → IsElementary2At (fun p => φ (f p)) p₀
  | congr {f g : ℂ × ℂ → ℂ} {p₀ : ℂ × ℂ} :
      IsElementary2At f p₀ → f =ᶠ[𝓝 p₀] g → IsElementary2At g p₀

/-- One-variable elementary germ at `0` via analytic continuation. -/
def IsElementaryAnalytic (g : ℂ → ℂ) : Prop :=
  ∃ h : ℂ → ℂ, h =ᶠ[𝓝 0] g ∧
    ∃ U : Set ℂ, IsOpen U ∧ IsPreconnected U ∧ (0 : ℂ) ∈ U ∧
      AnalyticOnNhd ℂ h U ∧ ∃ z₁ ∈ U, IsElementaryAt h z₁

/-- Two-variable elementary germ at `(0, 0)` via analytic continuation. -/
def IsElementary2Analytic (f : ℂ × ℂ → ℂ) : Prop :=
  ∃ h : ℂ × ℂ → ℂ, h =ᶠ[𝓝 (0, 0)] f ∧
    ∃ U : Set (ℂ × ℂ), IsOpen U ∧ IsPreconnected U ∧ ((0 : ℂ), (0 : ℂ)) ∈ U ∧
      AnalyticOnNhd ℂ h U ∧ ∃ p₁ ∈ U, IsElementary2At h p₁

/-- Picard sequence at `(0, 0)` for `y'(t) = f(t, y(t))`, `y(0) = 0`. -/
def IsPicardSeq (f : ℂ × ℂ → ℂ) (φ : ℕ → ℂ → ℂ) : Prop :=
  (φ 0 =ᶠ[𝓝 0] fun _ => (0 : ℂ)) ∧
    ∀ k : ℕ, φ (k + 1) 0 = 0 ∧ ∀ᶠ t in 𝓝 0, HasDerivAt (φ (k + 1)) (f (t, φ k t)) t

/-- Every one-variable elementary germ is analytic at `z₀`. -/
lemma IsElementaryAt.analyticAt {g : ℂ → ℂ} {z₀ : ℂ} (hg : IsElementaryAt g z₀) :
    AnalyticAt ℂ g z₀ :=
  hg.rec (fun _ _ => analyticAt_const) (fun _ => analyticAt_id) (fun _ => analyticAt_cexp)
    (fun h => analyticAt_clog h) (fun _ _ => AnalyticAt.add) (fun _ _ => AnalyticAt.sub)
    (fun _ _ => AnalyticAt.mul) (fun _ _ h a b => a.div b h) (fun _ _ => AnalyticAt.comp)
    fun _ e a => a.congr e

/-- Every two-variable elementary germ is analytic at `p₀`. -/
lemma IsElementary2At.analyticAt {f : ℂ × ℂ → ℂ} {p₀ : ℂ × ℂ} (hf : IsElementary2At f p₀) :
    AnalyticAt ℂ f p₀ :=
  hf.rec (fun _ _ => analyticAt_const) (fun _ => analyticAt_fst) (fun _ => analyticAt_snd)
    (fun _ _ => AnalyticAt.add) (fun _ _ => AnalyticAt.sub) (fun _ _ => AnalyticAt.mul)
    (fun _ _ h a b => a.div b h) (fun h _ => h.analyticAt.comp) fun _ e a => a.congr e

/-- Direct elementary germs at `0` satisfy `IsElementaryAnalytic`. -/
lemma IsElementaryAt.isElementaryAnalytic {g : ℂ → ℂ} (hg : IsElementaryAt g 0) :
    IsElementaryAnalytic g :=
  let ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff.mp hg.analyticAt.eventually_analyticAt
  ⟨g, .rfl, _, Metric.isOpen_ball, (convex_ball 0 r).isPreconnected, Metric.mem_ball_self hr,
    fun _ hz => hb hz, 0, Metric.mem_ball_self hr, hg⟩

/-- Direct elementary germs at `(0, 0)` satisfy `IsElementary2Analytic`. -/
lemma IsElementary2At.isElementary2Analytic {f : ℂ × ℂ → ℂ} (hf : IsElementary2At f (0, 0)) :
    IsElementary2Analytic f :=
  let ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff.mp hf.analyticAt.eventually_analyticAt
  ⟨f, .rfl, _, Metric.isOpen_ball, (convex_ball (0, 0) r).isPreconnected, Metric.mem_ball_self hr,
    fun _ hp => hb hp, (0, 0), Metric.mem_ball_self hr, hf⟩
private lemma IsElementaryAt.neg {g : ℂ → ℂ} {z₀ : ℂ} (hg : IsElementaryAt g z₀) : IsElementaryAt
    (fun z => -g z) z₀ :=
  ((const 0 z₀).sub hg).congr (Eventually.of_forall fun z => zero_sub (g z))
private lemma IsElementaryAt.pow {g : ℂ → ℂ} {z₀ : ℂ} (hg : IsElementaryAt g z₀) :
    ∀ n : ℕ, IsElementaryAt (fun z => g z ^ n) z₀
  | 0 => (const 1 z₀).congr (by simp)
  | n + 1 => ((hg.pow n).mul hg).congr (by simp [pow_succ])
private lemma IsElementaryAt.finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ) (z₀ : ℂ)
    (hf : ∀ i ∈ s, IsElementaryAt (f i) z₀) : IsElementaryAt (fun z => ∑ i ∈ s, f i z) z₀ := by
  induction s using Finset.cons_induction with
  | empty => exact (const 0 z₀).congr (by simp)
  | cons a s h ih => exact ((hf a (s.mem_cons_self a)).add
      (ih fun _ m => hf _ (Finset.mem_cons_of_mem m))).congr (by simp [Finset.sum_cons h])
private lemma IsElementaryAt.finset_prod {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ) (z₀ : ℂ)
    (hf : ∀ i ∈ s, IsElementaryAt (f i) z₀) : IsElementaryAt (fun z => ∏ i ∈ s, f i z) z₀ := by
  induction s using Finset.cons_induction with
  | empty => exact (const 1 z₀).congr (by simp)
  | cons a s h ih => exact ((hf a (s.mem_cons_self a)).mul
      (ih fun _ m => hf _ (Finset.mem_cons_of_mem m))).congr (by simp [Finset.prod_cons h])
private lemma IsElementaryAt.poly (P : ℂ[X]) (z₀ : ℂ) : IsElementaryAt (fun z => eval z P) z₀ :=
  (finset_sum _ _ z₀ fun k _ => (const _ z₀).mul ((id z₀).pow k)).congr
    (Eventually.of_forall fun z => (eval_eq_sum_range (p := P) z).symm)
private lemma poly_analyticAt (P : ℂ[X]) (z₀ : ℂ) : AnalyticAt ℂ (fun z => eval z P) z₀ :=
  (IsElementaryAt.poly P z₀).analyticAt
private lemma IsElementaryAt.log_one_sub_div {p : ℂ} :
    IsElementaryAt (fun z => Complex.log (1 - z / p)) 0 :=
  comp (log (by simp [one_mem_slitPlane])) <| (const 1 0).sub <|
    ((id 0).mul (const p⁻¹ 0)).congr (by simp [div_eq_mul_inv])
private lemma IsElementary2At.pow {f : ℂ × ℂ → ℂ} {p₀ : ℂ × ℂ} (hf : IsElementary2At f p₀) :
    ∀ n : ℕ, IsElementary2At (fun p => f p ^ n) p₀
  | 0 => (const 1 p₀).congr (by simp)
  | n + 1 => ((hf.pow n).mul hf).congr (by simp [pow_succ])
private lemma IsElementary2At.finset_prod {ι : Type*} (s : Finset ι) (f : ι → ℂ × ℂ → ℂ)
    (p₀ : ℂ × ℂ) (hf : ∀ i ∈ s, IsElementary2At (f i) p₀) :
    IsElementary2At (fun p => ∏ i ∈ s, f i p) p₀ := by
  induction s using Finset.cons_induction with
  | empty => exact (const 1 p₀).congr (by simp)
  | cons a s h ih => exact ((hf a (s.mem_cons_self a)).mul
      (ih fun _ m => hf _ (Finset.mem_cons_of_mem m))).congr (by simp [Finset.prod_cons h])
private lemma IsElementary2At.of_fst {g : ℂ → ℂ} {p₀ : ℂ × ℂ} (hg : IsElementaryAt g p₀.1) :
    IsElementary2At (fun p => g p.1) p₀ :=
  comp₁ hg (fst p₀)

/-- Subring of holomorphic germs at `z₀` in `Filter.Germ (𝓝 z₀) ℂ`. -/
def holGermSubring (z₀ : ℂ) : Subring (Filter.Germ (𝓝 z₀) ℂ) where
  carrier := { x | ∃ g : ℂ → ℂ, AnalyticAt ℂ g z₀ ∧ (g : Filter.Germ (𝓝 z₀) ℂ) = x }
  mul_mem' := fun ⟨g₁, hg₁, e₁⟩ ⟨g₂, hg₂, e₂⟩ =>
    ⟨fun z => g₁ z * g₂ z, hg₁.mul hg₂, e₁ ▸ e₂ ▸ rfl⟩
  one_mem' := ⟨fun _ => 1, analyticAt_const, rfl⟩
  add_mem' := fun ⟨g₁, hg₁, e₁⟩ ⟨g₂, hg₂, e₂⟩ =>
    ⟨fun z => g₁ z + g₂ z, hg₁.add hg₂, e₁ ▸ e₂ ▸ rfl⟩
  zero_mem' := ⟨fun _ => 0, analyticAt_const, rfl⟩
  neg_mem' := fun ⟨g, hg, e⟩ => ⟨fun z => -g z, hg.neg, e ▸ rfl⟩

/-- The holomorphic germ ring `holGermSubring z₀` is a domain. -/
instance (z₀ : ℂ) : IsDomain (holGermSubring z₀) :=
  @NoZeroDivisors.to_isDomain (holGermSubring z₀) _
    ⟨⟨0, 1, fun h => zero_ne_one
      (Germ.coe_eq.mp (congrArg Subtype.val h) : (fun _ => (0 : ℂ)) =ᶠ[𝓝 z₀] _).self_of_nhds⟩⟩
    ⟨fun {a b} hab =>
      Exists.elim a.2 fun g₁ h1 => Exists.elim b.2 fun g₂ h2 =>
      have hmul : (fun z => g₁ z * g₂ z) =ᶠ[𝓝 z₀] fun _ => (0 : ℂ) := Germ.coe_eq.mp <|
        (congrArg₂ (· * ·) h1.2 h2.2).trans (congrArg Subtype.val hab)
      h1.1.eventually_eq_zero_or_eventually_ne_zero.imp
        (fun h10 => Subtype.ext (h1.2.symm.trans (Germ.coe_eq.mpr h10))) fun h10 =>
        Subtype.ext <| h2.2.symm.trans <| Germ.coe_eq.mpr <|
          h2.1.eventually_eq_zero_or_eventually_ne_zero.resolve_right fun h20 =>
            Exists.elim
              (h10.and (h20.and (eventually_nhdsWithin_of_eventually_nhds hmul))).exists
              fun _ hz => mul_ne_zero hz.1 hz.2.1 hz.2.2⟩

/-- Meromorphic stalk field at `z₀`, fraction field of `holGermSubring z₀`. -/
def MeroGerm (z₀ : ℂ) : Type := FractionRing (holGermSubring z₀)

/-- Field structure on the meromorphic stalk `MeroGerm z₀`. -/
noncomputable instance (z₀ : ℂ) : Field (MeroGerm z₀) :=
  inferInstanceAs (Field (FractionRing (holGermSubring z₀)))

/-- Algebra structure of `holGermSubring z₀` on `MeroGerm z₀`. -/
noncomputable instance (z₀ : ℂ) : Algebra (holGermSubring z₀) (MeroGerm z₀) :=
  inferInstanceAs (Algebra (holGermSubring z₀) (FractionRing (holGermSubring z₀)))

/-- `MeroGerm z₀` is the fraction ring of `holGermSubring z₀`. -/
instance (z₀ : ℂ) : IsFractionRing (holGermSubring z₀) (MeroGerm z₀) :=
  Localization.isLocalization
private instance instCharZeroMeroGerm (z₀ : ℂ) : CharZero (MeroGerm z₀) :=
  charZero_of_inj_zero fun n hn => by
    let ι := algebraMap (holGermSubring z₀) (MeroGerm z₀)
    rw [← map_natCast ι, ← map_zero ι] at hn
    exact Nat.cast_eq_zero.mp (Germ.coe_eq.mp (congrArg Subtype.val
      (IsFractionRing.injective (holGermSubring z₀) (MeroGerm z₀) hn)) :
      (fun _ => (n : ℂ)) =ᶠ[𝓝 z₀] fun _ => 0).self_of_nhds

/-- Image of an analytic germ `g` at `z₀` in `MeroGerm z₀` (else `0`). -/
noncomputable def toMero (z₀ : ℂ) (g : ℂ → ℂ) : MeroGerm z₀ :=
  open scoped Classical in
  if hg : AnalyticAt ℂ g z₀ then
    algebraMap (holGermSubring z₀) (MeroGerm z₀) ⟨(g : Filter.Germ (𝓝 z₀) ℂ), g, hg, rfl⟩
  else 0
private lemma toMero_congr {z₀ : ℂ} {g h : ℂ → ℂ} (heq : g =ᶠ[𝓝 z₀] h) : toMero z₀ g = toMero z₀ h
    := by
  by_cases hg : AnalyticAt ℂ g z₀
  · simp only [toMero, dif_pos hg, dif_pos (hg.congr heq)]
    exact congrArg _ (Subtype.ext (Germ.coe_eq.mpr heq))
  · simp [toMero, hg, show ¬ AnalyticAt ℂ h z₀ from fun hh => hg (hh.congr heq.symm)]
private lemma toMero_eq_zero_iff {z₀ : ℂ} {g : ℂ → ℂ} (hg : AnalyticAt ℂ g z₀) : toMero z₀ g = 0 ↔ g
    =ᶠ[𝓝 z₀] fun _ => (0 : ℂ) := by
  rw [toMero, dif_pos hg, ← map_zero (algebraMap (holGermSubring z₀) _),
    (IsFractionRing.injective (holGermSubring z₀) (MeroGerm z₀)).eq_iff, Subtype.ext_iff]
  exact Germ.coe_eq
private lemma toMero_ne_zero_of_eval {z₀ : ℂ} {g : ℂ → ℂ} (hg : AnalyticAt ℂ g z₀) (h0 : g z₀ ≠ 0) :
    toMero z₀ g ≠ 0 :=
  fun h => h0 ((toMero_eq_zero_iff hg).mp h).self_of_nhds
private lemma toMero_zero (z₀ : ℂ) : toMero z₀ (fun _ => (0 : ℂ)) = 0 := by
  rw [toMero, dif_pos analyticAt_const]; exact map_zero _
private lemma toMero_one (z₀ : ℂ) : toMero z₀ (fun _ => (1 : ℂ)) = 1 := by
  rw [toMero, dif_pos analyticAt_const]; exact map_one _
private lemma toMero_add {z₀ : ℂ} {g h : ℂ → ℂ} (hg : AnalyticAt ℂ g z₀) (hh : AnalyticAt ℂ h z₀) :
    toMero z₀ (fun z => g z + h z) = toMero z₀ g + toMero z₀ h := by
  simp only [toMero, dif_pos (hg.fun_add hh), dif_pos hg, dif_pos hh, ← map_add]; rfl
private lemma toMero_neg {z₀ : ℂ} {g : ℂ → ℂ} (hg : AnalyticAt ℂ g z₀) : toMero z₀ (fun z => -g z) =
    -toMero z₀ g := by
  simp only [toMero, dif_pos hg.fun_neg, dif_pos hg, ← map_neg]; rfl
private lemma toMero_sub {z₀ : ℂ} {g h : ℂ → ℂ} (hg : AnalyticAt ℂ g z₀) (hh : AnalyticAt ℂ h z₀) :
    toMero z₀ (fun z => g z - h z) = toMero z₀ g - toMero z₀ h := by
  simp only [sub_eq_add_neg, toMero_add hg hh.fun_neg, toMero_neg hh]
private lemma toMero_mul {z₀ : ℂ} {g h : ℂ → ℂ} (hg : AnalyticAt ℂ g z₀) (hh : AnalyticAt ℂ h z₀) :
    toMero z₀ (fun z => g z * h z) = toMero z₀ g * toMero z₀ h := by
  simp only [toMero, dif_pos (hg.fun_mul hh), dif_pos hg, dif_pos hh, ← map_mul]; rfl
private lemma toMero_pow {z₀ : ℂ} {g : ℂ → ℂ} (hg : AnalyticAt ℂ g z₀) :
    ∀ n : ℕ, toMero z₀ (fun z => g z ^ n) = toMero z₀ g ^ n
  | 0 => toMero_one z₀
  | n + 1 => by simp [pow_succ, toMero_mul (hg.fun_pow n) hg, toMero_pow hg n]
private lemma toMero_div {z₀ : ℂ} {g h : ℂ → ℂ} (hg : AnalyticAt ℂ g z₀) (hh : AnalyticAt ℂ h z₀)
    (hh0 : h z₀ ≠ 0) : toMero z₀ (fun z => g z / h z) = toMero z₀ g / toMero z₀ h := by
  rw [eq_div_iff (toMero_ne_zero_of_eval hh hh0), ← toMero_mul (hg.fun_div hh hh0) hh]
  exact toMero_congr ((hh.continuousAt.eventually_ne hh0).mono fun _ => div_mul_cancel₀ _)
private lemma toMero_sum {ι : Type*} (z₀ : ℂ) (s : Finset ι) (f : ι → ℂ → ℂ)
    (hf : ∀ i ∈ s, AnalyticAt ℂ (f i) z₀) :
    toMero z₀ (fun z => ∑ i ∈ s, f i z) = ∑ i ∈ s, toMero z₀ (f i) := by
  induction s using Finset.cons_induction with
  | empty => exact toMero_zero z₀
  | cons a t h ih =>
    have hs : ∀ i ∈ t, AnalyticAt ℂ (f i) z₀ := fun _ m => hf _ (Finset.mem_cons_of_mem m)
    simp only [Finset.sum_cons h]; rw [toMero_add (hf a (t.mem_cons_self a))
      ((Finset.analyticAt_sum t hs).congr (Eventually.of_forall fun _ => Finset.sum_apply _ _ _)),
      ih hs]

/-- Differentiation on the holomorphic stalk `holGermSubring z₀`. -/
noncomputable def holDeriv (z₀ : ℂ) (x : holGermSubring z₀) : holGermSubring z₀ :=
  let g := x.2.choose
  let hg := x.2.choose_spec.1
  ⟨(deriv g : Filter.Germ (𝓝 z₀) ℂ), deriv g, hg.deriv, rfl⟩
private lemma holDeriv_spec {z₀ : ℂ} {g : ℂ → ℂ} (hg : AnalyticAt ℂ g z₀) : holDeriv z₀ ⟨g, g, hg,
    rfl⟩ = ⟨deriv g, deriv g, hg.deriv, rfl⟩ :=
  Subtype.ext <| Germ.coe_eq.mpr
    (Germ.coe_eq.mp (⟨(g : Germ (𝓝 z₀) ℂ), g, hg, rfl⟩ : holGermSubring z₀).2.choose_spec.2).deriv
private lemma holDeriv_isFieldDeriv (z₀ : ℂ) : IsFieldDeriv (holDeriv z₀) := by
  refine ⟨?_, ?_⟩ <;> rintro ⟨_, a, h₁, rfl⟩ ⟨_, b, h₂, rfl⟩ <;>
    have he := h₁.eventually_analyticAt.and h₂.eventually_analyticAt <;>
    [refine (holDeriv_spec (h₁.fun_add h₂)).trans ?_;
     refine (holDeriv_spec (h₁.fun_mul h₂)).trans ?_]
    <;> rw [holDeriv_spec h₁, holDeriv_spec h₂] <;> apply Subtype.ext ∘ Germ.coe_eq.mpr <;>
    [exact he.mono fun _ h => deriv_add h.1.differentiableAt h.2.differentiableAt;
     exact he.mono fun _ h => deriv_mul h.1.differentiableAt h.2.differentiableAt]

/-- Differentiation on the meromorphic stalk field `MeroGerm z₀`. -/
noncomputable def meroDeriv (z₀ : ℂ) (r : MeroGerm z₀) : MeroGerm z₀ :=
  let pair := (IsLocalization.mk'_surjective (nonZeroDivisors (holGermSubring z₀)) r).choose
  let ι := algebraMap (holGermSubring z₀) (MeroGerm z₀)
  (ι (holDeriv z₀ pair.1) * ι pair.2.1 - ι pair.1 * ι (holDeriv z₀ pair.2.1)) / (ι pair.2.1) ^ 2

/-- `meroDeriv z₀` is a field derivation on `MeroGerm z₀`. -/
lemma meroDeriv_isFieldDeriv (z₀ : ℂ) : IsFieldDeriv (meroDeriv z₀) :=
  fracDeriv_isFieldDeriv (holDeriv_isFieldDeriv z₀)
private lemma meroDeriv_toMero {z₀ : ℂ} {g : ℂ → ℂ} (hg : AnalyticAt ℂ g z₀) : meroDeriv z₀ (toMero
    z₀ g) = toMero z₀ (deriv g) := by
  simp only [toMero, dif_pos hg, dif_pos hg.deriv]
  exact (fracDeriv_of (holDeriv_isFieldDeriv z₀) _).trans (congrArg _ (holDeriv_spec hg))
private lemma meroDeriv_toMero_of_hasDerivAt {z₀ : ℂ} {g g' : ℂ → ℂ} (hg : AnalyticAt ℂ g z₀) (h :
    ∀ᶠ z in 𝓝 z₀, HasDerivAt g (g' z) z) : meroDeriv z₀ (toMero z₀ g) = toMero z₀ g' :=
  (meroDeriv_toMero hg).trans (toMero_congr (h.mono fun _ => HasDerivAt.deriv))
private lemma isPreconnected_punctured_ball (p : ℂ) {ε : ℝ} (hε : 0 < ε) :
    IsPreconnected (Metric.ball p ε \ {p}) := by
  have hc : Convex ℝ {w : ℂ | w.re < 0} := fun a (ha : a.re < 0) b (hb : b.re < 0) s t hs ht h => by
    change (s • a + t • b).re < 0; simp only [add_re, smul_re, smul_eq_mul]
    rcases eq_or_lt_of_le hs with rfl | _; · simpa [show t = 1 by linarith] using hb
    nlinarith
  suffices (fun w => p + ε * exp w) '' {w : ℂ | w.re < 0} = Metric.ball p ε \ {p} from
    this ▸ hc.isPreconnected.image _ (by fun_prop)
  ext y; refine ⟨fun ⟨w, (hw : w.re < 0), e⟩ => e ▸ ⟨?_, by simp [hε.ne']⟩, fun h => ?_⟩
  · simpa [abs_of_pos hε, Complex.norm_exp] using
      mul_lt_of_lt_one_right hε (Real.exp_lt_one_iff.mpr hw)
  have hεc : (ε : ℂ) ≠ 0 := ofReal_ne_zero.mpr hε.ne'
  have hu := div_ne_zero (sub_ne_zero.mpr h.2) hεc
  exact ⟨log ((y - p) / ε), show (log _).re < 0 from log_re _ ▸ Real.log_neg (norm_pos_iff.mpr hu)
    (by simpa [abs_of_pos hε, div_lt_one hε, dist_eq_norm] using h.1),
    by simp [exp_log hu, mul_div_cancel₀ _ hεc]⟩
private lemma isPreconnected_sdiff_isolated {U S : Set ℂ} (hUc : IsPreconnected U)
    (hiso : ∀ p ∈ U ∩ S, ∃ ε > 0, Metric.ball p ε ⊆ U ∧ Metric.ball p ε \ {p} ⊆ Sᶜ) :
    IsPreconnected (U \ S) := fun A B hAo hBo hsub hA hB => by
  classical
  open Metric in
  by_contra hno
  let ext (X : Set ℂ) := X ∪ {p ∈ U ∩ S | ∃ ε > 0, ball p ε \ {p} ⊆ (U \ S) ∩ X}
  have hext {X} (hX : IsOpen X) : IsOpen (ext X) := isOpen_iff_mem_nhds.mpr <| by
    rintro p (h | ⟨hp, ε, hε, hs⟩)
    · exact mem_of_superset (hX.mem_nhds h) fun _ => Or.inl
    · exact mem_of_superset (ball_mem_nhds p hε) fun w hw =>
        if e : w = p then e ▸ Or.inr ⟨hp, ε, hε, hs⟩ else Or.inl (hs ⟨hw, e⟩).2
  obtain ⟨w, hwU, hwA, hwB⟩ := hUc _ _ (hext hAo) (hext hBo) (fun p hp => if hS : p ∈ S then by
      obtain ⟨ε, hε, hU, hc⟩ := hiso p ⟨hp, hS⟩
      have hW : ball p ε \ {p} ⊆ U \ S := fun _ h => ⟨hU h.1, hc h⟩
      exact if mA : (_ ∩ A).Nonempty then Or.inl <| Or.inr ⟨⟨hp, hS⟩, ε, hε, fun q hq =>
        ⟨hW hq, (hsub (hW hq)).resolve_right fun hBq =>
          let ⟨z, hz, hAB⟩ := isPreconnected_punctured_ball p hε A B hAo hBo (hW.trans hsub) mA
            ⟨q, hq, hBq⟩; (hno ⟨z, hW hz, hAB⟩).elim⟩⟩
      else Or.inr <| Or.inr ⟨⟨hp, hS⟩, ε, hε, fun q hq =>
        ⟨hW hq, (hsub (hW hq)).resolve_left fun hAq => mA ⟨q, hq, hAq⟩⟩⟩
    else (hsub ⟨hp, hS⟩).imp Or.inl Or.inl)
    (let ⟨x, u, a⟩ := hA; ⟨x, u.1, Or.inl a⟩) (let ⟨x, u, b⟩ := hB; ⟨x, u.1, Or.inl b⟩)
  by_cases hwS : w ∈ S
  · obtain ⟨ε, hε, hU, hc⟩ := hiso w ⟨hwU, hwS⟩
    obtain ⟨q, ⟨⟨qA, qB⟩, qb⟩, qw⟩ := ((eventually_nhdsWithin_of_eventually_nhds (s := {w}ᶜ) <|
      Filter.inter_mem (((hext hAo).inter (hext hBo)).mem_nhds ⟨hwA, hwB⟩)
        (ball_mem_nhds w hε)).and self_mem_nhdsWithin).exists
    exact hno ⟨q, ⟨hU qb, hc ⟨qb, qw⟩⟩, qA.resolve_right (hc ⟨qb, qw⟩ ·.1.2),
      qB.resolve_right (hc ⟨qb, qw⟩ ·.1.2)⟩
  · exact hno ⟨w, ⟨hwU, hwS⟩, hwA.resolve_right (hwS ·.1.2), hwB.resolve_right (hwS ·.1.2)⟩
private lemma isPreconnected_sdiff_finset {U : Set ℂ} (hUo : IsOpen U) (hUc : IsPreconnected U) (F :
    Finset ℂ) : IsPreconnected (U \ (F : Set ℂ)) :=
  isPreconnected_sdiff_isolated hUc fun p ⟨hpU, _⟩ => by
    obtain ⟨ε, hε, hs⟩ := Metric.isOpen_iff.mp (hUo.sdiff (F.erase p).finite_toSet.isClosed) p
      ⟨hpU, by simp⟩
    exact ⟨ε, hε, fun _ hw => (hs hw).1, fun _ ⟨hw, hne⟩ hF =>
      (hs hw).2 (Finset.mem_erase.mpr ⟨hne, hF⟩)⟩

/-- Elements of `MeroGerm z₀` with zero `meroDeriv` are constant germs. -/
lemma meroDeriv_eq_zero_iff (z₀ : ℂ) (r : MeroGerm z₀) :
    meroDeriv z₀ r = 0 ↔ ∃ c : ℂ, r = toMero z₀ (fun _ => c) := by
  refine ⟨fun hr => ?_, fun ⟨c, e⟩ => by rw [e, meroDeriv_toMero_of_hasDerivAt analyticAt_const
    (Eventually.of_forall fun _ => hasDerivAt_const _ c), toMero_zero]⟩
  let G := holGermSubring z₀; let ι := algebraMap G (MeroGerm z₀)
  have hinj := IsFractionRing.injective G (MeroGerm z₀)
  obtain ⟨⟨A, B⟩, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors G) r
  have hB0 := mem_nonZeroDivisors_iff_ne_zero.mp B.2
  have hιB : ι B.1 ≠ 0 := fun h => hB0 (hinj (h.trans (map_zero _).symm))
  dsimp only at hr ⊢; rw [IsFractionRing.mk'_eq_div] at hr ⊢
  rw [show meroDeriv z₀ (ι A / ι B.1) =
      (ι (holDeriv z₀ A) * ι B.1 - ι A * ι (holDeriv z₀ B.1)) / ι B.1 ^ 2
      from fracDeriv_div (holDeriv_isFieldDeriv z₀) A B.1 hB0,
    div_eq_zero_iff, ← map_mul, ← map_mul, ← map_sub] at hr
  have hnum := hinj ((hr.resolve_right (pow_ne_zero 2 hιB)).trans (map_zero _).symm)
  rcases A with ⟨_, a, ha, rfl⟩; rcases B with ⟨⟨_, b, hb, rfl⟩, _⟩
  rw [holDeriv_spec ha, holDeriv_spec hb] at hnum
  obtain ⟨δ, hδ, hb0⟩ := Metric.eventually_nhds_iff.mp <| eventually_nhdsWithin_iff.mp <|
    (eventually_nhdsWithin_of_eventually_nhds (ha.eventually_analyticAt.and
      (hb.eventually_analyticAt.and (Germ.coe_eq.mp (congrArg Subtype.val hnum))))).and <|
      hb.eventually_eq_zero_or_eventually_ne_zero.resolve_left
        (hB0 ∘ Subtype.ext ∘ Germ.coe_eq.mpr)
  open Metric in
  have hd {z} (hz : z ∈ ball z₀ δ \ {z₀}) : HasDerivAt (fun w => a w / b w) 0 z := by
    obtain ⟨⟨az, bz, hq : deriv a z * b z - a z * deriv b z = 0⟩, bn⟩ := hb0 hz.1 hz.2
    have h := az.differentiableAt.hasDerivAt.div bz.differentiableAt.hasDerivAt bn
    rwa [hq, zero_div] at h
  set z₁ := z₀ + (δ / 2 : ℝ)
  have hz₁ : z₁ ∈ ball z₀ δ \ {z₀} :=
    ⟨by simp [z₁, abs_of_pos hδ, half_lt_self hδ], by simp [z₁, hδ.ne']⟩
  let c := a z₁ / b z₁
  have hW : ∀ᶠ z in 𝓝[≠] z₀, a z = c * b z :=
    (eventually_mem_nhdsWithin.and (eventually_nhdsWithin_of_eventually_nhds
      (ball_mem_nhds z₀ hδ))).mono fun _ ⟨n, m⟩ => (div_eq_iff (hb0 m n).2).mp <|
        (isOpen_ball.sdiff isClosed_singleton).is_const_of_deriv_eq_zero
          (isPreconnected_punctured_ball z₀ hδ)
          (fun _ h => (hd h).differentiableAt.differentiableWithinAt) (fun _ h => (hd h).deriv)
          ⟨m, n⟩ hz₁
  have heq : a =ᶠ[𝓝 z₀] fun z => c * b z := (eventually_nhdsWithin_iff.mp hW).mono fun z h =>
    if e : z = z₀ then e ▸ tendsto_nhds_unique_of_eventuallyEq (l := 𝓝[≠] z₀)
      (ha.continuousAt.mono_left inf_le_left)
      ((continuousAt_const.mul hb.continuousAt).mono_left inf_le_left) hW else h e
  refine ⟨c, (div_eq_iff hιB).mpr ?_⟩
  simpa only [toMero, dif_pos ha, dif_pos hb] using
    (toMero_congr heq).trans (toMero_mul analyticAt_const hb)

/-- Rational germ subfield `ℂ(z) ≤ MeroGerm z₀`. -/
noncomputable def ratSubfield (z₀ : ℂ) : Subfield (MeroGerm z₀) :=
  Subfield.closure (Set.range (fun c : ℂ => toMero z₀ (fun _ => c)) ∪ {toMero z₀ (fun z => z)})
private lemma const_mem_ratSubfield (z₀ : ℂ) (c : ℂ) : toMero z₀ (fun _ => c) ∈ ratSubfield z₀ :=
  Subfield.subset_closure (Or.inl ⟨c, rfl⟩)
private lemma id_mem_ratSubfield (z₀ : ℂ) : toMero z₀ (fun z => z) ∈ ratSubfield z₀ :=
  Subfield.subset_closure (Or.inr rfl)
private lemma ratSubfield_const (z₀ : ℂ) : ∀ r : MeroGerm z₀, meroDeriv z₀ r = 0 → r ∈ ratSubfield
    z₀ :=
  fun r hr => let ⟨c, e⟩ := (meroDeriv_eq_zero_iff z₀ r).mp hr; e ▸ const_mem_ratSubfield z₀ c

/-- `ratSubfield z₀` is closed under `meroDeriv z₀`. -/
lemma ratSubfield_isDiffSubfield (z₀ : ℂ) : IsDiffSubfield (meroDeriv z₀) (ratSubfield z₀) :=
  isDiffSubfield_closure (meroDeriv_isFieldDeriv z₀) <| by
    rintro _ (⟨c, rfl⟩ | rfl)
    · rw [(meroDeriv_eq_zero_iff z₀ _).mpr ⟨c, rfl⟩]; exact Subfield.zero_mem _
    · rw [meroDeriv_toMero_of_hasDerivAt (g := fun z => z) analyticAt_id
        (Eventually.of_forall hasDerivAt_id)]
      exact const_mem_ratSubfield z₀ 1
private lemma poly_mem_ratSubfield (z₀ : ℂ) (P : ℂ[X]) : toMero z₀ (fun z => eval z P) ∈ ratSubfield
    z₀ :=
  P.induction_on' (fun p q hp hq => by
    simpa only [eval_add, toMero_add (poly_analyticAt p z₀) (poly_analyticAt q z₀)] using
      (ratSubfield z₀).add_mem hp hq) fun n a => by
    have hid : AnalyticAt ℂ (fun z : ℂ => z) z₀ := analyticAt_id
    simp only [eval_monomial, toMero_mul analyticAt_const (hid.fun_pow n), toMero_pow hid]
    exact (ratSubfield z₀).mul_mem (const_mem_ratSubfield z₀ a)
      (pow_mem (id_mem_ratSubfield z₀) n)
private lemma toMero_poly_eq_zero_iff (z₀ : ℂ) (P : ℂ[X]) : toMero z₀ (fun z => eval z P) = 0 ↔ P =
    0 :=
  ⟨fun h => Polynomial.funext fun z => (eval_zero (x := z)).symm ▸
    AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero (fun w _ => poly_analyticAt P w)
      isPreconnected_univ (mem_univ z₀) ((toMero_eq_zero_iff (poly_analyticAt P z₀)).mp h)
      (mem_univ z), fun h => by simp [h, toMero_zero]⟩
private lemma mem_ratSubfield_iff (z₀ : ℂ) (r : MeroGerm z₀) : r ∈ ratSubfield z₀ ↔ ∃ P Q : ℂ[X], Q
    ≠ 0 ∧ r = toMero z₀ (fun z => eval z P) / toMero z₀ (fun z => eval z Q) := by
  refine ⟨fun hr => ?_, fun ⟨P, Q, _, e⟩ =>
    e ▸ (ratSubfield z₀).div_mem (poly_mem_ratSubfield z₀ P) (poly_mem_ratSubfield z₀ Q)⟩
  let ev : ℂ[X] →+* MeroGerm z₀ := ⟨⟨⟨fun P => toMero z₀ (eval · P), by simpa using toMero_one z₀⟩,
    fun P Q => by simpa [eval_mul] using toMero_mul (poly_analyticAt P z₀) (poly_analyticAt Q z₀)⟩,
    by simpa using toMero_zero z₀,
    fun P Q => by simpa [eval_add] using toMero_add (poly_analyticAt P z₀) (poly_analyticAt Q z₀)⟩
  let φ : FractionRing ℂ[X] →+* MeroGerm z₀ := IsLocalization.lift fun y => Ne.isUnit
    fun h : ev y.1 = 0 => mem_nonZeroDivisors_iff_ne_zero.mp y.2
      ((toMero_poly_eq_zero_iff z₀ y.1).mp h)
  obtain ⟨q, rfl⟩ : r ∈ φ.fieldRange := Subfield.closure_le.mpr (by
    rintro _ (⟨c, rfl⟩ | rfl) <;> [exact ⟨algebraMap ℂ[X] _ (C c), by simp [φ, ev]⟩;
      exact ⟨algebraMap ℂ[X] _ X, by simp [φ, ev]⟩]) hr
  obtain ⟨⟨P, Q, hQ⟩, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors ℂ[X]) q
  exact ⟨P, Q, mem_nonZeroDivisors_iff_ne_zero.mp hQ, by simp [IsFractionRing.mk'_eq_div, φ, ev]⟩
private lemma meroDeriv_poly (z₀ : ℂ) (P : ℂ[X]) : meroDeriv z₀ (toMero z₀ (fun z => eval z P)) =
    toMero z₀ (fun z => eval z (derivative P)) :=
  meroDeriv_toMero_of_hasDerivAt (poly_analyticAt P z₀) (Eventually.of_forall P.hasDerivAt)

/-- Analytic germ at `z₀` lying in a Liouville tower over `ratSubfield z₀`. -/
def IsLiouvilleAt (g : ℂ → ℂ) (z₀ : ℂ) : Prop :=
  AnalyticAt ℂ g z₀ ∧
    ∃ L : Subfield (MeroGerm z₀), IsElemTower (meroDeriv z₀) (ratSubfield z₀) L ∧ toMero z₀ g ∈ L

/-- Liouville-elementary germ at `0` via analytic continuation. -/
def IsLiouvilleElementary (g : ℂ → ℂ) : Prop :=
  ∃ h : ℂ → ℂ, h =ᶠ[𝓝 0] g ∧
    ∃ U : Set ℂ, IsOpen U ∧ IsPreconnected U ∧ (0 : ℂ) ∈ U ∧
      AnalyticOnNhd ℂ h U ∧ ∃ z₁ ∈ U, IsLiouvilleAt h z₁
private lemma isLiouvilleAt_congr {g h : ℂ → ℂ} {z₀ : ℂ} (hg : IsLiouvilleAt g z₀) (heq : g =ᶠ[𝓝 z₀]
    h) : IsLiouvilleAt h z₀ :=
  ⟨hg.1.congr heq, let ⟨L, hL, hm⟩ := hg.2; ⟨L, hL, toMero_congr heq ▸ hm⟩⟩
private lemma isLiouvilleAt_const (c : ℂ) (z₀ : ℂ) : IsLiouvilleAt (fun _ => c) z₀ :=
  ⟨analyticAt_const, _, .refl (ratSubfield_isDiffSubfield z₀), const_mem_ratSubfield z₀ c⟩
private lemma isLiouvilleAt_deriv {g : ℂ → ℂ} {z₀ : ℂ} (hg : IsLiouvilleAt g z₀) : IsLiouvilleAt
    (deriv g) z₀ :=
  let ⟨ha, L, hL, hm⟩ := hg
  ⟨ha.deriv, L, hL, meroDeriv_toMero ha ▸
    (isElemTower_diffSubfield (meroDeriv_isFieldDeriv z₀) hL).2 _ hm⟩
private lemma tower_sup {z₀ : ℂ} {L₁ L₂ : Subfield (MeroGerm z₀)} (h₁ : IsElemTower (meroDeriv z₀)
    (ratSubfield z₀) L₁) (h₂ : IsElemTower (meroDeriv z₀) (ratSubfield z₀) L₂) : IsElemTower
    (meroDeriv z₀) (ratSubfield z₀) (L₁ ⊔ L₂) :=
  h₁.trans (isElemTower_sup_right (meroDeriv_isFieldDeriv z₀) (ratSubfield_const z₀)
    (isElemTower_le h₁) (isElemTower_diffSubfield (meroDeriv_isFieldDeriv z₀) h₁).2 h₂)
private lemma isLiouvilleAt_op {g h : ℂ → ℂ} {z₀ : ℂ} (o : ℂ → ℂ → ℂ) (hg : IsLiouvilleAt g z₀)
    (hh : IsLiouvilleAt h z₀) (ha : AnalyticAt ℂ (fun z => o (g z) (h z)) z₀)
    (hm : ∀ {L : Subfield (MeroGerm z₀)}, toMero z₀ g ∈ L → toMero z₀ h ∈ L →
      toMero z₀ (fun z => o (g z) (h z)) ∈ L) : IsLiouvilleAt (fun z => o (g z) (h z)) z₀ :=
  let ⟨_, L, t₁, m₁⟩ := hg; let ⟨_, _, t₂, m₂⟩ := hh
  ⟨ha, _, tower_sup t₁ t₂, hm (le_sup_left (a := L) m₁) (le_sup_right (a := L) m₂)⟩
private lemma isLiouvilleAt_add {g h : ℂ → ℂ} {z₀ : ℂ} (hg : IsLiouvilleAt g z₀)
    (hh : IsLiouvilleAt h z₀) : IsLiouvilleAt (fun z => g z + h z) z₀ :=
  isLiouvilleAt_op _ hg hh (hg.1.add hh.1) fun a b => toMero_add hg.1 hh.1 ▸ add_mem a b
private lemma isLiouvilleAt_sub {g h : ℂ → ℂ} {z₀ : ℂ} (hg : IsLiouvilleAt g z₀)
    (hh : IsLiouvilleAt h z₀) : IsLiouvilleAt (fun z => g z - h z) z₀ :=
  isLiouvilleAt_op _ hg hh (hg.1.sub hh.1) fun a b => toMero_sub hg.1 hh.1 ▸ sub_mem a b
private lemma isLiouvilleAt_mul {g h : ℂ → ℂ} {z₀ : ℂ} (hg : IsLiouvilleAt g z₀)
    (hh : IsLiouvilleAt h z₀) : IsLiouvilleAt (fun z => g z * h z) z₀ :=
  isLiouvilleAt_op _ hg hh (hg.1.mul hh.1) fun a b => toMero_mul hg.1 hh.1 ▸ mul_mem a b
private lemma isLiouvilleAt_div {g h : ℂ → ℂ} {z₀ : ℂ} (hg : IsLiouvilleAt g z₀)
    (hh : IsLiouvilleAt h z₀) (h0 : h z₀ ≠ 0) : IsLiouvilleAt (fun z => g z / h z) z₀ :=
  isLiouvilleAt_op _ hg hh (hg.1.div hh.1 h0) fun a b => toMero_div hg.1 hh.1 h0 ▸ div_mem a b
private lemma tower_ext {z : ℂ} {K : Subfield (MeroGerm z)} {θ : MeroGerm z} (t : IsElemTower
    (meroDeriv z) (ratSubfield z) K) (s : IsDiffSubfield (meroDeriv z) K → (∀ x ∈ Subfield.closure
    ((K : Set _) ∪ {θ}), meroDeriv z x = 0 → x ∈ K) → IsElemTower (meroDeriv z) K (Subfield.closure
    ((K : Set _) ∪ {θ}))) : IsElemTower (meroDeriv z) (ratSubfield z) (Subfield.closure ((K : Set _)
    ∪ {θ})) :=
  t.trans <| s (isElemTower_diffSubfield (meroDeriv_isFieldDeriv z) t).2
    fun _ _ h => isElemTower_le t (ratSubfield_const z _ h)
private lemma tower_ext_alg {z : ℂ} {K : Subfield (MeroGerm z)} {θ : MeroGerm z} (t : IsElemTower
    (meroDeriv z) (ratSubfield z) K) (h : ∃ P : K[X], P ≠ 0 ∧ eval₂ K.subtype θ P = 0) : IsElemTower
    (meroDeriv z) (ratSubfield z) (Subfield.closure ((K : Set _) ∪ {θ})) :=
  tower_ext t fun d c => .step_alg d θ rfl
    (isDiffSubfield_of_alg (meroDeriv_isFieldDeriv z) d h) c h

/-- Every `IsElementaryAt` germ satisfies `IsLiouvilleAt`. -/
theorem isElementaryAt_isLiouvilleAt {g : ℂ → ℂ} {z₀ : ℂ} (hg : IsElementaryAt g z₀) :
    IsLiouvilleAt g z₀ := by
  open Subfield in
  have hcp {f w₀} (hf : IsElementaryAt f w₀) : ∀ {u z}, u z = w₀ → IsLiouvilleAt u z →
      IsLiouvilleAt (fun w => f (u w)) z := by
    induction hf with
    | const c => exact fun _ _ => isLiouvilleAt_const c _
    | id => exact fun _ h => h
    | exp =>
      rintro u z _ ⟨ua, _, t, m⟩; have he := analyticAt_cexp.comp (f := u) ua
      have h0 := toMero_ne_zero_of_eval he (exp_ne_zero _)
      refine ⟨he, _, tower_ext t fun d c => .step_exp d _ _ rfl c m h0 ((div_eq_iff h0).mpr ?_),
        subset_closure (Or.inr rfl)⟩
      rw [meroDeriv_toMero ua, meroDeriv_toMero_of_hasDerivAt he (ua.eventually_analyticAt.mono
        fun _ h => h.differentiableAt.hasDerivAt.cexp), ← toMero_mul ua.deriv he]
      exact toMero_congr (Eventually.of_forall fun _ => mul_comm _ _)
    | @log _ hw =>
      rintro u z rfl ⟨ua, _, t, m⟩
      have hl := (analyticAt_clog hw).comp (f := u) ua; have h0 := slitPlane_ne_zero hw
      refine ⟨hl, _, tower_ext t fun d c => .step_log d _ _ rfl c m (toMero_ne_zero_of_eval ua h0)
        ?_, subset_closure (Or.inr rfl)⟩
      rw [meroDeriv_toMero ua, ← toMero_div ua.deriv ua h0]
      exact meroDeriv_toMero_of_hasDerivAt hl ((ua.eventually_analyticAt.and
        (ua.continuousAt (isOpen_slitPlane.mem_nhds hw))).mono
        fun _ h => h.1.differentiableAt.hasDerivAt.clog h.2)
    | add _ _ a b => exact fun e h => isLiouvilleAt_add (a e h) (b e h)
    | sub _ _ a b => exact fun e h => isLiouvilleAt_sub (a e h) (b e h)
    | mul _ _ a b => exact fun e h => isLiouvilleAt_mul (a e h) (b e h)
    | div _ _ h0 a b => exact fun e h => isLiouvilleAt_div (a e h) (b e h) (e.symm ▸ h0)
    | comp _ _ a b => exact fun e h => a (congrArg _ e) (b e h)
    | congr _ he ih => exact fun e h => isLiouvilleAt_congr (ih e h) (h.1.continuousAt (e ▸ he))
  exact hcp hg rfl ⟨analyticAt_id, _, .refl (ratSubfield_isDiffSubfield z₀), id_mem_ratSubfield z₀⟩

/-- Every `IsElementaryAnalytic` germ is `IsLiouvilleElementary`. -/
theorem isElementaryAnalytic_isLiouville {g : ℂ → ℂ} (hg : IsElementaryAnalytic g) :
    IsLiouvilleElementary g :=
  let ⟨h, he, U, ho, hc, h0, ha, z₁, hz, hl⟩ := hg
  ⟨h, he, U, ho, hc, h0, ha, z₁, hz, isElementaryAt_isLiouvilleAt hl⟩
private lemma exists_meroGerm_shift (z₁ : ℂ) : ∃ gm : MeroGerm z₁ → ∀ z, MeroGerm z, (∀ {a},
    AnalyticAt ℂ a z₁ → ∀ᶠ z in 𝓝[≠] z₁, gm (toMero z₁ a) z = toMero z a) ∧ (∀ x y, ∀ᶠ z in 𝓝[≠] z₁,
    gm (x + y) z = gm x z + gm y z) ∧ (∀ x y, ∀ᶠ z in 𝓝[≠] z₁, gm (x * y) z = gm x z * gm y z) ∧ (∀
    x, ∀ᶠ z in 𝓝[≠] z₁, gm (meroDeriv z₁ x) z = meroDeriv z (gm x z)) := by
  let G := holGermSubring z₁; let ι := algebraMap G (MeroGerm z₁)
  have hι : Function.Injective ι := IsFractionRing.injective _ _
  have ιNe {b} (hb : b ≠ 0) : ι b ≠ 0 := fun e => hb (hι (e.trans (map_zero ι).symm))
  let hTo (f : G) (z : ℂ) := toMero z f.2.choose; have hSp (f : G) := f.2.choose_spec
  have hEq {f : G} {a : ℂ → ℂ} (e : (a : Germ (𝓝 z₁) ℂ) = f.1) :
      ∀ᶠ z in 𝓝[≠] z₁, hTo f z = toMero z a :=
    (eventually_nhdsWithin_of_eventually_nhds
      (Germ.coe_eq.mp ((hSp f).2.trans e.symm)).eventually_nhds).mono fun _ => toMero_congr
  have hAn (f : G) : ∀ᶠ z in 𝓝[≠] z₁, AnalyticAt ℂ f.2.choose z :=
    eventually_nhdsWithin_of_eventually_nhds (hSp f).1.eventually_analyticAt
  have hNe {f : G} (hf : f ≠ 0) : ∀ᶠ z in 𝓝[≠] z₁, hTo f z ≠ 0 :=
    ((hAn f).and ((hSp f).1.eventually_eq_zero_or_eventually_ne_zero.resolve_left fun e =>
      hf (Subtype.ext ((hSp f).2.symm.trans (Germ.coe_eq.mpr e))))).mono
      fun _ h => toMero_ne_zero_of_eval h.1 h.2
  have hOp (c : ℂ → ℂ → ℂ) (m : ∀ z, MeroGerm z → MeroGerm z → MeroGerm z) (f g r : G)
      (hc : ((fun z => c (f.2.choose z) (g.2.choose z)) : Germ (𝓝 z₁) ℂ) = r.1)
      (hm : ∀ {z a b}, AnalyticAt ℂ a z → AnalyticAt ℂ b z →
        toMero z (fun w => c (a w) (b w)) = m z (toMero z a) (toMero z b)) :
      ∀ᶠ z in 𝓝[≠] z₁, hTo r z = m z (hTo f z) (hTo g z) :=
    ((hEq hc).and ((hAn f).and (hAn g))).mono fun _ ⟨e, a, b⟩ => e.trans (hm a b)
  have hAdd (f g) := hOp _ _ f g (f + g) (congrArg₂ (· + ·) (hSp f).2 (hSp g).2) toMero_add
  have hSub (f g) := hOp _ _ f g (f - g) (congrArg₂ (· - ·) (hSp f).2 (hSp g).2) toMero_sub
  have hMul (f g) := hOp _ _ f g (f * g) (congrArg₂ (· * ·) (hSp f).2 (hSp g).2) toMero_mul
  let rp (x : MeroGerm z₁) := (IsLocalization.mk'_surjective (nonZeroDivisors G) x).choose
  have rp0 (x) : (rp x).2.1 ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp (rp x).2.2
  have rpE (x) : x = ι (rp x).1 / ι (rp x).2.1 :=
    (IsLocalization.mk'_surjective _ x).choose_spec.symm.trans (IsFractionRing.mk'_eq_div _)
  let gm (x : MeroGerm z₁) (z : ℂ) := hTo (rp x).1 z / hTo (rp x).2.1 z
  have gmQ (x a b) (hb : b ≠ 0) (hx : x = ι a / ι b) :
      ∀ᶠ z in 𝓝[≠] z₁, gm x z = hTo a z / hTo b z := by
    have hc := hι (by simpa only [← map_mul] using
      (div_eq_div_iff (ιNe (rp0 x)) (ιNe hb)).mp ((rpE x).symm.trans hx))
    filter_upwards [hMul (rp x).1 b, hMul a (rp x).2.1, hNe (rp0 x), hNe hb] with _ p q u v
    exact (div_eq_div_iff u v).mpr (by rw [← p, hc, q])
  refine ⟨gm, fun {a} ha => ?_, fun x y => ?_, fun x y => ?_, fun x => ?_⟩
  · filter_upwards [gmQ (toMero z₁ a) ⟨a, a, ha, rfl⟩ 1 one_ne_zero
        (by simp only [toMero, dif_pos ha, map_one, div_one]; rfl),
      hEq (f := ⟨a, a, ha, rfl⟩) (a := a) rfl, hEq (f := 1) (a := fun _ => 1) rfl] with _ e p q
    rw [e, p, q, toMero_one, div_one]
  · set p := rp x; set q := rp y
    filter_upwards [gmQ (x + y) (p.1 * q.2.1 + p.2.1 * q.1) (p.2.1 * q.2.1)
      (mul_ne_zero (rp0 x) (rp0 y)) (by
        conv_lhs => rw [rpE x, rpE y]
        rw [div_add_div _ _ (ιNe (rp0 x)) (ιNe (rp0 y))]; simp only [map_add, map_mul, p, q]),
      hAdd _ _, hMul p.1 _, hMul _ q.1, hMul p.2.1 _, hNe (rp0 x), hNe (rp0 y)]
      with _ e a s t r u v; rw [e, a, s, t, r, ← div_add_div _ _ u v]
  · set p := rp x; set q := rp y
    filter_upwards [gmQ (x * y) (p.1 * q.1) (p.2.1 * q.2.1) (mul_ne_zero (rp0 x) (rp0 y)) (by
        conv_lhs => rw [rpE x, rpE y]
        rw [div_mul_div_comm, ← map_mul, ← map_mul]),
      hMul p.1 _, hMul p.2.1 _] with _ e s t; rw [e, s, t, div_mul_div_comm]
  · have hD (f) : ∀ᶠ z in 𝓝[≠] z₁, hTo (holDeriv z₁ f) z = meroDeriv z (hTo f z) :=
      ((hEq (f := holDeriv z₁ f) (a := deriv f.2.choose) rfl).and (hAn f)).mono
        fun _ h => h.1.trans (meroDeriv_toMero h.2).symm
    set a := (rp x).1; set b := (rp x).2.1
    filter_upwards [gmQ (meroDeriv z₁ x) (holDeriv z₁ a * b - a * holDeriv z₁ b) (b * b)
      (mul_ne_zero (rp0 x) (rp0 x)) (by
        conv_lhs => rw [rpE x]
        exact (show meroDeriv z₁ (ι a / ι b) =
            (ι (holDeriv z₁ a) * ι b - ι a * ι (holDeriv z₁ b)) / ι b ^ 2
            from fracDeriv_div (holDeriv_isFieldDeriv z₁) a b (rp0 x)).trans
          (by simp only [sq, map_sub, map_mul])), hSub _ _, hMul (holDeriv z₁ a) b,
      hMul a (holDeriv z₁ b), hMul b b, hD a, hD b] with _ e s p q r da db
    rw [e, s, p, q, r, da, db, ← sq, ← (meroDeriv_isFieldDeriv _).map_div]
private lemma meroGerm_shift_closure {z₁ : ℂ} {gm : MeroGerm z₁ → ∀ z, MeroGerm z}
    (h0 : ∀ᶠ z in 𝓝[≠] z₁, gm 0 z = 0) (h1 : ∀ᶠ z in 𝓝[≠] z₁, gm 1 z = 1)
    (hA : ∀ x y, ∀ᶠ z in 𝓝[≠] z₁, gm (x + y) z = gm x z + gm y z)
    (hM : ∀ x y, ∀ᶠ z in 𝓝[≠] z₁, gm (x * y) z = gm x z * gm y z)
    {s : Set (MeroGerm z₁)} {L : ∀ z, Subfield (MeroGerm z)}
    (hs : ∀ x ∈ s, ∀ᶠ z in 𝓝[≠] z₁, gm x z ∈ L z) :
    ∀ x ∈ Subfield.closure s, ∀ᶠ z in 𝓝[≠] z₁, gm x z ∈ L z :=
  Subfield.closure_le (t := {
    carrier := {x | ∀ᶠ z in 𝓝[≠] z₁, gm x z ∈ L z}
    zero_mem' := h0.mono fun _ e => e.symm ▸ (L _).zero_mem
    one_mem' := h1.mono fun _ e => e.symm ▸ (L _).one_mem
    add_mem' := fun a b => by
      filter_upwards [a, b, hA _ _] with _ a b e; exact e.symm ▸ (L _).add_mem a b
    mul_mem' := fun a b => by
      filter_upwards [a, b, hM _ _] with _ a b e; exact e.symm ▸ (L _).mul_mem a b
    neg_mem' := fun {x} a => by
      filter_upwards [a, hA x (-x), h0] with _ a e f
      exact eq_neg_of_add_eq_zero_right ((add_neg_cancel x ▸ e).symm.trans f) ▸ (L _).neg_mem a
    inv_mem' := fun {x} a => by
      by_cases hx : x = 0
      · rw [hx, inv_zero]; exact h0.mono fun _ e => e.symm ▸ (L _).zero_mem
      · filter_upwards [a, hM x⁻¹ x, h1] with _ a e f
        have h : gm x⁻¹ _ * gm x _ = 1 := (inv_mul_cancel₀ hx ▸ e).symm.trans f
        rw [(eq_div_iff (right_ne_zero_of_mul_eq_one h)).mpr h, one_div]
        exact (L _).inv_mem a }).mpr hs
private lemma isLiouvilleAt_eventually {h : ℂ → ℂ} {z₁ : ℂ} (hh : IsLiouvilleAt h z₁) :
    ∀ᶠ z in 𝓝 z₁, IsLiouvilleAt h z := by
  obtain ⟨gm, gmOf, gmAdd, gmMul, gmD⟩ := exists_meroGerm_shift z₁
  have h0 : ∀ᶠ z in 𝓝[≠] z₁, gm 0 z = 0 := by
    simpa only [toMero_zero] using gmOf (a := fun _ => 0) analyticAt_const
  have h1 : ∀ᶠ z in 𝓝[≠] z₁, gm 1 z = 1 := by
    simpa only [toMero_one] using gmOf (a := fun _ => 1) analyticAt_const
  have gmNe {x} (hx : x ≠ 0) : ∀ᶠ z in 𝓝[≠] z₁, gm x z ≠ 0 :=
    ((gmMul x x⁻¹).and h1).mono fun _ ⟨e, f⟩ h =>
      one_ne_zero (by rw [← f, ← mul_inv_cancel₀ hx, e, h, zero_mul])
  have gmDiv (x) {y} (hy : y ≠ 0) : ∀ᶠ z in 𝓝[≠] z₁, gm (x / y) z = gm x z / gm y z :=
    ((gmMul (x / y) y).and (gmNe hy)).mono fun _ ⟨m, n⟩ =>
      (eq_div_iff n).mpr (by rw [← m, div_mul_cancel₀ _ hy])
  open Subfield in
  let ok (K : Subfield (MeroGerm z₁)) := ∃ Kz : ∀ z, Subfield (MeroGerm z),
    (∀ᶠ z in 𝓝[≠] z₁, IsElemTower (meroDeriv z) (ratSubfield z) (Kz z)) ∧
      ∀ x ∈ K, ∀ᶠ z in 𝓝[≠] z₁, gm x z ∈ Kz z
  have hcl {K : Subfield (MeroGerm z₁)} (θ) {Kz : ∀ z, Subfield (MeroGerm z)}
      (hK : ∀ x ∈ K, ∀ᶠ z in 𝓝[≠] z₁, gm x z ∈ Kz z) :
      ∀ x ∈ Subfield.closure ((K : Set _) ∪ {θ}),
        ∀ᶠ z in 𝓝[≠] z₁, gm x z ∈ Subfield.closure ((Kz z : Set _) ∪ {gm θ z}) :=
    meroGerm_shift_closure h0 h1 gmAdd gmMul <| by
      rintro x (m | rfl)
      · exact (hK x m).mono fun _ h => subset_closure (Or.inl h)
      · exact Eventually.of_forall fun _ => subset_closure (Or.inr rfl)
  have hstep {K L} (ht : IsElemTower (meroDeriv z₁) K L) : ok K → ok L := by
    induction ht with
    | refl => exact id
    | trans _ _ h1 h2 => exact h2 ∘ h1
    | @step_alg K _ _ θ hL _ _ halg =>
      rintro ⟨Kz, hKz, hK⟩; subst hL; obtain ⟨P, hP0, hPev⟩ := halg
      have hpw (k) : ∀ᶠ z in 𝓝[≠] z₁, gm (θ ^ k) z = gm θ z ^ k :=
        Nat.rec (by simpa only [pow_zero] using h1) (fun k ih =>
          ((gmMul θ (θ ^ k)).and ih).mono fun _ ⟨e, i⟩ => by rw [pow_succ', e, i, pow_succ']) k
      have hEv (Q : K[X]) : ∀ᶠ z in 𝓝[≠] z₁, ∃ R : (Kz z)[X],
          (R.coeff P.natDegree).1 = gm (Q.coeff P.natDegree).1 z ∧
            eval₂ (Kz z).subtype (gm θ z) R = gm (eval₂ K.subtype θ Q) z :=
        Q.induction_on' (fun p q hp hq => by
          filter_upwards [hp, hq, gmAdd (p.coeff P.natDegree).1 (q.coeff P.natDegree).1,
            gmAdd (eval₂ K.subtype θ p) (eval₂ K.subtype θ q)] with _ ⟨a, ca, ea⟩ ⟨b, cb, eb⟩ c e
          exact ⟨a + b, by rw [coeff_add, coeff_add, Subfield.coe_add, Subfield.coe_add, ca, cb, c],
            by rw [eval₂_add, eval₂_add, ea, eb, e]⟩) fun k a => by
          filter_upwards [hK a.1 a.2, gmMul a.1 (θ ^ k), hpw k, h0] with _ m e w e0
          refine ⟨monomial k ⟨_, m⟩, ?_, by
            rw [eval₂_monomial, eval₂_monomial]; exact (e.trans (congrArg (gm a.1 _ * ·) w)).symm⟩
          rw [coeff_monomial, coeff_monomial]; split_ifs <;> [rfl; exact e0.symm]
      refine ⟨_, ?_, hcl θ hK⟩
      filter_upwards [hKz, hEv P, gmNe fun h => leadingCoeff_ne_zero.mpr hP0 (Subtype.ext h), h0]
        with z t ⟨R, rc, re⟩ hlc e0
      exact tower_ext_alg t ⟨R, fun e => hlc (by rw [leadingCoeff, ← rc, e, coeff_zero]; rfl),
        by rw [re, hPev, e0]⟩
    | step_log _ θ u hL _ hu hu0 hθ =>
      rintro ⟨Kz, hKz, hK⟩; subst hL; refine ⟨_, ?_, hcl θ hK⟩
      filter_upwards [hKz, hK u hu, gmNe hu0, gmD θ, gmD u, gmDiv (meroDeriv z₁ u) hu0]
        with z t m uz dθ du dv
      exact tower_ext t fun d c => .step_log d _ _ rfl c m uz (by rw [← dθ, hθ, dv, du])
    | step_exp _ θ u hL _ hu hθ0 hθ =>
      rintro ⟨Kz, hKz, hK⟩; subst hL; refine ⟨_, ?_, hcl θ hK⟩
      filter_upwards [hKz, hK u hu, gmNe hθ0, gmD θ, gmD u, gmDiv (meroDeriv z₁ θ) hθ0]
        with z t m θz dθ du dv
      exact tower_ext t fun d c => .step_exp d _ _ rfl c m θz (by rw [← du, ← hθ, dv, dθ])
  obtain ⟨hha, L, hL, hm⟩ := hh
  obtain ⟨Lz, hLz, hLm⟩ := hstep hL ⟨ratSubfield,
    Eventually.of_forall fun z => .refl (ratSubfield_isDiffSubfield z), fun x hx => by
      obtain ⟨P, Q, hQ, rfl⟩ := (mem_ratSubfield_iff z₁ x).mp hx
      filter_upwards [gmOf (poly_analyticAt P z₁), gmOf (poly_analyticAt Q z₁),
        gmDiv (toMero z₁ (eval · P)) ((toMero_poly_eq_zero_iff z₁ Q).not.mpr hQ)] with z p q e
      exact (mem_ratSubfield_iff z _).mpr ⟨P, Q, hQ, by rw [e, p, q]⟩⟩
  refine (eventually_nhdsWithin_iff.mp ?_).mono fun z hz =>
    if e : z = z₁ then e ▸ ⟨hha, L, hL, hm⟩ else hz e
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds hha.eventually_analyticAt, hLz,
    hLm _ hm, gmOf hha] with z a t m e; exact ⟨a, Lz z, t, e ▸ m⟩
private lemma isLiouvilleElementary_avoid_finset {g : ℂ → ℂ} (hg : IsLiouvilleElementary g)
    (F : Finset ℂ) : ∃ h : ℂ → ℂ, h =ᶠ[𝓝 0] g ∧ ∃ U : Set ℂ, IsOpen U ∧ IsPreconnected U ∧
    (0 : ℂ) ∈ U ∧ AnalyticOnNhd ℂ h U ∧ ∃ z₂ ∈ U, z₂ ∉ F ∧ IsLiouvilleAt h z₂ := by
  rcases hg with ⟨h, he, U, ho, hc, h0, ha, z₁, hz, hL⟩
  obtain ⟨z, ⟨⟨zU, zL⟩, ze⟩, zn⟩ := ((eventually_nhdsWithin_of_eventually_nhds (s := {z₁}ᶜ) <|
    inter_mem (inter_mem (ho.mem_nhds hz) (isLiouvilleAt_eventually hL))
      ((F.erase z₁).finite_toSet.isClosed.isOpen_compl.mem_nhds (by simp))).and
      self_mem_nhdsWithin).exists
  exact ⟨h, he, U, ho, hc, h0, ha, z, zU, fun m => ze (Finset.mem_erase.mpr ⟨zn, m⟩), zL⟩
private lemma exists_analytic_primitive_at (z₀ : ℂ) {g : ℂ → ℂ} (hg : AnalyticAt ℂ g z₀) : ∃ G : ℂ →
    ℂ, AnalyticAt ℂ G z₀ ∧ G z₀ = 0 ∧ ∀ᶠ z in 𝓝 z₀, HasDerivAt G (g z) z := by
  open FormalMultilinearSeries Metric in
  obtain ⟨p, r, hp⟩ := hg
  obtain ⟨y, hy0, hylt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp (hp.r_pos.trans_le hp.r_le)
  obtain ⟨C, -, hC⟩ := p.norm_mul_pow_le_of_lt_radius hylt
  let q := ofScalars ℂ fun n => if n = 0 then 0 else p (n - 1) (fun _ => 1) / n
  have hqr : 0 < q.radius := hy0.trans_le <| q.le_radius_of_bound (C * y) fun n => by
    rw [ofScalars_norm]; rcases n with _ | n
    · simpa using mul_nonneg ((by positivity : (0 : ℝ) ≤ _).trans (hC 0)) y.2
    · have h1 : ‖p.coeff n‖ / (n + 1 : ℕ) ≤ ‖p n‖ := (div_le_self (norm_nonneg _)
        (by exact_mod_cast n.succ_pos)).trans (((p n).le_opNorm _).trans_eq (by simp))
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_one_sub_one, norm_div,
        Complex.norm_natCast, pow_succ]
      calc ‖p.coeff n‖ / ↑(n + 1) * ((y : ℝ) ^ n * y) ≤ ‖p n‖ * y ^ n * y := by
            rw [← mul_assoc]; gcongr
        _ ≤ C * y := by gcongr; exact hC n
  have hmr := lt_min hp.r_pos hqr
  have hq : HasFPowerSeriesOnBall (fun z => q.sum (z - z₀)) q z₀ (min r q.radius) := by
    simpa using ((q.hasFPowerSeriesOnBall hqr).mono hmr (min_le_right _ _)).comp_sub z₀
  refine ⟨_, hq.analyticAt, by
      rw [sub_self, FormalMultilinearSeries.sum]
      exact (tsum_eq_single 0 fun n h => by
        cases n <;> [exact (h rfl).elim; simp [q]]).trans (by simp [q]),
    eventually_of_mem (eball_mem_nhds z₀ hmr) fun z hz => ?_⟩
  have hzw : z - z₀ ∈ eball 0 (min r q.radius) := by simpa [mem_eball, edist_eq_enorm_sub] using hz
  refine (hq.differentiableOn.differentiableAt (isOpen_eball.mem_nhds hz))
    |>.hasFDerivAt.hasDerivAt.congr_deriv ?_
  have htm (n) : (q.derivSeries n fun _ => z - z₀) 1 = p n fun _ => z - z₀ := by
    have hpr (s : Finset (Fin (1 + n))) (hs : s.card = n) :
        (q.changeOriginSeriesTerm 1 n s hs (fun _ => z - z₀)) (Fin.snoc 0 (1 : ℂ)) =
          (z - z₀) ^ n * (p.coeff n / (1 + n : ℕ)) := by
      rw [show (Fin.snoc 0 (1 : ℂ) : Fin 1 → ℂ) = fun _ => 1 from
        funext fun j => by rw [Fin.eq_zero j]; rfl, changeOriginSeriesTerm_apply]
      simp only [q, ofScalars, _root_.smul_apply, ContinuousMultilinearMap.mkPiAlgebraFin_apply,
        List.prod_ofFn, Finset.prod_piecewise, Finset.univ_inter, Finset.prod_const, hs, one_pow,
        mul_one, add_eq_zero, one_ne_zero, false_and, ↓reduceIte, smul_eq_mul,
        FormalMultilinearSeries.coeff]
      rw [Nat.add_sub_cancel_left]; exact mul_comm ((p n 1) / (1 + n : ℕ)) _
    have h1n : ((1 + n : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hch : (Finset.univ : Finset {s : Finset (Fin (1 + n)) // s.card = n}).card = 1 + n :=
      (Finset.card_univ.trans (Fintype.card_of_subtype (Finset.univ.powersetCard n)
        fun _ => Finset.mem_powersetCard_univ)).trans <| (Finset.card_powersetCard n _).trans <| by
          rw [Finset.card_univ, Fintype.card_fin, add_comm 1 n]; exact n.choose_succ_self_right
    simp only [derivSeries, changeOriginSeries,
      ContinuousLinearMap.compFormalMultilinearSeries_apply,
      ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply,
      ContinuousLinearEquiv.coe_coe, sum_apply, map_sum, FunLike.coe_sum,
      Finset.sum_apply, p.apply_eq_pow_smul_coeff, smul_eq_mul]
    exact (Finset.sum_congr rfl fun i _ =>
        (continuousMultilinearCurryFin1_apply _ (1 : ℂ)).trans (hpr i.1 i.2)).trans <| by
      rw [Finset.sum_const, hch, nsmul_eq_mul, ← mul_assoc,
        mul_comm ((1 + n : ℕ) : ℂ), mul_assoc, mul_div_cancel₀ _ h1n]
  simpa only [ContinuousLinearMap.apply_apply, add_sub_cancel] using
    ((hq.fderiv.hasSum hzw).map (ContinuousLinearMap.apply ℂ ℂ 1) (by fun_prop)).unique
      ((show HasSum (fun n => p n fun _ => z - z₀) (g z) by
        simpa using hp.hasSum (eball_subset_eball (min_le_left _ _) hzw)).congr_fun htm)
private lemma eventuallyEq_of_hasDerivAt_eq {g₁ g₂ g' : ℂ → ℂ} {z₀ : ℂ} (h0 : g₁ z₀ = g₂ z₀) (h₁ :
    ∀ᶠ z in 𝓝 z₀, HasDerivAt g₁ (g' z) z) (h₂ : ∀ᶠ z in 𝓝 z₀, HasDerivAt g₂ (g' z) z) : g₁ =ᶠ[𝓝 z₀]
    g₂ := by
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff.mp (h₁.and h₂)
  have hd {w} (hw : w ∈ Metric.ball z₀ r) : HasDerivAt (fun t => g₁ t - g₂ t) 0 w := by
    simpa using (hb hw).1.fun_sub (hb hw).2
  exact eventually_of_mem (Metric.ball_mem_nhds z₀ hr) fun z hz => sub_eq_zero.mp <|
    (Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball z₀ r).isPreconnected
      (fun _ h => (hd h).differentiableAt.differentiableWithinAt) (fun _ h => (hd h).deriv)
      hz (Metric.mem_ball_self hr)).trans (sub_eq_zero.mpr h0)

private lemma analyticAt_graph {f : ℂ × ℂ → ℂ} {g : ℂ → ℂ} (hf : AnalyticAt ℂ f (0, 0))
    (hg : AnalyticAt ℂ g 0) (h0 : g 0 = 0) : AnalyticAt ℂ (fun t => f (t, g t)) 0 :=
  (congrArg ((0 : ℂ), ·) h0.symm ▸ hf).comp (f := fun t => (t, g t)) <|
    (((ContinuousLinearMap.inl ℂ ℂ ℂ).analyticAt 0).fun_add
      (((ContinuousLinearMap.inr ℂ ℂ ℂ).analyticAt _).comp hg)).congr (by simp)

/-- Every Picard iterate of an analytic germ is analytic and vanishes at `0`. -/
lemma picardSeq_analyticAt {f : ℂ × ℂ → ℂ} {φ : ℕ → ℂ → ℂ}
    (hf : AnalyticAt ℂ f (0, 0)) (hφ : IsPicardSeq f φ) :
    ∀ k : ℕ, AnalyticAt ℂ (φ k) 0 ∧ φ k 0 = 0
  | 0 => ⟨analyticAt_const.congr hφ.1.symm, hφ.1.self_of_nhds⟩
  | k + 1 =>
    let ⟨ha, h0⟩ := picardSeq_analyticAt hf hφ k
    let ⟨_, ga, g0, gd⟩ := exists_analytic_primitive_at 0 (analyticAt_graph hf ha h0)
    ⟨ga.congr (eventuallyEq_of_hasDerivAt_eq (g0.trans (hφ.2 k).1.symm) gd (hφ.2 k).2), (hφ.2 k).1⟩

/-- Existence and germ uniqueness of holomorphic Picard sequences. -/
theorem exists_unique_picardSeq {f : ℂ × ℂ → ℂ} (hf : AnalyticAt ℂ f (0, 0)) :
    (∃ φ : ℕ → ℂ → ℂ, IsPicardSeq f φ ∧ ∀ k : ℕ, AnalyticAt ℂ (φ k) 0 ∧ φ k 0 = 0) ∧
    (∀ {f₂ : ℂ × ℂ → ℂ} {φ ψ : ℕ → ℂ → ℂ}, f =ᶠ[𝓝 (0, 0)] f₂ → IsPicardSeq f φ → IsPicardSeq f₂ ψ →
      ∀ k : ℕ, φ k =ᶠ[𝓝 0] ψ k) := by
  refine ⟨?_, fun {f₂ φ ψ} hff hφ hψ k => ?_⟩
  · have step (s : {g : ℂ → ℂ // AnalyticAt ℂ g 0 ∧ g 0 = 0}) :=
      exists_analytic_primitive_at 0 (analyticAt_graph hf s.2.1 s.2.2)
    let seq : ℕ → {g : ℂ → ℂ // AnalyticAt ℂ g 0 ∧ g 0 = 0} := Nat.rec
      ⟨fun _ => 0, analyticAt_const, rfl⟩ fun _ s =>
        ⟨(step s).choose, (step s).choose_spec.1, (step s).choose_spec.2.1⟩
    exact ⟨fun k => (seq k).1, ⟨.rfl, fun k => (step (seq k)).choose_spec.2⟩, fun k => (seq k).2⟩
  · induction k with
    | zero => exact hφ.1.trans hψ.1.symm
    | succ k ih =>
      obtain ⟨ha, h0⟩ := picardSeq_analyticAt hf hφ k
      have hp : Tendsto (fun t => (t, φ k t)) (𝓝 0) (𝓝 (0, 0)) :=
        congrArg ((0 : ℂ), ·) h0 ▸ continuousAt_id.prodMk ha.continuousAt
      exact eventuallyEq_of_hasDerivAt_eq ((hφ.2 k).1.trans (hψ.2 k).1.symm) (hφ.2 k).2
        ((hψ.2 k).2.mp ((ih.and (hp.eventually hff)).mono fun _ ⟨e, h⟩ d => by rwa [h, e]))

/-- Non-elementarity persists for all `m ≥ n` in rational-in-`y` Picard sequences. -/
theorem picard_nonelementary_irreversible {f : ℂ × ℂ → ℂ} {φ : ℕ → ℂ → ℂ}
    {dP dQ : ℕ} {a : Fin dP → ℂ → ℂ} {b : Fin dQ → ℂ → ℂ}
    (hf : AnalyticAt ℂ f (0, 0))
    (ha : ∀ i, IsLiouvilleAt (a i) 0) (hb : ∀ j, IsLiouvilleAt (b j) 0)
    (hQ0 : (∑ j : Fin dQ, b j 0 * (0 : ℂ) ^ (j : ℕ)) ≠ 0)
    (hrat : ∀ᶠ p in 𝓝 ((0 : ℂ), (0 : ℂ)), f p * (∑ j : Fin dQ, b j p.1 * p.2 ^ (j : ℕ)) =
        ∑ i : Fin dP, a i p.1 * p.2 ^ (i : ℕ))
    (hφ : IsPicardSeq f φ) {n : ℕ} (hn : ¬ IsLiouvilleAt (φ n) 0) :
    ∀ m : ℕ, n ≤ m → ¬ IsLiouvilleAt (φ m) 0 ∧ ¬ IsElementaryAt (φ m) 0 := fun m hnm => by
  suffices hL : ¬ IsLiouvilleAt (φ m) 0 from ⟨hL, hL ∘ isElementaryAt_isLiouvilleAt⟩
  induction m, hnm using Nat.le_induction with
  | base => exact hn
  | succ k _ ih =>
    refine fun hk => ih ?_; rcases k with _ | j
    · exact isLiouvilleAt_congr (isLiouvilleAt_const 0 0) hφ.1.symm
    · open Finset in
      have hjoin {ι} (u : ι → ℂ → ℂ) (hu : ∀ i, IsLiouvilleAt (u i) 0) (s : Finset ι) :
          ∃ K, IsElemTower (meroDeriv 0) (ratSubfield 0) K ∧ ∀ i ∈ s, toMero 0 (u i) ∈ K :=
        s.cons_induction ⟨_, .refl (ratSubfield_isDiffSubfield 0), by simp⟩ fun i _ _ ⟨K₁, t₁, m⟩ =>
          let ⟨_, K₂, t₂, m₂⟩ := hu i; ⟨K₁ ⊔ K₂, tower_sup t₁ t₂, fun l hl =>
            (mem_cons.mp hl).elim (· ▸ le_sup_right (a := K₁) m₂) (le_sup_left (a := K₁) <| m l ·)⟩
      let N := max dP dQ
      let cf {d} (c : Fin d → ℂ → ℂ) (m : ℕ) (t : ℂ) := if h : m < d then c ⟨m, h⟩ t else 0
      have hrg {d} (hd : d ≤ N) (c : Fin d → ℂ → ℂ) (p : ℂ × ℂ) :
          ∑ i, c i p.1 * p.2 ^ (i : ℕ) = ∑ m ∈ Finset.range N, cf c m p.1 * p.2 ^ m :=
        (sum_congr rfl fun i _ => by simp [cf, i.2]).trans <|
          (Fin.sum_univ_eq_sum_range (fun m => cf c m p.1 * p.2 ^ m) d).trans <|
            sum_subset (range_mono hd) fun _ _ h => by simp [cf, mt Finset.mem_range.mpr h]
      have hcfL {d} {c : Fin d → ℂ → ℂ} (hc : ∀ i, IsLiouvilleAt (c i) 0) (m) :
          IsLiouvilleAt (cf c m) 0 := by
        dsimp [cf]; split_ifs <;> [exact hc _; exact isLiouvilleAt_const 0 0]
      let g := deriv (φ (j + 2)); have hgL := isLiouvilleAt_deriv hk
      obtain ⟨K, hK, hmK⟩ := hjoin (Sum.elim (Sum.elim (fun i : Fin N => cf a i)
        fun i : Fin N => cf b i) fun _ : Unit => g)
        (Sum.rec (Sum.rec (fun i => hcfL ha i) fun i => hcfL hb i) fun _ => hgL) .univ
      let mkP {d} (c : Fin d → ℂ → ℂ) (hc : ∀ i : Fin N, toMero 0 (cf c i) ∈ K) : K[X] :=
        ∑ i : Fin N, monomial i ⟨toMero 0 (cf c i), hc i⟩
      have haK (i : Fin N) : toMero 0 (cf a i) ∈ K := hmK (.inl (.inl i)) (by simp)
      have hbK (i : Fin N) : toMero 0 (cf b i) ∈ K := hmK (.inl (.inr i)) (by simp)
      let H := mkP a haK - C ⟨toMero 0 g, hmK (.inr ()) (by simp)⟩ * mkP b hbK
      have hpr (l) : Tendsto (fun t => (t, φ l t)) (𝓝 0) (𝓝 (0, 0)) :=
        let ⟨hl, h0⟩ := picardSeq_analyticAt hf hφ l
        congrArg ((0 : ℂ), ·) h0 ▸ continuousAt_id.prodMk hl.continuousAt
      have hka := (picardSeq_analyticAt hf hφ (j + 1)).1
      have hAn {d} (c : Fin d → ℂ → ℂ) (hc : ∀ i, IsLiouvilleAt (c i) 0) :
          AnalyticAt ℂ (fun t => ∑ i, c i t * φ (j + 1) t ^ (i : ℕ)) 0 :=
        (analyticAt_sum .univ fun i _ => (hc i).1.fun_mul (hka.fun_pow (i : ℕ))).congr
          (Eventually.of_forall fun _ => sum_apply _ _ _)
      have hEv {d} (hd : d ≤ N) (c : Fin d → ℂ → ℂ) (hc : ∀ i, IsLiouvilleAt (c i) 0) (m) :
          eval₂ K.subtype (toMero 0 (φ (j + 1))) (mkP c m) =
            toMero 0 fun t => ∑ i, c i t * φ (j + 1) t ^ (i : ℕ) := by
        simp only [mkP, eval₂_finsetSum, eval₂_monomial, fun t => hrg hd c (t, φ (j + 1) t),
          ← Fin.sum_univ_eq_sum_range _ N,
          toMero_sum 0 _ _ fun (i : Fin N) _ => (hcfL hc i).1.fun_mul (hka.fun_pow _)]
        exact sum_congr rfl fun i _ => by
          rw [toMero_mul (hcfL hc i).1 (hka.fun_pow _), toMero_pow hka]; rfl
      have hHev : eval₂ K.subtype (toMero 0 (φ (j + 1))) H = 0 := by
        rw [eval₂_sub, eval₂_mul, eval₂_C, hEv (le_max_left _ _) a ha, hEv (le_max_right _ _) b hb]
        change _ - toMero 0 g * _ = 0
        rw [← toMero_mul hgL.1 (hAn b hb), ← toMero_sub (hAn a ha) (hgL.1.fun_mul (hAn b hb)),
          toMero_eq_zero_iff ((hAn a ha).fun_sub (hgL.1.fun_mul (hAn b hb)))]
        exact ((hφ.2 (j + 1)).2.and ((hpr (j + 1)).eventually hrat)).mono
          fun _ ⟨d, r⟩ => by simp [d.deriv, r]
      by_cases hH0 : H ≠ 0
      · exact ⟨hka, _, tower_ext_alg hK ⟨H, hH0, hHev⟩, Subfield.subset_closure (Or.inr rfl)⟩
      · push Not at hH0
        have hfin : ∀ᶠ t in 𝓝 0, ∀ i : Fin N, cf a i t = g t * cf b i t :=
          eventually_all.mpr fun i => by
            have hc := congrArg (fun R : K[X] => (R.coeff i).1) hH0
            simp only [H, mkP, coeff_sub, coeff_C_mul, coeff_zero, ZeroMemClass.coe_zero,
              Subfield.coe_sub, Subfield.coe_mul, finsetSum_coeff, coeff_monomial, Fin.val_inj,
              sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hc
            change toMero 0 (cf a i) - toMero 0 g * toMero 0 (cf b i) = 0 at hc
            rw [← toMero_mul hgL.1 (hcfL hb i).1,
              ← toMero_sub (hcfL ha i).1 (hgL.1.fun_mul (hcfL hb i).1),
              toMero_eq_zero_iff ((hcfL ha i).1.fun_sub (hgL.1.fun_mul (hcfL hb i).1))] at hc
            exact hc.mono fun _ => sub_eq_zero.mp
        have hQc : ContinuousAt (fun p : ℂ × ℂ => ∑ i, b i p.1 * p.2 ^ (i : ℕ)) (0, 0) :=
          tendsto_finsetSum _ fun i _ => ((hb i).1.continuousAt.comp
            (f := Prod.fst) continuousAt_fst).mul (continuousAt_snd.pow _)
        have hfg : ∀ᶠ p in 𝓝 ((0 : ℂ), 0), f p = g p.1 :=
          (hrat.and ((hQc.eventually_ne hQ0).and (continuousAt_fst hfin))).mono fun p ⟨r, q, c⟩ =>
            mul_right_cancel₀ q <| r.trans <| by
              simp_rw [hrg (le_max_left _ _) a, hrg (le_max_right _ _) b,
                ← Fin.sum_univ_eq_sum_range _ N, mul_sum]
              exact sum_congr rfl fun i _ => by rw [c i, mul_assoc]
        exact isLiouvilleAt_congr hk <| eventuallyEq_of_hasDerivAt_eq
          ((hφ.2 (j + 1)).1.trans (hφ.2 j).1.symm)
          (((hφ.2 (j + 1)).2.and ((hpr (j + 1)).eventually hfg)).mono fun _ ⟨d, e⟩ => e ▸ d)
          (((hφ.2 j).2.and ((hpr j).eventually hfg)).mono fun _ ⟨d, e⟩ => e ▸ d)

/-- Non-Liouville-elementarity persists in non-degenerate linear Picard sequences. -/
lemma picard_linear_nonelementary_irreversible {a b : ℂ → ℂ} {F : Finset ℂ}
    (h0F : (0 : ℂ) ∉ F)
    (ha : ∀ z : ℂ, z ∉ F → IsLiouvilleAt a z)
    (hb : ∀ z : ℂ, z ∉ F → IsLiouvilleAt b z)
    (hb_ne : ∃ z₀ : ℂ, z₀ ∉ F ∧ b z₀ ≠ 0)
    {φ : ℕ → ℂ → ℂ} (hφ : IsPicardSeq (fun p => a p.1 + b p.1 * p.2) φ)
    {n : ℕ} (hn : ¬ IsLiouvilleElementary (φ n)) :
    ∀ m : ℕ, n ≤ m → ¬ IsLiouvilleElementary (φ m) := fun m hnm => by
  induction m, hnm using Nat.le_induction with
  | base => exact hn
  | succ k _ ih =>
    refine fun hk1 => ih ?_
    rcases k with _ | k
    · exact isElementaryAnalytic_isLiouville
        (((IsElementaryAt.const 0 0).congr hφ.1.symm).isElementaryAnalytic)
    · have hFc : IsPreconnected (F : Set ℂ)ᶜ := by
        simpa [compl_eq_univ_sdiff] using isPreconnected_sdiff_finset isOpen_univ
          isPreconnected_univ F
      have hbev {z} (hz : z ∉ F) : ∀ᶠ w in 𝓝[≠] z, b w ≠ 0 :=
        (hb z hz).1.eventually_eq_zero_or_eventually_ne_zero.resolve_left fun h0 =>
          let ⟨z₀, hz₀, hn0⟩ := hb_ne
          hn0 <| AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
            (fun w hw => (hb w hw).1) hFc hz h0 hz₀
      have hka := (picardSeq_analyticAt (((ha 0 h0F).1.comp (f := Prod.fst) analyticAt_fst).fun_add
        (((hb 0 h0F).1.comp (f := Prod.fst) analyticAt_fst).fun_mul analyticAt_snd)) hφ (k + 1)).1
      obtain ⟨h, hheq, U, hUo, hUc, h0U, hhan, z₁, hz₁U, hz₁F, hz₁L⟩ :=
        isLiouvilleElementary_avoid_finset hk1 F
      have hUF := hUo.sdiff F.finite_toSet.isClosed; let W := (U \ (F : Set ℂ)) \ {z | b z = 0}
      have hWo : IsOpen W := isOpen_iff_mem_nhds.mpr fun z h =>
        inter_mem (hUF.mem_nhds h.1) ((hb z h.1.2).1.continuousAt.eventually_ne h.2)
      have hWc := isPreconnected_sdiff_isolated (isPreconnected_sdiff_finset hUo hUc F) fun p hp =>
        let ⟨ε, hε, s⟩ := Metric.eventually_nhds_iff.mp (inter_mem (hUF.mem_nhds hp.1)
          (eventually_nhdsWithin_iff.mp (hbev hp.1.2)))
        ⟨ε, hε, fun _ w => (s w).1, fun _ w => (s w.1).2 w.2⟩
      obtain ⟨z₂, ⟨hz₂, hz₂L⟩, hbz₂⟩ := ((eventually_nhdsWithin_of_eventually_nhds
        (inter_mem (hUF.mem_nhds ⟨hz₁U, hz₁F⟩) (isLiouvilleAt_eventually hz₁L))).and
        (hbev hz₁F)).exists
      open Metric in
      obtain ⟨r₀, hr₀, hb0⟩ := Metric.eventually_nhds_iff.mp <| inter_mem (hUF.mem_nhds ⟨h0U, h0F⟩)
        <| hka.eventually_analyticAt.and <| (hheq.deriv.and (hφ.2 (k + 1)).2).mono fun t ⟨d, p⟩ =>
          show deriv h t - a t = φ (k + 1) t * b t by rw [d, p.deriv]; ring
      obtain ⟨w, wb, bw⟩ := ((eventually_nhdsWithin_of_eventually_nhds
        (ball_mem_nhds 0 hr₀)).and (hbev h0F)).exists
      classical
      let gk (z) := if z ∈ ball (0 : ℂ) r₀ then φ (k + 1) z else (deriv h z - a z) / b z
      have hgk {z} (hz : z ∈ W) : (deriv h z - a z) / b z = gk z := by
        dsimp [gk]; split_ifs with m <;> [exact (div_eq_iff hz.2).mpr (hb0 m).2.2; rfl]
      refine ⟨gk, eventually_of_mem (ball_mem_nhds 0 hr₀) fun _ h => if_pos h, ball 0 r₀ ∪ W,
        isOpen_ball.union hWo, (convex_ball 0 r₀).isPreconnected.union' ⟨w, wb, (hb0 wb).1, bw⟩ hWc,
        Or.inl (mem_ball_self hr₀), by
          rintro z (m | m)
          · exact (hb0 m).2.1.congr (eventually_of_mem (isOpen_ball.mem_nhds m)
              fun _ n => (if_pos n).symm)
          · exact (((hhan.deriv z m.1.1).sub (ha z m.1.2).1).div (hb z m.1.2).1 m.2).congr
              (eventually_of_mem (hWo.mem_nhds m) fun _ => hgk),
        z₂, Or.inr ⟨hz₂, hbz₂⟩, isLiouvilleAt_congr (isLiouvilleAt_div (isLiouvilleAt_sub
          (isLiouvilleAt_deriv hz₂L) (ha z₂ hz₂.2)) (hb z₂ hz₂.2) hbz₂)
          (eventually_of_mem (hWo.mem_nhds ⟨hz₂, hbz₂⟩) fun _ => hgk)⟩
private lemma aexp {g : ℂ → ℂ} {z₀ : ℂ} (hg : AnalyticAt ℂ g z₀) :
    AnalyticAt ℂ (fun z => exp (g z)) z₀ := analyticAt_cexp.comp hg
private lemma IsElementaryAt.cexp {g : ℂ → ℂ} {z₀ : ℂ} (hg : IsElementaryAt g z₀) :
    IsElementaryAt (fun z => Complex.exp (g z)) z₀ := (IsElementaryAt.exp (g z₀)).comp hg
private lemma IsElementaryAt.cmul {g : ℂ → ℂ} {z₀ : ℂ} (c : ℂ) (hg : IsElementaryAt g z₀) :
    IsElementaryAt (fun z => c * g z) z₀ := (IsElementaryAt.const c z₀).mul hg
private lemma IsElementaryAt.exp_mul (β z₀ : ℂ) :
    IsElementaryAt (fun z => Complex.exp (β * z)) z₀ := ((IsElementaryAt.id z₀).cmul β).cexp
private lemma IsElementary2At.cexp {f : ℂ × ℂ → ℂ} {p₀ : ℂ × ℂ} (hf : IsElementary2At f p₀) :
    IsElementary2At (fun p => exp (f p)) p₀ := .comp₁ (.exp (f p₀)) hf
private lemma toMero_inv {z₀ : ℂ} {g : ℂ → ℂ} (hg : AnalyticAt ℂ g z₀) (hg0 : g z₀ ≠ 0) :
    toMero z₀ (fun z => (g z)⁻¹) = (toMero z₀ g)⁻¹ := by
  simpa only [one_div, toMero_one] using toMero_div (g := fun _ => 1) analyticAt_const hg hg0
private noncomputable def evalMero (z₀ : ℂ) : ℂ[X] →+* MeroGerm z₀ where
  toFun P := toMero z₀ (fun z => eval z P)
  map_one' := by simpa only [eval_one] using toMero_one z₀
  map_mul' P Q := by
    simpa only [eval_mul] using toMero_mul (poly_analyticAt P z₀) (poly_analyticAt Q z₀)
  map_zero' := by simpa only [eval_zero] using toMero_zero z₀
  map_add' P Q := by
    simpa only [eval_add] using toMero_add (poly_analyticAt P z₀) (poly_analyticAt Q z₀)
private noncomputable def constMero (z₀ : ℂ) : ℂ →+* MeroGerm z₀ := (evalMero z₀).comp C
private lemma constMero_eq (z₀ : ℂ) (c : ℂ) : constMero z₀ c = toMero z₀ (fun _ => c) := by
  change toMero z₀ (fun z => eval z (C c)) = _; simp only [eval_C]
private lemma constMero_mem (z₀ : ℂ) (c : ℂ) : constMero z₀ c ∈ ratSubfield z₀ :=
  (constMero_eq z₀ c).symm ▸ const_mem_ratSubfield z₀ c
private lemma constMero_ne {z₀ : ℂ} {c : ℂ} (hc : c ≠ 0) : constMero z₀ c ≠ 0 :=
  (map_ne_zero (constMero z₀)).mpr hc
private lemma toMero_natCast (z₀ : ℂ) (n : ℕ) :
    (n : MeroGerm z₀) = toMero z₀ (fun _ => (n : ℂ)) := by rw [← constMero_eq, map_natCast]
private lemma toMero_cmul {z₀ : ℂ} (c : ℂ) {g : ℂ → ℂ} (hg : AnalyticAt ℂ g z₀) :
    toMero z₀ (fun z => c * g z) = constMero z₀ c * toMero z₀ g := by
  simpa only [constMero_eq] using toMero_mul (g := fun _ => c) analyticAt_const hg
private lemma toMero_poly_ne_zero (z₀ : ℂ) {P : ℂ[X]} (hP : P ≠ 0) :
    toMero z₀ (fun z => eval z P) ≠ 0 := mt (toMero_poly_eq_zero_iff z₀ P).mp hP
private lemma poly_toMero_injective (z₀ : ℂ) {P Q : ℂ[X]}
    (h : toMero z₀ (fun z => eval z P) = toMero z₀ (fun z => eval z Q)) : P = Q :=
  sub_eq_zero.mp <| (toMero_poly_eq_zero_iff z₀ (P - Q)).mp <| by
    simpa only [eval_sub, toMero_sub (poly_analyticAt P z₀) (poly_analyticAt Q z₀), sub_eq_zero]
      using h
open Finset in
private lemma isLiouvilleAt_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ) {z₀ : ℂ}
    (hf : ∀ i ∈ s, IsLiouvilleAt (f i) z₀) : IsLiouvilleAt (fun z => ∑ i ∈ s, f i z) z₀ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isLiouvilleAt_const 0 z₀
  | insert a s ha ih =>
    exact isLiouvilleAt_congr (isLiouvilleAt_add (hf a (mem_insert_self a s))
      (ih fun i hi => hf i (mem_insert_of_mem hi)))
      (Eventually.of_forall fun z => (sum_insert (f := fun i => f i z) ha).symm)
private lemma isLiouvilleAt_isLiouvilleElementary {g : ℂ → ℂ} (hg : IsLiouvilleAt g 0) :
    IsLiouvilleElementary g :=
  let ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff.mp hg.1.eventually_analyticAt
  ⟨g, .rfl, Metric.ball 0 r, Metric.isOpen_ball, (convex_ball 0 r).isPreconnected,
    Metric.mem_ball_self hr, fun _ hz => hb hz, 0, Metric.mem_ball_self hr, hg⟩
private noncomputable def adjSub {Ω : Type*} [Field Ω] (K : Subfield Ω) (θ : Ω) : Subfield Ω :=
  Subfield.closure ((K : Set Ω) ∪ {θ})
private lemma adjSub_le {Ω : Type*} [Field Ω] {K : Subfield Ω} {θ : Ω} : K ≤ adjSub K θ :=
  fun _ hx => Subfield.subset_closure (.inl hx)
private lemma mem_adjSub {Ω : Type*} [Field Ω] {K : Subfield Ω} {θ : Ω} : θ ∈ adjSub K θ :=
  Subfield.subset_closure (.inr rfl)
private lemma hasLiouvilleForm_of_equiv {F₁ F₂ : Type*} [Field F₁] [Field F₂]
    {D₁ : F₁ → F₁} {D₂ : F₂ → F₂} (e : F₁ ≃+* F₂)
    (hcomm : ∀ x : F₁, D₂ (e x) = e (D₁ x)) {r : F₁}
    (h : HasLiouvilleForm D₂ (e r)) : HasLiouvilleForm D₁ r := by
  rcases h with ⟨v, m, c, u, hc, hu, heq⟩
  refine ⟨e.symm v, m, fun i => e.symm (c i), fun i => e.symm (u i),
    fun i => e.injective (by rw [← hcomm, e.apply_symm_apply, hc i, map_zero]),
    fun i h0 => hu i (by simpa using congrArg e h0), e.injective ?_⟩
  simp only [heq, map_add, map_sum, map_mul, map_div₀, ← hcomm, e.apply_symm_apply]
private lemma adjSub_hconst_gen {Ω : Type*} [Field Ω] {D : Ω → Ω} (hD : IsFieldDeriv D)
    {K : Subfield Ω} (hcK : ∀ x : Ω, D x = 0 → x ∈ K) (hK : IsDiffSubfield D K)
    {θ : Ω} (dx : K[X]) (e : FractionRing K[X] ≃+* adjSub K θ)
    (heP : ∀ P : K[X], (e (algebraMap K[X] (FractionRing K[X]) P)).1 = eval₂ K.subtype θ P)
    (heD : ∀ r : FractionRing K[X],
      D (e r).1 =
        (e (ratFuncDeriv (fun x : K => ⟨D x.1, hK x.1 x.2⟩) (hD.restrict hK) dx r)).1) :
    ∀ r : FractionRing K[X],
      ratFuncDeriv (fun x : K => ⟨D x.1, hK x.1 x.2⟩) (hD.restrict hK) dx r = 0 →
      ∃ c : K, r = algebraMap K[X] (FractionRing K[X]) (C c) := fun r hr =>
  ⟨⟨(e r).1, hcK _ (by rw [heD, hr, map_zero, ZeroMemClass.coe_zero])⟩,
    e.injective (Subtype.ext (by rw [heP, eval₂_C]; rfl))⟩
private def ExpStep {Ω : Type*} [Field Ω] (D : Ω → Ω) (K : Subfield Ω) (θ du : Ω) : Prop :=
  IsFieldDeriv D ∧ (∀ x, D x = 0 → x ∈ K) ∧ IsDiffSubfield D K ∧ du ∈ K ∧ D θ = du * θ ∧
    ∀ P : K[X], eval₂ K.subtype θ P = 0 → P = 0
private lemma ExpStep.ne_zero {Ω : Type*} [Field Ω] {D : Ω → Ω} {K θ du} (h : ExpStep D K θ du) :
    θ ≠ 0 := fun h0 => X_ne_zero (h.2.2.2.2.2 X (by rw [eval₂_X, h0]))
private lemma ExpStep.diff {Ω : Type*} [Field Ω] {D : Ω → Ω} {K θ du} (h : ExpStep D K θ du) :
    IsDiffSubfield D (adjSub K θ) := isDiffSubfield_closure h.1 <| by
  rintro x (hx | rfl); · exact adjSub_le (h.2.2.1 x hx)
  exact h.2.2.2.2.1 ▸ mul_mem (adjSub_le h.2.2.2.1) mem_adjSub
private lemma ExpStep.setup {Ω : Type*} [Field Ω] [CharZero Ω] {D : Ω → Ω} {K θ du}
    (h : ExpStep D K θ du) :
    let dx : K[X] := C ⟨du, h.2.2.2.1⟩ * X; let alg := algebraMap K[X] (FractionRing K[X])
    let rD := ratFuncDeriv (fun x : K => ⟨D x.1, h.2.2.1 x.1 x.2⟩) (h.1.restrict h.2.2.1) dx
    alg X ≠ 0 ∧ ∃ e : FractionRing K[X] ≃+* adjSub K θ,
      (∀ P N {y}, eval₂ K.subtype θ P = y * θ ^ N → (e (alg P / alg X ^ N)).1 = y) ∧
      (∀ r, D (e r).1 = (e (rD r)).1) ∧ ∀ r, rD r = 0 → ∃ c : K, r = alg (C c) := by
  obtain ⟨e, heP, heD⟩ := ratFunc_equiv_of_trans h.1 h.2.2.1 h.2.2.2.2.2 (C ⟨du, h.2.2.2.1⟩ * X)
    (by rw [eval₂_mul, eval₂_C, eval₂_X]; exact h.2.2.2.2.1)
  have hdv (P N) {y} (hy : eval₂ K.subtype θ P = y * θ ^ N) :
      (e (algebraMap K[X] _ P / algebraMap K[X] _ X ^ N)).1 = y := by
    rw [map_div₀, map_pow, Subfield.coe_div, SubmonoidClass.coe_pow, heP, heP, eval₂_X, hy,
      mul_div_cancel_right₀ _ (pow_ne_zero N h.ne_zero)]
  exact ⟨fun hx => X_ne_zero (IsFractionRing.injective K[X] (FractionRing K[X])
    (hx.trans (map_zero _).symm)), e, hdv, heD, adjSub_hconst_gen h.1 h.2.1 h.2.2.1 _ e heP heD⟩
open Finset in
private lemma laurent_repr {Ω : Type*} [Field Ω] {K : Subfield Ω} {θ : Ω} (hθ0 : θ ≠ 0)
    {ι : Type*} (s : Finset ι) (k : ℤ) {a : Ω} (ha : a ∈ K) (b : ι → Ω) (hb : ∀ i ∈ s, b i ∈ K)
    (ev : ι → ℤ) (hev : ∀ i ∈ s, ev i ≠ k) : ∃ (P : K[X]) (N d : ℕ), (d : ℤ) - N = k ∧
      P.coeff d = ⟨a, ha⟩ ∧
      eval₂ K.subtype θ P = (a * θ ^ k + ∑ i ∈ s, b i * θ ^ ev i) * θ ^ N := by
  classical
  let N : ℕ := (-k).toNat + s.sup fun i => (-ev i).toNat
  have heN (i) (hi : i ∈ s) : 0 ≤ ev i + N := by
    have := le_sup (f := fun j => (-ev j).toNat) hi; omega
  have hzp (m : ℤ) (hm : 0 ≤ m + N) : θ ^ (m + N).toNat = θ ^ m * θ ^ N := by
    rw [← zpow_natCast θ N, ← zpow_add₀ hθ0, ← zpow_natCast, Int.toNat_of_nonneg hm]
  let bk (i : ι) : K := if hi : i ∈ s then ⟨b i, hb i hi⟩ else 0
  refine ⟨C ⟨a, ha⟩ * X ^ (k + N).toNat + ∑ i ∈ s, C (bk i) * X ^ (ev i + N).toNat, N,
    (k + N).toNat, by omega, ?_, ?_⟩
  · simp only [coeff_add, coeff_C_mul_X_pow, ite_true, finsetSum_coeff]
    rw [sum_eq_zero fun i hi => if_neg (by have := hev i hi; have := heN i hi; omega), add_zero]
  · simp only [eval₂_add, eval₂_mul, eval₂_C, eval₂_X, eval₂_pow, eval₂_finsetSum,
      Subfield.coe_subtype, add_mul, sum_mul, mul_assoc, hzp k (by omega)]
    exact congrArg (_ + ·) (sum_congr rfl fun i hi => by simp [bk, hi, hzp _ (heN i hi)])
private lemma ExpStep.ode_poly {Ω : Type*} [Field Ω] [CharZero Ω] {D : Ω → Ω} {K θ du}
    (h : ExpStep D K θ du) {u : Ω} (vA vB : Ω) (hu : u ∈ adjSub K θ) (PA PB : K[X]) (NA NB : ℕ)
    (hA : eval₂ K.subtype θ PA = vA * θ ^ NA) (hB : eval₂ K.subtype θ PB = vB * θ ^ NB)
    (hode : D u + vA * u = vB) : let duK : K := ⟨du, h.2.2.2.1⟩
    ∃ (Q : K[X]) (M : ℕ), (u ≠ 0 → Q ≠ 0) ∧
      ((polyDeriv _ (h.1.restrict h.2.2.1) (C duK * X) Q - C ((M : K) * duK) * Q) * X ^ NA +
        PA * Q) * X ^ NB = PB * X ^ (M + NA) := by
  have hDK := h.1.restrict h.2.2.1; let duK : K := ⟨du, h.2.2.2.1⟩
  let alg := algebraMap K[X] (FractionRing K[X])
  obtain ⟨halgX, e, hediv, heD, hconst⟩ := h.setup; let U := e.symm ⟨u, hu⟩
  have hF : ratFuncDeriv _ hDK (C duK * X) U + alg PA / alg X ^ NA * U = alg PB / alg X ^ NB :=
    e.injective <| Subtype.ext <| by rw [map_add, map_mul, Subfield.coe_add, Subfield.coe_mul,
      ← heD, e.apply_symm_apply, hediv PA NA hA, hediv PB NB hB, hode]
  obtain ⟨Q, M, hUQ⟩ := laurent_of_exp_linear_ode hDK duK hconst PA PB NA NB hF
  refine ⟨Q, M, fun hu0 h0 => hu0 (by simpa [U, h0] using congrArg (fun x => (e x).1) hUQ), ?_⟩
  rw [hUQ, exp_laurent_deriv_poly, div_mul_div_comm, ← pow_add,
    div_add_div _ _ (pow_ne_zero M halgX) (pow_ne_zero (NA + M) halgX),
    div_eq_div_iff (mul_ne_zero (pow_ne_zero M halgX) (pow_ne_zero (NA + M) halgX))
      (pow_ne_zero NB halgX)] at hF
  simp only [alg, ← map_pow, ← map_mul, ← map_add] at hF
  exact mul_right_cancel₀ (pow_ne_zero M (X_ne_zero : (X : K[X]) ≠ 0))
    (by linear_combination IsFractionRing.injective K[X] (FractionRing K[X]) hF)
private lemma ExpStep.risch_coeff {Ω : Type*} [Field Ω] [CharZero Ω] {D : Ω → Ω} {K θ du}
    (h : ExpStep D K θ du) {ι : Type*} (s : Finset ι) {k : ℤ} (hk : k ≠ 0) {a : Ω} (ha : a ∈ K)
    (b : ι → Ω) (hb : ∀ i ∈ s, b i ∈ K) (ev : ι → ℤ) (hev : ∀ i ∈ s, ev i ≠ k) {g : Ω}
    (hgL : g ∈ adjSub K θ) (hgeq : g = a * θ ^ k + ∑ i ∈ s, b i * θ ^ ev i)
    (hLF : HasLiouvilleForm (fun x : adjSub K θ => ⟨D x.1, h.diff x.1 x.2⟩) ⟨g, hgL⟩) :
    ∃ q ∈ K, a = D q + (k : Ω) * du * q := by
  obtain ⟨halgX, e, hediv, heD, hconst⟩ := h.setup
  obtain ⟨P, N, d, _, hPc, hPe⟩ := laurent_repr h.ne_zero s k ha b hb ev hev
  have hel : e (algebraMap K[X] _ P / algebraMap K[X] _ X ^ N) = ⟨g, hgL⟩ :=
    Subtype.ext (hediv P N (hgeq ▸ hPe))
  obtain ⟨Q, M, _, _, _, _, _, _, _, heq⟩ := exp_trans_laurent_liouville (h.1.restrict h.2.2.1)
    ⟨du, h.2.2.2.1⟩ hconst P N (hasLiouvilleForm_of_equiv e (fun r => Subtype.ext (heD r))
      (hel.symm ▸ hLF))
  rw [exp_laurent_deriv_poly, div_add' _ _ _ (pow_ne_zero M halgX), div_eq_div_iff
    (pow_ne_zero N halgX) (pow_ne_zero M halgX), ← map_pow, ← map_pow, ← map_mul, ← map_mul,
    ← map_add, ← map_mul] at heq
  have hp := IsFractionRing.injective K[X] (FractionRing K[X]) heq
  have hc := congrArg (fun R : K[X] => (R.coeff (d + M)).1) hp
  rw [coeff_mul_X_pow, hPc, add_mul, mul_assoc, ← pow_add, coeff_add, coeff_C_mul_X_pow,
    if_neg (by omega), add_zero, coeff_mul_X_pow'] at hc
  by_cases hge : N ≤ d + M
  · rw [if_pos hge, coeff_exp_laurent_num, show ((d + M - N : ℕ) : ℤ) - M = k by omega,
      Subfield.coe_add, Subfield.coe_mul, Subfield.coe_mul,
      show ((k : K) : Ω) = k from map_intCast K.subtype k] at hc
    exact ⟨_, (Q.coeff (d + M - N)).2, hc⟩
  · exact ⟨0, K.zero_mem, by simpa [if_neg hge, h.1.map_zero] using hc⟩
private lemma ExpStep.logDeriv {Ω : Type*} [Field Ω] [CharZero Ω] {D : Ω → Ω} {K θ du}
    (h : ExpStep D K θ du) {v s : Ω} (hv : v ∈ adjSub K θ) (hv0 : v ≠ 0) (hs : s ∈ K)
    (heq : D v / v = s) : ∃ (m : ℤ) (w : Ω), w ∈ K ∧ w ≠ 0 ∧ s = D w / w + (m : Ω) * du := by
  obtain ⟨Q, M, hQ, hp⟩ := h.ode_poly (-s) 0 hv (C ⟨-s, neg_mem hs⟩) 0 0 0 (by simp) (by simp)
    (by linear_combination (div_eq_iff hv0).mp heq)
  let m : ℤ := Q.natDegree - M
  have hcd := congrArg (fun R : K[X] => (R.coeff Q.natDegree).1) hp
  simp only [pow_zero, mul_one, zero_mul, coeff_add, coeff_exp_laurent_num, coeff_C_mul, coeff_zero,
    Subfield.coe_add, Subfield.coe_mul, ZeroMemClass.coe_zero] at hcd
  rw [show ((m : K) : Ω) = m from map_intCast K.subtype m] at hcd
  have hw0 : (Q.coeff Q.natDegree).1 ≠ 0 :=
    fun z => leadingCoeff_ne_zero.mpr (hQ hv0) (Subtype.ext z)
  exact ⟨m, _, (Q.coeff Q.natDegree).2, hw0, by
    rw [eq_comm, div_add' _ _ _ hw0, div_eq_iff hw0]; linear_combination hcd⟩
private lemma ExpStep.zero_mode {Ω : Type*} [Field Ω] [CharZero Ω] {D : Ω → Ω} {K θ du}
    (h : ExpStep D K θ du) {ι : Type*} (s : Finset ι) {S a₀ : Ω} (hS : S ∈ K) (ha₀ : a₀ ∈ K)
    (b : ι → Ω) (hb : ∀ i ∈ s, b i ∈ K) (ev : ι → ℤ) (hev : ∀ i ∈ s, ev i ≠ 0) {q : Ω}
    (hq : q ∈ adjSub K θ) (hode : D q + S * q = a₀ + ∑ i ∈ s, b i * θ ^ ev i) :
    ∃ q₀ ∈ K, D q₀ + S * q₀ = a₀ := by
  obtain ⟨PB, NB, d, _, hPBc, hPBe⟩ := laurent_repr h.ne_zero s 0 ha₀ b hb ev hev
  obtain rfl : d = NB := by omega
  obtain ⟨Q, M, _, hp⟩ := h.ode_poly S _ hq (C ⟨S, hS⟩) PB 0 d (by simp) (by simpa using hPBe) hode
  have hc := congrArg (fun R : K[X] => (R.coeff (M + d)).1) hp
  rw [pow_zero, mul_one, add_zero, coeff_mul_X_pow, coeff_add, coeff_exp_laurent_num, sub_self,
    Int.cast_zero, zero_mul, zero_mul, add_zero, coeff_C_mul, add_comm M d, coeff_mul_X_pow,
    hPBc] at hc
  exact ⟨(Q.coeff M).1, (Q.coeff M).2, hc⟩
private lemma ExpStep.no_laurent {Ω : Type*} [Field Ω] [CharZero Ω] {D : Ω → Ω} {K Θ du}
    (h : ExpStep D K Θ du) {bp bn : Ω} (hbp : bp ∈ K) (hbn : bn ∈ K) (hbp0 : bp ≠ 0) {q : ℕ}
    (hq : 1 ≤ q) :
    ¬ ∃ w ∈ adjSub K Θ, w ≠ 0 ∧ D w / w = bp * Θ ^ (q : ℤ) + bn * Θ ^ (-(q : ℤ)) := by
  rintro ⟨w, hw, hw0, hweq⟩
  obtain ⟨Q, M, hQ, hp⟩ := h.ode_poly (-(bp * Θ ^ (q : ℤ) + bn * Θ ^ (-(q : ℤ)))) 0 hw
    (C (-⟨bp, hbp⟩) * X ^ (2 * q) + C (-⟨bn, hbn⟩)) 0 q 0
    (by simp only [eval₂_add, eval₂_mul, eval₂_C, eval₂_pow, eval₂_X, Subfield.coe_subtype,
          Subfield.coe_neg, zpow_neg, zpow_natCast, two_mul, pow_add]
        linear_combination bn * inv_mul_cancel₀ (pow_ne_zero q h.ne_zero)) (by simp)
    (by linear_combination (div_eq_iff hw0).mp hweq)
  have hc := congrArg (·.coeff (Q.natDegree + 2 * q)) hp
  rw [pow_zero, mul_one, zero_mul, coeff_add, coeff_mul_X_pow', if_pos (by omega),
    coeff_exp_laurent_num, coeff_eq_zero_of_natDegree_lt (by omega),
    (h.1.restrict h.2.2.1).map_zero, mul_zero, add_zero, zero_add, add_mul, coeff_add,
    mul_right_comm _ _ Q, coeff_mul_X_pow, coeff_C_mul, coeff_C_mul,
    coeff_eq_zero_of_natDegree_lt (show Q.natDegree < Q.natDegree + 2 * q by omega), mul_zero,
    add_zero, coeff_zero] at hc
  exact mul_ne_zero (neg_ne_zero.mpr fun z => hbp0 (congrArg Subtype.val z))
    (leadingCoeff_ne_zero.mpr (hQ hw0)) hc
private lemma ExpStep.dichotomy {Ω : Type*} [Field Ω] [CharZero Ω] {D : Ω → Ω} {K Θ du}
    (h : ExpStep D K Θ du) {bp bn a : Ω} (hbp : bp ∈ K) (hbn : bn ∈ K) (ha : a ∈ K) (hbp0 : bp ≠ 0)
    (ha0 : a ≠ 0) {q : ℕ} (hq : 1 ≤ q) (p : ℤ) {u : Ω} (hu : u ∈ adjSub K Θ)
    (hode : D u + (bp * Θ ^ (q : ℤ) + bn * Θ ^ (-(q : ℤ))) * u = a * Θ ^ p) :
    bn = 0 ∧ ((∃ s : ℤ, s ≠ 0 ∧ ∃ w ∈ K, w ≠ 0 ∧ D w / w = (s : Ω) * du) ∨
      ∃ m : ℕ, 1 ≤ m ∧ p = (m : ℤ) * q) := by
  have hDK := h.1.restrict h.2.2.1; let duK : K := ⟨du, h.2.2.2.1⟩
  let Np := (-p).toNat; let dp := (p + Np).toNat; let bpK : K := ⟨bp, hbp⟩; let bnK : K := ⟨bn, hbn⟩
  have hbpK0 : bpK ≠ 0 := fun z => hbp0 (congrArg Subtype.val z)
  obtain ⟨Q, M, hQ, hp0⟩ := h.ode_poly _ _ hu (C bpK * X ^ (2 * q) + C bnK) (C ⟨a, ha⟩ * X ^ dp) q
    Np (by simp only [eval₂_add, eval₂_mul, eval₂_C, eval₂_pow, eval₂_X, Subfield.coe_subtype,
             zpow_neg, zpow_natCast, two_mul, pow_add, add_mul, mul_assoc,
             inv_mul_cancel₀ (pow_ne_zero q h.ne_zero), mul_one]; rfl)
    (by simp only [eval₂_mul, eval₂_C, eval₂_pow, eval₂_X, Subfield.coe_subtype, mul_assoc]
        rw [← zpow_natCast Θ Np, ← zpow_add₀ h.ne_zero, ← zpow_natCast,
          Int.toNat_of_nonneg (by omega)]) hode
  have hQ0 : Q ≠ 0 := hQ fun z => mul_ne_zero ha0 (zpow_ne_zero p h.ne_zero)
    (by simpa [z, h.1.map_zero] using hode.symm)
  let Dq := polyDeriv _ hDK (C duK * X) Q - C ((M : K) * duK) * Q
  have hcf (k : ℕ) : (if q ≤ k then Dq.coeff (k - q) else 0) +
      (if 2 * q ≤ k then bpK * Q.coeff (k - 2 * q) else 0) + bnK * Q.coeff k =
      if k + Np = dp + M + q then ⟨a, ha⟩ else 0 := by
    have hp : Dq * X ^ (q + Np) + C bpK * Q * X ^ (2 * q + Np) + C bnK * Q * X ^ Np =
      C ⟨a, ha⟩ * X ^ (dp + M + q) := by linear_combination hp0
    have hc := congrArg (·.coeff (k + Np)) hp; rw [coeff_C_mul_X_pow] at hc
    simpa only [coeff_add, coeff_mul_X_pow', coeff_C_mul, Nat.add_le_add_iff_right,
      Nat.le_add_left, ite_true, Nat.add_sub_cancel_right, Nat.add_sub_add_right] using hc
  have hDq0 {k} (hk : Q.coeff k = 0) : Dq.coeff k = 0 := by
    rw [coeff_exp_laurent_num, hk, hDK.map_zero, mul_zero, add_zero]
  have hiz {P : Prop} [Decidable P] {x : K} (hx : P → x = 0) : (if P then x else 0) = 0 := by
    split_ifs with hp; exacts [hx hp, rfl]
  let dM := Q.natDegree; let dm := Q.natTrailingDegree
  have hdm : Q.coeff dm ≠ 0 := trailingCoeff_nonzero_iff_nonzero.mpr hQ0
  have hlt0 {k} (hk : k < dm) : Q.coeff k = 0 := coeff_eq_zero_of_lt_natTrailingDegree hk
  have hle : dm ≤ dM := natTrailingDegree_le_natDegree Q
  have htop : dM + 2 * q + Np = dp + M + q := by
    by_contra hne; have hc := hcf (dM + 2 * q)
    rw [if_pos (by omega), hDq0 (coeff_eq_zero_of_natDegree_lt (by omega)), zero_add,
      if_pos (by omega), Nat.add_sub_cancel,
      coeff_eq_zero_of_natDegree_lt (show dM < dM + 2 * q by omega), mul_zero, add_zero,
      if_neg hne] at hc; exact mul_ne_zero hbpK0 (leadingCoeff_ne_zero.mpr hQ0) hc
  have hbn0 : bn = 0 := by
    by_contra hne; have hc := hcf dm
    rw [hiz fun _ => hDq0 (hlt0 (by omega)), hiz fun _ => mul_eq_zero_of_right _ (hlt0 (by omega)),
      zero_add, zero_add, if_neg (by omega)] at hc
    exact mul_ne_zero (fun z => hne (congrArg Subtype.val z)) hdm hc
  refine ⟨hbn0, ?_⟩; have hbnK : bnK = 0 := Subtype.ext hbn0
  by_cases hdM : dm = M
  · by_cases hdvd : (q : ℤ) ∣ p
    · have hpq : (q : ℤ) ≤ p := by omega
      obtain ⟨m₀, rfl⟩ := hdvd; have : 1 ≤ m₀ := by nlinarith
      exact .inr ⟨m₀.toNat, by omega, by rw [mul_comm, Int.toNat_of_nonneg (by omega)]⟩
    · have hall (j : ℕ) : Q.coeff (M + j * q) ≠ 0 := by
        induction j with
        | zero => simpa [hdM] using hdm
        | succ j ih =>
          intro hz; have hc := hcf (M + j * q + 2 * q)
          have hne : M + j * q + 2 * q + Np ≠ dp + M + q := fun he => hdvd ⟨j + 1, by
            have := congrArg (Nat.cast (R := ℤ)) he; push_cast at this
            linarith [show (dp : ℤ) - Np = p by omega]⟩
          rw [if_pos (by omega), show M + j * q + 2 * q - q = M + (j + 1) * q by
              rw [add_mul, one_mul]; omega, hDq0 hz, zero_add, if_pos (by omega),
            Nat.add_sub_cancel, hbnK, zero_mul, add_zero, if_neg hne] at hc
          exact mul_ne_zero hbpK0 ih hc
      exact (hall (dM + 1) (coeff_eq_zero_of_natDegree_lt (by nlinarith))).elim
  · let s : ℤ := (dm : ℤ) - M; have hc := congrArg Subtype.val (hcf (dm + q))
    rw [if_pos (by omega), Nat.add_sub_cancel, coeff_exp_laurent_num, hiz fun _ =>
      mul_eq_zero_of_right _ (hlt0 (by omega)), hbnK, zero_mul, add_zero, add_zero,
      if_neg (by omega), Subfield.coe_add, Subfield.coe_mul, Subfield.coe_mul,
      ZeroMemClass.coe_zero, show ((s : K) : Ω) = s from map_intCast K.subtype s] at hc
    have hw0 : (Q.coeff dm).1 ≠ 0 := fun z => hdm (Subtype.ext z)
    exact .inl ⟨-s, by omega, _, (Q.coeff dm).2, hw0,
      (div_eq_iff hw0).mpr (by rw [Int.cast_neg]; linear_combination hc)⟩
private def MStep (z₀ : ℂ) (K : Subfield (MeroGerm z₀)) (θ du : MeroGerm z₀) : Prop :=
  ratSubfield z₀ ≤ K ∧ ExpStep (meroDeriv z₀) K θ du
private lemma MStep.le {z₀ K θ du} (h : MStep z₀ K θ du) : ratSubfield z₀ ≤ adjSub K θ :=
  h.1.trans adjSub_le
private lemma MStep.mk' {z₀ K θ du} (h0K : ratSubfield z₀ ≤ K)
    (hK : IsDiffSubfield (meroDeriv z₀) K) (hdu : du ∈ K) (hθ0 : θ ≠ 0)
    (hθ : meroDeriv z₀ θ = du * θ)
    (hno : ∀ n : ℕ, 1 ≤ n → ¬ ∃ y ∈ K, y ≠ 0 ∧ meroDeriv z₀ y / y = (n : MeroGerm z₀) * du) :
    MStep z₀ K θ du :=
  ⟨h0K, meroDeriv_isFieldDeriv z₀, fun x hx => h0K (ratSubfield_const z₀ x hx), hK, hdu, hθ,
    exp_transcendental_of_no_logDeriv (meroDeriv_isFieldDeriv z₀) hK hdu hθ0 hθ hno⟩
private lemma MStep.laurent {z₀ K Θ₁ du₁} (h : MStep z₀ K Θ₁ du₁) {Θ₂ bp bn : MeroGerm z₀}
    (hΘ₂0 : Θ₂ ≠ 0) (hbp : bp ∈ K) (hbn : bn ∈ K) (hbp0 : bp ≠ 0) {q : ℕ} (hq : 1 ≤ q)
    (hd : meroDeriv z₀ Θ₂ = (bp * Θ₁ ^ (q : ℤ) + bn * Θ₁ ^ (-(q : ℤ))) * Θ₂) :
    MStep z₀ (adjSub K Θ₁) Θ₂ (bp * Θ₁ ^ (q : ℤ) + bn * Θ₁ ^ (-(q : ℤ))) :=
  .mk' h.le h.2.diff (add_mem (mul_mem (adjSub_le hbp) (zpow_mem mem_adjSub _))
    (mul_mem (adjSub_le hbn) (zpow_mem mem_adjSub _))) hΘ₂0 hd fun n hn ⟨y, hy, hy0, hly⟩ =>
    h.2.no_laurent (mul_mem (natCast_mem _ n) hbp) (mul_mem (natCast_mem _ n) hbn)
      (mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) hbp0) hq
      ⟨y, hy, hy0, by linear_combination hly⟩
private lemma MStep.mono {z₀ K Θ₁ du₁} (h : MStep z₀ K Θ₁ du₁) {Θ₂ bp : MeroGerm z₀}
    (hΘ₂0 : Θ₂ ≠ 0) (hbp : bp ∈ K) (hbp0 : bp ≠ 0) (hd : meroDeriv z₀ Θ₂ = bp * Θ₁ * Θ₂) :
    MStep z₀ (adjSub K Θ₁) Θ₂ (bp * Θ₁) := by
  simpa using h.laurent hΘ₂0 hbp (zero_mem _) hbp0 (q := 1) le_rfl (by simpa using hd)
private lemma rat_no_logDeriv_poly (z₀ : ℂ) {S : ℂ[X]} (hS : S ≠ 0) :
    ¬ ∃ r ∈ ratSubfield z₀, r ≠ 0 ∧ meroDeriv z₀ r / r = toMero z₀ (fun z => eval z S) := by
  rintro ⟨r, hr, hr0, heq⟩; obtain ⟨P, Q, hQ0, rfl⟩ := (mem_ratSubfield_iff z₀ r).mp hr
  have hP0 : P ≠ 0 := fun h => hr0 (by simp [h, toMero_zero])
  have hpQ := toMero_poly_ne_zero z₀ hQ0; have hmul := (div_eq_iff hr0).mp heq
  rw [(meroDeriv_isFieldDeriv z₀).map_div, meroDeriv_poly, meroDeriv_poly, mul_div_assoc',
    div_eq_div_iff (pow_ne_zero 2 hpQ) hpQ] at hmul
  have pM (A : ℂ[X]) : toMero z₀ (fun z => eval z A) = evalMero z₀ A := rfl
  simp only [pM, ← map_pow, ← map_mul, ← map_sub] at hmul
  have hp2 : derivative P * Q - P * derivative Q = S * P * Q :=
    mul_right_cancel₀ hQ0 (by linear_combination poly_toMero_injective z₀ hmul)
  have hbd {A B : ℂ[X]} (h : derivative A * B ≠ 0) :
      (derivative A * B).natDegree < A.natDegree + B.natDegree :=
    (natDegree_mul (left_ne_zero_of_mul h) (right_ne_zero_of_mul h)).trans_lt <|
      Nat.add_lt_add_right (natDegree_derivative_lt fun z =>
        h (by simp [derivative_eq_zero.mpr z])) _
  have hlt : (derivative P * Q - P * derivative Q).natDegree < P.natDegree + Q.natDegree := by
    by_cases h1 : derivative P * Q = 0 <;> by_cases h2 : derivative Q * P = 0
    · exact (mul_ne_zero (mul_ne_zero hS hP0) hQ0
        (by rw [← hp2, h1, mul_comm P, h2, sub_zero])).elim
    · simpa [h1, mul_comm P, add_comm] using hbd h2
    · simpa [mul_comm P, h2] using hbd h1
    · exact (natDegree_sub_le _ _).trans_lt
        (max_lt (hbd h1) (by simpa [mul_comm P, add_comm] using hbd h2))
  rw [hp2, natDegree_mul (mul_ne_zero hS hP0) hQ0, natDegree_mul hS hP0] at hlt; omega
private lemma rat_risch_poly_ode (z₀ : ℂ) {S A : ℂ[X]} (hS : 1 ≤ S.natDegree) {r : MeroGerm z₀}
    (hr : r ∈ ratSubfield z₀)
    (hode : meroDeriv z₀ r + toMero z₀ (fun z => eval z S) * r = toMero z₀ (fun z => eval z A)) :
    ∃ R : ℂ[X], derivative R + S * R = A ∧ (R ≠ 0 → A.natDegree = R.natDegree + S.natDegree) := by
  obtain ⟨P₀, Q₀, hQ₀0, rfl⟩ := (mem_ratSubfield_iff z₀ r).mp hr
  let g := EuclideanDomain.gcd P₀ Q₀
  have hg0 : g ≠ 0 := fun h => hQ₀0 (EuclideanDomain.gcd_eq_zero_iff.mp h).2
  obtain ⟨⟨P, hP⟩, Q, hQ⟩ := (⟨EuclideanDomain.gcd_dvd_left P₀ Q₀,
    EuclideanDomain.gcd_dvd_right P₀ Q₀⟩ : (g ∣ P₀) ∧ (g ∣ Q₀))
  have hQ0 : Q ≠ 0 := right_ne_zero_of_mul (hQ ▸ hQ₀0)
  have hcop : IsCoprime Q P := EuclideanDomain.gcd_isUnit_iff.mp <|
    let ⟨v, hv⟩ := EuclideanDomain.dvd_gcd
      (hP ▸ mul_dvd_mul_left g (EuclideanDomain.gcd_dvd_right Q P))
      (hQ ▸ mul_dvd_mul_left g (EuclideanDomain.gcd_dvd_left Q P))
    .of_mul_eq_one v (mul_left_cancel₀ hg0 (by linear_combination hv.symm))
  have pM (T) : toMero z₀ (fun z => eval z T) = evalMero z₀ T := rfl
  have hpQ := toMero_poly_ne_zero z₀ hQ0; have hgM : evalMero z₀ g ≠ 0 := toMero_poly_ne_zero z₀ hg0
  rw [show toMero z₀ (fun z => eval z P₀) / toMero z₀ (fun z => eval z Q₀) =
      toMero z₀ (fun z => eval z P) / toMero z₀ (fun z => eval z Q) by
        rw [pM P₀, pM Q₀, pM P, pM Q, show P₀ = g * P from hP, show Q₀ = g * Q from hQ, map_mul,
          map_mul, mul_div_mul_left _ _ hgM],
    (meroDeriv_isFieldDeriv z₀).map_div, meroDeriv_poly, meroDeriv_poly, mul_div_assoc',
    ← mul_div_mul_right (_ * _) _ hpQ, ← sq, ← add_div, div_eq_iff (pow_ne_zero 2 hpQ)] at hode
  simp only [pM, ← map_pow, ← map_mul, ← map_sub, ← map_add] at hode
  have hp := poly_toMero_injective z₀ hode
  have hd : Q ∣ derivative Q :=
    hcop.dvd_of_dvd_mul_left ⟨derivative P + S * P - A * Q, by linear_combination -hp⟩
  obtain ⟨c, rfl⟩ := natDegree_eq_zero.mp <| by_contra fun h =>
    (natDegree_le_of_dvd hd fun z => h (derivative_eq_zero.mp z)).not_gt (natDegree_derivative_lt h)
  rw [derivative_C, mul_zero, sub_zero] at hp; let R := C c⁻¹ * P
  have hcc : C c⁻¹ * C c = 1 := by rw [← C_mul, inv_mul_cancel₀ (C_ne_zero.mp hQ0), C_1]
  have hR : derivative R + S * R = A := by
    rw [derivative_C_mul, mul_left_comm S, ← mul_add, mul_right_cancel₀ hQ0
      (show (derivative P + S * P) * C c = A * C c * C c by linear_combination hp)]
    linear_combination A * hcc
  refine ⟨R, hR, fun hR0 => ?_⟩; have hS0 : S ≠ 0 := by rintro rfl; simp at hS
  rw [← hR, add_comm, natDegree_add_eq_left_of_natDegree_lt
    (by rw [natDegree_mul hS0 hR0]; have := natDegree_derivative_le R; omega),
    natDegree_mul hS0 hR0, add_comm]
private lemma exp_poly_germ (z₀ : ℂ) (Q : ℂ[X]) : toMero z₀ (fun z => exp (eval z Q)) ≠ 0 ∧
    toMero z₀ (fun z => eval z (derivative Q)) ∈ ratSubfield z₀ ∧
    meroDeriv z₀ (toMero z₀ (fun z => exp (eval z Q))) =
      toMero z₀ (fun z => eval z (derivative Q)) * toMero z₀ (fun z => exp (eval z Q)) := by
  have han := aexp (poly_analyticAt Q z₀)
  refine ⟨toMero_ne_zero_of_eval han (exp_ne_zero _), poly_mem_ratSubfield z₀ _, ?_⟩
  rw [meroDeriv_toMero_of_hasDerivAt han (Eventually.of_forall fun z =>
    (Q.hasDerivAt z).cexp.congr_deriv (mul_comm _ _)), toMero_mul (poly_analyticAt _ z₀) han]
private lemma exp_poly_step (z₀ : ℂ) {Q : ℂ[X]} (hQ : 1 ≤ Q.natDegree) :
    MStep z₀ (ratSubfield z₀) (toMero z₀ (fun z => exp (eval z Q)))
      (toMero z₀ (fun z => eval z (derivative Q))) :=
  let ⟨h0, hdu, hd⟩ := exp_poly_germ z₀ Q
  .mk' le_rfl (ratSubfield_isDiffSubfield z₀) hdu h0 hd fun n hn ⟨y, hy, hy0, hly⟩ =>
    rat_no_logDeriv_poly z₀ (S := C (n : ℂ) * derivative Q)
      (mul_ne_zero (C_ne_zero.mpr (by exact_mod_cast (by omega : n ≠ 0)))
        fun h => by have := derivative_eq_zero.mp h; omega) ⟨y, hy, hy0, by
      simp only [hly, toMero_natCast, ← toMero_mul analyticAt_const (poly_analyticAt _ z₀),
        eval_mul, eval_C]⟩
private lemma exp_linear_step (z₀ : ℂ) {ω : ℂ} (hω : ω ≠ 0) :
    MStep z₀ (ratSubfield z₀) (toMero z₀ (fun z => exp (ω * z))) (constMero z₀ ω) := by
  rw [constMero_eq]; have h := exp_poly_step z₀ (Q := C ω * X) (by rw [natDegree_C_mul_X ω hω])
  simpa only [eval_mul, eval_C, eval_X, derivative_C_mul, derivative_X, mul_one] using h
private lemma toMero_exp_int (z₀ : ℂ) {g : ℂ → ℂ} (hg : AnalyticAt ℂ g z₀) (k : ℤ) :
    toMero z₀ (fun z => exp ((k : ℂ) * g z)) = toMero z₀ (fun z => exp (g z)) ^ k := by
  simp only [exp_int_mul]; cases k with
  | ofNat n => exact toMero_pow (aexp hg) n
  | negSucc n =>
    rw [zpow_negSucc, ← toMero_pow (aexp hg),
      ← toMero_inv ((aexp hg).fun_pow _) (pow_ne_zero _ (exp_ne_zero _))]; rfl
private def NoMeroPrim (z₀ : ℂ) (g' : ℂ → ℂ) : Prop :=
  ∃ (K : Subfield (MeroGerm z₀)) (hK : IsDiffSubfield (meroDeriv z₀) K) (hg : toMero z₀ g' ∈ K),
    ratSubfield z₀ ≤ K ∧ ¬ HasLiouvilleForm (fun x : K => ⟨meroDeriv z₀ x.1, hK x.1 x.2⟩) ⟨_, hg⟩
private lemma not_liouville_of_deriv {g g' : ℂ → ℂ} (hg' : AnalyticOnNhd ℂ g' Set.univ)
    (hd : ∀ᶠ t in 𝓝 0, HasDerivAt g (g' t) t) (hno : ∀ z₀, NoMeroPrim z₀ g') :
    ¬ IsLiouvilleElementary g := fun ⟨h, hq, U, hUo, hUc, h0U, hhan, z₀, hzU, hha, L, hL, hhL⟩ => by
  obtain ⟨K, hK, hgK, h0K, hnLF⟩ := hno z₀
  have hall := (hhan.deriv.sub fun z _ => hg' z trivial)
    |>.eqOn_zero_of_preconnected_of_eventuallyEq_zero hUc h0U
      (by filter_upwards [hq.deriv, hd] with t h1 h2; simp [h1, h2.deriv])
  exact hnLF <| hasLiouvilleForm_of_elem_primitive (meroDeriv_isFieldDeriv z₀)
    (ratSubfield_const z₀) h0K hK hL hgK hhL <| (meroDeriv_toMero hha).trans <|
      toMero_congr <| eventually_of_mem (hUo.mem_nhds hzU) fun _ hz => sub_eq_zero.mp (hall hz)
private lemma hasLiouvilleForm_sub_deriv {F : Type*} [Field F] {DF : F → F} (hDF : IsFieldDeriv DF)
    {g v : F} (hg : HasLiouvilleForm DF g) : HasLiouvilleForm DF (g - DF v) :=
  let ⟨w, m, c, u, hc, hu, heq⟩ := hg; ⟨w - v, m, c, u, hc, hu, by rw [heq, hDF.map_sub]; ring⟩
private noncomputable def intPoly (P : ℂ[X]) : ℂ[X] :=
  ∑ k ∈ Finset.range (P.natDegree + 1), monomial (k + 1) (P.coeff k / ((k : ℂ) + 1))
private lemma intPoly_eval_zero (P : ℂ[X]) : eval 0 (intPoly P) = 0 := by
  simp [intPoly, eval_finsetSum]
open Finset in
private lemma derivative_intPoly (P : ℂ[X]) : derivative (intPoly P) = P := by
  ext m; simp only [intPoly, derivative_sum, derivative_monomial, finsetSum_coeff, coeff_monomial,
    Nat.add_sub_cancel]
  by_cases hm : m < P.natDegree + 1
  · rw [sum_eq_single m (fun _ _ hk => if_neg hk) (by simp [hm]), if_pos rfl, Nat.cast_add,
      Nat.cast_one, div_mul_cancel₀ _ (Nat.cast_add_one_ne_zero m)]
  · rw [sum_eq_zero fun k hk => if_neg (by have := mem_range.mp hk; omega),
      coeff_eq_zero_of_natDegree_lt (by omega)]
private lemma MStep.no_coeff {z₀ K θ du} (h : MStep z₀ K θ du) (P₀ : ℂ[X]) {g' : ℂ → ℂ}
    {ι : Type*} (s : Finset ι) {k : ℤ} (hk : k ≠ 0) {a : MeroGerm z₀} (ha : a ∈ K)
    (b : ι → MeroGerm z₀) (hb : ∀ i ∈ s, b i ∈ K) (ev : ι → ℤ) (hev : ∀ i ∈ s, ev i ≠ k)
    (hsp : toMero z₀ g' = evalMero z₀ P₀ + (a * θ ^ k + ∑ i ∈ s, b i * θ ^ ev i))
    (hno : ∀ u ∈ K, meroDeriv z₀ u + (k : MeroGerm z₀) * du * u ≠ a) : NoMeroPrim z₀ g' := by
  have hr : a * θ ^ k + ∑ i ∈ s, b i * θ ^ ev i ∈ adjSub K θ :=
    add_mem (mul_mem (adjSub_le ha) (zpow_mem mem_adjSub k))
      (sum_mem fun i hi => mul_mem (adjSub_le (hb i hi)) (zpow_mem mem_adjSub _))
  refine ⟨_, h.2.diff, hsp ▸ add_mem (h.le (poly_mem_ratSubfield z₀ P₀)) hr, h.le, fun hLF => ?_⟩
  have hLF' : HasLiouvilleForm (fun x : adjSub K θ => ⟨meroDeriv z₀ x.1, h.2.diff x.1 x.2⟩)
      ⟨_, hr⟩ := by
    convert hasLiouvilleForm_sub_deriv ((meroDeriv_isFieldDeriv z₀).restrict h.2.diff)
      (v := ⟨_, h.le (poly_mem_ratSubfield z₀ (intPoly P₀))⟩) hLF using 1
    exact Subtype.ext (by
      change _ = toMero z₀ g' - meroDeriv z₀ _
      rw [meroDeriv_poly, derivative_intPoly, hsp]; exact (add_sub_cancel_left _ _).symm)
  obtain ⟨u, hu, he⟩ := h.2.risch_coeff s hk ha b hb ev hev hr rfl hLF'; exact hno u hu he.symm
private lemma MStep.no_pm {z₀ K θ du} (h : MStep z₀ K θ du) (P₀ : ℂ[X]) {g' : ℂ → ℂ}
    {a₁ a₂ : MeroGerm z₀} (ha₁ : a₁ ∈ K) (ha₂ : a₂ ∈ K)
    (hsp : toMero z₀ g' = evalMero z₀ P₀ + (a₁ * θ + a₂ * θ⁻¹))
    (hno : ∀ u ∈ K, meroDeriv z₀ u + du * u ≠ a₁) : NoMeroPrim z₀ g' :=
  h.no_coeff P₀ ({0} : Finset (Fin 1)) (k := 1) one_ne_zero ha₁ (fun _ => a₂) (fun _ _ => ha₂)
    (fun _ => -1) (by simp) (by simpa using hsp) (by simpa using hno)
private lemma not_liouville_poly_exp {g : ℂ → ℂ} (P₀ A Q : ℂ[X]) (hQ : 2 ≤ Q.natDegree)
    (hA0 : A ≠ 0) (hAd : A.natDegree < Q.natDegree - 1)
    (hd : ∀ᶠ t in 𝓝 0, HasDerivAt g (eval t P₀ + eval t A * exp (eval t Q)) t) :
    ¬ IsLiouvilleElementary g :=
  not_liouville_of_deriv (fun z _ => (poly_analyticAt P₀ z).fun_add
    ((poly_analyticAt A z).fun_mul (aexp (poly_analyticAt Q z)))) hd fun z₀ =>
    (exp_poly_step z₀ (Q := Q) (by omega)).no_pm P₀ (poly_mem_ratSubfield z₀ A) (zero_mem _)
      (by rw [zero_mul, add_zero, toMero_add (poly_analyticAt P₀ z₀) ((poly_analyticAt A z₀).fun_mul
            (aexp (poly_analyticAt Q z₀))), toMero_mul (poly_analyticAt A z₀)
            (aexp (poly_analyticAt Q z₀))]; rfl) fun u hu he => by
        have := natDegree_derivative Q
        obtain ⟨R, hR, hRd⟩ := rat_risch_poly_ode z₀ (by omega) hu he
        have := hRd fun h0 => hA0 (by rw [← hR, h0, derivative_zero, mul_zero, add_zero]); omega
private noncomputable def prefixPoly : ℕ → ℂ[X] | 0 => 0 | k + 1 => intPoly (1 + prefixPoly k)
open Finset in
private lemma prefixPoly_props (k : ℕ) : eval 0 (prefixPoly k) = 0 ∧ (prefixPoly k).natDegree ≤ k ∧
    (1 ≤ k → (prefixPoly k).coeff k ≠ 0) := by
  induction k with
  | zero => simp [prefixPoly]
  | succ k ih =>
    refine ⟨by simp [prefixPoly, intPoly_eval_zero], ?_, fun _ => ?_⟩
    · dsimp only [prefixPoly, intPoly]
      refine (natDegree_sum_le _ _).trans (Finset.sup_le fun j hj =>
        (natDegree_monomial_le (a := _)).trans ?_)
      have := (natDegree_add_le 1 (prefixPoly k)).trans (max_le (by simp) ih.2.1)
      have := mem_range.mp hj; omega
    · have hck : (1 + prefixPoly k).coeff k ≠ 0 := match k with
        | 0 => by simp [prefixPoly] | k + 1 => by simpa [coeff_one] using ih.2.2 k.succ_pos
      simp only [prefixPoly, intPoly, finsetSum_coeff, coeff_monomial, Nat.add_right_cancel_iff]
      rw [sum_eq_single k (fun _ _ hj => if_neg hj)
        (by simp [Nat.lt_succ_of_le (le_natDegree_of_ne_zero hck)]), if_pos rfl]
      exact div_ne_zero hck (Nat.cast_add_one_ne_zero k)
open Finset in
/-- For every `n ≥ 1`, an entire ODE has elementary polynomial iterates for `k < n` only. -/
theorem question2_polynomial_prefix_irreversible {n : ℕ} (hn : 1 ≤ n) :
    ∃ (f : ℂ × ℂ → ℂ) (φ : ℕ → ℂ → ℂ),
      IsElementary2At f (0, 0) ∧ IsElementary2Analytic f ∧ IsPicardSeq f φ ∧
      (∀ k < n, IsElementaryAt (φ k) 0 ∧ IsElementaryAnalytic (φ k)) ∧
      ¬ IsLiouvilleElementary (φ n) ∧ ¬ IsElementaryAnalytic (φ n) ∧
      (∀ m ≥ n, ¬ IsLiouvilleAt (φ m) 0 ∧ ¬ IsElementaryAt (φ m) 0) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hn; let d := r * r + 2
  let f (p : ℂ × ℂ) :=
    1 + p.2 + exp (p.1 ^ d) * ∏ j ∈ Finset.range r, (p.2 - eval p.1 (prefixPoly j))
  have hfe : IsElementary2At f (0, 0) := ((IsElementary2At.const 1 _).add (.snd _)).add
    (((IsElementary2At.fst _).pow d).cexp.mul (.finset_prod _ _ _ fun j _ =>
      (IsElementary2At.snd _).sub (.of_fst (p₀ := (0, 0)) (.poly _ 0))))
  obtain ⟨φ, hφ, _⟩ := (exists_unique_picardSeq hfe.analyticAt).1
  have hpre (k) (hk : k ≤ r) : φ k =ᶠ[𝓝 0] fun t => eval t (prefixPoly k) := by
    induction k with
    | zero => simpa [prefixPoly] using hφ.1
    | succ k ih =>
      refine eventuallyEq_of_hasDerivAt_eq ((hφ.2 k).1.trans (prefixPoly_props _).1.symm)
        (hφ.2 k).2 ((ih (by omega)).mono fun t ht => ((prefixPoly (k + 1)).hasDerivAt t).congr_deriv
          <| ?_)
      have hp0 := prod_eq_zero (mem_range.mpr (by omega : k < r))
        (f := fun j => φ k t - eval t (prefixPoly j)) (by rw [ht, sub_self])
      dsimp only [f]
      rw [hp0, mul_zero, add_zero, prefixPoly, derivative_intPoly, eval_add, eval_one, ht]
  let A : ℂ[X] := ∏ j ∈ Finset.range r, (prefixPoly r - prefixPoly j)
  have hA0 : A ≠ 0 := prod_ne_zero_iff.mpr fun j hj h0 =>
    have hjr := mem_range.mp hj; (prefixPoly_props r).2.2 (by omega) <| by
      rw [sub_eq_zero.mp h0, coeff_eq_zero_of_natDegree_lt ((prefixPoly_props j).2.1.trans_lt hjr)]
  have hAd : A.natDegree ≤ r * r := (natDegree_prod_le _ _).trans <| (sum_le_sum fun j hj =>
    (natDegree_sub_le _ _).trans (max_le (prefixPoly_props r).2.1
      ((prefixPoly_props j).2.1.trans (mem_range.mp hj).le))).trans (by simp)
  have hnL := not_liouville_poly_exp (1 + prefixPoly r) A (X ^ d) (by rw [natDegree_X_pow]; omega)
    hA0 (by rw [natDegree_X_pow]; omega) <| by
      filter_upwards [(hφ.2 r).2, hpre r le_rfl] with t hd ht
      exact hd.congr_deriv (by simp [f, A, ht, eval_prod, mul_comm])
  let Py : ℂ[X][X] := ∏ j ∈ Finset.range r, (X - C (prefixPoly j))
  have hdPy : Py.natDegree < r + 2 := Nat.lt_succ_of_le <| Nat.le_succ_of_le <|
    (natDegree_prod_le _ _).trans <| (sum_le_sum fun _ _ => (natDegree_sub_le (X : ℂ[X][X]) _).trans
      (max_le natDegree_X_le (by simp))).trans (by simp)
  let ac (i : Fin (r + 2)) (t : ℂ) := (if i.1 < 2 then 1 else 0) + exp (t ^ d) * eval t (Py.coeff i)
  have hac (i) : IsLiouvilleAt (ac i) 0 := isElementaryAt_isLiouvilleAt <|
    (IsElementaryAt.const _ 0).add (((IsElementaryAt.id 0).pow d).cexp.mul (.poly _ 0))
  have hrat : ∀ᶠ p : ℂ × ℂ in 𝓝 (0, 0), f p * ∑ j : Fin 1, (1 : ℂ) * p.2 ^ j.1 =
      ∑ i : Fin (r + 2), ac i p.1 * p.2 ^ i.1 := Eventually.of_forall fun p => by
    simp only [Fin.sum_univ_one, Fin.val_zero, pow_zero, mul_one, ac, add_mul, sum_add_distrib,
      mul_assoc, ← mul_sum]
    have h1 : ∑ i : Fin (r + 2), (if i.1 < 2 then (1 : ℂ) else 0) * p.2 ^ i.1 = 1 + p.2 := by
      rw [Fin.sum_univ_eq_sum_range (fun k => (if k < 2 then (1 : ℂ) else 0) * p.2 ^ k),
        ← Finset.sum_subset (range_mono (by omega : 2 ≤ r + 2))
          (fun k _ hk => by rw [if_neg (by simpa using hk), zero_mul]),
        sum_range_succ, sum_range_one]; simp
    have h2 : ∑ k ∈ Finset.range (r + 2), eval p.1 (Py.coeff k) * p.2 ^ k =
        ∏ j ∈ Finset.range r, (p.2 - eval p.1 (prefixPoly j)) :=
      (eval₂_eq_sum_range' (f := evalRingHom p.1) (x := p.2) hdPy).symm.trans
        (by change (eval₂RingHom (evalRingHom p.1) p.2) Py = _; simp [Py, map_prod])
    rw [h1, Fin.sum_univ_eq_sum_range (fun k => eval p.1 (Py.coeff k) * p.2 ^ k), h2]
  exact ⟨f, φ, hfe, hfe.isElementary2Analytic, hφ, fun k hk => by
      have he := (IsElementaryAt.poly _ 0).congr (hpre k (by omega)).symm
      exact ⟨he, he.isElementaryAnalytic⟩,
    hnL, mt isElementaryAnalytic_isLiouville hnL, picard_nonelementary_irreversible hfe.analyticAt
      hac (fun _ => isLiouvilleAt_const 1 0) (by simp) hrat hφ
      (mt isLiouvilleAt_isLiouvilleElementary hnL)⟩

/-- Complete answer to MathOverflow 484201 Question 2: failure index `n` occurs iff `1 ≤ n`. -/
theorem mathoverflow_484201_question2 :
    ∀ n : ℕ,
      (∃ (f : ℂ × ℂ → ℂ) (φ : ℕ → ℂ → ℂ),
        IsElementary2Analytic f ∧ IsPicardSeq f φ ∧
        (∀ k < n, IsElementaryAnalytic (φ k)) ∧
        ¬ IsElementaryAnalytic (φ n)) ↔ 1 ≤ n := by
  rintro (_ | n)
  · exact ⟨fun ⟨_, _, _, hφ, _, hn⟩ =>
      (hn ((IsElementaryAt.const 0 0).congr hφ.1.symm).isElementaryAnalytic).elim, by omega⟩
  · exact ⟨fun _ => n.succ_pos, fun hn =>
      let ⟨f, φ, _, hfa, hφ, hlt, _, hnot, _⟩ := question2_polynomial_prefix_irreversible hn
      ⟨f, φ, hfa, hφ, fun k hk => (hlt k hk).2, hnot⟩⟩
private lemma const_linear_irrev {a : ℂ → ℂ} {c : ℂ} (hc : c ≠ 0) (ha : ∀ z, IsElementaryAt a z)
    {φ} (hφ : IsPicardSeq (fun p => a p.1 + c * p.2) φ) {n} (hn : ¬ IsLiouvilleElementary (φ n)) :
    ∀ m ≥ n, ¬ IsLiouvilleElementary (φ m) :=
  picard_linear_nonelementary_irreversible (b := fun _ => c) (F := ∅) (by simp)
    (fun z _ => isElementaryAt_isLiouvilleAt (ha z)) (fun z _ => isLiouvilleAt_const c z)
    ⟨0, by simp [hc]⟩ hφ hn
private noncomputable def hermiteStep : ℕ → ℂ[X]
  | 0 => 1 | j + 1 => derivative (hermiteStep j) + 2 * X * hermiteStep j
open Finset in
/-- Constant-linear realization of every Picard failure index `n ≥ 1` with irreversibility. -/
theorem question2_constant_linear_family {n : ℕ} (hn : 1 ≤ n) :
    ∃ (a : ℂ → ℂ) (φ : ℕ → ℂ → ℂ),
      IsElementaryAt a 0 ∧ IsPicardSeq (fun p => a p.1 + p.2) φ ∧
      (∀ k < n, IsElementaryAt (φ k) 0 ∧ IsElementaryAnalytic (φ k)) ∧
      (∀ m ≥ n, ¬ IsLiouvilleElementary (φ m) ∧ ¬ IsElementaryAnalytic (φ m)) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hn
  let e2 (z) : IsElementaryAt (fun t => exp (t ^ 2)) z := ((IsElementaryAt.id z).pow 2).cexp
  let a (t) := eval t (hermiteStep r) * exp (t ^ 2)
  have ha (z) : IsElementaryAt a z := (IsElementaryAt.poly _ z).mul (e2 z)
  obtain ⟨φ, hφ, _⟩ := (exists_unique_picardSeq
    ((IsElementary2At.of_fst (p₀ := (0, 0)) (ha 0)).add (.snd _)).analyticAt).1
  let remP : ℕ → ℂ[X] := Nat.rec 0 fun j q => intPoly q - C (eval 0 (hermiteStep (r - (j + 1))))
  let J (s t) := eval t (hermiteStep (r - s)) * exp (t ^ 2) + eval t (remP s)
  have hJd (s) (hs : s < r) (t) : HasDerivAt (J (s + 1)) (J s t) t :=
    ((((hermiteStep _).hasDerivAt t).mul (hasDerivAt_pow 2 t).cexp).congr_deriv
      (by rw [← show r - (s + 1) + 1 = r - s by omega]; simp [hermiteStep]; ring)).add
      (by simpa [remP, derivative_intPoly] using (remP (s + 1)).hasDerivAt t)
  let E (k t) := ∑ s ∈ Finset.range k, J (s + 1) t
  have hEe (k z) : IsElementaryAt (E k) z :=
    .finset_sum _ _ z fun _ _ => ((IsElementaryAt.poly _ z).mul (e2 z)).add (.poly _ z)
  have hφe (k) (hk : k ≤ r) : φ k =ᶠ[𝓝 0] E k := by
    induction k with
    | zero => simpa [E] using hφ.1
    | succ k ih =>
      exact eventuallyEq_of_hasDerivAt_eq
        ((hφ.2 k).1.trans (by simp [E, J, remP, intPoly_eval_zero])) (hφ.2 k).2
        ((ih (by omega)).mono fun t ht => (HasDerivAt.fun_sum fun s hs => hJd s
          (by have := mem_range.mp hs; omega) t).congr_deriv
            (by rw [sum_range_succ' (J · t), ht]; simp [E, J, remP, a, add_comm]))
  have hns := not_liouville_poly_exp (g := fun w => φ (r + 1) w - E r w) (remP r) 1 (X ^ 2)
    (by simp) one_ne_zero (by simp) <| by
      filter_upwards [(hφ.2 r).2, hφe r le_rfl] with t hd ht
      refine (hd.sub (.fun_sum fun s hs => hJd s (mem_range.mp hs) t)).congr_deriv ?_
      rw [ht, show a t = J 0 t by simp [J, remP, a],
        show eval t (remP r) + eval t (1 : ℂ[X]) * exp (eval t (X ^ 2 : ℂ[X])) = J r t by
          simp [J, hermiteStep, add_comm]]
      linear_combination sum_range_succ (J · t) r - sum_range_succ' (J · t) r
  have hirr := const_linear_irrev one_ne_zero ha (by simpa only [one_mul] using hφ)
    fun ⟨h, hq, U, ho, hc, h0, han, z₀, hz, hL⟩ => hns ⟨fun z => h z - E r z, hq.sub .rfl, U, ho,
      hc, h0, han.sub fun z _ => (hEe r z).analyticAt, z₀, hz,
      isLiouvilleAt_sub hL (isElementaryAt_isLiouvilleAt (hEe r z₀))⟩
  exact ⟨a, φ, ha 0, hφ, fun k hk =>
      let he := (hEe k 0).congr (hφe k (by omega)).symm; ⟨he, he.isElementaryAnalytic⟩,
    fun m hm => ⟨hirr m hm, mt isElementaryAnalytic_isLiouville (hirr m hm)⟩⟩
private lemma affine_exp_phi3_obstruction {c₀ cp cm α : ℂ} (hα : α ≠ 0) (hcp : cp ≠ 0)
    (hv : c₀ + cp + cm ≠ 0) {g : ℂ → ℂ} (hd : ∀ᶠ t in 𝓝 0, HasDerivAt g (let v := c₀ + cp + cm
      let ψ₂ := c₀ * t + cp / (α * v) * (exp (α * v * t) - 1) -
        cm / (α * v) * (exp (-(α * v * t)) - 1)
      c₀ + cp * exp (α * ψ₂) + cm * exp (-(α * ψ₂))) t)
    (hL : IsLiouvilleElementary g) : cm = 0 ∧ ∃ m : ℕ, 2 ≤ m ∧ c₀ = (m : ℂ) * (c₀ + cp + cm) := by
  by_contra hnot; let v := c₀ + cp + cm; have hαv := mul_ne_zero hα hv
  let κ := exp (-(cp / v) + cm / v)
  let E₂ (z : ℂ) := exp (cp / v * exp (α * v * z) - cm / v * exp (-(α * v) * z))
  have hEa (z) : AnalyticAt ℂ E₂ z := by dsimp [E₂]; fun_prop
  have hEd (z) : HasDerivAt E₂
      ((α * cp * exp (α * v * z) + α * cm * exp (-(α * v) * z)) * E₂ z) z := by
    have hl (β : ℂ) := ((hasDerivAt_id z).const_mul β).cexp
    exact ((((hl _).const_mul _).sub ((hl _).const_mul _)).cexp).congr_deriv
      (by change E₂ z * _ = _; simp only [id, mul_one]; field_simp [show v ≠ 0 from hv]; ring)
  let g' (z) := c₀ + (cp * κ * exp (α * c₀ * z) * E₂ z + cm * κ⁻¹ * exp (-(α * c₀) * z) * (E₂ z)⁻¹)
  refine not_liouville_of_deriv (g' := g')
    (fun z _ => by have := (hEa z).fun_inv (exp_ne_zero _); have := hEa z; fun_prop)
    (hd.mono fun t ht => ht.congr_deriv <| by
      dsimp only
      rw [show α * (c₀ * t + cp / (α * v) * (exp (α * v * t) - 1) - cm / (α * v) *
        (exp (-(α * v * t)) - 1)) = -(cp / v) + cm / v + α * c₀ * t + (cp / v * exp (α * v * t) -
        cm / v * exp (-(α * v) * t)) by rw [neg_mul (α * v)]; field_simp [hα, hv]; ring]
      simp only [g', E₂, κ, exp_add, exp_neg, mul_inv, neg_mul]; ring) (fun z₀ => ?_) hL
  have hnc {x} (hx : x ≠ 0) := rat_no_logDeriv_poly z₀ (S := C x) (C_ne_zero.mpr hx)
  let Θ (ω : ℂ) := toMero z₀ (fun z => exp (ω * z))
  have hexp {ω β : ℂ} {k : ℤ} (h : (k : ℂ) * ω = β) :
      toMero z₀ (fun z => exp (β * z)) = Θ ω ^ k := by
    simpa only [Θ, ← mul_assoc, h] using toMero_exp_int z₀ (g := (ω * ·)) (by fun_prop) k
  have hgm : toMero z₀ g' = evalMero z₀ (C c₀) + (constMero z₀ (cp * κ) * Θ (α * c₀) *
      toMero z₀ E₂ + constMero z₀ (cm * κ⁻¹) * Θ (-(α * c₀)) * (toMero z₀ E₂)⁻¹) := by
    have := hEa z₀; have := this.fun_inv (exp_ne_zero _)
    rw [toMero_add (by fun_prop) (by fun_prop), toMero_add (by fun_prop) (by fun_prop),
      toMero_mul (h := E₂) (by fun_prop) (by fun_prop),
      toMero_mul (h := fun z => (E₂ z)⁻¹) (by fun_prop) (by fun_prop), toMero_cmul _ (by fun_prop),
      toMero_cmul _ (by fun_prop), toMero_inv (hEa z₀) (exp_ne_zero _), ← constMero_eq]; rfl
  have hcore {Kb ω} {q : ℕ} (hE₁ : MStep z₀ Kb (Θ ω) (constMero z₀ ω)) (hq : 1 ≤ q)
      (hqω : (q : ℂ) * ω = α * v) (p : ℤ) {a₁ a₂} (ha₁ : a₁ ∈ Kb) (ha₂ : a₂ ∈ Kb) (ha₁0 : a₁ ≠ 0)
      (hsp : toMero z₀ g' = evalMero z₀ (C c₀) +
        (a₁ * Θ ω ^ p * toMero z₀ E₂ + a₂ * Θ ω ^ (-p) * (toMero z₀ E₂)⁻¹))
      (hnl : ∀ s : ℤ, s ≠ 0 →
        ¬ ∃ w ∈ Kb, w ≠ 0 ∧ meroDeriv z₀ w / w = (s : MeroGerm z₀) * constMero z₀ ω)
      (hnr : ¬ (cm = 0 ∧ ∃ m : ℕ, 1 ≤ m ∧ p = (m : ℤ) * q)) :=
    have hbp0 := constMero_ne (z₀ := z₀) (mul_ne_zero hα hcp)
    have hcK (x) := hE₁.1 (constMero_mem z₀ x)
    (hE₁.laurent (toMero_ne_zero_of_eval (hEa z₀) (exp_ne_zero _)) (hcK _) (hcK _) hbp0 hq <| by
      have := hEa z₀
      rw [meroDeriv_toMero_of_hasDerivAt this (Eventually.of_forall hEd),
        toMero_mul (by fun_prop) this, toMero_add (by fun_prop) (by fun_prop),
        toMero_cmul _ (by fun_prop), toMero_cmul _ (by fun_prop),
        hexp (ω := ω) (β := α * v) (k := (q : ℤ)) (by rw [Int.cast_natCast, hqω]),
        hexp (ω := ω) (β := -(α * v)) (k := -(q : ℤ))
          (by rw [Int.cast_neg, Int.cast_natCast, neg_mul, hqω])]).no_pm (C c₀)
      (mul_mem (adjSub_le ha₁) (zpow_mem mem_adjSub _))
      (mul_mem (adjSub_le ha₂) (zpow_mem mem_adjSub _)) hsp fun u hu he =>
      match hE₁.2.dichotomy (hcK _) (hcK _) ha₁ hbp0 ha₁0 hq p hu he with
      | ⟨_, .inl ⟨s, hs0, hsw⟩⟩ => hnl s hs0 hsw
      | ⟨h0, .inr hr⟩ =>
          hnr ⟨(mul_eq_zero.mp (by_contra fun h => constMero_ne h h0)).resolve_left hα, hr⟩
  have ha₁0 := constMero_ne (z₀ := z₀) (c := cp * κ) (mul_ne_zero hcp (exp_ne_zero _))
  by_cases hrat : ∃ q : ℕ, 1 ≤ q ∧ ∃ p : ℤ, (q : ℂ) * c₀ = (p : ℂ) * v
  · obtain ⟨q, hq, p, hpq⟩ := hrat; have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    let ω := α * v / q; have hω := div_ne_zero hαv hq0
    have hqω : (q : ℂ) * ω = α * v := mul_div_cancel₀ _ hq0
    have hpω : (p : ℂ) * ω = α * c₀ :=
      mul_right_cancel₀ hq0 (by linear_combination p * hqω - α * hpq)
    refine hcore (exp_linear_step z₀ hω) hq hqω p (constMero_mem z₀ _) (constMero_mem z₀ _) ha₁0
      (by dsimp only [Θ] at hgm; rw [hgm, hexp hpω, hexp (ω := ω) (β := -(α * c₀)) (k := -p)
        (by push_cast; linear_combination -hpω)])
      (fun s hs0 ⟨w, hw, hw0, he⟩ => hnc (mul_ne_zero (Int.cast_ne_zero.mpr hs0) hω)
        ⟨w, hw, hw0, by rw [he, ← map_intCast (constMero z₀), ← map_mul]; rfl⟩)
      fun ⟨h0, m, _, hm⟩ => ?_
    have hc₀m : c₀ = (m : ℂ) * v := mul_left_cancel₀ hq0 (by rw [hpq, hm]; push_cast; ring)
    exact hnot ⟨h0, m, by
      by_contra; obtain rfl : m = 1 := by omega
      exact hcp (by dsimp [v] at hc₀m; linear_combination -hc₀m - h0), hc₀m⟩
  · have hE₀ := exp_linear_step z₀ (mul_ne_zero hα fun h =>
      hrat ⟨1, le_rfl, 0, by rw [show c₀ = 0 from h, mul_zero, Int.cast_zero, zero_mul]⟩)
    have hnl (s : ℤ) (hs0 : s ≠ 0) : ¬ ∃ w ∈ adjSub (ratSubfield z₀) (Θ (α * c₀)), w ≠ 0 ∧
        meroDeriv z₀ w / w = (s : MeroGerm z₀) * constMero z₀ (α * v) := fun ⟨w, hw, hw0, he⟩ => by
      obtain ⟨k, w₀, hw₀, hw₀0, he₀⟩ :=
        hE₀.2.logDeriv hw hw0 (mul_mem (intCast_mem _ s) (constMero_mem z₀ _)) he
      have hl : (s : ℂ) * v - k * c₀ = 0 := by_contra fun hne => hnc (mul_ne_zero hα hne)
        ⟨w₀, hw₀, hw₀0, by
          rw [eq_sub_of_add_eq he₀.symm, ← map_intCast (constMero z₀), ← map_intCast (constMero z₀),
            ← map_mul, ← map_mul, ← map_sub]; exact congrArg (constMero z₀) (by ring)⟩
      have hk0 : k ≠ 0 := fun h => mul_ne_zero (Int.cast_ne_zero.mpr hs0) hv (by simpa [h] using hl)
      rcases k.natAbs_eq with hk | hk <;> refine hrat ⟨k.natAbs, Int.natAbs_pos.mpr hk0, ?_⟩
      · exact ⟨s, by rw [← Int.cast_natCast, ← hk]; linear_combination -hl⟩
      · exact ⟨-s, by
          have h1 := congrArg (Int.cast (R := ℂ)) hk; rw [Int.cast_neg, Int.cast_natCast] at h1
          rw [Int.cast_neg]; linear_combination hl + c₀ * h1⟩
    have hE₁' := exp_linear_step z₀ hαv
    exact hcore (.mk' hE₀.le hE₀.2.diff (adjSub_le (constMero_mem z₀ _)) hE₁'.2.ne_zero
        hE₁'.2.2.2.2.2.1 fun n hn ⟨y, hy, hy0, hly⟩ =>
          hnl n (by omega) ⟨y, hy, hy0, by rwa [Int.cast_natCast]⟩)
      le_rfl (by simp only [Nat.cast_one, one_mul]; rfl) 0
      (mul_mem (adjSub_le (constMero_mem z₀ (cp * κ))) mem_adjSub)
      (mul_mem (adjSub_le (constMero_mem z₀ (cm * κ⁻¹))) (inv_mem mem_adjSub))
      (mul_ne_zero ha₁0 hE₀.2.ne_zero)
      (by dsimp only [Θ] at hgm ⊢
          rw [hgm, hexp (ω := α * c₀) (β := -(α * c₀)) (k := -1) (by ring), zpow_neg_one,
            zpow_zero, mul_one, neg_zero, zpow_zero, mul_one])
      hnl fun ⟨_, _, _, h0⟩ => by omega
private lemma affine_exp_resonant_phi3_phi4 {α v : ℂ} (hα : α ≠ 0) (hv : v ≠ 0) {m : ℕ} (hm : 2 ≤ m)
    {φ : ℕ → ℂ → ℂ} (hφ : IsPicardSeq (fun p => (m : ℂ) * v + (1 - (m : ℂ)) * v * exp (α * p.2)) φ)
    (hφ2 : φ 2 =ᶠ[𝓝 0] fun t =>
      (m : ℂ) * v * t + (1 - (m : ℂ)) * v / (α * v) * (exp (α * v * t) - 1)) :
    IsElementaryAt (φ 3) 0 ∧ ¬ IsLiouvilleElementary (φ 4) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ m)
  have hr0 : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hrf0 : (r.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr r.factorial_ne_zero
  have h1mr : 1 - ((r + 1 : ℕ) : ℂ) = -(r : ℂ) := by push_cast; ring
  have hαv := mul_ne_zero hα hv; let mr : ℂ := ((r + 1 : ℕ) : ℂ)
  let S : ℂ[X] := ∑ j ∈ Finset.range (r + 1), monomial j ((r : ℂ) ^ j / j.factorial)
  let P₃ : ℂ[X] := C (r.factorial / (r : ℂ) ^ r * exp r) * S
  have hPo (u : ℂ) : eval u (derivative P₃) - r * eval u P₃ = -(r : ℂ) * exp r * u ^ r := by
    have hp : derivative S - C (r : ℂ) * S = -monomial r ((r : ℂ) ^ (r + 1) / r.factorial) := by
      ext k; simp only [S, coeff_sub, coeff_derivative, coeff_C_mul, coeff_neg, finsetSum_coeff,
        coeff_monomial, Finset.sum_ite_eq', Finset.mem_range, Nat.lt_succ_iff]
      split_ifs with h1 h2 h3 <;> first | omega | skip
      · simp only [pow_succ', Nat.factorial_succ]; push_cast
        field_simp [Nat.cast_add_one_ne_zero (R := ℂ) k]
        simp only [sub_self, mul_zero, zero_div, neg_zero]
      · simp only [show k = r by omega, pow_succ', mul_div_assoc, zero_mul, zero_sub]
      · simp only [zero_mul, mul_zero, sub_zero, neg_zero]
    have hs := congrArg (eval u) hp; rw [eval_sub, eval_mul, eval_C, eval_neg, eval_monomial] at hs
    simp only [P₃, derivative_C_mul, eval_mul, eval_C, mul_left_comm (r : ℂ), ← mul_sub, hs,
      pow_succ (r : ℂ)]; field_simp [hr0, hrf0]
  let E₁ (z) := exp (α * v * z); let E₂ (z) := exp (-(r : ℂ) * E₁ z)
  let c₃' := -(r : ℂ) * exp r * (α * v)
  have hud (z) : HasDerivAt E₁ (α * v * E₁ z) z := by
    simpa [E₁, mul_comm] using ((hasDerivAt_id z).const_mul (α * v)).cexp
  have hE₂d (z) : HasDerivAt E₂ (-(r : ℂ) * (α * v) * E₁ z * E₂ z) z :=
    (((hud z).const_mul _).cexp).congr_deriv (by change E₂ z * _ = _; ring)
  have hPd (z) : HasDerivAt (fun w => eval (E₁ w) P₃ * E₂ w) (c₃' * E₁ z ^ (r + 1) * E₂ z) z :=
    (((P₃.hasDerivAt _).comp z (hud z)).mul (hE₂d z)).congr_deriv <| by
      change eval (E₁ z) (derivative P₃) * _ * E₂ z + eval (E₁ z) P₃ * _ = _
      rw [pow_succ']; linear_combination α * v * E₁ z * E₂ z * hPo (E₁ z)
  let c₀₃ := eval 1 P₃ * E₂ 0; let ψ₃ (t) := mr * v * t + α⁻¹ * (eval (E₁ t) P₃ * E₂ t - c₀₃)
  have hφ3 : φ 3 =ᶠ[𝓝 0] ψ₃ := eventuallyEq_of_hasDerivAt_eq
    ((hφ.2 2).1.trans (by simp [ψ₃, E₁, c₀₃]))
    (by filter_upwards [(hφ.2 2).2, hφ2] with t hd ht; rwa [ht] at hd)
    (Eventually.of_forall fun t => (((hasDerivAt_id t).const_mul (mr * v)).add
      (((hPd t).sub_const c₀₃).const_mul α⁻¹)).congr_deriv <| by
        rw [mul_one, h1mr, show α * (mr * v * t + -(r : ℂ) * v / (α * v) * (E₁ t - 1)) =
          mr * (α * v * t) + r + -(r : ℂ) * E₁ t by field_simp [hα, hv]; ring,
          exp_add, exp_add, exp_nat_mul]; dsimp only [mr, c₃', E₁, E₂]; field_simp [hα])
  have heu : IsElementaryAt E₁ 0 := .exp_mul (α * v) 0
  refine ⟨(((IsElementaryAt.id 0).cmul _).add (((((IsElementaryAt.poly P₃ _).comp heu).mul
    (heu.cmul _).cexp).sub (.const c₀₃ 0)).cmul α⁻¹)).congr hφ3.symm, ?_⟩
  let κ₃ := -(r : ℂ) * v * exp (-c₀₃); let E₃ (z) := exp (eval (E₁ z) P₃ * E₂ z)
  have hE₁a (z) : AnalyticAt ℂ E₁ z := by dsimp [E₁]; fun_prop
  have hE₂a (z) : AnalyticAt ℂ E₂ z := aexp (analyticAt_const.fun_mul (hE₁a z))
  have hE₃a (z) : AnalyticAt ℂ E₃ z :=
    aexp (((poly_analyticAt P₃ _).comp (g := (eval · P₃)) (hE₁a z)).fun_mul (hE₂a z))
  refine not_liouville_of_deriv (g' := fun z => mr * v + κ₃ * E₁ z ^ (r + 1) * E₃ z)
    (fun z _ => by have := hE₁a z; have := hE₃a z; fun_prop)
    (by filter_upwards [(hφ.2 3).2, hφ3] with t hd ht; refine hd.congr_deriv ?_
        rw [ht, h1mr, show α * ψ₃ t = -c₀₃ + mr * (α * v * t) + eval (E₁ t) P₃ * E₂ t by
          simp [ψ₃, mul_add, mul_inv_cancel_left₀ hα]; ring, exp_add, exp_add, exp_nat_mul]
        dsimp [κ₃, E₁, E₃]; ring) fun z₀ => ?_
  have hE₁ := exp_linear_step z₀ hαv; let Θ₁ := toMero z₀ E₁; let hpr := (hE₁a z₀).fun_pow (r + 1)
  have hb₂0 := constMero_ne (z₀ := z₀) (mul_ne_zero (neg_ne_zero.mpr hr0) hαv)
  have hE₂ := hE₁.mono (toMero_ne_zero_of_eval (hE₂a z₀) (exp_ne_zero _)) (constMero_mem z₀ _) hb₂0
    (by rw [meroDeriv_toMero_of_hasDerivAt (hE₂a z₀) (Eventually.of_forall hE₂d),
          toMero_mul (analyticAt_const.fun_mul (hE₁a z₀)) (hE₂a z₀), toMero_cmul _ (hE₁a z₀)])
  have hmp (x) : constMero z₀ x * Θ₁ ^ (r + 1) ∈ adjSub _ Θ₁ :=
    mul_mem (adjSub_le (constMero_mem z₀ x)) (pow_mem mem_adjSub _)
  have hmp0 {x} (hx : x ≠ 0) : constMero z₀ x * Θ₁ ^ (r + 1) ≠ 0 :=
    mul_ne_zero (constMero_ne hx) (pow_ne_zero _ hE₁.2.ne_zero)
  have hg₂0 := hmp0 (x := c₃') (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hr0) (exp_ne_zero _)) hαv)
  have hE₃ := hE₂.mono (toMero_ne_zero_of_eval (hE₃a z₀) (exp_ne_zero _)) (hmp _) hg₂0 <| by
    have := hpr; have := hE₂a z₀
    rw [meroDeriv_toMero_of_hasDerivAt (hE₃a z₀) (Eventually.of_forall fun z =>
        (hPd z).cexp.congr_deriv (mul_comm _ _)), toMero_mul (by fun_prop) (hE₃a z₀),
      toMero_mul (by fun_prop) this, toMero_cmul _ hpr, toMero_pow (hE₁a z₀)]
  refine hE₃.no_pm (C (mr * v)) (adjSub_le (hmp κ₃)) (zero_mem _) (by
    have := hpr; have := hE₃a z₀
    rw [zero_mul, add_zero, toMero_add (by fun_prop) (by fun_prop), toMero_mul (by fun_prop) this,
      toMero_cmul _ hpr, toMero_pow (hE₁a z₀), ← constMero_eq]; rfl) fun u hu he =>
    match hE₂.2.dichotomy (hmp c₃') (zero_mem _) (hmp κ₃) hg₂0
      (hmp0 (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hr0) hv) (exp_ne_zero _))) (q := 1) le_rfl 0
      hu (by simpa only [Nat.cast_one, zpow_one, zpow_zero, mul_one, zero_mul, add_zero] using he)
    with
    | ⟨_, .inl ⟨s, hs0, w, hw, hw0, hw'⟩⟩ => hE₁.2.no_laurent
        (mul_mem (intCast_mem _ s) (constMero_mem z₀ _)) (zero_mem _)
        (mul_ne_zero (Int.cast_ne_zero.mpr hs0) hb₂0) le_rfl
        ⟨w, hw, hw0, by simpa [mul_assoc] using hw'⟩
    | ⟨_, .inr ⟨_, _, h0⟩⟩ => by omega
private lemma eq_mul_id {g : ℂ → ℂ} {v : ℂ} (h0 : g 0 = 0) (hd : ∀ᶠ t in 𝓝 0, HasDerivAt g v t) :
    g =ᶠ[𝓝 0] (v * ·) :=
  eventuallyEq_of_hasDerivAt_eq (h0.trans (mul_zero v).symm) hd
    (Eventually.of_forall fun t => by simpa using (hasDerivAt_id t).const_mul v)

end Mathoverflow484201

namespace OMABridge_mo_484201

open OMA.S_mo_484201

private lemma toM1 {g : ℂ → ℂ} {z₀ : ℂ} (h : IsElementaryAt g z₀) :
    Mathoverflow484201.IsElementaryAt g z₀ := by
  induction h with
  | const c z => exact .const c z
  | id z => exact .id z
  | exp z => exact .exp z
  | log hz => exact .log hz
  | add _ _ h1 h2 => exact .add h1 h2
  | sub _ _ h1 h2 => exact .sub h1 h2
  | mul _ _ h1 h2 => exact .mul h1 h2
  | div _ _ h0 h1 h2 => exact .div h1 h2 h0
  | comp _ _ h1 h2 => exact .comp h1 h2
  | congr _ he h1 => exact .congr h1 he
private lemma ofM1 {g : ℂ → ℂ} {z₀ : ℂ} (h : Mathoverflow484201.IsElementaryAt g z₀) :
    IsElementaryAt g z₀ := by
  induction h with
  | const c z => exact .const c z
  | id z => exact .id z
  | exp z => exact .exp z
  | log hz => exact .log hz
  | add _ _ h1 h2 => exact .add h1 h2
  | sub _ _ h1 h2 => exact .sub h1 h2
  | mul _ _ h1 h2 => exact .mul h1 h2
  | div _ _ h0 h1 h2 => exact .div h1 h2 h0
  | comp _ _ h1 h2 => exact .comp h1 h2
  | congr _ he h1 => exact .congr h1 he
private lemma toM2 {f : ℂ × ℂ → ℂ} {p₀ : ℂ × ℂ} (h : IsElementary2At f p₀) :
    Mathoverflow484201.IsElementary2At f p₀ := by
  induction h with
  | const c p => exact .const c p
  | fst p => exact .fst p
  | snd p => exact .snd p
  | add _ _ h1 h2 => exact .add h1 h2
  | sub _ _ h1 h2 => exact .sub h1 h2
  | mul _ _ h1 h2 => exact .mul h1 h2
  | div _ _ h0 h1 h2 => exact .div h1 h2 h0
  | comp₁ hφ _ h1 => exact .comp₁ (toM1 hφ) h1
  | congr _ he h1 => exact .congr h1 he
private lemma ofM2 {f : ℂ × ℂ → ℂ} {p₀ : ℂ × ℂ} (h : Mathoverflow484201.IsElementary2At f p₀) :
    IsElementary2At f p₀ := by
  induction h with
  | const c p => exact .const c p
  | fst p => exact .fst p
  | snd p => exact .snd p
  | add _ _ h1 h2 => exact .add h1 h2
  | sub _ _ h1 h2 => exact .sub h1 h2
  | mul _ _ h1 h2 => exact .mul h1 h2
  | div _ _ h0 h1 h2 => exact .div h1 h2 h0
  | comp₁ hφ _ h1 => exact .comp₁ (ofM1 hφ) h1
  | congr _ he h1 => exact .congr h1 he
lemma elemAn_iff (g : ℂ → ℂ) :
    IsElementaryAnalytic g ↔ Mathoverflow484201.IsElementaryAnalytic g :=
  ⟨fun ⟨h, he, U, ho, hc, h0, ha, z, hz, hl⟩ => ⟨h, he, U, ho, hc, h0, ha, z, hz, toM1 hl⟩,
    fun ⟨h, he, U, ho, hc, h0, ha, z, hz, hl⟩ => ⟨h, he, U, ho, hc, h0, ha, z, hz, ofM1 hl⟩⟩
lemma elem2An_iff (f : ℂ × ℂ → ℂ) :
    IsElementary2Analytic f ↔ Mathoverflow484201.IsElementary2Analytic f :=
  ⟨fun ⟨h, he, U, ho, hc, h0, ha, p, hp, hl⟩ => ⟨h, he, U, ho, hc, h0, ha, p, hp, toM2 hl⟩,
    fun ⟨h, he, U, ho, hc, h0, ha, p, hp, hl⟩ => ⟨h, he, U, ho, hc, h0, ha, p, hp, ofM2 hl⟩⟩

end OMABridge_mo_484201

theorem OMA.solution : type_of% @OMA.S_mo_484201.main := by
  intro n
  simp only [OMABridge_mo_484201.elem2An_iff, OMABridge_mo_484201.elemAn_iff]
  exact Mathoverflow484201.mathoverflow_484201_question2 n
