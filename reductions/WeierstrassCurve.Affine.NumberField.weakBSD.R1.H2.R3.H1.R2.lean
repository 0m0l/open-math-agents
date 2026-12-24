import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R1_H2_R3

/-!
# From two quadratic characters to one anti-invariant point

A predicate on the absolute Galois group denotes the kernel of a binary
character. Restrict to the field of the first character. The second
character now suffices to split the restricted class. After removing it,
the original cocycle is principal on the first kernel. Subtracting that
coboundary leaves just one value on the other coset, a trace-zero point.

The arithmetic obstruction in H3 is open. It tests finite divisibility
only for a single trace-zero point modulo differences of rational points
over a quadratic extension. The level may depend on the point.
-/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R1_H2_R3_H1_R2

open ContinuousCohomology WeierstrassCurve WeierstrassCurve.Affine CategoryTheory TopRep ContRepresentation
open OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R1_H2_R3
open scoped Classical

/-- The two coordinates of a lift to rational two-torsion give two binary
characters. Only vanishing on their common kernel is required. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    (∃ i : K, i ^ 2 = -1) →
    (∃ a b d : K, ∀ t : K,
      4 * t ^ 3 + E.b₂ * t ^ 2 + 2 * E.b₄ * t + E.b₆ = 4 * (t - a) * (t - b) * (t - d)) →
    ∀ x : E.tateShafarevich, 2 • x = 0 →
      ∃ (z : cocycles E.galoisRepresentation 1) (U V : Field.absoluteGaloisGroup K → Prop),
        π E.galoisRepresentation 1 z = x.val ∧
        IsOpen {s | U s} ∧ (∀ s t, U (s * t) ↔ (U s ↔ U t)) ∧
        IsOpen {s | V s} ∧ (∀ s t, V (s * t) ↔ (V s ↔ V t)) ∧
        ∀ s, U s → V s → ((homogeneousCochains E.galoisRepresentation).iCycles 1 z).1 1 s = 0

/-- Realize an open binary kernel as the image on absolute Galois groups.
The trivial character is allowed. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (U : Field.absoluteGaloisGroup K → Prop),
    IsOpen {s | U s} → (∀ s t, U (s * t) ↔ (U s ↔ U t)) →
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra K L),
      ∀ s, U s ↔ ∃ t, Field.absoluteGaloisGroup.map (algebraMap K L) t = s

/-- A trace-zero point outside the difference subgroup has a finite level
at which its binary cocycle cannot be lifted by a locally trivial cycle. -/
def H3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    (∃ i : K, i ^ 2 = -1) →
    (∃ a b d : K, ∀ t : K,
      4 * t ^ 3 + E.b₂ * t ^ 2 + 2 * E.b₄ * t + E.b₆ = 4 * (t - a) * (t - b) * (t - d)) →
    ∀ U : Field.absoluteGaloisGroup K → Prop,
      IsOpen {s | U s} → (∀ s t, U (s * t) ↔ (U s ↔ U t)) →
      ∀ t, ¬ U t → ∀ P : E.galoisRepresentation,
        (∀ s, U s → E.galoisRepresentation.ρ s P = P) →
        E.galoisRepresentation.ρ t P = -P →
        (¬ ∃ Q : E.galoisRepresentation, (∀ s, U s → E.galoisRepresentation.ρ s Q = Q) ∧
          E.galoisRepresentation.ρ t Q - Q = P) →
        ∃ n : ℕ, ∀ z : cocycles E.galoisRepresentation 1,
          π E.galoisRepresentation 1 z ∈ E.tateShafarevich →
          ¬ ∃ B : E.galoisRepresentation, ∀ s,
            (2 ^ n : ℕ) • ((homogeneousCochains E.galoisRepresentation).iCycles 1 z).1 1 s =
              E.galoisRepresentation.ρ s B - B + (if U s then 0 else P)

section Binary

variable {G M : Type*} [Group G] [AddCommGroup M]
  (act : G → M →+ M) (c : G → M) (U : G → Prop)

/-- A crossed homomorphism zero on the kernel is constant off it. -/
private lemma outside (hc : ∀ s t, c (s*t) = c s + act s (c t))
    (hu : ∀ s t, U (s*t) ↔ (U s ↔ U t)) (hz : ∀ s, U s → c s = 0)
    {t : G} (ht : ¬ U t) (s : G) (hs : ¬ U s) : c s = c t := by
  have h : U (t⁻¹*s) := by
    by_contra hn
    exact hs (by simpa using (hu t (t⁻¹*s)).mpr (iff_of_false ht hn))
  simpa [hz _ h] using hc t (t⁻¹*s)

/-- The value on the second coset is fixed by the kernel and negated
by the chosen coset representative. -/
private lemma trace_zero (hc : ∀ s t, c (s*t) = c s + act s (c t))
    (hu : ∀ s t, U (s*t) ↔ (U s ↔ U t)) (hz : ∀ s, U s → c s = 0)
    {t : G} (ht : ¬ U t) :
    (∀ s, U s → act s (c t) = c t) ∧ act t (c t) = -c t := by
  constructor
  · intro s hs
    have h := outside act c U hc hu hz ht (s*t) (fun h => ht ((hu s t).mp h |>.mp hs))
    rwa [hc, hz _ hs, zero_add] at h
  · exact eq_neg_of_add_eq_zero_right ((hc t t).symm.trans (hz _ ((hu t t).mpr Iff.rfl)))

end Binary

open Polynomial in
private lemma split_map {K L : Type} [Field K] [NumberField K] [Field L] [Algebra K L]
    (E : WeierstrassCurve.Affine K)
    (he : ∃ a b d : K, ∀ t : K,
      4 * t ^ 3 + E.b₂ * t ^ 2 + 2 * E.b₄ * t + E.b₆ = 4 * (t - a) * (t - b) * (t - d)) :
    ∃ a b d : L, ∀ t : L,
      4 * t ^ 3 + (E⁄L).b₂ * t ^ 2 + 2 * (E⁄L).b₄ * t + (E⁄L).b₆ =
        4 * (t - a) * (t - b) * (t - d) := by
  obtain ⟨a, b, d, h⟩ := he
  have hp : 4 * X ^ 3 + C E.b₂ * X ^ 2 + 2 * C E.b₄ * X + C E.b₆ =
      4 * (X - C a) * (X - C b) * (X - C d) := by
    apply Polynomial.funext
    intro x
    simpa using h x
  refine ⟨algebraMap K L a, algebraMap K L b, algebraMap K L d, fun x => ?_⟩
  rw [show (E⁄L) = WeierstrassCurve.map E (algebraMap K L) from rfl, map_b₂, map_b₄, map_b₆]
  simpa [map_ofNat] using congrArg (aeval x) hp

/-- A class with divisible lifts that splits on one binary kernel vanishes.
Subtracting a principal cocycle first is necessary after descending from
the extension: the original representative need not vanish on the kernel. -/
private lemma single_kernel (test : H3)
    (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic]
    (hi : ∃ i : K, i ^ 2 = -1)
    (he : ∃ a b d : K, ∀ t : K,
      4 * t ^ 3 + E.b₂ * t ^ 2 + 2 * E.b₄ * t + E.b₆ = 4 * (t - a) * (t - b) * (t - d))
    (x : E.tateShafarevich) (hd : ∀ j : ℕ, ∃ y : E.tateShafarevich, 2 ^ j • y = x)
    (z : cocycles E.galoisRepresentation 1) (hz : π E.galoisRepresentation 1 z = x.val)
    (U : Field.absoluteGaloisGroup K → Prop) (ho : IsOpen {s | U s})
    (hu : ∀ s t, U (s*t) ↔ (U s ↔ U t)) (A : E.galoisRepresentation)
    (ha : ∀ s, U s → ((homogeneousCochains E.galoisRepresentation).iCycles 1 z).1 1 s =
      E.galoisRepresentation.ρ s A - A) : x = 0 := by
  let X := E.galoisRepresentation
  let act : Field.absoluteGaloisGroup K → X →+ X :=
    fun s => (X.ρ s).toAddMonoidHom
  let c : Field.absoluteGaloisGroup K → X :=
    fun s => ((homogeneousCochains X).iCycles 1 z).1 1 s - (act s A - A)
  have hc (s t) : c (s*t) = c s + act s (c t) := by
    have hmul : act (s*t) A = act s (act t A) := by
      dsimp [act]
      rw [map_mul]
      rfl
    dsimp only [c]
    rw [dict_mul, hmul, map_sub, map_sub]
    change _ + act s _ - _ = _ + _
    abel
  have zero (s) (hs : U s) : c s = 0 := sub_eq_zero.mpr (ha s hs)
  apply Subtype.ext
  change x.val = 0
  rw [← hz]
  by_cases hall : ∀ s, U s
  · exact dict_zero_of_principal z A fun s => ha s (hall s)
  obtain ⟨t, ht⟩ := not_forall.mp hall
  obtain ⟨fixed, neg⟩ := trace_zero act c U hc hu zero ht
  have correction : ∃ Q : X, (∀ s, U s → act s Q = Q) ∧ act t Q - Q = c t := by
    by_contra bad
    obtain ⟨n, obstruction⟩ := test K E hi he U ho hu t ht (c t) fixed neg bad
    obtain ⟨y, hy⟩ := hd n
    obtain ⟨w, hw⟩ := dict_surjective X y.val
    have hw' : π X 1 ((2 ^ n : ℕ) • w - z) = 0 := by
      rw [map_sub, map_nsmul, hw, hz]
      exact sub_eq_zero.mpr (congrArg Subtype.val hy)
    obtain ⟨B, hb⟩ := dict_principal_of_zero _ hw'
    apply obstruction w (hw.symm ▸ y.property)
    refine ⟨B + A, fun s => ?_⟩
    have hs : c s = if U s then 0 else c t := by
      split
      · exact zero s ‹_›
      · exact outside act c U hc hu zero ht s ‹_›
    rw [← hs]
    specialize hb s
    rw [map_sub] at hb
    change ((homogeneousCochains X).iCycles 1 ((2 ^ n : ℕ) • w)).1 1 s -
      ((homogeneousCochains X).iCycles 1 z).1 1 s = act s B - B at hb
    rw [dict_nsmul] at hb
    rw [sub_eq_iff_eq_add.mp hb, map_add]
    change act s B - B + _ = act s B + act s A - (B + A) +
      (((homogeneousCochains X).iCycles 1 z).1 1 s - (act s A - A))
    abel
  obtain ⟨Q, hQ, hQt⟩ := correction
  apply dict_zero_of_principal z (A + Q)
  intro s
  have hs : c s = act s Q - Q := by
    by_cases h : U s
    · rw [zero s h, hQ s h, sub_self]
    · have hker : U (t⁻¹*s) := by
        by_contra hn
        exact h (by simpa using (hu t (t⁻¹*s)).mpr (iff_of_false ht hn))
      have heq : act s Q = act t Q := by
        calc
          act s Q = act (t * (t⁻¹*s)) Q := by rw [mul_inv_cancel_left]
          _ = act t (act (t⁻¹*s) Q) := by dsimp [act]; rw [map_mul]; rfl
          _ = act t Q := by rw [hQ _ hker]
      rw [heq, hQt]
      exact outside act c U hc hu zero ht s h
  rw [map_add]
  change _ - (X.ρ s A - A) = X.ρ s Q - Q at hs
  rw [sub_eq_iff_eq_add.mp hs]
  abel

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R1_H2_R3.H1 := by
  intro lift realize test K _ _ _ E _ hi he x hx hd
  obtain ⟨z, U, V, hz, ho, hu, hv, hvp, hzero⟩ := lift K E hi he x hx
  obtain ⟨L, _, _, _, rangeU⟩ := realize K U ho hu
  let f := Field.absoluteGaloisGroup.map (algebraMap K L)
  have hEL : (E⁄L).IsElliptic := (inferInstance :
    (WeierstrassCurve.map E (algebraMap K L)).IsElliptic)
  obtain ⟨Θ, hbij, hΘ⟩ := exists_theta K L E
  obtain ⟨r, hr⟩ := exists_restriction K L E Θ hΘ
  let res : E.tateShafarevich →+ WeierstrassCurve.Affine.tateShafarevich (E⁄L) :=
    (r.comp E.tateShafarevich.subtype).codRestrict _
      fun y => res_mem_sha K L E Θ hΘ r hr y.val y.property
  obtain ⟨w, hw, hres⟩ := hr z
  have hwx : π (galoisRepresentation (E⁄L)) 1 w = (res x).val := by
    rw [hw, hz]
    rfl
  have hiL : ∃ i : L, i ^ 2 = -1 := by
    obtain ⟨i, hi'⟩ := hi
    exact ⟨algebraMap K L i, by rw [← map_pow, hi', map_neg, map_one]⟩
  have hvan : res x = 0 := by
    apply single_kernel test L (E⁄L) hiL (split_map E he) (res x) _ w hwx (fun s => V (f s))
      (hv.preimage f.continuous) (fun s t => by rw [map_mul]; exact hvp _ _) 0
    · intro s hs
      rw [hres, hzero _ ((rangeU _).mpr ⟨s, rfl⟩) hs, map_zero, sub_zero]
      exact map_zero Θ
    · intro n
      obtain ⟨y, hy⟩ := hd n
      exact ⟨res y, by rw [← map_nsmul, hy]⟩
  obtain ⟨B, hB⟩ := dict_principal_of_zero w (hwx.trans (congrArg Subtype.val hvan))
  obtain ⟨A, rfl⟩ := hbij.2 B
  apply single_kernel test K E hi he x hd z hz U ho hu A
  intro s hs
  obtain ⟨t, rfl⟩ := (rangeU s).mp hs
  apply hbij.1
  rw [← hres t, hB t]
  exact (congrArg (fun P => P - Θ A) (hΘ t A).symm).trans (map_sub Θ _ A).symm

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R1_H2_R3_H1_R2
