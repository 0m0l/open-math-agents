import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H1_R1_H1_R1
import Mathlib

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/HasseWeil.exists_hasAnalyticContinuation_rat.R1.H1.lean (via LTS Wiki)

namespace OMA_ExactHasse
open Finset
open WeierstrassCurve (Affine Δ b₂ b₄ b₆ b₈)
section ManinHasse
open Polynomial FiniteField
open Affine (Point)
open RatFunc (algebraMap_X algebraMap_C algebraMap_ne_zero algebraMap_injective
  num_div_denom denom_ne_zero isCoprime_num_denom)
variable {F : Type*} [Field F]
lemma cast_ne0 {p : ℕ} (n : ℕ) [CharP F p] (h0 : 0 < n) (hl : n < p) : (n : F) ≠ 0 :=
  fun h ↦ by have := Nat.le_of_dvd h0 ((CharP.cast_eq_zero_iff F p n).mp h); omega
lemma deg_cubic (A B : F) : (X ^ 3 + C A * X + C B : F[X]).natDegree = 3 := by compute_degree!
lemma disc_eq0 {R : Type*} [CommRing R] {A B x : R} (hf : x ^ 3 + A * x + B = 0) (hd : 3 * x ^ 2 + A = 0) :
    4 * A ^ 3 + 27 * B ^ 2 = 0 := by
  have hA : A = -3 * x ^ 2 := by linear_combination hd
  have hB : B = 2 * x ^ 3 := by rw [hA] at hf; linear_combination hf
  rw [hA, hB]; ring
lemma shortW_card [Fintype F] [DecidableEq F] {p : ℕ} [CharP F p] (hp5 : 5 ≤ p)
    (W : Affine F) [W.IsElliptic] : ∃ A B : F, 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 ∧
      Nat.card W.Point = 1 + (univ.filter (fun q : F × F ↦ q.2 ^ 2 = q.1 ^ 3 + A * q.1 + B)).card := by
  have h2 : (2 : F) ≠ 0 := cast_ne0 2 (by decide) (by omega)
  have h3 : (3 : F) ≠ 0 := cast_ne0 3 (by decide) (by omega)
  let r : F := -W.b₂ / (2 ^ 2 * 3); let A : F := W.b₄ / 2 - W.b₂ ^ 2 / (2 ^ 4 * 3)
  let B : F := W.b₆ / 2 ^ 2 - W.b₂ * W.b₄ / (2 ^ 3 * 3) + W.b₂ ^ 3 / (2 ^ 5 * 3 ^ 3)
  let t (x : F) := (W.a₁ * x + W.a₃) / 2
  refine ⟨A, B, ?_, ?_⟩
  · intro h0; apply W.coe_Δ' ▸ W.Δ'.ne_zero
    rw [show W.Δ = -16 * (4 * A ^ 3 + 27 * B ^ 2) by dsimp only [A, B, Δ, b₂, b₄, b₆, b₈]; field_simp [h2, h3]; ring, h0, mul_zero]
  · have he (x y : F) : W.Equation (x + r) (y - t (x + r)) ↔ y ^ 2 = x ^ 3 + A * x + B := by
      rw [W.equation_iff]; set x' := x + r; set y' := y - t x'
      have hd : y' ^ 2 + W.a₁ * x' * y' + W.a₃ * y' - (x' ^ 3 + W.a₂ * x' ^ 2 + W.a₄ * x' + W.a₆) =
          y ^ 2 - (x ^ 3 + A * x + B) := by dsimp only [x', y', r, A, B, t, b₂, b₄, b₆]; field_simp [h2, h3]; ring
      exact ⟨fun h ↦ by linear_combination h - hd, fun h ↦ by linear_combination h + hd⟩
    let S := univ.filter (fun q : F × F ↦ q.2 ^ 2 = q.1 ^ 3 + A * q.1 + B)
    let e : W.Point ≃ Option S :=
      { toFun := fun P ↦ match P with
          | .zero => none
          | .some x y h => some ⟨(x - r, y + t x), mem_filter.mpr ⟨mem_univ _, (he _ _).mp (by rw [sub_add_cancel, add_sub_cancel_right]; exact h.1)⟩⟩
        invFun := fun o ↦ match o with
          | none => .zero
          | some ⟨(x, y), h⟩ => .some (x + r) (y - t (x + r)) (W.equation_iff_nonsingular.mp ((he x y).mpr (mem_filter.mp h).2))
        left_inv := fun P ↦ by cases P with | zero => rfl | some _ _ _ => dsimp only; congr 1 <;> ring
        right_inv := fun o ↦ by rcases o with _ | ⟨⟨_, _⟩, _⟩; rfl; exact congrArg some (Subtype.ext (Prod.ext (by ring) (by ring))) }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_coe, add_comm]
noncomputable abbrev rf (p : F[X]) : RatFunc F := algebraMap F[X] (RatFunc F) p
lemma rdeg_cop {a b : F[X]} (hb : b ≠ 0) (hc : IsCoprime a b) :
    let x : RatFunc F := rf a / rf b
    max x.num.natDegree x.denom.natDegree = max a.natDegree b.natDegree := by
  intro x; have hd := denom_ne_zero x
  have hcr : a * x.denom = x.num * b := algebraMap_injective F <| by
    rw [map_mul, map_mul]; have hx : rf a / rf b = rf x.num / rf x.denom := (num_div_denom x).symm
    field_simp [algebraMap_ne_zero hb, algebraMap_ne_zero hd] at hx; linear_combination hx
  obtain ⟨u, hu⟩ := associated_of_dvd_dvd (hc.symm.dvd_of_dvd_mul_left ⟨x.num, by linear_combination hcr⟩)
    ((isCoprime_num_denom x).symm.dvd_of_dvd_mul_left ⟨a, by linear_combination -hcr⟩)
  have hu0 := natDegree_eq_zero_of_isUnit u.isUnit
  have ha : a * (u : F[X]) = x.num := mul_right_cancel₀ hd (by rw [mul_right_comm, hcr, ← hu]; ring)
  rw [show x.denom.natDegree = b.natDegree by rw [← hu, natDegree_mul hb u.ne_zero, hu0, add_zero],
    show x.num.natDegree = a.natDegree by by_cases h : a = 0 <;> simp [← ha, h, natDegree_mul, u.ne_zero, hu0]]
lemma deg_mul3 (a₁ b₁ a₂ b₂ : F[X]) (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0) :
    max (b₁ * b₂).natDegree (max (a₁ * b₂ + a₂ * b₁).natDegree (a₁ * a₂).natDegree) =
      max a₁.natDegree b₁.natDegree + max a₂.natDegree b₂.natDegree := by
  refine le_antisymm (max_le (natDegree_mul_le.trans (by omega))
    (max_le ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (by omega)) (natDegree_mul_le.trans (by omega))))
      (natDegree_mul_le.trans (by omega)))) ?_
  have aux (p₁ q₁ p₂ q₂ : F[X]) (hq1 : q₁ ≠ 0) (h1 : p₁.natDegree ≤ q₁.natDegree) (h2 : q₂.natDegree < p₂.natDegree) :
      q₁.natDegree + p₂.natDegree ≤ max (q₁ * q₂).natDegree (max (p₁ * q₂ + p₂ * q₁).natDegree (p₁ * p₂).natDegree) := by
    have hp2 : p₂ ≠ 0 := fun h0 ↦ by rw [h0, natDegree_zero] at h2; omega
    by_cases he : p₁ ≠ 0 ∧ p₁.natDegree = q₁.natDegree
    · rw [← he.2, ← natDegree_mul he.1 hp2]; omega
    · have hlt : (p₁ * q₂).natDegree < (p₂ * q₁).natDegree := by
        rw [natDegree_mul hp2 hq1]; by_cases h : p₁ = 0
        · simp [h]; omega
        · exact natDegree_mul_le.trans_lt (by omega)
      rw [add_comm, ← natDegree_mul hp2 hq1, ← natDegree_add_eq_right_of_natDegree_lt hlt]; omega
  by_cases h1 : a₁.natDegree ≤ b₁.natDegree <;> by_cases h2 : a₂.natDegree ≤ b₂.natDegree
  · rw [max_eq_right h1, max_eq_right h2, ← natDegree_mul hb₁ hb₂]; omega
  · rw [max_eq_right h1, max_eq_left (by omega)]; exact aux a₁ b₁ a₂ b₂ hb₁ h1 (by omega)
  · rw [max_eq_left (by omega), max_eq_right h2, add_comm]
    simpa [add_comm, mul_comm] using aux a₂ b₂ a₁ b₁ hb₂ h2 (by omega)
  · rw [max_eq_left (by omega), max_eq_left (by omega),
      ← natDegree_mul (fun h0 ↦ by rw [h0, natDegree_zero] at h1; omega) (fun h0 ↦ by rw [h0, natDegree_zero] at h2; omega)]; omega
lemma dst_cop {A B : F} (h2 : (2 : F) ≠ 0) (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0)
    (a b : F[X]) (hc : IsCoprime a b) (π : F[X]) (hπ : Irreducible π) :
    ¬ (π ∣ (a - X * b) ^ 2 ∧
       π ∣ 2 * ((a + X * b) * (a * X + C A * b) + C (2 * B) * b ^ 2) ∧
       π ∣ (a * X - C A * b) ^ 2 - C (4 * B) * b * (a + X * b)) := by
  rintro ⟨hD, hS, hT⟩
  have : (Ideal.span {π}).IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hπ
  let K := F[X] ⧸ Ideal.span {π}; let _ : Field K := Ideal.Quotient.field _; let φ : F[X] →+* K := Ideal.Quotient.mk _
  have hk (q : F[X]) (h : π ∣ q) : φ q = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr h)
  have hn (c : F) (hc0 : c ≠ 0) : φ (C c) ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (φ ∘ C) (mul_inv_cancel₀ hc0)
    simp only [Function.comp_apply, map_mul, map_one, h0, zero_mul] at h1; exact zero_ne_one h1
  let a' := φ a; let b' := φ b; let x' := φ X; let A' := φ (C A); let B' := φ (C B)
  have hab : a' = x' * b' := sub_eq_zero.mp (by simpa [a', b', x'] using hk _ hD)
  have hb0 : b' ≠ 0 := fun h0 ↦ by
    obtain ⟨u, v, huv⟩ := hc; have h1 := congrArg φ huv
    simp only [map_add, map_mul, map_one, show φ a = 0 by change a' = 0; rw [hab, h0, mul_zero],
      show φ b = 0 from h0, mul_zero, add_zero] at h1; exact zero_ne_one h1
  have h2' : (2 : K) ≠ 0 := by have := hn 2 h2; rwa [map_ofNat] at this
  have hf : x' ^ 3 + A' * x' + B' = 0 := by
    have h := hk _ hS; simp only [map_mul, map_add, map_pow, map_ofNat] at h
    change 2 * ((a' + x' * b') * (a' * x' + A' * b') + 2 * B' * b' ^ 2) = 0 at h
    exact (mul_eq_zero.mp (show (2 * 2) * b' ^ 2 * (x' ^ 3 + A' * x' + B') = 0 by rw [hab] at h; linear_combination h)).resolve_left
      (mul_ne_zero (mul_ne_zero h2' h2') (pow_ne_zero 2 hb0))
  have hd : 3 * x' ^ 2 + A' = 0 := by
    have h := hk _ hT; simp only [map_sub, map_mul, map_add, map_pow, map_ofNat] at h
    change (a' * x' - A' * b') ^ 2 - 4 * B' * b' * (a' + x' * b') = 0 at h
    have h1 := (mul_eq_zero.mp (show b' ^ 2 * ((x' ^ 2 - A') ^ 2 - 8 * B' * x') = 0 by rw [hab] at h; linear_combination h)).resolve_left
      (pow_ne_zero 2 hb0)
    exact eq_zero_of_pow_eq_zero (show (3 * x' ^ 2 + A') ^ 2 = 0 by linear_combination h1 + 8 * x' * hf)
  exact hn (4 * A ^ 3 + 27 * B ^ 2) hΔ (by simpa [A', B', map_add, map_mul, map_pow, map_ofNat] using disc_eq0 hf hd)
lemma dst_deg (A B : F) (a b : F[X]) (hb : b ≠ 0) :
    let D := (a - X * b) ^ 2
    let S := 2 * ((a + X * b) * (a * X + C A * b) + C (2 * B) * b ^ 2)
    let T := (a * X - C A * b) ^ 2 - C (4 * B) * b * (a + X * b)
    max D.natDegree (max S.natDegree T.natDegree) = 2 * max a.natDegree b.natDegree + 2 := by
  intro D S T; let d := max a.natDegree b.natDegree
  have hl {p q : F[X]} {k : ℕ} (hp : p.natDegree ≤ k) (hq : q.natDegree ≤ k) : (p + q).natDegree ≤ k := (natDegree_add_le _ _).trans (max_le hp hq)
  have hs {p q : F[X]} {k : ℕ} (hp : p.natDegree ≤ k) (hq : q.natDegree ≤ k) : (p - q).natDegree ≤ k := (natDegree_sub_le _ _).trans (max_le hp hq)
  have hb' : (X * b).natDegree = b.natDegree + 1 := by rw [natDegree_mul X_ne_zero hb, natDegree_X, add_comm]
  have ha' : (a * X).natDegree ≤ d + 1 := natDegree_mul_le.trans (by rw [natDegree_X]; omega)
  have hA := natDegree_C_mul_le A b; have hB := natDegree_C_mul_le (4 * B) b
  have hp : (a + X * b).natDegree ≤ d + 1 := hl (by omega) (by omega)
  refine le_antisymm (max_le (by rw [show D = _ from rfl, natDegree_pow]; have := hs (p := a) (q := X * b) (k := d + 1) (by omega) (by omega); omega)
    (max_le (natDegree_mul_le.trans (by
        rw [show (2 : F[X]) = C 2 from rfl, natDegree_C, zero_add]
        exact hl (natDegree_mul_le.trans (by have := hl ha' (q := C A * b) (k := d + 1) (by omega); omega))
          ((natDegree_C_mul_le _ _).trans (by rw [natDegree_pow]; omega))))
      (hs (by rw [natDegree_pow]; have := hs ha' (q := C A * b) (k := d + 1) (by omega); omega) (natDegree_mul_le.trans (by omega))))) ?_
  by_cases hlt : b.natDegree < a.natDegree
  · have hax : (a * X).natDegree = a.natDegree + 1 := by
      rw [natDegree_mul (fun h0 ↦ by rw [h0, natDegree_zero] at hlt; omega) X_ne_zero, natDegree_X]
    have h1 : ((a * X - C A * b) ^ 2).natDegree = 2 * a.natDegree + 2 := by
      rw [natDegree_pow, sub_eq_add_neg, natDegree_add_eq_left_of_natDegree_lt (by rw [natDegree_neg]; omega), hax]; omega
    have hT : T.natDegree = 2 * a.natDegree + 2 := by
      have h2 : (C (4 * B) * b * (a + X * b)).natDegree < ((a * X - C A * b) ^ 2).natDegree :=
        natDegree_mul_le.trans_lt (by have := hl (p := a) (q := X * b) (k := a.natDegree) le_rfl (by omega); omega)
      rw [show T = (a * X - C A * b) ^ 2 + -(C (4 * B) * b * (a + X * b)) by ring, natDegree_add_eq_left_of_natDegree_lt (by rwa [natDegree_neg]), h1]
    have : d = a.natDegree := max_eq_left hlt.le; omega
  · have hD : D.natDegree = 2 * b.natDegree + 2 := by
      rw [show D = (a - X * b) ^ 2 from rfl, natDegree_pow, sub_eq_add_neg,
        natDegree_add_eq_right_of_natDegree_lt (by rw [natDegree_neg, hb']; omega), natDegree_neg, hb']; omega
    have : d = b.natDegree := max_eq_right (by omega); omega
lemma cop3 {a₁ b₁ a₂ b₂ : F[X]} (h1 : IsCoprime a₁ b₁) (h2 : IsCoprime a₂ b₂) (π : F[X]) (hπ : Irreducible π) :
    ¬ (π ∣ b₁ * b₂ ∧ π ∣ a₁ * b₂ + a₂ * b₁ ∧ π ∣ a₁ * a₂) := by
  have aux (u₁ v₁ u₂ v₂ : F[X]) (h1 : IsCoprime u₁ v₁) (h2 : IsCoprime u₂ v₂)
      (hv : π ∣ v₁) (hs : π ∣ u₁ * v₂ + u₂ * v₁) (ha : π ∣ u₁ * u₂) : False := by
    have n1 : ¬ π ∣ u₁ := fun h' ↦ hπ.not_isUnit (h1.isUnit_of_dvd' h' hv)
    have n2 : ¬ π ∣ v₂ := fun h' ↦ hπ.not_isUnit (h2.isUnit_of_dvd' ((hπ.prime.dvd_or_dvd ha).resolve_left n1) h')
    exact (hπ.prime.dvd_or_dvd (by simpa using dvd_sub hs (dvd_mul_of_dvd_right hv u₂))).elim n1 n2
  rintro ⟨hb, hs, ha⟩
  exact (hπ.prime.dvd_or_dvd hb).elim (fun h ↦ aux _ _ _ _ h1 h2 h hs ha)
    (fun h ↦ aux _ _ _ _ h2 h1 h (by rwa [add_comm]) (by rwa [mul_comm]))
lemma unit_no_dvd {d : F[X]} (hd : d ≠ 0) (h : ∀ π : F[X], Irreducible π → ¬ π ∣ d) : IsUnit d := by
  by_contra hnu; obtain ⟨π, hπ, hπd⟩ := WfDvdMonoid.exists_irreducible_factor hnu hd; exact h π hπ hπd
lemma cop_no_dvd {a b : F[X]} (hb : b ≠ 0) (h : ∀ π : F[X], Irreducible π → ¬ (π ∣ a ∧ π ∣ b)) : IsCoprime a b := by
  classical
  exact EuclideanDomain.gcd_isUnit_iff.mp (unit_no_dvd
    (fun h0 ↦ hb (eq_zero_of_zero_dvd (by rw [← h0]; exact EuclideanDomain.gcd_dvd_right a b)))
    fun π hπ hg ↦ h π hπ ⟨hg.trans (EuclideanDomain.gcd_dvd_left _ _), hg.trans (EuclideanDomain.gcd_dvd_right _ _)⟩)
noncomputable abbrev mf (A B : F) : RatFunc F := rf (X ^ 3 + C A * X + C B)
noncomputable abbrev ME (A B : F) : Affine (RatFunc F) := ⟨0, 0, 0, RatFunc.C A * mf A B ^ 2, RatFunc.C B * mf A B ^ 3⟩
noncomputable def rdeg (x : RatFunc F) : ℕ := max x.num.natDegree x.denom.natDegree
noncomputable def pdeg {A B : F} : (ME A B).Point → ℕ | .zero => 0 | .some x _ _ => rdeg (x / mf A B)
lemma mf_eq (A B : F) : mf A B = RatFunc.X ^ 3 + RatFunc.C A * RatFunc.X + RatFunc.C B := by
  simp only [mf, rf, map_add, map_mul, map_pow, algebraMap_X, algebraMap_C]
lemma mf_ne0 (A B : F) : mf A B ≠ 0 :=
  algebraMap_ne_zero fun h0 ↦ by have := deg_cubic A B; rw [h0, natDegree_zero] at this; omega
lemma rfC_ne0 {c : F} (hc : c ≠ 0) : (RatFunc.C c : RatFunc F) ≠ 0 :=
  fun h0 ↦ hc (C_eq_zero.mp (algebraMap_injective F (by simpa [algebraMap_C] using h0)))
lemma ME_eq (A B : F) (x y : RatFunc F) :
    (ME A B).Equation x y ↔ y ^ 2 = x ^ 3 + RatFunc.C A * mf A B ^ 2 * x + RatFunc.C B * mf A B ^ 3 := by
  rw [Affine.equation_iff]; simp
lemma ME_Δ_ne0 {A B : F} (h2 : (2 : F) ≠ 0) (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) : (ME A B).Δ ≠ 0 := by
  rw [show (ME A B).Δ = RatFunc.C (-16 * (4 * A ^ 3 + 27 * B ^ 2)) * mf A B ^ 6 by
    simp only [Δ, b₂, b₄, b₆, b₈, map_mul, map_add, map_pow, map_neg, map_ofNat]; ring]
  exact mul_ne_zero (rfC_ne0 (mul_ne_zero (by rw [show (-16 : F) = -(2 ^ 4) by norm_num]; exact neg_ne_zero.mpr (pow_ne_zero 4 h2)) hΔ))
    (pow_ne_zero 6 (mf_ne0 A B))
lemma mI_ns {A B : F} (h2 : (2 : F) ≠ 0) (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) :
    (ME A B).Nonsingular (mf A B * RatFunc.X) (mf A B ^ 2) :=
  ((ME A B).equation_iff_nonsingular_of_Δ_ne_zero (ME_Δ_ne0 h2 hΔ)).mp (by rw [ME_eq, mf_eq]; ring)
noncomputable def mI {A B : F} (h2 : (2 : F) ≠ 0) (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) : (ME A B).Point :=
  .some (mf A B * RatFunc.X) (mf A B ^ 2) (mI_ns h2 hΔ)
lemma para {A B : F} [DecidableEq (RatFunc F)] (h2 : (2 : F) ≠ 0) (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0)
    (P : (ME A B).Point) : pdeg (P + mI h2 hΔ) + pdeg (P - mI h2 hΔ) = 2 * pdeg P + 2 := by
  classical
  have hneg (Q : (ME A B).Point) : pdeg (-Q) = pdeg Q := by cases Q <;> rfl
  let I := mI h2 hΔ; let u := mf A B; have hu0 : u ≠ 0 := mf_ne0 A B
  let X' : RatFunc F := RatFunc.X; let A' := RatFunc.C A; let B' := RatFunc.C B
  have hI1 : pdeg I = 1 := by
    change rdeg (u * X' / u) = 1; rw [mul_div_cancel_left₀ _ hu0]
    dsimp only [rdeg]; rw [show X' = rf X / rf 1 by simp [X', rf, algebraMap_X], rdeg_cop one_ne_zero isCoprime_one_right]; simp
  have hI2 : pdeg (I + I) = 4 := by
    have h4 : (4 : F) ≠ 0 := by rw [show (4 : F) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2
    have h2r : (2 : RatFunc F) ≠ 0 := by have := rfC_ne0 h2; rwa [map_ofNat] at this
    have h4r : (4 : RatFunc F) ≠ 0 := by rw [show (4 : RatFunc F) = 2 * 2 by norm_num]; exact mul_ne_zero h2r h2r
    have hne : ¬ (u * X' = u * X' ∧ u ^ 2 = (ME A B).negY (u * X') (u ^ 2)) := fun ⟨_, hy⟩ ↦ by
      simp only [Affine.negY, zero_mul, sub_zero] at hy; exact mul_ne_zero h2r (pow_ne_zero 2 hu0) (by linear_combination hy)
    dsimp only [I, mI]; rw [Point.add_some hne]
    let f : F[X] := X ^ 3 + C A * X + C B; let n2 : F[X] := (X ^ 2 - C A) ^ 2 - C (8 * B) * X; let d2 : F[X] := C 4 * f
    have hd0 : d2 ≠ 0 := mul_ne_zero (C_ne_zero.mpr h4) fun h0 ↦ by
      have := deg_cubic A B; change f.natDegree = 3 at this; rw [h0, natDegree_zero] at this; omega
    have hsl : (ME A B).slope (u * X') (u * X') (u ^ 2) (u ^ 2) = (3 * X' ^ 2 + A') / 2 := by
      rw [Affine.slope, if_pos rfl, if_neg (fun hy ↦ hne ⟨rfl, hy⟩)]; simp only [Affine.negY]
      change (3 * (u * X') ^ 2 + 2 * 0 * (u * X') + A' * u ^ 2 - 0 * u ^ 2) / (u ^ 2 - (-u ^ 2 - 0 * (u * X') - 0)) = _
      rw [show u ^ 2 - (-u ^ 2 - 0 * (u * X') - 0) = 2 * u ^ 2 by ring]; field_simp [h2r, hu0]; ring
    have hx : (ME A B).addX (u * X') (u * X') ((ME A B).slope (u * X') (u * X') (u ^ 2) (u ^ 2)) / u = rf n2 / rf d2 := by
      rw [hsl, Affine.addX]; simp only [n2, d2, f, rf, map_sub, map_add, map_mul, map_pow, map_ofNat, algebraMap_X, algebraMap_C]
      have hu' : u = X' ^ 3 + A' * X' + B' := mf_eq A B
      dsimp only [X', A', B'] at hu' ⊢; rw [← hu']; field_simp [h2r, h4r, hu0]; rw [hu']; ring
    have hc2 : IsCoprime n2 d2 := cop_no_dvd hd0 fun π hπ ⟨hn, ⟨k, hk⟩⟩ ↦ by
      have hf : π ∣ f := ⟨C (4 : F)⁻¹ * k, by
        rw [← mul_assoc, mul_comm π, mul_assoc, ← hk, show d2 = C 4 * f from rfl, ← mul_assoc, ← map_mul, inv_mul_cancel₀ h4, map_one, one_mul]⟩
      exact dst_cop h2 hΔ X 1 isCoprime_one_right π hπ ⟨by simp,
        by rw [show 2 * ((X + X * 1) * (X * X + C A * 1) + C (2 * B) * 1 ^ 2) = 4 * f by simp [f, map_ofNat]; ring]; exact dvd_mul_of_dvd_right hf _,
        by rw [show (X * X - C A * 1) ^ 2 - C (4 * B) * 1 * (X + X * 1) = n2 by simp [n2, map_ofNat]; ring]; exact hn⟩
    change rdeg _ = 4; dsimp only [rdeg]; rw [hx, rdeg_cop hd0 hc2,
      show n2.natDegree = 4 by dsimp only [n2]; compute_degree!,
      show d2.natDegree = 3 by rw [show d2 = C 4 * f from rfl, natDegree_C_mul h4, deg_cubic]]; decide
  cases P with
  | zero => rw [← Point.zero_def, zero_add, zero_sub, hneg, hI1]; rfl
  | some X₀ Y₀ h₁ =>
    by_cases hxI : X₀ = u * X'
    · rcases (Point.X_eq_iff (h₁ := h₁) (h₂ := mI_ns h2 hΔ)).mp hxI with h | h
      · rw [show Point.some X₀ Y₀ h₁ = I from h, sub_self]; change pdeg (I + I) + 0 = 2 * pdeg I + 2; rw [hI2, hI1]
      · rw [show Point.some X₀ Y₀ h₁ = -I from h, neg_add_cancel, sub_eq_add_neg, ← neg_add, hneg, hneg]
        change 0 + pdeg (I + I) = 2 * pdeg I + 2; rw [hI2, hI1]
    · dsimp only [mI]; rw [Point.add_some (fun h ↦ hxI h.1), sub_eq_add_neg, Point.neg_some, Point.add_some (fun h ↦ hxI h.1)]
      let x := X₀ / u; let j := Y₀ / u ^ 2
      let u3 := (ME A B).addX X₀ (u * X') ((ME A B).slope X₀ (u * X') Y₀ (u ^ 2)) / u
      let u4 := (ME A B).addX X₀ (u * X') ((ME A B).slope X₀ (u * X') Y₀ ((ME A B).negY (u * X') (u ^ 2))) / u
      change rdeg u3 + rdeg u4 = 2 * rdeg x + 2
      have hX : X₀ = u * x := (mul_div_cancel₀ X₀ hu0).symm
      have hY : Y₀ = u ^ 2 * j := (mul_div_cancel₀ Y₀ (pow_ne_zero 2 hu0)).symm
      have hd : x - X' ≠ 0 := sub_ne_zero.mpr fun h ↦ hxI (by rw [hX, h])
      have hj : u * j ^ 2 = x ^ 3 + A' * x + B' := by
        have he := (ME_eq A B X₀ Y₀).mp h₁.1; rw [hX, hY] at he
        exact mul_left_cancel₀ (pow_ne_zero 3 hu0) (by linear_combination he)
      have h3 : u3 = u * ((j - 1) / (x - X')) ^ 2 - x - X' := by
        dsimp only [u3]; rw [Affine.addX, Affine.slope, if_neg hxI, hX, hY]; field_simp [hu0, hd]; ring
      have h4 : u4 = u * ((j + 1) / (x - X')) ^ 2 - x - X' := by
        dsimp only [u4]; rw [Affine.addX, Affine.slope, if_neg hxI]; simp only [Affine.negY]; rw [hX, hY]; field_simp [hu0, hd]; ring
      have hu : u = X' ^ 3 + A' * X' + B' := mf_eq A B
      have hs : (x - X') ^ 2 * (u3 + u4) = 2 * ((x + X') * (x * X' + A') + 2 * B') := by
        rw [h3, h4]; field_simp [hd]; linear_combination 2 * hj + 2 * hu
      have hp : (x - X') ^ 2 * (u3 * u4) = (x * X' - A') ^ 2 - 4 * B' * (x + X') := by
        rw [h3, h4]; field_simp [hd]
        have hq : (u * j ^ 2 + u - (x + X') * (x - X') ^ 2) ^ 2 - 4 * u * (u * j ^ 2) =
            (x - X') ^ 2 * ((x * X' - A') ^ 2 - 4 * B' * (x + X')) := by rw [hj, hu]; ring
        linear_combination hq
      let a := x.num; let b := x.denom; let a3 := u3.num; let b3 := u3.denom; let a4 := u4.num; let b4 := u4.denom
      let D := (a - X * b) ^ 2; let S := 2 * ((a + X * b) * (a * X + C A * b) + C (2 * B) * b ^ 2)
      let T := (a * X - C A * b) ^ 2 - C (4 * B) * b * (a + X * b)
      have hb := denom_ne_zero x; have h30 := denom_ne_zero u3; have h40 := denom_ne_zero u4
      have hD0 : D ≠ 0 := pow_ne_zero 2 fun h0 ↦ sub_ne_zero.mp hd <| by
        rw [← num_div_denom x, div_eq_iff (algebraMap_ne_zero hb)]
        simpa [a, b, X', algebraMap_X, mul_comm] using congrArg rf (sub_eq_zero.mp h0)
      have hn (z : RatFunc F) : algebraMap F[X] (RatFunc F) z.num = z * algebraMap F[X] (RatFunc F) z.denom :=
        (div_eq_iff (algebraMap_ne_zero (denom_ne_zero z))).mp (num_div_denom z)
      have hS' : D * (a3 * b4 + a4 * b3) = S * (b3 * b4) := algebraMap_injective F <| by
        simp only [D, S, map_mul, map_add, map_sub, map_pow, map_ofNat, algebraMap_X, algebraMap_C]
        rw [hn x, hn u3, hn u4]; linear_combination rf b ^ 2 * rf b3 * rf b4 * hs
      have hT' : D * (a3 * a4) = T * (b3 * b4) := algebraMap_injective F <| by
        simp only [D, T, map_mul, map_add, map_sub, map_pow, map_ofNat, algebraMap_X, algebraMap_C]
        rw [hn x, hn u3, hn u4]; linear_combination rf b ^ 2 * rf b3 * rf b4 * hp
      let g := EuclideanDomain.gcd D (b3 * b4)
      obtain ⟨d₁, hd₁⟩ := EuclideanDomain.gcd_dvd_left D (b3 * b4)
      obtain ⟨d₂, hd₂⟩ := EuclideanDomain.gcd_dvd_right D (b3 * b4)
      have hg : g ≠ 0 := fun h0 ↦ hD0 (by rw [hd₁, show EuclideanDomain.gcd D (b3 * b4) = 0 from h0, zero_mul])
      have hcd : IsCoprime d₁ d₂ := cop_no_dvd (fun h0 ↦ mul_ne_zero h30 h40 (by rw [hd₂, h0, mul_zero]))
        fun π hπ ⟨h1, h2⟩ ↦ by
          obtain ⟨k, hk⟩ := EuclideanDomain.dvd_gcd (hd₁ ▸ mul_dvd_mul_left g h1) (hd₂ ▸ mul_dvd_mul_left g h2)
          exact hπ.not_isUnit (isUnit_of_dvd_one ⟨k, (mul_left_cancel₀ hg (by rw [← mul_assoc, ← hk, mul_one])).symm⟩)
      have hS : d₁ * (a3 * b4 + a4 * b3) = S * d₂ := mul_left_cancel₀ hg (by rw [← mul_assoc, ← hd₁, hS', hd₂]; ring)
      have hT : d₁ * (a3 * a4) = T * d₂ := mul_left_cancel₀ hg (by rw [← mul_assoc, ← hd₁, hT', hd₂]; ring)
      have hu₁ : IsUnit d₁ := unit_no_dvd (fun h0 ↦ hD0 (by rw [hd₁, h0, mul_zero])) fun π hπ h ↦
        dst_cop h2 hΔ a b (isCoprime_num_denom x) π hπ
          ⟨by change π ∣ D; rw [hd₁]; exact dvd_mul_of_dvd_right h g,
           h.trans (hcd.dvd_of_dvd_mul_right ⟨_, hS.symm⟩), h.trans (hcd.dvd_of_dvd_mul_right ⟨_, hT.symm⟩)⟩
      have hu₂ : IsUnit d₂ := unit_no_dvd (fun h0 ↦ mul_ne_zero h30 h40 (by rw [hd₂, h0, mul_zero])) fun π hπ h ↦
        cop3 (isCoprime_num_denom u3) (isCoprime_num_denom u4) π hπ
          ⟨hd₂ ▸ dvd_mul_of_dvd_right h g,
           h.trans (hcd.symm.dvd_of_dvd_mul_left ⟨_, by rw [hS, mul_comm]⟩),
           h.trans (hcd.symm.dvd_of_dvd_mul_left ⟨_, by rw [hT, mul_comm]⟩)⟩
      have hdq {p q : F[X]} (h : d₁ * p = q * d₂) : q.natDegree = p.natDegree := by
        have hdu (w r : F[X]) (hw : IsUnit w) : (w * r).natDegree = r.natDegree := by
          by_cases hr : r = 0 <;> simp [hr, natDegree_mul, hw.ne_zero, natDegree_eq_zero_of_isUnit hw]
        rw [← hdu d₂ _ hu₂, mul_comm d₂, ← h, hdu d₁ _ hu₁]
      dsimp only [rdeg]
      rw [← deg_mul3 a3 b3 a4 b4 h30 h40,
        ← hdq (show d₁ * (b3 * b4) = D * d₂ by rw [show b3 * b4 = g * d₂ from hd₂, show D = g * d₁ from hd₁]; ring),
        ← hdq hS, ← hdq hT]
      exact dst_deg A B a b hb
lemma short_hasse [Fintype F] [DecidableEq F] {p : ℕ} [CharP F p]
    (hp : p.Prime) (hc : Fintype.card F = p) (hp5 : 5 ≤ p) (A B : F) (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) :
    let N : ℕ := 1 + (univ.filter (fun q : F × F ↦ q.2 ^ 2 = q.1 ^ 3 + A * q.1 + B)).card
    ((p : ℤ) + 1 - (N : ℤ)) ^ 2 ≤ 4 * (p : ℤ) := by
  classical
  intro N; have : Fact p.Prime := ⟨hp⟩
  have h2 : (2 : F) ≠ 0 := cast_ne0 2 (by decide) (by omega)
  let f : F[X] := X ^ 3 + C A * X + C B; let u := mf A B; have hu0 : u ≠ 0 := mf_ne0 A B
  let h : ℕ := (p - 1) / 2
  have h2h : 2 * h = p - 1 := by obtain ⟨k, hk⟩ := hp.odd_of_ne_two (by omega); dsimp only [h]; omega
  have hff : f ^ p = X ^ (3 * p) + C A * X ^ p + C B := by
    dsimp only [f]; rw [add_pow_char, add_pow_char, mul_pow, ← pow_mul, ← map_pow, ← map_pow,
      show A ^ p = A from hc ▸ pow_card A, show B ^ p = B from hc ▸ pow_card B]
  let I : (ME A B).Point := mI h2 hΔ
  let Φ : (ME A B).Point := .some (u * RatFunc.X ^ p) (u ^ (h + 2))
    (((ME A B).equation_iff_nonsingular_of_Δ_ne_zero (ME_Δ_ne0 h2 hΔ)).mp (by
      rw [ME_eq, ← pow_mul, show (h + 2) * 2 = 3 + p by omega, pow_add]
      have hup : u ^ p = RatFunc.X ^ (3 * p) + RatFunc.C A * RatFunc.X ^ p + RatFunc.C B := by
        change rf f ^ p = _; rw [← map_pow, hff]; simp only [map_add, map_mul, map_pow, algebraMap_X, algebraMap_C]
      rw [hup, show (RatFunc.X : RatFunc F) ^ (3 * p) = (RatFunc.X ^ p) ^ 3 by rw [← pow_mul, mul_comm]]; ring))
  have hpΦ : pdeg Φ = p := by
    change rdeg (u * RatFunc.X ^ p / u) = p; rw [mul_div_cancel_left₀ _ hu0]
    dsimp only [rdeg]; rw [show (RatFunc.X : RatFunc F) ^ p = rf (X ^ p) / rf 1 by simp [rf, algebraMap_X],
      rdeg_cop one_ne_zero isCoprime_one_right]; simp
  have hpΦI : pdeg (Φ - I) = N := by
    have hX : (RatFunc.X : RatFunc F) ^ p ≠ RatFunc.X := fun h0 ↦ by
      have := congrArg natDegree (algebraMap_injective F (by simpa [rf, algebraMap_X] using h0 : rf (X ^ p) = rf X))
      rw [natDegree_X_pow, natDegree_X] at this; omega
    dsimp only [Φ, I, mI]; rw [sub_eq_add_neg, Point.neg_some, Point.add_some (fun hh ↦ hX (mul_left_cancel₀ hu0 hh.1))]
    let U : F[X] := f * (f ^ h + 1) ^ 2 - (X ^ p + X) * (X ^ p - X) ^ 2; let V : F[X] := (X ^ p - X) ^ 2
    have hUV : (ME A B).addX (u * RatFunc.X ^ p) (u * RatFunc.X)
        ((ME A B).slope (u * RatFunc.X ^ p) (u * RatFunc.X) (u ^ (h + 2)) ((ME A B).negY (u * RatFunc.X) (u ^ 2))) / u =
        rf U / rf V := by
      rw [Affine.addX, Affine.slope, if_neg (fun hh ↦ hX (mul_left_cancel₀ hu0 hh))]
      simp only [Affine.negY, U, V, map_sub, map_add, map_mul, map_pow, map_one, algebraMap_X]
      rw [show algebraMap F[X] (RatFunc F) f = u from rfl, pow_add u h 2]; field_simp [hu0, sub_ne_zero.mpr hX]; ring
    have hUd : U.natDegree = 2 * p + 1 := by
      rw [show U = X ^ (2 * p + 1) + (2 * f ^ (h + 1) + X ^ (p + 2) + C A * X ^ p + C A * X + C (2 * B)) by
          dsimp only [U]
          rw [show f * (f ^ h + 1) ^ 2 = f ^ (2 * h + 1) + 2 * f ^ (h + 1) + f by
              rw [pow_succ f (2 * h), mul_comm 2, pow_mul, pow_succ f h]; ring,
            h2h, Nat.sub_add_cancel (by omega), hff,
            show (X ^ p + X : F[X]) * (X ^ p - X) ^ 2 = X ^ (3 * p) - X ^ (2 * p + 1) - X ^ (p + 2) + X ^ 3 by
              rw [show X ^ (3 * p) = (X ^ p : F[X]) ^ 3 by rw [mul_comm, pow_mul],
                show X ^ (2 * p + 1) = (X ^ p : F[X]) ^ 2 * X by rw [pow_succ, mul_comm 2, pow_mul], pow_add]; ring]
          dsimp only [f]; rw [map_mul, map_ofNat]; ring,
        natDegree_add_eq_left_of_natDegree_lt, natDegree_X_pow]; rw [natDegree_X_pow]
      have l {a b : F[X]} (ha : a.natDegree < 2 * p + 1) (hb : b.natDegree < 2 * p + 1) : (a + b).natDegree < 2 * p + 1 :=
        (natDegree_add_le _ _).trans_lt (max_lt ha hb)
      exact l (l (l (l (natDegree_mul_le.trans_lt (by rw [show (2 : F[X]) = C 2 from rfl, natDegree_C, zero_add, natDegree_pow, deg_cubic]; omega))
        (by rw [natDegree_X_pow]; omega)) ((natDegree_C_mul_le _ _).trans_lt (by rw [natDegree_X_pow]; omega)))
        ((natDegree_C_mul_le _ _).trans_lt (by rw [natDegree_X]; omega))) (by rw [natDegree_C]; omega)
    have hVd : V.natDegree = 2 * p := by dsimp only [V]; rw [natDegree_pow, X_pow_card_sub_X_natDegree_eq F (by omega)]
    have hXp : (X ^ p - X : F[X]) = ∏ x : F, (X - C x) := by
      have hr : (X ^ p - X : F[X]).roots = univ.val := by rw [← hc]; exact roots_X_pow_card_sub_X F
      simpa [hr] using (prod_multiset_X_sub_C_of_monic_of_roots_card_eq
        (Monic.sub_of_left (monic_X_pow p) (by rw [degree_X, degree_X_pow]; exact_mod_cast (by omega : 1 < p)) : (X ^ p - X : F[X]).Monic)
        (by rw [hr, ← Finset.card_def, card_univ, hc, X_pow_card_sub_X_natDegree_eq F (by omega)])).symm
    let m (x : F) : ℕ := if f.eval x = 0 then 1 else if f.eval x ^ h = -1 then 2 else 0
    have hm (x : F) : m x ≤ 2 := by dsimp [m]; split_ifs <;> omega
    let G : F[X] := ∏ x : F, (X - C x) ^ m x; let H : F[X] := ∏ x : F, (X - C x) ^ (2 - m x)
    have hM (k : F → ℕ) : (∏ x : F, (X - C x) ^ k x).Monic := monic_prod_of_monic _ _ fun x _ ↦ (monic_X_sub_C x).pow _
    have hGm : G.Monic := hM m; have hHm : H.Monic := hM (2 - m ·)
    have hVe : V = G * H := by
      dsimp only [V, G, H]; rw [hXp, ← prod_pow, ← prod_mul_distrib]
      exact prod_congr rfl fun x _ ↦ by rw [← pow_add, Nat.add_sub_of_le (hm x)]
    have hl (x : F) : (X - C x) ^ 2 ∣ V := by
      dsimp only [V]; rw [hXp, ← prod_pow]; exact dvd_prod_of_mem (fun z : F ↦ (X - C z) ^ 2) (mem_univ x)
    obtain ⟨U', hU'⟩ : G ∣ U := by
      refine prod_dvd_of_coprime (fun x _ y _ hxy ↦ (isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hxy).isUnit).pow) fun x _ ↦ ?_
      refine dvd_sub ?_ ((pow_dvd_pow _ (hm x)).trans ((hl x).trans (dvd_mul_left _ _)))
      dsimp only [m]; split_ifs with hf0 hfm1
      · rw [pow_one]; exact (dvd_iff_isRoot.mpr hf0).trans (dvd_mul_right _ _)
      · exact (pow_dvd_pow_of_dvd (dvd_iff_isRoot.mpr (by simp [IsRoot, hfm1])) 2).trans (dvd_mul_left _ _)
      · rw [pow_zero]; exact one_dvd _
    have hcU : IsCoprime U' H := IsCoprime.prod_right fun x _ ↦ by
      by_cases h2m : 2 - m x = 0
      · rw [h2m, pow_zero]; exact isCoprime_one_right
      · refine IsCoprime.pow_right ((irreducible_X_sub_C x).coprime_iff_not_dvd.mpr fun hxd ↦ ?_).symm
        have h1 : (X - C x) ^ (m x + 1) ∣ f * (f ^ h + 1) ^ 2 := by
          have hpU : (X - C x) ^ (m x + 1) ∣ U := by
            rw [hU', pow_succ]; exact mul_dvd_mul (dvd_prod_of_mem (fun z : F ↦ (X - C z) ^ m z) (mem_univ x)) hxd
          convert dvd_add hpU ((pow_dvd_pow _ (by omega)).trans ((hl x).trans (dvd_mul_left V (X ^ p + X)))) using 1
          dsimp only [U, V]; ring
        by_cases hf0 : f.eval x = 0
        · rw [show m x = 1 from if_pos hf0] at h1
          obtain ⟨q, hq⟩ := (IsCoprime.pow ((irreducible_X_sub_C x).coprime_iff_not_dvd.mpr fun hd ↦ one_ne_zero <|
            (show (f ^ h + 1).eval x = 1 by simp [eval_add, eval_pow, hf0, zero_pow (by omega : h ≠ 0)]).symm.trans
              (dvd_iff_isRoot.mp hd))).dvd_of_dvd_mul_right h1
          have hd0 : f.derivative.eval x = 0 := by
            have := congrArg derivative hq; rw [derivative_mul, derivative_pow, derivative_X_sub_C, mul_one] at this; simpa using congrArg (eval x) this
          exact hΔ (disc_eq0 (by simpa [f] using hf0)
            (by simpa [show f.derivative = 3 * X ^ 2 + C A by simp [f, derivative_pow, derivative_X, derivative_C, map_ofNat]] using hd0))
        · have hfm : f.eval x ^ h ≠ -1 := fun hn ↦ h2m (by dsimp [m]; rw [if_neg hf0, if_pos hn])
          rw [show m x = 0 by dsimp [m]; rw [if_neg hf0, if_neg hfm], zero_add, pow_one] at h1
          have he := dvd_iff_isRoot.mp h1; simp only [IsRoot, eval_mul, eval_pow, eval_add, eval_one] at he
          exact (mul_eq_zero.mp he).elim hf0 (fun h2' ↦ hfm (eq_neg_of_add_eq_zero_left (eq_zero_of_pow_eq_zero h2')))
    change rdeg _ = N; dsimp only [rdeg]
    rw [hUV, show rf U / rf V = rf U' / rf H by
        rw [hU', hVe]; simp only [rf, map_mul]; exact mul_div_mul_left _ _ (algebraMap_ne_zero hGm.ne_zero),
      rdeg_cop hHm.ne_zero hcU]
    have hU'd : G.natDegree + U'.natDegree = 2 * p + 1 := by
      rw [← natDegree_mul hGm.ne_zero (fun h0 ↦ by rw [show U = 0 by rw [hU', h0, mul_zero], natDegree_zero] at hUd; omega), ← hU', hUd]
    have hHd : G.natDegree + H.natDegree = 2 * p := by rw [← natDegree_mul hGm.ne_zero hHm.ne_zero, ← hVe, hVd]
    have hGd : G.natDegree = ∑ x : F, m x := by
      rw [natDegree_prod_of_monic _ _ (fun x _ ↦ (monic_X_sub_C x).pow _)]; simp [natDegree_pow]
    have hsq (v : F) : (univ.filter (fun y : F ↦ y ^ 2 = v)).card = 2 - (if v = 0 then 1 else if v ^ h = -1 then 2 else 0) := by
      have hrc : ringChar F ≠ 2 := by rw [ringChar.eq F p]; omega
      have hdv : Fintype.card F / 2 = h := by rw [hc]; dsimp only [h]; omega
      by_cases hv : v = 0
      · subst hv; simp [filter_eq']
      · rcases sq_eq_one_iff.mp (show (v ^ h) ^ 2 = 1 by rw [← pow_mul, mul_comm h 2, h2h, ← hc]; exact pow_card_sub_one_eq_one v hv) with h1 | hm1
        · rw [if_neg hv, if_neg (fun hn ↦ h2 (by linear_combination hn - h1)), Nat.sub_zero]
          obtain ⟨y, rfl⟩ := (isSquare_iff hrc hv).mpr (by rwa [hdv])
          rw [show univ.filter (fun z : F ↦ z ^ 2 = y * y) = {y, -y} by
              ext z; simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, ← sq, sq_eq_sq_iff_eq_or_eq_neg],
            card_pair fun heq ↦ (mul_eq_zero.mp (show (2 : F) * y = 0 by linear_combination heq)).elim h2 (fun h0 ↦ hv (by simp [h0]))]
        · rw [if_neg hv, if_pos hm1, Nat.sub_self, card_eq_zero, filter_eq_empty_iff]
          intro y _ hy; exact h2 (by linear_combination hm1 - (by have := (isSquare_iff hrc hv).mp ⟨y, by rw [← sq, hy]⟩; rwa [hdv] at this : v ^ h = 1))
    have hNs : (univ.filter (fun q : F × F ↦ q.2 ^ 2 = q.1 ^ 3 + A * q.1 + B)).card = ∑ x : F, (2 - m x) := by
      rw [card_filter, Fintype.sum_prod_type]
      exact sum_congr rfl fun x _ ↦ by rw [← card_filter, ← hsq (f.eval x)]; simp [f]
    have hs2 : (∑ x : F, (2 - m x)) + ∑ x : F, m x = 2 * p := by
      rw [← sum_add_distrib, sum_congr rfl fun x _ ↦ Nat.sub_add_cancel (hm x), sum_const, card_univ, hc, smul_eq_mul, mul_comm]
    dsimp only [N]; rw [hNs]; omega
  let c : ℤ := (p : ℤ) + 1 - (N : ℤ); let Q (n : ℤ) : ℤ := (pdeg (Φ + n • I) : ℤ) - (n ^ 2 + c * n + (p : ℤ))
  have hQr (n : ℤ) : Q (n + 1) + Q (n - 1) = 2 * Q n := by
    have h1 : (pdeg (Φ + n • I + I) : ℤ) + (pdeg (Φ + n • I - I) : ℤ) = 2 * (pdeg (Φ + n • I) : ℤ) + 2 := by
      exact_mod_cast para h2 hΔ (Φ + n • I)
    dsimp only [Q]
    rw [show Φ + (n + 1) • I = Φ + n • I + I by rw [add_zsmul, one_zsmul, add_assoc],
      show Φ + (n - 1) • I = Φ + n • I - I by rw [sub_zsmul, one_zsmul]; abel]; linarith
  have hQz (n : ℤ) : Q n = 0 ∧ Q (n - 1) = 0 := by
    induction n using Int.induction_on with
    | zero => exact ⟨by simp [Q, hpΦ], by dsimp only [Q, c]; rw [show (0 : ℤ) - 1 = -1 by rfl, neg_one_zsmul, ← sub_eq_add_neg, hpΦI]; ring⟩
    | succ k ih => exact ⟨by linarith [hQr k], by simpa using ih.1⟩
    | pred k ih => exact ⟨ih.2, by have h2 := hQr (-(k : ℤ) - 1); rw [show (-(k : ℤ) - 1) + 1 = -(k : ℤ) by ring] at h2; linarith [ih.1, ih.2]⟩
  let q := c / 2
  have hnq : 0 ≤ (-q) ^ 2 + c * (-q) + (p : ℤ) := by
    have := (hQz (-q)).1; dsimp only [Q] at this; linarith [Nat.cast_nonneg (α := ℤ) (pdeg (Φ + (-q) • I))]
  change c ^ 2 ≤ 4 * (p : ℤ)
  rcases (by omega : c = 2 * q ∨ c = 2 * q + 1) with hc0 | hc1
  · rw [hc0] at hnq ⊢; nlinarith
  · have hle : c ^ 2 ≤ 4 * (p : ℤ) + 1 := by rw [hc1] at hnq ⊢; nlinarith
    by_contra hgt
    have hpq : (p : ℤ) = q * (q + 1) := by
      have hsq : c ^ 2 = 4 * (p : ℤ) + 1 := by omega
      rw [hc1] at hsq; nlinarith
    have := (hp.eq_one_or_self_of_dvd 2 (Int.ofNat_dvd.mp (by
      rcases Int.even_or_odd q with ⟨k, hq⟩ | ⟨k, hq⟩ <;>
        [exact ⟨k * (2 * k + 1), by rw [hpq, hq]; ring⟩; exact ⟨(2 * k + 1) * (k + 1), by rw [hpq, hq]; ring⟩] : (2 : ℤ) ∣ p))).resolve_left (by decide)
    omega
end ManinHasse
section PrimeBoundAll
open Polynomial
lemma card_le_2q {F : Type*} [Field F] [Finite F] (W : Affine F) :
    1 ≤ Nat.card W.Point ∧ Nat.card W.Point ≤ 2 * Nat.card F + 1 := by
  classical
  let _ : Fintype F := Fintype.ofFinite F; let N := univ.filter (fun p : F × F ↦ W.Nonsingular p.1 p.2)
  let e : W.Point ≃ Option N :=
    { toFun := fun | .zero => none | .some x y h => some ⟨(x, y), mem_filter.mpr ⟨mem_univ _, h⟩⟩
      invFun := fun | none => .zero | some ⟨(x, y), h⟩ => .some x y (mem_filter.mp h).2
      left_inv := fun | .zero => rfl | .some _ _ _ => rfl
      right_inv := fun | none => rfl | some ⟨⟨_, _⟩, _⟩ => rfl }
  have hc : Nat.card W.Point = 1 + N.card := by
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_coe, add_comm]
  suffices N.card ≤ 2 * Fintype.card F by rw [hc, Nat.card_eq_fintype_card]; omega
  rw [show N.card = ∑ x : F, (univ.filter (fun y : F ↦ W.Nonsingular x y)).card by
    rw [card_filter, Fintype.sum_prod_type]; simp_rw [← card_filter]]
  refine (sum_le_sum fun x _ ↦ ?_).trans (by rw [sum_const, card_univ, smul_eq_mul, mul_comm])
  let q : F[X] := X ^ 2 + C (W.a₁ * x + W.a₃) * X - C (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆)
  have hqd : q.natDegree = 2 := by dsimp only [q]; compute_degree!
  exact (card_le_card fun y hy ↦ by
    rw [Multiset.mem_toFinset, mem_roots (fun h0 ↦ by rw [h0, natDegree_zero] at hqd; omega), IsRoot]
    have he := (W.equation_iff x y).mp (mem_filter.mp hy).2.1
    simp only [q, eval_add, eval_sub, eval_pow, eval_X, eval_mul, eval_C]; linear_combination he).trans
    ((Multiset.toFinset_card_le _).trans ((card_roots' q).trans hqd.le))
lemma hasse_p {F : Type*} [Field F] [Fintype F] [DecidableEq F] {p : ℕ}
    (hp : p.Prime) (hc : Fintype.card F = p) (W : Affine F) [W.IsElliptic] :
    |(((p : ℤ) + 1 - Nat.card W.Point : ℤ) : ℝ)| ≤ 2 * √(p : ℝ) := by
  suffices hsq : ((p : ℤ) + 1 - (Nat.card W.Point : ℤ)) ^ 2 ≤ 4 * (p : ℤ) by
    have hR : (((p : ℤ) + 1 - (Nat.card W.Point : ℤ) : ℤ) : ℝ) ^ 2 ≤ (2 * √(p : ℝ)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg p)]; norm_num; exact_mod_cast hsq
    rw [abs_le]; constructor <;> nlinarith [Real.sqrt_nonneg p]
  by_cases hp5 : 5 ≤ p
  · have : CharP F p := by
      have hp0 : (p : F) = 0 := by rw [← hc, ← nsmul_one]; exact card_nsmul_eq_zero
      refine ⟨fun n ↦ ⟨fun hn ↦ by_contra fun hnd ↦ ?_, fun ⟨k, hk⟩ ↦ by rw [hk, Nat.cast_mul, hp0, zero_mul]⟩⟩
      have hb := Nat.gcd_eq_gcd_ab p n; rw [(hp.coprime_iff_not_dvd.mpr hnd).gcd_eq_one] at hb
      simpa [hp0, hn] using congrArg (Int.cast (R := F)) hb
    obtain ⟨A, B, hΔ, hN⟩ := shortW_card hp5 W; rw [hN]; exact short_hasse hp hc hp5 A B hΔ
  · have hpt := card_le_2q W; rw [Nat.card_eq_fintype_card (α := F), hc] at hpt
    have h1 : (1 : ℤ) ≤ Nat.card W.Point := by exact_mod_cast hpt.1
    have h2 : (Nat.card W.Point : ℤ) ≤ 2 * p + 1 := by exact_mod_cast hpt.2
    have := hp.two_le
    rcases (by omega : p = 2 ∨ p = 3 ∨ p = 4) with rfl | rfl | rfl <;> [skip; skip; exact absurd hp (by decide)]
    all_goals (norm_num at h2 ⊢; nlinarith)
end PrimeBoundAll
section LocalPowerSeriesBound
open PowerSeries
lemma inv_bound (a b : ℤ) (R : ℝ)
    (hroots : ∃ α β : ℂ, α + β = (a : ℂ) ∧ α * β = (b : ℂ) ∧ ‖α‖ ≤ R ∧ ‖β‖ ≤ R) :
    let P : Polynomial ℤ := 1 - Polynomial.C a * Polynomial.X + Polynomial.C b * Polynomial.X ^ 2
    let g : PowerSeries ℤ := invOfUnit (P : PowerSeries ℤ) 1
    g.constantCoeff = 1 ∧ ∀ k : ℕ, |(g.coeff k : ℝ)| ≤ ((k + 1 : ℕ) : ℝ) * R ^ k := by
  intro P g; let P' : PowerSeries ℤ := P
  have hP0 : constantCoeff P' = 1 := by simp [P', P]
  have hmul : P' * g = 1 := mul_invOfUnit P' 1 hP0
  obtain ⟨α, β, hs, hp, hα, hβ⟩ := hroots; have hR : 0 ≤ R := (norm_nonneg α).trans hα
  let fC := Int.castRingHom ℂ; let G (c : ℂ) : PowerSeries ℂ := PowerSeries.mk (c ^ ·)
  have h1 (c : ℂ) : (1 - C c * X) * G c = 1 := by
    ext k; rcases k with _ | k
    · simp [G, sub_mul]
    · rw [sub_mul, one_mul, mul_assoc, map_sub, coeff_mk, coeff_C_mul, coeff_succ_X_mul, coeff_mk, coeff_one]; simp [pow_succ']
  have hPm : map fC P' = (1 - C α * X) * (1 - C β * X) := by
    rw [show P' = 1 - C a * X + C b * X ^ 2 by
      simp only [P', P, Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_mul,
        Polynomial.coe_pow, Polynomial.coe_C, Polynomial.coe_X],
      map_add, map_sub, map_one, map_mul, map_mul, map_pow, map_C, map_C, map_X]
    change 1 - C (a : ℂ) * X + C (b : ℂ) * X ^ 2 = _; rw [← hs, ← hp, map_add, map_mul]; ring
  have hG : map fC g = G α * G β := by
    rw [← one_mul (map fC g), ← show map fC P' * (G α * G β) = 1 by
        rw [hPm, show (1 - C α * X) * (1 - C β * X) * (G α * G β) = ((1 - C α * X) * G α) * ((1 - C β * X) * G β) by ring, h1, h1, mul_one],
      mul_comm (map fC _), mul_assoc, ← map_mul, hmul, map_one, mul_one]
  refine ⟨by have h := congrArg constantCoeff hmul; rwa [map_mul, hP0, one_mul, map_one] at h, fun k ↦ ?_⟩
  rw [show |(g.coeff k : ℝ)| = ‖(g.coeff k : ℂ)‖ from (Complex.norm_intCast _).symm,
    show (g.coeff k : ℂ) = (map fC g).coeff k by rw [coeff_map]; rfl, hG, coeff_mul]
  let A := HasAntidiagonal.antidiagonal k
  refine (norm_sum_le A _).trans ((sum_le_sum fun x hx ↦ ?_).trans (by rw [sum_const, Finset.Nat.card_antidiagonal, nsmul_eq_mul]))
  simp only [G, coeff_mk, norm_mul, norm_pow]; rw [← HasAntidiagonal.mem_antidiagonal.mp hx, pow_add]
  exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hα _) (pow_le_pow_left₀ (norm_nonneg _) hβ _) (by positivity) (by positivity)
lemma hasse_roots (a : ℤ) (p : ℕ) (ha : |(a : ℝ)| ≤ 2 * √(p : ℝ)) :
    ∃ α β : ℂ, α + β = (a : ℂ) ∧ α * β = ((p : ℤ) : ℂ) ∧ ‖α‖ ≤ √(p : ℝ) ∧ ‖β‖ ≤ √(p : ℝ) := by
  have hD : 0 ≤ 4 * (p : ℝ) - (a : ℝ) ^ 2 := by
    have := sq_le_sq' (by linarith [abs_nonneg (a : ℝ), Real.sqrt_nonneg p]) ha
    rw [sq_abs, mul_pow, Real.sq_sqrt (Nat.cast_nonneg p)] at this; linarith
  let z : ℂ := ⟨(a : ℝ) / 2, √(4 * (p : ℝ) - (a : ℝ) ^ 2) / 2⟩
  have hn : Complex.normSq z = (p : ℝ) := by rw [Complex.normSq_mk]; nlinarith [Real.mul_self_sqrt hD]
  have hz : ‖z‖ = √(p : ℝ) := by rw [Complex.norm_def, hn]
  exact ⟨z, starRingEnd ℂ z, by rw [Complex.add_conj]; simp [z]; ring, by rw [Complex.mul_conj, hn]; simp,
    hz.le, by rw [Complex.norm_conj]; exact hz.le⟩
end LocalPowerSeriesBound
section RatLFunction
open NumberField IsDedekindDomain HeightOneSpectrum ArithmeticFunction
open IsLocalRing (ResidueField residue residue_surjective residue_eq_zero_iff mem_maximalIdeal)
open WeierstrassCurve (LFunction localEulerFactor localPowerSeries localPolynomial
  hasGoodReduction_iff_isElliptic_reduction)
open adicCompletionIntegers (isUnit_iff_valued_eq_one)
open Ideal (absNorm span mem_span_singleton absNorm_apply)
open Ideal.Quotient (eq_zero_iff_mem)
open Nat (divisors primeFactors mem_primeFactors card_congr card_eq_fintype_card)
abbrev Pℚ := HeightOneSpectrum (𝓞 ℚ)
lemma res_card (v : Pℚ) : Nat.card (ResidueField (v.adicCompletionIntegers ℚ)) = absNorm v.asIdeal := by
  let Kv := v.adicCompletion ℚ; let Ov := v.adicCompletionIntegers ℚ
  let iO := algebraMap (𝓞 ℚ) ℚ; let iK := algebraMap ℚ Kv
  have hK (k : ℚ) : Valued.v (iK k) = v.valuation ℚ k := v.valuedAdicCompletion_eq_valuation' k
  let f := (residue Ov).comp (algebraMap (𝓞 ℚ) Ov)
  have hk : RingHom.ker f = v.asIdeal := by
    ext r; simp only [RingHom.mem_ker, f, RingHom.coe_comp, Function.comp_apply, residue_eq_zero_iff, mem_maximalIdeal, mem_nonunits_iff]
    rw [isUnit_iff_valued_eq_one, algebraMap_adicCompletionIntegers_apply]
    change Valued.v (iK (iO r)) ≠ 1 ↔ _; rw [hK, valuation_of_algebraMap, ← intValuation_lt_one_iff_mem]
    exact ⟨fun h ↦ lt_of_le_of_ne (v.intValuation_le_one r) h, ne_of_lt⟩
  have hs : Function.Surjective f := fun y ↦ by
    obtain ⟨x, rfl⟩ := residue_surjective y
    obtain ⟨z, hz⟩ := (denseRange_algebraMap ℚ v).exists_mem_open
      (by convert (Valued.isOpen_ball (R := Kv) 1).preimage (continuous_sub_right x.1); ext; simp; rfl :
        IsOpen {u : Kv | Valued.v (u - x.1) < 1}) ⟨x.1, by simp [Kv]⟩
    have hz : Valued.v (iK z - x.1) < 1 := hz
    obtain ⟨a, b, hb, hq⟩ : z ∈ v.valuationSubringAtPrime ℚ := by
      rw [valuationSubringAtPrime_eq_valuationSubring]; change v.valuation ℚ z ≤ 1
      rw [← hK, show iK z = (iK z - x.1) + x.1 by ring]; exact (map_add_le_max Valued.v _ _).trans (max_le hz.le x.2)
    have : v.asIdeal.IsMaximal := v.isMaximal; let _ : Field (𝓞 ℚ ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
    obtain ⟨b', hb'⟩ := Ideal.Quotient.mk_surjective (Ideal.Quotient.mk v.asIdeal b)⁻¹
    refine ⟨a * b', ?_⟩
    change residue _ (algebraMap (𝓞 ℚ) Ov (a * b')) = residue _ x
    rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff, mem_maximalIdeal, mem_nonunits_iff, isUnit_iff_valued_eq_one]
    apply ne_of_lt; change Valued.v (iK (iO (a * b')) - x.1) < 1
    rw [show iK (iO (a * b')) - x.1 = iK (iO (a * b') - z) + (iK z - x.1) by rw [map_sub]; ring]
    refine (map_add_le_max Valued.v _ _).trans_lt (max_lt ?_ hz)
    rw [hK]
    have hb0 : iO b ≠ 0 := fun h ↦ hb (by have : b = 0 := FaithfulSMul.algebraMap_injective (𝓞 ℚ) ℚ (by simpa [iO] using h); rw [this]; exact v.asIdeal.zero_mem)
    rw [show iO (a * b') - z = iO (a * (b * b' - 1)) / iO b by
        rw [show z = iO a / iO b by simpa [iO, div_eq_mul_inv] using hq, map_mul, map_mul, map_sub, map_mul, map_one]; field_simp [hb0],
      map_div₀, valuation_of_algebraMap, valuation_of_algebraMap, v.intValuation_eq_one_iff.mpr hb, div_one, intValuation_lt_one_iff_mem]
    exact v.asIdeal.mul_mem_left a (by rw [← eq_zero_iff_mem, map_sub, map_mul, map_one, hb', mul_inv_cancel₀ (by rwa [ne_eq, eq_zero_iff_mem]), sub_self])
  rw [← card_congr (RingHom.quotientKerEquivOfSurjective hs).toEquiv, hk, absNorm_apply, Submodule.cardQuot_apply]
lemma norm_prime_inj : (∀ v : Pℚ, (absNorm v.asIdeal).Prime) ∧ Function.Injective (fun v : Pℚ ↦ absNorm v.asIdeal) := by
  let e := Rat.ringOfIntegersEquiv
  have hv (v : Pℚ) : (absNorm v.asIdeal).Prime ∧ v.asIdeal = span {(absNorm v.asIdeal : 𝓞 ℚ)} := by
    let I := v.asIdeal.map e.toRingHom
    have hM (x : 𝓞 ℚ) : x ∈ v.asIdeal ↔ e x ∈ I := by
      simp only [I, Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective]
      exact ⟨fun hx ↦ ⟨x, hx, rfl⟩, fun ⟨y, hy, h⟩ ↦ e.injective h ▸ hy⟩
    have hIc : I = v.asIdeal.comap e.symm.toRingHom := by
      ext z; rw [Ideal.mem_comap]; change z ∈ I ↔ e.symm z ∈ v.asIdeal; rw [hM, e.apply_symm_apply]
    obtain ⟨g, hg⟩ := IsPrincipalIdealRing.principal I; change I = span {g} at hg
    have hg0 : g ≠ 0 := fun h0 ↦ v.ne_bot <| eq_bot_iff.mpr fun x hx ↦ by
      have h1 : e x ∈ span {(0 : ℤ)} := h0 ▸ hg ▸ (hM x).mp hx
      rw [Ideal.span_singleton_zero, Ideal.mem_bot] at h1; exact Ideal.mem_bot.mpr (e.injective (by simpa using h1))
    have hp : g.natAbs.Prime := Int.prime_iff_natAbs_prime.mp ((Ideal.span_singleton_prime hg0).mp (hg ▸ hIc ▸ v.isPrime.comap e.symm.toRingHom))
    have hI : I = span {(g.natAbs : ℤ)} := by rcases Int.natAbs_eq g with h | h <;> rw [hg, h] <;> simp
    have hc : absNorm v.asIdeal = g.natAbs := by
      rw [absNorm_apply, Submodule.cardQuot_apply, card_congr (Ideal.quotientEquiv v.asIdeal I e rfl).toEquiv, hI,
        card_congr (Int.quotientSpanNatEquivZMod g.natAbs).toEquiv, Nat.card_zmod]
    refine ⟨hc ▸ hp, ?_⟩
    ext x; rw [hM, hI, hc, mem_span_singleton, mem_span_singleton]
    exact ⟨fun ⟨k, hk⟩ ↦ ⟨e.symm k, e.injective (by simpa using hk)⟩, fun ⟨k, hk⟩ ↦ ⟨e k, by simpa using congrArg e hk⟩⟩
  exact ⟨fun v ↦ (hv v).1, fun v₁ v₂ h ↦ by dsimp only at h; exact HeightOneSpectrum.ext (by rw [(hv v₁).2, (hv v₂).2, h])⟩
lemma prod_abs_le {ι : Type*} (S : Finset ι) (f : ι → ArithmeticFunction ℤ) (g : ι → ArithmeticFunction ℝ)
    (hfg : ∀ i n, |(f i n : ℝ)| ≤ g i n) : ∀ n, |((∏ i ∈ S, f i) n : ℝ)| ≤ (∏ i ∈ S, g i) n := by
  classical
  induction S using Finset.induction_on with
  | empty => intro n; simp only [prod_empty, one_apply]; split_ifs <;> simp
  | @insert a T ha ih =>
    intro n; rw [prod_insert ha, prod_insert ha, mul_apply, mul_apply, Int.cast_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ ↦ ?_)
    rw [Int.cast_mul, abs_mul]
    exact mul_le_mul (hfg a x.1) (ih x.2) (abs_nonneg _) ((abs_nonneg _).trans (hfg a x.1))
lemma sqrt_pow (x : ℝ) (hx : 0 ≤ x) (k : ℕ) : √(x ^ k) = (√x) ^ k := by
  induction k with | zero => simp | succ k ih => rw [pow_succ, Real.sqrt_mul (pow_nonneg hx k), ih, pow_succ]
theorem lfunction_le_divisors_sqrt
    (E : Affine ℚ) [E.IsElliptic] (n : ℕ) (hn : n ≠ 0) :
    ‖(E.LFunction n : ℂ)‖ ≤ ((divisors n).card : ℝ) * √(n : ℝ) := by
  classical
  let q (v : Pℚ) := absNorm v.asIdeal
  let ps (v : Pℚ) := (E.baseChange (v.adicCompletion ℚ)).localPowerSeries (v.adicCompletionIntegers ℚ)
  let ef (v : Pℚ) := ofPowerSeries (q v) (ps v)
  have hqp := norm_prime_inj.1; have hqi := norm_prime_inj.2
  have hps (v : Pℚ) : (ps v).constantCoeff = 1 ∧ ∀ k : ℕ, |((ps v).coeff k : ℝ)| ≤ ((k + 1 : ℕ) : ℝ) * (√(q v : ℝ)) ^ k := by
    let Ov := v.adicCompletionIntegers ℚ; let RF := ResidueField Ov
    have hc := res_card v; have hp := hqp v
    have h1 : (1 : ℝ) ≤ √(q v : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hp.one_lt.le)
    have hb (c : ℤ) (h : |(c : ℝ)| ≤ √(q v : ℝ)) :=
      inv_bound c 0 (√(q v : ℝ)) ⟨c, 0, by simp, by simp, by simpa using h, by simp [Real.sqrt_nonneg]⟩
    dsimp only [ps, localPowerSeries, localPolynomial]
    split_ifs with hg hsp hm
    · let W' := (E.baseChange (v.adicCompletion ℚ)).minimal Ov
      have : W'.IsMinimal Ov := hg.toIsMinimal
      have : (W'.reduction Ov).IsElliptic := (hasGoodReduction_iff_isElliptic_reduction (R := Ov) (W := W')).mp hg
      have : Finite RF := Nat.finite_of_card_ne_zero (by rw [hc]; exact hp.ne_zero)
      let _ : Fintype RF := Fintype.ofFinite RF
      rw [show (Nat.card RF : ℤ) = (q v : ℤ) by exact_mod_cast hc]
      exact inv_bound _ (q v : ℤ) (√(q v : ℝ))
        (hasse_roots _ (q v) (hasse_p hp (by rwa [← card_eq_fintype_card]) (W'.reduction Ov).toAffine))
    · simpa using hb 1 (by simpa using h1)
    · simpa [sub_neg_eq_add] using hb (-1) (by simpa using h1)
    · simpa using hb 0 (by simp [Real.sqrt_nonneg])
  have : Northcott q :=
    ⟨fun B ↦ Set.Finite.of_finite_image ((Ideal.finite_setOfPred_absNorm_le B).subset fun _ ⟨_, hv, hI⟩ ↦ hI ▸ hv)
      fun _ _ _ _ h ↦ HeightOneSpectrum.ext h⟩
  obtain ⟨S, hS⟩ := Filter.eventually_atTop.mp (tendsTo_eulerProduct_ofPowerSeries q ps (fun v ↦ (hps v).1) n)
  let M (v : Pℚ) : ArithmeticFunction ℝ := ofPowerSeries (q v) (PowerSeries.mk fun k ↦ ((k + 1 : ℕ) : ℝ) * (√(q v : ℝ)) ^ k)
  let D (m : ℕ) : ℝ := ((divisors m).card : ℝ) * √(m : ℝ)
  have hMb (v : Pℚ) (m : ℕ) : |(ef v m : ℝ)| ≤ M v m := by
    set p := q v; have hp1 : 1 < p := (hqp v).one_lt
    dsimp only [ef, M]; rw [ofPowerSeries_apply hp1, ofPowerSeries_apply hp1]
    by_cases hm : ∃ k, p ^ k = m
    · obtain ⟨k, rfl⟩ := hm; simpa [(Nat.pow_right_injective hp1).extend_apply] using (hps v).2 k
    · simp [Function.extend_apply' _ _ _ hm]
  have hMp (T : Finset Pℚ) (m : ℕ) : (∏ v ∈ T, M v) m = if primeFactors m ⊆ T.image q then D m else 0 := by
    induction T using Finset.induction_on generalizing m with
    | empty => rw [prod_empty, one_apply]; by_cases hm : m = 0 <;> by_cases h1 : m = 1 <;> simp [D, hm, h1, Nat.primeFactors_eq_empty]
    | @insert v₀ T hv₀ ih =>
      rw [prod_insert hv₀, mul_apply]; set p₀ := q v₀; have hp₀ : p₀.Prime := hqp v₀
      have hnt : p₀ ∉ T.image q := fun hm ↦ by obtain ⟨v, hv, hqv⟩ := mem_image.mp hm; exact hv₀ (hqi hqv ▸ hv)
      by_cases hm0 : m = 0
      · subst hm0; simp [D]
      · let k := m.factorization p₀; let a := p₀ ^ k; let b := m / a
        have hab : a * b = m := Nat.mul_div_cancel' (Nat.ordProj_dvd m p₀)
        have hnd : ¬ p₀ ∣ b := fun hpb ↦ by
          have := (hp₀.pow_dvd_iff_le_factorization hm0).mp (by rw [← hab, pow_succ]; exact mul_dvd_mul_left a hpb); omega
        have hc : Nat.Coprime a b := (hp₀.coprime_iff_not_dvd.mpr hnd).pow_left k
        rw [Finset.sum_eq_single (a, b) (fun x hx hne ↦ by
          rw [ih x.2]; split_ifs with hx2
          · dsimp only [M]; rw [ofPowerSeries_apply hp₀.one_lt]
            by_cases hex : ∃ j, p₀ ^ j = x.1
            · exfalso; obtain ⟨j, hj⟩ := hex; have hm' := (Nat.mem_divisorsAntidiagonal.mp hx).1
              have h20 : x.2 ≠ 0 := fun h0 ↦ hm0 (by rw [← hm', h0, mul_zero])
              have hjk : j = k := by
                have h1 := congrArg (·.factorization p₀) hm'
                rw [Nat.factorization_mul (hj ▸ pow_ne_zero j hp₀.ne_zero) h20, Finsupp.add_apply, ← hj,
                  hp₀.factorization_pow, Finsupp.single_eq_same,
                  Nat.factorization_eq_zero_of_not_dvd (fun h ↦ hnt (hx2 (mem_primeFactors.mpr ⟨hp₀, h, h20⟩))), add_zero] at h1
                exact h1
              exact hne (Prod.ext (by rw [← hj, hjk]) (mul_left_cancel₀ (pow_ne_zero k hp₀.ne_zero) (by rw [hab, ← hm', ← hj, hjk])))
            · simp [Function.extend_apply' _ _ _ hex]
          · rw [mul_zero]) (fun h ↦ (h (Nat.mem_divisorsAntidiagonal.mpr ⟨hab, hm0⟩)).elim), ih b]
        have hif : primeFactors b ⊆ T.image q ↔ primeFactors m ⊆ (insert v₀ T).image q := by
          rw [← hab, hc.primeFactors_mul, image_insert, union_subset_iff]
          exact ⟨fun h ↦ ⟨by by_cases hk : k = 0 <;> [simp [a, hk]; simp [a, Nat.primeFactors_prime_pow hk hp₀, p₀]], h.trans (subset_insert _ _)⟩,
            fun ⟨_, hb⟩ p hp ↦ (mem_insert.mp (hb hp)).resolve_left fun h ↦ hnd (by change q v₀ ∣ b; rw [← h]; exact (mem_primeFactors.mp hp).2.1)⟩
        split_ifs with h1 h2 h2
        · dsimp only [M, D]
          rw [ofPowerSeries_apply_pow hp₀.one_lt, PowerSeries.coeff_mk, ← hab, hc.card_divisors_mul,
            Nat.divisors_prime_pow hp₀, card_map, card_range, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow,
            Real.sqrt_mul (by positivity), sqrt_pow _ (Nat.cast_nonneg _) k]; ring
        · exact (h2 (hif.mp h1)).elim
        · exact (h1 (hif.mpr h2)).elim
        · rw [mul_zero]
  rw [show ‖(E.LFunction n : ℂ)‖ = |(E.LFunction n : ℝ)| from Complex.norm_intCast _,
    show E.LFunction n = (∏ v ∈ S, ef v) n by
      rw [show E.LFunction = eulerProduct ef by dsimp only [LFunction, localEulerFactor, ef, q, ps]; congr 1; ext v; rw [res_card v]]
      exact (hS S le_rfl).symm]
  refine (prod_abs_le S ef M hMb n).trans ?_
  rw [hMp S n]; split_ifs
  · rfl
  · positivity
end RatLFunction
end OMA_ExactHasse

namespace OMA_ArtinQuad_A
open WeierstrassCurve WeierstrassCurve.Affine Polynomial Finset
section OddChar
variable {F L : Type*} [Field F] [Field L] [Algebra F L] [Fintype F] [Fintype L]
structure QuadBasis (F L : Type*) [Field F] [Field L] [Algebra F L] where
  d : F
  hd : ¬ IsSquare d
  α : L
  hα : α ^ 2 = algebraMap F L d
  span : ∀ z : L, ∃ u v : F, z = algebraMap F L u + algebraMap F L v * α
namespace QuadBasis
variable {F L : Type*} [Field F] [Field L] [Algebra F L] (qb : QuadBasis F L)
lemma d_ne_zero : qb.d ≠ 0 := by
  intro h; exact qb.hd ⟨0, by simp [h]⟩
lemma α_ne_zero : qb.α ≠ 0 := by
  intro h
  have h0 : algebraMap F L qb.d = 0 := by rw [← qb.hα, h]; ring
  exact qb.d_ne_zero ((map_eq_zero_iff (algebraMap F L) (algebraMap F L).injective).mp h0)
lemma unique_repr {u₁ v₁ u₂ v₂ : F}
    (h : algebraMap F L u₁ + algebraMap F L v₁ * qb.α =
         algebraMap F L u₂ + algebraMap F L v₂ * qb.α) :
    u₁ = u₂ ∧ v₁ = v₂ := by
  by_cases hv : v₁ = v₂
  · subst hv
    have hu : algebraMap F L u₁ = algebraMap F L u₂ := add_right_cancel h
    exact ⟨(algebraMap F L).injective hu, rfl⟩
  · exfalso
    have hv' : v₁ - v₂ ≠ 0 := sub_ne_zero.mpr hv
    have hα_eq : qb.α = algebraMap F L ((u₂ - u₁) / (v₁ - v₂)) := by
      have h1 : algebraMap F L (v₁ - v₂) * qb.α = algebraMap F L (u₂ - u₁) := by
        rw [map_sub, map_sub]; linear_combination h
      have hne : algebraMap F L (v₁ - v₂) ≠ 0 :=
        (map_ne_zero_iff _ (algebraMap F L).injective).mpr hv'
      rw [map_div₀]
      exact (eq_div_iff hne).mpr (by rw [mul_comm]; exact h1)
    have hsq : algebraMap F L (((u₂ - u₁) / (v₁ - v₂)) ^ 2) = algebraMap F L qb.d := by
      rw [map_pow, ← hα_eq, qb.hα]
    exact qb.hd ⟨(u₂ - u₁) / (v₁ - v₂), by rw [← sq]; exact ((algebraMap F L).injective hsq).symm⟩
noncomputable def re (z : L) : F := (qb.span z).choose
noncomputable def im (z : L) : F := (qb.span z).choose_spec.choose
lemma eq_re_add_im (z : L) :
    z = algebraMap F L (qb.re z) + algebraMap F L (qb.im z) * qb.α :=
  (qb.span z).choose_spec.choose_spec
lemma re_add_im_eq {u v : F} :
    qb.re (algebraMap F L u + algebraMap F L v * qb.α) = u ∧
    qb.im (algebraMap F L u + algebraMap F L v * qb.α) = v :=
  qb.unique_repr (qb.eq_re_add_im _).symm
lemma re_algebraMap (u : F) : qb.re (algebraMap F L u) = u := by
  have := qb.re_add_im_eq (u := u) (v := 0)
  simpa using this.1
lemma im_algebraMap (u : F) : qb.im (algebraMap F L u) = 0 := by
  have := qb.re_add_im_eq (u := u) (v := 0)
  simpa using this.2
noncomputable def conj : L ≃ₐ[F] L := by
  refine AlgEquiv.ofBijective
    { toFun := fun z => algebraMap F L (qb.re z) - algebraMap F L (qb.im z) * qb.α
      map_one' := by
        rw [show (1 : L) = algebraMap F L 1 from (map_one _).symm,
          qb.re_algebraMap, qb.im_algebraMap]; simp
      map_mul' := fun x y => by
        have hx := qb.eq_re_add_im x
        have hy := qb.eq_re_add_im y
        have hxy : x * y = algebraMap F L (qb.re x * qb.re y + qb.d * qb.im x * qb.im y) +
            algebraMap F L (qb.re x * qb.im y + qb.im x * qb.re y) * qb.α := by
          conv_lhs => rw [hx, hy]
          simp only [map_add, map_mul]
          linear_combination (algebraMap F L (qb.im x) * algebraMap F L (qb.im y)) * qb.hα
        have hr := qb.re_add_im_eq (u := qb.re x * qb.re y + qb.d * qb.im x * qb.im y)
          (v := qb.re x * qb.im y + qb.im x * qb.re y)
        rw [← hxy] at hr
        rw [hr.1, hr.2]
        simp only [map_add, map_mul]
        linear_combination -(algebraMap F L (qb.im x) * algebraMap F L (qb.im y)) * qb.hα
      map_zero' := by
        rw [show (0 : L) = algebraMap F L 0 from (map_zero _).symm,
          qb.re_algebraMap, qb.im_algebraMap]; simp
      map_add' := fun x y => by
        have hxy : x + y = algebraMap F L (qb.re x + qb.re y) +
            algebraMap F L (qb.im x + qb.im y) * qb.α := by
          conv_lhs => rw [qb.eq_re_add_im x, qb.eq_re_add_im y]
          simp only [map_add]; ring
        have hr := qb.re_add_im_eq (u := qb.re x + qb.re y) (v := qb.im x + qb.im y)
        rw [← hxy] at hr
        rw [hr.1, hr.2]; simp only [map_add]; ring
      commutes' := fun u => by
        rw [qb.re_algebraMap, qb.im_algebraMap]; simp }
    ⟨?_, ?_⟩
  · intro x y h
    change algebraMap F L (qb.re x) - algebraMap F L (qb.im x) * qb.α =
           algebraMap F L (qb.re y) - algebraMap F L (qb.im y) * qb.α at h
    have h' : algebraMap F L (qb.re x) + algebraMap F L (-qb.im x) * qb.α =
              algebraMap F L (qb.re y) + algebraMap F L (-qb.im y) * qb.α := by
      simp only [map_neg]; linear_combination h
    obtain ⟨hr, hi⟩ := qb.unique_repr h'
    rw [qb.eq_re_add_im x, qb.eq_re_add_im y, hr, neg_inj.mp hi]
  · intro y
    refine ⟨algebraMap F L (qb.re y) - algebraMap F L (qb.im y) * qb.α, ?_⟩
    have h1 : algebraMap F L (qb.re y) - algebraMap F L (qb.im y) * qb.α =
              algebraMap F L (qb.re y) + algebraMap F L (-qb.im y) * qb.α := by
      simp only [map_neg]; ring
    have hr := qb.re_add_im_eq (u := qb.re y) (v := -qb.im y)
    rw [← h1] at hr
    change algebraMap F L (qb.re _) - algebraMap F L (qb.im _) * qb.α = y
    rw [hr.1, hr.2, map_neg]
    conv_rhs => rw [qb.eq_re_add_im y]
    ring
lemma conj_apply (z : L) :
    qb.conj z = algebraMap F L (qb.re z) - algebraMap F L (qb.im z) * qb.α := rfl
lemma conj_conj (z : L) : qb.conj (qb.conj z) = z := by
  rw [qb.conj_apply, qb.conj_apply]
  have h1 : algebraMap F L (qb.re z) - algebraMap F L (qb.im z) * qb.α =
            algebraMap F L (qb.re z) + algebraMap F L (-qb.im z) * qb.α := by
    simp only [map_neg]; ring
  rw [h1]
  have hr := qb.re_add_im_eq (u := qb.re z) (v := -qb.im z)
  rw [hr.1, hr.2, map_neg]
  conv_rhs => rw [qb.eq_re_add_im z]
  ring
lemma conj_algebraMap (u : F) : qb.conj (algebraMap F L u) = algebraMap F L u :=
  qb.conj.commutes u
lemma conj_α : qb.conj qb.α = -qb.α := by
  have h1 : qb.α = algebraMap F L 0 + algebraMap F L 1 * qb.α := by simp
  rw [h1, qb.conj_apply]
  have hr := qb.re_add_im_eq (u := 0) (v := 1)
  rw [hr.1, hr.2]; simp
lemma conj_eq_self_iff (h2 : (2 : F) ≠ 0) (z : L) :
    qb.conj z = z ↔ ∃ u : F, z = algebraMap F L u := by
  constructor
  · intro h
    have h0 : algebraMap F L (qb.re z) - algebraMap F L (qb.im z) * qb.α =
              algebraMap F L (qb.re z) + algebraMap F L (qb.im z) * qb.α := by
      rw [← qb.conj_apply, h]; exact qb.eq_re_add_im z
    have h1 : algebraMap F L (qb.re z) + algebraMap F L (-qb.im z) * qb.α =
              algebraMap F L (qb.re z) + algebraMap F L (qb.im z) * qb.α := by
      rw [map_neg]; linear_combination h0
    have hi : -qb.im z = qb.im z := (qb.unique_repr h1).2
    have h2i : (2 : F) * qb.im z = 0 := by linear_combination -hi
    have him0 : qb.im z = 0 := (mul_eq_zero.mp h2i).resolve_left h2
    refine ⟨qb.re z, ?_⟩
    conv_lhs => rw [qb.eq_re_add_im z]
    simp [him0]
  · rintro ⟨u, rfl⟩; exact qb.conj_algebraMap u
lemma conj_eq_neg_iff (h2 : (2 : F) ≠ 0) (z : L) :
    qb.conj z = -z ↔ ∃ v : F, z = algebraMap F L v * qb.α := by
  constructor
  · intro h
    have h0 : algebraMap F L (qb.re z) - algebraMap F L (qb.im z) * qb.α =
              -(algebraMap F L (qb.re z) + algebraMap F L (qb.im z) * qb.α) := by
      rw [← qb.conj_apply, h, ← qb.eq_re_add_im z]
    have h1 : algebraMap F L (qb.re z) + algebraMap F L (-qb.im z) * qb.α =
              algebraMap F L (-qb.re z) + algebraMap F L (-qb.im z) * qb.α := by
      simp only [map_neg]; linear_combination h0
    have hr : qb.re z = -qb.re z := (qb.unique_repr h1).1
    have h2r : (2 : F) * qb.re z = 0 := by linear_combination hr
    have hre0 : qb.re z = 0 := (mul_eq_zero.mp h2r).resolve_left h2
    refine ⟨qb.im z, ?_⟩
    conv_lhs => rw [qb.eq_re_add_im z]
    simp [hre0]
  · rintro ⟨v, rfl⟩; rw [map_mul, qb.conj_algebraMap, qb.conj_α]; ring
end QuadBasis
lemma card_add_twist_odd [DecidableEq F] (h2 : (2 : F) ≠ 0)
    (a b c d : F) (hd : ¬ IsSquare d)
    (W : WeierstrassCurve.Affine F) (hW : W = ⟨0, a, 0, b, c⟩) [W.IsElliptic]
    (Wd : WeierstrassCurve.Affine F) (hWd : Wd = ⟨0, d * a, 0, d ^ 2 * b, d ^ 3 * c⟩)
    [Wd.IsElliptic] :
    Nat.card W.Point + Nat.card Wd.Point = 2 * (Nat.card F + 1) := by
  have hd0 : d ≠ 0 := fun h => hd ⟨0, by simp [h]⟩
  have hc2 : ringChar F ≠ 2 := by
    intro h
    apply h2
    simpa [h] using (ringChar.Nat.cast_ringChar (R := F))
  have hcard_eq (a' b' c' : F) (V : WeierstrassCurve.Affine F) (hV : V = ⟨0, a', 0, b', c'⟩)
      [V.IsElliptic] :
      (Nat.card V.Point : ℤ) =
        (Fintype.card F : ℤ) + 1 +
          ∑ x : F, quadraticChar F (x ^ 3 + a' * x ^ 2 + b' * x + c') := by
    let f (x : F) := x ^ 3 + a' * x ^ 2 + b' * x + c'
    have heq (x y : F) : V.Nonsingular x y ↔ y ^ 2 = f x := by
      rw [← V.equation_iff_nonsingular, V.equation_iff, hV]
      dsimp [f]; constructor <;> intro h <;> linear_combination h
    let S := univ.filter (fun p : F × F => p.2 ^ 2 = f p.1)
    let e : V.Point ≃ Option S :=
      { toFun := fun P => match P with
          | 0 => none
          | .some x y h => some ⟨(x, y), mem_filter.mpr ⟨mem_univ _, (heq x y).mp h⟩⟩
        invFun := fun o => match o with
          | none => 0
          | some ⟨(x, y), h⟩ => .some x y ((heq x y).mpr (mem_filter.mp h).2)
        left_inv := by rintro (_ | ⟨x, y, h⟩) <;> rfl
        right_inv := by rintro (_ | ⟨⟨x, y⟩, h⟩) <;> rfl }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_coe]
    push_cast
    have hS : (S.card : ℤ) = ∑ x : F, ((univ.filter fun y : F => y ^ 2 = f x).card : ℤ) := by
      have : S.card = ∑ x : F, (univ.filter fun y : F => y ^ 2 = f x).card := by
        simp only [S, Finset.card_filter, Fintype.sum_prod_type]
      exact_mod_cast this
    rw [hS]
    have hfib (x : F) : ((univ.filter fun y : F => y ^ 2 = f x).card : ℤ) =
        quadraticChar F (f x) + 1 := by
      simpa using quadraticChar_card_sqrts hc2 (f x)
    simp_rw [hfib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_one]
    ring
  have h1 := hcard_eq a b c W hW
  have h2' := hcard_eq (d * a) (d ^ 2 * b) (d ^ 3 * c) Wd hWd
  have hχd : quadraticChar F d = -1 := quadraticChar_neg_one_iff_not_isSquare.mpr hd
  have hsum :
      ∑ x : F, quadraticChar F (x ^ 3 + (d * a) * x ^ 2 + (d ^ 2 * b) * x + d ^ 3 * c) =
        - ∑ x : F, quadraticChar F (x ^ 3 + a * x ^ 2 + b * x + c) := by
    rw [← Equiv.sum_comp (Equiv.mulLeft₀ d hd0)
      (fun x : F => quadraticChar F (x ^ 3 + (d * a) * x ^ 2 + (d ^ 2 * b) * x + d ^ 3 * c))]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    change quadraticChar F ((d * x) ^ 3 + (d * a) * (d * x) ^ 2 + (d ^ 2 * b) * (d * x) + d ^ 3 * c) = _
    rw [show (d * x) ^ 3 + (d * a) * (d * x) ^ 2 + (d ^ 2 * b) * (d * x) + d ^ 3 * c =
        d ^ 2 * (d * (x ^ 3 + a * x ^ 2 + b * x + c)) by ring,
      map_mul, quadraticChar_sq_one' hd0, one_mul, map_mul, hχd, neg_one_mul]
  have hZ : (Nat.card W.Point : ℤ) + (Nat.card Wd.Point : ℤ) = 2 * ((Nat.card F : ℤ) + 1) := by
    rw [h1, h2', hsum, Nat.card_eq_fintype_card]; ring
  exact_mod_cast hZ
private lemma isElliptic_baseChange_field {F L : Type*} [Field F] [Field L] [Algebra F L]
    (W : WeierstrassCurve F) [W.IsElliptic] : (W.baseChange L).IsElliptic := by
  refine ⟨?_⟩
  change IsUnit (W.map (algebraMap F L)).Δ
  rw [WeierstrassCurve.map_Δ, ← W.coe_Δ']
  exact W.Δ'.isUnit.map (algebraMap F L)
omit [Fintype F] [Fintype L] in
private lemma card_fix_quadExt_odd [DecidableEq F] [DecidableEq L] (h2 : (2 : F) ≠ 0)
    (qb : QuadBasis F L) (W : WeierstrassCurve.Affine F) [W.IsElliptic] :
    Nat.card {P : (W⁄L).Point //
      Point.map (W' := W) qb.conj.toAlgHom P = P} = Nat.card W.Point := by
  let σ : (W⁄L).Point →+ (W⁄L).Point := Point.map (W' := W) qb.conj.toAlgHom
  let e : W.Point ≃ {P : (W⁄L).Point // σ P = P} :=
    { toFun := fun P => match P with
        | 0 => ⟨0, rfl⟩
        | .some x y h =>
          ⟨.some (algebraMap F L x) (algebraMap F L y)
              (show (W⁄L).Nonsingular _ _ from (W.map_nonsingular (algebraMap F L).injective x y).mpr h),
            by
              rw [Point.map_some, Point.some.injEq]
              exact ⟨qb.conj_algebraMap x, qb.conj_algebraMap y⟩⟩
      invFun := fun ⟨P, hP⟩ => match P with
        | 0 => 0
        | .some x y h =>
          have hxy : qb.conj x = x ∧ qb.conj y = y := by
            have h1 := hP
            rw [Point.map_some, Point.some.injEq] at h1; exact h1
          let x0 := ((qb.conj_eq_self_iff h2 x).mp hxy.1).choose
          let y0 := ((qb.conj_eq_self_iff h2 y).mp hxy.2).choose
          have hx0 : x = algebraMap F L x0 := ((qb.conj_eq_self_iff h2 x).mp hxy.1).choose_spec
          have hy0 : y = algebraMap F L y0 := ((qb.conj_eq_self_iff h2 y).mp hxy.2).choose_spec
          .some x0 y0 ((W.map_nonsingular (algebraMap F L).injective x0 y0).mp
            (by change (W.map (algebraMap F L)).Nonsingular x y at h; simpa [← hx0, ← hy0] using h))
      left_inv := fun P => by
        cases P with
        | zero => rfl
        | some x y h =>
          dsimp only
          rw [Point.some.injEq]
          have hx := ((qb.conj_eq_self_iff h2 (algebraMap F L x)).mp
            (qb.conj_algebraMap x)).choose_spec
          have hy := ((qb.conj_eq_self_iff h2 (algebraMap F L y)).mp
            (qb.conj_algebraMap y)).choose_spec
          exact ⟨(algebraMap F L).injective hx.symm, (algebraMap F L).injective hy.symm⟩
      right_inv := fun ⟨P, hP⟩ => by
        cases P with
        | zero => rfl
        | some x y h =>
          ext1
          dsimp only
          rw [Point.some.injEq]
          have hxy : qb.conj x = x ∧ qb.conj y = y := by
            have h1 := hP; rw [Point.map_some, Point.some.injEq] at h1; exact h1
          exact ⟨((qb.conj_eq_self_iff h2 x).mp hxy.1).choose_spec.symm,
            ((qb.conj_eq_self_iff h2 y).mp hxy.2).choose_spec.symm⟩ }
  exact (Nat.card_congr e).symm
omit [Fintype F] [Fintype L] in
private lemma card_antifix_quadExt_odd [DecidableEq F] [DecidableEq L] (h2 : (2 : F) ≠ 0)
    (qb : QuadBasis F L) (a b c : F)
    (W : WeierstrassCurve.Affine F) (hW : W = ⟨0, a, 0, b, c⟩) [W.IsElliptic]
    (Wd : WeierstrassCurve.Affine F)
    (hWd : Wd = ⟨0, qb.d * a, 0, qb.d ^ 2 * b, qb.d ^ 3 * c⟩) [Wd.IsElliptic] :
    Nat.card {Q : (W⁄L).Point //
      Point.map (W' := W) qb.conj.toAlgHom Q = -Q} = Nat.card Wd.Point := by
  have hd0 : qb.d ≠ 0 := qb.d_ne_zero
  have : (W⁄L).IsElliptic := isElliptic_baseChange_field W
  have hWL : (W⁄L) = ⟨0, algebraMap F L a, 0, algebraMap F L b, algebraMap F L c⟩ := by
    change W.map (algebraMap F L) = _
    rw [hW]; ext <;> simp [WeierstrassCurve.map]
  have hnegY (x y : L) : (W⁄L).negY x y = -y := by
    rw [WeierstrassCurve.Affine.negY, hWL]; simp
  have hns_iff (x y : L) : (W⁄L).Nonsingular x y ↔
      y ^ 2 = x ^ 3 + algebraMap F L a * x ^ 2 + algebraMap F L b * x + algebraMap F L c := by
    rw [← (W⁄L).equation_iff_nonsingular, (W⁄L).equation_iff, hWL]
    constructor <;> intro h <;> linear_combination h
  have hns_Wd (x y : F) : Wd.Nonsingular x y ↔
      y ^ 2 = x ^ 3 + (qb.d * a) * x ^ 2 + (qb.d ^ 2 * b) * x + qb.d ^ 3 * c := by
    rw [← Wd.equation_iff_nonsingular, Wd.equation_iff, hWd]
    constructor <;> intro h <;> linear_combination h
  let Em := {Q : (W⁄L).Point // Point.map (W' := W) qb.conj.toAlgHom Q = -Q}
  let e : Wd.Point ≃ Em :=
    { toFun := fun P => match P with
        | 0 => ⟨0, by simp⟩
        | .some x y h =>
          have hx : (algebraMap F L (y / qb.d ^ 2) * qb.α) ^ 2 =
              (algebraMap F L (x / qb.d)) ^ 3 + algebraMap F L a * (algebraMap F L (x / qb.d)) ^ 2 +
              algebraMap F L b * (algebraMap F L (x / qb.d)) + algebraMap F L c := by
            have hy := (hns_Wd x y).mp h
            rw [mul_pow, qb.hα, ← map_pow, ← map_mul, ← map_pow, ← map_pow, ← map_mul,
              ← map_mul, ← map_add, ← map_add, ← map_add]
            congr 1
            field_simp [hd0]
            linear_combination hy
          ⟨.some (algebraMap F L (x / qb.d)) (algebraMap F L (y / qb.d ^ 2) * qb.α)
            ((hns_iff _ _).mpr hx), by
            rw [Point.map_some, Point.neg_some, Point.some.injEq, hnegY]
            simp only [AlgEquiv.coe_toAlgHom]
            exact ⟨qb.conj_algebraMap _, by rw [map_mul, qb.conj_algebraMap, qb.conj_α]; ring⟩⟩
      invFun := fun ⟨Q, hQ⟩ => match Q with
        | 0 => 0
        | .some x y h =>
          have hxy : qb.conj x = x ∧ qb.conj y = -y := by
            have h1 := hQ; rw [Point.map_some, Point.neg_some, Point.some.injEq, hnegY] at h1; exact h1
          let x0 := ((qb.conj_eq_self_iff h2 x).mp hxy.1).choose
          let y0 := ((qb.conj_eq_neg_iff h2 y).mp hxy.2).choose
          have hx0 : x = algebraMap F L x0 := ((qb.conj_eq_self_iff h2 x).mp hxy.1).choose_spec
          have hy0 : y = algebraMap F L y0 * qb.α := ((qb.conj_eq_neg_iff h2 y).mp hxy.2).choose_spec
          have hmem : (qb.d ^ 2 * y0) ^ 2 = (qb.d * x0) ^ 3 + (qb.d * a) * (qb.d * x0) ^ 2 +
              (qb.d ^ 2 * b) * (qb.d * x0) + qb.d ^ 3 * c := by
            have heq := (hns_iff x y).mp h
            rw [hx0, hy0, mul_pow, qb.hα] at heq
            have heq' : algebraMap F L (y0 ^ 2 * qb.d) =
                algebraMap F L (x0 ^ 3 + a * x0 ^ 2 + b * x0 + c) := by
              simpa only [map_add, map_mul, map_pow] using heq
            have hF := (algebraMap F L).injective heq'
            linear_combination qb.d ^ 3 * hF
          .some (qb.d * x0) (qb.d ^ 2 * y0) ((hns_Wd _ _).mpr hmem)
      left_inv := fun P => by
        cases P with
        | zero => rfl
        | some x y h =>
          simp only [Point.some.injEq]
          have hx := ((qb.conj_eq_self_iff h2 (algebraMap F L (x / qb.d))).mp
            (qb.conj_algebraMap _)).choose_spec
          have hy := ((qb.conj_eq_neg_iff h2 (algebraMap F L (y / qb.d ^ 2) * qb.α)).mp
            (by rw [map_mul, qb.conj_algebraMap, qb.conj_α]; ring)).choose_spec
          have hx' : ((qb.conj_eq_self_iff h2 (algebraMap F L (x / qb.d))).mp
              (qb.conj_algebraMap _)).choose = x / qb.d := (algebraMap F L).injective hx.symm
          have hy' : ((qb.conj_eq_neg_iff h2 (algebraMap F L (y / qb.d ^ 2) * qb.α)).mp
              (by rw [map_mul, qb.conj_algebraMap, qb.conj_α]; ring)).choose = y / qb.d ^ 2 := by
            have := mul_right_cancel₀ qb.α_ne_zero hy.symm
            exact (algebraMap F L).injective this
          rw [hx', hy']
          exact ⟨mul_div_cancel₀ x hd0, mul_div_cancel₀ y (pow_ne_zero 2 hd0)⟩
      right_inv := fun ⟨Q, hQ⟩ => by
        cases Q with
        | zero => rfl
        | some x y h =>
          ext1
          simp only [Point.some.injEq]
          have hxy : qb.conj x = x ∧ qb.conj y = -y := by
            have h1 := hQ; rw [Point.map_some, Point.neg_some, Point.some.injEq, hnegY] at h1; exact h1
          have hx0 := ((qb.conj_eq_self_iff h2 x).mp hxy.1).choose_spec
          have hy0 := ((qb.conj_eq_neg_iff h2 y).mp hxy.2).choose_spec
          exact ⟨by rw [mul_div_cancel_left₀ _ hd0, ← hx0],
            by rw [mul_div_cancel_left₀ _ (pow_ne_zero 2 hd0), ← hy0]⟩ }
  exact (Nat.card_congr e).symm
theorem card_point_quadExt_odd [DecidableEq F] [DecidableEq L] (h2 : (2 : F) ≠ 0)
    (qb : QuadBasis F L) (a b c : F)
    (W : WeierstrassCurve.Affine F) (hW : W = ⟨0, a, 0, b, c⟩) [W.IsElliptic]
    (Wd : WeierstrassCurve.Affine F)
    (hWd : Wd = ⟨0, qb.d * a, 0, qb.d ^ 2 * b, qb.d ^ 3 * c⟩) [Wd.IsElliptic] :
    Nat.card (W⁄L).Point = Nat.card W.Point * Nat.card Wd.Point := by
  have hd0 : qb.d ≠ 0 := qb.d_ne_zero
  have h2L : (2 : L) ≠ 0 := by
    rw [← map_ofNat (algebraMap F L) 2]
    exact (map_ne_zero_iff _ (algebraMap F L).injective).mpr h2
  let WL : WeierstrassCurve.Affine L := W⁄L
  have : WL.IsElliptic := isElliptic_baseChange_field W
  have hWL : WL = ⟨0, algebraMap F L a, 0, algebraMap F L b, algebraMap F L c⟩ := by
    change W.map (algebraMap F L) = _
    rw [hW]; ext <;> simp [WeierstrassCurve.map]
  let σ : WL.Point →+ WL.Point := Point.map (W' := W) qb.conj.toAlgHom
  have hσ_inv (P : WL.Point) : σ (σ P) = P := by
    cases P with
    | zero => rfl
    | some x y h =>
      change Point.some (qb.conj (qb.conj x)) (qb.conj (qb.conj y)) _ = Point.some x y h
      simp [qb.conj_conj]
  let Em := {Q : WL.Point // σ Q = -Q}
  have hEplus : Nat.card {P : WL.Point // σ P = P} = Nat.card W.Point :=
    card_fix_quadExt_odd h2 qb W
  have hEminus : Nat.card Em = Nat.card Wd.Point :=
    card_antifix_quadExt_odd h2 qb a b c W hW Wd hWd
  let φ : WL.Point → Em := fun P => ⟨P - σ P, by rw [map_sub, hσ_inv, neg_sub]⟩
  have hfib : ∀ q : Em, Nat.card {P : WL.Point // φ P = q} = Nat.card W.Point := by
    intro ⟨Q, hQ⟩
    rcases Q with _ | ⟨x₀, y₀, hQns⟩
    · rw [← hEplus]
      refine Nat.card_congr
        { toFun := fun ⟨P, hP⟩ => ⟨P, (sub_eq_zero.mp (congrArg Subtype.val hP)).symm⟩
          invFun := fun ⟨P, hP⟩ => ⟨P, Subtype.ext (sub_eq_zero.mpr hP.symm)⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    · have hnegY (x y : L) : WL.negY x y = -y := by
        rw [WeierstrassCurve.Affine.negY, hWL]; simp
      have hns_iff (x y : L) : WL.Nonsingular x y ↔
          y ^ 2 = x ^ 3 + algebraMap F L a * x ^ 2 + algebraMap F L b * x + algebraMap F L c := by
        rw [← WL.equation_iff_nonsingular, WL.equation_iff, hWL]
        constructor <;> intro h <;> linear_combination h
      have hQxy : qb.conj x₀ = x₀ ∧ qb.conj y₀ = -y₀ := by
        have h1 := hQ; rw [Point.map_some, Point.neg_some, Point.some.injEq, hnegY] at h1; exact h1
      obtain ⟨x0, hx0⟩ := (qb.conj_eq_self_iff h2 x₀).mp hQxy.1
      obtain ⟨y0, hy0⟩ := (qb.conj_eq_neg_iff h2 y₀).mp hQxy.2
      have hQeqF : qb.d * y0 ^ 2 = x0 ^ 3 + a * x0 ^ 2 + b * x0 + c := by
        have heq := (hns_iff x₀ y₀).mp hQns
        rw [hx0, hy0, mul_pow, qb.hα] at heq
        have heq' : algebraMap F L (qb.d * y0 ^ 2) =
            algebraMap F L (x0 ^ 3 + a * x0 ^ 2 + b * x0 + c) := by
          simp only [map_add, map_mul, map_pow]; linear_combination heq
        exact (algebraMap F L).injective heq'
      let c1 (m : F) : F := x0 + a - qb.d * m ^ 2
      let c0 (m : F) : F := x0 ^ 2 + a * x0 + b + qb.d * m ^ 2 * x0 + 2 * qb.d * y0 * m
      let disc (m : F) : F := c1 m ^ 2 - 4 * c0 m
      have hpoly (m : F) (x : L) :
          (-y₀ + (algebraMap F L m * qb.α) * (x - x₀)) ^ 2 -
            (x ^ 3 + algebraMap F L a * x ^ 2 + algebraMap F L b * x + algebraMap F L c) =
          -(x - x₀) * (x ^ 2 + algebraMap F L (c1 m) * x + algebraMap F L (c0 m)) := by
        have hQeqL : y₀ ^ 2 = x₀ ^ 3 + algebraMap F L a * x₀ ^ 2 +
            algebraMap F L b * x₀ + algebraMap F L c := (hns_iff x₀ y₀).mp hQns
        rw [hx0, hy0]
        dsimp only [c1, c0]
        simp only [map_add, map_sub, map_mul, map_pow, map_ofNat]
        rw [hx0, hy0] at hQeqL
        linear_combination hQeqL +
          (algebraMap F L m ^ 2 * (x - algebraMap F L x0) ^ 2 -
           2 * algebraMap F L y0 * algebraMap F L m * (x - algebraMap F L x0)) * qb.hα
      have hpt_on (m : F) (x : L)
          (hroot : x ^ 2 + algebraMap F L (c1 m) * x + algebraMap F L (c0 m) = 0) :
          WL.Nonsingular x (-y₀ + (algebraMap F L m * qb.α) * (x - x₀)) := by
        rw [hns_iff]
        have := hpoly m x
        rw [hroot, mul_zero] at this
        linear_combination this
      let Em' := {R : Em // R.1 ≠ 0 ∧ R.1 ≠ Point.some x₀ y₀ hQns}
      let RootsF := {p : F × F // p.2 ^ 2 + c1 p.1 * p.2 + c0 p.1 = 0}
      have hcard_Em' : Nat.card Em' + 2 = Nat.card Em := by
        let s : Finset Em := {⟨0, by simp [σ]⟩, ⟨Point.some x₀ y₀ hQns, hQ⟩}
        have hs2 : s.card = 2 := by
          rw [Finset.card_pair]
          intro h
          exact Point.some_ne_zero hQns (congrArg Subtype.val h).symm
        have : Finite WL.Point :=
          Finite.of_equiv (Option {xy : L × L // WL.Nonsingular xy.1 xy.2})
            WL.nonsingularPointEquiv.symm
        let _ : Fintype WL.Point := Fintype.ofFinite _
        let _ : Fintype Em := Fintype.ofFinite _
        let _ : Fintype Em' := Fintype.ofFinite _
        have hcompl : Fintype.card Em' = (Finset.univ \ s).card := by
          rw [← Fintype.card_coe]
          refine Fintype.card_congr (Equiv.ofBijective (fun r : Em' =>
            (⟨r.1, by
              simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, s, Finset.mem_insert,
                Finset.mem_singleton, not_or]
              exact ⟨fun h => r.2.1 (congrArg Subtype.val h),
                fun h => r.2.2 (congrArg Subtype.val h)⟩⟩ : {x : Em // x ∈ Finset.univ \ s})) ⟨?_, ?_⟩)
          · intro a b h
            exact Subtype.ext (congrArg (Subtype.val : {x : Em // x ∈ Finset.univ \ s} → Em) h)
          · rintro ⟨r, hr⟩
            simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, s, Finset.mem_insert,
              Finset.mem_singleton, not_or] at hr
            exact ⟨⟨r, fun h => hr.1 (Subtype.ext h), fun h => hr.2 (Subtype.ext h)⟩, rfl⟩
        rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hcompl,
          Finset.card_sdiff_of_subset (Finset.subset_univ s), Finset.card_univ, hs2]
        have h2le : 2 ≤ Fintype.card Em := by rw [← hs2]; exact Finset.card_le_univ s
        omega
      have hRootsF_eq : Nat.card RootsF = Nat.card Em' := by
        have hroot_to_Em' (m x : F) (hroot : x ^ 2 + c1 m * x + c0 m = 0) :
            let yL : L := -y₀ + (algebraMap F L m * qb.α) * (algebraMap F L x - x₀)
            have hns : WL.Nonsingular (algebraMap F L x) yL := hpt_on m (algebraMap F L x) (by
              have : (algebraMap F L x) ^ 2 + algebraMap F L (c1 m) * algebraMap F L x +
                  algebraMap F L (c0 m) = algebraMap F L (x ^ 2 + c1 m * x + c0 m) := by
                simp only [map_add, map_mul, map_pow]
              rw [this, hroot, map_zero])
            σ (Point.some (algebraMap F L x) yL hns) = -Point.some (algebraMap F L x) yL hns ∧
            Point.some (algebraMap F L x) yL hns ≠ Point.some x₀ y₀ hQns := by
          intro yL hns
          have hσy : qb.conj yL = -yL := by
            dsimp only [yL]
            rw [map_add, map_neg, hQxy.2, map_mul, map_mul, qb.conj_algebraMap, qb.conj_α,
              map_sub, qb.conj_algebraMap, hQxy.1]
            ring
          refine ⟨?_, ?_⟩
          · rw [Point.map_some, Point.neg_some, Point.some.injEq, hnegY]
            exact ⟨qb.conj_algebraMap x, hσy⟩
          · intro hEq
            rw [Point.some.injEq] at hEq
            have hxx : x = x0 := (algebraMap F L).injective (hEq.1.trans hx0)
            have hyy : y₀ = 0 := by
              have : -y₀ = y₀ := by
                have h2eq := hEq.2
                dsimp only [yL] at h2eq
                simpa [hxx, ← hx0] using h2eq
              have h2y : (2 : L) * y₀ = 0 := by linear_combination -this
              exact (mul_eq_zero.mp h2y).resolve_left h2L
            have hy0_zero : y0 = 0 := by
              rw [hy0] at hyy
              exact (algebraMap F L).injective (by simpa using (mul_eq_zero.mp hyy).resolve_right qb.α_ne_zero)
            have hderiv : 3 * x0 ^ 2 + 2 * a * x0 + b = 0 := by
              rw [hxx] at hroot
              dsimp only [c1, c0] at hroot
              rw [hy0_zero] at hroot
              linear_combination hroot
            rw [WL.nonsingular_iff', hWL] at hQns
            rcases hQns.2 with hdx | hdy
            · apply hdx
              simp only [hx0, hy0, hy0_zero, map_zero, zero_mul, mul_zero]
              have hmap : -(3 * algebraMap F L x0 ^ 2 + 2 * algebraMap F L a * algebraMap F L x0 +
                  algebraMap F L b) = algebraMap F L (-(3 * x0 ^ 2 + 2 * a * x0 + b)) := by
                simp only [map_neg, map_add, map_mul, map_pow, map_ofNat]
              simpa only [zero_sub, hderiv, neg_zero, map_zero] using hmap
            · apply hdy
              simp [hy0, hy0_zero]
        let toEm' : RootsF → Em' := fun ⟨⟨m, x⟩, hroot⟩ =>
          let yL : L := -y₀ + (algebraMap F L m * qb.α) * (algebraMap F L x - x₀)
          have hns := hpt_on m (algebraMap F L x) (by
            have : (algebraMap F L x) ^ 2 + algebraMap F L (c1 m) * algebraMap F L x +
                algebraMap F L (c0 m) = algebraMap F L (x ^ 2 + c1 m * x + c0 m) := by
              simp only [map_add, map_mul, map_pow]
            rw [this, hroot, map_zero])
          ⟨⟨Point.some (algebraMap F L x) yL hns, (hroot_to_Em' m x hroot).1⟩,
            Point.some_ne_zero hns, (hroot_to_Em' m x hroot).2⟩
        refine Nat.card_congr (Equiv.ofBijective toEm' ⟨?_, ?_⟩)
        · rintro ⟨⟨m₁, x₁⟩, h₁⟩ ⟨⟨m₂, x₂⟩, h₂⟩ hEq
          have hP := congrArg (fun r : Em' => r.1.1) hEq
          dsimp only [toEm'] at hP
          rw [Point.some.injEq] at hP
          have hx : x₁ = x₂ := (algebraMap F L).injective hP.1
          subst hx
          by_cases hxx : x₁ = x0
          · have hy0_ne : y0 ≠ 0 := by
              intro hz
              apply (hroot_to_Em' m₁ x₁ h₁).2
              rw [Point.some.injEq]
              exact ⟨by rw [hxx, hx0], by simp [hxx, ← hx0, hy0, hz]⟩
            have hlin : 2 * qb.d * y0 * (m₁ - m₂) = 0 := by
              rw [hxx] at h₁ h₂
              dsimp only [c1, c0] at h₁ h₂
              linear_combination h₁ - h₂
            have hcoeff : 2 * qb.d * y0 ≠ 0 := mul_ne_zero (mul_ne_zero h2 hd0) hy0_ne
            have hm : m₁ = m₂ := sub_eq_zero.mp ((mul_eq_zero.mp hlin).resolve_left hcoeff)
            exact Subtype.ext (Prod.ext hm rfl)
          · have hsub_ne : algebraMap F L x₁ - x₀ ≠ 0 := by
              rw [hx0, ← map_sub]
              exact (map_ne_zero_iff _ (algebraMap F L).injective).mpr (sub_ne_zero.mpr hxx)
            have hmL : algebraMap F L m₁ = algebraMap F L m₂ := by
              have h2' : (algebraMap F L m₁ * qb.α) * (algebraMap F L x₁ - x₀) =
                         (algebraMap F L m₂ * qb.α) * (algebraMap F L x₁ - x₀) := by
                linear_combination hP.2
              exact mul_right_cancel₀ qb.α_ne_zero (mul_right_cancel₀ hsub_ne h2')
            exact Subtype.ext (Prod.ext ((algebraMap F L).injective hmL) rfl)
        · rintro ⟨⟨P, hP⟩, hP0, hPQ⟩
          rcases P with _ | ⟨x, y, hns⟩
          · exact (hP0 rfl).elim
          · have hxy : qb.conj x = x ∧ qb.conj y = -y := by
              have h1 := hP; rw [Point.map_some, Point.neg_some, Point.some.injEq, hnegY] at h1; exact h1
            obtain ⟨x1, hx1⟩ := (qb.conj_eq_self_iff h2 x).mp hxy.1
            obtain ⟨y1, hy1⟩ := (qb.conj_eq_neg_iff h2 y).mp hxy.2
            have heq1 : qb.d * y1 ^ 2 = x1 ^ 3 + a * x1 ^ 2 + b * x1 + c := by
              have heq := (hns_iff x y).mp hns
              rw [hx1, hy1, mul_pow, qb.hα] at heq
              have heq' : algebraMap F L (qb.d * y1 ^ 2) =
                  algebraMap F L (x1 ^ 3 + a * x1 ^ 2 + b * x1 + c) := by
                simp only [map_add, map_mul, map_pow]; linear_combination heq
              exact (algebraMap F L).injective heq'
            by_cases hxx : x1 = x0
            · have hy1_sq : y1 ^ 2 = y0 ^ 2 := by
                apply mul_left_cancel₀ hd0
                rw [heq1, hxx, ← hQeqF]
              have hy1_neg : y1 = -y0 := by
                rcases sq_eq_sq_iff_eq_or_eq_neg.mp hy1_sq with h | h
                · exfalso; apply hPQ; rw [Point.some.injEq]
                  exact ⟨by rw [hx1, hxx, hx0], by rw [hy1, h, hy0]⟩
                · exact h
              have hy0_ne : y0 ≠ 0 := by
                intro hz
                apply hPQ; rw [Point.some.injEq]
                exact ⟨by rw [hx1, hxx, hx0], by rw [hy1, hy1_neg, hz, neg_zero, hy0, hz]⟩
              let m : F := -(3 * x0 ^ 2 + 2 * a * x0 + b) / (2 * qb.d * y0)
              have hm_root : x1 ^ 2 + c1 m * x1 + c0 m = 0 := by
                rw [hxx]
                dsimp only [c1, c0, m]
                have hc : 2 * qb.d * y0 ≠ 0 := mul_ne_zero (mul_ne_zero h2 hd0) hy0_ne
                field_simp [hc]; ring
              refine ⟨⟨(m, x1), hm_root⟩, ?_⟩
              ext1; ext1; dsimp only [toEm']; rw [Point.some.injEq]
              exact ⟨hx1.symm, by rw [hxx, ← hx0, sub_self, mul_zero, add_zero, hy1, hy1_neg, map_neg, hy0]; ring⟩
            · let m : F := (y1 + y0) / (x1 - x0)
              have hm_root : x1 ^ 2 + c1 m * x1 + c0 m = 0 := by
                have hxne : x1 - x0 ≠ 0 := sub_ne_zero.mpr hxx
                have hfac : (x1 - x0) * (x1 ^ 2 + c1 m * x1 + c0 m) = 0 := by
                  dsimp only [c1, c0, m]
                  field_simp [hxne]
                  linear_combination -(x1 - x0) * (heq1 - hQeqF)
                exact (mul_eq_zero.mp hfac).resolve_left hxne
              refine ⟨⟨(m, x1), hm_root⟩, ?_⟩
              ext1; ext1; dsimp only [toEm']; rw [Point.some.injEq]
              refine ⟨hx1.symm, ?_⟩
              rw [hx0, hy0, hy1]
              have hxne : x1 - x0 ≠ 0 := sub_ne_zero.mpr hxx
              dsimp only [m]
              rw [← map_sub, mul_right_comm, ← map_mul, div_mul_cancel₀ _ hxne, map_add]
              ring
      let SQ := {P : WL.Point // φ P = ⟨Point.some x₀ y₀ hQns, hQ⟩}
      let RootsS := {p : F × L //
        p.2 ^ 2 + algebraMap F L (c1 p.1) * p.2 + algebraMap F L (c0 p.1) = 0 ∧
        (qb.im p.2 ≠ 0 ∨ disc p.1 = 0)}
      have hSQ_eq : Nat.card RootsS = Nat.card SQ := by
        have hmem_SQ (m : F) (x : L)
            (hroot : x ^ 2 + algebraMap F L (c1 m) * x + algebraMap F L (c0 m) = 0)
            (hcond : qb.im x ≠ 0 ∨ disc m = 0) :
            let yL : L := -y₀ + (algebraMap F L m * qb.α) * (x - x₀)
            have hns : WL.Nonsingular x yL := hpt_on m x hroot
            φ (Point.some x yL hns) = ⟨Point.some x₀ y₀ hQns, hQ⟩ := by
          intro yL hns
          ext1
          change Point.some x yL hns - σ (Point.some x yL hns) = Point.some x₀ y₀ hQns
          have hσ_yL : -qb.conj yL = -y₀ + (algebraMap F L m * qb.α) * (qb.conj x - x₀) := by
            dsimp only [yL]
            rw [map_add, map_neg, hQxy.2, map_mul, map_mul, qb.conj_algebraMap, qb.conj_α,
              map_sub, hQxy.1]
            ring
          have hvieta : x + qb.conj x = -algebraMap F L (c1 m) := by
            rcases hcond with him | hdisc
            · have hne : x ≠ qb.conj x := by
                intro h
                obtain ⟨u, hu⟩ := (qb.conj_eq_self_iff h2 x).mp h.symm
                exact him (by rw [hu, qb.im_algebraMap])
              have hroot' : (qb.conj x) ^ 2 + algebraMap F L (c1 m) * qb.conj x +
                  algebraMap F L (c0 m) = 0 := by
                have := congrArg qb.conj hroot
                simpa only [map_add, map_mul, map_pow, map_zero, qb.conj_algebraMap] using this
              have hfac : (x - qb.conj x) * (x + qb.conj x + algebraMap F L (c1 m)) = 0 := by
                linear_combination hroot - hroot'
              have := (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hne)
              linear_combination this
            · have hsq : (2 * x + algebraMap F L (c1 m)) ^ 2 = 0 := by
                have hdL : algebraMap F L (c1 m) ^ 2 - 4 * algebraMap F L (c0 m) = 0 := by
                  have : algebraMap F L (c1 m) ^ 2 - 4 * algebraMap F L (c0 m) =
                      algebraMap F L (disc m) := by
                    dsimp only [disc]; simp only [map_sub, map_mul, map_pow, map_ofNat]
                  rw [this, hdisc, map_zero]
                linear_combination 4 * hroot + hdL
              have h2x : 2 * x + algebraMap F L (c1 m) = 0 := sq_eq_zero_iff.mp hsq
              have hx_eq : x = algebraMap F L (-c1 m / 2) := by
                rw [map_div₀, map_neg, map_ofNat]
                exact (eq_div_iff h2L).mpr (by linear_combination h2x)
              rw [hx_eq, qb.conj_algebraMap, ← map_add]
              rw [show -c1 m / 2 + -c1 m / 2 = -c1 m by field_simp [h2]; ring, map_neg]
          rw [sub_eq_add_neg, Point.map_some, Point.neg_some]
          simp only [AlgEquiv.coe_toAlgHom]
          have hnot_opp : ¬ (x = qb.conj x ∧ yL = WL.negY (qb.conj x) (WL.negY (qb.conj x) (qb.conj yL))) := by
            rintro ⟨hx_eq, hy_eq⟩
            rw [hnegY, hnegY, neg_neg] at hy_eq
            have hconj_yL : qb.conj yL = -yL := by
              rw [← neg_inj, neg_neg, hσ_yL, ← hx_eq]
            have hyL0 : yL = 0 := by
              have : (2 : L) * yL = 0 := by linear_combination hy_eq + hconj_yL
              exact (mul_eq_zero.mp this).resolve_left h2L
            have h2x : 2 * x + algebraMap F L (c1 m) = 0 := by linear_combination hvieta + hx_eq
            have hderiv : 3 * x ^ 2 + 2 * algebraMap F L a * x + algebraMap F L b = 0 := by
              have halg : 3 * x ^ 2 + 2 * algebraMap F L a * x + algebraMap F L b =
                  2 * yL * (algebraMap F L m * qb.α) +
                  (x ^ 2 + algebraMap F L (c1 m) * x + algebraMap F L (c0 m)) +
                  (x - x₀) * (2 * x + algebraMap F L (c1 m)) := by
                dsimp only [yL, c1, c0]
                rw [hx0, hy0]
                simp only [map_add, map_sub, map_mul, map_pow, map_ofNat]
                linear_combination -(2 * algebraMap F L m ^ 2 * (x - algebraMap F L x0) -
                  2 * algebraMap F L y0 * algebraMap F L m) * qb.hα
              rw [halg, hyL0, hroot, h2x]; ring
            rw [WL.nonsingular_iff', hWL] at hns
            rcases hns.2 with hdx | hdy
            · apply hdx
              simp only [zero_mul, zero_sub, neg_eq_zero]
              exact hderiv
            · apply hdy
              simp [hyL0]
          have hnot_opp' : ¬ (x = qb.conj x ∧ yL = WL.negY (qb.conj x) (-qb.conj yL)) := by
            simpa only [hnegY] using hnot_opp
          rw [Point.add_some hnot_opp, Point.some.injEq]
          have hslope : WL.slope x (qb.conj x) yL (WL.negY (qb.conj x) (qb.conj yL)) =
              algebraMap F L m * qb.α := by
            rw [hnegY]
            rw [WeierstrassCurve.Affine.slope]
            split_ifs with hx_eq hy_eq
            · exfalso; exact hnot_opp' ⟨hx_eq, hy_eq⟩
            · have hyL_ne : yL ≠ 0 := by
                intro hz
                have hcy : qb.conj yL = -yL := by rw [← neg_inj, neg_neg, hσ_yL, ← hx_eq]
                apply hy_eq
                rw [hnegY, neg_neg, hcy, hz, neg_zero]
              have h2x : 2 * x + algebraMap F L (c1 m) = 0 := by linear_combination hvieta + hx_eq
              have halg : 3 * x ^ 2 + 2 * algebraMap F L a * x + algebraMap F L b =
                  2 * yL * (algebraMap F L m * qb.α) +
                  (x ^ 2 + algebraMap F L (c1 m) * x + algebraMap F L (c0 m)) +
                  (x - x₀) * (2 * x + algebraMap F L (c1 m)) := by
                dsimp only [yL, c1, c0]
                rw [hx0, hy0]
                simp only [map_add, map_sub, map_mul, map_pow, map_ofNat]
                linear_combination -(2 * algebraMap F L m ^ 2 * (x - algebraMap F L x0) -
                  2 * algebraMap F L y0 * algebraMap F L m) * qb.hα
              have hnum : 3 * x ^ 2 + 2 * algebraMap F L a * x + algebraMap F L b =
                  2 * yL * (algebraMap F L m * qb.α) := by
                rw [halg, hroot, h2x]; ring
              rw [hWL]
              dsimp only [WeierstrassCurve.Affine.negY]
              have h2y_ne : 2 * yL ≠ 0 := mul_ne_zero h2L hyL_ne
              have hden : yL - (-yL - 0 * x - 0) = 2 * yL := by ring
              rw [hden]
              field_simp [h2y_ne]
              linear_combination hnum
            · have hsub_ne : x - qb.conj x ≠ 0 := sub_ne_zero.mpr hx_eq
              rw [hσ_yL]
              dsimp only [yL]
              field_simp [hsub_ne]; ring
          have haddX : WL.addX x (qb.conj x) (WL.slope x (qb.conj x) yL (WL.negY (qb.conj x) (qb.conj yL))) = x₀ := by
            rw [hslope, WeierstrassCurve.Affine.addX, hWL]
            dsimp only
            rw [mul_pow, qb.hα]
            have hc1 : algebraMap F L (c1 m) = x₀ + algebraMap F L a - algebraMap F L qb.d * algebraMap F L m ^ 2 := by
              dsimp only [c1]; rw [hx0]; simp only [map_add, map_sub, map_mul, map_pow]
            linear_combination -hvieta + hc1
          refine ⟨haddX, ?_⟩
          rw [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negY,
            WeierstrassCurve.Affine.negAddY, haddX, hslope, hWL]
          dsimp only [yL]
          ring
        let toSQ : RootsS → SQ := fun ⟨⟨m, x⟩, hroot, hcond⟩ =>
          let yL : L := -y₀ + (algebraMap F L m * qb.α) * (x - x₀)
          ⟨Point.some x yL (hpt_on m x hroot), hmem_SQ m x hroot hcond⟩
        refine Nat.card_congr (Equiv.ofBijective toSQ ⟨?_, ?_⟩)
        · rintro ⟨⟨m₁, x₁⟩, hr₁, hc₁⟩ ⟨⟨m₂, x₂⟩, hr₂, hc₂⟩ hEq
          have hP := congrArg Subtype.val hEq
          dsimp only [toSQ] at hP
          rw [Point.some.injEq] at hP
          obtain ⟨rfl, hyEq⟩ := hP
          by_cases hxx : x₁ = x₀
          · have hy0_ne : y0 ≠ 0 := by
              intro hz
              have hP0 : Point.some x₁ (-y₀ + (algebraMap F L m₁ * qb.α) * (x₁ - x₀))
                  (hpt_on m₁ x₁ hr₁) = Point.some x₀ y₀ hQns := by
                rw [Point.some.injEq]
                exact ⟨hxx, by simp [hxx, hy0, hz]⟩
              have hφQ : φ (Point.some x₀ y₀ hQns) = ⟨Point.some x₀ y₀ hQns, hQ⟩ := by
                conv_lhs => rw [← hP0]
                exact hmem_SQ m₁ x₁ hr₁ hc₁
              have h2Q : Point.some x₀ y₀ hQns + Point.some x₀ y₀ hQns = Point.some x₀ y₀ hQns := by
                have := congrArg Subtype.val hφQ
                change Point.some x₀ y₀ hQns - σ (Point.some x₀ y₀ hQns) = Point.some x₀ y₀ hQns at this
                rw [hQ, sub_neg_eq_add] at this; exact this
              have hQ0 : Point.some x₀ y₀ hQns = 0 := left_eq_add.mp h2Q.symm
              exact Point.some_ne_zero hQns hQ0
            have hlinL : algebraMap F L (2 * qb.d * y0 * (m₁ - m₂)) = 0 := by
              rw [hxx, hx0] at hr₁ hr₂
              dsimp only [c1, c0] at hr₁ hr₂
              simp only [map_add, map_sub, map_mul, map_pow, map_ofNat] at hr₁ hr₂ ⊢
              linear_combination hr₁ - hr₂
            have hlin : 2 * qb.d * y0 * (m₁ - m₂) = 0 :=
              (map_eq_zero_iff _ (algebraMap F L).injective).mp hlinL
            have hm : m₁ = m₂ := sub_eq_zero.mp ((mul_eq_zero.mp hlin).resolve_left
              (mul_ne_zero (mul_ne_zero h2 hd0) hy0_ne))
            exact Subtype.ext (Prod.ext hm rfl)
          · have hsub_ne : x₁ - x₀ ≠ 0 := sub_ne_zero.mpr hxx
            have hmL : algebraMap F L m₁ = algebraMap F L m₂ := by
              have h2' : (algebraMap F L m₁ * qb.α) * (x₁ - x₀) =
                         (algebraMap F L m₂ * qb.α) * (x₁ - x₀) := by linear_combination hyEq
              exact mul_right_cancel₀ qb.α_ne_zero (mul_right_cancel₀ hsub_ne h2')
            exact Subtype.ext (Prod.ext ((algebraMap F L).injective hmL) rfl)
        · rintro ⟨P, hP⟩
          rcases P with _ | ⟨x, y, hns⟩
          · exfalso
            have := congrArg Subtype.val hP
            change (0 : WL.Point) - σ 0 = Point.some x₀ y₀ hQns at this
            simp [σ] at this
          · have hPsub : Point.some x y hns + (-σ (Point.some x y hns)) = Point.some x₀ y₀ hQns := by
              have := congrArg Subtype.val hP
              simpa only [φ, sub_eq_add_neg] using this
            rw [Point.map_some, Point.neg_some] at hPsub
            simp only [AlgEquiv.coe_toAlgHom] at hPsub
            have hnot_opp : ¬ (x = qb.conj x ∧ y = WL.negY (qb.conj x) (WL.negY (qb.conj x) (qb.conj y))) := by
              intro h
              rw [Point.add_of_Y_eq h.1 h.2] at hPsub
              exact Point.some_ne_zero hQns hPsub.symm
            rw [Point.add_some hnot_opp, Point.some.injEq] at hPsub
            obtain ⟨hx_add, hy_add⟩ := hPsub
            rw [hnegY] at hx_add hy_add
            have hnot_opp' : ¬ (x = qb.conj x ∧ y = WL.negY (qb.conj x) (-qb.conj y)) := by
              simpa only [hnegY] using hnot_opp
            let lam := WL.slope x (qb.conj x) y (-qb.conj y)
            have hlam_conj : qb.conj lam = -lam := by
              dsimp only [lam]
              rw [WeierstrassCurve.Affine.slope]
              split_ifs with hx_eq hy_eq
              · exfalso; exact hnot_opp' ⟨hx_eq, hy_eq⟩
              · have hcy_sq : qb.conj y ^ 2 = y ^ 2 := by
                  have hy1 := (hns_iff x y).mp hns
                  have hy2 := congrArg qb.conj hy1
                  simp only [map_add, map_mul, map_pow, qb.conj_algebraMap, ← hx_eq] at hy2
                  rw [hy2, hy1]
                have hcy_neg : qb.conj y = -y := by
                  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hcy_sq with h | h
                  · exfalso; apply hy_eq; rw [hnegY, neg_neg, h]
                  · exact h
                rw [hWL]; dsimp only [WeierstrassCurve.Affine.negY]
                have hden : y - (-y - 0 * x - 0) = 2 * y := by ring
                rw [hden, zero_mul, sub_zero]
                simp only [map_div₀, map_add, map_mul, map_pow, map_ofNat,
                  qb.conj_algebraMap, ← hx_eq, hcy_neg]
                have hden_ne : 2 * y ≠ 0 := by
                  intro h0; apply hy_eq; rw [hnegY, neg_neg, hcy_neg]; linear_combination h0
                field_simp [hden_ne]
              · rw [map_div₀, map_sub, map_sub, map_neg, qb.conj_conj, qb.conj_conj]
                have hden_ne : x - qb.conj x ≠ 0 := sub_ne_zero.mpr hx_eq
                have hden_ne' : qb.conj x - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hx_eq)
                field_simp [hden_ne, hden_ne']; ring
            obtain ⟨m, hm⟩ := (qb.conj_eq_neg_iff h2 lam).mp hlam_conj
            have hy_eq : y = -y₀ + (algebraMap F L m * qb.α) * (x - x₀) := by
              rw [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negY,
                WeierstrassCurve.Affine.negAddY, hx_add] at hy_add
              change -(lam * (x₀ - x) + y) - WL.a₁ * x₀ - WL.a₃ = y₀ at hy_add
              have ha1 : WL.a₁ = 0 := by rw [hWL]
              have ha3 : WL.a₃ = 0 := by rw [hWL]
              rw [ha1, ha3] at hy_add
              rw [← hm]; linear_combination -hy_add
            have hsum_x : x + qb.conj x = -algebraMap F L (c1 m) := by
              rw [WeierstrassCurve.Affine.addX] at hx_add
              change lam ^ 2 + WL.a₁ * lam - WL.a₂ - x - qb.conj x = x₀ at hx_add
              have ha1 : WL.a₁ = 0 := by rw [hWL]
              have ha2 : WL.a₂ = algebraMap F L a := by rw [hWL]
              rw [ha1, ha2, hm, mul_pow, qb.hα] at hx_add
              dsimp only [c1]
              rw [hx0] at hx_add
              simp only [map_add, map_sub, map_mul, map_pow]
              linear_combination -hx_add
            have hroot : x ^ 2 + algebraMap F L (c1 m) * x + algebraMap F L (c0 m) = 0 := by
              have hp := hpoly m x
              rw [← hy_eq, (hns_iff x y).mp hns, sub_self] at hp
              by_cases hxx : x = x₀
              · have hcy_neg : qb.conj y = -y := by
                  have h1 : y = -y₀ := by rw [hy_eq, hxx]; ring
                  rw [h1, map_neg, hQxy.2]
                have hlam_tan : 3 * x₀ ^ 2 + 2 * algebraMap F L a * x₀ + algebraMap F L b =
                    2 * y * lam := by
                  dsimp only [lam]
                  rw [WeierstrassCurve.Affine.slope, if_pos (by rw [hxx, hQxy.1])]
                  have hne_y : ¬ (y = WL.negY (qb.conj x) (-qb.conj y)) :=
                    fun hy' => hnot_opp' ⟨by rw [hxx, hQxy.1], hy'⟩
                  rw [if_neg hne_y, hWL]
                  dsimp only [WeierstrassCurve.Affine.negY]
                  rw [hxx]
                  have hden : y - (-y - 0 * x₀ - 0) = 2 * y := by ring
                  rw [hden, zero_mul, sub_zero]
                  have h2y_ne : 2 * y ≠ 0 := by
                    intro h0; apply hne_y; rw [hnegY, neg_neg, hcy_neg]; linear_combination h0
                  have hy_ne : y ≠ 0 := (mul_ne_zero_iff.mp h2y_ne).2
                  field_simp [hy_ne]
                have halg : 3 * x₀ ^ 2 + 2 * algebraMap F L a * x₀ + algebraMap F L b =
                    2 * (-y₀) * (algebraMap F L m * qb.α) +
                    (x₀ ^ 2 + algebraMap F L (c1 m) * x₀ + algebraMap F L (c0 m)) := by
                  dsimp only [c1, c0]; rw [hx0, hy0]
                  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat]
                  linear_combination (2 * algebraMap F L y0 * algebraMap F L m) * qb.hα
                have hy_neg : y = -y₀ := by rw [hy_eq, hxx]; ring
                rw [hxx]
                rw [hy_neg, hm] at hlam_tan
                linear_combination hlam_tan - halg
              · exact (mul_eq_zero.mp hp.symm).resolve_left (neg_ne_zero.mpr (sub_ne_zero.mpr hxx))
            have hcond : qb.im x ≠ 0 ∨ disc m = 0 := by
              by_cases him : qb.im x = 0
              · right
                have hx_self : qb.conj x = x := by
                  rw [qb.conj_apply]
                  conv_rhs => rw [qb.eq_re_add_im x]
                  simp [him]
                have h2x : 2 * x + algebraMap F L (c1 m) = 0 := by
                  rw [hx_self] at hsum_x; linear_combination hsum_x
                have hdL : algebraMap F L (disc m) = 0 := by
                  dsimp only [disc]; simp only [map_sub, map_mul, map_pow, map_ofNat]
                  linear_combination (2 * x + algebraMap F L (c1 m)) * h2x - 4 * hroot
                exact (map_eq_zero_iff _ (algebraMap F L).injective).mp hdL
              · exact Or.inl him
            refine ⟨⟨(m, x), hroot, hcond⟩, ?_⟩
            ext1; dsimp only [toSQ]; rw [Point.some.injEq]
            exact ⟨rfl, hy_eq.symm⟩
      have hfiber_two (m : F) :
          (Finset.univ.filter (fun x : F => x ^ 2 + c1 m * x + c0 m = 0)).card +
          (Finset.univ.filter (fun x : L =>
            x ^ 2 + algebraMap F L (c1 m) * x + algebraMap F L (c0 m) = 0 ∧
            (qb.im x ≠ 0 ∨ disc m = 0))).card = 2 := by
        have hsqF (x : F) : x ^ 2 + c1 m * x + c0 m = 0 ↔ (2 * x + c1 m) ^ 2 = disc m := by
          dsimp only [disc]
          constructor
          · intro h; linear_combination 4 * h
          · intro h
            have h4 : (4 : F) * (x ^ 2 + c1 m * x + c0 m) = 0 := by linear_combination h
            exact (mul_eq_zero.mp h4).resolve_left (by
              have : (4 : F) = 2 * 2 := by norm_num
              rw [this]; exact mul_ne_zero h2 h2)
        have hsqL (x : L) :
            x ^ 2 + algebraMap F L (c1 m) * x + algebraMap F L (c0 m) = 0 ↔
            (2 * x + algebraMap F L (c1 m)) ^ 2 = algebraMap F L (disc m) := by
          dsimp only [disc]; simp only [map_sub, map_mul, map_pow, map_ofNat]
          constructor
          · intro h; linear_combination 4 * h
          · intro h
            have h4 : (4 : L) * (x ^ 2 + algebraMap F L (c1 m) * x + algebraMap F L (c0 m)) = 0 := by
              linear_combination h
            exact (mul_eq_zero.mp h4).resolve_left (by
              have : (4 : L) = 2 * 2 := by norm_num
              rw [this]; exact mul_ne_zero h2L h2L)
        by_cases hdm0 : disc m = 0
        · have hF1 : Finset.univ.filter (fun x : F => x ^ 2 + c1 m * x + c0 m = 0) =
              {-c1 m / 2} := by
            ext x; simp only [mem_filter, mem_univ, true_and, mem_singleton, hsqF, hdm0,
              sq_eq_zero_iff]
            constructor
            · intro h; exact (eq_div_iff h2).mpr (by linear_combination h)
            · intro h; rw [h]; field_simp [h2]; ring
          have hL1 : Finset.univ.filter (fun x : L =>
              x ^ 2 + algebraMap F L (c1 m) * x + algebraMap F L (c0 m) = 0 ∧
              (qb.im x ≠ 0 ∨ disc m = 0)) = {-algebraMap F L (c1 m) / 2} := by
            ext x; simp only [mem_filter, mem_univ, true_and, mem_singleton, hsqL, hdm0,
              map_zero, sq_eq_zero_iff, or_true, and_true]
            constructor
            · intro h; exact (eq_div_iff h2L).mpr (by linear_combination h)
            · intro h; rw [h]; field_simp [h2L]; ring
          rw [hF1, hL1, card_singleton, card_singleton]
        · by_cases hsq : IsSquare (disc m)
          · obtain ⟨s, hs⟩ := hsq
            have hs_ne : s ≠ 0 := by intro h; apply hdm0; rw [hs, h, mul_zero]
            have hs2 : s ^ 2 ≠ 0 := pow_ne_zero 2 hs_ne
            have hne_roots : (-c1 m + s) / 2 ≠ (-c1 m - s) / 2 := by
              intro h
              have : 2 * s = 0 := by
                have := congrArg (· * 2) h
                rw [div_mul_cancel₀ _ h2, div_mul_cancel₀ _ h2] at this
                linear_combination this
              exact hs_ne ((mul_eq_zero.mp this).resolve_left h2)
            have hF2 : Finset.univ.filter (fun x : F => x ^ 2 + c1 m * x + c0 m = 0) =
                {(-c1 m + s) / 2, (-c1 m - s) / 2} := by
              ext x; simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, hsqF, hs,
                ← sq, sq_eq_sq_iff_eq_or_eq_neg]
              constructor
              · rintro (h | h)
                · left; exact (eq_div_iff h2).mpr (by linear_combination h)
                · right; exact (eq_div_iff h2).mpr (by linear_combination h)
              · rintro (rfl | rfl)
                · left; field_simp [h2]; ring
                · right; field_simp [h2]; ring
            have hL0 : Finset.univ.filter (fun x : L =>
                x ^ 2 + algebraMap F L (c1 m) * x + algebraMap F L (c0 m) = 0 ∧
                (qb.im x ≠ 0 ∨ disc m = 0)) = ∅ := by
              ext x; simp only [mem_filter, mem_univ, true_and, hsqL, hs, ← sq, map_pow,
                sq_eq_sq_iff_eq_or_eq_neg, hs2, or_false, notMem_empty, iff_false, not_and]
              intro hx him
              rcases hx with h | h
              · have : x = algebraMap F L ((-c1 m + s) / 2) := by
                  rw [map_div₀, map_add, map_neg, map_ofNat]
                  exact (eq_div_iff h2L).mpr (by linear_combination h)
                exact him (by rw [this, qb.im_algebraMap])
              · have : x = algebraMap F L ((-c1 m - s) / 2) := by
                  rw [map_div₀, map_sub, map_neg, map_ofNat]
                  exact (eq_div_iff h2L).mpr (by linear_combination h)
                exact him (by rw [this, qb.im_algebraMap])
            rw [hF2, hL0, card_pair hne_roots, card_empty]
          · have hdiv_sq : IsSquare (disc m / qb.d) := by
              have hχ1 : quadraticChar F (disc m) = -1 :=
                quadraticChar_neg_one_iff_not_isSquare.mpr hsq
              have hχ2 : quadraticChar F qb.d = -1 :=
                quadraticChar_neg_one_iff_not_isSquare.mpr qb.hd
              have hχq : quadraticChar F (disc m / qb.d) = 1 := by
                have hmul : quadraticChar F (disc m / qb.d) * quadraticChar F qb.d =
                    quadraticChar F (disc m) := by
                  rw [← map_mul, div_mul_cancel₀ _ hd0]
                rw [hχ1, hχ2] at hmul; omega
              by_contra hnsq
              have := quadraticChar_neg_one_iff_not_isSquare.mpr hnsq
              rw [hχq] at this; norm_num at this
            obtain ⟨t, ht⟩ := hdiv_sq
            have ht_ne : t ≠ 0 := by
              intro h; apply hdm0
              have := congrArg (· * qb.d) ht
              rw [div_mul_cancel₀ _ hd0, h, zero_mul, zero_mul] at this; exact this
            have hdm_L : algebraMap F L (disc m) = (algebraMap F L t * qb.α) ^ 2 := by
              rw [mul_pow, qb.hα, ← map_pow, ← map_mul]
              congr 1; rw [sq, ← ht, div_mul_cancel₀ _ hd0]
            have hF0 : Finset.univ.filter (fun x : F => x ^ 2 + c1 m * x + c0 m = 0) = ∅ := by
              ext x; simp only [mem_filter, mem_univ, true_and, hsqF, notMem_empty, iff_false]
              intro h; exact hsq ⟨2 * x + c1 m, by rw [← sq]; exact h.symm⟩
            let r₁ : L := (-algebraMap F L (c1 m) + algebraMap F L t * qb.α) / 2
            let r₂ : L := (-algebraMap F L (c1 m) - algebraMap F L t * qb.α) / 2
            have hr_ne : r₁ ≠ r₂ := by
              intro h
              have : (2 : L) * (algebraMap F L t * qb.α) = 0 := by
                have := congrArg (· * 2) h
                dsimp only [r₁, r₂] at this
                rw [div_mul_cancel₀ _ h2L, div_mul_cancel₀ _ h2L] at this
                linear_combination this
              have htα : algebraMap F L t * qb.α = 0 := (mul_eq_zero.mp this).resolve_left h2L
              exact ht_ne ((map_eq_zero_iff _ (algebraMap F L).injective).mp
                ((mul_eq_zero.mp htα).resolve_right qb.α_ne_zero))
            have hL2 : Finset.univ.filter (fun x : L =>
                x ^ 2 + algebraMap F L (c1 m) * x + algebraMap F L (c0 m) = 0 ∧
                (qb.im x ≠ 0 ∨ disc m = 0)) = {r₁, r₂} := by
              ext x
              simp only [mem_filter, mem_univ, true_and, hsqL, hdm_L, sq_eq_sq_iff_eq_or_eq_neg,
                hdm0, or_false, mem_insert, mem_singleton]
              constructor
              · rintro ⟨h | h, _⟩
                · left; dsimp only [r₁]; exact (eq_div_iff h2L).mpr (by linear_combination h)
                · right; dsimp only [r₂]; exact (eq_div_iff h2L).mpr (by linear_combination h)
              · rintro (rfl | rfl)
                · refine ⟨Or.inl (by dsimp only [r₁]; field_simp [h2L]; ring), ?_⟩
                  have hr1 : r₁ = algebraMap F L (-c1 m / 2) + algebraMap F L (t / 2) * qb.α := by
                    dsimp only [r₁]; simp only [map_div₀, map_neg, map_ofNat]; ring
                  rw [hr1, (qb.re_add_im_eq (u := -c1 m / 2) (v := t / 2)).2]
                  exact div_ne_zero ht_ne h2
                · refine ⟨Or.inr (by dsimp only [r₂]; field_simp [h2L]; ring), ?_⟩
                  have hr2 : r₂ = algebraMap F L (-c1 m / 2) + algebraMap F L (-t / 2) * qb.α := by
                    dsimp only [r₂]; simp only [map_div₀, map_neg, map_ofNat]; ring
                  rw [hr2, (qb.re_add_im_eq (u := -c1 m / 2) (v := -t / 2)).2]
                  exact div_ne_zero (neg_ne_zero.mpr ht_ne) h2
            rw [hF0, hL2, card_empty, card_pair hr_ne, zero_add]
      have hsum_roots : Nat.card RootsF + Nat.card RootsS = 2 * Nat.card F := by
        let _ : Fintype RootsF := Fintype.ofFinite _
        let _ : Fintype RootsS := Fintype.ofFinite _
        have hRF : Nat.card RootsF = ∑ m : F,
            (Finset.univ.filter (fun x : F => x ^ 2 + c1 m * x + c0 m = 0)).card := by
          rw [Nat.card_eq_fintype_card]
          have : Fintype.card RootsF =
              (Finset.univ.filter (fun p : F × F => p.2 ^ 2 + c1 p.1 * p.2 + c0 p.1 = 0)).card := by
            rw [Fintype.card_subtype]
          rw [this, Finset.card_filter, Fintype.sum_prod_type]
          simp_rw [Finset.card_filter]
        have hRS : Nat.card RootsS = ∑ m : F,
            (Finset.univ.filter (fun x : L =>
              x ^ 2 + algebraMap F L (c1 m) * x + algebraMap F L (c0 m) = 0 ∧
              (qb.im x ≠ 0 ∨ disc m = 0))).card := by
          rw [Nat.card_eq_fintype_card]
          have : Fintype.card RootsS =
              (Finset.univ.filter (fun p : F × L =>
                p.2 ^ 2 + algebraMap F L (c1 p.1) * p.2 + algebraMap F L (c0 p.1) = 0 ∧
                (qb.im p.2 ≠ 0 ∨ disc p.1 = 0))).card := by
            rw [Fintype.card_subtype]
          rw [this, Finset.card_filter, Fintype.sum_prod_type]
          simp_rw [Finset.card_filter]
        rw [hRF, hRS, ← Finset.sum_add_distrib]
        simp_rw [hfiber_two, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm,
          Nat.card_eq_fintype_card]
      have hadd := card_add_twist_odd h2 a b c qb.d qb.hd W hW Wd hWd
      rw [hRootsF_eq, hSQ_eq] at hsum_roots
      rw [← hEminus] at hadd
      change Nat.card SQ = Nat.card W.Point
      omega
  have : Finite WL.Point :=
    Finite.of_equiv (Option {xy : L × L // WL.Nonsingular xy.1 xy.2})
      WL.nonsingularPointEquiv.symm
  let _ : Fintype WL.Point := Fintype.ofFinite _
  let _ : Fintype Em := Fintype.ofFinite _
  have htotal : Fintype.card WL.Point = ∑ q : Em, Nat.card {P : WL.Point // φ P = q} := by
    rw [← Finset.card_univ,
      Finset.card_eq_sum_card_fiberwise (f := φ) (s := Finset.univ) (t := Finset.univ)
        (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  change Nat.card WL.Point = _
  rw [Nat.card_eq_fintype_card, htotal]
  simp_rw [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card,
    hEminus, mul_comm]
omit [Fintype L] in
lemma quad_poly_splits_odd [DecidableEq F] (h2 : (2 : F) ≠ 0) (qb : QuadBasis F L)
    (A B C₀ : F) (hA : A ≠ 0) :
    (C (algebraMap F L A) * X ^ 2 + C (algebraMap F L B) * X + C (algebraMap F L C₀)).Splits := by
  have hd0 : qb.d ≠ 0 := qb.d_ne_zero
  have h2L : (2 : L) ≠ 0 := by
    rw [← map_ofNat (algebraMap F L) 2]
    exact (map_ne_zero_iff _ (algebraMap F L).injective).mpr h2
  have hAL : algebraMap F L A ≠ 0 := (map_ne_zero_iff _ (algebraMap F L).injective).mpr hA
  have hsqL : IsSquare (algebraMap F L (B ^ 2 - 4 * A * C₀)) := by
    by_cases hsq : IsSquare (B ^ 2 - 4 * A * C₀)
    · obtain ⟨s, hs⟩ := hsq
      exact ⟨algebraMap F L s, by rw [← map_mul, ← hs]⟩
    · have hdiv_sq : IsSquare ((B ^ 2 - 4 * A * C₀) / qb.d) := by
        have hχ1 : quadraticChar F (B ^ 2 - 4 * A * C₀) = -1 :=
          quadraticChar_neg_one_iff_not_isSquare.mpr hsq
        have hχ2 : quadraticChar F qb.d = -1 :=
          quadraticChar_neg_one_iff_not_isSquare.mpr qb.hd
        have hχq : quadraticChar F ((B ^ 2 - 4 * A * C₀) / qb.d) = 1 := by
          have hmul : quadraticChar F ((B ^ 2 - 4 * A * C₀) / qb.d) * quadraticChar F qb.d =
              quadraticChar F (B ^ 2 - 4 * A * C₀) := by
            rw [← map_mul, div_mul_cancel₀ _ hd0]
          rw [hχ1, hχ2] at hmul; omega
        by_contra hnsq
        have := quadraticChar_neg_one_iff_not_isSquare.mpr hnsq
        rw [hχq] at this; norm_num at this
      obtain ⟨t, ht⟩ := hdiv_sq
      refine ⟨algebraMap F L t * qb.α, ?_⟩
      have h1 : (algebraMap F L t * qb.α) * (algebraMap F L t * qb.α) =
          algebraMap F L (t * t * qb.d) := by
        simp only [map_mul]; linear_combination (algebraMap F L t ^ 2) * qb.hα
      rw [h1, ← ht, div_mul_cancel₀ _ hd0]
  obtain ⟨r, hr⟩ := hsqL
  let r₁ : L := (-algebraMap F L B + r) / (2 * algebraMap F L A)
  let r₂ : L := (-algebraMap F L B - r) / (2 * algebraMap F L A)
  have hfac : C (algebraMap F L A) * X ^ 2 + C (algebraMap F L B) * X + C (algebraMap F L C₀) =
      C (algebraMap F L A) * (X - C r₁) * (X - C r₂) := by
    have h2A : 2 * algebraMap F L A ≠ 0 := mul_ne_zero h2L hAL
    have hsum : algebraMap F L A * (r₁ + r₂) = -algebraMap F L B := by
      dsimp only [r₁, r₂]; field_simp [h2A]; ring
    have hprod : algebraMap F L A * (r₁ * r₂) = algebraMap F L C₀ := by
      have hr' : r ^ 2 = algebraMap F L B ^ 2 - 4 * algebraMap F L A * algebraMap F L C₀ := by
        rw [sq, ← hr]; simp only [map_sub, map_mul, map_pow, map_ofNat]
      dsimp only [r₁, r₂]; field_simp [h2A]; linear_combination -hr'
    have hexp : C (algebraMap F L A) * (X - C r₁) * (X - C r₂) =
        C (algebraMap F L A) * X ^ 2 - C (algebraMap F L A * (r₁ + r₂)) * X +
        C (algebraMap F L A * (r₁ * r₂)) := by
      simp only [map_mul, map_add]; ring
    rw [hexp, hsum, hprod, map_neg]; ring
  rw [hfac]
  exact ((Splits.C _).mul (Splits.X_sub_C _)).mul (Splits.X_sub_C _)
lemma nodePoly_twist_flips_odd [DecidableEq F] (a b c d : F) (hd : ¬ IsSquare d)
    (W : WeierstrassCurve F) (hW : W = ⟨0, a, 0, b, c⟩)
    (Wd : WeierstrassCurve F) (hWd : Wd = ⟨0, d * a, 0, d ^ 2 * b, d ^ 3 * c⟩)
    (hΔ : W.Δ = 0) (hc4 : W.c₄ ≠ 0) :
    (C W.c₄ * X ^ 2 + C (W.a₁ * W.c₄) * X -
        C (54 * W.b₆ - 3 * W.b₂ * W.b₄ + W.a₂ * W.c₄)).Splits ↔
      ¬ (C Wd.c₄ * X ^ 2 + C (Wd.a₁ * Wd.c₄) * X -
        C (54 * Wd.b₆ - 3 * Wd.b₂ * Wd.b₄ + Wd.a₂ * Wd.c₄)).Splits := by
  have hd0 : d ≠ 0 := fun h => hd ⟨0, by simp [h]⟩
  have ha1 : W.a₁ = 0 := by rw [hW]
  have ha1d : Wd.a₁ = 0 := by rw [hWd]
  have hrel_c4 : Wd.c₄ = d ^ 2 * W.c₄ := by
    rw [hW, hWd]; unfold WeierstrassCurve.c₄ WeierstrassCurve.b₂ WeierstrassCurve.b₄; ring
  have hrel_v : 54 * Wd.b₆ - 3 * Wd.b₂ * Wd.b₄ + Wd.a₂ * Wd.c₄ =
      d ^ 3 * (54 * W.b₆ - 3 * W.b₂ * W.b₄ + W.a₂ * W.c₄) := by
    rw [hW, hWd]
    unfold WeierstrassCurve.c₄ WeierstrassCurve.b₂ WeierstrassCurve.b₄ WeierstrassCurve.b₆; ring
  set v : F := 54 * W.b₆ - 3 * W.b₂ * W.b₄ + W.a₂ * W.c₄
  have h4v : 4 * v = -W.c₆ := by
    dsimp only [v]; rw [hW]
    unfold WeierstrassCurve.c₆ WeierstrassCurve.c₄ WeierstrassCurve.b₂ WeierstrassCurve.b₄
      WeierstrassCurve.b₆
    ring
  have hc6_sq : W.c₆ ^ 2 = W.c₄ ^ 3 := by
    have h1728 : W.c₄ ^ 3 - W.c₆ ^ 2 = 1728 * W.Δ := by
      unfold WeierstrassCurve.Δ WeierstrassCurve.c₄ WeierstrassCurve.c₆
        WeierstrassCurve.b₂ WeierstrassCurve.b₄ WeierstrassCurve.b₆ WeierstrassCurve.b₈
      ring
    rw [hΔ, mul_zero] at h1728
    linear_combination -h1728
  have hv_ne : v ≠ 0 := by
    intro hv0
    rw [hv0, mul_zero] at h4v
    have hc60 : W.c₆ = 0 := neg_eq_zero.mp h4v.symm
    have hc43 : W.c₄ ^ 3 = 0 := by rw [← hc6_sq, hc60]; ring
    exact hc4 ((pow_eq_zero_iff (by decide : 3 ≠ 0)).mp hc43)
  have hsplits_iff (u w : F) (hu : u ≠ 0) :
      (C u * X ^ 2 - C w).Splits ↔ IsSquare (w / u) := by
    constructor
    · intro hs
      have hdeg : (C u * X ^ 2 - C w).natDegree = 2 := by
        rw [sub_eq_add_neg, ← map_neg]; compute_degree!
      obtain ⟨r, hr⟩ := hs.exists_eval_eq_zero (by rw [degree_eq_natDegree (by intro h0; rw [h0] at hdeg; norm_num at hdeg), hdeg]; decide)
      simp only [eval_sub, eval_mul, eval_C, eval_pow, eval_X] at hr
      refine ⟨r, ?_⟩
      rw [← sq]; exact (div_eq_iff hu).mpr (by linear_combination -hr)
    · rintro ⟨r, hr⟩
      have hfac : C u * X ^ 2 - C w = C u * (X - C r) * (X + C r) := by
        have hw : w = u * r ^ 2 := by
          have := congrArg (· * u) hr
          rw [div_mul_cancel₀ _ hu] at this
          rw [this]; ring
        rw [hw]; simp only [map_mul, map_pow]; ring
      rw [hfac]
      exact ((Splits.C _).mul (Splits.X_sub_C _)).mul
        (by rw [show X + C r = X - C (-r) by simp [sub_neg_eq_add]]; exact Splits.X_sub_C _)
  rw [ha1, ha1d, zero_mul, zero_mul, map_zero, zero_mul, add_zero, add_zero, hrel_v, hrel_c4]
  rw [hsplits_iff W.c₄ v hc4, hsplits_iff (d ^ 2 * W.c₄) (d ^ 3 * v) (mul_ne_zero (pow_ne_zero 2 hd0) hc4)]
  have hrat : d ^ 3 * v / (d ^ 2 * W.c₄) = d * (v / W.c₄) := by field_simp [hd0, hc4]
  rw [hrat]
  have hv_rat_ne : v / W.c₄ ≠ 0 := div_ne_zero hv_ne hc4
  have hχd : quadraticChar F d = -1 := quadraticChar_neg_one_iff_not_isSquare.mpr hd
  constructor
  · rintro ⟨s, hs⟩ ⟨t, ht⟩
    have hs_ne : s ≠ 0 := fun h0 => hv_rat_ne (by rw [hs, h0, mul_zero])
    have ht_ne : t ≠ 0 := fun h0 => mul_ne_zero hd0 hv_rat_ne (by rw [ht, h0, mul_zero])
    have hχ1 : quadraticChar F (v / W.c₄) = 1 := by
      rw [hs, ← sq]; exact quadraticChar_sq_one' hs_ne
    have hχ2 : quadraticChar F (d * (v / W.c₄)) = 1 := by
      rw [ht, ← sq]; exact quadraticChar_sq_one' ht_ne
    rw [map_mul, hχd, hχ1] at hχ2; norm_num at hχ2
  · intro hnsq
    by_contra hnsq1
    have hχ1 : quadraticChar F (v / W.c₄) = -1 :=
      quadraticChar_neg_one_iff_not_isSquare.mpr hnsq1
    have hχ2 : quadraticChar F (d * (v / W.c₄)) = -1 :=
      quadraticChar_neg_one_iff_not_isSquare.mpr hnsq
    rw [map_mul, hχd, hχ1] at hχ2; norm_num at hχ2
end OddChar
section Char2
variable {F L : Type*} [Field F] [Field L] [Algebra F L] [Fintype F] [Fintype L]
private noncomputable def ringEquivZMod2 (hF : Nat.card F = 2) : F ≃+* ZMod 2 := by
  classical
  have hcard : Fintype.card F = 2 := by rwa [← Nat.card_eq_fintype_card]
  have h01 : ∀ x : F, x = 0 ∨ x = 1 := by
    intro x
    have hs : ({(0 : F), 1} : Finset F).card = 2 := Finset.card_pair zero_ne_one
    have huniv : ({(0 : F), 1} : Finset F) = Finset.univ :=
      Finset.eq_univ_of_card _ (by rw [hs, hcard])
    have hx : x ∈ ({(0 : F), 1} : Finset F) := by rw [huniv]; exact Finset.mem_univ x
    simpa using hx
  have h2F : (1 : F) + 1 = 0 := by
    rcases h01 (1 + 1) with h | h
    · exact h
    · exfalso; exact one_ne_zero (add_left_cancel (h.trans (add_zero (1 : F)).symm))
  refine RingEquiv.ofBijective
    ({ toFun := fun x => if x = 0 then 0 else 1
       map_one' := by simp
       map_mul' := fun x y => by rcases h01 x with rfl | rfl <;> rcases h01 y with rfl | rfl <;> simp
       map_zero' := by simp
       map_add' := fun x y => by
         rcases h01 x with rfl | rfl <;> rcases h01 y with rfl | rfl <;> simp [h2F]
         decide } :
      F →+* ZMod 2)
    ⟨?_, ?_⟩
  · intro x y h
    rcases h01 x with rfl | rfl <;> rcases h01 y with rfl | rfl <;> simp_all
  · intro y
    fin_cases y
    · exact ⟨0, by simp; rfl⟩
    · exact ⟨1, by simp; rfl⟩
lemma exists_gf4_generator (hF : Nat.card F = 2) (hL : Nat.card L = 4) :
    ∃ ω : L, ω ^ 2 + ω + 1 = 0 ∧
      (∀ z : L, ∃ u v : F, z = algebraMap F L u + algebraMap F L v * ω) ∧
      (∀ u₁ v₁ u₂ v₂ : F,
        algebraMap F L u₁ + algebraMap F L v₁ * ω = algebraMap F L u₂ + algebraMap F L v₂ * ω →
        u₁ = u₂ ∧ v₁ = v₂) := by
  classical
  have hcardF : Fintype.card F = 2 := by rwa [← Nat.card_eq_fintype_card]
  have hcardL : Fintype.card L = 4 := by rwa [← Nat.card_eq_fintype_card]
  have h01F : ∀ x : F, x = 0 ∨ x = 1 := by
    intro x
    have huniv : ({(0 : F), 1} : Finset F) = Finset.univ :=
      Finset.eq_univ_of_card _ (by rw [Finset.card_pair zero_ne_one, hcardF])
    have hx : x ∈ ({(0 : F), 1} : Finset F) := by rw [huniv]; exact Finset.mem_univ x
    simpa using hx
  have h2L : (1 : L) + 1 = 0 := by
    have h2F : (1 : F) + 1 = 0 := by
      rcases h01F (1 + 1) with h | h
      · exact h
      · exfalso; exact one_ne_zero (add_left_cancel (h.trans (add_zero (1 : F)).symm))
    simpa using congrArg (algebraMap F L) h2F
  have hne_pair : ({(0 : L), 1} : Finset L) ≠ Finset.univ := by
    intro h
    have := congrArg Finset.card h
    rw [Finset.card_pair zero_ne_one, Finset.card_univ, hcardL] at this
    omega
  obtain ⟨ω, -, hω_not⟩ : ∃ ω ∈ (Finset.univ : Finset L), ω ∉ ({(0 : L), 1} : Finset L) := by
    by_contra h; push Not at h
    apply hne_pair; ext x; simp only [Finset.mem_univ, iff_true]; exact h x (Finset.mem_univ x)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hω_not
  obtain ⟨hω0, hω1⟩ := hω_not
  have hω1_ne0 : ω + 1 ≠ 0 := by
    intro h; apply hω1; linear_combination h - h2L
  have hω1_ne1 : ω + 1 ≠ 1 := by
    intro h; apply hω0; linear_combination h
  have hω1_neω : ω + 1 ≠ ω := by
    intro h; exact one_ne_zero (by linear_combination h)
  have h4 : ({(0 : L), 1, ω, ω + 1} : Finset L).card = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hω1_neω.symm]
    · simp [Ne.symm hω1, hω1_ne1.symm]
    · simp [zero_ne_one, Ne.symm hω0, hω1_ne0.symm]
  have hunivL : ({(0 : L), 1, ω, ω + 1} : Finset L) = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [h4, hcardL])
  have hL_cases : ∀ z : L, z = 0 ∨ z = 1 ∨ z = ω ∨ z = ω + 1 := by
    intro z; have : z ∈ ({(0 : L), 1, ω, ω + 1} : Finset L) := by rw [hunivL]; exact Finset.mem_univ z
    simpa [or_assoc] using this
  have hω_sq : ω ^ 2 + ω + 1 = 0 := by
    rcases hL_cases (ω ^ 2) with h | h | h | h
    · exact (hω0 (sq_eq_zero_iff.mp h)).elim
    · exfalso
      have hsq : (ω + 1) ^ 2 = 0 := by linear_combination h + ω * h2L + h2L
      exact hω1_ne0 (sq_eq_zero_iff.mp hsq)
    · exfalso
      have hfac : ω * (ω - 1) = 0 := by linear_combination h
      rcases mul_eq_zero.mp hfac with h0 | h1
      · exact hω0 h0
      · exact hω1 (sub_eq_zero.mp h1)
    · linear_combination h + ω * h2L + h2L
  refine ⟨ω, hω_sq, ?_, ?_⟩
  · intro z
    rcases hL_cases z with rfl | rfl | rfl | rfl
    · exact ⟨0, 0, by simp⟩
    · exact ⟨1, 0, by simp⟩
    · exact ⟨0, 1, by simp⟩
    · exact ⟨1, 1, by simp [add_comm]⟩
  · intro u₁ v₁ u₂ v₂ h
    rcases h01F u₁ with rfl | rfl <;> rcases h01F v₁ with rfl | rfl <;>
    rcases h01F u₂ with rfl | rfl <;> rcases h01F v₂ with rfl | rfl <;>
    simp only [map_zero, map_one, zero_mul, one_mul, zero_add, add_zero] at h
    all_goals first | exact ⟨rfl, rfl⟩ | exact (zero_ne_one h).elim | exact (zero_ne_one h.symm).elim |
      exact (hω0 h).elim | exact (hω0 h.symm).elim | exact (hω1 h).elim | exact (hω1 h.symm).elim |
      exact (hω1_ne0 (by linear_combination h)).elim | exact (hω1_ne0 (by linear_combination -h)).elim |
      exact (hω1_ne1 (by linear_combination h)).elim | exact (hω1_ne1 (by linear_combination -h)).elim |
      exact (hω1_neω (by linear_combination h)).elim | exact (hω1_neω (by linear_combination -h)).elim
private def gf4Add (x y : ZMod 2 × ZMod 2) : ZMod 2 × ZMod 2 := (x.1 + y.1, x.2 + y.2)
private def gf4Mul (x y : ZMod 2 × ZMod 2) : ZMod 2 × ZMod 2 :=
  (x.1 * y.1 + x.2 * y.2, x.1 * y.2 + x.2 * y.1 + x.2 * y.2)
private def gf4Embed (u : ZMod 2) : ZMod 2 × ZMod 2 := (u, 0)
private def f2Delta (a₁ a₂ a₃ a₄ a₆ : ZMod 2) : ZMod 2 :=
  a₁ ^ 6 * a₆ + a₁ ^ 5 * a₃ * a₄ + a₁ ^ 4 * a₂ * a₃ ^ 2 + a₁ ^ 4 * a₄ ^ 2 + a₁ ^ 3 * a₃ ^ 3 + a₃ ^ 4
private def f2Eq (a₁ a₂ a₃ a₄ a₆ x y : ZMod 2) : Bool :=
  decide (y ^ 2 + a₁ * x * y + a₃ * y = x ^ 3 + a₂ * x ^ 2 + a₄ * x + a₆)
private def f4Eq (a₁ a₂ a₃ a₄ a₆ : ZMod 2) (x y : ZMod 2 × ZMod 2) : Bool :=
  let lhs := gf4Add (gf4Add (gf4Mul y y) (gf4Mul (gf4Mul (gf4Embed a₁) x) y))
    (gf4Mul (gf4Embed a₃) y)
  let rhs := gf4Add (gf4Add (gf4Add (gf4Mul (gf4Mul x x) x)
    (gf4Mul (gf4Embed a₂) (gf4Mul x x))) (gf4Mul (gf4Embed a₄) x)) (gf4Embed a₆)
  decide (lhs = rhs)
private def f2Count (a₁ a₂ a₃ a₄ a₆ : ZMod 2) : ℕ :=
  1 + (Finset.univ.filter fun p : ZMod 2 × ZMod 2 => f2Eq a₁ a₂ a₃ a₄ a₆ p.1 p.2 = true).card
private def f4Count (a₁ a₂ a₃ a₄ a₆ : ZMod 2) : ℕ :=
  1 + (Finset.univ.filter fun p : (ZMod 2 × ZMod 2) × (ZMod 2 × ZMod 2) =>
    f4Eq a₁ a₂ a₃ a₄ a₆ p.1 p.2 = true).card
private lemma gf2_check_all :
    ∀ a₁ a₂ a₃ a₄ a₆ : ZMod 2, f2Delta a₁ a₂ a₃ a₄ a₆ ≠ 0 →
      f2Delta a₁ (a₂ + a₁ ^ 2) a₃ a₄ (a₆ + a₃ ^ 2) ≠ 0 ∧
      f2Count a₁ a₂ a₃ a₄ a₆ + f2Count a₁ (a₂ + a₁ ^ 2) a₃ a₄ (a₆ + a₃ ^ 2) = 6 ∧
      f4Count a₁ a₂ a₃ a₄ a₆ =
        f2Count a₁ a₂ a₃ a₄ a₆ * f2Count a₁ (a₂ + a₁ ^ 2) a₃ a₄ (a₆ + a₃ ^ 2) := by
  decide
private lemma delta_eq_f2Delta (W : WeierstrassCurve (ZMod 2)) :
    W.Δ = f2Delta W.a₁ W.a₂ W.a₃ W.a₄ W.a₆ := by
  rcases W with ⟨a₁, a₂, a₃, a₄, a₆⟩
  fin_cases a₁ <;> fin_cases a₂ <;> fin_cases a₃ <;> fin_cases a₄ <;> fin_cases a₆ <;> decide
theorem card_point_quadExt_char2 (hF : Nat.card F = 2) (hL : Nat.card L = 4)
    (W : WeierstrassCurve.Affine F) [W.IsElliptic] :
    let W' : WeierstrassCurve.Affine F := ⟨W.a₁, W.a₂ + W.a₁ ^ 2, W.a₃, W.a₄, W.a₆ + W.a₃ ^ 2⟩
    W'.IsElliptic ∧
    Nat.card W.Point + Nat.card W'.Point = 6 ∧
    Nat.card (W.baseChange L).toAffine.Point = Nat.card W.Point * Nat.card W'.Point := by
  classical
  intro W'
  let eF : F ≃+* ZMod 2 := ringEquivZMod2 hF
  obtain ⟨ω, hω, hspan, huniq⟩ := exists_gf4_generator hF hL
  let φ4 : (ZMod 2 × ZMod 2) ≃ L :=
    Equiv.ofBijective (fun p => algebraMap F L (eF.symm p.1) + algebraMap F L (eF.symm p.2) * ω)
      ⟨fun p q h => by
        obtain ⟨h1, h2⟩ := huniq _ _ _ _ h
        exact Prod.ext (eF.symm.injective h1) (eF.symm.injective h2),
       fun z => by
        obtain ⟨u, v, huv⟩ := hspan z
        exact ⟨(eF u, eF v), by simpa using huv.symm⟩⟩
  have hφ4 (p : ZMod 2 × ZMod 2) :
      φ4 p = algebraMap F L (eF.symm p.1) + algebraMap F L (eF.symm p.2) * ω := rfl
  have h2L : (1 : L) + 1 = 0 := by
    have h2F : (1 : F) + 1 = 0 := eF.injective (by simp; decide)
    simpa using congrArg (algebraMap F L) h2F
  have hφ4_add (p q : ZMod 2 × ZMod 2) : φ4 (gf4Add p q) = φ4 p + φ4 q := by
    rw [hφ4, hφ4, hφ4]; dsimp only [gf4Add]; simp only [map_add]; ring
  have hφ4_mul (p q : ZMod 2 × ZMod 2) : φ4 (gf4Mul p q) = φ4 p * φ4 q := by
    rw [hφ4, hφ4, hφ4]; dsimp only [gf4Mul]; simp only [map_add, map_mul]
    linear_combination -(algebraMap F L (eF.symm p.2) * algebraMap F L (eF.symm q.2)) * hω +
      (algebraMap F L (eF.symm p.2) * algebraMap F L (eF.symm q.2) * (ω + 1)) * h2L
  have hφ4_embed (u : ZMod 2) : φ4 (gf4Embed u) = algebraMap F L (eF.symm u) := by
    rw [hφ4]; dsimp only [gf4Embed]; simp
  let W2 : WeierstrassCurve (ZMod 2) := W.map eF.toRingHom
  have hΔ2_ne : f2Delta W2.a₁ W2.a₂ W2.a₃ W2.a₄ W2.a₆ ≠ 0 := by
    rw [← delta_eq_f2Delta W2]
    have hΔW : W.Δ ≠ 0 := W.coe_Δ' ▸ W.Δ'.ne_zero
    have : W2.Δ = eF W.Δ := WeierstrassCurve.map_Δ W eF.toRingHom
    rw [this]; exact (map_ne_zero_iff eF eF.injective).mpr hΔW
  obtain ⟨hΔ'_ne, hsum6, hprod⟩ := gf2_check_all W2.a₁ W2.a₂ W2.a₃ W2.a₄ W2.a₆ hΔ2_ne
  have hW'_ell : W'.IsElliptic := by
    refine ⟨isUnit_iff_ne_zero.mpr ?_⟩
    intro h0
    have hmap : eF.toRingHom W'.Δ = 0 := by simpa using congrArg eF h0
    rw [← WeierstrassCurve.map_Δ W' eF.toRingHom] at hmap
    have hW'2 : WeierstrassCurve.map W' eF.toRingHom =
        ⟨W2.a₁, W2.a₂ + W2.a₁ ^ 2, W2.a₃, W2.a₄, W2.a₆ + W2.a₃ ^ 2⟩ := by
      ext <;> simp [W', W2, WeierstrassCurve.map]
    rw [hW'2, delta_eq_f2Delta] at hmap
    exact hΔ'_ne hmap
  have hcard_F (V : WeierstrassCurve.Affine F) [V.IsElliptic] :
      Nat.card V.Point = f2Count (eF V.a₁) (eF V.a₂) (eF V.a₃) (eF V.a₄) (eF V.a₆) := by
    let S := Finset.univ.filter fun p : ZMod 2 × ZMod 2 =>
      f2Eq (eF V.a₁) (eF V.a₂) (eF V.a₃) (eF V.a₄) (eF V.a₆) p.1 p.2 = true
    have heq (x y : F) : V.Nonsingular x y ↔
        f2Eq (eF V.a₁) (eF V.a₂) (eF V.a₃) (eF V.a₄) (eF V.a₆) (eF x) (eF y) = true := by
      rw [← V.equation_iff_nonsingular, V.equation_iff]
      simp only [f2Eq, decide_eq_true_eq]
      constructor
      · intro h; have := congrArg eF h; simpa only [map_add, map_mul, map_pow] using this
      · intro h; apply eF.injective; simpa only [map_add, map_mul, map_pow] using h
    let e : V.Point ≃ Option S :=
      { toFun := fun P => match P with
          | 0 => none
          | .some x y h => some ⟨(eF x, eF y), mem_filter.mpr ⟨mem_univ _, (heq x y).mp h⟩⟩
        invFun := fun o => match o with
          | none => 0
          | some ⟨p, hp⟩ => .some (eF.symm p.1) (eF.symm p.2)
              ((heq _ _).mpr (by simpa using (mem_filter.mp hp).2))
        left_inv := by rintro (_ | ⟨x, y, h⟩) <;> first | rfl | simp
        right_inv := by rintro (_ | ⟨⟨x, y⟩, h⟩) <;> first | rfl | simp }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_coe]
    dsimp only [f2Count, S]; omega
  have hcard_L :
      Nat.card (W.baseChange L).toAffine.Point =
        f4Count W2.a₁ W2.a₂ W2.a₃ W2.a₄ W2.a₆ := by
    let WL : WeierstrassCurve.Affine L := (W.baseChange L).toAffine
    have : WL.IsElliptic := isElliptic_baseChange_field W
    let S := Finset.univ.filter fun p : (ZMod 2 × ZMod 2) × (ZMod 2 × ZMod 2) =>
      f4Eq W2.a₁ W2.a₂ W2.a₃ W2.a₄ W2.a₆ p.1 p.2 = true
    have heq (p q : ZMod 2 × ZMod 2) : WL.Nonsingular (φ4 p) (φ4 q) ↔
        f4Eq W2.a₁ W2.a₂ W2.a₃ W2.a₄ W2.a₆ p q = true := by
      rw [← WL.equation_iff_nonsingular, WL.equation_iff]
      simp only [f4Eq, decide_eq_true_eq]
      have ha (a : F) : algebraMap F L a = φ4 (gf4Embed (eF a)) := by
        rw [hφ4_embed]; simp
      have hWL_a : WL.a₁ = algebraMap F L W.a₁ ∧ WL.a₂ = algebraMap F L W.a₂ ∧
          WL.a₃ = algebraMap F L W.a₃ ∧ WL.a₄ = algebraMap F L W.a₄ ∧
          WL.a₆ = algebraMap F L W.a₆ := ⟨rfl, rfl, rfl, rfl, rfl⟩
      have hW2_a : W2.a₁ = eF W.a₁ ∧ W2.a₂ = eF W.a₂ ∧ W2.a₃ = eF W.a₃ ∧
          W2.a₄ = eF W.a₄ ∧ W2.a₆ = eF W.a₆ := ⟨rfl, rfl, rfl, rfl, rfl⟩
      rw [hWL_a.1, hWL_a.2.1, hWL_a.2.2.1, hWL_a.2.2.2.1, hWL_a.2.2.2.2,
        hW2_a.1, hW2_a.2.1, hW2_a.2.2.1, hW2_a.2.2.2.1, hW2_a.2.2.2.2]
      constructor
      · intro h
        apply φ4.injective
        simp only [hφ4_add, hφ4_mul, hφ4_embed, RingEquiv.symm_apply_apply]
        linear_combination h
      · intro h
        have h' := congrArg φ4 h
        simp only [hφ4_add, hφ4_mul, hφ4_embed, RingEquiv.symm_apply_apply] at h'
        linear_combination h'
    let e : WL.Point ≃ Option S :=
      { toFun := fun P => match P with
          | 0 => none
          | .some x y h => some ⟨(φ4.symm x, φ4.symm y),
              mem_filter.mpr ⟨mem_univ _, (heq _ _).mp (by simpa using h)⟩⟩
        invFun := fun o => match o with
          | none => 0
          | some ⟨⟨p, q⟩, hp⟩ => .some (φ4 p) (φ4 q) ((heq p q).mpr (mem_filter.mp hp).2)
        left_inv := by rintro (_ | ⟨x, y, h⟩) <;> first | rfl | simp
        right_inv := by rintro (_ | ⟨⟨p, q⟩, h⟩) <;> first | rfl | simp }
    change Nat.card WL.Point = _
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_coe]
    dsimp only [f4Count, S]; omega
  refine ⟨hW'_ell, ?_, ?_⟩
  · rw [hcard_F W, hcard_F W']
    simpa [W', W2, WeierstrassCurve.map] using hsum6
  · rw [hcard_L, hcard_F W, hcard_F W']
    simpa [W', W2, WeierstrassCurve.map] using hprod
lemma quad_poly_splits_char2 (hF : Nat.card F = 2) (hL : Nat.card L = 4)
    (A B C₀ : F) (hA : A ≠ 0) :
    (C (algebraMap F L A) * X ^ 2 + C (algebraMap F L B) * X + C (algebraMap F L C₀)).Splits := by
  let eF := ringEquivZMod2 hF
  obtain ⟨ω, hω, -, -⟩ := exists_gf4_generator hF hL
  have hz2 : ∀ y : ZMod 2, y = 0 ∨ y = 1 := by decide
  have h01F : ∀ x : F, x = 0 ∨ x = 1 := by
    intro x
    rcases hz2 (eF x) with h | h
    · left; exact eF.injective (by simpa using h)
    · right; exact eF.injective (by simpa using h)
  have h2L : (1 : L) + 1 = 0 := by
    have h2F : (1 : F) + 1 = 0 := eF.injective (by simp; decide)
    simpa using congrArg (algebraMap F L) h2F
  have hA1 : A = 1 := (h01F A).resolve_left hA
  subst hA1
  rcases h01F B with rfl | rfl <;> rcases h01F C₀ with rfl | rfl
  · rw [show C (algebraMap F L 1) * X ^ 2 + C (algebraMap F L 0) * X + C (algebraMap F L 0) =
        X * X by simp [sq]]
    exact Splits.X.mul Splits.X
  · have hfac : C (algebraMap F L 1) * X ^ 2 + C (algebraMap F L 0) * X + C (algebraMap F L 1) =
        (X - C (1 : L)) * (X - C (1 : L)) := by
      have h2C : (2 : L[X]) = 0 := by
        have := congrArg (C : L →+* L[X]) h2L
        simp only [map_add, map_one, map_zero] at this
        linear_combination this
      simp only [map_one, map_zero, one_mul, zero_mul, add_zero]
      linear_combination X * h2C
    rw [hfac]; exact (Splits.X_sub_C _).mul (Splits.X_sub_C _)
  · rw [show C (algebraMap F L 1) * X ^ 2 + C (algebraMap F L 1) * X + C (algebraMap F L 0) =
        X * (X - C (-1 : L)) by simp [sub_neg_eq_add, sq]; ring]
    exact Splits.X.mul (Splits.X_sub_C _)
  · have hfac : C (algebraMap F L 1) * X ^ 2 + C (algebraMap F L 1) * X + C (algebraMap F L 1) =
        (X - C ω) * (X - C (ω + 1)) := by
      have h2C : (2 : L[X]) = 0 := by
        have := congrArg (C : L →+* L[X]) h2L
        simp only [map_add, map_one, map_zero] at this
        linear_combination this
      have hωC : C (ω * (ω + 1)) = 1 := by
        have hmul : ω * (ω + 1) = 1 := by linear_combination hω - h2L
        rw [hmul, map_one]
      have hsumC : C (ω + (ω + 1)) = 1 := by
        have hsum : ω + (ω + 1) = 1 := by linear_combination ω * h2L
        rw [hsum, map_one]
      have hexp : (X - C ω) * (X - C (ω + 1)) =
          X ^ 2 - C (ω + (ω + 1)) * X + C (ω * (ω + 1)) := by
        simp only [map_add, map_mul]; ring
      rw [hexp, hsumC, hωC]
      simp only [map_one, one_mul]
      linear_combination X * h2C
    rw [hfac]; exact (Splits.X_sub_C _).mul (Splits.X_sub_C _)
lemma nodePoly_twist_flips_char2 (hF : Nat.card F = 2) (W : WeierstrassCurve F)
    (hc4 : W.c₄ ≠ 0) :
    let W' : WeierstrassCurve F := ⟨W.a₁, W.a₂ + W.a₁ ^ 2, W.a₃, W.a₄, W.a₆ + W.a₃ ^ 2⟩
    (C W.c₄ * X ^ 2 + C (W.a₁ * W.c₄) * X -
        C (54 * W.b₆ - 3 * W.b₂ * W.b₄ + W.a₂ * W.c₄)).Splits ↔
      ¬ (C W'.c₄ * X ^ 2 + C (W'.a₁ * W'.c₄) * X -
        C (54 * W'.b₆ - 3 * W'.b₂ * W'.b₄ + W'.a₂ * W'.c₄)).Splits := by
  intro W'
  let eF := ringEquivZMod2 hF
  have hz2 : ∀ y : ZMod 2, y = 0 ∨ y = 1 := by decide
  have h01F : ∀ x : F, x = 0 ∨ x = 1 := by
    intro x
    rcases hz2 (eF x) with h | h
    · left; exact eF.injective (by simpa using h)
    · right; exact eF.injective (by simpa using h)
  have h2F : (2 : F) = 0 := eF.injective (by rw [map_ofNat, map_zero]; decide)
  have hneg (x : F) : -x = x := by linear_combination -x * h2F
  have hc4_eq (V : WeierstrassCurve F) : V.c₄ = V.a₁ ^ 4 := by
    unfold WeierstrassCurve.c₄ WeierstrassCurve.b₂ WeierstrassCurve.b₄
    linear_combination (4 * V.a₁ ^ 2 * V.a₂ + 8 * V.a₂ ^ 2 - 24 * V.a₄ - 12 * V.a₁ * V.a₃) * h2F
  have ha1 : W.a₁ = 1 := by
    rcases h01F W.a₁ with h | h
    · exfalso; apply hc4; rw [hc4_eq, h]; simp
    · exact h
  have hv_eq (V : WeierstrassCurve F) (ha : V.a₁ = 1) :
      54 * V.b₆ - 3 * V.b₂ * V.b₄ + V.a₂ * V.c₄ = V.a₃ + V.a₂ := by
    have hc4V : V.c₄ = 1 := by rw [hc4_eq, ha, one_pow]
    rw [hc4V, mul_one]
    unfold WeierstrassCurve.b₂ WeierstrassCurve.b₄ WeierstrassCurve.b₆
    rw [ha]
    linear_combination (27 * V.a₃ ^ 2 + 108 * V.a₆ - 6 * V.a₂ * V.a₃ - 3 * V.a₄ - 12 * V.a₂ * V.a₄ - 2 * V.a₃) * h2F
  have hc4W : W.c₄ = 1 := by rw [hc4_eq, ha1, one_pow]
  have hc4W' : W'.c₄ = 1 := by rw [hc4_eq]; simp [W', ha1]
  have ha1' : W'.a₁ = 1 := by simp [W', ha1]
  have hvW := hv_eq W ha1
  have hvW' : 54 * W'.b₆ - 3 * W'.b₂ * W'.b₄ + W'.a₂ * W'.c₄ = W.a₃ + W.a₂ + 1 := by
    rw [hv_eq W' ha1']; dsimp only [W']; rw [ha1]; ring
  rw [hvW, hvW', hc4W, hc4W', ha1, one_mul, map_one, one_mul, one_mul]
  have hsub (c : F) : X ^ 2 + X - C c = X ^ 2 + X + C c := by
    rw [sub_eq_add_neg, ← map_neg, hneg]
  rw [hsub, hsub]
  have hsp0 : (X ^ 2 + X + C (0 : F)).Splits := by
    rw [map_zero, add_zero, show (X ^ 2 + X : F[X]) = X * (X - C (-1 : F)) by simp [sub_neg_eq_add, sq]; ring]
    exact Splits.X.mul (Splits.X_sub_C _)
  have hsp1 : ¬ (X ^ 2 + X + C (1 : F)).Splits := by
    intro hs
    have hdeg : (X ^ 2 + X + C (1 : F)).natDegree = 2 := by compute_degree!
    obtain ⟨r, hr⟩ := hs.exists_eval_eq_zero (by
      rw [degree_eq_natDegree (by intro h0; rw [h0] at hdeg; norm_num at hdeg), hdeg]; decide)
    simp only [eval_add, eval_pow, eval_X, eval_C] at hr
    rcases h01F r with rfl | rfl
    · simp at hr
    · apply one_ne_zero (α := F); linear_combination hr - h2F
  rcases h01F (W.a₃ + W.a₂) with h | h
  · rw [h, zero_add]; exact ⟨fun _ => hsp1, fun _ => hsp0⟩
  · rw [h, show (1 : F) + 1 = 0 by linear_combination h2F]; exact ⟨fun h1 => (hsp1 h1).elim, fun h0 => (h0 hsp0).elim⟩
end Char2
end OMA_ArtinQuad_A

namespace OMA_ArtinQuad_B
open WeierstrassCurve WeierstrassCurve.Affine Polynomial IsDiscreteValuationRing
  IsDedekindDomain.HeightOneSpectrum IsLocalRing OMA_ArtinQuad_A
section LocalToolkit
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/91d475fe9d88d134c54fd78d76f3ce42d860af33/proofs/WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R2.H1.lean (via LTS Wiki)
lemma point_card_change {F : Type*} [Field F] (W : WeierstrassCurve F) [W.IsElliptic]
    (C : VariableChange F) :
    Nat.card (C • W).toAffine.Point = Nat.card W.toAffine.Point := by
  let e : F × F ≃ F × F := {
    toFun p := (C.u ^ 2 * p.1 + C.r, C.u ^ 3 * p.2 + C.s * (C.u ^ 2 * p.1) + C.t)
    invFun p := ((p.1 - C.r) / C.u ^ 2, (p.2 - C.s * (p.1 - C.r) - C.t) / C.u ^ 3)
    left_inv p := Prod.ext (by simp) (by simp; field_simp; ring)
    right_inv p := by ext <;> (simp; field_simp; ring) }
  have hns (p : F × F) :
      (C • W).toAffine.Nonsingular p.1 p.2 ↔ W.toAffine.Nonsingular (e p).1 (e p).2 := by
    have h : (⟨1, p.1, 0, p.2⟩ : VariableChange F) * C =
        ⟨C.u, 0, C.s, 0⟩ * ⟨1, (e p).1, 0, (e p).2⟩ := by
      ext <;> simp [e, VariableChange.mul_def] <;> ring
    rw [← Affine.equation_iff_nonsingular, Affine.equation_iff_variableChange, Affine.equation_zero,
      ← Affine.equation_iff_nonsingular, Affine.equation_iff_variableChange, Affine.equation_zero,
      ← mul_smul, h, mul_smul]
    simp [variableChange_a₆]
  exact Nat.card_congr <| (C • W).toAffine.nonsingularPointEquiv.trans <|
    (e.subtypeEquiv hns).optionCongr.trans W.toAffine.nonsingularPointEquiv.symm
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/91d475fe9d88d134c54fd78d76f3ce42d860af33/proofs/WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R2.H1.lean (via LTS Wiki)
lemma nodePoly_splits_iff {F : Type*} [Field F] (W : WeierstrassCurve F)
    (V : VariableChange F) :
    (C (V • W).c₄ * X ^ 2 + C ((V • W).a₁ * (V • W).c₄) * X -
        C (54 * (V • W).b₆ - 3 * (V • W).b₂ * (V • W).b₄ + (V • W).a₂ * (V • W).c₄)).Splits ↔
      (C W.c₄ * X ^ 2 + C (W.a₁ * W.c₄) * X -
        C (54 * W.b₆ - 3 * W.b₂ * W.b₄ + W.a₂ * W.c₄)).Splits := by
  have fw (U : WeierstrassCurve F) (C' : VariableChange F)
      (h : (C U.c₄ * X ^ 2 + C (U.a₁ * U.c₄) * X -
        C (54 * U.b₆ - 3 * U.b₂ * U.b₄ + U.a₂ * U.c₄)).Splits) :
      (C (C' • U).c₄ * X ^ 2 + C ((C' • U).a₁ * (C' • U).c₄) * X -
        C (54 * (C' • U).b₆ - 3 * (C' • U).b₂ * (C' • U).b₄ + (C' • U).a₂ * (C' • U).c₄)).Splits := by
    have hq (a b c u s v : F) :
        C v * (C a * X ^ 2 + C b * X - C c).comp (C u * X + C s) =
        C (v * a * u ^ 2) * X ^ 2 + C (v * (2 * a * u * s + b * u)) * X -
          C (v * (c - a * s ^ 2 - b * s)) := by
      simp only [sub_comp, add_comp, mul_comp, pow_comp, C_comp, X_comp, map_mul, map_add,
        map_sub, map_pow, map_ofNat]
      ring
    have heq :
        C (C' • U).c₄ * X ^ 2 + C ((C' • U).a₁ * (C' • U).c₄) * X -
          C (54 * (C' • U).b₆ - 3 * (C' • U).b₂ * (C' • U).b₄ + (C' • U).a₂ * (C' • U).c₄) =
        C ((C'.u : F)⁻¹) ^ 6 *
          (C U.c₄ * X ^ 2 + C (U.a₁ * U.c₄) * X -
            C (54 * U.b₆ - 3 * U.b₂ * U.b₄ + U.a₂ * U.c₄)).comp (C (C'.u : F) * X + C C'.s) := by
      rw [← map_pow, hq]
      simp only [variableChange_c₄, variableChange_a₁, variableChange_a₂, variableChange_b₂,
        variableChange_b₄, variableChange_b₆, Units.val_inv_eq_inv_val]
      congr 3 <;> congr 1 <;> (field_simp <;> unfold WeierstrassCurve.c₄ <;> ring)
    rw [heq]
    exact ((Splits.C _).pow _).mul (h.comp_of_natDegree_le_one (by compute_degree))
  exact ⟨fun h ↦ by simpa using fw (V • W) V⁻¹ h, fw W V⟩
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/91d475fe9d88d134c54fd78d76f3ce42d860af33/proofs/WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R2.H1.lean (via LTS Wiki)
lemma exists_integral_vc_of_unit_u (R : Type*) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (UI VI : WeierstrassCurve R) (D : VariableChange K)
    (hw : D • (UI.map (algebraMap R K)) = VI.map (algebraMap R K))
    (huV : valuation K (IsDiscreteValuationRing.maximalIdeal R) (D.u : K) = 1) :
    ∃ C' : VariableChange R, C'.map (algebraMap R K) = D ∧ C' • UI = VI := by
  let v := valuation K (IsDiscreteValuationRing.maximalIdeal R)
  obtain ⟨u, hu⟩ : ∃ u : Rˣ, algebraMap R K (u : R) = (D.u : K) := by
    have lift (x : Kˣ) (hv : v (x : K) = 1) (hint : IsLocalization.IsInteger R (x : K)) :
        ∃ w : Rˣ, algebraMap R K (w : R) = x := by
      obtain ⟨a, ha⟩ := hint
      exact ⟨(notMem_maximalIdeal.mp ((valuation_eq_one_iff_notMem _).mp (ha ▸ hv))).unit, ha⟩
    rcases ValuationRing.isInteger_or_isInteger R (D.u : K) with h | h
    · exact lift D.u huV h
    · obtain ⟨w, hw⟩ := lift D.u⁻¹ (by simpa [v, Units.val_inv_eq_inv_val] using huV)
        (by simpa [Units.val_inv_eq_inv_val] using h)
      exact ⟨w⁻¹, by simp [hw, Units.val_inv_eq_inv_val]⟩
  obtain ⟨r, hr⟩ : ∃ r : R, algebraMap R K r = D.r := by
    refine IsIntegrallyClosed.isIntegral_iff.mp
      ⟨X ^ 4 - (C UI.b₄ * X ^ 2 + C (2 * UI.b₆ + (u : R) ^ 6 * VI.b₆) * X +
        C (UI.b₈ - (u : R) ^ 8 * VI.b₈)), monic_X_pow_sub (by compute_degree; decide), ?_⟩
    have hq : D.r ^ 4 = (UI.map (algebraMap R K)).b₄ * D.r ^ 2 +
        (2 * (UI.map (algebraMap R K)).b₆ + (D.u : K) ^ 6 * (D • UI.map (algebraMap R K)).b₆) * D.r +
        ((UI.map (algebraMap R K)).b₈ - (D.u : K) ^ 8 * (D • UI.map (algebraMap R K)).b₈) := by
      rw [variableChange_b₆, variableChange_b₈, Units.val_inv_eq_inv_val]; field_simp; ring
    rw [hw] at hq
    simpa [hu, map_ofNat] using sub_eq_zero.mpr hq
  have lift2 (x : K) (a b : R) (h : x ^ 2 = algebraMap R K a * x + algebraMap R K b) :
      ∃ y : R, algebraMap R K y = x :=
    IsIntegrallyClosed.isIntegral_iff.mp
      ⟨X ^ 2 - (C a * X + C b), monic_X_pow_sub (by compute_degree; decide), by
        simpa using sub_eq_zero.mpr h⟩
  obtain ⟨s, hs⟩ := lift2 D.s (-UI.a₁) (UI.a₂ + 3 * r - (u : R) ^ 2 * VI.a₂) <| by
    simp only [map_sub, map_add, map_mul, map_neg, map_pow, map_ofNat, hu, hr]
    change _ = _ + (_ - _ * (VI.map (algebraMap R K)).a₂)
    rw [← hw, variableChange_a₂, Units.val_inv_eq_inv_val]
    simp only [map_a₁, map_a₂]; field_simp; ring
  obtain ⟨t, ht⟩ := lift2 D.t (-UI.a₃ - r * UI.a₁)
      (UI.a₆ + r * UI.a₄ + r ^ 2 * UI.a₂ + r ^ 3 - (u : R) ^ 6 * VI.a₆) <| by
    simp only [map_sub, map_add, map_mul, map_neg, map_pow, hu, hr]
    change _ = _ + (_ - _ * (VI.map (algebraMap R K)).a₆)
    rw [← hw, variableChange_a₆, Units.val_inv_eq_inv_val]
    simp only [map_a₁, map_a₂, map_a₃, map_a₄, map_a₆]; field_simp; ring
  let C' : VariableChange R := ⟨u, r, s, t⟩
  have hC' : C'.map (algebraMap R K) = D := VariableChange.ext (Units.ext hu) hr hs ht
  have hi : C' • UI = VI := WeierstrassCurve.map_injective (IsFractionRing.injective R K) <| by
    change (C' • UI).map (algebraMap R K) = VI.map (algebraMap R K)
    rw [← map_variableChange, hC']; exact hw
  exact ⟨C', hC', hi⟩
lemma val_Δ_le_of_isMinimal (R : Type*) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (A : WeierstrassCurve K) [IsMinimal R A] (G : VariableChange K) [IsIntegral R (G • A)] :
    valuation K (IsDiscreteValuationRing.maximalIdeal R) (G • A).Δ ≤
      valuation K (IsDiscreteValuationRing.maximalIdeal R) A.Δ := by
  have h : valuation_Δ_aux R (G • A) ≤ valuation_Δ_aux R ((1 : VariableChange K) • A) :=
    le_of_not_gt fun h ↦
      (maximalFor_iff_forall_gt.mp (IsMinimal.val_Δ_maximal (R := R) (W := A))).2 h inferInstance
  rw [one_smul] at h
  change (valuation_Δ_aux R (G • A)).val ≤ (valuation_Δ_aux R A).val at h
  simpa only [valuation_Δ_aux_eq_of_isIntegral] using h
lemma isMinimal_of_val_Δ_ge (R : Type*) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) [IsIntegral R W]
    (hmax : ∀ G : VariableChange K, IsIntegral R (G • W) →
      valuation K (IsDiscreteValuationRing.maximalIdeal R) (G • W).Δ ≤
        valuation K (IsDiscreteValuationRing.maximalIdeal R) W.Δ) :
    IsMinimal R W := by
  refine ⟨⟨by simpa using (inferInstance : IsIntegral R W), ?_⟩⟩
  intro G hG _
  have : IsIntegral R (G • W) := hG
  change (valuation_Δ_aux R (G • W)).val ≤ (valuation_Δ_aux R ((1 : VariableChange K) • W)).val
  rw [one_smul, valuation_Δ_aux_eq_of_isIntegral, valuation_Δ_aux_eq_of_isIntegral]
  exact hmax G hG
lemma isMinimal_of_good (R : Type*) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) [IsIntegral R W]
    (hΔ : valuation K (IsDiscreteValuationRing.maximalIdeal R) W.Δ = 1) :
    IsMinimal R W := by
  refine isMinimal_of_val_Δ_ge R W fun G hG => ?_
  rw [hΔ]
  obtain ⟨r, hr⟩ := Δ_integral_of_isIntegral R (G • W)
  rw [← hr]
  exact valuation_le_one (IsDiscreteValuationRing.maximalIdeal R) r
lemma isMinimal_of_mult (R : Type*) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) [IsIntegral R W]
    (hc4 : valuation K (IsDiscreteValuationRing.maximalIdeal R) W.c₄ = 1) :
    IsMinimal R W := by
  refine isMinimal_of_val_Δ_ge R W fun G hG => ?_
  have hc4G : valuation K (IsDiscreteValuationRing.maximalIdeal R) (G • W).c₄ ≤ 1 := by
    have : IsIntegral R (G • W) := hG
    rw [← integralModel_c₄_eq R (G • W)]
    exact valuation_le_one (IsDiscreteValuationRing.maximalIdeal R) _
  rw [variableChange_c₄, map_mul, map_pow, hc4, mul_one] at hc4G
  have hu : valuation K (IsDiscreteValuationRing.maximalIdeal R) ((G.u⁻¹ : Kˣ) : K) ≤ 1 := by
    by_contra hgt; push Not at hgt
    exact not_le_of_gt (one_lt_pow₀ hgt (by decide : 4 ≠ 0)) hc4G
  rw [variableChange_Δ, map_mul, map_pow]
  exact mul_le_of_le_one_left zero_le (pow_le_one₀ zero_le hu)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/91d475fe9d88d134c54fd78d76f3ce42d860af33/proofs/WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R2.H1.lean (via LTS Wiki)
lemma localPolynomial_change (R : Type*) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) [W.IsElliptic] (J : VariableChange K) :
    (J • W).localPolynomial R = W.localPolynomial R := by
  classical
  let U := W.minimal R
  let V := (J • W).minimal R
  let D := ((J • W).exists_isMinimal R).choose * J * (W.exists_isMinimal R).choose⁻¹
  have hD : D • U = V := by simp [D, U, V, minimal, mul_smul]
  have : U.IsElliptic := by unfold U minimal; infer_instance
  let v := valuation K (IsDiscreteValuationRing.maximalIdeal R)
  have hDi : D⁻¹ • V = U := by rw [← hD, inv_smul_smul]
  have : IsIntegral R (D • U) := hD ▸ inferInstance
  have : IsIntegral R (D⁻¹ • V) := hDi ▸ inferInstance
  have hΔD : v (D • U).Δ = v U.Δ :=
    le_antisymm (val_Δ_le_of_isMinimal R U D)
      (by simpa only [hDi, hD] using val_Δ_le_of_isMinimal R V D⁻¹)
  have hΔ : v V.Δ = v U.Δ := hD ▸ hΔD
  rw [variableChange_Δ, map_mul, map_pow] at hΔD
  have huV : v (D.u : K) = 1 := by
    have hp : v ((D.u⁻¹ : Kˣ) : K) ^ 12 = 1 :=
      mul_right_cancel₀ ((map_ne_zero v).mpr U.isUnit_Δ.ne_zero) (by simpa using hΔD)
    simpa [v, Units.val_inv_eq_inv_val] using
      (pow_eq_one_iff_of_nonneg zero_le (by decide : 12 ≠ 0)).mp hp
  let UI := U.integralModel R
  let VI := V.integralModel R
  have hw : D • UI.map (algebraMap R K) = VI.map (algebraMap R K) := by
    change D • (U.integralModel R).baseChange K = (V.integralModel R).baseChange K
    rwa [baseChange_integralModel_eq, baseChange_integralModel_eq]
  obtain ⟨C', -, hi⟩ := exists_integral_vc_of_unit_u R UI VI D hw huV
  have hred : V.reduction R = C'.map (residue R) • U.reduction R := by
    rw [reduction, reduction, map_variableChange, hi]
  have hc4 : v V.c₄ = v U.c₄ := by
    rw [← hD, variableChange_c₄, map_mul, map_pow]
    simp [v, Units.val_inv_eq_inv_val, huV]
  have hU : IsMinimal R U := inferInstance
  have hV : IsMinimal R V := inferInstance
  have hgood : V.HasGoodReduction R ↔ U.HasGoodReduction R := by
    simp [hasGoodReduction_iff, v, hΔ, hU, hV]
  have hmult : V.HasMultiplicativeReduction R ↔ U.HasMultiplicativeReduction R := by
    simp [hasMultiplicativeReduction_iff, v, hΔ, hc4, hU, hV]
  have hsplit : V.HasSplitMultiplicativeReduction R ↔ U.HasSplitMultiplicativeReduction R := by
    simp only [hasSplitMultiplicativeReduction_iff, hmult]
    refine exists_congr fun _ ↦ ?_
    have hmap (A : WeierstrassCurve R) :
        (C A.c₄ * X ^ 2 + C (A.a₁ * A.c₄) * X -
            C (54 * A.b₆ - 3 * A.b₂ * A.b₄ + A.a₂ * A.c₄)).map (residue R) =
          C (A.map (residue R)).c₄ * X ^ 2 + C ((A.map (residue R)).a₁ * (A.map (residue R)).c₄) * X -
            C (54 * (A.map (residue R)).b₆ - 3 * (A.map (residue R)).b₂ * (A.map (residue R)).b₄ +
              (A.map (residue R)).a₂ * (A.map (residue R)).c₄) := by
      simp [map_ofNat]
    change ((C VI.c₄ * X ^ 2 + C (VI.a₁ * VI.c₄) * X -
        C (54 * VI.b₆ - 3 * VI.b₂ * VI.b₄ + VI.a₂ * VI.c₄)).map (residue R)).Splits ↔
      ((C UI.c₄ * X ^ 2 + C (UI.a₁ * UI.c₄) * X -
        C (54 * UI.b₆ - 3 * UI.b₂ * UI.b₄ + UI.a₂ * UI.c₄)).map (residue R)).Splits
    rw [hmap, hmap]
    change (C (V.reduction R).c₄ * X ^ 2 + C ((V.reduction R).a₁ * (V.reduction R).c₄) * X -
        C (54 * (V.reduction R).b₆ - 3 * (V.reduction R).b₂ * (V.reduction R).b₄ +
          (V.reduction R).a₂ * (V.reduction R).c₄)).Splits ↔
      (C (U.reduction R).c₄ * X ^ 2 + C ((U.reduction R).a₁ * (U.reduction R).c₄) * X -
        C (54 * (U.reduction R).b₆ - 3 * (U.reduction R).b₂ * (U.reduction R).b₄ +
          (U.reduction R).a₂ * (U.reduction R).c₄)).Splits
    exact hred ▸ nodePoly_splits_iff (U.reduction R) (C'.map (residue R))
  unfold localPolynomial
  simp only [show (J • W).minimal R = V from rfl, show W.minimal R = U from rfl, hgood, hsplit, hmult]
  split_ifs with hg
  · have : (U.reduction R).IsElliptic := (hasGoodReduction_iff_isElliptic_reduction R).mp hg
    rw [hred, point_card_change]
  all_goals rfl
open scoped Classical in
lemma localPolynomial_eq_of_isMinimal (R : Type*) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (WR : WeierstrassCurve R) [(WR.map (algebraMap R K)).IsElliptic]
    [(WR.map (algebraMap R K)).IsMinimal R] :
    let v := valuation K (IsDiscreteValuationRing.maximalIdeal R)
    let q : ℤ := Nat.card (ResidueField R)
    let Wbar := WR.map (residue R)
    (WR.map (algebraMap R K)).localPolynomial R =
      if v (algebraMap R K WR.Δ) = 1 then
        1 - C (q + 1 - Nat.card Wbar.toAffine.Point) * X + C q * X ^ 2
      else if v (algebraMap R K WR.c₄) = 1 then
        if (C Wbar.c₄ * X ^ 2 + C (Wbar.a₁ * Wbar.c₄) * X -
            C (54 * Wbar.b₆ - 3 * Wbar.b₂ * Wbar.b₄ + Wbar.a₂ * Wbar.c₄)).Splits then
          1 - X
        else 1 + X
      else 1 := by
  intro v q Wbar
  let W := WR.map (algebraMap R K)
  let U := W.minimal R
  let D := (W.exists_isMinimal R).choose
  have hD : D • W = U := rfl
  have hDi : D⁻¹ • U = W := by rw [← hD, inv_smul_smul]
  have : IsIntegral R (D • W) := hD ▸ inferInstance
  have : IsIntegral R (D⁻¹ • U) := hDi ▸ inferInstance
  have hΔD : v (D • W).Δ = v W.Δ :=
    le_antisymm (val_Δ_le_of_isMinimal R W D)
      (by simpa only [hDi, hD] using val_Δ_le_of_isMinimal R U D⁻¹)
  have hΔU : v U.Δ = v (algebraMap R K WR.Δ) := by
    rw [← hD, hΔD]; simp [W]
  have huV : v (D.u : K) = 1 := by
    rw [variableChange_Δ, map_mul, map_pow] at hΔD
    have hp : v ((D.u⁻¹ : Kˣ) : K) ^ 12 = 1 :=
      mul_right_cancel₀ ((map_ne_zero v).mpr W.isUnit_Δ.ne_zero) (by simpa using hΔD)
    simpa [v, Units.val_inv_eq_inv_val] using
      (pow_eq_one_iff_of_nonneg zero_le (by decide : 12 ≠ 0)).mp hp
  have hc4U : v U.c₄ = v (algebraMap R K WR.c₄) := by
    rw [← hD, variableChange_c₄, map_mul, map_pow]
    simp [v, W, Units.val_inv_eq_inv_val, huV]
  let UI := U.integralModel R
  have hw : D • WR.map (algebraMap R K) = UI.map (algebraMap R K) := by
    change D • W = (U.integralModel R).baseChange K
    rwa [baseChange_integralModel_eq]
  obtain ⟨C', -, hi⟩ := exists_integral_vc_of_unit_u R WR UI D hw huV
  have hred : U.reduction R = C'.map (residue R) • Wbar := by
    rw [reduction, map_variableChange, hi]
  have hΔ_le : v (algebraMap R K WR.Δ) ≤ 1 := valuation_le_one _ _
  have hU_min : IsMinimal R U := inferInstance
  have hgood : U.HasGoodReduction R ↔ v (algebraMap R K WR.Δ) = 1 := by
    simp [hasGoodReduction_iff, hU_min, ← hΔU, v]
  have hmult : U.HasMultiplicativeReduction R ↔
      v (algebraMap R K WR.Δ) < 1 ∧ v (algebraMap R K WR.c₄) = 1 := by
    simp [hasMultiplicativeReduction_iff, hU_min, ← hΔU, ← hc4U, v]
  have hnode :
      ((C UI.c₄ * X ^ 2 + C (UI.a₁ * UI.c₄) * X -
          C (54 * UI.b₆ - 3 * UI.b₂ * UI.b₄ + UI.a₂ * UI.c₄)).map (residue R)).Splits ↔
        (C Wbar.c₄ * X ^ 2 + C (Wbar.a₁ * Wbar.c₄) * X -
          C (54 * Wbar.b₆ - 3 * Wbar.b₂ * Wbar.b₄ + Wbar.a₂ * Wbar.c₄)).Splits := by
    have hmap : (C UI.c₄ * X ^ 2 + C (UI.a₁ * UI.c₄) * X -
          C (54 * UI.b₆ - 3 * UI.b₂ * UI.b₄ + UI.a₂ * UI.c₄)).map (residue R) =
        C (U.reduction R).c₄ * X ^ 2 + C ((U.reduction R).a₁ * (U.reduction R).c₄) * X -
          C (54 * (U.reduction R).b₆ - 3 * (U.reduction R).b₂ * (U.reduction R).b₄ +
            (U.reduction R).a₂ * (U.reduction R).c₄) := by
      simp [reduction, UI, map_ofNat]
    rw [hmap, hred]
    exact nodePoly_splits_iff Wbar (C'.map (residue R))
  have hsplit : U.HasSplitMultiplicativeReduction R ↔
      (v (algebraMap R K WR.Δ) < 1 ∧ v (algebraMap R K WR.c₄) = 1) ∧
        (C Wbar.c₄ * X ^ 2 + C (Wbar.a₁ * Wbar.c₄) * X -
          C (54 * Wbar.b₆ - 3 * Wbar.b₂ * Wbar.b₄ + Wbar.a₂ * Wbar.c₄)).Splits := by
    rw [hasSplitMultiplicativeReduction_iff]
    exact ⟨fun ⟨hm, hsp⟩ => ⟨hmult.mp hm, hnode.mp hsp⟩,
      fun ⟨h1, h2⟩ => ⟨hmult.mpr h1, hnode.mpr h2⟩⟩
  change W.localPolynomial R = _
  unfold localPolynomial
  simp only [show W.minimal R = U from rfl, hgood, hsplit, hmult]
  by_cases h1 : v (algebraMap R K WR.Δ) = 1
  · rw [if_pos h1, if_pos h1]
    have hU_good : U.HasGoodReduction R := hgood.mpr h1
    have hU_ell : (U.reduction R).IsElliptic := (hasGoodReduction_iff_isElliptic_reduction R).mp hU_good
    have hWbar_ell : Wbar.IsElliptic := by
      rw [hred] at hU_ell
      have : (C'.map (residue R))⁻¹ • (C'.map (residue R) • Wbar) = Wbar := inv_smul_smul _ _
      rw [← this]; infer_instance
    rw [hred, point_card_change]
  · have hlt : v (algebraMap R K WR.Δ) < 1 := lt_of_le_of_ne hΔ_le h1
    simp only [h1, hlt, true_and, ite_false]
    by_cases hc : v (algebraMap R K WR.c₄) = 1
    · simp only [hc, true_and, ite_true]
    · simp [hc]
lemma card_point_ringEquiv {F₁ F₂ : Type*} [Field F₁] [Field F₂] (e : F₁ ≃+* F₂)
    (W : WeierstrassCurve F₁) [W.IsElliptic] :
    Nat.card (W.map e.toRingHom).toAffine.Point = Nat.card W.toAffine.Point := by
  have h1 : (W.map e.toRingHom).IsElliptic := by
    refine ⟨?_⟩; rw [WeierstrassCurve.map_Δ, ← W.coe_Δ']; exact W.Δ'.isUnit.map e.toRingHom
  let eqP : W.toAffine.Point ≃ (W.map e.toRingHom).toAffine.Point :=
    { toFun := fun
        | .zero => .zero
        | .some x y h => .some (e x) (e y)
            ((W.toAffine.map_nonsingular (f := e.toRingHom) e.injective x y).mpr h)
      invFun := fun
        | .zero => .zero
        | .some x y h => .some (e.symm x) (e.symm y)
            ((W.toAffine.map_nonsingular (f := e.toRingHom) e.injective (e.symm x) (e.symm y)).mp
              (by simpa using h))
      left_inv := by rintro (_ | ⟨x, y, h⟩) <;> first | rfl | simp
      right_inv := by rintro (_ | ⟨x, y, h⟩) <;> first | rfl | simp }
  exact (Nat.card_congr eqP).symm
lemma localPolynomial_ringEquiv
    {R₁ K₁ R₂ K₂ : Type*} [CommRing R₁] [IsDomain R₁] [IsDiscreteValuationRing R₁]
    [Field K₁] [Algebra R₁ K₁] [IsFractionRing R₁ K₁]
    [CommRing R₂] [IsDomain R₂] [IsDiscreteValuationRing R₂]
    [Field K₂] [Algebra R₂ K₂] [IsFractionRing R₂ K₂]
    (eR : R₁ ≃+* R₂) (eK : K₁ ≃+* K₂)
    (hcomm : ∀ r : R₁, algebraMap R₂ K₂ (eR r) = eK (algebraMap R₁ K₁ r))
    (hval : ∀ x : K₁, valuation K₂ (IsDiscreteValuationRing.maximalIdeal R₂) (eK x) =
      valuation K₁ (IsDiscreteValuationRing.maximalIdeal R₁) x)
    (W : WeierstrassCurve K₁) [W.IsElliptic] :
    (W.map eK.toRingHom).localPolynomial R₂ = W.localPolynomial R₁ := by
  classical
  let U := W.minimal R₁
  let UI := U.integralModel R₁
  let C₁ := (W.exists_isMinimal R₁).choose
  have hU_eq : C₁ • W = UI.map (algebraMap R₁ K₁) := by
    change U = _; exact (baseChange_integralModel_eq R₁ U).symm
  have hW_eq : (C₁.map eK.toRingHom) • (W.map eK.toRingHom) =
      (UI.map eR.toRingHom).map (algebraMap R₂ K₂) := by
    rw [map_variableChange, hU_eq, WeierstrassCurve.map_map, WeierstrassCurve.map_map]
    congr 1; ext r; exact (hcomm r).symm
  have hUI_ell : (UI.map (algebraMap R₁ K₁)).IsElliptic := by
    rw [← hU_eq]; infer_instance
  have hUI2_ell : ((UI.map eR.toRingHom).map (algebraMap R₂ K₂)).IsElliptic := by
    rw [← hW_eq]; have : (W.map eK.toRingHom).IsElliptic := by
      refine ⟨?_⟩; rw [WeierstrassCurve.map_Δ, ← W.coe_Δ']; exact W.Δ'.isUnit.map eK.toRingHom
    infer_instance
  have hUI_min : (UI.map (algebraMap R₁ K₁)).IsMinimal R₁ := by
    rw [← hU_eq]; exact inferInstanceAs (IsMinimal R₁ (W.minimal R₁))
  have hUI2_int : IsIntegral R₂ ((UI.map eR.toRingHom).map (algebraMap R₂ K₂)) :=
    ⟨⟨UI.map eR.toRingHom, rfl⟩⟩
  have hUI2_min : ((UI.map eR.toRingHom).map (algebraMap R₂ K₂)).IsMinimal R₂ := by
    refine isMinimal_of_val_Δ_ge R₂ _ fun G hG => ?_
    obtain ⟨V₂, hV₂⟩ := hG.integral
    have hV₁ : (G.map eK.symm.toRingHom) • (UI.map (algebraMap R₁ K₁)) =
        (V₂.map eR.symm.toRingHom).map (algebraMap R₁ K₁) := by
      apply WeierstrassCurve.map_injective (f := eK.toRingHom) eK.injective
      change ((G.map eK.symm.toRingHom) • (UI.map (algebraMap R₁ K₁))).map eK.toRingHom =
        ((V₂.map eR.symm.toRingHom).map (algebraMap R₁ K₁)).map eK.toRingHom
      rw [← map_variableChange,
        show (G.map eK.symm.toRingHom).map eK.toRingHom = G by
          ext <;> simp [VariableChange.map]]
      have h1 : (UI.map (algebraMap R₁ K₁)).map eK.toRingHom =
          (UI.map eR.toRingHom).map (algebraMap R₂ K₂) := by
        rw [WeierstrassCurve.map_map, WeierstrassCurve.map_map]; congr 1; ext r; exact (hcomm r).symm
      have h2 : ((V₂.map eR.symm.toRingHom).map (algebraMap R₁ K₁)).map eK.toRingHom =
          V₂.map (algebraMap R₂ K₂) := by
        rw [WeierstrassCurve.map_map, WeierstrassCurve.map_map]; congr 1; ext r
        simpa using (hcomm (eR.symm r)).symm
      rw [h1, h2]; exact hV₂
    have hG1_int : IsIntegral R₁ ((G.map eK.symm.toRingHom) • (UI.map (algebraMap R₁ K₁))) :=
      ⟨⟨V₂.map eR.symm.toRingHom, hV₁⟩⟩
    have hle := val_Δ_le_of_isMinimal R₁ (UI.map (algebraMap R₁ K₁)) (G.map eK.symm.toRingHom)
    have hlhs : valuation K₂ (IsDiscreteValuationRing.maximalIdeal R₂)
        (G • (UI.map eR.toRingHom).map (algebraMap R₂ K₂)).Δ =
        valuation K₁ (IsDiscreteValuationRing.maximalIdeal R₁)
          ((G.map eK.symm.toRingHom) • (UI.map (algebraMap R₁ K₁))).Δ := by
      rw [← hval]
      congr 1
      have hmap : ((G.map eK.symm.toRingHom) • (UI.map (algebraMap R₁ K₁))).map eK.toRingHom =
          G • (UI.map eR.toRingHom).map (algebraMap R₂ K₂) := by
        rw [← map_variableChange,
          show (G.map eK.symm.toRingHom).map eK.toRingHom = G by ext <;> simp [VariableChange.map],
          WeierstrassCurve.map_map, WeierstrassCurve.map_map]
        congr 2; ext r; exact (hcomm r).symm
      rw [← hmap, WeierstrassCurve.map_Δ]; rfl
    have hrhs : valuation K₂ (IsDiscreteValuationRing.maximalIdeal R₂)
        ((UI.map eR.toRingHom).map (algebraMap R₂ K₂)).Δ =
        valuation K₁ (IsDiscreteValuationRing.maximalIdeal R₁) (UI.map (algebraMap R₁ K₁)).Δ := by
      rw [← hval]
      congr 1
      rw [WeierstrassCurve.map_Δ, WeierstrassCurve.map_Δ, WeierstrassCurve.map_Δ, ← hcomm]; rfl
    rw [hlhs, hrhs]; exact hle
  have hlp1 : W.localPolynomial R₁ = (UI.map (algebraMap R₁ K₁)).localPolynomial R₁ := by
    rw [← hU_eq, localPolynomial_change]
  have hlp2 : (W.map eK.toRingHom).localPolynomial R₂ =
      ((UI.map eR.toRingHom).map (algebraMap R₂ K₂)).localPolynomial R₂ := by
    have : (W.map eK.toRingHom).IsElliptic := by
      refine ⟨?_⟩; rw [WeierstrassCurve.map_Δ, ← W.coe_Δ']; exact W.Δ'.isUnit.map eK.toRingHom
    rw [← hW_eq, localPolynomial_change]
  rw [hlp1, hlp2, localPolynomial_eq_of_isMinimal R₁ UI,
    localPolynomial_eq_of_isMinimal R₂ (UI.map eR.toRingHom)]
  have hmax : (IsLocalRing.maximalIdeal R₂).comap eR.toRingHom = IsLocalRing.maximalIdeal R₁ := by
    ext x; simp only [Ideal.mem_comap, mem_maximalIdeal, mem_nonunits_iff]
    exact not_iff_not.mpr ⟨fun hu => by simpa using hu.map eR.symm.toRingHom, fun hu => hu.map eR.toRingHom⟩
  let eRes : ResidueField R₁ ≃+* ResidueField R₂ :=
    RingEquiv.ofBijective
      (Ideal.quotientMap (IsLocalRing.maximalIdeal R₂) eR.toRingHom (le_of_eq hmax.symm))
      ⟨Ideal.quotientMap_injective' (le_of_eq hmax), fun y => by
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
        exact ⟨Ideal.Quotient.mk _ (eR.symm x), by
          change Ideal.Quotient.mk _ (eR (eR.symm x)) = Ideal.Quotient.mk _ x; simp⟩⟩
  have hRes_comm (r : R₁) : residue R₂ (eR r) = eRes (residue R₁ r) := rfl
  have hcard_res : Nat.card (ResidueField R₂) = Nat.card (ResidueField R₁) :=
    (Nat.card_congr eRes.toEquiv).symm
  have hWbar : (UI.map eR.toRingHom).map (residue R₂) =
      (UI.map (residue R₁)).map eRes.toRingHom := by
    rw [WeierstrassCurve.map_map, WeierstrassCurve.map_map]; congr 1
  have hΔ_val : valuation K₂ (IsDiscreteValuationRing.maximalIdeal R₂)
        (algebraMap R₂ K₂ (UI.map eR.toRingHom).Δ) =
      valuation K₁ (IsDiscreteValuationRing.maximalIdeal R₁) (algebraMap R₁ K₁ UI.Δ) := by
    rw [WeierstrassCurve.map_Δ]
    change valuation K₂ (IsDiscreteValuationRing.maximalIdeal R₂) (algebraMap R₂ K₂ (eR UI.Δ)) = _
    rw [hcomm, hval]
  have hc4_val : valuation K₂ (IsDiscreteValuationRing.maximalIdeal R₂)
        (algebraMap R₂ K₂ (UI.map eR.toRingHom).c₄) =
      valuation K₁ (IsDiscreteValuationRing.maximalIdeal R₁) (algebraMap R₁ K₁ UI.c₄) := by
    rw [WeierstrassCurve.map_c₄]
    change valuation K₂ (IsDiscreteValuationRing.maximalIdeal R₂) (algebraMap R₂ K₂ (eR UI.c₄)) = _
    rw [hcomm, hval]
  rw [hΔ_val, hc4_val, hcard_res]
  by_cases h1 : valuation K₁ (IsDiscreteValuationRing.maximalIdeal R₁) (algebraMap R₁ K₁ UI.Δ) = 1
  · rw [if_pos h1, if_pos h1]
    have h1' : (UI.map (residue R₁)).IsElliptic := by
      refine ⟨isUnit_iff_ne_zero.mpr ?_⟩
      rw [WeierstrassCurve.map_Δ, ne_eq, residue_eq_zero_iff]
      intro hmem
      have hlt := (valuation_lt_one_iff_mem (K := K₁) (IsDiscreteValuationRing.maximalIdeal R₁) UI.Δ).mpr hmem
      exact hlt.ne h1
    rw [hWbar, card_point_ringEquiv eRes]
  · rw [if_neg h1, if_neg h1]
    by_cases hc4 : valuation K₁ (IsDiscreteValuationRing.maximalIdeal R₁) (algebraMap R₁ K₁ UI.c₄) = 1
    · rw [if_pos hc4, if_pos hc4]
      have hsp :
          (C ((UI.map eR.toRingHom).map (residue R₂)).c₄ * X ^ 2 +
            C (((UI.map eR.toRingHom).map (residue R₂)).a₁ * ((UI.map eR.toRingHom).map (residue R₂)).c₄) * X -
            C (54 * ((UI.map eR.toRingHom).map (residue R₂)).b₆ -
              3 * ((UI.map eR.toRingHom).map (residue R₂)).b₂ * ((UI.map eR.toRingHom).map (residue R₂)).b₄ +
              ((UI.map eR.toRingHom).map (residue R₂)).a₂ * ((UI.map eR.toRingHom).map (residue R₂)).c₄)).Splits ↔
          (C (UI.map (residue R₁)).c₄ * X ^ 2 +
            C ((UI.map (residue R₁)).a₁ * (UI.map (residue R₁)).c₄) * X -
            C (54 * (UI.map (residue R₁)).b₆ -
              3 * (UI.map (residue R₁)).b₂ * (UI.map (residue R₁)).b₄ +
              (UI.map (residue R₁)).a₂ * (UI.map (residue R₁)).c₄)).Splits := by
        rw [hWbar]
        set p := C (UI.map (residue R₁)).c₄ * X ^ 2 +
            C ((UI.map (residue R₁)).a₁ * (UI.map (residue R₁)).c₄) * X -
            C (54 * (UI.map (residue R₁)).b₆ -
              3 * (UI.map (residue R₁)).b₂ * (UI.map (residue R₁)).b₄ +
              (UI.map (residue R₁)).a₂ * (UI.map (residue R₁)).c₄)
        have hpmap : p.map eRes.toRingHom =
            C ((UI.map (residue R₁)).map eRes.toRingHom).c₄ * X ^ 2 +
            C (((UI.map (residue R₁)).map eRes.toRingHom).a₁ * ((UI.map (residue R₁)).map eRes.toRingHom).c₄) * X -
            C (54 * ((UI.map (residue R₁)).map eRes.toRingHom).b₆ -
              3 * ((UI.map (residue R₁)).map eRes.toRingHom).b₂ * ((UI.map (residue R₁)).map eRes.toRingHom).b₄ +
              ((UI.map (residue R₁)).map eRes.toRingHom).a₂ * ((UI.map (residue R₁)).map eRes.toRingHom).c₄) := by
          simp [p, map_ofNat]
        rw [← hpmap]
        exact ⟨fun h => by
          have := h.map eRes.symm.toRingHom
          rwa [Polynomial.map_map, show eRes.symm.toRingHom.comp eRes.toRingHom = RingHom.id _ by ext x; simp,
            Polynomial.map_id] at this,
          fun h => h.map eRes.toRingHom⟩
      rw [if_congr hsp rfl rfl]
    · rw [if_neg hc4, if_neg hc4]
end LocalToolkit
section Twist
variable {K : Type*} [Field K]
noncomputable def twist (d : K) (E : WeierstrassCurve K) : WeierstrassCurve K :=
  ⟨0, d * E.b₂ / 4, 0, d ^ 2 * E.b₄ / 2, d ^ 3 * E.b₆ / 4⟩
lemma twist_map {L : Type*} [Field L] (f : K →+* L) (d : K) (E : WeierstrassCurve K) :
    (twist d E).map f = twist (f d) (E.map f) := by
  ext <;> simp [twist, WeierstrassCurve.map, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, map_ofNat]
lemma twist_Δ (h2 : (2 : K) ≠ 0) (d : K) (E : WeierstrassCurve K) :
    (twist d E).Δ = d ^ 6 * E.Δ := by
  have h4 : (4 : K) ≠ 0 := by
    rw [show (4 : K) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2
  unfold twist WeierstrassCurve.Δ WeierstrassCurve.b₂ WeierstrassCurve.b₄
    WeierstrassCurve.b₆ WeierstrassCurve.b₈
  field_simp [h2, h4]; ring
lemma twist_c₄ (h2 : (2 : K) ≠ 0) (d : K) (E : WeierstrassCurve K) :
    (twist d E).c₄ = d ^ 2 * E.c₄ := by
  have h4 : (4 : K) ≠ 0 := by
    rw [show (4 : K) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2
  unfold twist WeierstrassCurve.c₄ WeierstrassCurve.b₂ WeierstrassCurve.b₄
  field_simp [h2, h4]; ring
lemma twist_c₆ (h2 : (2 : K) ≠ 0) (d : K) (E : WeierstrassCurve K) :
    (twist d E).c₆ = d ^ 3 * E.c₆ := by
  have h4 : (4 : K) ≠ 0 := by
    rw [show (4 : K) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2
  unfold twist WeierstrassCurve.c₆ WeierstrassCurve.b₂ WeierstrassCurve.b₄ WeierstrassCurve.b₆
  field_simp [h2, h4]; ring
lemma twist_isElliptic (h2 : (2 : K) ≠ 0) {d : K} (hd : d ≠ 0)
    (E : WeierstrassCurve K) [E.IsElliptic] : (twist d E).IsElliptic := by
  refine ⟨isUnit_iff_ne_zero.mpr ?_⟩
  rw [twist_Δ h2]
  exact mul_ne_zero (pow_ne_zero 6 hd) (E.coe_Δ' ▸ E.Δ'.ne_zero)
lemma twist_scale_sq {c d : K} (hc : c ≠ 0) (E : WeierstrassCurve K) :
    (⟨Units.mk0 c⁻¹ (inv_ne_zero hc), 0, 0, 0⟩ : VariableChange K) • twist d E =
      twist (c ^ 2 * d) E := by
  ext <;> simp [twist, variableChange_def, Units.val_inv_eq_inv_val] <;> ring
lemma short_variableChange (h2 : (2 : K) ≠ 0) (E : WeierstrassCurve K) :
    (⟨1, 0, -E.a₁ / 2, -E.a₃ / 2⟩ : VariableChange K) • E = twist 1 E := by
  have h4 : (4 : K) ≠ 0 := by
    rw [show (4 : K) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2
  ext <;> simp [twist, variableChange_def, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆] <;> field_simp [h2, h4] <;> ring
lemma twist_isomorphic_of_sq (h2 : (2 : K) ≠ 0) {r d : K} (hr : r ^ 2 = d) (hr0 : r ≠ 0)
    (E : WeierstrassCurve K) :
    ((⟨Units.mk0 r⁻¹ (inv_ne_zero hr0), 0, 0, 0⟩ : VariableChange K) *
      ⟨1, 0, -E.a₁ / 2, -E.a₃ / 2⟩) • E = twist d E := by
  rw [mul_smul, short_variableChange h2, twist_scale_sq hr0, hr, mul_one]
lemma twist_variableChange (h2 : (2 : K) ≠ 0) (d : K) (E : WeierstrassCurve K)
    (J : VariableChange K) :
    ∃ C : VariableChange K, C • twist d E = twist d (J • E) := by
  let C₁ (W : WeierstrassCurve K) : VariableChange K := ⟨1, 0, -W.a₁ / 2, -W.a₃ / 2⟩
  let D : VariableChange K := C₁ (J • E) * J * (C₁ E)⁻¹
  have hD : D • twist 1 E = twist 1 (J • E) := by
    have hC1 (W : WeierstrassCurve K) : C₁ W • W = twist 1 W := short_variableChange h2 W
    rw [← hC1 E]
    dsimp only [D]
    rw [mul_smul, mul_smul, inv_smul_smul, hC1 (J • E)]
  have hDs : D.s = 0 := by
    have h1 := congrArg WeierstrassCurve.a₁ hD
    simp only [variableChange_a₁, twist, zero_add, Units.val_inv_eq_inv_val] at h1
    have h2s : 2 * D.s = 0 := by
      have := congrArg (· * (D.u : K)) h1
      simp only [zero_mul] at this
      rw [inv_mul_eq_div, div_mul_cancel₀ _ D.u.ne_zero] at this
      linear_combination this
    exact (mul_eq_zero.mp h2s).resolve_left h2
  have hDt : D.t = 0 := by
    have h3 := congrArg WeierstrassCurve.a₃ hD
    simp only [variableChange_a₃, twist, mul_zero, zero_add, Units.val_inv_eq_inv_val] at h3
    have h2t : 2 * D.t = 0 := by
      have := congrArg (· * (D.u : K) ^ 3) h3
      simp only [zero_mul] at this
      rw [inv_pow, inv_mul_eq_div, div_mul_cancel₀ _ (pow_ne_zero 3 D.u.ne_zero)] at this
      linear_combination this
    exact (mul_eq_zero.mp h2t).resolve_left h2
  refine ⟨⟨D.u, d * D.r, 0, 0⟩, ?_⟩
  have h2_eq := congrArg WeierstrassCurve.a₂ hD
  have h4_eq := congrArg WeierstrassCurve.a₄ hD
  have h6_eq := congrArg WeierstrassCurve.a₆ hD
  simp only [variableChange_a₂, variableChange_a₄, variableChange_a₆, twist, hDs, hDt,
    one_mul, one_pow, mul_zero, sub_zero, add_zero, zero_pow (by decide : 2 ≠ 0),
    Units.val_inv_eq_inv_val] at h2_eq h4_eq h6_eq
  ext
  · simp [variableChange_a₁, twist]
  · simp only [variableChange_a₂, twist, zero_mul, sub_zero, zero_pow (by decide : 2 ≠ 0),
      Units.val_inv_eq_inv_val]
    linear_combination d * h2_eq
  · simp [variableChange_a₃, twist]
  · simp only [variableChange_a₄, twist, mul_zero, sub_zero, add_zero,
      Units.val_inv_eq_inv_val]
    linear_combination d ^ 2 * h4_eq
  · simp only [variableChange_a₆, twist, mul_zero, sub_zero,
      zero_pow (by decide : 2 ≠ 0), Units.val_inv_eq_inv_val]
    linear_combination d ^ 3 * h6_eq
lemma localPolynomial_twist_change (R : Type*) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (h2 : (2 : K) ≠ 0) {d : K} (hd : d ≠ 0) (E : WeierstrassCurve K) [E.IsElliptic]
    (J : VariableChange K) :
    (twist d (J • E)).localPolynomial R = (twist d E).localPolynomial R := by
  have : (twist d E).IsElliptic := twist_isElliptic h2 hd E
  obtain ⟨C, hC⟩ := twist_variableChange h2 d E J
  rw [← hC, localPolynomial_change]
lemma localPolynomial_twist_scale_sq (R : Type*) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (h2 : (2 : K) ≠ 0) {c d : K} (hc : c ≠ 0) (hd : d ≠ 0) (E : WeierstrassCurve K)
    [E.IsElliptic] :
    (twist (c ^ 2 * d) E).localPolynomial R = (twist d E).localPolynomial R := by
  have : (twist d E).IsElliptic := twist_isElliptic h2 hd E
  rw [← twist_scale_sq hc E, localPolynomial_change]
lemma localPolynomial_twist_of_isSquare (R : Type*) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (h2 : (2 : K) ≠ 0) {d : K} (hd : d ≠ 0) (hsq : IsSquare d)
    (E : WeierstrassCurve K) [E.IsElliptic] :
    (twist d E).localPolynomial R = E.localPolynomial R := by
  obtain ⟨r, hr⟩ := hsq
  have hr0 : r ≠ 0 := fun h0 => hd (by rw [hr, h0, mul_zero])
  rw [← twist_isomorphic_of_sq h2 (by rw [sq, ← hr]) hr0 E, localPolynomial_change]
end Twist
section GaloisDescent
structure LocalQuadExt (R K S L : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    [CommRing S] [IsDomain S] [IsDiscreteValuationRing S]
    [Field L] [Algebra S L] [IsFractionRing S L]
    [Algebra R S] [Algebra K L] [Algebra R L] [IsScalarTower R K L] [IsScalarTower R S L] (e : ℕ) where
  he : e = 1 ∨ e = 2
  h2K : (2 : K) ≠ 0
  hv : ∀ x : K, valuation L (IsDiscreteValuationRing.maximalIdeal S) (algebraMap K L x) =
      (valuation K (IsDiscreteValuationRing.maximalIdeal R) x) ^ e
  d : K
  hd : d ≠ 0
  r : L
  hr : r ^ 2 = algebraMap K L d
  span : ∀ z : L, ∃ a b : K, z = algebraMap K L a + algebraMap K L b * r
  σ : L ≃ₐ[K] L
  hσ_r : σ r = -r
  hσ_val : ∀ z : L, valuation L (IsDiscreteValuationRing.maximalIdeal S) (σ z) =
      valuation L (IsDiscreteValuationRing.maximalIdeal S) z
namespace LocalQuadExt
variable {R K S L : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Field K] [Algebra R K] [IsFractionRing R K]
  [CommRing S] [IsDomain S] [IsDiscreteValuationRing S]
  [Field L] [Algebra S L] [IsFractionRing S L]
  [Algebra R S] [Algebra K L] [Algebra R L] [IsScalarTower R K L] [IsScalarTower R S L] {e : ℕ}
lemma e_pos (lq : LocalQuadExt R K S L e) : 0 < e := by rcases lq.he with rfl | rfl <;> omega
lemma h2L (lq : LocalQuadExt R K S L e) : (2 : L) ≠ 0 := by
  rw [← map_ofNat (algebraMap K L) 2]
  exact (map_ne_zero_iff _ (algebraMap K L).injective).mpr lq.h2K
lemma σ_invol (lq : LocalQuadExt R K S L e) (z : L) : lq.σ (lq.σ z) = z := by
  obtain ⟨a, b, rfl⟩ := lq.span z
  simp only [map_add, map_mul, AlgEquiv.commutes, lq.hσ_r, mul_neg, map_neg, neg_neg]
lemma σ_fixed_iff (lq : LocalQuadExt R K S L e) (z : L) :
    lq.σ z = z ↔ ∃ a : K, z = algebraMap K L a := by
  constructor
  · intro h
    obtain ⟨a, b, rfl⟩ := lq.span z
    simp only [map_add, map_mul, AlgEquiv.commutes, lq.hσ_r, mul_neg] at h
    have h2br : (2 : L) * (algebraMap K L b * lq.r) = 0 := by linear_combination -h
    have hbr : algebraMap K L b * lq.r = 0 := (mul_eq_zero.mp h2br).resolve_left lq.h2L
    exact ⟨a, by rw [hbr, add_zero]⟩
  · rintro ⟨a, rfl⟩; exact lq.σ.commutes a
lemma val_le_one_iff_K (lq : LocalQuadExt R K S L e) (x : K) :
    valuation L (IsDiscreteValuationRing.maximalIdeal S) (algebraMap K L x) ≤ 1 ↔
      valuation K (IsDiscreteValuationRing.maximalIdeal R) x ≤ 1 := by
  rw [lq.hv]
  have he0 : e ≠ 0 := lq.e_pos.ne'
  constructor
  · intro h; by_contra hgt; push Not at hgt
    exact not_le_of_gt (one_lt_pow₀ hgt he0) h
  · intro h; exact pow_le_one₀ zero_le h
lemma val_eq_one_iff_K (lq : LocalQuadExt R K S L e) (x : K) :
    valuation L (IsDiscreteValuationRing.maximalIdeal S) (algebraMap K L x) = 1 ↔
      valuation K (IsDiscreteValuationRing.maximalIdeal R) x = 1 := by
  rw [lq.hv]
  exact pow_eq_one_iff_of_nonneg zero_le lq.e_pos.ne'
lemma val_lt_one_iff_K (lq : LocalQuadExt R K S L e) (x : K) :
    valuation L (IsDiscreteValuationRing.maximalIdeal S) (algebraMap K L x) < 1 ↔
      valuation K (IsDiscreteValuationRing.maximalIdeal R) x < 1 := by
  rw [lt_iff_le_and_ne, lt_iff_le_and_ne, ne_eq, ne_eq, lq.val_le_one_iff_K, lq.val_eq_one_iff_K]
lemma algebraMap_RS_injective (_lq : LocalQuadExt R K S L e) :
    Function.Injective (algebraMap R S) := by
  intro x y h
  apply IsFractionRing.injective R K
  apply (algebraMap K L).injective
  rw [← IsScalarTower.algebraMap_apply R K L, ← IsScalarTower.algebraMap_apply R K L,
    IsScalarTower.algebraMap_apply R S L, IsScalarTower.algebraMap_apply R S L, h]
lemma isLocalHom_RS (lq : LocalQuadExt R K S L e) : IsLocalHom (algebraMap R S) := by
  constructor
  intro r hr
  rw [← notMem_maximalIdeal] at hr ⊢
  have h1 : valuation L (IsDiscreteValuationRing.maximalIdeal S) (algebraMap S L (algebraMap R S r)) = 1 :=
    (valuation_eq_one_iff_notMem _).mpr hr
  rw [← IsScalarTower.algebraMap_apply R S L, IsScalarTower.algebraMap_apply R K L,
    lq.val_eq_one_iff_K] at h1
  exact (valuation_eq_one_iff_notMem _).mp h1
noncomputable def σS (lq : LocalQuadExt R K S L e) : S ≃ₐ[R] S := by
  have hlift (x : S) : ∃ y : S, algebraMap S L y = lq.σ (algebraMap S L x) :=
    IsDiscreteValuationRing.exists_lift_of_le_one (by rw [lq.hσ_val]; exact valuation_le_one _ x)
  let f : S → S := fun x => (hlift x).choose
  have hf (x : S) : algebraMap S L (f x) = lq.σ (algebraMap S L x) := (hlift x).choose_spec
  have hinj := IsFractionRing.injective S L
  refine AlgEquiv.ofBijective
    { toFun := f
      map_one' := hinj (by simp [hf])
      map_mul' := fun x y => hinj (by simp [hf])
      map_zero' := hinj (by simp [hf])
      map_add' := fun x y => hinj (by simp [hf])
      commutes' := fun r => hinj (by
        rw [hf, ← IsScalarTower.algebraMap_apply R S L, IsScalarTower.algebraMap_apply R K L,
          lq.σ.commutes]) }
    ⟨fun x y h => hinj (lq.σ.injective (by
        change f x = f y at h
        rw [← hf, ← hf, h])),
     fun y => ⟨f y, hinj (by
        change algebraMap S L (f (f y)) = algebraMap S L y
        rw [hf, hf, lq.σ_invol])⟩⟩
lemma algebraMap_σS (lq : LocalQuadExt R K S L e) (x : S) :
    algebraMap S L (lq.σS x) = lq.σ (algebraMap S L x) :=
  (IsDiscreteValuationRing.exists_lift_of_le_one
    (by rw [lq.hσ_val]; exact valuation_le_one _ x)).choose_spec
lemma σS_invol (lq : LocalQuadExt R K S L e) (x : S) : lq.σS (lq.σS x) = x :=
  IsFractionRing.injective S L (by rw [lq.algebraMap_σS, lq.algebraMap_σS, lq.σ_invol])
lemma σS_fixed_iff (lq : LocalQuadExt R K S L e) (x : S) :
    lq.σS x = x ↔ ∃ r : R, x = algebraMap R S r := by
  constructor
  · intro h
    have hL : lq.σ (algebraMap S L x) = algebraMap S L x := by rw [← lq.algebraMap_σS, h]
    obtain ⟨a, ha⟩ := (lq.σ_fixed_iff (algebraMap S L x)).mp hL
    have ha_le : valuation K (IsDiscreteValuationRing.maximalIdeal R) a ≤ 1 := by
      rw [← lq.val_le_one_iff_K, ← ha]; exact valuation_le_one _ x
    obtain ⟨r, hr⟩ := IsDiscreteValuationRing.exists_lift_of_le_one ha_le
    refine ⟨r, IsFractionRing.injective S L ?_⟩
    rw [ha, ← hr, ← IsScalarTower.algebraMap_apply R K L, IsScalarTower.algebraMap_apply R S L]
  · rintro ⟨r, rfl⟩; exact lq.σS.commutes r
noncomputable def σRes (lq : LocalQuadExt R K S L e) : ResidueField S ≃+* ResidueField S := by
  have hmax : (IsLocalRing.maximalIdeal S).comap lq.σS.toRingHom = IsLocalRing.maximalIdeal S := by
    ext x; simp only [Ideal.mem_comap, mem_maximalIdeal, mem_nonunits_iff]
    exact not_iff_not.mpr ⟨fun hu => by simpa [lq.σS_invol] using hu.map lq.σS.toRingHom,
      fun hu => hu.map lq.σS.toRingHom⟩
  exact RingEquiv.ofBijective
    (Ideal.quotientMap (IsLocalRing.maximalIdeal S) lq.σS.toRingHom (le_of_eq hmax.symm))
    ⟨Ideal.quotientMap_injective' (le_of_eq hmax),
     fun y => by
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
      exact ⟨Ideal.Quotient.mk _ (lq.σS x), by
        change Ideal.Quotient.mk _ (lq.σS (lq.σS x)) = Ideal.Quotient.mk _ x; rw [lq.σS_invol]⟩⟩
lemma σRes_residue (lq : LocalQuadExt R K S L e) (x : S) :
    lq.σRes (residue S x) = residue S (lq.σS x) := rfl
lemma σRes_invol (lq : LocalQuadExt R K S L e) (x : ResidueField S) :
    lq.σRes (lq.σRes x) = x := by
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective x
  change lq.σRes (lq.σRes (residue S s)) = residue S s
  rw [lq.σRes_residue, lq.σRes_residue, lq.σS_invol]
private lemma vc_map_one {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) :
    (1 : VariableChange A).map f = 1 := by
  ext <;> simp [VariableChange.map, VariableChange.one_def]
private lemma vc_map_mul {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B)
    (C D : VariableChange A) : (C * D).map f = C.map f * D.map f := by
  ext <;> simp [VariableChange.map, VariableChange.mul_def]
private lemma vc_map_inv {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B)
    (C : VariableChange A) : C⁻¹.map f = (C.map f)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← vc_map_mul, inv_mul_cancel, vc_map_one]
lemma galois_descent_variableChange (lq : LocalQuadExt R K S L e) (W : WeierstrassCurve K)
    (W_S : WeierstrassCurve S) (C : VariableChange L)
    (hC : C • (W.map (algebraMap K L)) = W_S.map (algebraMap S L))
    (φS : VariableChange S) (hφS : φS.map (algebraMap S L) = C * (C.map lq.σ.toRingHom)⁻¹)
    (v : Sˣ) (hv : φS.u = v⁻¹ * Units.map lq.σS.toMonoidHom v)
    (θ : S) (hθ : θ + lq.σS θ = 1) :
    ∃ (B : VariableChange S) (C₀ : VariableChange K) (W₀ : WeierstrassCurve R),
      C₀ • W = W₀.map (algebraMap R K) ∧ W₀.map (algebraMap R S) = B • W_S := by
  have hinj := IsFractionRing.injective S L
  have hσS_coe (x : S) : lq.σS.toRingHom x = lq.σS x := rfl
  have hσ_map (D : VariableChange S) :
      (D.map lq.σS.toRingHom).map (algebraMap S L) = (D.map (algebraMap S L)).map lq.σ.toRingHom := by
    ext <;> simp [VariableChange.map, lq.algebraMap_σS]
  have hcocycle : φS * φS.map lq.σS.toRingHom = 1 := by
    have hL : (φS * φS.map lq.σS.toRingHom).map (algebraMap S L) = (1 : VariableChange L) := by
      rw [vc_map_mul, hφS, hσ_map, hφS, vc_map_mul, vc_map_inv,
        show (C.map lq.σ.toRingHom).map lq.σ.toRingHom = C by
          ext <;> simp [VariableChange.map, lq.σ_invol]]
      group
    ext
    · apply hinj
      simpa [VariableChange.map, VariableChange.one_def] using
        congrArg (fun D : VariableChange L => (D.u : L)) hL
    · apply hinj
      simpa [VariableChange.map, VariableChange.one_def] using congrArg VariableChange.r hL
    · apply hinj
      simpa [VariableChange.map, VariableChange.one_def] using congrArg VariableChange.s hL
    · apply hinj
      simpa [VariableChange.map, VariableChange.one_def] using congrArg VariableChange.t hL
  let B₁ : VariableChange S := ⟨v, 0, 0, 0⟩
  let φ₁ : VariableChange S := B₁ * φS * (B₁.map lq.σS.toRingHom)⁻¹
  have hφ₁_coc : φ₁ * φ₁.map lq.σS.toRingHom = 1 := by
    have hB₁_inv : (B₁.map lq.σS.toRingHom).map lq.σS.toRingHom = B₁ := by
      ext <;> simp [VariableChange.map, lq.σS_invol]
    calc φ₁ * φ₁.map lq.σS.toRingHom
        = B₁ * φS * (B₁.map lq.σS.toRingHom)⁻¹ *
            ((B₁.map lq.σS.toRingHom) * (φS.map lq.σS.toRingHom) * B₁⁻¹) := by
          simp only [φ₁, vc_map_mul, vc_map_inv, hB₁_inv]
      _ = B₁ * (φS * φS.map lq.σS.toRingHom) * B₁⁻¹ := by group
      _ = 1 := by rw [hcocycle, mul_one, mul_inv_cancel]
  have hφ₁_u : φ₁.u = 1 := by
    change B₁.u * φS.u * (Units.map lq.σS.toMonoidHom B₁.u)⁻¹ = 1
    dsimp only [B₁]; rw [hv]; group
  have hφ₁_s : lq.σS φ₁.s = -φ₁.s := by
    have h := congrArg VariableChange.s hφ₁_coc
    simp only [VariableChange.mul_def, VariableChange.one_def, VariableChange.map,
      hφ₁_u, Units.val_one, one_mul, map_one, hσS_coe] at h
    linear_combination h
  let B₂ : VariableChange S := ⟨1, 0, -θ * φ₁.s, 0⟩
  let φ₂ : VariableChange S := B₂ * φ₁ * (B₂.map lq.σS.toRingHom)⁻¹
  have hφ₂_coc : φ₂ * φ₂.map lq.σS.toRingHom = 1 := by
    have hB₂_inv : (B₂.map lq.σS.toRingHom).map lq.σS.toRingHom = B₂ := by
      ext <;> simp [VariableChange.map, lq.σS_invol]
    calc φ₂ * φ₂.map lq.σS.toRingHom
        = B₂ * φ₁ * (B₂.map lq.σS.toRingHom)⁻¹ *
            ((B₂.map lq.σS.toRingHom) * (φ₁.map lq.σS.toRingHom) * B₂⁻¹) := by
          simp only [φ₂, vc_map_mul, vc_map_inv, hB₂_inv]
      _ = B₂ * (φ₁ * φ₁.map lq.σS.toRingHom) * B₂⁻¹ := by group
      _ = 1 := by rw [hφ₁_coc, mul_one, mul_inv_cancel]
  have hφ₂_u : φ₂.u = 1 := by
    change B₂.u * φ₁.u * (Units.map lq.σS.toMonoidHom B₂.u)⁻¹ = 1
    simp [B₂, hφ₁_u]
  have hφ₂_s : φ₂.s = 0 := by
    change (Units.map lq.σS.toMonoidHom B₂.u)⁻¹ * (φ₁.u * B₂.s + φ₁.s) +
      (-lq.σS B₂.s * (Units.map lq.σS.toMonoidHom B₂.u)⁻¹) = 0
    simp only [B₂, hφ₁_u, map_one, inv_one, Units.val_one, one_mul, mul_one, map_mul, map_neg,
      hφ₁_s]
    linear_combination -φ₁.s * hθ
  have hφ₂_r : lq.σS φ₂.r = -φ₂.r := by
    have h := congrArg VariableChange.r hφ₂_coc
    simp only [VariableChange.mul_def, VariableChange.one_def, VariableChange.map,
      hφ₂_u, Units.val_one, one_pow, mul_one, map_one, hσS_coe] at h
    linear_combination h
  have hφ₂_t : lq.σS φ₂.t = -φ₂.t := by
    have h := congrArg VariableChange.t hφ₂_coc
    simp only [VariableChange.mul_def, VariableChange.one_def, VariableChange.map,
      hφ₂_u, hφ₂_s, Units.val_one, one_pow, mul_one, map_one, map_zero, mul_zero, add_zero,
      hσS_coe] at h
    linear_combination h
  let B₃ : VariableChange S := ⟨1, -θ * φ₂.r, 0, -θ * φ₂.t⟩
  have hφ₃ : B₃ * φ₂ * (B₃.map lq.σS.toRingHom)⁻¹ = 1 := by
    ext
    · simp [VariableChange.mul_def, VariableChange.inv_def, VariableChange.one_def,
        VariableChange.map, B₃, hφ₂_u]
    · simp only [VariableChange.mul_def, VariableChange.inv_def, VariableChange.one_def,
        VariableChange.map, B₃, hφ₂_u, map_one, inv_one, Units.val_one, one_pow, mul_one,
        map_mul, map_neg, hσS_coe, hφ₂_r]
      linear_combination -φ₂.r * hθ
    · simp only [VariableChange.mul_def, VariableChange.inv_def, VariableChange.one_def,
        VariableChange.map, B₃, hφ₂_u, hφ₂_s, map_one, inv_one, Units.val_one, one_mul, mul_one,
        map_zero, neg_zero, add_zero]
    · simp only [VariableChange.mul_def, VariableChange.inv_def, VariableChange.one_def,
        VariableChange.map, B₃, hφ₂_u, hφ₂_s, map_one, inv_one, Units.val_one, one_pow, mul_one,
        map_mul, map_neg, map_zero, mul_zero, zero_sub, add_zero, hσS_coe, hφ₂_t]
      linear_combination -φ₂.t * hθ
  let B : VariableChange S := B₃ * B₂ * B₁
  have hB_coc : B * φS * (B.map lq.σS.toRingHom)⁻¹ = 1 := by
    calc B * φS * (B.map lq.σS.toRingHom)⁻¹
        = B₃ * (B₂ * (B₁ * φS * (B₁.map lq.σS.toRingHom)⁻¹) * (B₂.map lq.σS.toRingHom)⁻¹) *
            (B₃.map lq.σS.toRingHom)⁻¹ := by
          simp only [B, vc_map_mul, mul_inv_rev]; group
      _ = 1 := hφ₃
  let C' : VariableChange L := B.map (algebraMap S L) * C
  have hC'_fix : C'.map lq.σ.toRingHom = C' := by
    have hL : (B * φS * (B.map lq.σS.toRingHom)⁻¹).map (algebraMap S L) = 1 := by
      rw [hB_coc, vc_map_one]
    rw [vc_map_mul, vc_map_mul, vc_map_inv, hφS, hσ_map] at hL
    have h1 : C' * (C'.map lq.σ.toRingHom)⁻¹ = 1 := by
      simpa only [C', vc_map_mul, mul_inv_rev, mul_assoc] using hL
    exact (mul_inv_eq_one.mp h1).symm
  obtain ⟨u₀, hu₀⟩ := (lq.σ_fixed_iff (C'.u : L)).mp (by
    simpa [VariableChange.map] using congrArg (fun D : VariableChange L => (D.u : L)) hC'_fix)
  have hu₀_ne : u₀ ≠ 0 := fun h0 => C'.u.ne_zero (by rw [hu₀, h0, map_zero])
  obtain ⟨r₀, hr₀⟩ := (lq.σ_fixed_iff C'.r).mp (by
    simpa [VariableChange.map] using congrArg VariableChange.r hC'_fix)
  obtain ⟨s₀, hs₀⟩ := (lq.σ_fixed_iff C'.s).mp (by
    simpa [VariableChange.map] using congrArg VariableChange.s hC'_fix)
  obtain ⟨t₀, ht₀⟩ := (lq.σ_fixed_iff C'.t).mp (by
    simpa [VariableChange.map] using congrArg VariableChange.t hC'_fix)
  let C₀ : VariableChange K := ⟨Units.mk0 u₀ hu₀_ne, r₀, s₀, t₀⟩
  have hC₀_map : C₀.map (algebraMap K L) = C' := by
    ext <;> simp [C₀, VariableChange.map, ← hu₀, ← hr₀, ← hs₀, ← ht₀]
  let WS' : WeierstrassCurve S := B • W_S
  have hWS'_L : WS'.map (algebraMap S L) = (C₀ • W).map (algebraMap K L) := by
    dsimp only [WS']
    rw [← map_variableChange, ← map_variableChange, hC₀_map]
    change B.map (algebraMap S L) • W_S.map (algebraMap S L) = (B.map (algebraMap S L) * C) • W.map (algebraMap K L)
    rw [mul_smul, hC]
  have hWS'_fix : WS'.map lq.σS.toRingHom = WS' := by
    apply WeierstrassCurve.map_injective hinj
    dsimp only
    rw [WeierstrassCurve.map_map,
      show (algebraMap S L).comp lq.σS.toRingHom = lq.σ.toRingHom.comp (algebraMap S L) by
        ext x; exact lq.algebraMap_σS x, ← WeierstrassCurve.map_map, hWS'_L, WeierstrassCurve.map_map,
      show lq.σ.toRingHom.comp (algebraMap K L) = algebraMap K L by ext x; exact lq.σ.commutes x]
  obtain ⟨a₁, ha₁⟩ := (lq.σS_fixed_iff WS'.a₁).mp (by simpa [WeierstrassCurve.map] using congrArg WeierstrassCurve.a₁ hWS'_fix)
  obtain ⟨a₂, ha₂⟩ := (lq.σS_fixed_iff WS'.a₂).mp (by simpa [WeierstrassCurve.map] using congrArg WeierstrassCurve.a₂ hWS'_fix)
  obtain ⟨a₃, ha₃⟩ := (lq.σS_fixed_iff WS'.a₃).mp (by simpa [WeierstrassCurve.map] using congrArg WeierstrassCurve.a₃ hWS'_fix)
  obtain ⟨a₄, ha₄⟩ := (lq.σS_fixed_iff WS'.a₄).mp (by simpa [WeierstrassCurve.map] using congrArg WeierstrassCurve.a₄ hWS'_fix)
  obtain ⟨a₆, ha₆⟩ := (lq.σS_fixed_iff WS'.a₆).mp (by simpa [WeierstrassCurve.map] using congrArg WeierstrassCurve.a₆ hWS'_fix)
  let W₀ : WeierstrassCurve R := ⟨a₁, a₂, a₃, a₄, a₆⟩
  have hW₀_S : W₀.map (algebraMap R S) = WS' := by
    ext <;> simp [W₀, WeierstrassCurve.map, ← ha₁, ← ha₂, ← ha₃, ← ha₄, ← ha₆]
  refine ⟨B, C₀, W₀, ?_, hW₀_S⟩
  apply WeierstrassCurve.map_injective (algebraMap K L).injective
  dsimp only
  rw [← hWS'_L, ← hW₀_S, WeierstrassCurve.map_map, WeierstrassCurve.map_map]
  congr 1; ext x; rw [RingHom.comp_apply, RingHom.comp_apply, ← IsScalarTower.algebraMap_apply R S L,
    IsScalarTower.algebraMap_apply R K L]
lemma hilbert90_unit_of_nontrivial_res (lq : LocalQuadExt R K S L e)
    (hne : ∃ x : ResidueField S, lq.σRes x ≠ x)
    (u : Sˣ) (hu : u * Units.map lq.σS.toMonoidHom u = 1) :
    ∃ v : Sˣ, u = v⁻¹ * Units.map lq.σS.toMonoidHom v := by
  have hex_bar : ∃ z : ResidueField S, z + residue S (u : S) * lq.σRes z ≠ 0 := by
    by_contra hall; push Not at hall
    have h1 := hall 1
    rw [map_one, mul_one] at h1
    have hu_neg : residue S (u : S) = -1 := eq_neg_of_add_eq_zero_right h1
    obtain ⟨x, hx⟩ := hne
    have hx0 := hall x
    rw [hu_neg, neg_one_mul, ← sub_eq_add_neg, sub_eq_zero] at hx0
    exact hx hx0.symm
  obtain ⟨zbar, hzbar⟩ := hex_bar
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective zbar
  let w : S := z + (u : S) * lq.σS z
  have hw_res : residue S w ≠ 0 := by
    change residue S (z + (u : S) * lq.σS z) ≠ 0
    rw [map_add, map_mul, ← lq.σRes_residue]
    exact hzbar
  have hw_unit : IsUnit w := notMem_maximalIdeal.mp ((residue_eq_zero_iff w).not.mp hw_res)
  let wU : Sˣ := hw_unit.unit
  have hσw : lq.σS w = (u⁻¹ : Sˣ) * w := by
    have huS : (u : S) * lq.σS (u : S) = 1 := by
      simpa using congrArg Units.val hu
    have huinv : lq.σS (u : S) = (u⁻¹ : Sˣ) := by
      apply mul_left_cancel₀ (u.isUnit.ne_zero)
      rw [huS]; simp
    dsimp only [w]
    rw [map_add, map_mul, lq.σS_invol, huinv]
    have : (u⁻¹ : Sˣ) * ((u : S) * lq.σS z) = lq.σS z := by
      rw [← mul_assoc]; simp
    linear_combination -this
  refine ⟨wU⁻¹, ?_⟩
  apply Units.ext
  change (u : S) = (wU : S) * ((Units.map lq.σS.toMonoidHom wU)⁻¹ : Sˣ)
  have hσwU : (Units.map lq.σS.toMonoidHom wU : S) = (u⁻¹ : Sˣ) * (wU : S) := hσw
  apply mul_right_cancel₀ (Units.map lq.σS.toMonoidHom wU).isUnit.ne_zero
  rw [mul_assoc, Units.inv_mul, mul_one, hσwU, ← mul_assoc, Units.mul_inv, one_mul]
lemma isMinimal_baseChange_unramified (lq : LocalQuadExt R K S L e) (he1 : e = 1)
    (hne : ∃ x : ResidueField S, lq.σRes x ≠ x)
    (θ : S) (hθ : θ + lq.σS θ = 1)
    (W : WeierstrassCurve K) [W.IsElliptic] [W.IsMinimal R] :
    (W.map (algebraMap K L)).IsMinimal S := by
  have : IsIntegral S (W.map (algebraMap K L)) := by
    refine ⟨⟨(W.integralModel R).map (algebraMap R S), ?_⟩⟩
    rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_map,
      show (algebraMap S L).comp (algebraMap R S) = (algebraMap K L).comp (algebraMap R K) by
        ext r; rw [RingHom.comp_apply, RingHom.comp_apply,
          ← IsScalarTower.algebraMap_apply R S L, IsScalarTower.algebraMap_apply R K L],
      ← WeierstrassCurve.map_map]
    exact congrArg (WeierstrassCurve.map · (algebraMap K L)) (baseChange_integralModel_eq R W).symm
  refine isMinimal_of_val_Δ_ge S (W.map (algebraMap K L)) fun G hG => ?_
  have : IsIntegral S (G • W.map (algebraMap K L)) := hG
  let M := (W.map (algebraMap K L)).minimal S
  let C := ((W.map (algebraMap K L)).exists_isMinimal S).choose
  have hM : C • W.map (algebraMap K L) = M := rfl
  have hM_le : valuation L (IsDiscreteValuationRing.maximalIdeal S) (G • W.map (algebraMap K L)).Δ ≤
      valuation L (IsDiscreteValuationRing.maximalIdeal S) M.Δ := by
    have hG_eq : (G * C⁻¹) • M = G • W.map (algebraMap K L) := by
      rw [← hM, mul_smul, inv_smul_smul]
    have : IsIntegral S ((G * C⁻¹) • M) := hG_eq ▸ hG
    rw [← hG_eq]
    exact val_Δ_le_of_isMinimal S M (G * C⁻¹)
  refine hM_le.trans ?_
  let MI := M.integralModel S
  have hMI : C • W.map (algebraMap K L) = MI.map (algebraMap S L) := by
    rw [hM]; exact (baseChange_integralModel_eq S M).symm
  let φ : VariableChange L := C * (C.map lq.σ.toRingHom)⁻¹
  have hφ_act : φ • (MI.map lq.σS.toRingHom).map (algebraMap S L) = MI.map (algebraMap S L) := by
    have hσC : (C.map lq.σ.toRingHom) • W.map (algebraMap K L) =
        (MI.map lq.σS.toRingHom).map (algebraMap S L) := by
      have h1 := congrArg (WeierstrassCurve.map · lq.σ.toRingHom) hMI
      rw [← map_variableChange, WeierstrassCurve.map_map,
        show lq.σ.toRingHom.comp (algebraMap K L) = algebraMap K L by ext x; exact lq.σ.commutes x,
        WeierstrassCurve.map_map,
        show lq.σ.toRingHom.comp (algebraMap S L) = (algebraMap S L).comp lq.σS.toRingHom by
          ext x; exact (lq.algebraMap_σS x).symm, ← WeierstrassCurve.map_map] at h1
      exact h1
    rw [← hσC, ← mul_smul, show φ * C.map lq.σ.toRingHom = C by simp [φ], hMI]
  have hφ_u : valuation L (IsDiscreteValuationRing.maximalIdeal S) (φ.u : L) = 1 := by
    have hΔ_eq : valuation L (IsDiscreteValuationRing.maximalIdeal S) (MI.map (algebraMap S L)).Δ =
        valuation L (IsDiscreteValuationRing.maximalIdeal S) ((MI.map lq.σS.toRingHom).map (algebraMap S L)).Δ := by
      rw [WeierstrassCurve.map_Δ, WeierstrassCurve.map_Δ, WeierstrassCurve.map_Δ]
      change _ = valuation L (IsDiscreteValuationRing.maximalIdeal S) (algebraMap S L (lq.σS MI.Δ))
      rw [lq.algebraMap_σS, lq.hσ_val]
    have hΔ_act := congrArg (fun V => valuation L (IsDiscreteValuationRing.maximalIdeal S) V.Δ) hφ_act
    rw [variableChange_Δ, map_mul, map_pow, ← hΔ_eq] at hΔ_act
    have hΔ_ne : valuation L (IsDiscreteValuationRing.maximalIdeal S) (MI.map (algebraMap S L)).Δ ≠ 0 := by
      have : (MI.map (algebraMap S L)).IsElliptic := by
        rw [← hMI]; have : (W.map (algebraMap K L)).IsElliptic := by
          refine ⟨?_⟩; rw [WeierstrassCurve.map_Δ, ← W.coe_Δ']; exact W.Δ'.isUnit.map (algebraMap K L)
        infer_instance
      exact (_root_.map_ne_zero _).mpr (MI.map (algebraMap S L)).isUnit_Δ.ne_zero
    have hp : valuation L (IsDiscreteValuationRing.maximalIdeal S) ((φ.u⁻¹ : Lˣ) : L) ^ 12 = 1 :=
      mul_right_cancel₀ hΔ_ne (by simpa using hΔ_act)
    simpa [Units.val_inv_eq_inv_val] using
      (pow_eq_one_iff_of_nonneg zero_le (by decide : 12 ≠ 0)).mp hp
  obtain ⟨φS, hφS_map, -⟩ := exists_integral_vc_of_unit_u S (MI.map lq.σS.toRingHom) MI φ hφ_act hφ_u
  have hφS_coc : φS.u * Units.map lq.σS.toMonoidHom φS.u = 1 := by
    apply Units.ext; apply IsFractionRing.injective S L
    rw [Units.val_mul, map_mul, Units.val_one, map_one]
    change algebraMap S L (φS.u : S) * algebraMap S L (lq.σS (φS.u : S)) = 1
    rw [lq.algebraMap_σS]
    have huL : algebraMap S L (φS.u : S) = (φ.u : L) := by
      simpa [VariableChange.map] using congrArg (fun D : VariableChange L => (D.u : L)) hφS_map
    rw [huL]
    have hφu : (φ.u : L) = (C.u : L) * (lq.σ (C.u : L))⁻¹ := by
      simp [φ, VariableChange.mul_def, VariableChange.inv_def, VariableChange.map]
    rw [hφu, map_mul, map_inv₀, lq.σ_invol]
    have h1 : (C.u : L) ≠ 0 := C.u.ne_zero
    have h2 : lq.σ (C.u : L) ≠ 0 := (map_ne_zero_iff lq.σ lq.σ.injective).mpr h1
    field_simp [h1, h2]
  obtain ⟨v, hv⟩ := lq.hilbert90_unit_of_nontrivial_res hne φS.u hφS_coc
  obtain ⟨B, C₀, W₀, hC₀, hW₀_S⟩ :=
    lq.galois_descent_variableChange W MI C hMI φS hφS_map v hv θ hθ
  have hC₀_int : IsIntegral R (C₀ • W) := ⟨⟨W₀, hC₀⟩⟩
  have hle_R := val_Δ_le_of_isMinimal R W C₀
  have hM_eq_W₀ : valuation L (IsDiscreteValuationRing.maximalIdeal S) M.Δ =
      valuation L (IsDiscreteValuationRing.maximalIdeal S) (algebraMap K L (C₀ • W).Δ) := by
    have hB_Δ : valuation L (IsDiscreteValuationRing.maximalIdeal S) ((B • MI).map (algebraMap S L)).Δ =
        valuation L (IsDiscreteValuationRing.maximalIdeal S) (MI.map (algebraMap S L)).Δ := by
      rw [← map_variableChange, variableChange_Δ, map_mul, map_pow]
      have hBu : valuation L (IsDiscreteValuationRing.maximalIdeal S)
          (((B.map (algebraMap S L)).u⁻¹ : Lˣ) : L) = 1 := by
        change valuation L (IsDiscreteValuationRing.maximalIdeal S) (algebraMap S L (B.u⁻¹ : Sˣ)) = 1
        exact (valuation_eq_one_iff_notMem _).mpr (notMem_maximalIdeal.mpr B.u⁻¹.isUnit)
      rw [hBu, one_pow, one_mul]
    rw [← hMI, hM] at hB_Δ
    rw [← hB_Δ, ← hW₀_S, hC₀, WeierstrassCurve.map_Δ, WeierstrassCurve.map_Δ,
      WeierstrassCurve.map_Δ, ← IsScalarTower.algebraMap_apply R S L,
      IsScalarTower.algebraMap_apply R K L]
  rw [hM_eq_W₀, lq.hv, he1, pow_one, WeierstrassCurve.map_Δ, lq.hv, he1, pow_one]
  exact hle_R
end LocalQuadExt
end GaloisDescent
section InertLocalPoly
variable {R K S L : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Field K] [Algebra R K] [IsFractionRing R K]
  [CommRing S] [IsDomain S] [IsDiscreteValuationRing S]
  [Field L] [Algebra S L] [IsFractionRing S L]
  [Algebra R S] [Algebra K L] [Algebra R L] [IsScalarTower R K L] [IsScalarTower R S L]
  [Fintype (ResidueField R)] [Fintype (ResidueField S)]
noncomputable def residueAlgebraMap (lq : LocalQuadExt R K S L 1) :
    ResidueField R →+* ResidueField S :=
  haveI := lq.isLocalHom_RS
  IsLocalRing.ResidueField.map (algebraMap R S)
theorem localPoly_inert_odd (lq : LocalQuadExt R K S L 1)
    (h2k : (2 : ResidueField R) ≠ 0)
    (hd_unit : valuation K (IsDiscreteValuationRing.maximalIdeal R) lq.d = 1)
    (hf : Nat.card (ResidueField S) = Nat.card (ResidueField R) ^ 2)
    (E : WeierstrassCurve K) [E.IsElliptic] :
    ((E.map (algebraMap K L)).localPolynomial S).comp (X ^ 2) =
      E.localPolynomial R * (twist lq.d E).localPolynomial R := by
  classical
  have := lq.isLocalHom_RS
  let _ : Algebra (ResidueField R) (ResidueField S) := (residueAlgebraMap lq).toAlgebra
  have hres_comm (x : R) : algebraMap (ResidueField R) (ResidueField S) (residue R x) =
      residue S (algebraMap R S x) := rfl
  obtain ⟨dR0, hdR0⟩ := IsDiscreteValuationRing.exists_lift_of_le_one hd_unit.le
  have hdR_u : IsUnit dR0 := notMem_maximalIdeal.mp ((valuation_eq_one_iff_notMem _).mp (hdR0 ▸ hd_unit))
  have hr_val : valuation L (IsDiscreteValuationRing.maximalIdeal S) lq.r = 1 := by
    have h2 : valuation L (IsDiscreteValuationRing.maximalIdeal S) lq.r ^ 2 = 1 := by
      rw [← map_pow, lq.hr, lq.hv, pow_one, hd_unit]
    exact (pow_eq_one_iff_of_nonneg zero_le (by decide : 2 ≠ 0)).mp h2
  obtain ⟨rS, hrS⟩ := IsDiscreteValuationRing.exists_lift_of_le_one hr_val.le
  have hrS_sq : rS ^ 2 = algebraMap R S dR0 := IsFractionRing.injective S L (by
    rw [map_pow, hrS, lq.hr, ← hdR0, ← IsScalarTower.algebraMap_apply R K L,
      IsScalarTower.algebraMap_apply R S L])
  have hσ_rS : lq.σS rS = -rS := IsFractionRing.injective S L (by
    rw [lq.algebraMap_σS, hrS, lq.hσ_r, map_neg, hrS])
  have hrbar_ne : residue S rS ≠ 0 := by
    intro h0
    have hlt := (valuation_lt_one_iff_mem (K := L) (IsDiscreteValuationRing.maximalIdeal S) rS).mpr
      ((residue_eq_zero_iff rS).mp h0)
    exact hlt.ne (by change valuation L _ (algebraMap S L rS) = 1; rw [hrS]; exact hr_val)
  have h2kS : (2 : ResidueField S) ≠ 0 := by
    rw [← map_ofNat (algebraMap (ResidueField R) (ResidueField S)) 2]
    exact (map_ne_zero_iff _ (algebraMap (ResidueField R) (ResidueField S)).injective).mpr h2k
  have hσbar_rbar : lq.σRes (residue S rS) = -residue S rS := by
    rw [lq.σRes_residue, hσ_rS, map_neg]
  have hσbar_ne : ∃ x : ResidueField S, lq.σRes x ≠ x := by
    refine ⟨residue S rS, fun h => ?_⟩
    rw [hσbar_rbar] at h
    have : (2 : ResidueField S) * residue S rS = 0 := by linear_combination -h
    exact hrbar_ne ((mul_eq_zero.mp this).resolve_left h2kS)
  have hrbar_sq : (residue S rS) ^ 2 = algebraMap (ResidueField R) (ResidueField S) (residue R dR0) := by
    rw [← map_pow, hrS_sq, hres_comm]
  have hdbar_nonsq : ¬ IsSquare (residue R dR0) := by
    rintro ⟨u, hu⟩
    have hfac : (residue S rS - algebraMap (ResidueField R) (ResidueField S) u) *
        (residue S rS + algebraMap (ResidueField R) (ResidueField S) u) = 0 := by
      have hsq : algebraMap (ResidueField R) (ResidueField S) (residue R dR0) =
          (algebraMap (ResidueField R) (ResidueField S) u) ^ 2 := by
        rw [hu, map_mul, sq]
      calc (residue S rS - algebraMap (ResidueField R) (ResidueField S) u) *
            (residue S rS + algebraMap (ResidueField R) (ResidueField S) u)
          = (residue S rS) ^ 2 - (algebraMap (ResidueField R) (ResidueField S) u) ^ 2 := by ring
        _ = 0 := by rw [hrbar_sq, hsq, sub_self]
    have hσ_alg (a : ResidueField R) :
        lq.σRes (algebraMap (ResidueField R) (ResidueField S) a) =
          algebraMap (ResidueField R) (ResidueField S) a := by
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
      change lq.σRes (residue S (algebraMap R S x)) = residue S (algebraMap R S x)
      rw [lq.σRes_residue, lq.σS.commutes]
    rcases mul_eq_zero.mp hfac with h | h
    · have heq : residue S rS = algebraMap (ResidueField R) (ResidueField S) u := sub_eq_zero.mp h
      have hfix := hσ_alg u; rw [← heq, hσbar_rbar] at hfix
      have : (2 : ResidueField S) * residue S rS = 0 := by linear_combination -hfix
      exact hrbar_ne ((mul_eq_zero.mp this).resolve_left h2kS)
    · have heq : residue S rS = -algebraMap (ResidueField R) (ResidueField S) u :=
        eq_neg_of_add_eq_zero_left h
      have hfix := congrArg Neg.neg (hσ_alg u)
      rw [← map_neg, ← heq, hσbar_rbar] at hfix
      have : (2 : ResidueField S) * residue S rS = 0 := by linear_combination -hfix
      exact hrbar_ne ((mul_eq_zero.mp this).resolve_left h2kS)
  have hqb_span : ∀ z : ResidueField S, ∃ u v : ResidueField R,
      z = algebraMap (ResidueField R) (ResidueField S) u +
        algebraMap (ResidueField R) (ResidueField S) v * residue S rS := by
    let φ : ResidueField R × ResidueField R → ResidueField S :=
      fun p => algebraMap (ResidueField R) (ResidueField S) p.1 +
        algebraMap (ResidueField R) (ResidueField S) p.2 * residue S rS
    have hinj : Function.Injective φ := by
      intro p q h
      by_cases hv : p.2 = q.2
      · have hu : p.1 = q.1 := (algebraMap (ResidueField R) (ResidueField S)).injective
          (by dsimp only [φ] at h; rw [hv] at h; exact add_right_cancel h)
        exact Prod.ext hu hv
      · exfalso
        have hne : p.2 - q.2 ≠ 0 := sub_ne_zero.mpr hv
        have hr_eq : residue S rS = algebraMap (ResidueField R) (ResidueField S) ((q.1 - p.1) / (p.2 - q.2)) := by
          have h1 : algebraMap (ResidueField R) (ResidueField S) (p.2 - q.2) * residue S rS =
              algebraMap (ResidueField R) (ResidueField S) (q.1 - p.1) := by
            rw [map_sub, map_sub]; dsimp only [φ] at h; linear_combination h
          have hneS : algebraMap (ResidueField R) (ResidueField S) (p.2 - q.2) ≠ 0 :=
            (map_ne_zero_iff _ (algebraMap (ResidueField R) (ResidueField S)).injective).mpr hne
          rw [map_div₀]; exact (eq_div_iff hneS).mpr (by rw [mul_comm]; exact h1)
        have hsq : algebraMap (ResidueField R) (ResidueField S) (((q.1 - p.1) / (p.2 - q.2)) ^ 2) =
            algebraMap (ResidueField R) (ResidueField S) (residue R dR0) := by
          rw [map_pow, ← hr_eq, hrbar_sq]
        exact hdbar_nonsq ⟨(q.1 - p.1) / (p.2 - q.2), by
          rw [← sq]; exact ((algebraMap (ResidueField R) (ResidueField S)).injective hsq).symm⟩
    have hcard : Fintype.card (ResidueField R × ResidueField R) = Fintype.card (ResidueField S) := by
      rw [Fintype.card_prod, ← sq, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hf]
    have hsurj := (Finite.injective_iff_surjective_of_equiv
      (Fintype.equivOfCardEq hcard)).mp hinj
    intro z; obtain ⟨⟨u, v⟩, huv⟩ := hsurj z; exact ⟨u, v, huv.symm⟩
  let qb : QuadBasis (ResidueField R) (ResidueField S) :=
    ⟨residue R dR0, hdbar_nonsq, residue S rS, hrbar_sq, hqb_span⟩
  have h2R_unit : IsUnit (2 : R) := by
    rw [← notMem_maximalIdeal, ← residue_eq_zero_iff, map_ofNat]; exact h2k
  let twoS : Sˣ := (h2R_unit.map (algebraMap R S)).unit
  let θ : S := (twoS⁻¹ : Sˣ)
  have hθ : θ + lq.σS θ = 1 := by
    have hfix : lq.σS θ = θ := by
      have : θ = algebraMap R S ((h2R_unit.unit⁻¹ : Rˣ) : R) := by
        apply mul_left_cancel₀ twoS.isUnit.ne_zero
        change (twoS : S) * (twoS⁻¹ : Sˣ) = (twoS : S) * algebraMap R S ((h2R_unit.unit⁻¹ : Rˣ) : R)
        rw [Units.mul_inv]; symm
        change algebraMap R S 2 * algebraMap R S ((h2R_unit.unit⁻¹ : Rˣ) : R) = 1
        rw [← map_mul, show (2 : R) * ((h2R_unit.unit⁻¹ : Rˣ) : R) = 1 from h2R_unit.unit.mul_inv, map_one]
      rw [this, lq.σS.commutes]
    rw [hfix]
    have : θ + θ = (twoS : S) * (twoS⁻¹ : Sˣ) := by
      change θ + θ = algebraMap R S 2 * θ; rw [map_ofNat]; ring
    rw [this]; exact twoS.mul_inv
  let M := E.minimal R
  let MI := M.integralModel R
  let twoR : Rˣ := h2R_unit.unit
  let C_short : VariableChange R := ⟨1, 0, -MI.a₁ * (twoR⁻¹ : Rˣ), -MI.a₃ * (twoR⁻¹ : Rˣ)⟩
  let WR : WeierstrassCurve R := C_short • MI
  have hWR_short : WR = ⟨0, WR.a₂, 0, WR.a₄, WR.a₆⟩ := by
    have h2inv : (2 : R) * (twoR⁻¹ : Rˣ) = 1 := twoR.mul_inv
    ext
    · change (1 : Rˣ)⁻¹ * (MI.a₁ + 2 * (-MI.a₁ * (twoR⁻¹ : Rˣ))) = 0
      simp only [inv_one, Units.val_one, one_mul]; linear_combination -MI.a₁ * h2inv
    · rfl
    · change (1 : Rˣ)⁻¹ ^ 3 * (MI.a₃ + 0 * MI.a₁ + 2 * (-MI.a₃ * (twoR⁻¹ : Rˣ))) = 0
      simp only [inv_one, Units.val_one, one_pow, one_mul, zero_mul, add_zero]
      linear_combination -MI.a₃ * h2inv
    · rfl
    · rfl
  let J : VariableChange K := C_short.map (algebraMap R K) * (E.exists_isMinimal R).choose
  have hJ : J • E = WR.map (algebraMap R K) := by
    rw [show J = C_short.map (algebraMap R K) * (E.exists_isMinimal R).choose from rfl,
      mul_smul, show (E.exists_isMinimal R).choose • E = M from rfl,
      ← baseChange_integralModel_eq R M, WeierstrassCurve.baseChange, map_variableChange]
  have hWR_ell : (WR.map (algebraMap R K)).IsElliptic := by rw [← hJ]; infer_instance
  have hWR_min : (WR.map (algebraMap R K)).IsMinimal R := by
    have : IsIntegral R (WR.map (algebraMap R K)) := ⟨⟨WR, rfl⟩⟩
    have hM_min : M.IsMinimal R := inferInstance
    refine isMinimal_of_val_Δ_ge R (WR.map (algebraMap R K)) fun G hG => ?_
    have hG_eq : G • (WR.map (algebraMap R K)) = (G * C_short.map (algebraMap R K)) • M := by
      rw [mul_smul, ← baseChange_integralModel_eq R M, WeierstrassCurve.baseChange, map_variableChange]
    have : IsIntegral R ((G * C_short.map (algebraMap R K)) • M) := hG_eq ▸ hG
    have hle := val_Δ_le_of_isMinimal R M (G * C_short.map (algebraMap R K))
    rw [← hG_eq] at hle
    have hΔ_eq : (WR.map (algebraMap R K)).Δ = M.Δ := by
      dsimp only [WR]
      rw [← map_variableChange, variableChange_Δ, ← baseChange_integralModel_eq R M,
        WeierstrassCurve.baseChange]
      simp [C_short, VariableChange.map, MI]
    rw [hΔ_eq]; exact hle
  have h4K : (4 : K) ≠ 0 := by rw [show (4 : K) = 2 * 2 by ring]; exact mul_ne_zero lq.h2K lq.h2K
  have h4L : (4 : L) ≠ 0 := by rw [show (4 : L) = 2 * 2 by ring]; exact mul_ne_zero lq.h2L lq.h2L
  let WRd : WeierstrassCurve R :=
    ⟨0, dR0 * WR.a₂, 0, dR0 ^ 2 * WR.a₄, dR0 ^ 3 * WR.a₆⟩
  have hWRd_K : WRd.map (algebraMap R K) = twist lq.d (WR.map (algebraMap R K)) := by
    have hWR0 : WR.a₁ = 0 ∧ WR.a₃ = 0 := ⟨by rw [hWR_short], by rw [hWR_short]⟩
    ext
    · simp [WRd, twist, WeierstrassCurve.map]
    · simp only [WRd, twist, WeierstrassCurve.map, WeierstrassCurve.b₂, hWR0.1, map_zero,
        map_mul, hdR0, zero_pow (by decide : 2 ≠ 0), zero_add]
      field_simp [lq.h2K, h4K]
    · simp [WRd, twist, WeierstrassCurve.map]
    · simp only [WRd, twist, WeierstrassCurve.map, WeierstrassCurve.b₄, hWR0.1, hWR0.2,
        map_zero, map_mul, map_pow, hdR0, zero_mul, add_zero]
      field_simp [lq.h2K]
    · simp only [WRd, twist, WeierstrassCurve.map, WeierstrassCurve.b₆, hWR0.2, map_zero,
        map_mul, map_pow, hdR0, zero_pow (by decide : 2 ≠ 0), zero_add]
      field_simp [lq.h2K, h4K]
  have hWRd_ell : (WRd.map (algebraMap R K)).IsElliptic := by
    rw [hWRd_K]; exact twist_isElliptic lq.h2K lq.hd _
  have hWRL_min : ((WR.map (algebraMap R K)).map (algebraMap K L)).IsMinimal S :=
    lq.isMinimal_baseChange_unramified rfl hσbar_ne θ hθ (WR.map (algebraMap R K))
  have hWRd_min : (WRd.map (algebraMap R K)).IsMinimal R := by
    have : IsIntegral R (WRd.map (algebraMap R K)) := ⟨⟨WRd, rfl⟩⟩
    have hr0 : lq.r ≠ 0 := fun h0 => lq.hd ((algebraMap K L).injective (by rw [← lq.hr, h0]; simp))
    have hWRd_L_iso : (⟨Units.mk0 lq.r⁻¹ (inv_ne_zero hr0), 0, 0, 0⟩ : VariableChange L) •
        (WR.map (algebraMap R K)).map (algebraMap K L) =
        (WRd.map (algebraMap R K)).map (algebraMap K L) := by
      rw [hWRd_K, twist_map, ← lq.hr]
      have hWR0 : WR.a₁ = 0 ∧ WR.a₃ = 0 := ⟨by rw [hWR_short], by rw [hWR_short]⟩
      ext <;> simp [twist, variableChange_def, WeierstrassCurve.map, WeierstrassCurve.b₂,
        WeierstrassCurve.b₄, WeierstrassCurve.b₆, hWR0.1, hWR0.2, Units.val_inv_eq_inv_val] <;>
        field_simp [lq.h2L, h4L]
    refine isMinimal_of_val_Δ_ge R (WRd.map (algebraMap R K)) fun G hG => ?_
    have hG_S : IsIntegral S ((G.map (algebraMap K L) *
        ⟨Units.mk0 lq.r⁻¹ (inv_ne_zero hr0), 0, 0, 0⟩) •
        (WR.map (algebraMap R K)).map (algebraMap K L)) := by
      rw [mul_smul, hWRd_L_iso, map_variableChange]
      obtain ⟨V, hV⟩ := hG.integral
      refine ⟨⟨V.map (algebraMap R S), ?_⟩⟩
      rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_map,
        show (algebraMap S L).comp (algebraMap R S) = (algebraMap K L).comp (algebraMap R K) by
          ext x; rw [RingHom.comp_apply, RingHom.comp_apply,
            ← IsScalarTower.algebraMap_apply R S L, IsScalarTower.algebraMap_apply R K L],
        ← WeierstrassCurve.map_map]
      exact congrArg (WeierstrassCurve.map · (algebraMap K L)) hV
    have hle := val_Δ_le_of_isMinimal S ((WR.map (algebraMap R K)).map (algebraMap K L))
      (G.map (algebraMap K L) * ⟨Units.mk0 lq.r⁻¹ (inv_ne_zero hr0), 0, 0, 0⟩)
    rw [mul_smul, hWRd_L_iso, map_variableChange, WeierstrassCurve.map_Δ,
      WeierstrassCurve.map_Δ, lq.hv, lq.hv, pow_one, pow_one] at hle
    have hΔd : valuation K (IsDiscreteValuationRing.maximalIdeal R) (WRd.map (algebraMap R K)).Δ =
        valuation K (IsDiscreteValuationRing.maximalIdeal R) (WR.map (algebraMap R K)).Δ := by
      rw [hWRd_K, twist_Δ lq.h2K, map_mul, map_pow, hd_unit, one_pow, one_mul]
    rw [hΔd]; exact hle
  have hEL : (E.map (algebraMap K L)).localPolynomial S =
      ((WR.map (algebraMap R S)).map (algebraMap S L)).localPolynomial S := by
    have : (E.map (algebraMap K L)).IsElliptic := by
      refine ⟨?_⟩; rw [WeierstrassCurve.map_Δ, ← E.coe_Δ']; exact E.Δ'.isUnit.map (algebraMap K L)
    rw [← localPolynomial_change S (E.map (algebraMap K L)) (J.map (algebraMap K L)),
      map_variableChange, hJ, WeierstrassCurve.map_map, WeierstrassCurve.map_map]
    congr 2; ext x; rw [RingHom.comp_apply, RingHom.comp_apply,
      ← IsScalarTower.algebraMap_apply R S L, IsScalarTower.algebraMap_apply R K L]
  have hER : E.localPolynomial R = (WR.map (algebraMap R K)).localPolynomial R := by
    rw [← localPolynomial_change R E J, hJ]
  have hEdR : (twist lq.d E).localPolynomial R = (WRd.map (algebraMap R K)).localPolynomial R := by
    rw [← localPolynomial_twist_change R lq.h2K lq.hd E J, hJ, ← hWRd_K]
  have hWRS_eq : (WR.map (algebraMap R S)).map (algebraMap S L) =
      (WR.map (algebraMap R K)).map (algebraMap K L) := by
    rw [WeierstrassCurve.map_map, WeierstrassCurve.map_map]; congr 1; ext x
    rw [RingHom.comp_apply, RingHom.comp_apply,
      ← IsScalarTower.algebraMap_apply R S L, IsScalarTower.algebraMap_apply R K L]
  have hWRS_ell : ((WR.map (algebraMap R S)).map (algebraMap S L)).IsElliptic := by
    rw [hWRS_eq]; refine ⟨?_⟩; rw [WeierstrassCurve.map_Δ, ← (WR.map (algebraMap R K)).coe_Δ']
    exact (WR.map (algebraMap R K)).Δ'.isUnit.map (algebraMap K L)
  have hWRS_min : ((WR.map (algebraMap R S)).map (algebraMap S L)).IsMinimal S := by
    rw [hWRS_eq]; exact hWRL_min
  rw [hEL, hER, hEdR, localPolynomial_eq_of_isMinimal S (WR.map (algebraMap R S)),
    localPolynomial_eq_of_isMinimal R WR, localPolynomial_eq_of_isMinimal R WRd]
  have hΔ_S : valuation L (IsDiscreteValuationRing.maximalIdeal S)
        (algebraMap S L (WR.map (algebraMap R S)).Δ) =
      valuation K (IsDiscreteValuationRing.maximalIdeal R) (algebraMap R K WR.Δ) := by
    rw [WeierstrassCurve.map_Δ, ← IsScalarTower.algebraMap_apply R S L,
      IsScalarTower.algebraMap_apply R K L, lq.hv, pow_one]
  have hc4_S : valuation L (IsDiscreteValuationRing.maximalIdeal S)
        (algebraMap S L (WR.map (algebraMap R S)).c₄) =
      valuation K (IsDiscreteValuationRing.maximalIdeal R) (algebraMap R K WR.c₄) := by
    rw [WeierstrassCurve.map_c₄, ← IsScalarTower.algebraMap_apply R S L,
      IsScalarTower.algebraMap_apply R K L, lq.hv, pow_one]
  have hΔ_d : valuation K (IsDiscreteValuationRing.maximalIdeal R) (algebraMap R K WRd.Δ) =
      valuation K (IsDiscreteValuationRing.maximalIdeal R) (algebraMap R K WR.Δ) := by
    have : algebraMap R K WRd.Δ = (WRd.map (algebraMap R K)).Δ := (WeierstrassCurve.map_Δ _ _).symm
    rw [this, hWRd_K, twist_Δ lq.h2K, map_mul, map_pow, hd_unit, one_pow, one_mul,
      WeierstrassCurve.map_Δ]
  have hc4_d : valuation K (IsDiscreteValuationRing.maximalIdeal R) (algebraMap R K WRd.c₄) =
      valuation K (IsDiscreteValuationRing.maximalIdeal R) (algebraMap R K WR.c₄) := by
    have : algebraMap R K WRd.c₄ = (WRd.map (algebraMap R K)).c₄ := (WeierstrassCurve.map_c₄ _ _).symm
    rw [this, hWRd_K, twist_c₄ lq.h2K, map_mul, map_pow, hd_unit, one_pow, one_mul,
      WeierstrassCurve.map_c₄]
  rw [hΔ_S, hc4_S, hΔ_d, hc4_d]
  have hWRS_bar : (WR.map (algebraMap R S)).map (residue S) =
      ((WR.map (residue R)).toAffine⁄(ResidueField S)) := by
    change (WR.map (algebraMap R S)).map (residue S) =
      (WR.map (residue R)).map (algebraMap (ResidueField R) (ResidueField S))
    rw [WeierstrassCurve.map_map, WeierstrassCurve.map_map]; congr 1
  have hWR_bar_short : WR.map (residue R) =
      ⟨0, residue R WR.a₂, 0, residue R WR.a₄, residue R WR.a₆⟩ := by
    have h0 : WR.a₁ = 0 ∧ WR.a₃ = 0 := ⟨by rw [hWR_short], by rw [hWR_short]⟩
    ext <;> simp [WeierstrassCurve.map, h0.1, h0.2]
  have hWRd_bar_short : WRd.map (residue R) =
      ⟨0, qb.d * residue R WR.a₂, 0, qb.d ^ 2 * residue R WR.a₄, qb.d ^ 3 * residue R WR.a₆⟩ := by
    ext <;> simp [WRd, qb, WeierstrassCurve.map]
  by_cases hgood : valuation K (IsDiscreteValuationRing.maximalIdeal R) (algebraMap R K WR.Δ) = 1
  · rw [if_pos hgood, if_pos hgood, if_pos hgood]
    have hWbar_ell : (WR.map (residue R)).toAffine.IsElliptic := by
      refine ⟨isUnit_iff_ne_zero.mpr ?_⟩
      rw [WeierstrassCurve.map_Δ, ne_eq, residue_eq_zero_iff]
      intro hmem
      exact ((valuation_lt_one_iff_mem (IsDiscreteValuationRing.maximalIdeal R) WR.Δ).mpr hmem).ne hgood
    have hWbard_ell : (WRd.map (residue R)).toAffine.IsElliptic := by
      refine ⟨isUnit_iff_ne_zero.mpr ?_⟩
      rw [WeierstrassCurve.map_Δ, ne_eq, residue_eq_zero_iff]
      intro hmem
      exact ((valuation_lt_one_iff_mem (IsDiscreteValuationRing.maximalIdeal R) WRd.Δ).mpr hmem).ne
        (hΔ_d.trans hgood)
    have hadd := card_add_twist_odd h2k (residue R WR.a₂) (residue R WR.a₄) (residue R WR.a₆)
      qb.d qb.hd (WR.map (residue R)).toAffine hWR_bar_short
      (WRd.map (residue R)).toAffine hWRd_bar_short
    have hmul := card_point_quadExt_odd h2k qb (residue R WR.a₂) (residue R WR.a₄) (residue R WR.a₆)
      (WR.map (residue R)).toAffine hWR_bar_short
      (WRd.map (residue R)).toAffine hWRd_bar_short
    rw [hWRS_bar, hmul, hf]
    set q : ℤ := (Nat.card (ResidueField R) : ℤ)
    set n₁ : ℤ := (Nat.card (WR.map (residue R)).toAffine.Point : ℤ)
    set n₂ : ℤ := (Nat.card (WRd.map (residue R)).toAffine.Point : ℤ)
    have haddZ : n₁ + n₂ = 2 * (q + 1) := by dsimp only [n₁, n₂, q]; exact_mod_cast hadd
    have hmulZ : ((Nat.card (WR.map (residue R)).toAffine.Point *
        Nat.card (WRd.map (residue R)).toAffine.Point : ℕ) : ℤ) = n₁ * n₂ := by push_cast; rfl
    rw [Nat.cast_pow, hmulZ]
    simp only [sub_comp, add_comp, mul_comp, pow_comp, C_comp, X_comp, one_comp]
    have hc1 : C (q ^ 2 + 1 - n₁ * n₂) = C ((q + 1 - n₁) ^ 2 - 2 * q) := by
      congr 1; linear_combination -n₁ * haddZ
    have hc2 : q + 1 - n₂ = -(q + 1 - n₁) := by linear_combination -haddZ
    rw [hc1, hc2]
    simp only [map_sub, map_add, map_mul, map_pow, map_neg, map_ofNat]
    ring
  · rw [if_neg hgood, if_neg hgood, if_neg hgood]
    by_cases hmult : valuation K (IsDiscreteValuationRing.maximalIdeal R) (algebraMap R K WR.c₄) = 1
    · rw [if_pos hmult, if_pos hmult, if_pos hmult]
      have hΔbar : (WR.map (residue R)).Δ = 0 := by
        rw [WeierstrassCurve.map_Δ, residue_eq_zero_iff]
        exact (valuation_lt_one_iff_mem (IsDiscreteValuationRing.maximalIdeal R) WR.Δ).mp
          (lt_of_le_of_ne (valuation_le_one _ _) hgood)
      have hc4bar : (WR.map (residue R)).c₄ ≠ 0 := by
        rw [WeierstrassCurve.map_c₄, ne_eq, residue_eq_zero_iff]
        intro hmem
        exact ((valuation_lt_one_iff_mem (IsDiscreteValuationRing.maximalIdeal R) WR.c₄).mpr hmem).ne hmult
      have hflips := nodePoly_twist_flips_odd (residue R WR.a₂) (residue R WR.a₄) (residue R WR.a₆)
        qb.d qb.hd (WR.map (residue R)) hWR_bar_short (WRd.map (residue R)) hWRd_bar_short
        hΔbar hc4bar
      have hsplitsL :
          (C ((WR.map (algebraMap R S)).map (residue S)).c₄ * X ^ 2 +
            C (((WR.map (algebraMap R S)).map (residue S)).a₁ *
              ((WR.map (algebraMap R S)).map (residue S)).c₄) * X -
            C (54 * ((WR.map (algebraMap R S)).map (residue S)).b₆ -
              3 * ((WR.map (algebraMap R S)).map (residue S)).b₂ *
                ((WR.map (algebraMap R S)).map (residue S)).b₄ +
              ((WR.map (algebraMap R S)).map (residue S)).a₂ *
                ((WR.map (algebraMap R S)).map (residue S)).c₄)).Splits := by
        rw [hWRS_bar]
        change (C ((WR.map (residue R)).map (algebraMap (ResidueField R) (ResidueField S))).c₄ * X ^ 2 +
          C (((WR.map (residue R)).map (algebraMap (ResidueField R) (ResidueField S))).a₁ *
            ((WR.map (residue R)).map (algebraMap (ResidueField R) (ResidueField S))).c₄) * X -
          C (54 * ((WR.map (residue R)).map (algebraMap (ResidueField R) (ResidueField S))).b₆ -
            3 * ((WR.map (residue R)).map (algebraMap (ResidueField R) (ResidueField S))).b₂ *
              ((WR.map (residue R)).map (algebraMap (ResidueField R) (ResidueField S))).b₄ +
            ((WR.map (residue R)).map (algebraMap (ResidueField R) (ResidueField S))).a₂ *
              ((WR.map (residue R)).map (algebraMap (ResidueField R) (ResidueField S))).c₄)).Splits
        rw [sub_eq_add_neg, ← map_neg]
        have hEq := quad_poly_splits_odd h2k qb
          (WR.map (residue R)).c₄
          ((WR.map (residue R)).a₁ * (WR.map (residue R)).c₄)
          (-(54 * (WR.map (residue R)).b₆ - 3 * (WR.map (residue R)).b₂ * (WR.map (residue R)).b₄ +
            (WR.map (residue R)).a₂ * (WR.map (residue R)).c₄)) hc4bar
        simpa only [WeierstrassCurve.map_c₄, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂,
          WeierstrassCurve.map_b₂, WeierstrassCurve.map_b₄, WeierstrassCurve.map_b₆,
          map_neg, map_add, map_sub, map_mul, map_ofNat] using hEq
      rw [if_pos hsplitsL, hflips]
      by_cases hs : (C (WRd.map (residue R)).c₄ * X ^ 2 +
          C ((WRd.map (residue R)).a₁ * (WRd.map (residue R)).c₄) * X -
          C (54 * (WRd.map (residue R)).b₆ - 3 * (WRd.map (residue R)).b₂ * (WRd.map (residue R)).b₄ +
            (WRd.map (residue R)).a₂ * (WRd.map (residue R)).c₄)).Splits
      · rw [if_neg (not_not.mpr hs), if_pos hs]
        simp only [sub_comp, one_comp, X_comp]; ring
      · rw [if_pos hs, if_neg hs]
        simp only [sub_comp, one_comp, X_comp]; ring
    · rw [if_neg hmult, if_neg hmult, if_neg hmult]
      simp
theorem localPoly_inert_char2 (lq : LocalQuadExt R K S L 1)
    (hF2 : Nat.card (ResidueField R) = 2) (hL4 : Nat.card (ResidueField S) = 4)
    (k : R) (hk_u : IsUnit k) (hd_eq : lq.d = algebraMap R K (1 + 4 * k))
    (E : WeierstrassCurve K) [E.IsElliptic] :
    ((E.map (algebraMap K L)).localPolynomial S).comp (X ^ 2) =
      E.localPolynomial R * (twist lq.d E).localPolynomial R := by
  classical
  have := lq.isLocalHom_RS
  let _ : Algebra (ResidueField R) (ResidueField S) := (residueAlgebraMap lq).toAlgebra
  have hres_comm (x : R) : algebraMap (ResidueField R) (ResidueField S) (residue R x) =
      residue S (algebraMap R S x) := rfl
  have h2_resR : (2 : ResidueField R) = 0 := by
    have hcard : Fintype.card (ResidueField R) = 2 := by rwa [← Nat.card_eq_fintype_card]
    have h01 : ∀ x : ResidueField R, x = 0 ∨ x = 1 := by
      intro x
      have huniv : ({(0 : ResidueField R), 1} : Finset (ResidueField R)) = Finset.univ :=
        Finset.eq_univ_of_card _ (by rw [Finset.card_pair zero_ne_one, hcard])
      have hx : x ∈ ({(0 : ResidueField R), 1} : Finset (ResidueField R)) := by rw [huniv]; exact Finset.mem_univ x
      simpa using hx
    rcases h01 (1 + 1) with h | h
    · linear_combination h
    · exfalso; exact one_ne_zero (add_left_cancel (h.trans (add_zero (1 : ResidueField R)).symm))
  have h2_mem : (2 : R) ∈ IsLocalRing.maximalIdeal R := by
    rw [← residue_eq_zero_iff, map_ofNat]; exact h2_resR
  have hdR_val : valuation K (IsDiscreteValuationRing.maximalIdeal R) lq.d = 1 := by
    rw [hd_eq]
    refine (valuation_eq_one_iff_notMem _).mpr ?_
    change (1 + 4 * k : R) ∉ IsLocalRing.maximalIdeal R
    rw [← residue_eq_zero_iff]
    simp only [map_add, map_one, map_mul, map_ofNat]
    have h4 : (4 : ResidueField R) = 0 := by linear_combination 2 * h2_resR
    rw [h4, zero_mul, add_zero]; exact one_ne_zero
  let ωL : L := (lq.r - 1) / 2
  have hωL_eq : ωL ^ 2 + ωL = algebraMap K L (algebraMap R K k) := by
    dsimp only [ωL]
    have h1 : lq.r ^ 2 = algebraMap K L (algebraMap R K (1 + 4 * k)) := by rw [lq.hr, hd_eq]
    simp only [map_add, map_one, map_mul, map_ofNat] at h1
    field_simp [lq.h2L]
    linear_combination h1
  have hω_le : valuation L (IsDiscreteValuationRing.maximalIdeal S) ωL ≤ 1 := by
    by_contra hgt; push Not at hgt
    have hlt : valuation L (IsDiscreteValuationRing.maximalIdeal S) (ωL ^ 2 + ωL) =
        valuation L (IsDiscreteValuationRing.maximalIdeal S) (ωL ^ 2) := by
      have h1 : valuation L (IsDiscreteValuationRing.maximalIdeal S) ωL <
          valuation L (IsDiscreteValuationRing.maximalIdeal S) (ωL ^ 2) := by
        rw [map_pow, sq]; exact lt_mul_of_one_lt_left (zero_lt_one.trans hgt) hgt
      exact Valuation.map_add_eq_of_lt_left _ h1
    rw [hωL_eq, ← IsScalarTower.algebraMap_apply R K L, IsScalarTower.algebraMap_apply R S L] at hlt
    have hle1 : valuation L (IsDiscreteValuationRing.maximalIdeal S) (algebraMap S L (algebraMap R S k)) ≤ 1 :=
      valuation_le_one _ _
    rw [hlt, map_pow] at hle1
    exact not_le_of_gt (one_lt_pow₀ hgt (by decide : 2 ≠ 0)) hle1
  obtain ⟨ωS, hωS⟩ := IsDiscreteValuationRing.exists_lift_of_le_one hω_le
  have hσ_ωS : lq.σS ωS = -1 - ωS := IsFractionRing.injective S L (by
    rw [lq.algebraMap_σS, map_sub, map_neg, map_one, hωS]
    dsimp only [ωL]
    rw [map_div₀, map_sub, map_one, map_ofNat, lq.hσ_r]
    field_simp [lq.h2L]; ring)
  let θ : S := -ωS
  have hθ : θ + lq.σS θ = 1 := by
    dsimp only [θ]; rw [map_neg, hσ_ωS]; ring
  have hσbar_ne : ∃ x : ResidueField S, lq.σRes x ≠ x := by
    refine ⟨residue S ωS, fun h => ?_⟩
    rw [lq.σRes_residue, hσ_ωS, map_sub, map_neg, map_one] at h
    have h2S : (2 : ResidueField S) = 0 := by
      rw [← map_ofNat (algebraMap (ResidueField R) (ResidueField S)) 2, h2_resR, map_zero]
    have : (-1 : ResidueField S) = 0 := by linear_combination h + residue S ωS * h2S
    exact one_ne_zero (neg_eq_zero.mp this)
  let M := E.minimal R
  let WR := M.integralModel R
  let J := (E.exists_isMinimal R).choose
  have hJ : J • E = WR.map (algebraMap R K) := (baseChange_integralModel_eq R M).symm
  have hWR_ell : (WR.map (algebraMap R K)).IsElliptic := by rw [← hJ]; infer_instance
  have hWR_min : (WR.map (algebraMap R K)).IsMinimal R := by
    rw [← hJ]; exact inferInstanceAs (M.IsMinimal R)
  have h4K : (4 : K) ≠ 0 := by rw [show (4 : K) = 2 * 2 by ring]; exact mul_ne_zero lq.h2K lq.h2K
  let dR : R := 1 + 4 * k
  let WR' : WeierstrassCurve R :=
    ⟨WR.a₁,
     dR * WR.a₂ + k * WR.a₁ ^ 2,
     WR.a₃,
     dR ^ 2 * WR.a₄ + (4 * k + 8 * k ^ 2) * WR.a₁ * WR.a₃,
     dR ^ 3 * WR.a₆ + (3 * k + 12 * k ^ 2 + 16 * k ^ 3) * WR.a₃ ^ 2⟩
  have hWR'_iso :
      (⟨1, 0, algebraMap R K WR.a₁ / 2, algebraMap R K WR.a₃ / 2⟩ : VariableChange K) •
        twist lq.d (WR.map (algebraMap R K)) = WR'.map (algebraMap R K) := by
    ext
    · simp [WR', twist, variableChange_def, WeierstrassCurve.map]
      field_simp [lq.h2K]
    · simp only [WR', dR, hd_eq, twist, variableChange_def, WeierstrassCurve.map,
        WeierstrassCurve.b₂, inv_one, Units.val_one, one_pow, one_mul,
        mul_zero, zero_mul, sub_zero, add_zero, map_add, map_mul, map_pow, map_one, map_ofNat]
      field_simp [lq.h2K, h4K]; ring
    · simp [WR', twist, variableChange_def, WeierstrassCurve.map]
      field_simp [lq.h2K]
    · simp only [WR', dR, hd_eq, twist, variableChange_def, WeierstrassCurve.map,
        WeierstrassCurve.b₄, inv_one, Units.val_one, one_pow, one_mul,
        mul_zero, zero_mul, sub_zero, add_zero, zero_pow (by decide : 2 ≠ 0),
        map_add, map_mul, map_pow, map_one, map_ofNat]
      field_simp [lq.h2K]; ring
    · simp only [WR', dR, hd_eq, twist, variableChange_def, WeierstrassCurve.map,
        WeierstrassCurve.b₆, inv_one, Units.val_one, one_pow, one_mul,
        mul_zero, zero_mul, sub_zero, add_zero, zero_pow (by decide : 2 ≠ 0),
        zero_pow (by decide : 3 ≠ 0), map_add, map_mul, map_pow, map_one, map_ofNat]
      field_simp [lq.h2K, h4K]; ring
  have hWR'_ell : (WR'.map (algebraMap R K)).IsElliptic := by
    rw [← hWR'_iso]; have := twist_isElliptic lq.h2K lq.hd (WR.map (algebraMap R K)); infer_instance
  have hWRL_min : ((WR.map (algebraMap R K)).map (algebraMap K L)).IsMinimal S :=
    lq.isMinimal_baseChange_unramified rfl hσbar_ne θ hθ (WR.map (algebraMap R K))
  have hr0 : lq.r ≠ 0 := fun h0 => lq.hd ((algebraMap K L).injective (by rw [← lq.hr, h0]; simp))
  have hWR'_L_iso :
      ((⟨1, 0, algebraMap K L (algebraMap R K WR.a₁ / 2),
          algebraMap K L (algebraMap R K WR.a₃ / 2)⟩ : VariableChange L) *
       ⟨Units.mk0 lq.r⁻¹ (inv_ne_zero hr0), 0, 0, 0⟩ *
       ⟨1, 0, -algebraMap K L (algebraMap R K WR.a₁) / 2,
          -algebraMap K L (algebraMap R K WR.a₃) / 2⟩) •
        (WR.map (algebraMap R K)).map (algebraMap K L) =
        (WR'.map (algebraMap R K)).map (algebraMap K L) := by
    have hsq_L := twist_isomorphic_of_sq lq.h2L lq.hr hr0 ((WR.map (algebraMap R K)).map (algebraMap K L))
    simp only [WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₃] at hsq_L
    rw [mul_assoc, mul_smul, hsq_L, ← twist_map, ← hWR'_iso, ← map_variableChange]
    congr 1; ext <;> simp [VariableChange.map]
  have hWR'_min : (WR'.map (algebraMap R K)).IsMinimal R := by
    have : IsIntegral R (WR'.map (algebraMap R K)) := ⟨⟨WR', rfl⟩⟩
    let D0 : VariableChange L :=
      ⟨1, 0, algebraMap K L (algebraMap R K WR.a₁ / 2), algebraMap K L (algebraMap R K WR.a₃ / 2)⟩ *
      ⟨Units.mk0 lq.r⁻¹ (inv_ne_zero hr0), 0, 0, 0⟩ *
      ⟨1, 0, -algebraMap K L (algebraMap R K WR.a₁) / 2, -algebraMap K L (algebraMap R K WR.a₃) / 2⟩
    refine isMinimal_of_val_Δ_ge R (WR'.map (algebraMap R K)) fun G hG => ?_
    have hG_S : IsIntegral S ((G.map (algebraMap K L) * D0) •
        (WR.map (algebraMap R K)).map (algebraMap K L)) := by
      rw [mul_smul, hWR'_L_iso, map_variableChange]
      obtain ⟨V, hV⟩ := hG.integral
      refine ⟨⟨V.map (algebraMap R S), ?_⟩⟩
      rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_map,
        show (algebraMap S L).comp (algebraMap R S) = (algebraMap K L).comp (algebraMap R K) by
          ext x; rw [RingHom.comp_apply, RingHom.comp_apply,
            ← IsScalarTower.algebraMap_apply R S L, IsScalarTower.algebraMap_apply R K L],
        ← WeierstrassCurve.map_map]
      exact congrArg (WeierstrassCurve.map · (algebraMap K L)) hV
    have hle := val_Δ_le_of_isMinimal S ((WR.map (algebraMap R K)).map (algebraMap K L))
      (G.map (algebraMap K L) * D0)
    rw [mul_smul, hWR'_L_iso, map_variableChange, WeierstrassCurve.map_Δ,
      WeierstrassCurve.map_Δ, lq.hv, lq.hv, pow_one, pow_one] at hle
    have hΔ' : valuation K (IsDiscreteValuationRing.maximalIdeal R) (WR'.map (algebraMap R K)).Δ =
        valuation K (IsDiscreteValuationRing.maximalIdeal R) (WR.map (algebraMap R K)).Δ := by
      rw [← hWR'_iso, variableChange_Δ, twist_Δ lq.h2K, map_mul, map_mul, map_pow, map_pow, hdR_val]
      simp
    rw [hΔ']; exact hle
  have hEL : (E.map (algebraMap K L)).localPolynomial S =
      ((WR.map (algebraMap R S)).map (algebraMap S L)).localPolynomial S := by
    have : (E.map (algebraMap K L)).IsElliptic := by
      refine ⟨?_⟩; rw [WeierstrassCurve.map_Δ, ← E.coe_Δ']; exact E.Δ'.isUnit.map (algebraMap K L)
    rw [← localPolynomial_change S (E.map (algebraMap K L)) (J.map (algebraMap K L)),
      map_variableChange, hJ, WeierstrassCurve.map_map, WeierstrassCurve.map_map]
    congr 2; ext x; rw [RingHom.comp_apply, RingHom.comp_apply,
      ← IsScalarTower.algebraMap_apply R S L, IsScalarTower.algebraMap_apply R K L]
  have hER : E.localPolynomial R = (WR.map (algebraMap R K)).localPolynomial R := by
    rw [← localPolynomial_change R E J, hJ]
  have hEdR : (twist lq.d E).localPolynomial R = (WR'.map (algebraMap R K)).localPolynomial R := by
    rw [← localPolynomial_twist_change R lq.h2K lq.hd E J, hJ, ← hWR'_iso]
    have := twist_isElliptic lq.h2K lq.hd (WR.map (algebraMap R K))
    rw [localPolynomial_change]
  have hWRS_eq : (WR.map (algebraMap R S)).map (algebraMap S L) =
      (WR.map (algebraMap R K)).map (algebraMap K L) := by
    rw [WeierstrassCurve.map_map, WeierstrassCurve.map_map]; congr 1; ext x
    rw [RingHom.comp_apply, RingHom.comp_apply,
      ← IsScalarTower.algebraMap_apply R S L, IsScalarTower.algebraMap_apply R K L]
  have hWRS_ell : ((WR.map (algebraMap R S)).map (algebraMap S L)).IsElliptic := by
    rw [hWRS_eq]; refine ⟨?_⟩; rw [WeierstrassCurve.map_Δ, ← (WR.map (algebraMap R K)).coe_Δ']
    exact (WR.map (algebraMap R K)).Δ'.isUnit.map (algebraMap K L)
  have hWRS_min : ((WR.map (algebraMap R S)).map (algebraMap S L)).IsMinimal S := by
    rw [hWRS_eq]; exact hWRL_min
  rw [hEL, hER, hEdR, localPolynomial_eq_of_isMinimal S (WR.map (algebraMap R S)),
    localPolynomial_eq_of_isMinimal R WR, localPolynomial_eq_of_isMinimal R WR']
  have hΔ_S : valuation L (IsDiscreteValuationRing.maximalIdeal S)
        (algebraMap S L (WR.map (algebraMap R S)).Δ) =
      valuation K (IsDiscreteValuationRing.maximalIdeal R) (algebraMap R K WR.Δ) := by
    rw [WeierstrassCurve.map_Δ, ← IsScalarTower.algebraMap_apply R S L,
      IsScalarTower.algebraMap_apply R K L, lq.hv, pow_one]
  have hc4_S : valuation L (IsDiscreteValuationRing.maximalIdeal S)
        (algebraMap S L (WR.map (algebraMap R S)).c₄) =
      valuation K (IsDiscreteValuationRing.maximalIdeal R) (algebraMap R K WR.c₄) := by
    rw [WeierstrassCurve.map_c₄, ← IsScalarTower.algebraMap_apply R S L,
      IsScalarTower.algebraMap_apply R K L, lq.hv, pow_one]
  have hΔ_d : valuation K (IsDiscreteValuationRing.maximalIdeal R) (algebraMap R K WR'.Δ) =
      valuation K (IsDiscreteValuationRing.maximalIdeal R) (algebraMap R K WR.Δ) := by
    have : algebraMap R K WR'.Δ = (WR'.map (algebraMap R K)).Δ := (WeierstrassCurve.map_Δ _ _).symm
    rw [this, ← hWR'_iso, variableChange_Δ, twist_Δ lq.h2K, map_mul, map_mul, map_pow, map_pow, hdR_val]
    simp [WeierstrassCurve.map_Δ]
  have hc4_d : valuation K (IsDiscreteValuationRing.maximalIdeal R) (algebraMap R K WR'.c₄) =
      valuation K (IsDiscreteValuationRing.maximalIdeal R) (algebraMap R K WR.c₄) := by
    have : algebraMap R K WR'.c₄ = (WR'.map (algebraMap R K)).c₄ := (WeierstrassCurve.map_c₄ _ _).symm
    rw [this, ← hWR'_iso, variableChange_c₄, twist_c₄ lq.h2K, map_mul, map_mul, map_pow, map_pow, hdR_val]
    simp [WeierstrassCurve.map_c₄]
  rw [hΔ_S, hc4_S, hΔ_d, hc4_d]
  have hk_bar : residue R k = 1 := by
    have hcard : Fintype.card (ResidueField R) = 2 := by rwa [← Nat.card_eq_fintype_card]
    have h01 : ∀ x : ResidueField R, x = 0 ∨ x = 1 := by
      intro x
      have huniv : ({(0 : ResidueField R), 1} : Finset (ResidueField R)) = Finset.univ :=
        Finset.eq_univ_of_card _ (by rw [Finset.card_pair zero_ne_one, hcard])
      have hx : x ∈ ({(0 : ResidueField R), 1} : Finset (ResidueField R)) := by rw [huniv]; exact Finset.mem_univ x
      simpa using hx
    have hne : residue R k ≠ 0 := (residue_eq_zero_iff k).not.mpr (notMem_maximalIdeal.mpr hk_u)
    exact (h01 (residue R k)).resolve_left hne
  have hdR_bar : residue R dR = 1 := by
    dsimp only [dR]; rw [map_add, map_one, map_mul, map_ofNat]
    linear_combination 2 * residue R k * h2_resR
  have hWR'_bar : WR'.map (residue R) =
      ⟨(WR.map (residue R)).a₁, (WR.map (residue R)).a₂ + (WR.map (residue R)).a₁ ^ 2,
       (WR.map (residue R)).a₃, (WR.map (residue R)).a₄,
       (WR.map (residue R)).a₆ + (WR.map (residue R)).a₃ ^ 2⟩ := by
    ext
    · rfl
    · simp only [WR', WeierstrassCurve.map, map_add, map_mul, map_pow, hdR_bar, hk_bar, one_mul]
    · rfl
    · simp only [WR', WeierstrassCurve.map, map_add, map_mul, map_pow, map_ofNat, hdR_bar,
        hk_bar, one_pow, one_mul]
      linear_combination (2 + 4) * residue R WR.a₁ * residue R WR.a₃ * h2_resR
    · simp only [WR', WeierstrassCurve.map, map_add, map_mul, map_pow, map_ofNat, hdR_bar,
        hk_bar, one_pow, one_mul]
      linear_combination (1 + 6 + 8) * residue R WR.a₃ ^ 2 * h2_resR
  have hWRS_bar : (WR.map (algebraMap R S)).map (residue S) =
      ((WR.map (residue R)).toAffine.baseChange (ResidueField S)).toAffine := by
    change (WR.map (algebraMap R S)).map (residue S) =
      (WR.map (residue R)).map (algebraMap (ResidueField R) (ResidueField S))
    rw [WeierstrassCurve.map_map, WeierstrassCurve.map_map]; congr 1
  by_cases hgood : valuation K (IsDiscreteValuationRing.maximalIdeal R) (algebraMap R K WR.Δ) = 1
  · rw [if_pos hgood, if_pos hgood, if_pos hgood]
    have hWbar_ell : (WR.map (residue R)).toAffine.IsElliptic := by
      refine ⟨isUnit_iff_ne_zero.mpr ?_⟩
      rw [WeierstrassCurve.map_Δ, ne_eq, residue_eq_zero_iff]
      intro hmem
      exact ((valuation_lt_one_iff_mem (IsDiscreteValuationRing.maximalIdeal R) WR.Δ).mpr hmem).ne hgood
    obtain ⟨-, hsum6, hprod⟩ := card_point_quadExt_char2 hF2 hL4 (WR.map (residue R)).toAffine
    let W'bar : WeierstrassCurve (ResidueField R) :=
      ⟨(WR.map (residue R)).a₁, (WR.map (residue R)).a₂ + (WR.map (residue R)).a₁ ^ 2,
       (WR.map (residue R)).a₃, (WR.map (residue R)).a₄,
       (WR.map (residue R)).a₆ + (WR.map (residue R)).a₃ ^ 2⟩
    have hWR'_bar' : WR'.map (residue R) = W'bar := hWR'_bar
    rw [hWRS_bar, hWR'_bar', hprod, hF2, hL4]
    set n₁ : ℤ := (Nat.card (WR.map (residue R)).toAffine.Point : ℤ)
    set n₂ : ℤ := (Nat.card W'bar.toAffine.Point : ℤ)
    have haddZ : n₁ + n₂ = 6 := by dsimp only [n₁, n₂]; exact_mod_cast hsum6
    have hmulZ : ((Nat.card (WR.map (residue R)).toAffine.Point *
        Nat.card W'bar.toAffine.Point : ℕ) : ℤ) = n₁ * n₂ := by push_cast; rfl
    rw [hmulZ]
    simp only [Nat.cast_ofNat, sub_comp, add_comp, mul_comp, pow_comp, C_comp, X_comp, one_comp]
    have hc1 : C ((4 : ℤ) + 1 - n₁ * n₂) = C ((3 - n₁) ^ 2 - 4) := by
      congr 1; linear_combination -n₁ * haddZ
    have hc2 : (2 : ℤ) + 1 - n₂ = -(3 - n₁) := by linear_combination -haddZ
    have hc3 : (2 : ℤ) + 1 - n₁ = 3 - n₁ := by ring
    rw [hc1, hc2, hc3]
    simp only [map_sub, map_pow, map_neg, map_ofNat]
    ring
  · rw [if_neg hgood, if_neg hgood, if_neg hgood]
    by_cases hmult : valuation K (IsDiscreteValuationRing.maximalIdeal R) (algebraMap R K WR.c₄) = 1
    · rw [if_pos hmult, if_pos hmult, if_pos hmult]
      have hc4bar : (WR.map (residue R)).c₄ ≠ 0 := by
        rw [WeierstrassCurve.map_c₄, ne_eq, residue_eq_zero_iff]
        intro hmem
        exact ((valuation_lt_one_iff_mem (IsDiscreteValuationRing.maximalIdeal R) WR.c₄).mpr hmem).ne hmult
      have hflips := nodePoly_twist_flips_char2 hF2 (WR.map (residue R)) hc4bar
      have hsplitsL :
          (C ((WR.map (algebraMap R S)).map (residue S)).c₄ * X ^ 2 +
            C (((WR.map (algebraMap R S)).map (residue S)).a₁ *
              ((WR.map (algebraMap R S)).map (residue S)).c₄) * X -
            C (54 * ((WR.map (algebraMap R S)).map (residue S)).b₆ -
              3 * ((WR.map (algebraMap R S)).map (residue S)).b₂ *
                ((WR.map (algebraMap R S)).map (residue S)).b₄ +
              ((WR.map (algebraMap R S)).map (residue S)).a₂ *
                ((WR.map (algebraMap R S)).map (residue S)).c₄)).Splits := by
        rw [hWRS_bar]
        change (C ((WR.map (residue R)).map (algebraMap (ResidueField R) (ResidueField S))).c₄ * X ^ 2 +
          C (((WR.map (residue R)).map (algebraMap (ResidueField R) (ResidueField S))).a₁ *
            ((WR.map (residue R)).map (algebraMap (ResidueField R) (ResidueField S))).c₄) * X -
          C (54 * ((WR.map (residue R)).map (algebraMap (ResidueField R) (ResidueField S))).b₆ -
            3 * ((WR.map (residue R)).map (algebraMap (ResidueField R) (ResidueField S))).b₂ *
              ((WR.map (residue R)).map (algebraMap (ResidueField R) (ResidueField S))).b₄ +
            ((WR.map (residue R)).map (algebraMap (ResidueField R) (ResidueField S))).a₂ *
              ((WR.map (residue R)).map (algebraMap (ResidueField R) (ResidueField S))).c₄)).Splits
        rw [sub_eq_add_neg, ← map_neg]
        have hEq := quad_poly_splits_char2 hF2 hL4
          (WR.map (residue R)).c₄
          ((WR.map (residue R)).a₁ * (WR.map (residue R)).c₄)
          (-(54 * (WR.map (residue R)).b₆ - 3 * (WR.map (residue R)).b₂ * (WR.map (residue R)).b₄ +
            (WR.map (residue R)).a₂ * (WR.map (residue R)).c₄)) hc4bar
        simpa only [WeierstrassCurve.map_c₄, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂,
          WeierstrassCurve.map_b₂, WeierstrassCurve.map_b₄, WeierstrassCurve.map_b₆,
          map_neg, map_add, map_sub, map_mul, map_ofNat] using hEq
      dsimp only at hflips
      rw [if_pos hsplitsL, hWR'_bar, hflips]
      set W'bar : WeierstrassCurve (ResidueField R) :=
        ⟨(WR.map (residue R)).a₁, (WR.map (residue R)).a₂ + (WR.map (residue R)).a₁ ^ 2,
         (WR.map (residue R)).a₃, (WR.map (residue R)).a₄,
         (WR.map (residue R)).a₆ + (WR.map (residue R)).a₃ ^ 2⟩
      by_cases hs : (C W'bar.c₄ * X ^ 2 + C (W'bar.a₁ * W'bar.c₄) * X -
          C (54 * W'bar.b₆ - 3 * W'bar.b₂ * W'bar.b₄ + W'bar.a₂ * W'bar.c₄)).Splits
      · rw [if_neg (not_not.mpr hs), if_pos hs]
        simp only [sub_comp, one_comp, X_comp]; ring
      · rw [if_pos hs, if_neg hs]
        simp only [sub_comp, one_comp, X_comp]; ring
    · rw [if_neg hmult, if_neg hmult, if_neg hmult]
      simp
end InertLocalPoly
end OMA_ArtinQuad_B

namespace OMA_ArtinQuad_B2
open Polynomial WeierstrassCurve WeierstrassCurve.Affine IsLocalRing
  IsDedekindDomain.HeightOneSpectrum OMA_ArtinQuad_A OMA_ArtinQuad_B
private lemma exp_le_exp_iff (a b : ℤ) : WithZero.exp a ≤ WithZero.exp b ↔ a ≤ b :=
  WithZero.coe_le_coe.trans Multiplicative.ofAdd_le
private lemma exp_lt_exp_iff (a b : ℤ) : WithZero.exp a < WithZero.exp b ↔ a < b :=
  WithZero.coe_lt_coe.trans Multiplicative.ofAdd_lt
private lemma exp_le_one_iff (a : ℤ) : WithZero.exp a ≤ (1 : WithZero (Multiplicative ℤ)) ↔ a ≤ 0 := by
  rw [← WithZero.exp_zero, exp_le_exp_iff]
private lemma exp_lt_one_iff (a : ℤ) : WithZero.exp a < (1 : WithZero (Multiplicative ℤ)) ↔ a < 0 := by
  rw [← WithZero.exp_zero, exp_lt_exp_iff]
private lemma c4_cube_sub_c6_sq_eq {A : Type*} [CommRing A] (W : WeierstrassCurve A) :
    W.c₄ ^ 3 - W.c₆ ^ 2 = 1728 * W.Δ := by
  simp only [WeierstrassCurve.c₄, WeierstrassCurve.c₆, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]; ring
private lemma val_map_add_eq_max_of_ne {F Γ₀ : Type*} [Ring F] [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation F Γ₀) {x y : F} (hne : v x ≠ v y) : v (x + y) = max (v x) (v y) := by
  rcases lt_or_gt_of_ne hne with h | h
  · rw [Valuation.map_add_eq_of_lt_right v h, max_eq_right h.le]
  · rw [Valuation.map_add_eq_of_lt_left v h, max_eq_left h.le]
section RamifiedCommon
variable {R K S L : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Field K] [Algebra R K] [IsFractionRing R K]
  [CommRing S] [IsDomain S] [IsDiscreteValuationRing S]
  [Field L] [Algebra S L] [IsFractionRing S L]
  [Algebra R S] [Algebra K L] [Algebra R L] [IsScalarTower R K L] [IsScalarTower R S L]
  [Fintype (ResidueField R)] [Fintype (ResidueField S)]
noncomputable def residueEquiv_ramified (lq : LocalQuadExt R K S L 2)
    (hf : Nat.card (ResidueField S) = Nat.card (ResidueField R)) :
    ResidueField R ≃+* ResidueField S := by
  have := lq.isLocalHom_RS
  let f : ResidueField R →+* ResidueField S := IsLocalRing.ResidueField.map (algebraMap R S)
  have hcard : Fintype.card (ResidueField R) = Fintype.card (ResidueField S) := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hf]
  exact RingEquiv.ofBijective f
    ⟨f.injective, (Finite.injective_iff_surjective_of_equiv (Fintype.equivOfCardEq hcard)).mp f.injective⟩
lemma residueEquiv_ramified_residue (lq : LocalQuadExt R K S L 2)
    (hf : Nat.card (ResidueField S) = Nat.card (ResidueField R)) (x : R) :
    residueEquiv_ramified lq hf (residue R x) = residue S (algebraMap R S x) := rfl
lemma σRes_eq_id_of_ramified (lq : LocalQuadExt R K S L 2)
    (hf : Nat.card (ResidueField S) = Nat.card (ResidueField R)) (x : ResidueField S) :
    lq.σRes x = x := by
  let eRes := residueEquiv_ramified lq hf
  obtain ⟨y, rfl⟩ := eRes.surjective x
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
  change lq.σRes (residue S (algebraMap R S r)) = residue S (algebraMap R S r)
  rw [lq.σRes_residue, lq.σS.commutes]
lemma localPoly_ramified_of_model (lq : LocalQuadExt R K S L 2)
    (hf : Nat.card (ResidueField S) = Nat.card (ResidueField R))
    (E : WeierstrassCurve K) [E.IsElliptic]
    (J : VariableChange K) (WR : WeierstrassCurve R)
    (hJ : J • E = WR.map (algebraMap R K))
    (hgm : valuation K (IsDiscreteValuationRing.maximalIdeal R) (algebraMap R K WR.Δ) = 1 ∨
      valuation K (IsDiscreteValuationRing.maximalIdeal R) (algebraMap R K WR.c₄) = 1) :
    (E.map (algebraMap K L)).localPolynomial S = E.localPolynomial R := by
  classical
  have hWR_ell : (WR.map (algebraMap R K)).IsElliptic := by rw [← hJ]; infer_instance
  have hWR_int : IsIntegral R (WR.map (algebraMap R K)) := ⟨⟨WR, rfl⟩⟩
  have hWR_min : (WR.map (algebraMap R K)).IsMinimal R := by
    rcases hgm with hΔ | hc4
    · exact isMinimal_of_good R (WR.map (algebraMap R K)) (by rwa [WeierstrassCurve.map_Δ])
    · exact isMinimal_of_mult R (WR.map (algebraMap R K)) (by rwa [WeierstrassCurve.map_c₄])
  let WRS : WeierstrassCurve S := WR.map (algebraMap R S)
  have hWRS_eq : WRS.map (algebraMap S L) = (WR.map (algebraMap R K)).map (algebraMap K L) := by
    dsimp only [WRS]
    rw [WeierstrassCurve.map_map, WeierstrassCurve.map_map]
    congr 1; ext x
    rw [RingHom.comp_apply, RingHom.comp_apply, ← IsScalarTower.algebraMap_apply R S L,
      IsScalarTower.algebraMap_apply R K L]
  have hEL_ell : (E.map (algebraMap K L)).IsElliptic := by
    refine ⟨?_⟩; rw [WeierstrassCurve.map_Δ, ← E.coe_Δ']; exact E.Δ'.isUnit.map (algebraMap K L)
  have hWRS_ell : (WRS.map (algebraMap S L)).IsElliptic := by
    rw [hWRS_eq, ← hJ, ← map_variableChange]; infer_instance
  have hWRS_int : IsIntegral S (WRS.map (algebraMap S L)) := ⟨⟨WRS, rfl⟩⟩
  have hΔ_S : valuation L (IsDiscreteValuationRing.maximalIdeal S) (algebraMap S L WRS.Δ) =
      (valuation K (IsDiscreteValuationRing.maximalIdeal R) (algebraMap R K WR.Δ)) ^ 2 := by
    rw [show WRS.Δ = algebraMap R S WR.Δ from WeierstrassCurve.map_Δ _ _,
      ← IsScalarTower.algebraMap_apply R S L, IsScalarTower.algebraMap_apply R K L, lq.hv]
  have hc4_S : valuation L (IsDiscreteValuationRing.maximalIdeal S) (algebraMap S L WRS.c₄) =
      (valuation K (IsDiscreteValuationRing.maximalIdeal R) (algebraMap R K WR.c₄)) ^ 2 := by
    rw [show WRS.c₄ = algebraMap R S WR.c₄ from WeierstrassCurve.map_c₄ _ _,
      ← IsScalarTower.algebraMap_apply R S L, IsScalarTower.algebraMap_apply R K L, lq.hv]
  have hΔ_iff : valuation L (IsDiscreteValuationRing.maximalIdeal S) (algebraMap S L WRS.Δ) = 1 ↔
      valuation K (IsDiscreteValuationRing.maximalIdeal R) (algebraMap R K WR.Δ) = 1 := by
    rw [hΔ_S]; exact pow_eq_one_iff_of_nonneg zero_le (by decide : 2 ≠ 0)
  have hc4_iff : valuation L (IsDiscreteValuationRing.maximalIdeal S) (algebraMap S L WRS.c₄) = 1 ↔
      valuation K (IsDiscreteValuationRing.maximalIdeal R) (algebraMap R K WR.c₄) = 1 := by
    rw [hc4_S]; exact pow_eq_one_iff_of_nonneg zero_le (by decide : 2 ≠ 0)
  have hWRS_min : (WRS.map (algebraMap S L)).IsMinimal S := by
    rcases hgm with hΔ | hc4
    · exact isMinimal_of_good S (WRS.map (algebraMap S L))
        (by rw [WeierstrassCurve.map_Δ]; exact hΔ_iff.mpr hΔ)
    · exact isMinimal_of_mult S (WRS.map (algebraMap S L))
        (by rw [WeierstrassCurve.map_c₄]; exact hc4_iff.mpr hc4)
  have hEL : (E.map (algebraMap K L)).localPolynomial S = (WRS.map (algebraMap S L)).localPolynomial S := by
    rw [← localPolynomial_change S (E.map (algebraMap K L)) (J.map (algebraMap K L)),
      map_variableChange, hJ, hWRS_eq]
  have hER : E.localPolynomial R = (WR.map (algebraMap R K)).localPolynomial R := by
    rw [← localPolynomial_change R E J, hJ]
  rw [hEL, hER, localPolynomial_eq_of_isMinimal S WRS, localPolynomial_eq_of_isMinimal R WR, hf]
  let eRes := residueEquiv_ramified lq hf
  have hWbar : WRS.map (residue S) = (WR.map (residue R)).map eRes.toRingHom := by
    dsimp only [WRS]
    rw [WeierstrassCurve.map_map, WeierstrassCurve.map_map]; congr 1
  by_cases h1 : valuation K (IsDiscreteValuationRing.maximalIdeal R) (algebraMap R K WR.Δ) = 1
  · rw [if_pos (hΔ_iff.mpr h1), if_pos h1]
    have h1' : (WR.map (residue R)).IsElliptic := by
      refine ⟨isUnit_iff_ne_zero.mpr ?_⟩
      rw [WeierstrassCurve.map_Δ, ne_eq, residue_eq_zero_iff]
      intro hmem
      exact ((valuation_lt_one_iff_mem (K := K) (IsDiscreteValuationRing.maximalIdeal R) WR.Δ).mpr hmem).ne h1
    rw [hWbar, card_point_ringEquiv eRes]
  · rw [if_neg (hΔ_iff.not.mpr h1), if_neg h1]
    have hc4 : valuation K (IsDiscreteValuationRing.maximalIdeal R) (algebraMap R K WR.c₄) = 1 :=
      hgm.resolve_left h1
    rw [if_pos (hc4_iff.mpr hc4), if_pos hc4]
    have hsp :
        (C (WRS.map (residue S)).c₄ * X ^ 2 +
          C ((WRS.map (residue S)).a₁ * (WRS.map (residue S)).c₄) * X -
          C (54 * (WRS.map (residue S)).b₆ -
            3 * (WRS.map (residue S)).b₂ * (WRS.map (residue S)).b₄ +
            (WRS.map (residue S)).a₂ * (WRS.map (residue S)).c₄)).Splits ↔
        (C (WR.map (residue R)).c₄ * X ^ 2 +
          C ((WR.map (residue R)).a₁ * (WR.map (residue R)).c₄) * X -
          C (54 * (WR.map (residue R)).b₆ -
            3 * (WR.map (residue R)).b₂ * (WR.map (residue R)).b₄ +
            (WR.map (residue R)).a₂ * (WR.map (residue R)).c₄)).Splits := by
      rw [hWbar]
      set p := C (WR.map (residue R)).c₄ * X ^ 2 +
          C ((WR.map (residue R)).a₁ * (WR.map (residue R)).c₄) * X -
          C (54 * (WR.map (residue R)).b₆ -
            3 * (WR.map (residue R)).b₂ * (WR.map (residue R)).b₄ +
            (WR.map (residue R)).a₂ * (WR.map (residue R)).c₄)
      have hpmap : p.map eRes.toRingHom =
          C ((WR.map (residue R)).map eRes.toRingHom).c₄ * X ^ 2 +
          C (((WR.map (residue R)).map eRes.toRingHom).a₁ * ((WR.map (residue R)).map eRes.toRingHom).c₄) * X -
          C (54 * ((WR.map (residue R)).map eRes.toRingHom).b₆ -
            3 * ((WR.map (residue R)).map eRes.toRingHom).b₂ * ((WR.map (residue R)).map eRes.toRingHom).b₄ +
            ((WR.map (residue R)).map eRes.toRingHom).a₂ * ((WR.map (residue R)).map eRes.toRingHom).c₄) := by
        simp [p, map_ofNat]
      rw [← hpmap]
      exact ⟨fun h => by
        have := h.map eRes.symm.toRingHom
        rwa [Polynomial.map_map, show eRes.symm.toRingHom.comp eRes.toRingHom = RingHom.id _ by ext x; simp,
          Polynomial.map_id] at this,
        fun h => h.map eRes.toRingHom⟩
    rw [if_congr hsp rfl rfl]
lemma localPolynomial_twist_twist (R : Type*) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (h2 : (2 : K) ≠ 0) {d : K} (hd : d ≠ 0)
    (E : WeierstrassCurve K) [E.IsElliptic] :
    (twist d (twist d E)).localPolynomial R = E.localPolynomial R := by
  have h4 : (4 : K) ≠ 0 := by rw [show (4 : K) = 2 * 2 by ring]; exact mul_ne_zero h2 h2
  have htw2 : twist d (twist d E) = twist (d ^ 2) E := by
    ext
    · simp [twist]
    · simp only [twist, WeierstrassCurve.b₂, zero_pow (by decide : 2 ≠ 0), zero_add]
      field_simp [h2, h4]
    · simp [twist]
    · simp only [twist, WeierstrassCurve.b₄, zero_mul, add_zero]
      field_simp [h2]
    · simp only [twist, WeierstrassCurve.b₆, zero_pow (by decide : 2 ≠ 0), zero_add]
      field_simp [h2, h4]
  rw [htw2]
  exact localPolynomial_twist_of_isSquare R h2 (pow_ne_zero 2 hd) ⟨d, sq d⟩ E
omit [Fintype (ResidueField R)] [Fintype (ResidueField S)] in
lemma localPolynomial_twist_baseChange (lq : LocalQuadExt R K S L 2)
    (E : WeierstrassCurve K) [E.IsElliptic] :
    ((twist lq.d E).map (algebraMap K L)).localPolynomial S =
      (E.map (algebraMap K L)).localPolynomial S := by
  have hEL_ell : (E.map (algebraMap K L)).IsElliptic := by
    refine ⟨?_⟩; rw [WeierstrassCurve.map_Δ, ← E.coe_Δ']; exact E.Δ'.isUnit.map (algebraMap K L)
  have hr0 : lq.r ≠ 0 := fun h0 => lq.hd ((algebraMap K L).injective (by rw [← lq.hr, h0]; simp))
  rw [twist_map, ← twist_isomorphic_of_sq lq.h2L lq.hr hr0 (E.map (algebraMap K L)),
    localPolynomial_change]
lemma localPoly_ramified_of_exclusivity_and_descent (lq : LocalQuadExt R K S L 2)
    (hf : Nat.card (ResidueField S) = Nat.card (ResidueField R))
    (hexcl : ∀ (F : WeierstrassCurve K) [F.IsElliptic],
      (∃ (J : VariableChange K) (WR : WeierstrassCurve R),
        J • F = WR.map (algebraMap R K) ∧
        (valuation K (IsDiscreteValuationRing.maximalIdeal R) (algebraMap R K WR.Δ) = 1 ∨
         valuation K (IsDiscreteValuationRing.maximalIdeal R) (algebraMap R K WR.c₄) = 1)) →
      (twist lq.d F).localPolynomial R = 1)
    (hdesc : ∀ (F : WeierstrassCurve K) [F.IsElliptic],
      (valuation L (IsDiscreteValuationRing.maximalIdeal S) ((F.map (algebraMap K L)).minimal S).Δ = 1 ∨
       valuation L (IsDiscreteValuationRing.maximalIdeal S) ((F.map (algebraMap K L)).minimal S).c₄ = 1) →
      (∃ (J : VariableChange K) (WR : WeierstrassCurve R),
        J • F = WR.map (algebraMap R K) ∧
        (valuation K (IsDiscreteValuationRing.maximalIdeal R) (algebraMap R K WR.Δ) = 1 ∨
         valuation K (IsDiscreteValuationRing.maximalIdeal R) (algebraMap R K WR.c₄) = 1)) ∨
      (∃ (J : VariableChange K) (WR : WeierstrassCurve R),
        J • twist lq.d F = WR.map (algebraMap R K) ∧
        (valuation K (IsDiscreteValuationRing.maximalIdeal R) (algebraMap R K WR.Δ) = 1 ∨
         valuation K (IsDiscreteValuationRing.maximalIdeal R) (algebraMap R K WR.c₄) = 1)))
    (E : WeierstrassCurve K) [E.IsElliptic] :
    (E.map (algebraMap K L)).localPolynomial S =
      E.localPolynomial R * (twist lq.d E).localPolynomial R := by
  classical
  have hEL_ell : (E.map (algebraMap K L)).IsElliptic := by
    refine ⟨?_⟩; rw [WeierstrassCurve.map_Δ, ← E.coe_Δ']; exact E.Δ'.isUnit.map (algebraMap K L)
  have hEd_ell : (twist lq.d E).IsElliptic := twist_isElliptic lq.h2K lq.hd E
  by_cases hgmL :
      valuation L (IsDiscreteValuationRing.maximalIdeal S) ((E.map (algebraMap K L)).minimal S).Δ = 1 ∨
      valuation L (IsDiscreteValuationRing.maximalIdeal S) ((E.map (algebraMap K L)).minimal S).c₄ = 1
  · rcases hdesc E hgmL with ⟨J, WR, hJ, hgm⟩ | ⟨J, WR, hJ, hgm⟩
    · rw [localPoly_ramified_of_model lq hf E J WR hJ hgm, hexcl E ⟨J, WR, hJ, hgm⟩, mul_one]
    · rw [← localPolynomial_twist_baseChange lq E,
        localPoly_ramified_of_model lq hf (twist lq.d E) J WR hJ hgm,
        ← localPolynomial_twist_twist R lq.h2K lq.hd E,
        hexcl (twist lq.d E) ⟨J, WR, hJ, hgm⟩, one_mul]
  ·
    have hadd_of (F : WeierstrassCurve K) [F.IsElliptic]
        (hFL : ¬ (valuation L (IsDiscreteValuationRing.maximalIdeal S) ((F.map (algebraMap K L)).minimal S).Δ = 1 ∨
          valuation L (IsDiscreteValuationRing.maximalIdeal S) ((F.map (algebraMap K L)).minimal S).c₄ = 1)) :
        F.localPolynomial R = 1 := by
      let M := F.minimal R
      let MI := M.integralModel R
      let J := (F.exists_isMinimal R).choose
      have hJ : J • F = MI.map (algebraMap R K) := (baseChange_integralModel_eq R M).symm
      have hMI_ell : (MI.map (algebraMap R K)).IsElliptic := by rw [← hJ]; infer_instance
      have hMI_min : (MI.map (algebraMap R K)).IsMinimal R := by rw [← hJ]; exact inferInstanceAs (M.IsMinimal R)
      have hnot_gm : ¬ (valuation K (IsDiscreteValuationRing.maximalIdeal R) (algebraMap R K MI.Δ) = 1 ∨
          valuation K (IsDiscreteValuationRing.maximalIdeal R) (algebraMap R K MI.c₄) = 1) := by
        intro hgm
        let WRS := MI.map (algebraMap R S)
        have hWRS_eq : WRS.map (algebraMap S L) = (MI.map (algebraMap R K)).map (algebraMap K L) := by
          dsimp only [WRS]; rw [WeierstrassCurve.map_map, WeierstrassCurve.map_map]
          congr 1; ext x; rw [RingHom.comp_apply, RingHom.comp_apply,
            ← IsScalarTower.algebraMap_apply R S L, IsScalarTower.algebraMap_apply R K L]
        have hFL_ell : (F.map (algebraMap K L)).IsElliptic := by
          refine ⟨?_⟩; rw [WeierstrassCurve.map_Δ, ← F.coe_Δ']; exact F.Δ'.isUnit.map (algebraMap K L)
        have hWRS_ell : (WRS.map (algebraMap S L)).IsElliptic := by
          rw [hWRS_eq, ← hJ, ← map_variableChange]; infer_instance
        have hWRS_int : IsIntegral S (WRS.map (algebraMap S L)) := ⟨⟨WRS, rfl⟩⟩
        have hΔ_S : valuation L (IsDiscreteValuationRing.maximalIdeal S) (WRS.map (algebraMap S L)).Δ = 1 ↔
            valuation K (IsDiscreteValuationRing.maximalIdeal R) (algebraMap R K MI.Δ) = 1 := by
          rw [WeierstrassCurve.map_Δ, show WRS.Δ = algebraMap R S MI.Δ from WeierstrassCurve.map_Δ _ _,
            ← IsScalarTower.algebraMap_apply R S L, IsScalarTower.algebraMap_apply R K L, lq.hv]
          exact pow_eq_one_iff_of_nonneg zero_le (by decide : 2 ≠ 0)
        have hc4_S : valuation L (IsDiscreteValuationRing.maximalIdeal S) (WRS.map (algebraMap S L)).c₄ = 1 ↔
            valuation K (IsDiscreteValuationRing.maximalIdeal R) (algebraMap R K MI.c₄) = 1 := by
          rw [WeierstrassCurve.map_c₄, show WRS.c₄ = algebraMap R S MI.c₄ from WeierstrassCurve.map_c₄ _ _,
            ← IsScalarTower.algebraMap_apply R S L, IsScalarTower.algebraMap_apply R K L, lq.hv]
          exact pow_eq_one_iff_of_nonneg zero_le (by decide : 2 ≠ 0)
        have hWRS_min : (WRS.map (algebraMap S L)).IsMinimal S := by
          rcases hgm with hΔ | hc4
          · exact isMinimal_of_good S _ (hΔ_S.mpr hΔ)
          · exact isMinimal_of_mult S _ (hc4_S.mpr hc4)
        let ML := (F.map (algebraMap K L)).minimal S
        let D : VariableChange L := ((F.map (algebraMap K L)).exists_isMinimal S).choose *
          (J.map (algebraMap K L))⁻¹
        have hD : D • (WRS.map (algebraMap S L)) = ML := by
          dsimp only [D]
          rw [mul_smul, hWRS_eq, ← hJ, ← map_variableChange, inv_smul_smul]; rfl
        have hDi : D⁻¹ • ML = WRS.map (algebraMap S L) := by rw [← hD, inv_smul_smul]
        have : IsIntegral S (D • WRS.map (algebraMap S L)) := hD ▸ inferInstance
        have : IsIntegral S (D⁻¹ • ML) := hDi ▸ hWRS_int
        have hΔD : valuation L (IsDiscreteValuationRing.maximalIdeal S) (D • WRS.map (algebraMap S L)).Δ =
            valuation L (IsDiscreteValuationRing.maximalIdeal S) (WRS.map (algebraMap S L)).Δ :=
          le_antisymm (val_Δ_le_of_isMinimal S _ D)
            (by simpa only [hDi, hD] using val_Δ_le_of_isMinimal S ML D⁻¹)
        have hu1 : valuation L (IsDiscreteValuationRing.maximalIdeal S) (D.u : L) = 1 := by
          rw [variableChange_Δ, map_mul, map_pow] at hΔD
          have hp : valuation L (IsDiscreteValuationRing.maximalIdeal S) ((D.u⁻¹ : Lˣ) : L) ^ 12 = 1 :=
            mul_right_cancel₀ ((_root_.map_ne_zero _).mpr (WRS.map (algebraMap S L)).isUnit_Δ.ne_zero) (by simpa using hΔD)
          simpa [Units.val_inv_eq_inv_val] using
            (pow_eq_one_iff_of_nonneg zero_le (by decide : 12 ≠ 0)).mp hp
        have hΔ_ML : valuation L (IsDiscreteValuationRing.maximalIdeal S) ML.Δ =
            valuation L (IsDiscreteValuationRing.maximalIdeal S) (WRS.map (algebraMap S L)).Δ :=
          hD ▸ hΔD
        have hc4_ML : valuation L (IsDiscreteValuationRing.maximalIdeal S) ML.c₄ =
            valuation L (IsDiscreteValuationRing.maximalIdeal S) (WRS.map (algebraMap S L)).c₄ := by
          rw [← hD, variableChange_c₄, map_mul, map_pow]
          simp [Units.val_inv_eq_inv_val, hu1]
        apply hFL
        rcases hgm with hΔ | hc4
        · exact Or.inl (hΔ_ML.trans (hΔ_S.mpr hΔ))
        · exact Or.inr (hc4_ML.trans (hc4_S.mpr hc4))
      rw [← localPolynomial_change R F J, hJ, localPolynomial_eq_of_isMinimal R MI]
      push Not at hnot_gm
      rw [if_neg hnot_gm.1, if_neg hnot_gm.2]
    have hEL1 : (E.map (algebraMap K L)).localPolynomial S = 1 := by
      let ML := (E.map (algebraMap K L)).minimal S
      let MLI := ML.integralModel S
      let JL := ((E.map (algebraMap K L)).exists_isMinimal S).choose
      have hJL : JL • E.map (algebraMap K L) = MLI.map (algebraMap S L) := (baseChange_integralModel_eq S ML).symm
      have hMLI_ell : (MLI.map (algebraMap S L)).IsElliptic := by rw [← hJL]; infer_instance
      have hMLI_min : (MLI.map (algebraMap S L)).IsMinimal S := by rw [← hJL]; exact inferInstanceAs (ML.IsMinimal S)
      rw [← localPolynomial_change S (E.map (algebraMap K L)) JL, hJL, localPolynomial_eq_of_isMinimal S MLI]
      have hΔ_eq : algebraMap S L MLI.Δ = ML.Δ := by
        rw [← WeierstrassCurve.map_Δ, ← hJL]; rfl
      have hc4_eq : algebraMap S L MLI.c₄ = ML.c₄ := by
        rw [← WeierstrassCurve.map_c₄, ← hJL]; rfl
      rw [hΔ_eq, hc4_eq]
      push Not at hgmL
      rw [if_neg hgmL.1, if_neg hgmL.2]
    have hgmL_tw : ¬ (valuation L (IsDiscreteValuationRing.maximalIdeal S) (((twist lq.d E).map (algebraMap K L)).minimal S).Δ = 1 ∨
        valuation L (IsDiscreteValuationRing.maximalIdeal S) (((twist lq.d E).map (algebraMap K L)).minimal S).c₄ = 1) := by
      intro htw
      have hr0 : lq.r ≠ 0 := fun h0 => lq.hd ((algebraMap K L).injective (by rw [← lq.hr, h0]; simp))
      let M1 := (E.map (algebraMap K L)).minimal S
      let M2 := ((twist lq.d E).map (algebraMap K L)).minimal S
      let D_tw : VariableChange L :=
        ⟨Units.mk0 lq.r⁻¹ (inv_ne_zero hr0), 0, 0, 0⟩ *
        ⟨1, 0, -(E.map (algebraMap K L)).a₁ / 2, -(E.map (algebraMap K L)).a₃ / 2⟩
      have htw_iso : D_tw • E.map (algebraMap K L) = (twist lq.d E).map (algebraMap K L) := by
        rw [twist_map]; exact twist_isomorphic_of_sq lq.h2L lq.hr hr0 _
      let D : VariableChange L :=
        (((twist lq.d E).map (algebraMap K L)).exists_isMinimal S).choose * D_tw *
        (((E.map (algebraMap K L)).exists_isMinimal S).choose)⁻¹
      have hD : D • M1 = M2 := by
        dsimp only [D]; rw [mul_smul, mul_smul,
          show (((E.map (algebraMap K L)).exists_isMinimal S).choose)⁻¹ • M1 = E.map (algebraMap K L) from
            inv_smul_smul _ _, htw_iso]; rfl
      have hDi : D⁻¹ • M2 = M1 := by rw [← hD, inv_smul_smul]
      have : IsIntegral S (D • M1) := hD ▸ inferInstance
      have : IsIntegral S (D⁻¹ • M2) := hDi ▸ inferInstance
      have hΔD : valuation L (IsDiscreteValuationRing.maximalIdeal S) (D • M1).Δ =
          valuation L (IsDiscreteValuationRing.maximalIdeal S) M1.Δ :=
        le_antisymm (val_Δ_le_of_isMinimal S M1 D)
          (by simpa only [hDi, hD] using val_Δ_le_of_isMinimal S M2 D⁻¹)
      have hu1 : valuation L (IsDiscreteValuationRing.maximalIdeal S) (D.u : L) = 1 := by
        rw [variableChange_Δ, map_mul, map_pow] at hΔD
        have : M1.IsElliptic := by
          rw [show M1 = (((E.map (algebraMap K L)).exists_isMinimal S).choose) • E.map (algebraMap K L) from rfl]
          infer_instance
        have hp : valuation L (IsDiscreteValuationRing.maximalIdeal S) ((D.u⁻¹ : Lˣ) : L) ^ 12 = 1 :=
          mul_right_cancel₀ ((_root_.map_ne_zero _).mpr M1.isUnit_Δ.ne_zero) (by simpa using hΔD)
        simpa [Units.val_inv_eq_inv_val] using
          (pow_eq_one_iff_of_nonneg zero_le (by decide : 12 ≠ 0)).mp hp
      have hΔ12 : valuation L (IsDiscreteValuationRing.maximalIdeal S) M2.Δ =
          valuation L (IsDiscreteValuationRing.maximalIdeal S) M1.Δ := hD ▸ hΔD
      have hc412 : valuation L (IsDiscreteValuationRing.maximalIdeal S) M2.c₄ =
          valuation L (IsDiscreteValuationRing.maximalIdeal S) M1.c₄ := by
        rw [← hD, variableChange_c₄, map_mul, map_pow]; simp [Units.val_inv_eq_inv_val, hu1]
      apply hgmL; rwa [← hΔ12, ← hc412]
    rw [hEL1, hadd_of E hgmL, hadd_of (twist lq.d E) hgmL_tw, mul_one]
lemma localPoly_twist_eq_one_of_odd_val {R K : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    (h2K : (2 : K) ≠ 0) {d : K}
    (hd_val : valuation K (IsDiscreteValuationRing.maximalIdeal R) d =
      WithZero.exp (-1 : ℤ))
    (E : WeierstrassCurve K) [E.IsElliptic]
    (hgm : ∃ (J : VariableChange K) (WR : WeierstrassCurve R),
      J • E = WR.map (algebraMap R K) ∧
      (valuation K (IsDiscreteValuationRing.maximalIdeal R) (algebraMap R K WR.Δ) = 1 ∨
       valuation K (IsDiscreteValuationRing.maximalIdeal R) (algebraMap R K WR.c₄) = 1)) :
    (twist d E).localPolynomial R = 1 := by
  classical
  have hd0 : d ≠ 0 := by
    intro h0; rw [h0, map_zero] at hd_val; exact WithZero.zero_ne_coe hd_val
  have hEd_ell : (twist d E).IsElliptic := twist_isElliptic h2K hd0 E
  obtain ⟨J, WR, hJ, hgmWR⟩ := hgm
  let M' := (twist d E).minimal R
  let M'I := M'.integralModel R
  let J' := ((twist d E).exists_isMinimal R).choose
  have hJ' : J' • twist d E = M'I.map (algebraMap R K) := (baseChange_integralModel_eq R M').symm
  have hM'I_ell : (M'I.map (algebraMap R K)).IsElliptic := by rw [← hJ']; infer_instance
  have hM'I_min : (M'I.map (algebraMap R K)).IsMinimal R := by
    rw [← hJ']; exact inferInstanceAs (M'.IsMinimal R)
  obtain ⟨DJ, hDJ⟩ := twist_variableChange h2K d E J
  let D : VariableChange K := J' * DJ⁻¹
  have hD : D • twist d (WR.map (algebraMap R K)) = M'I.map (algebraMap R K) := by
    dsimp only [D]
    rw [mul_smul, ← hJ, show DJ⁻¹ • twist d (J • E) = twist d E by rw [← hDJ, inv_smul_smul], hJ']
  have hu_ne : valuation K (IsDiscreteValuationRing.maximalIdeal R) ((D.u⁻¹ : Kˣ) : K) ≠ 0 :=
    (_root_.map_ne_zero _).mpr D.u⁻¹.ne_zero
  obtain ⟨m, hm⟩ := WithZero.ne_zero_iff_exists.mp hu_ne
  let k : ℤ := Multiplicative.toAdd m
  have hu_eq : valuation K (IsDiscreteValuationRing.maximalIdeal R) ((D.u⁻¹ : Kˣ) : K) =
      WithZero.exp k := by
    rw [← hm]; rfl
  have hΔ_eq : valuation K (IsDiscreteValuationRing.maximalIdeal R) (algebraMap R K M'I.Δ) =
      WithZero.exp (12 * k - 6) *
        valuation K (IsDiscreteValuationRing.maximalIdeal R) (algebraMap R K WR.Δ) := by
    have h1 := congrArg (fun V => valuation K (IsDiscreteValuationRing.maximalIdeal R) V.Δ) hD
    rw [variableChange_Δ, twist_Δ h2K, map_mul, map_mul, map_pow, map_pow, hu_eq, hd_val,
      WeierstrassCurve.map_Δ, WeierstrassCurve.map_Δ] at h1
    have hpow : WithZero.exp k ^ 12 * WithZero.exp (-1 : ℤ) ^ 6 = WithZero.exp (12 * k - 6) := by
      rw [← WithZero.exp_nsmul, ← WithZero.exp_nsmul, ← WithZero.exp_add]
      congr 1
    rw [← h1, ← mul_assoc, hpow]
  have hc4_eq : valuation K (IsDiscreteValuationRing.maximalIdeal R) (algebraMap R K M'I.c₄) =
      WithZero.exp (4 * k - 2) *
        valuation K (IsDiscreteValuationRing.maximalIdeal R) (algebraMap R K WR.c₄) := by
    have h1 := congrArg (fun V => valuation K (IsDiscreteValuationRing.maximalIdeal R) V.c₄) hD
    rw [variableChange_c₄, twist_c₄ h2K, map_mul, map_mul, map_pow, map_pow, hu_eq, hd_val,
      WeierstrassCurve.map_c₄, WeierstrassCurve.map_c₄] at h1
    have hpow : WithZero.exp k ^ 4 * WithZero.exp (-1 : ℤ) ^ 2 = WithZero.exp (4 * k - 2) := by
      rw [← WithZero.exp_nsmul, ← WithZero.exp_nsmul, ← WithZero.exp_add]
      congr 1
    rw [← h1, ← mul_assoc, hpow]
  have hM'Δ_le : valuation K (IsDiscreteValuationRing.maximalIdeal R) (algebraMap R K M'I.Δ) ≤ 1 :=
    valuation_le_one _ _
  have hM'c4_le : valuation K (IsDiscreteValuationRing.maximalIdeal R) (algebraMap R K M'I.c₄) ≤ 1 :=
    valuation_le_one _ _
  have hWRΔ_le : valuation K (IsDiscreteValuationRing.maximalIdeal R) (algebraMap R K WR.Δ) ≤ 1 :=
    valuation_le_one _ _
  have hWRc4_le : valuation K (IsDiscreteValuationRing.maximalIdeal R) (algebraMap R K WR.c₄) ≤ 1 :=
    valuation_le_one _ _
  have hk_le : k ≤ 0 := by
    rcases hgmWR with hΔ | hc4
    · rw [hΔ_eq, hΔ, mul_one, exp_le_one_iff] at hM'Δ_le; omega
    · rw [hc4_eq, hc4, mul_one, exp_le_one_iff] at hM'c4_le; omega
  have hΔ_lt : valuation K (IsDiscreteValuationRing.maximalIdeal R) (algebraMap R K M'I.Δ) < 1 := by
    rw [hΔ_eq]
    calc WithZero.exp (12 * k - 6) *
            valuation K (IsDiscreteValuationRing.maximalIdeal R) (algebraMap R K WR.Δ)
        ≤ WithZero.exp (12 * k - 6) * 1 := mul_le_mul_of_nonneg_left hWRΔ_le zero_le
      _ = WithZero.exp (12 * k - 6) := mul_one _
      _ < 1 := (exp_lt_one_iff _).mpr (by omega)
  have hc4_lt : valuation K (IsDiscreteValuationRing.maximalIdeal R) (algebraMap R K M'I.c₄) < 1 := by
    rw [hc4_eq]
    calc WithZero.exp (4 * k - 2) *
            valuation K (IsDiscreteValuationRing.maximalIdeal R) (algebraMap R K WR.c₄)
        ≤ WithZero.exp (4 * k - 2) * 1 := mul_le_mul_of_nonneg_left hWRc4_le zero_le
      _ = WithZero.exp (4 * k - 2) := mul_one _
      _ < 1 := (exp_lt_one_iff _).mpr (by omega)
  rw [← localPolynomial_change R (twist d E) J', hJ', localPolynomial_eq_of_isMinimal R M'I,
    if_neg hΔ_lt.ne, if_neg hc4_lt.ne]
end RamifiedCommon
section RamifiedOdd
variable {R K S L : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Field K] [Algebra R K] [IsFractionRing R K]
  [CommRing S] [IsDomain S] [IsDiscreteValuationRing S]
  [Field L] [Algebra S L] [IsFractionRing S L]
  [Algebra R S] [Algebra K L] [Algebra R L] [IsScalarTower R K L] [IsScalarTower R S L]
  [Fintype (ResidueField R)] [Fintype (ResidueField S)]
omit [Fintype (ResidueField R)] [Fintype (ResidueField S)] in
private lemma ramified_odd_descend_of_res_eq_one (lq : LocalQuadExt R K S L 2)
    (h2kS : (2 : ResidueField S) ≠ 0) (θ : S) (hθ : θ + lq.σS θ = 1)
    (F : WeierstrassCurve K) (MI : WeierstrassCurve S)
    (hgm_MI : valuation L (IsDiscreteValuationRing.maximalIdeal S) (MI.map (algebraMap S L)).Δ = 1 ∨
      valuation L (IsDiscreteValuationRing.maximalIdeal S) (MI.map (algebraMap S L)).c₄ = 1)
    (C : VariableChange L) (hC : C • F.map (algebraMap K L) = MI.map (algebraMap S L))
    (φS : VariableChange S) (hφS_map : φS.map (algebraMap S L) = C * (C.map lq.σ.toRingHom)⁻¹)
    (hφS_coc : φS.u * Units.map lq.σS.toMonoidHom φS.u = 1)
    (hres1 : residue S (φS.u : S) = 1) :
    ∃ (J : VariableChange K) (WR : WeierstrassCurve R),
      J • F = WR.map (algebraMap R K) ∧
      (valuation K (IsDiscreteValuationRing.maximalIdeal R) (algebraMap R K WR.Δ) = 1 ∨
       valuation K (IsDiscreteValuationRing.maximalIdeal R) (algebraMap R K WR.c₄) = 1) := by
  let w : S := 1 + (φS.u : S)
  have hw_u : IsUnit w := by
    rw [← notMem_maximalIdeal, ← residue_eq_zero_iff]
    dsimp only [w]; rw [map_add, map_one, hres1, one_add_one_eq_two]
    exact h2kS
  let wU : Sˣ := hw_u.unit
  have hσw : lq.σS (wU : S) = (φS.u⁻¹ : Sˣ) * (wU : S) := by
    have hinv : lq.σS (φS.u : S) = (φS.u⁻¹ : Sˣ) := by
      have h1 : (φS.u : S) * lq.σS (φS.u : S) = 1 := by
        simpa [Units.val_mul] using congrArg Units.val hφS_coc
      apply mul_left_cancel₀ φS.u.isUnit.ne_zero
      rw [h1, Units.mul_inv]
    change lq.σS (1 + (φS.u : S)) = (φS.u⁻¹ : Sˣ) * (1 + (φS.u : S))
    rw [map_add, map_one, hinv, mul_add, mul_one, Units.inv_mul, add_comm]
  have hv : φS.u = (wU⁻¹)⁻¹ * Units.map lq.σS.toMonoidHom (wU⁻¹) := by
    apply Units.ext
    rw [inv_inv, Units.val_mul, map_inv]
    have hσwU : (Units.map lq.σS.toMonoidHom wU : S) = (φS.u⁻¹ : Sˣ) * (wU : S) := hσw
    have hσw_ne : (Units.map lq.σS.toMonoidHom wU : S) ≠ 0 := (Units.map lq.σS.toMonoidHom wU).isUnit.ne_zero
    apply mul_right_cancel₀ hσw_ne
    rw [mul_assoc, Units.inv_mul, mul_one, hσwU, ← mul_assoc, Units.mul_inv, one_mul]
  obtain ⟨B, C₀, W₀, hC₀, hW₀_S⟩ :=
    lq.galois_descent_variableChange F MI C hC φS hφS_map wU⁻¹ hv θ hθ
  refine ⟨C₀, W₀, hC₀, ?_⟩
  have hBu : valuation L (IsDiscreteValuationRing.maximalIdeal S)
      (((B.map (algebraMap S L)).u⁻¹ : Lˣ) : L) = 1 := by
    change valuation L (IsDiscreteValuationRing.maximalIdeal S) (algebraMap S L (B.u⁻¹ : Sˣ)) = 1
    exact (valuation_eq_one_iff_notMem _).mpr (notMem_maximalIdeal.mpr B.u⁻¹.isUnit)
  have hΔ_eq : valuation L (IsDiscreteValuationRing.maximalIdeal S) (algebraMap K L (algebraMap R K W₀.Δ)) =
      valuation L (IsDiscreteValuationRing.maximalIdeal S) (MI.map (algebraMap S L)).Δ := by
    rw [← IsScalarTower.algebraMap_apply R K L, IsScalarTower.algebraMap_apply R S L,
      ← WeierstrassCurve.map_Δ, ← WeierstrassCurve.map_Δ, hW₀_S, ← map_variableChange,
      variableChange_Δ, map_mul, map_pow, hBu, one_pow, one_mul]
  have hc4_eq : valuation L (IsDiscreteValuationRing.maximalIdeal S) (algebraMap K L (algebraMap R K W₀.c₄)) =
      valuation L (IsDiscreteValuationRing.maximalIdeal S) (MI.map (algebraMap S L)).c₄ := by
    rw [← IsScalarTower.algebraMap_apply R K L, IsScalarTower.algebraMap_apply R S L,
      ← WeierstrassCurve.map_c₄, ← WeierstrassCurve.map_c₄, hW₀_S, ← map_variableChange,
      variableChange_c₄, map_mul, map_pow, hBu, one_pow, one_mul]
  rcases hgm_MI with hΔ | hc4
  · left; exact (lq.val_eq_one_iff_K _).mp (hΔ_eq.trans hΔ)
  · right; exact (lq.val_eq_one_iff_K _).mp (hc4_eq.trans hc4)
theorem localPoly_ramified_odd (lq : LocalQuadExt R K S L 2)
    (h2k : (2 : ResidueField R) ≠ 0)
    (hd_val : valuation K (IsDiscreteValuationRing.maximalIdeal R) lq.d =
      WithZero.exp (-1 : ℤ))
    (hf : Nat.card (ResidueField S) = Nat.card (ResidueField R))
    (E : WeierstrassCurve K) [E.IsElliptic] :
    (E.map (algebraMap K L)).localPolynomial S =
      E.localPolynomial R * (twist lq.d E).localPolynomial R := by
  refine localPoly_ramified_of_exclusivity_and_descent lq hf
    (fun F _ hgm => localPoly_twist_eq_one_of_odd_val lq.h2K hd_val F hgm)
    (fun F _ hgmL => ?_) E
  have h2R_unit : IsUnit (2 : R) := by
    rw [← notMem_maximalIdeal, ← residue_eq_zero_iff, map_ofNat]; exact h2k
  let twoS : Sˣ := (h2R_unit.map (algebraMap R S)).unit
  let θ : S := (twoS⁻¹ : Sˣ)
  have hθ : θ + lq.σS θ = 1 := by
    have hfix : lq.σS θ = θ := by
      have : θ = algebraMap R S ((h2R_unit.unit⁻¹ : Rˣ) : R) := by
        apply mul_left_cancel₀ twoS.isUnit.ne_zero
        change (twoS : S) * (twoS⁻¹ : Sˣ) = (twoS : S) * algebraMap R S ((h2R_unit.unit⁻¹ : Rˣ) : R)
        rw [Units.mul_inv]; symm
        change algebraMap R S 2 * algebraMap R S ((h2R_unit.unit⁻¹ : Rˣ) : R) = 1
        rw [← map_mul, show (2 : R) * ((h2R_unit.unit⁻¹ : Rˣ) : R) = 1 from h2R_unit.unit.mul_inv, map_one]
      rw [this, lq.σS.commutes]
    rw [hfix]
    have : θ + θ = (twoS : S) * (twoS⁻¹ : Sˣ) := by
      change θ + θ = algebraMap R S 2 * θ; rw [map_ofNat]; ring
    rw [this]; exact twoS.mul_inv
  have h2kS : (2 : ResidueField S) ≠ 0 := by
    let eRes := residueEquiv_ramified lq hf
    rw [← map_ofNat eRes.toRingHom 2]
    exact (map_ne_zero_iff eRes.toRingHom eRes.injective).mpr h2k
  let M := (F.map (algebraMap K L)).minimal S
  let MI := M.integralModel S
  let C := ((F.map (algebraMap K L)).exists_isMinimal S).choose
  have hFL_ell : (F.map (algebraMap K L)).IsElliptic := by
    refine ⟨?_⟩; rw [WeierstrassCurve.map_Δ, ← F.coe_Δ']; exact F.Δ'.isUnit.map (algebraMap K L)
  have hMI : C • F.map (algebraMap K L) = MI.map (algebraMap S L) := (baseChange_integralModel_eq S M).symm
  have hgm_MI : valuation L (IsDiscreteValuationRing.maximalIdeal S) (MI.map (algebraMap S L)).Δ = 1 ∨
      valuation L (IsDiscreteValuationRing.maximalIdeal S) (MI.map (algebraMap S L)).c₄ = 1 := by
    rwa [← hMI]
  have hbuild_coc (F' : WeierstrassCurve K) (C' : VariableChange L)
      (hC' : C' • F'.map (algebraMap K L) = MI.map (algebraMap S L)) :
      ∃ φS : VariableChange S,
        φS.map (algebraMap S L) = C' * (C'.map lq.σ.toRingHom)⁻¹ ∧
        φS.u * Units.map lq.σS.toMonoidHom φS.u = 1 := by
    let φ : VariableChange L := C' * (C'.map lq.σ.toRingHom)⁻¹
    have hφ_act : φ • (MI.map lq.σS.toRingHom).map (algebraMap S L) = MI.map (algebraMap S L) := by
      have hσC : (C'.map lq.σ.toRingHom) • F'.map (algebraMap K L) =
          (MI.map lq.σS.toRingHom).map (algebraMap S L) := by
        have h1 := congrArg (WeierstrassCurve.map · lq.σ.toRingHom) hC'
        rw [← map_variableChange, WeierstrassCurve.map_map,
          show lq.σ.toRingHom.comp (algebraMap K L) = algebraMap K L by ext x; exact lq.σ.commutes x,
          WeierstrassCurve.map_map,
          show lq.σ.toRingHom.comp (algebraMap S L) = (algebraMap S L).comp lq.σS.toRingHom by
            ext x; exact (lq.algebraMap_σS x).symm, ← WeierstrassCurve.map_map] at h1
        exact h1
      rw [← hσC, ← mul_smul, show φ * C'.map lq.σ.toRingHom = C' by simp [φ], hC']
    have hφ_u : valuation L (IsDiscreteValuationRing.maximalIdeal S) (φ.u : L) = 1 := by
      have hΔ_eq : valuation L (IsDiscreteValuationRing.maximalIdeal S) (MI.map (algebraMap S L)).Δ =
          valuation L (IsDiscreteValuationRing.maximalIdeal S) ((MI.map lq.σS.toRingHom).map (algebraMap S L)).Δ := by
        rw [WeierstrassCurve.map_Δ, WeierstrassCurve.map_Δ, WeierstrassCurve.map_Δ]
        change _ = valuation L (IsDiscreteValuationRing.maximalIdeal S) (algebraMap S L (lq.σS MI.Δ))
        rw [lq.algebraMap_σS, lq.hσ_val]
      have hΔ_act := congrArg (fun V => valuation L (IsDiscreteValuationRing.maximalIdeal S) V.Δ) hφ_act
      rw [variableChange_Δ, map_mul, map_pow, ← hΔ_eq] at hΔ_act
      have hΔ_ne : valuation L (IsDiscreteValuationRing.maximalIdeal S) (MI.map (algebraMap S L)).Δ ≠ 0 := by
        have : (MI.map (algebraMap S L)).IsElliptic := by rw [← hMI]; infer_instance
        exact (_root_.map_ne_zero _).mpr (MI.map (algebraMap S L)).isUnit_Δ.ne_zero
      have hp : valuation L (IsDiscreteValuationRing.maximalIdeal S) ((φ.u⁻¹ : Lˣ) : L) ^ 12 = 1 :=
        mul_right_cancel₀ hΔ_ne (by simpa using hΔ_act)
      simpa [Units.val_inv_eq_inv_val] using
        (pow_eq_one_iff_of_nonneg zero_le (by decide : 12 ≠ 0)).mp hp
    obtain ⟨φS, hφS_map, -⟩ := exists_integral_vc_of_unit_u S (MI.map lq.σS.toRingHom) MI φ hφ_act hφ_u
    refine ⟨φS, hφS_map, ?_⟩
    apply Units.ext; apply IsFractionRing.injective S L
    rw [Units.val_mul, map_mul, Units.val_one, map_one]
    change algebraMap S L (φS.u : S) * algebraMap S L (lq.σS (φS.u : S)) = 1
    rw [lq.algebraMap_σS]
    have huL : algebraMap S L (φS.u : S) = (φ.u : L) := by
      simpa [VariableChange.map] using congrArg (fun D : VariableChange L => (D.u : L)) hφS_map
    rw [huL]
    have hφu : (φ.u : L) = (C'.u : L) * (lq.σ (C'.u : L))⁻¹ := by
      simp [φ, VariableChange.mul_def, VariableChange.inv_def, VariableChange.map]
    rw [hφu, map_mul, map_inv₀, lq.σ_invol]
    have h1 : (C'.u : L) ≠ 0 := C'.u.ne_zero
    have h2 : lq.σ (C'.u : L) ≠ 0 := (map_ne_zero_iff lq.σ lq.σ.injective).mpr h1
    field_simp [h1, h2]
  obtain ⟨φS, hφS_map, hφS_coc⟩ := hbuild_coc F C hMI
  have hres_sq : (residue S (φS.u : S)) ^ 2 = 1 := by
    have h1 : residue S ((φS.u : S) * lq.σS (φS.u : S)) = 1 := by
      have := congrArg (fun u : Sˣ => residue S (u : S)) hφS_coc
      simpa [Units.val_mul] using this
    rw [map_mul, ← lq.σRes_residue, σRes_eq_id_of_ramified lq hf, ← sq] at h1
    exact h1
  rcases sq_eq_one_iff.mp hres_sq with hres1 | hres_neg1
  · exact Or.inl (ramified_odd_descend_of_res_eq_one lq h2kS θ hθ F MI hgm_MI C hMI φS hφS_map hφS_coc hres1)
  ·
    have hr0 : lq.r ≠ 0 := fun h0 => lq.hd ((algebraMap K L).injective (by rw [← lq.hr, h0]; simp))
    let D_tw : VariableChange L :=
      ⟨Units.mk0 lq.r⁻¹ (inv_ne_zero hr0), 0, 0, 0⟩ *
      ⟨1, 0, -(F.map (algebraMap K L)).a₁ / 2, -(F.map (algebraMap K L)).a₃ / 2⟩
    have hD_tw : D_tw • F.map (algebraMap K L) = (twist lq.d F).map (algebraMap K L) := by
      rw [twist_map]; exact twist_isomorphic_of_sq lq.h2L lq.hr hr0 _
    let C' : VariableChange L := C * D_tw⁻¹
    have hC' : C' • (twist lq.d F).map (algebraMap K L) = MI.map (algebraMap S L) := by
      dsimp only [C']; rw [mul_smul, ← hD_tw, inv_smul_smul, hMI]
    obtain ⟨φ'S, hφ'S_map, hφ'S_coc⟩ := hbuild_coc (twist lq.d F) C' hC'
    have hu_neg : (φ'S.u : S) = -(φS.u : S) := by
      apply IsFractionRing.injective S L
      have hu1 : algebraMap S L (φS.u : S) = (C.u : L) * (lq.σ (C.u : L))⁻¹ := by
        have := congrArg (fun D : VariableChange L => (D.u : L)) hφS_map
        simpa [VariableChange.map, VariableChange.mul_def, VariableChange.inv_def] using this
      have hu2 : algebraMap S L (φ'S.u : S) = (C'.u : L) * (lq.σ (C'.u : L))⁻¹ := by
        have := congrArg (fun D : VariableChange L => (D.u : L)) hφ'S_map
        simpa [VariableChange.map, VariableChange.mul_def, VariableChange.inv_def] using this
      have hC'u : (C'.u : L) = (C.u : L) * lq.r := by
        simp [C', D_tw, VariableChange.mul_def, VariableChange.inv_def]
      rw [map_neg, hu1, hu2, hC'u, map_mul, lq.hσ_r]
      have h1 : (C.u : L) ≠ 0 := C.u.ne_zero
      have h2 : lq.σ (C.u : L) ≠ 0 := (map_ne_zero_iff lq.σ lq.σ.injective).mpr h1
      field_simp [h1, h2, hr0]
    have hres'1 : residue S (φ'S.u : S) = 1 := by
      rw [hu_neg, map_neg, hres_neg1, neg_neg]
    exact Or.inr (ramified_odd_descend_of_res_eq_one lq h2kS θ hθ (twist lq.d F) MI hgm_MI C' hC' φ'S hφ'S_map hφ'S_coc hres'1)
end RamifiedOdd
section RamifiedChar2
variable {R K S L : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Field K] [Algebra R K] [IsFractionRing R K]
  [CommRing S] [IsDomain S] [IsDiscreteValuationRing S]
  [Field L] [Algebra S L] [IsFractionRing S L]
  [Algebra R S] [Algebra K L] [Algebra R L] [IsScalarTower R K L] [IsScalarTower R S L]
  [Fintype (ResidueField R)] [Fintype (ResidueField S)]
private lemma residue_F2_eq_zero_or_one {R : Type*} [CommRing R] [IsLocalRing R]
    [Fintype (ResidueField R)] (hF2 : Nat.card (ResidueField R) = 2)
    (x : ResidueField R) : x = 0 ∨ x = 1 := by
  classical
  have hcard : Fintype.card (ResidueField R) = 2 := by rwa [← Nat.card_eq_fintype_card]
  have huniv : ({(0 : ResidueField R), 1} : Finset (ResidueField R)) = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [Finset.card_pair zero_ne_one, hcard])
  have hx : x ∈ ({(0 : ResidueField R), 1} : Finset (ResidueField R)) := by
    rw [huniv]; exact Finset.mem_univ x
  simpa using hx
private lemma two_eq_zero_res {R : Type*} [CommRing R] [IsLocalRing R]
    [Fintype (ResidueField R)] (hF2 : Nat.card (ResidueField R) = 2) :
    (2 : ResidueField R) = 0 := by
  rcases residue_F2_eq_zero_or_one hF2 (1 + 1) with h | h
  · linear_combination h
  · exfalso; exact one_ne_zero (add_left_cancel (h.trans (add_zero (1 : ResidueField R)).symm))
private lemma two_ne_zero_of_unif {R K : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    (h2_unif : valuation K (IsDiscreteValuationRing.maximalIdeal R) 2 =
      WithZero.exp (-1 : ℤ)) : (2 : K) ≠ 0 := by
  intro h0; rw [h0, map_zero] at h2_unif; exact WithZero.zero_ne_coe h2_unif
private lemma two_pow_dvd_of_val_le {R K : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    (h2_unif : valuation K (IsDiscreteValuationRing.maximalIdeal R) 2 =
      WithZero.exp (-1 : ℤ))
    (x : R) (n : ℕ)
    (hle : valuation K (IsDiscreteValuationRing.maximalIdeal R) (algebraMap R K x) ≤
      WithZero.exp (-(n : ℤ))) :
    ∃ y : R, x = 2 ^ n * y := by
  have h2K : (2 : K) ≠ 0 := two_ne_zero_of_unif h2_unif
  have hdiv : valuation K (IsDiscreteValuationRing.maximalIdeal R) (algebraMap R K x / (2 : K) ^ n) ≤ 1 := by
    rw [map_div₀, map_pow, h2_unif]
    have hpow : (WithZero.exp (-1 : ℤ) ^ n) =
        WithZero.exp (-(n : ℤ)) := by
      rw [← WithZero.exp_nsmul]; congr 1; simp
    rw [hpow]
    exact div_le_one_of_le₀ hle zero_le
  obtain ⟨y, hy⟩ := IsDiscreteValuationRing.exists_lift_of_le_one hdiv
  refine ⟨y, IsFractionRing.injective R K ?_⟩
  rw [map_mul, map_pow, map_ofNat, hy, mul_div_cancel₀ _ (pow_ne_zero n h2K)]
private lemma two_dvd_of_not_isUnit {R K : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    (h2_unif : valuation K (IsDiscreteValuationRing.maximalIdeal R) 2 =
      WithZero.exp (-1 : ℤ))
    (x : R) (hx : ¬ IsUnit x) : ∃ y : R, x = 2 * y := by
  have hlt : valuation K (IsDiscreteValuationRing.maximalIdeal R) (algebraMap R K x) < 1 :=
    (valuation_lt_one_iff_mem (K := K) (IsDiscreteValuationRing.maximalIdeal R) x).mpr
      ((mem_maximalIdeal x).mpr (mem_nonunits_iff.mpr hx))
  have hle : valuation K (IsDiscreteValuationRing.maximalIdeal R) (algebraMap R K x) ≤
      WithZero.exp (-1 : ℤ) := by
    by_cases hx0 : x = 0
    · simp [hx0]
    · obtain ⟨m, hm⟩ := WithZero.ne_zero_iff_exists.mp
        ((_root_.map_ne_zero (valuation K (IsDiscreteValuationRing.maximalIdeal R))).mpr
          ((map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr hx0))
      have hm' : valuation K (IsDiscreteValuationRing.maximalIdeal R) (algebraMap R K x) =
          WithZero.exp (Multiplicative.toAdd m) := by rw [← hm]; rfl
      rw [hm'] at hlt ⊢
      rw [exp_lt_one_iff] at hlt
      rw [exp_le_exp_iff]; omega
  obtain ⟨y, hy⟩ := two_pow_dvd_of_val_le h2_unif x 1 (by simpa using hle)
  exact ⟨y, by simpa using hy⟩
private lemma eq_one_add_two_mul_of_isUnit {R K : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    [Fintype (ResidueField R)] (hF2 : Nat.card (ResidueField R) = 2)
    (h2_unif : valuation K (IsDiscreteValuationRing.maximalIdeal R) 2 =
      WithZero.exp (-1 : ℤ))
    (x : R) (hx : IsUnit x) : ∃ u : R, x = 1 + 2 * u := by
  have hx1 : residue R x = 1 :=
    (residue_F2_eq_zero_or_one hF2 (residue R x)).resolve_left
      ((residue_eq_zero_iff x).not.mpr (notMem_maximalIdeal.mpr hx))
  have hnotu : ¬ IsUnit (x - 1) := by
    rw [← notMem_maximalIdeal, not_not, ← residue_eq_zero_iff, map_sub, map_one, hx1, sub_self]
  obtain ⟨u, hu⟩ := two_dvd_of_not_isUnit h2_unif (x - 1) hnotu
  exact ⟨u, by linear_combination hu⟩
private lemma odd_sq_mod_eight {R K : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    [Fintype (ResidueField R)] (hF2 : Nat.card (ResidueField R) = 2)
    (h2_unif : valuation K (IsDiscreteValuationRing.maximalIdeal R) 2 =
      WithZero.exp (-1 : ℤ))
    (x : R) (hx : IsUnit x) : ∃ t : R, x ^ 2 = 1 + 8 * t := by
  obtain ⟨u, rfl⟩ := eq_one_add_two_mul_of_isUnit hF2 h2_unif x hx
  by_cases hu : IsUnit u
  · obtain ⟨v, rfl⟩ := eq_one_add_two_mul_of_isUnit hF2 h2_unif u hu
    exact ⟨1 + 3 * v + 2 * v ^ 2, by ring⟩
  · obtain ⟨v, rfl⟩ := two_dvd_of_not_isUnit h2_unif u hu
    exact ⟨v + 2 * v ^ 2, by ring⟩
private lemma odd_sq_mod_four {R K : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    [Fintype (ResidueField R)] (hF2 : Nat.card (ResidueField R) = 2)
    (h2_unif : valuation K (IsDiscreteValuationRing.maximalIdeal R) 2 =
      WithZero.exp (-1 : ℤ))
    (x : R) (hx : IsUnit x) : ∃ t : R, x ^ 2 = 1 + 4 * t := by
  obtain ⟨t, ht⟩ := odd_sq_mod_eight hF2 h2_unif x hx
  exact ⟨2 * t, by linear_combination ht⟩
private lemma three_isUnit_of_F2 {R : Type*} [CommRing R] [IsLocalRing R]
    [Fintype (ResidueField R)] (hF2 : Nat.card (ResidueField R) = 2) : IsUnit (3 : R) := by
  rw [← notMem_maximalIdeal, ← residue_eq_zero_iff, map_ofNat]
  have h2 := two_eq_zero_res hF2
  intro h3
  have : (1 : ResidueField R) = 0 := by linear_combination h3 - h2
  exact one_ne_zero this
private lemma not_two_dvd_one {R K : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    (h2_unif : valuation K (IsDiscreteValuationRing.maximalIdeal R) 2 =
      WithZero.exp (-1 : ℤ)) :
    ¬ ∃ t : R, (1 : R) = 2 * t := by
  rintro ⟨t, ht⟩
  have h := congrArg (fun x : R => valuation K (IsDiscreteValuationRing.maximalIdeal R) (algebraMap R K x)) ht
  rw [map_one, map_mul, map_ofNat, map_one, map_mul, h2_unif] at h
  have hle : (1 : WithZero (Multiplicative ℤ)) ≤ WithZero.exp (-1 : ℤ) := by
    rw [h]; exact mul_le_of_le_one_right zero_le (valuation_le_one _ t)
  rw [← WithZero.exp_zero, exp_le_exp_iff] at hle; omega
private lemma c6_mod4_of_c4_unit {R K : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    [Fintype (ResidueField R)] (hF2 : Nat.card (ResidueField R) = 2)
    (h2_unif : valuation K (IsDiscreteValuationRing.maximalIdeal R) 2 =
      WithZero.exp (-1 : ℤ))
    (V : WeierstrassCurve R) (hc4 : IsUnit V.c₄) :
    ∃ t : R, V.c₆ = -1 + 4 * t := by
  have ha1 : IsUnit V.a₁ := by
    by_contra hna1
    obtain ⟨α, hα⟩ := two_dvd_of_not_isUnit h2_unif V.a₁ hna1
    have h2c4 : ∃ u : R, V.c₄ = 2 * u := by
      refine ⟨8 * α ^ 4 + 16 * α ^ 2 * V.a₂ + 8 * V.a₂ ^ 2 - 12 * V.b₄, ?_⟩
      simp only [WeierstrassCurve.c₄, WeierstrassCurve.b₂, hα]; ring
    obtain ⟨u, hu⟩ := h2c4
    obtain ⟨v, hv⟩ := hc4.exists_right_inv
    exact not_two_dvd_one h2_unif ⟨u * v, by linear_combination -hv + hu * v⟩
  obtain ⟨t1, ht1⟩ := odd_sq_mod_four hF2 h2_unif V.a₁ ha1
  refine ⟨-3 * t1 - 12 * t1 ^ 2 - 16 * t1 ^ 3 - 3 * V.a₁ ^ 4 * V.a₂ -
      12 * V.a₁ ^ 2 * V.a₂ ^ 2 - 16 * V.a₂ ^ 3 + 9 * V.b₂ * V.b₄ - 54 * V.b₆, ?_⟩
  have h1 : V.c₆ = -(V.a₁ ^ 2) ^ 3 +
      4 * (-3 * V.a₁ ^ 4 * V.a₂ - 12 * V.a₁ ^ 2 * V.a₂ ^ 2 - 16 * V.a₂ ^ 3 +
        9 * V.b₂ * V.b₄ - 54 * V.b₆) := by
    simp only [WeierstrassCurve.c₆, WeierstrassCurve.b₂]; ring
  rw [h1, ht1]; ring
private lemma c4_c6_of_c4_nonunit_Δ_unit {R K : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    [Fintype (ResidueField R)] (hF2 : Nat.card (ResidueField R) = 2)
    (h2_unif : valuation K (IsDiscreteValuationRing.maximalIdeal R) 2 =
      WithZero.exp (-1 : ℤ))
    (V : WeierstrassCurve R) (hnc4 : ¬ IsUnit V.c₄) (hΔ : IsUnit V.Δ) :
    (∃ u : R, V.c₄ = 16 * u) ∧ (∃ t : R, V.c₆ = 8 + 32 * t) := by
  have hna1 : ¬ IsUnit V.a₁ := by
    intro ha1
    obtain ⟨t1, ht1⟩ := odd_sq_mod_four hF2 h2_unif V.a₁ ha1
    have hc4_eq : V.c₄ = 1 + 2 * (4 * t1 + 8 * t1 ^ 2 + 4 * V.a₁ ^ 2 * V.a₂ + 8 * V.a₂ ^ 2 - 12 * V.b₄) := by
      have h1 : V.c₄ = (V.a₁ ^ 2) ^ 2 + 2 * (4 * V.a₁ ^ 2 * V.a₂ + 8 * V.a₂ ^ 2 - 12 * V.b₄) := by
        simp only [WeierstrassCurve.c₄, WeierstrassCurve.b₂]; ring
      rw [h1, ht1]; ring
    obtain ⟨y, hy⟩ := two_dvd_of_not_isUnit h2_unif V.c₄ hnc4
    exact not_two_dvd_one h2_unif
      ⟨y - (4 * t1 + 8 * t1 ^ 2 + 4 * V.a₁ ^ 2 * V.a₂ + 8 * V.a₂ ^ 2 - 12 * V.b₄), by
        linear_combination hy - hc4_eq⟩
  obtain ⟨α, hα⟩ := two_dvd_of_not_isUnit h2_unif V.a₁ hna1
  have ha3 : IsUnit V.a₃ := by
    by_contra hna3
    obtain ⟨β, hβ⟩ := two_dvd_of_not_isUnit h2_unif V.a₃ hna3
    have h2Δ : ∃ w : R, V.Δ = 2 * w := by
      refine ⟨-8 * (α ^ 2 + V.a₂) ^ 2 * V.b₈ - 32 * (V.a₄ + 2 * α * β) ^ 3 -
          216 * (β ^ 2 + V.a₆) ^ 2 + 144 * (α ^ 2 + V.a₂) * (V.a₄ + 2 * α * β) * (β ^ 2 + V.a₆), ?_⟩
      simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
        hα, hβ]; ring
    obtain ⟨w, hw⟩ := h2Δ
    obtain ⟨v, hv⟩ := hΔ.exists_right_inv
    exact not_two_dvd_one h2_unif ⟨w * v, by linear_combination -hv + hw * v⟩
  obtain ⟨t3, ht3⟩ := odd_sq_mod_eight hF2 h2_unif V.a₃ ha3
  refine ⟨⟨(α ^ 2 + V.a₂) ^ 2 - 3 * (V.a₄ + α * V.a₃), ?_⟩,
    ⟨-2 * (α ^ 2 + V.a₂) ^ 3 + 9 * (α ^ 2 + V.a₂) * (V.a₄ + α * V.a₃) - 7 - 54 * t3 - 27 * V.a₆, ?_⟩⟩
  · simp only [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄, hα]; ring
  · have h1 : V.c₆ = -64 * (α ^ 2 + V.a₂) ^ 3 + 288 * (α ^ 2 + V.a₂) * (V.a₄ + α * V.a₃) -
        216 * (V.a₃ ^ 2 + 4 * V.a₆) := by
      simp only [WeierstrassCurve.c₆, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
        hα]; ring
    rw [h1, ht3]; ring
private lemma localPoly_twist_eq_one_of_three_mod4 {R K : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    [Fintype (ResidueField R)] (hF2 : Nat.card (ResidueField R) = 2)
    (h2_unif : valuation K (IsDiscreteValuationRing.maximalIdeal R) 2 =
      WithZero.exp (-1 : ℤ))
    {d : K} (m : R) (hd_eq : d = algebraMap R K (3 + 4 * m))
    (E : WeierstrassCurve K) [E.IsElliptic]
    (hgm : ∃ (J : VariableChange K) (WR : WeierstrassCurve R),
      J • E = WR.map (algebraMap R K) ∧
      (valuation K (IsDiscreteValuationRing.maximalIdeal R) (algebraMap R K WR.Δ) = 1 ∨
       valuation K (IsDiscreteValuationRing.maximalIdeal R) (algebraMap R K WR.c₄) = 1)) :
    (twist d E).localPolynomial R = 1 := by
  classical
  have h2K : (2 : K) ≠ 0 := two_ne_zero_of_unif h2_unif
  let dR : R := 3 + 4 * m
  have hdR_u : IsUnit dR := by
    rw [← notMem_maximalIdeal, ← residue_eq_zero_iff]
    dsimp only [dR]; rw [map_add, map_mul, map_ofNat, map_ofNat]
    have h2 := two_eq_zero_res hF2
    intro h0
    have : (1 : ResidueField R) = 0 := by linear_combination h0 - (1 + 2 * residue R m) * h2
    exact one_ne_zero this
  have hd_val : valuation K (IsDiscreteValuationRing.maximalIdeal R) d = 1 := by
    rw [hd_eq]; exact (valuation_eq_one_iff_notMem _).mpr (notMem_maximalIdeal.mpr hdR_u)
  have hd0 : d ≠ 0 := fun h0 => by rw [h0, map_zero] at hd_val; exact WithZero.zero_ne_coe hd_val
  have hEd_ell : (twist d E).IsElliptic := twist_isElliptic h2K hd0 E
  obtain ⟨J, U, hJ, hgmU⟩ := hgm
  let M' := (twist d E).minimal R
  let V := M'.integralModel R
  let J' := ((twist d E).exists_isMinimal R).choose
  have hJ' : J' • twist d E = V.map (algebraMap R K) := (baseChange_integralModel_eq R M').symm
  have hV_ell : (V.map (algebraMap R K)).IsElliptic := by rw [← hJ']; infer_instance
  have hV_min : (V.map (algebraMap R K)).IsMinimal R := by
    rw [← hJ']; exact inferInstanceAs (M'.IsMinimal R)
  rw [← localPolynomial_change R (twist d E) J', hJ', localPolynomial_eq_of_isMinimal R V]
  suffices hbad : ¬ (valuation K (IsDiscreteValuationRing.maximalIdeal R) (algebraMap R K V.Δ) = 1 ∨
      valuation K (IsDiscreteValuationRing.maximalIdeal R) (algebraMap R K V.c₄) = 1) by
    push Not at hbad; rw [if_neg hbad.1, if_neg hbad.2]
  intro hgmV
  obtain ⟨DJ, hDJ⟩ := twist_variableChange h2K d E J
  let D : VariableChange K := J' * DJ⁻¹
  have hD : D • twist d (U.map (algebraMap R K)) = V.map (algebraMap R K) := by
    dsimp only [D]
    rw [mul_smul, ← hJ, show DJ⁻¹ • twist d (J • E) = twist d E by rw [← hDJ, inv_smul_smul], hJ']
  have hΔ_v := congrArg (fun W => valuation K (IsDiscreteValuationRing.maximalIdeal R) W.Δ) hD
  rw [variableChange_Δ, twist_Δ h2K, map_mul, map_mul, map_pow, map_pow, hd_val, one_pow, one_mul,
    WeierstrassCurve.map_Δ, WeierstrassCurve.map_Δ] at hΔ_v
  have hc4_v := congrArg (fun W => valuation K (IsDiscreteValuationRing.maximalIdeal R) W.c₄) hD
  rw [variableChange_c₄, twist_c₄ h2K, map_mul, map_mul, map_pow, map_pow, hd_val, one_pow, one_mul,
    WeierstrassCurve.map_c₄, WeierstrassCurve.map_c₄] at hc4_v
  have hu_le : valuation K (IsDiscreteValuationRing.maximalIdeal R) ((D.u⁻¹ : Kˣ) : K) ≤ 1 := by
    rcases hgmU with hUΔ | hUc4
    · rw [hUΔ, mul_one] at hΔ_v
      have h1 : valuation K (IsDiscreteValuationRing.maximalIdeal R) ((D.u⁻¹ : Kˣ) : K) ^ 12 ≤ 1 :=
        hΔ_v ▸ valuation_le_one _ V.Δ
      by_contra hgt; push Not at hgt
      exact not_le_of_gt (one_lt_pow₀ hgt (by decide : 12 ≠ 0)) h1
    · rw [hUc4, mul_one] at hc4_v
      have h1 : valuation K (IsDiscreteValuationRing.maximalIdeal R) ((D.u⁻¹ : Kˣ) : K) ^ 4 ≤ 1 :=
        hc4_v ▸ valuation_le_one _ V.c₄
      by_contra hgt; push Not at hgt
      exact not_le_of_gt (one_lt_pow₀ hgt (by decide : 4 ≠ 0)) h1
  have hu_eq1 : valuation K (IsDiscreteValuationRing.maximalIdeal R) ((D.u⁻¹ : Kˣ) : K) = 1 := by
    refine le_antisymm hu_le ?_
    by_contra hlt; push Not at hlt
    rcases hgmV with hVΔ | hVc4
    · have : valuation K (IsDiscreteValuationRing.maximalIdeal R) (algebraMap R K V.Δ) < 1 := by
        rw [← hΔ_v]
        exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le (valuation_le_one _ U.Δ))
          (pow_lt_one₀ zero_le hlt (by decide : 12 ≠ 0))
      exact this.ne hVΔ
    · have : valuation K (IsDiscreteValuationRing.maximalIdeal R) (algebraMap R K V.c₄) < 1 := by
        rw [← hc4_v]
        exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le (valuation_le_one _ U.c₄))
          (pow_lt_one₀ zero_le hlt (by decide : 4 ≠ 0))
      exact this.ne hVc4
  obtain ⟨w, hw⟩ := IsDiscreteValuationRing.exists_lift_of_le_one hu_eq1.le
  have hw_u : IsUnit w := notMem_maximalIdeal.mp ((valuation_eq_one_iff_notMem _).mp (hw ▸ hu_eq1))
  have hc6_eq : V.c₆ = w ^ 6 * dR ^ 3 * U.c₆ := by
    apply IsFractionRing.injective R K
    have h1 := congrArg WeierstrassCurve.c₆ hD
    rw [variableChange_c₆, twist_c₆ h2K, WeierstrassCurve.map_c₆, WeierstrassCurve.map_c₆,
      ← hw, hd_eq] at h1
    simpa [dR, map_mul, map_pow, mul_assoc] using h1.symm
  obtain ⟨tw, htw⟩ := odd_sq_mod_eight hF2 h2_unif w hw_u
  have hw6 : w ^ 6 = 1 + 8 * (3 * tw + 24 * tw ^ 2 + 64 * tw ^ 3) := by
    have : w ^ 6 = (w ^ 2) ^ 3 := by ring
    rw [this, htw]; ring
  have hd3 : dR ^ 3 = -1 + 4 * (7 + 27 * m + 36 * m ^ 2 + 16 * m ^ 3) := by
    dsimp only [dR]; ring
  by_cases hUc4 : IsUnit U.c₄
  · have hUc4_v : valuation K (IsDiscreteValuationRing.maximalIdeal R) (algebraMap R K U.c₄) = 1 :=
      (valuation_eq_one_iff_notMem _).mpr (notMem_maximalIdeal.mpr hUc4)
    have hVc4_v : valuation K (IsDiscreteValuationRing.maximalIdeal R) (algebraMap R K V.c₄) = 1 := by
      rw [← hc4_v, hu_eq1, one_pow, one_mul, hUc4_v]
    have hVc4 : IsUnit V.c₄ := notMem_maximalIdeal.mp ((valuation_eq_one_iff_notMem _).mp hVc4_v)
    obtain ⟨t1, ht1⟩ := c6_mod4_of_c4_unit hF2 h2_unif U hUc4
    obtain ⟨t2, ht2⟩ := c6_mod4_of_c4_unit hF2 h2_unif V hVc4
    rw [ht2, hw6, hd3, ht1] at hc6_eq
    let q2 : R := t2 + t1 - (7 + 27 * m + 36 * m ^ 2 + 16 * m ^ 3) * (-1 + 4 * t1) -
        2 * (3 * tw + 24 * tw ^ 2 + 64 * tw ^ 3) * (-1 + 4 * (7 + 27 * m + 36 * m ^ 2 + 16 * m ^ 3)) * (-1 + 4 * t1)
    have h2 : (2 : R) = 4 * q2 := by dsimp only [q2]; linear_combination -hc6_eq
    have h20 : (2 : R) ≠ 0 := fun h0 => h2K (by rw [← map_ofNat (algebraMap R K) 2, h0, map_zero])
    exact not_two_dvd_one h2_unif ⟨q2, mul_left_cancel₀ h20 (by linear_combination h2)⟩
  · have hUΔ_v : valuation K (IsDiscreteValuationRing.maximalIdeal R) (algebraMap R K U.Δ) = 1 :=
      hgmU.resolve_right (fun h => hUc4 (notMem_maximalIdeal.mp ((valuation_eq_one_iff_notMem _).mp h)))
    have hUΔ : IsUnit U.Δ := notMem_maximalIdeal.mp ((valuation_eq_one_iff_notMem _).mp hUΔ_v)
    have hVΔ_v : valuation K (IsDiscreteValuationRing.maximalIdeal R) (algebraMap R K V.Δ) = 1 := by
      rw [← hΔ_v, hu_eq1, one_pow, one_mul, hUΔ_v]
    have hVΔ : IsUnit V.Δ := notMem_maximalIdeal.mp ((valuation_eq_one_iff_notMem _).mp hVΔ_v)
    have hVc4_n : ¬ IsUnit V.c₄ := by
      intro hVc4
      have hVc4_v : valuation K (IsDiscreteValuationRing.maximalIdeal R) (algebraMap R K V.c₄) = 1 :=
        (valuation_eq_one_iff_notMem _).mpr (notMem_maximalIdeal.mpr hVc4)
      rw [← hc4_v, hu_eq1, one_pow, one_mul] at hVc4_v
      exact hUc4 (notMem_maximalIdeal.mp ((valuation_eq_one_iff_notMem _).mp hVc4_v))
    obtain ⟨-, t1, ht1⟩ := c4_c6_of_c4_nonunit_Δ_unit hF2 h2_unif U hUc4 hUΔ
    obtain ⟨-, t2, ht2⟩ := c4_c6_of_c4_nonunit_Δ_unit hF2 h2_unif V hVc4_n hVΔ
    rw [ht2, hw6, hd3, ht1] at hc6_eq
    let q16 : R := -t2 - t1 + (7 + 27 * m + 36 * m ^ 2 + 16 * m ^ 3) * (1 + 4 * t1) +
        2 * (3 * tw + 24 * tw ^ 2 + 64 * tw ^ 3) * (-1 + 4 * (7 + 27 * m + 36 * m ^ 2 + 16 * m ^ 3)) * (1 + 4 * t1)
    have h16 : (16 : R) = 32 * q16 := by dsimp only [q16]; linear_combination hc6_eq
    have h16_ne : (16 : R) ≠ 0 := by
      have h20 : (2 : R) ≠ 0 := fun h0 => h2K (by rw [← map_ofNat (algebraMap R K) 2, h0, map_zero])
      rw [show (16 : R) = 2 ^ 4 by ring]; exact pow_ne_zero 4 h20
    exact not_two_dvd_one h2_unif ⟨q16, mul_left_cancel₀ h16_ne (by
      calc (16 : R) * 1 = 16 := mul_one _
        _ = 32 * q16 := h16
        _ = 16 * (2 * q16) := by ring)⟩
private lemma isomorphic_of_eq_c4_c6 {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0)
    (W₁ W₂ : WeierstrassCurve K) (hc4 : W₁.c₄ = W₂.c₄) (hc6 : W₁.c₆ = W₂.c₆) :
    ∃ C : VariableChange K, C • W₁ = W₂ := by
  have h12 : (12 : K) ≠ 0 := by
    rw [show (12 : K) = 2 * 2 * 3 by ring]; exact mul_ne_zero (mul_ne_zero h2 h2) h3
  let toShort (W : WeierstrassCurve K) : VariableChange K :=
    ⟨1, -W.b₂ / 12, -W.a₁ / 2, (W.a₁ * W.b₂ / 12 - W.a₃) / 2⟩
  have hshort (W : WeierstrassCurve K) :
      toShort W • W = ⟨0, 0, 0, -W.c₄ / 48, -W.c₆ / 864⟩ := by
    have h48 : (48 : K) ≠ 0 := by
      rw [show (48 : K) = 2 * 2 * 2 * 2 * 3 by ring]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h2 h2) h2) h2) h3
    have h864 : (864 : K) ≠ 0 := by
      rw [show (864 : K) = 2 ^ 5 * 3 ^ 3 by ring]
      exact mul_ne_zero (pow_ne_zero 5 h2) (pow_ne_zero 3 h3)
    ext
    · simp only [toShort, variableChange_def, inv_one, Units.val_one, one_mul]
      field_simp [h2]; ring
    · simp only [toShort, variableChange_def, WeierstrassCurve.b₂, inv_one, Units.val_one, one_pow, one_mul]
      field_simp [h2, h12]; ring
    · simp only [toShort, variableChange_def, inv_one, Units.val_one, one_pow, one_mul]
      field_simp [h2, h12]; ring
    · simp only [toShort, variableChange_def, WeierstrassCurve.c₄, WeierstrassCurve.b₂,
        WeierstrassCurve.b₄, inv_one, Units.val_one, one_pow, one_mul]
      field_simp [h2, h12, h48]; ring
    · simp only [toShort, variableChange_def, WeierstrassCurve.c₆, WeierstrassCurve.b₂,
        WeierstrassCurve.b₄, WeierstrassCurve.b₆, inv_one, Units.val_one, one_pow, one_mul]
      field_simp [h2, h12, h864]; ring
  refine ⟨(toShort W₂)⁻¹ * toShort W₁, ?_⟩
  rw [mul_smul, hshort W₁, hc4, hc6, ← hshort W₂, inv_smul_smul]
private lemma exists_model_ordinary {R K : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    [Fintype (ResidueField R)] (hF2 : Nat.card (ResidueField R) = 2)
    (h2_unif : valuation K (IsDiscreteValuationRing.maximalIdeal R) 2 =
      WithZero.exp (-1 : ℤ))
    (c₄ c₆ Δ : R) (hrel : c₄ ^ 3 - c₆ ^ 2 = 1728 * Δ)
    (hc4 : IsUnit c₄) (hc6 : ∃ t : R, c₆ = -1 + 4 * t) :
    ∃ W : WeierstrassCurve R, W.c₄ = c₄ ∧ W.c₆ = c₆ := by
  obtain ⟨tc6, htc6⟩ := hc6
  obtain ⟨tc4, htc4⟩ := odd_sq_mod_four hF2 h2_unif c₄ hc4
  let c4U : Rˣ := hc4.unit
  have hc4_mod4 : ∃ s : R, c₄ = 1 + 4 * s := by
    have h1 : c₄ ^ 3 = 1 + 4 * (432 * Δ - 2 * tc6 + 4 * tc6 ^ 2) := by
      have : c₄ ^ 3 = c₆ ^ 2 + 1728 * Δ := by linear_combination hrel
      rw [this, htc6]; ring
    have h2 : c₄ * (1 + 4 * tc4) = 1 + 4 * (432 * Δ - 2 * tc6 + 4 * tc6 ^ 2) := by
      rw [← htc4]; linear_combination h1
    exact ⟨432 * Δ - 2 * tc6 + 4 * tc6 ^ 2 - c₄ * tc4, by linear_combination h2⟩
  obtain ⟨sc4, hsc4⟩ := hc4_mod4
  have hdiv4 : ∃ a₂ : R, 4 * a₂ = -c₆ * (c4U⁻¹ : Rˣ) - 1 := by
    refine ⟨(-tc6 - sc4) * (c4U⁻¹ : Rˣ), ?_⟩
    apply mul_right_cancel₀ c4U.isUnit.ne_zero
    have hc4_val : (c4U : R) = c₄ := rfl
    calc 4 * ((-tc6 - sc4) * (c4U⁻¹ : Rˣ)) * (c4U : R)
        = 4 * (-tc6 - sc4) * ((c4U⁻¹ : Rˣ) * (c4U : R)) := by ring
      _ = 4 * (-tc6 - sc4) := by rw [Units.inv_mul, mul_one]
      _ = -c₆ - c₄ := by rw [htc6, hsc4]; ring
      _ = -c₆ * ((c4U⁻¹ : Rˣ) * (c4U : R)) - (c4U : R) := by rw [Units.inv_mul, mul_one, hc4_val]
      _ = (-c₆ * (c4U⁻¹ : Rˣ) - 1) * (c4U : R) := by ring
  obtain ⟨a₂, ha₂⟩ := hdiv4
  let W : WeierstrassCurve R :=
    ⟨1, a₂, 0, -36 * Δ * (c4U⁻¹ : Rˣ) ^ 2, c₆ * Δ * (c4U⁻¹ : Rˣ) ^ 3⟩
  have h14a2 : 1 + 4 * a₂ = -c₆ * (c4U⁻¹ : Rˣ) := by linear_combination ha₂
  have hcu : (c4U : R) * (c4U⁻¹ : Rˣ) = 1 := c4U.mul_inv
  have hcu' : c₄ * (c4U⁻¹ : Rˣ) = 1 := hcu
  refine ⟨W, ?_, ?_⟩
  · have hW : W.c₄ = (1 + 4 * a₂) ^ 2 + 1728 * Δ * (c4U⁻¹ : Rˣ) ^ 2 := by
      simp only [W, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]; ring
    rw [hW, h14a2]
    have hstep : (-c₆ * (c4U⁻¹ : Rˣ)) ^ 2 + 1728 * Δ * (c4U⁻¹ : Rˣ) ^ 2 =
        (c₆ ^ 2 + 1728 * Δ) * (c4U⁻¹ : Rˣ) ^ 2 := by ring
    rw [hstep, show c₆ ^ 2 + 1728 * Δ = c₄ ^ 3 by linear_combination -hrel]
    calc c₄ ^ 3 * (c4U⁻¹ : Rˣ) ^ 2 = c₄ * (c₄ * (c4U⁻¹ : Rˣ)) ^ 2 := by ring
      _ = c₄ := by rw [hcu', one_pow, mul_one]
  · have hW : W.c₆ = -(1 + 4 * a₂) ^ 3 - 2592 * (1 + 4 * a₂) * Δ * (c4U⁻¹ : Rˣ) ^ 2 -
        864 * c₆ * Δ * (c4U⁻¹ : Rˣ) ^ 3 := by
      simp only [W, WeierstrassCurve.c₆, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆]; ring
    rw [hW, h14a2]
    have hstep : -(-c₆ * (c4U⁻¹ : Rˣ)) ^ 3 - 2592 * (-c₆ * (c4U⁻¹ : Rˣ)) * Δ * (c4U⁻¹ : Rˣ) ^ 2 -
        864 * c₆ * Δ * (c4U⁻¹ : Rˣ) ^ 3 = c₆ * (c₆ ^ 2 + 1728 * Δ) * (c4U⁻¹ : Rˣ) ^ 3 := by ring
    rw [hstep, show c₆ ^ 2 + 1728 * Δ = c₄ ^ 3 by linear_combination -hrel]
    calc c₆ * c₄ ^ 3 * (c4U⁻¹ : Rˣ) ^ 3 = c₆ * (c₄ * (c4U⁻¹ : Rˣ)) ^ 3 := by ring
      _ = c₆ := by rw [hcu', one_pow, mul_one]
private lemma exists_model_supersingular {R : Type*} [CommRing R] [IsLocalRing R]
    [Fintype (ResidueField R)] (hF2 : Nat.card (ResidueField R) = 2)
    (c₄ c₆ : R) (hc4 : ∃ u : R, c₄ = 16 * u) (hc6 : ∃ t : R, c₆ = 8 + 32 * t) :
    ∃ W : WeierstrassCurve R, W.c₄ = c₄ ∧ W.c₆ = c₆ := by
  obtain ⟨u, rfl⟩ := hc4
  obtain ⟨t, rfl⟩ := hc6
  let threeU : Rˣ := (three_isUnit_of_F2 hF2).unit
  have h3inv : (3 : R) * (threeU⁻¹ : Rˣ) = 1 := threeU.mul_inv
  let W : WeierstrassCurve R :=
    ⟨0, 0, 1, -u * (threeU⁻¹ : Rˣ), -(7 + t) * (threeU⁻¹ : Rˣ) ^ 3⟩
  refine ⟨W, ?_, ?_⟩
  · have hW : W.c₄ = 16 * u * (3 * (threeU⁻¹ : Rˣ)) := by
      simp only [W, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]; ring
    rw [hW, h3inv, mul_one]
  · have hW : W.c₆ = -216 + 8 * (7 + t) * (3 * (threeU⁻¹ : Rˣ)) ^ 3 * 4 := by
      simp only [W, WeierstrassCurve.c₆, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆]; ring
    rw [hW, h3inv, one_pow, mul_one]; ring
omit [Fintype (ResidueField S)] in
private lemma mem_R_adjoin_r (lq : LocalQuadExt R K S L 2)
    (hF2 : Nat.card (ResidueField R) = 2)
    (h2_unif : valuation K (IsDiscreteValuationRing.maximalIdeal R) 2 =
      WithZero.exp (-1 : ℤ))
    (hd_case : valuation K (IsDiscreteValuationRing.maximalIdeal R) lq.d =
        WithZero.exp (-1 : ℤ) ∨
      ∃ m : R, lq.d = algebraMap R K (3 + 4 * m))
    (x : S) :
    ∃ a b : R, algebraMap S L x = algebraMap K L (algebraMap R K a) +
      algebraMap K L (algebraMap R K b) * lq.r := by
  obtain ⟨u, v, huv⟩ := lq.span (algebraMap S L x)
  have h2u_le : valuation K (IsDiscreteValuationRing.maximalIdeal R) (2 * u) ≤ 1 := by
    rw [← lq.val_le_one_iff_K]
    have heq : algebraMap K L (2 * u) = algebraMap S L (x + lq.σS x) := by
      simp only [map_add, map_mul, map_ofNat, lq.algebraMap_σS, huv, AlgEquiv.commutes, lq.hσ_r]; ring
    rw [heq]; exact valuation_le_one _ _
  have hnorm_le : valuation K (IsDiscreteValuationRing.maximalIdeal R) (u ^ 2 - lq.d * v ^ 2) ≤ 1 := by
    rw [← lq.val_le_one_iff_K]
    have heq : algebraMap K L (u ^ 2 - lq.d * v ^ 2) = algebraMap S L (x * lq.σS x) := by
      simp only [map_sub, map_add, map_mul, map_pow, lq.algebraMap_σS, huv, AlgEquiv.commutes,
        lq.hσ_r, ← lq.hr]; ring
    rw [heq]; exact valuation_le_one _ _
  have hu_le : valuation K (IsDiscreteValuationRing.maximalIdeal R) u ≤ 1 := by
    by_contra hgt; push Not at hgt
    have hu_ne : u ≠ 0 := fun h0 => by rw [h0, map_zero] at hgt; exact not_lt_of_ge zero_le hgt
    obtain ⟨mu, hmu⟩ := WithZero.ne_zero_iff_exists.mp
      ((_root_.map_ne_zero (valuation K (IsDiscreteValuationRing.maximalIdeal R))).mpr hu_ne)
    have hmu' : valuation K (IsDiscreteValuationRing.maximalIdeal R) u =
        WithZero.exp (Multiplicative.toAdd mu) := by rw [← hmu]; rfl
    have hmu_gt : 0 < Multiplicative.toAdd mu := by
      rw [hmu', ← WithZero.exp_zero, exp_lt_exp_iff] at hgt; exact hgt
    have hmu_le : Multiplicative.toAdd mu ≤ 1 := by
      rw [map_mul, h2_unif, hmu', ← WithZero.exp_add, exp_le_one_iff] at h2u_le; omega
    have hmu_eq : Multiplicative.toAdd mu = 1 := by omega
    have hu_val : valuation K (IsDiscreteValuationRing.maximalIdeal R) u =
        WithZero.exp (1 : ℤ) := by
      rw [hmu', hmu_eq]
    have h2u_val : valuation K (IsDiscreteValuationRing.maximalIdeal R) (2 * u) = 1 := by
      rw [map_mul, h2_unif, hu_val, ← WithZero.exp_add]; simp
    obtain ⟨u1, hu1⟩ := IsDiscreteValuationRing.exists_lift_of_le_one h2u_val.le
    have hu1_u : IsUnit u1 := notMem_maximalIdeal.mp ((valuation_eq_one_iff_notMem _).mp (hu1 ▸ h2u_val))
    have hu2_val : valuation K (IsDiscreteValuationRing.maximalIdeal R) (u ^ 2) =
        WithZero.exp (2 : ℤ) := by
      rw [map_pow, hu_val, ← WithZero.exp_nsmul]; rfl
    have hdv2_val : valuation K (IsDiscreteValuationRing.maximalIdeal R) (lq.d * v ^ 2) =
        WithZero.exp (2 : ℤ) := by
      by_contra hne
      have h1 : valuation K (IsDiscreteValuationRing.maximalIdeal R) (u ^ 2 - lq.d * v ^ 2) =
          max (valuation K (IsDiscreteValuationRing.maximalIdeal R) (u ^ 2))
              (valuation K (IsDiscreteValuationRing.maximalIdeal R) (lq.d * v ^ 2)) := by
        rw [sub_eq_add_neg, ← Valuation.map_neg _ (lq.d * v ^ 2)]
        exact val_map_add_eq_max_of_ne _ (by rw [Valuation.map_neg]; exact fun h => hne (h.symm.trans hu2_val))
      rw [h1, hu2_val] at hnorm_le
      have h2le : WithZero.exp (2 : ℤ) ≤ 1 := (le_max_left _ _).trans hnorm_le
      rw [exp_le_one_iff] at h2le; omega
    rcases hd_case with hd_m1 | ⟨m, hd_eq⟩
    · rw [map_mul, hd_m1, map_pow] at hdv2_val
      have hv_ne : v ≠ 0 := fun h0 => by
        rw [h0, map_zero, zero_pow (by decide : 2 ≠ 0), mul_zero] at hdv2_val
        exact WithZero.zero_ne_coe hdv2_val
      obtain ⟨mv, hmv⟩ := WithZero.ne_zero_iff_exists.mp
        ((_root_.map_ne_zero (valuation K (IsDiscreteValuationRing.maximalIdeal R))).mpr hv_ne)
      have hmv' : valuation K (IsDiscreteValuationRing.maximalIdeal R) v =
          WithZero.exp (Multiplicative.toAdd mv) := by rw [← hmv]; rfl
      rw [hmv', ← WithZero.exp_nsmul, ← WithZero.exp_add, WithZero.exp_inj] at hdv2_val
      simp only [nsmul_eq_mul, Nat.cast_ofNat] at hdv2_val
      omega
    · have hdR_u : IsUnit (3 + 4 * m : R) := by
        rw [← notMem_maximalIdeal, ← residue_eq_zero_iff]
        rw [map_add, map_mul, map_ofNat, map_ofNat]
        have h2 := two_eq_zero_res hF2
        intro h0
        exact one_ne_zero (by linear_combination h0 - (1 + 2 * residue R m) * h2 : (1 : ResidueField R) = 0)
      have hd1 : valuation K (IsDiscreteValuationRing.maximalIdeal R) lq.d = 1 := by
        rw [hd_eq]; exact (valuation_eq_one_iff_notMem _).mpr (notMem_maximalIdeal.mpr hdR_u)
      rw [map_mul, hd1, one_mul, map_pow] at hdv2_val
      have h2v_val : valuation K (IsDiscreteValuationRing.maximalIdeal R) (2 * v) = 1 := by
        have hv2 : valuation K (IsDiscreteValuationRing.maximalIdeal R) (2 * v) ^ 2 = 1 := by
          rw [map_mul, mul_pow, h2_unif, hdv2_val, ← WithZero.exp_nsmul, ← WithZero.exp_add]
          simp
        exact (pow_eq_one_iff_of_nonneg zero_le (by decide : 2 ≠ 0)).mp hv2
      obtain ⟨v1, hv1⟩ := IsDiscreteValuationRing.exists_lift_of_le_one h2v_val.le
      have hv1_u : IsUnit v1 := notMem_maximalIdeal.mp ((valuation_eq_one_iff_notMem _).mp (hv1 ▸ h2v_val))
      obtain ⟨nR, hnR⟩ := IsDiscreteValuationRing.exists_lift_of_le_one hnorm_le
      have h4eq : u1 ^ 2 - (3 + 4 * m) * v1 ^ 2 = 4 * nR := by
        apply IsFractionRing.injective R K
        rw [map_sub, map_pow, map_mul, map_pow, map_mul, map_ofNat, ← hd_eq, hu1, hv1, hnR]
        ring
      obtain ⟨tu, htu⟩ := odd_sq_mod_four hF2 h2_unif u1 hu1_u
      obtain ⟨tv, htv⟩ := odd_sq_mod_four hF2 h2_unif v1 hv1_u
      rw [htu, htv] at h4eq
      have h2R0 : (2 : R) ≠ 0 := fun h0 => lq.h2K (by rw [← map_ofNat (algebraMap R K) 2, h0, map_zero])
      exact not_two_dvd_one h2_unif ⟨-nR + tu - 3 * tv - m * (1 + 4 * tv),
        mul_left_cancel₀ h2R0 (by linear_combination -h4eq)⟩
  have hdv2_le : valuation K (IsDiscreteValuationRing.maximalIdeal R) (lq.d * v ^ 2) ≤ 1 := by
    have heq : lq.d * v ^ 2 = u ^ 2 - (u ^ 2 - lq.d * v ^ 2) := by ring
    rw [heq, sub_eq_add_neg]
    exact (Valuation.map_add _ _ _).trans
      (max_le (by rw [map_pow]; exact pow_le_one₀ zero_le hu_le) (by rw [Valuation.map_neg]; exact hnorm_le))
  have hv_le : valuation K (IsDiscreteValuationRing.maximalIdeal R) v ≤ 1 := by
    by_contra hgt; push Not at hgt
    have hv_ne : v ≠ 0 := fun h0 => by rw [h0, map_zero] at hgt; exact not_lt_of_ge zero_le hgt
    obtain ⟨mv, hmv⟩ := WithZero.ne_zero_iff_exists.mp
      ((_root_.map_ne_zero (valuation K (IsDiscreteValuationRing.maximalIdeal R))).mpr hv_ne)
    have hmv' : valuation K (IsDiscreteValuationRing.maximalIdeal R) v =
        WithZero.exp (Multiplicative.toAdd mv) := by rw [← hmv]; rfl
    have hmv_gt : 0 < Multiplicative.toAdd mv := by
      rw [hmv', ← WithZero.exp_zero, exp_lt_exp_iff] at hgt; exact hgt
    rcases hd_case with hd_m1 | ⟨m, hd_eq⟩
    · rw [map_mul, hd_m1, map_pow, hmv', ← WithZero.exp_nsmul, ← WithZero.exp_add, exp_le_one_iff] at hdv2_le
      simp only [nsmul_eq_mul, Nat.cast_ofNat] at hdv2_le
      omega
    · have hdR_u : IsUnit (3 + 4 * m : R) := by
        rw [← notMem_maximalIdeal, ← residue_eq_zero_iff, map_add, map_mul, map_ofNat, map_ofNat]
        have h2 := two_eq_zero_res hF2
        intro h0
        exact one_ne_zero (by linear_combination h0 - (1 + 2 * residue R m) * h2 : (1 : ResidueField R) = 0)
      have hd1 : valuation K (IsDiscreteValuationRing.maximalIdeal R) lq.d = 1 := by
        rw [hd_eq]; exact (valuation_eq_one_iff_notMem _).mpr (notMem_maximalIdeal.mpr hdR_u)
      rw [map_mul, hd1, one_mul, map_pow] at hdv2_le
      exact not_le_of_gt (one_lt_pow₀ hgt (by decide : 2 ≠ 0)) hdv2_le
  obtain ⟨a, ha⟩ := IsDiscreteValuationRing.exists_lift_of_le_one hu_le
  obtain ⟨b, hb⟩ := IsDiscreteValuationRing.exists_lift_of_le_one hv_le
  exact ⟨a, b, by rw [ha, hb, ← huv]⟩
omit [Fintype (ResidueField S)] in
private lemma two_adic_square_class (lq : LocalQuadExt R K S L 2)
    (hF2 : Nat.card (ResidueField R) = 2)
    (h2_unif : valuation K (IsDiscreteValuationRing.maximalIdeal R) 2 =
      WithZero.exp (-1 : ℤ))
    (hd_case : valuation K (IsDiscreteValuationRing.maximalIdeal R) lq.d =
        WithZero.exp (-1 : ℤ) ∨
      ∃ m : R, lq.d = algebraMap R K (3 + 4 * m))
    (γ : K) (z : L) (hz : z ≠ 0) (α : S)
    (hγ : algebraMap K L γ = z ^ 2 * (1 + 4 * algebraMap S L α)) :
    (∃ (c : K) (t : R), c ≠ 0 ∧ γ = c ^ 2 * algebraMap R K (1 + 4 * t)) ∨
    (∃ (c : K) (t : R), c ≠ 0 ∧ γ = c ^ 2 * lq.d * algebraMap R K (1 + 4 * t)) := by
  have hd_le : valuation K (IsDiscreteValuationRing.maximalIdeal R) lq.d ≤ 1 := by
    rcases hd_case with h | ⟨m, hm⟩
    · rw [h, exp_le_one_iff]; omega
    · rw [hm]; exact valuation_le_one _ _
  obtain ⟨dR, hdR⟩ := IsDiscreteValuationRing.exists_lift_of_le_one hd_le
  obtain ⟨a₀, b₀, hz_eq⟩ := lq.span z
  have hmax_ne : max (valuation K (IsDiscreteValuationRing.maximalIdeal R) a₀)
      (valuation K (IsDiscreteValuationRing.maximalIdeal R) b₀) ≠ 0 := by
    intro h0
    have ha0 : a₀ = 0 := (_root_.map_eq_zero _).mp (le_antisymm ((le_max_left _ _).trans h0.le) zero_le)
    have hb0 : b₀ = 0 := (_root_.map_eq_zero _).mp (le_antisymm ((le_max_right _ _).trans h0.le) zero_le)
    exact hz (by rw [hz_eq, ha0, hb0]; simp)
  obtain ⟨mM, hmM⟩ := WithZero.ne_zero_iff_exists.mp hmax_ne
  let n : ℤ := -Multiplicative.toAdd mM
  let c : K := (2 : K) ^ n
  have hc0 : c ≠ 0 := zpow_ne_zero n lq.h2K
  have hc_val : valuation K (IsDiscreteValuationRing.maximalIdeal R) c = (mM : WithZero (Multiplicative ℤ)) := by
    dsimp only [c]; rw [map_zpow₀, h2_unif, ← WithZero.exp_zsmul]
    change WithZero.exp (n • (-1 : ℤ)) = WithZero.exp (Multiplicative.toAdd mM)
    congr 1; dsimp only [n]; simp
  have ha_le : valuation K (IsDiscreteValuationRing.maximalIdeal R) (a₀ / c) ≤ 1 := by
    rw [map_div₀, hc_val, hmM]; exact div_le_one_of_le₀ (le_max_left _ _) zero_le
  have hb_le : valuation K (IsDiscreteValuationRing.maximalIdeal R) (b₀ / c) ≤ 1 := by
    rw [map_div₀, hc_val, hmM]; exact div_le_one_of_le₀ (le_max_right _ _) zero_le
  obtain ⟨a, ha⟩ := IsDiscreteValuationRing.exists_lift_of_le_one ha_le
  obtain ⟨b, hb⟩ := IsDiscreteValuationRing.exists_lift_of_le_one hb_le
  have hab_unit : IsUnit a ∨ IsUnit b := by
    have hmax1 : max (valuation K (IsDiscreteValuationRing.maximalIdeal R) (algebraMap R K a))
        (valuation K (IsDiscreteValuationRing.maximalIdeal R) (algebraMap R K b)) = 1 := by
      rw [ha, hb, map_div₀, map_div₀]
      rcases le_total (valuation K (IsDiscreteValuationRing.maximalIdeal R) a₀)
          (valuation K (IsDiscreteValuationRing.maximalIdeal R) b₀) with hle | hle
      · have hne_b : valuation K (IsDiscreteValuationRing.maximalIdeal R) b₀ ≠ 0 := by
          rw [← max_eq_right hle]; exact hmax_ne
        rw [max_eq_right (div_le_div_of_nonneg_right hle zero_le), hc_val, hmM, max_eq_right hle,
          div_self hne_b]
      · have hne_a : valuation K (IsDiscreteValuationRing.maximalIdeal R) a₀ ≠ 0 := by
          rw [← max_eq_left hle]; exact hmax_ne
        rw [max_eq_left (div_le_div_of_nonneg_right hle zero_le), hc_val, hmM, max_eq_left hle,
          div_self hne_a]
    rcases max_choice (valuation K (IsDiscreteValuationRing.maximalIdeal R) (algebraMap R K a))
        (valuation K (IsDiscreteValuationRing.maximalIdeal R) (algebraMap R K b)) with h | h
    · left; rw [h] at hmax1; exact notMem_maximalIdeal.mp ((valuation_eq_one_iff_notMem _).mp hmax1)
    · right; rw [h] at hmax1; exact notMem_maximalIdeal.mp ((valuation_eq_one_iff_notMem _).mp hmax1)
  obtain ⟨u, v, hα_eq⟩ := mem_R_adjoin_r lq hF2 h2_unif hd_case α
  have hr0 : lq.r ≠ 0 := fun h0 => lq.hd ((algebraMap K L).injective (by rw [← lq.hr, h0]; simp))
  have hlin_ind (x y : K) (h : algebraMap K L x + algebraMap K L y * lq.r = 0) : x = 0 ∧ y = 0 := by
    have hσ := congrArg lq.σ h
    simp only [map_add, map_mul, map_zero, AlgEquiv.commutes, lq.hσ_r, mul_neg] at hσ
    have h2x : (2 : L) * algebraMap K L x = 0 := by linear_combination h + hσ
    have hx : x = 0 := (algebraMap K L).injective (by
      rw [map_zero]; exact (mul_eq_zero.mp h2x).resolve_left lq.h2L)
    have hyr : algebraMap K L y * lq.r = 0 := by rw [hx, map_zero, zero_add] at h; exact h
    have hy : y = 0 := (algebraMap K L).injective (by
      rw [map_zero]; exact (mul_eq_zero.mp hyr).resolve_right hr0)
    exact ⟨hx, hy⟩
  have hγ'_eq : algebraMap K L (γ / c ^ 2) =
      (algebraMap K L (algebraMap R K a) + algebraMap K L (algebraMap R K b) * lq.r) ^ 2 *
        (1 + 4 * (algebraMap K L (algebraMap R K u) + algebraMap K L (algebraMap R K v) * lq.r)) := by
    have hz_c : z = algebraMap K L c *
        (algebraMap K L (algebraMap R K a) + algebraMap K L (algebraMap R K b) * lq.r) := by
      rw [hz_eq, ha, hb, map_div₀, map_div₀]
      have hcL : algebraMap K L c ≠ 0 := (map_ne_zero_iff _ (algebraMap K L).injective).mpr hc0
      field_simp [hcL]
    rw [map_div₀, map_pow, hγ, hz_c, hα_eq]
    have hcL : algebraMap K L c ≠ 0 := (map_ne_zero_iff _ (algebraMap K L).injective).mpr hc0
    field_simp [hcL]
  let γR : R := (a ^ 2 + dR * b ^ 2) * (1 + 4 * u) + 8 * dR * a * b * v
  have hcomb : algebraMap K L (γ / c ^ 2 - algebraMap R K γR) +
      algebraMap K L (algebraMap R K (-(2 * a * b * (1 + 4 * u) + 4 * (a ^ 2 + dR * b ^ 2) * v))) * lq.r = 0 := by
    have h1 := hγ'_eq
    simp only [γR, map_sub, map_add, map_mul, map_pow, map_neg, map_one, map_ofNat, hdR]
    linear_combination h1 + (algebraMap K L (algebraMap R K b) ^ 2 * (1 + 4 * algebraMap K L (algebraMap R K u)) +
      8 * algebraMap K L (algebraMap R K a) * algebraMap K L (algebraMap R K b) * algebraMap K L (algebraMap R K v) +
      4 * algebraMap K L (algebraMap R K b) ^ 2 * algebraMap K L (algebraMap R K v) * lq.r) * lq.hr
  obtain ⟨hEq1, hEq2K⟩ := hlin_ind _ _ hcomb
  have hγ_c2 : γ = c ^ 2 * algebraMap R K γR := by
    have : γ / c ^ 2 = algebraMap R K γR := sub_eq_zero.mp hEq1
    rw [← this, mul_div_cancel₀ _ (pow_ne_zero 2 hc0)]
  have h2R0 : (2 : R) ≠ 0 := fun h0 => lq.h2K (by rw [← map_ofNat (algebraMap R K) 2, h0, map_zero])
  have hEq2 : a * b * (1 + 4 * u) + 2 * (a ^ 2 + dR * b ^ 2) * v = 0 := by
    have h1 : 2 * a * b * (1 + 4 * u) + 4 * (a ^ 2 + dR * b ^ 2) * v = 0 :=
      IsFractionRing.injective R K (by rw [map_zero]; exact neg_eq_zero.mp (by rwa [map_neg] at hEq2K))
    exact mul_left_cancel₀ h2R0 (by linear_combination h1)
  have h14u_u : IsUnit (1 + 4 * u) := by
    rw [← notMem_maximalIdeal, ← residue_eq_zero_iff, map_add, map_one, map_mul, map_ofNat]
    have h2 := two_eq_zero_res hF2
    intro h0; exact one_ne_zero (by linear_combination h0 - 2 * residue R u * h2 : (1 : ResidueField R) = 0)
  by_cases ha_u : IsUnit a
  ·
    have hnb : ¬ IsUnit b := by
      intro hb_u
      have habu : IsUnit (a * b * (1 + 4 * u)) := (ha_u.mul hb_u).mul h14u_u
      obtain ⟨w, hw⟩ := habu.exists_right_inv
      exact not_two_dvd_one h2_unif ⟨-((a ^ 2 + dR * b ^ 2) * v * w), by linear_combination -hw + hEq2 * w⟩
    obtain ⟨b₁, rfl⟩ := two_dvd_of_not_isUnit h2_unif b hnb
    obtain ⟨ta, hta⟩ := odd_sq_mod_four hF2 h2_unif a ha_u
    left
    refine ⟨c, ta + dR * b₁ ^ 2 + u + 4 * ta * u + 4 * dR * b₁ ^ 2 * u + 4 * dR * a * b₁ * v, hc0, ?_⟩
    rw [hγ_c2]; congr 1
    dsimp only [γR]; rw [hta]; ring
  ·
    have hb_u : IsUnit b := hab_unit.resolve_left ha_u
    obtain ⟨a₁, rfl⟩ := two_dvd_of_not_isUnit h2_unif a ha_u
    rcases hd_case with hd_m1 | ⟨m, hd_eq⟩
    ·
      have hdR_2 : ∃ d₁ : R, dR = 2 * d₁ :=
        two_dvd_of_not_isUnit h2_unif dR (by
          intro hu
          have h1 : valuation K (IsDiscreteValuationRing.maximalIdeal R) lq.d = 1 := by
            rw [← hdR]; exact (valuation_eq_one_iff_notMem _).mpr (notMem_maximalIdeal.mpr hu)
          rw [hd_m1] at h1
          have : (-1 : ℤ) = 0 := WithZero.exp_eq_one.mp h1
          omega)
      obtain ⟨d₁, hd₁⟩ := hdR_2
      have hd₁_u : IsUnit d₁ := by
        have hv1 : valuation K (IsDiscreteValuationRing.maximalIdeal R) (algebraMap R K d₁) = 1 := by
          have h1 : valuation K (IsDiscreteValuationRing.maximalIdeal R) (algebraMap R K dR) =
              WithZero.exp (-1 : ℤ) := hdR.symm ▸ hd_m1
          rw [hd₁, map_mul, map_ofNat, map_mul, h2_unif] at h1
          exact mul_left_cancel₀ WithZero.coe_ne_zero (h1.trans (mul_one _).symm)
        exact notMem_maximalIdeal.mp ((valuation_eq_one_iff_notMem _).mp hv1)
      have hna₁ : ¬ IsUnit a₁ := by
        intro ha₁_u
        have hEq2' : a₁ * b * (1 + 4 * u) + 2 * (2 * a₁ ^ 2 + d₁ * b ^ 2) * v = 0 :=
          mul_left_cancel₀ h2R0 (by rw [hd₁] at hEq2; linear_combination hEq2)
        obtain ⟨w, hw⟩ := ((ha₁_u.mul hb_u).mul h14u_u).exists_right_inv
        exact not_two_dvd_one h2_unif ⟨-((2 * a₁ ^ 2 + d₁ * b ^ 2) * v * w), by linear_combination -hw + hEq2' * w⟩
      obtain ⟨a₂, rfl⟩ := two_dvd_of_not_isUnit h2_unif a₁ hna₁
      obtain ⟨tb, htb⟩ := odd_sq_mod_four hF2 h2_unif b hb_u
      let d1U : Rˣ := hd₁_u.unit
      have hd1_inv : d₁ * (d1U⁻¹ : Rˣ) = 1 := d1U.mul_inv
      right
      refine ⟨c, tb + u + 4 * tb * u + 2 * a₂ ^ 2 * (d1U⁻¹ : Rˣ) * (1 + 4 * u) + 8 * a₂ * b * v, hc0, ?_⟩
      rw [hγ_c2, ← hdR, mul_assoc, ← map_mul]; congr 2
      dsimp only [γR]
      rw [hd₁, htb]
      calc ((2 * (2 * a₂)) ^ 2 + 2 * d₁ * (1 + 4 * tb)) * (1 + 4 * u) + 8 * (2 * d₁) * (2 * (2 * a₂)) * b * v
          = 16 * a₂ ^ 2 * (1 + 4 * u) * (d₁ * (d1U⁻¹ : Rˣ)) +
              2 * d₁ * ((1 + 4 * tb) * (1 + 4 * u) + 32 * a₂ * b * v) := by rw [hd1_inv]; ring
        _ = 2 * d₁ * (1 + 4 * (tb + u + 4 * tb * u + 2 * a₂ ^ 2 * (d1U⁻¹ : Rˣ) * (1 + 4 * u) + 8 * a₂ * b * v)) := by
            ring
    ·
      have hdR_eq : dR = 3 + 4 * m := IsFractionRing.injective R K (hdR.trans hd_eq)
      have hdR_u : IsUnit dR := by
        rw [hdR_eq, ← notMem_maximalIdeal, ← residue_eq_zero_iff, map_add, map_mul, map_ofNat, map_ofNat]
        have h2 := two_eq_zero_res hF2
        intro h0; exact one_ne_zero (by linear_combination h0 - (1 + 2 * residue R m) * h2 : (1 : ResidueField R) = 0)
      obtain ⟨tdb, htdb⟩ := odd_sq_mod_four hF2 h2_unif (dR * b) (hdR_u.mul hb_u)
      right
      refine ⟨c / lq.d, tdb + u + 4 * tdb * u + dR * (a₁ ^ 2 * (1 + 4 * u) + 4 * dR * a₁ * b * v),
        div_ne_zero hc0 lq.hd, ?_⟩
      have hdγ : dR * γR = 1 + 4 * (tdb + u + 4 * tdb * u + dR * (a₁ ^ 2 * (1 + 4 * u) + 4 * dR * a₁ * b * v)) := by
        dsimp only [γR]
        have h1 : dR * (((2 * a₁) ^ 2 + dR * b ^ 2) * (1 + 4 * u) + 8 * dR * (2 * a₁) * b * v) =
            (dR * b) ^ 2 * (1 + 4 * u) + 4 * dR * (a₁ ^ 2 * (1 + 4 * u) + 4 * dR * a₁ * b * v) := by ring
        rw [h1, htdb]; ring
      rw [← hdγ, map_mul, hdR, hγ_c2]
      field_simp [lq.hd]
omit [Fintype (ResidueField S)] in
private lemma ramified_char2_converse_ordinary (lq : LocalQuadExt R K S L 2)
    (hF2 : Nat.card (ResidueField R) = 2)
    (h2_unif : valuation K (IsDiscreteValuationRing.maximalIdeal R) 2 =
      WithZero.exp (-1 : ℤ))
    (hd_case : valuation K (IsDiscreteValuationRing.maximalIdeal R) lq.d =
        WithZero.exp (-1 : ℤ) ∨
      ∃ m : R, lq.d = algebraMap R K (3 + 4 * m))
    (E : WeierstrassCurve K) [E.IsElliptic]
    (WS : WeierstrassCurve S) (C : VariableChange L)
    (hC : C • E.map (algebraMap K L) = WS.map (algebraMap S L))
    (hc4 : valuation L (IsDiscreteValuationRing.maximalIdeal S) (WS.map (algebraMap S L)).c₄ = 1) :
    (∃ (J : VariableChange K) (WR : WeierstrassCurve R),
      J • E = WR.map (algebraMap R K) ∧
      (valuation K (IsDiscreteValuationRing.maximalIdeal R) (algebraMap R K WR.Δ) = 1 ∨
       valuation K (IsDiscreteValuationRing.maximalIdeal R) (algebraMap R K WR.c₄) = 1)) ∨
    (∃ (J : VariableChange K) (WR : WeierstrassCurve R),
      J • twist lq.d E = WR.map (algebraMap R K) ∧
      (valuation K (IsDiscreteValuationRing.maximalIdeal R) (algebraMap R K WR.Δ) = 1 ∨
       valuation K (IsDiscreteValuationRing.maximalIdeal R) (algebraMap R K WR.c₄) = 1)) := by
  have h3K : (3 : K) ≠ 0 := by
    have h3u := three_isUnit_of_F2 hF2
    intro h0; exact h3u.ne_zero (IsFractionRing.injective R K (by simpa [map_ofNat] using h0))
  have hbuild (F : WeierstrassCurve K) [F.IsElliptic] (CF : VariableChange L)
      (hCF : CF • F.map (algebraMap K L) = WS.map (algebraMap S L))
      (hFc4_ne : F.c₄ ≠ 0) (hWS_c6_v : valuation L (IsDiscreteValuationRing.maximalIdeal S) (WS.map (algebraMap S L)).c₆ = 1)
      (c : K) (t : R) (hc0 : c ≠ 0)
      (hγ_eq : -F.c₆ / F.c₄ = c ^ 2 * algebraMap R K (1 + 4 * t)) :
      ∃ (J : VariableChange K) (WR : WeierstrassCurve R),
        J • F = WR.map (algebraMap R K) ∧
        (valuation K (IsDiscreteValuationRing.maximalIdeal R) (algebraMap R K WR.Δ) = 1 ∨
         valuation K (IsDiscreteValuationRing.maximalIdeal R) (algebraMap R K WR.c₄) = 1) := by
    let uK : L := (CF.u⁻¹ : Lˣ)
    have hCF_c4 : (WS.map (algebraMap S L)).c₄ = uK ^ 4 * algebraMap K L F.c₄ := by
      have := congrArg WeierstrassCurve.c₄ hCF
      simpa [variableChange_c₄, WeierstrassCurve.map_c₄, uK] using this.symm
    have hCF_c6 : (WS.map (algebraMap S L)).c₆ = uK ^ 6 * algebraMap K L F.c₆ := by
      have := congrArg WeierstrassCurve.c₆ hCF
      simpa [variableChange_c₆, WeierstrassCurve.map_c₆, uK] using this.symm
    have hCF_Δ : (WS.map (algebraMap S L)).Δ = uK ^ 12 * algebraMap K L F.Δ := by
      have := congrArg WeierstrassCurve.Δ hCF
      simpa [variableChange_Δ, WeierstrassCurve.map_Δ, uK] using this.symm
    have h14t_u : IsUnit (1 + 4 * t) := by
      rw [← notMem_maximalIdeal, ← residue_eq_zero_iff, map_add, map_one, map_mul, map_ofNat]
      have h2 := two_eq_zero_res hF2
      intro h0; exact one_ne_zero (by linear_combination h0 - 2 * residue R t * h2 : (1 : ResidueField R) = 0)
    have h14t_v : valuation K (IsDiscreteValuationRing.maximalIdeal R) (algebraMap R K (1 + 4 * t)) = 1 :=
      (valuation_eq_one_iff_notMem _).mpr (notMem_maximalIdeal.mpr h14t_u)
    have hγ_vR : valuation K (IsDiscreteValuationRing.maximalIdeal R) (-F.c₆ / F.c₄) =
        valuation K (IsDiscreteValuationRing.maximalIdeal R) c ^ 2 := by
      rw [hγ_eq, map_mul, map_pow, h14t_v, mul_one]
    have hγ_vS : valuation L (IsDiscreteValuationRing.maximalIdeal S) (uK ^ 2) *
        valuation L (IsDiscreteValuationRing.maximalIdeal S) (algebraMap K L (-F.c₆ / F.c₄)) = 1 := by
      have huK0 : uK ≠ 0 := CF.u⁻¹.ne_zero
      have hFc4L : algebraMap K L F.c₄ ≠ 0 := (map_ne_zero_iff _ (algebraMap K L).injective).mpr hFc4_ne
      have h1 : uK ^ 2 * algebraMap K L (-F.c₆ / F.c₄) =
          -(WS.map (algebraMap S L)).c₆ / (WS.map (algebraMap S L)).c₄ := by
        rw [hCF_c4, hCF_c6, map_div₀, map_neg]; field_simp [huK0, hFc4L]
      rw [← map_mul, h1, map_div₀, Valuation.map_neg, hWS_c6_v, hc4, div_one]
    have huK2_eq : valuation L (IsDiscreteValuationRing.maximalIdeal S) uK ^ 2 *
        valuation K (IsDiscreteValuationRing.maximalIdeal R) c ^ 4 = 1 := by
      rw [lq.hv, hγ_vR, ← pow_mul, map_pow] at hγ_vS; exact hγ_vS
    have hc4'_v : valuation K (IsDiscreteValuationRing.maximalIdeal R) (c⁻¹ ^ 4 * F.c₄) = 1 := by
      have hsq : valuation K (IsDiscreteValuationRing.maximalIdeal R) (c⁻¹ ^ 4 * F.c₄) ^ 2 = 1 := by
        rw [← lq.hv]
        simp only [map_mul, map_pow, map_inv₀]
        have h1 : valuation L (IsDiscreteValuationRing.maximalIdeal S) (uK ^ 4 * algebraMap K L F.c₄) = 1 :=
          hCF_c4 ▸ hc4
        rw [map_mul, map_pow] at h1
        have h2 : valuation L (IsDiscreteValuationRing.maximalIdeal S) uK ^ 4 *
            valuation K (IsDiscreteValuationRing.maximalIdeal R) c ^ 8 = 1 := by
          have := congrArg (· ^ 2) huK2_eq
          simpa [mul_pow, ← pow_mul] using this
        have hcL_v : valuation L (IsDiscreteValuationRing.maximalIdeal S) (algebraMap K L c) =
            valuation K (IsDiscreteValuationRing.maximalIdeal R) c ^ 2 := lq.hv c
        rw [hcL_v]
        have hcv0 : valuation K (IsDiscreteValuationRing.maximalIdeal R) c ≠ 0 :=
          (_root_.map_ne_zero _).mpr hc0
        have : (valuation K (IsDiscreteValuationRing.maximalIdeal R) c ^ 2)⁻¹ ^ 4 *
            valuation L (IsDiscreteValuationRing.maximalIdeal S) (algebraMap K L F.c₄) =
            valuation L (IsDiscreteValuationRing.maximalIdeal S) uK ^ 4 *
              valuation L (IsDiscreteValuationRing.maximalIdeal S) (algebraMap K L F.c₄) := by
          congr 1
          apply mul_right_cancel₀ (pow_ne_zero 8 hcv0)
          rw [h2, inv_pow, ← pow_mul, inv_mul_cancel₀ (pow_ne_zero 8 hcv0)]
        rw [this, h1]
      exact (pow_eq_one_iff_of_nonneg zero_le (by decide : 2 ≠ 0)).mp hsq
    have hΔ'_le : valuation K (IsDiscreteValuationRing.maximalIdeal R) (c⁻¹ ^ 12 * F.Δ) ≤ 1 := by
      rw [← lq.val_le_one_iff_K]
      simp only [map_mul, map_pow, map_inv₀]
      have h1 : valuation L (IsDiscreteValuationRing.maximalIdeal S) (uK ^ 12 * algebraMap K L F.Δ) ≤ 1 := by
        rw [← hCF_Δ, WeierstrassCurve.map_Δ]; exact valuation_le_one _ WS.Δ
      rw [map_mul, map_pow] at h1
      have h2 : valuation L (IsDiscreteValuationRing.maximalIdeal S) uK ^ 12 *
          valuation K (IsDiscreteValuationRing.maximalIdeal R) c ^ 24 = 1 := by
        have := congrArg (· ^ 6) huK2_eq
        simpa [mul_pow, ← pow_mul] using this
      have hcv0 : valuation K (IsDiscreteValuationRing.maximalIdeal R) c ≠ 0 :=
        (_root_.map_ne_zero _).mpr hc0
      rw [lq.hv c]
      have heq : (valuation K (IsDiscreteValuationRing.maximalIdeal R) c ^ 2)⁻¹ ^ 12 =
          valuation L (IsDiscreteValuationRing.maximalIdeal S) uK ^ 12 := by
        apply mul_right_cancel₀ (pow_ne_zero 24 hcv0)
        rw [h2, inv_pow, ← pow_mul, inv_mul_cancel₀ (pow_ne_zero 24 hcv0)]
      rw [heq]; exact h1
    obtain ⟨c4R, hc4R⟩ := IsDiscreteValuationRing.exists_lift_of_le_one hc4'_v.le
    obtain ⟨ΔR, hΔR⟩ := IsDiscreteValuationRing.exists_lift_of_le_one hΔ'_le
    have hc4R_u : IsUnit c4R := notMem_maximalIdeal.mp ((valuation_eq_one_iff_notMem _).mp (hc4R ▸ hc4'_v))
    let c6R : R := -c4R * (1 + 4 * t)
    have hc6R : algebraMap R K c6R = c⁻¹ ^ 6 * F.c₆ := by
      dsimp only [c6R]; rw [map_mul, map_neg, hc4R]
      have h1 : F.c₆ = -F.c₄ * (c ^ 2 * algebraMap R K (1 + 4 * t)) := by
        have := (div_eq_iff hFc4_ne).mp hγ_eq; linear_combination -this
      rw [h1]; field_simp [hc0]
    have hrelR : c4R ^ 3 - c6R ^ 2 = 1728 * ΔR := by
      apply IsFractionRing.injective R K
      rw [map_sub, map_pow, map_pow, hc4R, hc6R, map_mul, map_ofNat, hΔR]
      have hFrel : F.c₄ ^ 3 - F.c₆ ^ 2 = 1728 * F.Δ := c4_cube_sub_c6_sq_eq F
      calc (c⁻¹ ^ 4 * F.c₄) ^ 3 - (c⁻¹ ^ 6 * F.c₆) ^ 2
          = c⁻¹ ^ 12 * (F.c₄ ^ 3 - F.c₆ ^ 2) := by ring
        _ = 1728 * (c⁻¹ ^ 12 * F.Δ) := by rw [hFrel]; ring
    have hc6R_mod4 : ∃ s : R, c6R = -1 + 4 * s := by
      obtain ⟨tc4, htc4⟩ := odd_sq_mod_four hF2 h2_unif c4R hc4R_u
      have h1 : c4R ^ 3 = c4R ^ 2 * (1 + 4 * t) ^ 2 + 1728 * ΔR := by
        have : c4R ^ 3 = c6R ^ 2 + 1728 * ΔR := by linear_combination hrelR
        rw [this]; dsimp only [c6R]; ring
      have hc4_mod : c4R * (1 + 4 * tc4) = 1 + 4 * (tc4 + 2 * c4R ^ 2 * t + 4 * c4R ^ 2 * t ^ 2 + 432 * ΔR) := by
        rw [← htc4]; linear_combination h1 + htc4
      have hc4_1 : c4R = 1 + 4 * (tc4 + 2 * c4R ^ 2 * t + 4 * c4R ^ 2 * t ^ 2 + 432 * ΔR - c4R * tc4) := by
        linear_combination hc4_mod
      refine ⟨-(tc4 + 2 * c4R ^ 2 * t + 4 * c4R ^ 2 * t ^ 2 + 432 * ΔR - c4R * tc4) - c4R * t, ?_⟩
      dsimp only [c6R]; linear_combination -hc4_1
    obtain ⟨W₀, hW₀_c4, hW₀_c6⟩ := exists_model_ordinary hF2 h2_unif c4R c6R ΔR hrelR hc4R_u hc6R_mod4
    let D0 : VariableChange K := ⟨Units.mk0 c hc0, 0, 0, 0⟩
    have hD0_c4 : (D0 • F).c₄ = (W₀.map (algebraMap R K)).c₄ := by
      rw [variableChange_c₄, WeierstrassCurve.map_c₄, hW₀_c4, hc4R]; simp [D0, Units.val_inv_eq_inv_val]
    have hD0_c6 : (D0 • F).c₆ = (W₀.map (algebraMap R K)).c₆ := by
      rw [variableChange_c₆, WeierstrassCurve.map_c₆, hW₀_c6, hc6R]; simp [D0, Units.val_inv_eq_inv_val]
    obtain ⟨C1, hC1⟩ := isomorphic_of_eq_c4_c6 lq.h2K h3K (D0 • F) (W₀.map (algebraMap R K)) hD0_c4 hD0_c6
    refine ⟨C1 * D0, W₀, by rw [mul_smul, hC1], Or.inr ?_⟩
    rw [hW₀_c4, hc4R, hc4'_v]
  have h2S_lt : valuation L (IsDiscreteValuationRing.maximalIdeal S) 2 < 1 := by
    rw [← map_ofNat (algebraMap K L) 2, lq.hv, h2_unif, ← WithZero.exp_nsmul, exp_lt_one_iff]
    norm_num
  have hWS_c4_u : IsUnit WS.c₄ :=
    notMem_maximalIdeal.mp ((valuation_eq_one_iff_notMem (K := L)
      (IsDiscreteValuationRing.maximalIdeal S) (r := WS.c₄)).mp (by rwa [← WeierstrassCurve.map_c₄]))
  have hWS_a1_u : IsUnit WS.a₁ := by
    by_contra hna1
    have ha1_lt : valuation L (IsDiscreteValuationRing.maximalIdeal S) (algebraMap S L WS.a₁) < 1 :=
      (valuation_lt_one_iff_mem (K := L) (IsDiscreteValuationRing.maximalIdeal S) WS.a₁).mpr
        ((mem_maximalIdeal WS.a₁).mpr (mem_nonunits_iff.mpr hna1))
    have hc4_lt : valuation L (IsDiscreteValuationRing.maximalIdeal S) (WS.map (algebraMap S L)).c₄ < 1 := by
      rw [WeierstrassCurve.map_c₄]
      have h1 : WS.c₄ = WS.a₁ ^ 4 + 2 * (4 * WS.a₁ ^ 2 * WS.a₂ + 8 * WS.a₂ ^ 2 - 12 * WS.b₄) := by
        simp only [WeierstrassCurve.c₄, WeierstrassCurve.b₂]; ring
      rw [h1, map_add, map_pow, map_mul, map_ofNat]
      refine (Valuation.map_add _ _ _).trans_lt (max_lt ?_ ?_)
      · rw [map_pow]; exact pow_lt_one₀ zero_le ha1_lt (by decide : 4 ≠ 0)
      · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le (valuation_le_one _ _)) h2S_lt
    exact hc4_lt.ne hc4
  have hWS_c6_v : valuation L (IsDiscreteValuationRing.maximalIdeal S) (WS.map (algebraMap S L)).c₆ = 1 := by
    rw [WeierstrassCurve.map_c₆]
    have h1 : WS.c₆ = -(WS.a₁ ^ 6) + 2 * (-6 * WS.a₁ ^ 4 * WS.a₂ - 24 * WS.a₁ ^ 2 * WS.a₂ ^ 2 -
        32 * WS.a₂ ^ 3 + 18 * WS.b₂ * WS.b₄ - 108 * WS.b₆) := by
      simp only [WeierstrassCurve.c₆, WeierstrassCurve.b₂]; ring
    rw [h1, map_add, map_neg, map_pow, map_mul, map_ofNat]
    have ha1_1 : valuation L (IsDiscreteValuationRing.maximalIdeal S) (algebraMap S L WS.a₁) = 1 :=
      (valuation_eq_one_iff_notMem _).mpr (notMem_maximalIdeal.mpr hWS_a1_u)
    have hlt : valuation L (IsDiscreteValuationRing.maximalIdeal S)
        (2 * algebraMap S L (-6 * WS.a₁ ^ 4 * WS.a₂ - 24 * WS.a₁ ^ 2 * WS.a₂ ^ 2 -
          32 * WS.a₂ ^ 3 + 18 * WS.b₂ * WS.b₄ - 108 * WS.b₆)) <
        valuation L (IsDiscreteValuationRing.maximalIdeal S) (-(algebraMap S L WS.a₁ ^ 6)) := by
      rw [Valuation.map_neg, map_pow, ha1_1, one_pow, map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le (valuation_le_one _ _)) h2S_lt
    rw [Valuation.map_add_eq_of_lt_left _ hlt, Valuation.map_neg, map_pow, ha1_1, one_pow]
  let a1U : Sˣ := hWS_a1_u.unit
  let c4U : Sˣ := hWS_c4_u.unit
  let P₁ : S := 3 * WS.a₁ ^ 4 * WS.a₂ + 12 * WS.a₁ ^ 2 * WS.a₂ ^ 2 + 16 * WS.a₂ ^ 3 -
      9 * WS.b₂ * WS.b₄ + 54 * WS.b₆
  let P₂ : S := 2 * WS.a₁ ^ 2 * WS.a₂ + 4 * WS.a₂ ^ 2 - 6 * WS.b₄
  let α : S := (P₁ - WS.a₁ ^ 2 * P₂) * (a1U⁻¹ : Sˣ) ^ 2 * (c4U⁻¹ : Sˣ)
  have hα_rel : -WS.c₆ = WS.a₁ ^ 2 * WS.c₄ * (1 + 4 * α) := by
    have hc4_e : WS.c₄ = WS.a₁ ^ 4 + 4 * P₂ := by
      simp only [P₂, WeierstrassCurve.c₄, WeierstrassCurve.b₂]; ring
    have hc6_e : -WS.c₆ = WS.a₁ ^ 6 + 4 * P₁ := by
      simp only [P₁, WeierstrassCurve.c₆, WeierstrassCurve.b₂]; ring
    have hdiff : -WS.c₆ - WS.a₁ ^ 2 * WS.c₄ = 4 * (P₁ - WS.a₁ ^ 2 * P₂) := by
      rw [hc6_e, hc4_e]; ring
    have ha1_inv : WS.a₁ * (a1U⁻¹ : Sˣ) = 1 := a1U.mul_inv
    have hc4_inv : WS.c₄ * (c4U⁻¹ : Sˣ) = 1 := c4U.mul_inv
    have hmul : WS.a₁ ^ 2 * WS.c₄ * (4 * α) = 4 * (P₁ - WS.a₁ ^ 2 * P₂) := by
      dsimp only [α]
      calc WS.a₁ ^ 2 * WS.c₄ * (4 * ((P₁ - WS.a₁ ^ 2 * P₂) * (a1U⁻¹ : Sˣ) ^ 2 * (c4U⁻¹ : Sˣ)))
          = 4 * (P₁ - WS.a₁ ^ 2 * P₂) * (WS.a₁ * (a1U⁻¹ : Sˣ)) ^ 2 * (WS.c₄ * (c4U⁻¹ : Sˣ)) := by ring
        _ = 4 * (P₁ - WS.a₁ ^ 2 * P₂) := by rw [ha1_inv, hc4_inv, one_pow, mul_one, mul_one]
    linear_combination hdiff - hmul
  have hEc4_ne : E.c₄ ≠ 0 := by
    intro h0
    have h1 := congrArg WeierstrassCurve.c₄ hC
    rw [variableChange_c₄, WeierstrassCurve.map_c₄, h0, map_zero, mul_zero] at h1
    rw [← h1, map_zero] at hc4; exact WithZero.zero_ne_coe hc4
  let uK : L := (C.u⁻¹ : Lˣ)
  let z : L := algebraMap S L WS.a₁ / uK
  have hz : z ≠ 0 := div_ne_zero
    ((map_ne_zero_iff _ (IsFractionRing.injective S L)).mpr hWS_a1_u.ne_zero) C.u⁻¹.ne_zero
  have hγ_L : algebraMap K L (-E.c₆ / E.c₄) = z ^ 2 * (1 + 4 * algebraMap S L α) := by
    have hC4 : algebraMap S L WS.c₄ = uK ^ 4 * algebraMap K L E.c₄ := by
      have := congrArg WeierstrassCurve.c₄ hC
      simpa [variableChange_c₄, WeierstrassCurve.map_c₄, uK] using this.symm
    have hC6 : algebraMap S L WS.c₆ = uK ^ 6 * algebraMap K L E.c₆ := by
      have := congrArg WeierstrassCurve.c₆ hC
      simpa [variableChange_c₆, WeierstrassCurve.map_c₆, uK] using this.symm
    have hαL := congrArg (algebraMap S L) hα_rel
    simp only [map_neg, map_mul, map_pow, map_add, map_one, map_ofNat, hC4, hC6] at hαL
    have huK0 : uK ≠ 0 := C.u⁻¹.ne_zero
    have hEc4L : algebraMap K L E.c₄ ≠ 0 := (map_ne_zero_iff _ (algebraMap K L).injective).mpr hEc4_ne
    dsimp only [z]; rw [map_div₀, map_neg]
    field_simp [huK0, hEc4L]
    apply mul_left_cancel₀ (pow_ne_zero 4 huK0)
    linear_combination hαL
  rcases two_adic_square_class lq hF2 h2_unif hd_case (-E.c₆ / E.c₄) z hz α hγ_L with
      ⟨c, t, hc0, hγ_eq⟩ | ⟨c, t, hc0, hγ_eq⟩
  · exact Or.inl (hbuild E C hC hEc4_ne hWS_c6_v c t hc0 hγ_eq)
  · have hEd_ell : (twist lq.d E).IsElliptic := twist_isElliptic lq.h2K lq.hd E
    have hr0 : lq.r ≠ 0 := fun h0 => lq.hd ((algebraMap K L).injective (by rw [← lq.hr, h0]; simp))
    let D_tw : VariableChange L :=
      ⟨Units.mk0 lq.r⁻¹ (inv_ne_zero hr0), 0, 0, 0⟩ *
      ⟨1, 0, -(E.map (algebraMap K L)).a₁ / 2, -(E.map (algebraMap K L)).a₃ / 2⟩
    have hD_tw : D_tw • E.map (algebraMap K L) = (twist lq.d E).map (algebraMap K L) := by
      rw [twist_map]; exact twist_isomorphic_of_sq lq.h2L lq.hr hr0 _
    have hC' : (C * D_tw⁻¹) • (twist lq.d E).map (algebraMap K L) = WS.map (algebraMap S L) := by
      rw [mul_smul, ← hD_tw, inv_smul_smul, hC]
    have hEd_c4_ne : (twist lq.d E).c₄ ≠ 0 := by
      rw [twist_c₄ lq.h2K]; exact mul_ne_zero (pow_ne_zero 2 lq.hd) hEc4_ne
    have hγ'_eq : -(twist lq.d E).c₆ / (twist lq.d E).c₄ = (c * lq.d) ^ 2 * algebraMap R K (1 + 4 * t) := by
      rw [twist_c₆ lq.h2K, twist_c₄ lq.h2K]
      have h1 : -(lq.d ^ 3 * E.c₆) / (lq.d ^ 2 * E.c₄) = lq.d * (-E.c₆ / E.c₄) := by
        field_simp [lq.hd, hEc4_ne]
      rw [h1, hγ_eq]; ring
    exact Or.inr (hbuild (twist lq.d E) (C * D_tw⁻¹) hC' hEd_c4_ne hWS_c6_v (c * lq.d) t
      (mul_ne_zero hc0 lq.hd) hγ'_eq)
omit [Fintype (ResidueField S)] in
private lemma ramified_char2_converse_supersingular (lq : LocalQuadExt R K S L 2)
    (hF2 : Nat.card (ResidueField R) = 2)
    (h2_unif : valuation K (IsDiscreteValuationRing.maximalIdeal R) 2 =
      WithZero.exp (-1 : ℤ))
    (hd_case : valuation K (IsDiscreteValuationRing.maximalIdeal R) lq.d =
        WithZero.exp (-1 : ℤ) ∨
      ∃ m : R, lq.d = algebraMap R K (3 + 4 * m))
    (E : WeierstrassCurve K) [E.IsElliptic]
    (WS : WeierstrassCurve S) (C : VariableChange L)
    (hC : C • E.map (algebraMap K L) = WS.map (algebraMap S L))
    (hΔ : valuation L (IsDiscreteValuationRing.maximalIdeal S) (WS.map (algebraMap S L)).Δ = 1)
    (hc4_lt : valuation L (IsDiscreteValuationRing.maximalIdeal S) (WS.map (algebraMap S L)).c₄ < 1) :
    (∃ (J : VariableChange K) (WR : WeierstrassCurve R),
      J • E = WR.map (algebraMap R K) ∧
      (valuation K (IsDiscreteValuationRing.maximalIdeal R) (algebraMap R K WR.Δ) = 1 ∨
       valuation K (IsDiscreteValuationRing.maximalIdeal R) (algebraMap R K WR.c₄) = 1)) ∨
    (∃ (J : VariableChange K) (WR : WeierstrassCurve R),
      J • twist lq.d E = WR.map (algebraMap R K) ∧
      (valuation K (IsDiscreteValuationRing.maximalIdeal R) (algebraMap R K WR.Δ) = 1 ∨
       valuation K (IsDiscreteValuationRing.maximalIdeal R) (algebraMap R K WR.c₄) = 1)) := by
  have h3R_u : IsUnit (3 : R) := three_isUnit_of_F2 hF2
  have h3K : (3 : K) ≠ 0 := fun h0 => h3R_u.ne_zero (IsFractionRing.injective R K (by simpa [map_ofNat] using h0))
  have h2S_val : valuation L (IsDiscreteValuationRing.maximalIdeal S) (2 : L) =
      WithZero.exp (-2 : ℤ) := by
    rw [← map_ofNat (algebraMap K L) 2, lq.hv, h2_unif, ← WithZero.exp_nsmul]; rfl
  have h3S_val : valuation L (IsDiscreteValuationRing.maximalIdeal S) (3 : L) = 1 := by
    rw [← map_ofNat (algebraMap K L) 3, lq.hv, ← map_ofNat (algebraMap R K) 3,
      (valuation_eq_one_iff_notMem _).mpr (notMem_maximalIdeal.mpr h3R_u), one_pow]
  have h2S_lt : valuation L (IsDiscreteValuationRing.maximalIdeal S) (2 : L) < 1 := by
    rw [h2S_val, exp_lt_one_iff]; omega
  have ha1_lt : valuation L (IsDiscreteValuationRing.maximalIdeal S) (algebraMap S L WS.a₁) < 1 := by
    by_contra hge; push Not at hge
    have ha1_1 : valuation L (IsDiscreteValuationRing.maximalIdeal S) (algebraMap S L WS.a₁) = 1 :=
      le_antisymm (valuation_le_one _ _) hge
    have hc4_1 : valuation L (IsDiscreteValuationRing.maximalIdeal S) (WS.map (algebraMap S L)).c₄ = 1 := by
      rw [WeierstrassCurve.map_c₄]
      have h1 : WS.c₄ = WS.a₁ ^ 4 + 2 * (4 * WS.a₁ ^ 2 * WS.a₂ + 8 * WS.a₂ ^ 2 - 12 * WS.b₄) := by
        simp only [WeierstrassCurve.c₄, WeierstrassCurve.b₂]; ring
      rw [h1, map_add, map_pow, map_mul, map_ofNat]
      have hlt : valuation L (IsDiscreteValuationRing.maximalIdeal S)
          (2 * algebraMap S L (4 * WS.a₁ ^ 2 * WS.a₂ + 8 * WS.a₂ ^ 2 - 12 * WS.b₄)) <
          valuation L (IsDiscreteValuationRing.maximalIdeal S) (algebraMap S L WS.a₁ ^ 4) := by
        rw [map_pow, ha1_1, one_pow, map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le (valuation_le_one _ _)) h2S_lt
      rw [Valuation.map_add_eq_of_lt_left _ hlt, map_pow, ha1_1, one_pow]
    exact hc4_lt.ne hc4_1
  have ha3_1 : valuation L (IsDiscreteValuationRing.maximalIdeal S) (algebraMap S L WS.a₃) = 1 := by
    refine le_antisymm (valuation_le_one _ _) ?_
    by_contra hlt; push Not at hlt
    have hb2_lt : valuation L (IsDiscreteValuationRing.maximalIdeal S) (algebraMap S L WS.b₂) < 1 := by
      rw [WeierstrassCurve.b₂, map_add, map_pow, map_mul, map_ofNat]
      refine (Valuation.map_add _ _ _).trans_lt (max_lt ?_ ?_)
      · rw [map_pow]; exact pow_lt_one₀ zero_le ha1_lt (by decide : 2 ≠ 0)
      · have h4_lt : valuation L (IsDiscreteValuationRing.maximalIdeal S) (4 : L) < 1 := by
          rw [show (4 : L) = 2 ^ 2 by ring, map_pow]; exact pow_lt_one₀ zero_le h2S_lt (by decide : 2 ≠ 0)
        rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le (valuation_le_one _ _)) h4_lt
    have hb4_lt : valuation L (IsDiscreteValuationRing.maximalIdeal S) (algebraMap S L WS.b₄) < 1 := by
      rw [WeierstrassCurve.b₄, map_add, map_mul, map_ofNat, map_mul]
      refine (Valuation.map_add _ _ _).trans_lt (max_lt ?_ ?_)
      · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le (valuation_le_one _ _)) h2S_lt
      · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le (valuation_le_one _ _)) ha1_lt
    have hb6_lt : valuation L (IsDiscreteValuationRing.maximalIdeal S) (algebraMap S L WS.b₆) < 1 := by
      rw [WeierstrassCurve.b₆, map_add, map_pow, map_mul, map_ofNat]
      refine (Valuation.map_add _ _ _).trans_lt (max_lt ?_ ?_)
      · rw [map_pow]; exact pow_lt_one₀ zero_le hlt (by decide : 2 ≠ 0)
      · have h4_lt : valuation L (IsDiscreteValuationRing.maximalIdeal S) (4 : L) < 1 := by
          rw [show (4 : L) = 2 ^ 2 by ring, map_pow]; exact pow_lt_one₀ zero_le h2S_lt (by decide : 2 ≠ 0)
        rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le (valuation_le_one _ _)) h4_lt
    have hΔ_lt : valuation L (IsDiscreteValuationRing.maximalIdeal S) (WS.map (algebraMap S L)).Δ < 1 := by
      rw [WeierstrassCurve.map_Δ, WeierstrassCurve.Δ]
      simp only [map_add, map_sub, map_neg, map_mul, map_pow, map_ofNat]
      refine (Valuation.map_add _ _ _).trans_lt (max_lt ?_ ?_)
      · refine (Valuation.map_sub _ _ _).trans_lt (max_lt ?_ ?_)
        · refine (Valuation.map_sub _ _ _).trans_lt (max_lt ?_ ?_)
          · rw [neg_mul, Valuation.map_neg, map_mul, map_pow]
            exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le (valuation_le_one _ _))
              (pow_lt_one₀ zero_le hb2_lt (by decide : 2 ≠ 0))
          · rw [map_mul, map_pow]
            exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le (pow_le_one₀ zero_le hb4_lt.le))
              (by rw [show (8 : L) = 2 ^ 3 by ring, map_pow]; exact pow_lt_one₀ zero_le h2S_lt (by decide : 3 ≠ 0))
        · rw [map_mul, map_pow, show (27 : L) = 3 ^ 3 by ring, map_pow, h3S_val, one_pow, one_mul]
          exact pow_lt_one₀ zero_le hb6_lt (by decide : 2 ≠ 0)
      · rw [map_mul, map_mul, map_mul, show (9 : L) = 3 ^ 2 by ring, map_pow, h3S_val, one_pow, one_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le (valuation_le_one _ _))
          (lt_of_le_of_lt (mul_le_of_le_one_right zero_le (valuation_le_one _ _)) hb2_lt)
    exact hΔ_lt.ne hΔ
  have ha1_le_m2 : valuation L (IsDiscreteValuationRing.maximalIdeal S) (algebraMap S L WS.a₁) ≤
      WithZero.exp (-2 : ℤ) := by
    by_contra hgt; push Not at hgt
    have ha1_ne0 : WS.a₁ ≠ 0 := fun h0 => by
      rw [h0, map_zero, map_zero] at hgt; exact not_lt_of_ge zero_le hgt
    obtain ⟨ma, hma⟩ := WithZero.ne_zero_iff_exists.mp
      ((_root_.map_ne_zero (valuation L (IsDiscreteValuationRing.maximalIdeal S))).mpr
        ((map_ne_zero_iff _ (IsFractionRing.injective S L)).mpr ha1_ne0))
    have hma' : valuation L (IsDiscreteValuationRing.maximalIdeal S) (algebraMap S L WS.a₁) =
        WithZero.exp (Multiplicative.toAdd ma) := by rw [← hma]; rfl
    have hma_lt : Multiplicative.toAdd ma < 0 := by rw [hma', exp_lt_one_iff] at ha1_lt; exact ha1_lt
    have hma_gt : -2 < Multiplicative.toAdd ma := by rw [hma', exp_lt_exp_iff] at hgt; exact hgt
    have ha1_m1 : valuation L (IsDiscreteValuationRing.maximalIdeal S) (algebraMap S L WS.a₁) =
        WithZero.exp (-1 : ℤ) := by
      rw [hma']; congr 1; omega
    let w : L := (C.u : L)
    obtain ⟨mw, hmw⟩ := WithZero.ne_zero_iff_exists.mp
      ((_root_.map_ne_zero (valuation L (IsDiscreteValuationRing.maximalIdeal S))).mpr C.u.ne_zero)
    let m : ℤ := -Multiplicative.toAdd mw
    have hw_val : valuation L (IsDiscreteValuationRing.maximalIdeal S) w =
        WithZero.exp (-m) := by
      rw [← hmw]; congr 1; dsimp only [m]; rw [neg_neg]; exact (ofAdd_toAdd mw).symm
    let z : L := w * algebraMap S L WS.a₁
    have hz_val : valuation L (IsDiscreteValuationRing.maximalIdeal S) z =
        WithZero.exp (-(m + 1)) := by
      dsimp only [z]; rw [map_mul, hw_val, ha1_m1, ← WithZero.exp_add]; congr 1; omega
    have hdiff_WS : valuation L (IsDiscreteValuationRing.maximalIdeal S)
        (algebraMap S L (WS.c₄ - WS.a₁ ^ 4)) =
        WithZero.exp (-7 : ℤ) := by
      have hexp : WS.c₄ - WS.a₁ ^ 4 =
          -24 * WS.a₁ * WS.a₃ + (8 * WS.a₁ ^ 2 * WS.a₂ + 16 * WS.a₂ ^ 2 - 48 * WS.a₄) := by
        simp only [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]; ring
      rw [hexp, map_add]
      have hterm1 : valuation L (IsDiscreteValuationRing.maximalIdeal S)
          (algebraMap S L (-24 * WS.a₁ * WS.a₃)) =
          WithZero.exp (-7 : ℤ) := by
        simp only [map_mul, map_neg, map_ofNat, Valuation.map_neg]
        rw [show (24 : L) = 2 ^ 3 * 3 by ring, map_mul, map_pow,
          h2S_val, h3S_val, ha1_m1, ha3_1, mul_one, mul_one, ← WithZero.exp_nsmul, ← WithZero.exp_add]
        rfl
      have hterm2 : valuation L (IsDiscreteValuationRing.maximalIdeal S)
          (algebraMap S L (8 * WS.a₁ ^ 2 * WS.a₂ + 16 * WS.a₂ ^ 2 - 48 * WS.a₄)) ≤
          WithZero.exp (-8 : ℤ) := by
        simp only [map_sub, map_add, map_mul, map_pow, map_ofNat]
        refine (Valuation.map_sub _ _ _).trans (max_le ((Valuation.map_add _ _ _).trans (max_le ?_ ?_)) ?_)
        · rw [show (8 : L) = 2 ^ 3 by ring, map_mul, map_mul, map_pow, map_pow, h2S_val, ha1_m1]
          refine (mul_le_of_le_one_right zero_le (valuation_le_one _ WS.a₂)).trans (le_of_eq ?_)
          rw [← WithZero.exp_nsmul, ← WithZero.exp_nsmul, ← WithZero.exp_add]; rfl
        · rw [show (16 : L) = 2 ^ 4 by ring, map_mul, map_pow, map_pow, h2S_val]
          refine (mul_le_of_le_one_right zero_le (pow_le_one₀ zero_le (valuation_le_one _ WS.a₂))).trans (le_of_eq ?_)
          rw [← WithZero.exp_nsmul]; rfl
        · rw [show (48 : L) = 2 ^ 4 * 3 by ring, map_mul, map_mul, map_pow, h2S_val, h3S_val, mul_one]
          refine (mul_le_of_le_one_right zero_le (valuation_le_one _ WS.a₄)).trans (le_of_eq ?_)
          rw [← WithZero.exp_nsmul]; rfl
      have hlt : valuation L (IsDiscreteValuationRing.maximalIdeal S)
          (algebraMap S L (8 * WS.a₁ ^ 2 * WS.a₂ + 16 * WS.a₂ ^ 2 - 48 * WS.a₄)) <
          valuation L (IsDiscreteValuationRing.maximalIdeal S) (algebraMap S L (-24 * WS.a₁ * WS.a₃)) := by
        rw [hterm1]
        exact hterm2.trans_lt ((exp_lt_exp_iff _ _).mpr (by omega))
      rw [Valuation.map_add_eq_of_lt_left _ hlt, hterm1]
    have hEc4_sub : valuation L (IsDiscreteValuationRing.maximalIdeal S) (algebraMap K L E.c₄ - z ^ 4) =
        WithZero.exp (-(4 * m + 7)) := by
      have h1 : algebraMap K L E.c₄ - z ^ 4 = w ^ 4 * algebraMap S L (WS.c₄ - WS.a₁ ^ 4) := by
        have hC4 := congrArg WeierstrassCurve.c₄ hC
        rw [variableChange_c₄, WeierstrassCurve.map_c₄, WeierstrassCurve.map_c₄] at hC4
        have hw4 : algebraMap K L E.c₄ = w ^ 4 * algebraMap S L WS.c₄ := by
          have : (w⁻¹ : L) ^ 4 * algebraMap K L E.c₄ = algebraMap S L WS.c₄ := by
            simpa [w, Units.val_inv_eq_inv_val] using hC4
          rw [← this, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ C.u.ne_zero, one_pow, one_mul]
        dsimp only [z]; rw [hw4, map_sub, map_pow]; ring
      rw [h1, map_mul, map_pow, hw_val, hdiff_WS, ← WithZero.exp_nsmul, ← WithZero.exp_add]
      congr 1; simp; omega
    obtain ⟨A, B, hz_AB⟩ := lq.span z
    let X : K := E.c₄ - (A ^ 4 + 6 * A ^ 2 * B ^ 2 * lq.d + B ^ 4 * lq.d ^ 2)
    let Y : K := -(4 * A * B * (A ^ 2 + B ^ 2 * lq.d))
    have hXY_eq : algebraMap K L E.c₄ - z ^ 4 = algebraMap K L X + algebraMap K L Y * lq.r := by
      dsimp only [X, Y]
      rw [hz_AB]
      simp only [map_sub, map_add, map_neg, map_mul, map_pow, map_ofNat]
      linear_combination -(6 * algebraMap K L A ^ 2 * algebraMap K L B ^ 2 +
        algebraMap K L B ^ 4 * (lq.r ^ 2 + algebraMap K L lq.d) +
        4 * algebraMap K L A * algebraMap K L B ^ 3 * lq.r) * lq.hr
    have hYr_le : valuation L (IsDiscreteValuationRing.maximalIdeal S) (algebraMap K L Y * lq.r) ≤
        WithZero.exp (-(4 * m + 8)) := by
      have hYr_val : valuation L (IsDiscreteValuationRing.maximalIdeal S) (algebraMap K L Y * lq.r) =
          WithZero.exp (-4 : ℤ) *
          valuation L (IsDiscreteValuationRing.maximalIdeal S) (algebraMap K L A) *
          valuation L (IsDiscreteValuationRing.maximalIdeal S) (algebraMap K L B * lq.r) *
          valuation L (IsDiscreteValuationRing.maximalIdeal S) (algebraMap K L (A ^ 2 + B ^ 2 * lq.d)) := by
        dsimp only [Y]
        simp only [map_neg, map_mul, map_ofNat, Valuation.map_neg]
        have h4S : valuation L (IsDiscreteValuationRing.maximalIdeal S) (4 : L) =
            WithZero.exp (-4 : ℤ) := by
          rw [show (4 : L) = 2 ^ 2 by ring, map_pow, h2S_val, ← WithZero.exp_nsmul]; rfl
        rw [h4S]; ac_rfl
      rw [hYr_val]
      by_cases hleAB : valuation L (IsDiscreteValuationRing.maximalIdeal S) (algebraMap K L A) ≤
            WithZero.exp (-(m + 1)) ∧
          valuation L (IsDiscreteValuationRing.maximalIdeal S) (algebraMap K L B * lq.r) ≤
            WithZero.exp (-(m + 1))
      · have hsq_le : valuation L (IsDiscreteValuationRing.maximalIdeal S) (algebraMap K L (A ^ 2 + B ^ 2 * lq.d)) ≤
            WithZero.exp (-(2 * m + 2)) := by
          have heq : algebraMap K L (A ^ 2 + B ^ 2 * lq.d) =
              algebraMap K L A ^ 2 + (algebraMap K L B * lq.r) ^ 2 := by
            simp only [map_add, map_mul, map_pow, mul_pow, lq.hr]
          rw [heq]
          refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
          · rw [map_pow]
            calc valuation L (IsDiscreteValuationRing.maximalIdeal S) (algebraMap K L A) ^ 2
                ≤ WithZero.exp (-(m + 1)) ^ 2 :=
                  pow_le_pow_left' hleAB.1 2
              _ = WithZero.exp (-(2 * m + 2)) := by
                  rw [← WithZero.exp_nsmul]; congr 1; simp; omega
          · rw [map_pow]
            calc valuation L (IsDiscreteValuationRing.maximalIdeal S) (algebraMap K L B * lq.r) ^ 2
                ≤ WithZero.exp (-(m + 1)) ^ 2 :=
                  pow_le_pow_left' hleAB.2 2
              _ = WithZero.exp (-(2 * m + 2)) := by
                  rw [← WithZero.exp_nsmul]; congr 1; simp; omega
        calc WithZero.exp (-4 : ℤ) *
              valuation L (IsDiscreteValuationRing.maximalIdeal S) (algebraMap K L A) *
              valuation L (IsDiscreteValuationRing.maximalIdeal S) (algebraMap K L B * lq.r) *
              valuation L (IsDiscreteValuationRing.maximalIdeal S) (algebraMap K L (A ^ 2 + B ^ 2 * lq.d))
            ≤ WithZero.exp (-4 : ℤ) *
              WithZero.exp (-(m + 1)) *
              WithZero.exp (-(m + 1)) *
              WithZero.exp (-(2 * m + 2)) :=
                mul_le_mul' (mul_le_mul' (mul_le_mul_of_nonneg_left hleAB.1 zero_le) hleAB.2) hsq_le
          _ = WithZero.exp (-(4 * m + 8)) := by
              rw [← WithZero.exp_add, ← WithZero.exp_add, ← WithZero.exp_add]; congr 1; omega
      ·
        have hAB_eq : valuation L (IsDiscreteValuationRing.maximalIdeal S) (algebraMap K L A) =
            valuation L (IsDiscreteValuationRing.maximalIdeal S) (algebraMap K L B * lq.r) := by
          by_contra hne
          have hmax := val_map_add_eq_max_of_ne
            (valuation L (IsDiscreteValuationRing.maximalIdeal S)) hne
          rw [← hz_AB, hz_val] at hmax
          exact hleAB ⟨(le_max_left _ _).trans hmax.symm.le, (le_max_right _ _).trans hmax.symm.le⟩
        have hA_gt : WithZero.exp (-(m + 1)) <
            valuation L (IsDiscreteValuationRing.maximalIdeal S) (algebraMap K L A) := by
          by_contra hle; push Not at hle
          exact hleAB ⟨hle, hAB_eq ▸ hle⟩
        have hA_ne : A ≠ 0 := fun h0 => by
          rw [h0, map_zero, map_zero] at hA_gt; exact not_lt_of_ge zero_le hA_gt
        have hB_ne : B ≠ 0 := fun h0 => by
          rw [h0, map_zero, zero_mul, map_zero] at hAB_eq
          rw [hAB_eq] at hA_gt; exact not_lt_of_ge zero_le hA_gt
        rcases hd_case with hd_m1 | ⟨m₀, hd_eq⟩
        ·
          exfalso
          have hr_v : valuation L (IsDiscreteValuationRing.maximalIdeal S) lq.r =
              WithZero.exp (-1 : ℤ) := by
            have hsq : valuation L (IsDiscreteValuationRing.maximalIdeal S) lq.r ^ 2 =
                WithZero.exp (-2 : ℤ) := by
              rw [← map_pow, lq.hr, lq.hv, hd_m1, ← WithZero.exp_nsmul]; rfl
            have hr_v_ne : valuation L (IsDiscreteValuationRing.maximalIdeal S) lq.r ≠ 0 := by
              intro h0; rw [h0, zero_pow (by decide : 2 ≠ 0)] at hsq
              exact WithZero.exp_ne_zero hsq.symm
            obtain ⟨mr, hmr⟩ := WithZero.ne_zero_iff_exists.mp hr_v_ne
            have hmr' : valuation L (IsDiscreteValuationRing.maximalIdeal S) lq.r =
                WithZero.exp (Multiplicative.toAdd mr) := by rw [← hmr]; rfl
            rw [hmr'] at hsq ⊢
            rw [← WithZero.exp_nsmul, WithZero.exp_inj] at hsq
            simp only [nsmul_eq_mul, Nat.cast_ofNat] at hsq
            congr 1; omega
          obtain ⟨mA, hmA⟩ := WithZero.ne_zero_iff_exists.mp
            ((_root_.map_ne_zero (valuation K (IsDiscreteValuationRing.maximalIdeal R))).mpr hA_ne)
          obtain ⟨mB, hmB⟩ := WithZero.ne_zero_iff_exists.mp
            ((_root_.map_ne_zero (valuation K (IsDiscreteValuationRing.maximalIdeal R))).mpr hB_ne)
          have hmA' : valuation K (IsDiscreteValuationRing.maximalIdeal R) A =
              WithZero.exp (Multiplicative.toAdd mA) := by rw [← hmA]; rfl
          have hmB' : valuation K (IsDiscreteValuationRing.maximalIdeal R) B =
              WithZero.exp (Multiplicative.toAdd mB) := by rw [← hmB]; rfl
          rw [lq.hv, map_mul, lq.hv, hr_v, hmA', hmB', ← WithZero.exp_nsmul, ← WithZero.exp_nsmul,
            ← WithZero.exp_add, WithZero.exp_inj] at hAB_eq
          simp only [nsmul_eq_mul, Nat.cast_ofNat] at hAB_eq
          omega
        ·
          have hdR_u : IsUnit (3 + 4 * m₀ : R) := by
            rw [← notMem_maximalIdeal, ← residue_eq_zero_iff, map_add, map_mul, map_ofNat, map_ofNat]
            have h2 := two_eq_zero_res hF2
            intro h0; exact one_ne_zero (by linear_combination h0 - (1 + 2 * residue R m₀) * h2 : (1 : ResidueField R) = 0)
          have hd1 : valuation K (IsDiscreteValuationRing.maximalIdeal R) lq.d = 1 := by
            rw [hd_eq]; exact (valuation_eq_one_iff_notMem _).mpr (notMem_maximalIdeal.mpr hdR_u)
          have hr1 : valuation L (IsDiscreteValuationRing.maximalIdeal S) lq.r = 1 := by
            have hsq : valuation L (IsDiscreteValuationRing.maximalIdeal S) lq.r ^ 2 = 1 := by
              rw [← map_pow, lq.hr, lq.hv, hd1, one_pow]
            exact (pow_eq_one_iff_of_nonneg zero_le (by decide : 2 ≠ 0)).mp hsq
          rw [map_mul, hr1, mul_one, lq.hv, lq.hv] at hAB_eq
          obtain ⟨mA, hmA⟩ := WithZero.ne_zero_iff_exists.mp
            ((_root_.map_ne_zero (valuation K (IsDiscreteValuationRing.maximalIdeal R))).mpr hA_ne)
          obtain ⟨mB, hmB⟩ := WithZero.ne_zero_iff_exists.mp
            ((_root_.map_ne_zero (valuation K (IsDiscreteValuationRing.maximalIdeal R))).mpr hB_ne)
          have hmA' : valuation K (IsDiscreteValuationRing.maximalIdeal R) A =
              WithZero.exp (Multiplicative.toAdd mA) := by rw [← hmA]; rfl
          have hmB' : valuation K (IsDiscreteValuationRing.maximalIdeal R) B =
              WithZero.exp (Multiplicative.toAdd mB) := by rw [← hmB]; rfl
          have hmAB : Multiplicative.toAdd mA = Multiplicative.toAdd mB := by
            rw [hmA', hmB', ← WithZero.exp_nsmul, ← WithZero.exp_nsmul, WithZero.exp_inj] at hAB_eq
            simp only [nsmul_eq_mul, Nat.cast_ofNat] at hAB_eq; omega
          let k : ℤ := -Multiplicative.toAdd mA
          have h2k_val : valuation K (IsDiscreteValuationRing.maximalIdeal R) ((2 : K) ^ k) =
              WithZero.exp (Multiplicative.toAdd mA) := by
            rw [map_zpow₀, h2_unif, ← WithZero.exp_zsmul]
            congr 1; dsimp only [k]; simp
          have h2k0 : (2 : K) ^ k ≠ 0 := zpow_ne_zero k lq.h2K
          have ha0_v : valuation K (IsDiscreteValuationRing.maximalIdeal R) (A / (2 : K) ^ k) = 1 := by
            rw [map_div₀, hmA', h2k_val, div_self WithZero.exp_ne_zero]
          have hb0_v : valuation K (IsDiscreteValuationRing.maximalIdeal R) (B / (2 : K) ^ k) = 1 := by
            rw [map_div₀, hmB', ← hmAB, h2k_val, div_self WithZero.exp_ne_zero]
          obtain ⟨a₀, ha₀⟩ := IsDiscreteValuationRing.exists_lift_of_le_one ha0_v.le
          obtain ⟨b₀, hb₀⟩ := IsDiscreteValuationRing.exists_lift_of_le_one hb0_v.le
          have ha₀_u : IsUnit a₀ := notMem_maximalIdeal.mp ((valuation_eq_one_iff_notMem _).mp (ha₀ ▸ ha0_v))
          have hb₀_u : IsUnit b₀ := notMem_maximalIdeal.mp ((valuation_eq_one_iff_notMem _).mp (hb₀ ▸ hb0_v))
          obtain ⟨ta, hta⟩ := odd_sq_mod_four hF2 h2_unif a₀ ha₀_u
          obtain ⟨tb, htb⟩ := odd_sq_mod_four hF2 h2_unif b₀ hb₀_u
          have hnorm_v : valuation K (IsDiscreteValuationRing.maximalIdeal R)
              (algebraMap R K (a₀ ^ 2 - (3 + 4 * m₀) * b₀ ^ 2)) =
              WithZero.exp (-1 : ℤ) := by
            have h1 : a₀ ^ 2 - (3 + 4 * m₀) * b₀ ^ 2 =
                2 * (-1 + 2 * (ta - 3 * tb - m₀ * (1 + 4 * tb))) := by rw [hta, htb]; ring
            have hu_odd : IsUnit (-1 + 2 * (ta - 3 * tb - m₀ * (1 + 4 * tb))) := by
              rw [← notMem_maximalIdeal, ← residue_eq_zero_iff, map_add, map_neg, map_one,
                map_mul, map_ofNat, two_eq_zero_res hF2, zero_mul, add_zero]
              exact neg_ne_zero.mpr one_ne_zero
            rw [h1, map_mul, map_ofNat, map_mul, h2_unif,
              (valuation_eq_one_iff_notMem _).mpr (notMem_maximalIdeal.mpr hu_odd), mul_one]
          have hsum_vS : valuation L (IsDiscreteValuationRing.maximalIdeal S)
              (algebraMap K L (algebraMap R K a₀) + algebraMap K L (algebraMap R K b₀) * lq.r) =
              WithZero.exp (-1 : ℤ) := by
            have hsq : valuation L (IsDiscreteValuationRing.maximalIdeal S)
                (algebraMap K L (algebraMap R K a₀) + algebraMap K L (algebraMap R K b₀) * lq.r) ^ 2 =
                WithZero.exp (-2 : ℤ) := by
              rw [sq]
              conv_rhs =>
                rw [show WithZero.exp (-2 : ℤ) =
                  WithZero.exp (-1 : ℤ) ^ 2 by
                    rw [← WithZero.exp_nsmul]; rfl]
              rw [← hnorm_v, ← lq.hv]
              have hprod : (algebraMap K L (algebraMap R K a₀) + algebraMap K L (algebraMap R K b₀) * lq.r) *
                  lq.σ (algebraMap K L (algebraMap R K a₀) + algebraMap K L (algebraMap R K b₀) * lq.r) =
                  algebraMap K L (algebraMap R K (a₀ ^ 2 - (3 + 4 * m₀) * b₀ ^ 2)) := by
                simp only [map_add, map_sub, map_mul, map_pow, AlgEquiv.commutes, lq.hσ_r, ← hd_eq]
                linear_combination -(algebraMap K L (algebraMap R K b₀)) ^ 2 * lq.hr
              rw [← hprod, map_mul, lq.hσ_val]
            have hsum_ne : valuation L (IsDiscreteValuationRing.maximalIdeal S)
                (algebraMap K L (algebraMap R K a₀) + algebraMap K L (algebraMap R K b₀) * lq.r) ≠ 0 := by
              intro h0; rw [h0, zero_pow (by decide : 2 ≠ 0)] at hsq
              exact WithZero.exp_ne_zero hsq.symm
            obtain ⟨ms, hms⟩ := WithZero.ne_zero_iff_exists.mp hsum_ne
            have hms' : valuation L (IsDiscreteValuationRing.maximalIdeal S)
                (algebraMap K L (algebraMap R K a₀) + algebraMap K L (algebraMap R K b₀) * lq.r) =
                WithZero.exp (Multiplicative.toAdd ms) := by rw [← hms]; rfl
            rw [hms'] at hsq ⊢
            rw [← WithZero.exp_nsmul, WithZero.exp_inj] at hsq
            simp only [nsmul_eq_mul, Nat.cast_ofNat] at hsq
            congr 1; omega
          have h2k_eq_m : 2 * k = m := by
            have hz2 : z = algebraMap K L ((2 : K) ^ k) *
                (algebraMap K L (algebraMap R K a₀) + algebraMap K L (algebraMap R K b₀) * lq.r) := by
              rw [hz_AB, ha₀, hb₀, map_div₀, map_div₀]
              have h2kL : algebraMap K L ((2 : K) ^ k) ≠ 0 :=
                (map_ne_zero_iff _ (algebraMap K L).injective).mpr h2k0
              field_simp [h2kL]
            have hvz := congrArg (valuation L (IsDiscreteValuationRing.maximalIdeal S)) hz2
            rw [hz_val, map_mul, lq.hv, h2k_val, hsum_vS, ← WithZero.exp_nsmul, ← WithZero.exp_add,
              WithZero.exp_inj] at hvz
            simp only [nsmul_eq_mul, Nat.cast_ofNat] at hvz
            dsimp only [k] at hvz ⊢; omega
          have hplus_le : valuation K (IsDiscreteValuationRing.maximalIdeal R)
              (algebraMap R K (a₀ ^ 2 + (3 + 4 * m₀) * b₀ ^ 2)) ≤
              WithZero.exp (-2 : ℤ) := by
            have h4 : a₀ ^ 2 + (3 + 4 * m₀) * b₀ ^ 2 =
                2 ^ 2 * (1 + ta + 3 * tb + m₀ * (1 + 4 * tb)) := by rw [hta, htb]; ring
            rw [h4, map_mul, map_pow, map_ofNat, map_mul, map_pow, h2_unif]
            refine (mul_le_of_le_one_right zero_le (valuation_le_one _ _)).trans (le_of_eq ?_)
            rw [← WithZero.exp_nsmul]; rfl
          have hA_vS : valuation L (IsDiscreteValuationRing.maximalIdeal S) (algebraMap K L A) =
              WithZero.exp (-m) := by
            rw [lq.hv, hmA', ← WithZero.exp_nsmul]; congr 1
            simp only [nsmul_eq_mul, Nat.cast_ofNat]; dsimp only [k] at h2k_eq_m; omega
          have hBr_vS : valuation L (IsDiscreteValuationRing.maximalIdeal S) (algebraMap K L B * lq.r) =
              WithZero.exp (-m) := by
            rw [map_mul, hr1, mul_one, lq.hv, hmB', ← hmAB, ← WithZero.exp_nsmul]; congr 1
            simp only [nsmul_eq_mul, Nat.cast_ofNat]; dsimp only [k] at h2k_eq_m; omega
          have hAB2_le : valuation L (IsDiscreteValuationRing.maximalIdeal S)
              (algebraMap K L (A ^ 2 + B ^ 2 * lq.d)) ≤
              WithZero.exp (-(2 * m + 4)) := by
            have hfac : A ^ 2 + B ^ 2 * lq.d = ((2 : K) ^ k) ^ 2 *
                algebraMap R K (a₀ ^ 2 + (3 + 4 * m₀) * b₀ ^ 2) := by
              rw [map_add, map_pow, map_mul, map_pow, ha₀, hb₀, ← hd_eq]
              field_simp [h2k0]
            rw [hfac, map_mul, map_pow, map_mul, map_pow, lq.hv, lq.hv, h2k_val]
            calc (WithZero.exp (Multiplicative.toAdd mA) ^ 2) ^ 2 *
                  valuation K (IsDiscreteValuationRing.maximalIdeal R)
                    (algebraMap R K (a₀ ^ 2 + (3 + 4 * m₀) * b₀ ^ 2)) ^ 2
                ≤ (WithZero.exp (Multiplicative.toAdd mA) ^ 2) ^ 2 *
                  WithZero.exp (-2 : ℤ) ^ 2 :=
                  mul_le_mul_of_nonneg_left (pow_le_pow_left' hplus_le 2) zero_le
              _ = WithZero.exp (-(2 * m + 4)) := by
                  rw [← WithZero.exp_nsmul, ← WithZero.exp_nsmul, ← WithZero.exp_nsmul, ← WithZero.exp_add]
                  congr 1; simp only [nsmul_eq_mul, Nat.cast_ofNat]; dsimp only [k] at h2k_eq_m; omega
          rw [hA_vS, hBr_vS]
          calc WithZero.exp (-4 : ℤ) *
                WithZero.exp (-m) *
                WithZero.exp (-m) *
                valuation L (IsDiscreteValuationRing.maximalIdeal S) (algebraMap K L (A ^ 2 + B ^ 2 * lq.d))
              ≤ WithZero.exp (-4 : ℤ) *
                WithZero.exp (-m) *
                WithZero.exp (-m) *
                WithZero.exp (-(2 * m + 4)) :=
                mul_le_mul_of_nonneg_left hAB2_le zero_le
            _ = WithZero.exp (-(4 * m + 8)) := by
                rw [← WithZero.exp_add, ← WithZero.exp_add, ← WithZero.exp_add]; congr 1; omega
    have hX_vS : valuation L (IsDiscreteValuationRing.maximalIdeal S) (algebraMap K L X) =
        WithZero.exp (-(4 * m + 7)) := by
      have hlt : valuation L (IsDiscreteValuationRing.maximalIdeal S) (algebraMap K L Y * lq.r) <
          valuation L (IsDiscreteValuationRing.maximalIdeal S) (algebraMap K L E.c₄ - z ^ 4) := by
        rw [hEc4_sub]
        exact hYr_le.trans_lt ((exp_lt_exp_iff _ _).mpr (by omega))
      have hX_eq : algebraMap K L X = (algebraMap K L E.c₄ - z ^ 4) + -(algebraMap K L Y * lq.r) := by
        linear_combination -hXY_eq
      rw [hX_eq, Valuation.map_add_eq_of_lt_left _ (by rwa [Valuation.map_neg]), hEc4_sub]
    rw [lq.hv] at hX_vS
    have hX_ne : X ≠ 0 := fun h0 => by
      rw [h0, map_zero, zero_pow (by decide : 2 ≠ 0)] at hX_vS
      exact WithZero.exp_ne_zero hX_vS.symm
    obtain ⟨mX, hmX⟩ := WithZero.ne_zero_iff_exists.mp
      ((_root_.map_ne_zero (valuation K (IsDiscreteValuationRing.maximalIdeal R))).mpr hX_ne)
    have hmX' : valuation K (IsDiscreteValuationRing.maximalIdeal R) X =
        WithZero.exp (Multiplicative.toAdd mX) := by rw [← hmX]; rfl
    rw [hmX', ← WithZero.exp_nsmul, WithZero.exp_inj] at hX_vS
    simp only [nsmul_eq_mul, Nat.cast_ofNat] at hX_vS
    omega
  have h2_dvd_a1 : ∃ α : S, WS.a₁ = 2 * α := by
    have hdiv : valuation L (IsDiscreteValuationRing.maximalIdeal S) (algebraMap S L WS.a₁ / 2) ≤ 1 := by
      rw [map_div₀, h2S_val]; exact div_le_one_of_le₀ ha1_le_m2 zero_le
    obtain ⟨α, hα⟩ := IsDiscreteValuationRing.exists_lift_of_le_one hdiv
    exact ⟨α, IsFractionRing.injective S L (by rw [map_mul, map_ofNat, hα, mul_div_cancel₀ _ lq.h2L])⟩
  obtain ⟨α, hα⟩ := h2_dvd_a1
  have hWS_c4_le : valuation L (IsDiscreteValuationRing.maximalIdeal S) (WS.map (algebraMap S L)).c₄ ≤
      WithZero.exp (-8 : ℤ) := by
    rw [WeierstrassCurve.map_c₄]
    have h1 : WS.c₄ = 2 ^ 4 * ((α ^ 2 + WS.a₂) ^ 2 - 3 * (WS.a₄ + α * WS.a₃)) := by
      simp only [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄, hα]; ring
    rw [h1, map_mul, map_pow, map_ofNat, map_mul, map_pow, h2S_val]
    refine (mul_le_of_le_one_right zero_le (valuation_le_one _ _)).trans (le_of_eq ?_)
    rw [← WithZero.exp_nsmul]; rfl
  have ha3_u : IsUnit WS.a₃ := notMem_maximalIdeal.mp ((valuation_eq_one_iff_notMem _).mp ha3_1)
  let a3U : Sˣ := ha3_u.unit
  have ha3_inv : WS.a₃ * (a3U⁻¹ : Sˣ) = 1 := a3U.mul_inv
  let β : S := (-2 * (α ^ 2 + WS.a₂) ^ 3 + 9 * (α ^ 2 + WS.a₂) * (WS.a₄ + α * WS.a₃) -
      7 * WS.a₃ ^ 2 - 27 * WS.a₆) * (a3U⁻¹ : Sˣ) ^ 2
  have hWS_c6_eq : WS.c₆ = 8 * WS.a₃ ^ 2 * (1 + 4 * β) := by
    have h1 : WS.c₆ = 8 * WS.a₃ ^ 2 + 32 * (-2 * (α ^ 2 + WS.a₂) ^ 3 +
        9 * (α ^ 2 + WS.a₂) * (WS.a₄ + α * WS.a₃) - 7 * WS.a₃ ^ 2 - 27 * WS.a₆) := by
      simp only [WeierstrassCurve.c₆, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆, hα]; ring
    have h2 : 8 * WS.a₃ ^ 2 * (4 * β) = 32 * (-2 * (α ^ 2 + WS.a₂) ^ 3 +
        9 * (α ^ 2 + WS.a₂) * (WS.a₄ + α * WS.a₃) - 7 * WS.a₃ ^ 2 - 27 * WS.a₆) := by
      dsimp only [β]
      calc 8 * WS.a₃ ^ 2 * (4 * ((-2 * (α ^ 2 + WS.a₂) ^ 3 + 9 * (α ^ 2 + WS.a₂) * (WS.a₄ + α * WS.a₃) -
            7 * WS.a₃ ^ 2 - 27 * WS.a₆) * (a3U⁻¹ : Sˣ) ^ 2))
          = 32 * (-2 * (α ^ 2 + WS.a₂) ^ 3 + 9 * (α ^ 2 + WS.a₂) * (WS.a₄ + α * WS.a₃) -
            7 * WS.a₃ ^ 2 - 27 * WS.a₆) * (WS.a₃ * (a3U⁻¹ : Sˣ)) ^ 2 := by ring
        _ = _ := by rw [ha3_inv, one_pow, mul_one]
    linear_combination h1 - h2
  have h8K : (8 : K) ≠ 0 := by rw [show (8 : K) = 2 ^ 3 by ring]; exact pow_ne_zero 3 lq.h2K
  have h8L : (8 : L) ≠ 0 := by rw [show (8 : L) = 2 ^ 3 by ring]; exact pow_ne_zero 3 lq.h2L
  have h14β_v : valuation L (IsDiscreteValuationRing.maximalIdeal S) (1 + 4 * algebraMap S L β) = 1 := by
    have hlt : valuation L (IsDiscreteValuationRing.maximalIdeal S) (4 * algebraMap S L β) < 1 := by
      rw [map_mul, show (4 : L) = 2 ^ 2 by ring, map_pow, h2S_val]
      refine (mul_le_of_le_one_right zero_le (valuation_le_one _ β)).trans_lt ?_
      rw [← WithZero.exp_nsmul, exp_lt_one_iff]; norm_num
    rw [Valuation.map_add_eq_of_lt_left _ (by rwa [map_one]), map_one]
  have hbuild_ss (F : WeierstrassCurve K) [F.IsElliptic] (CF : VariableChange L)
      (hCF : CF • F.map (algebraMap K L) = WS.map (algebraMap S L))
      (c : K) (t : R) (hc0 : c ≠ 0)
      (hγ_eq : F.c₆ / 8 = c ^ 2 * algebraMap R K (1 + 4 * t)) :
      ∃ (J : VariableChange K) (WR : WeierstrassCurve R),
        J • F = WR.map (algebraMap R K) ∧
        (valuation K (IsDiscreteValuationRing.maximalIdeal R) (algebraMap R K WR.Δ) = 1 ∨
         valuation K (IsDiscreteValuationRing.maximalIdeal R) (algebraMap R K WR.c₄) = 1) := by
    let uK : L := (CF.u⁻¹ : Lˣ)
    have hCF_c4 : (WS.map (algebraMap S L)).c₄ = uK ^ 4 * algebraMap K L F.c₄ := by
      have := congrArg WeierstrassCurve.c₄ hCF
      simpa [variableChange_c₄, WeierstrassCurve.map_c₄, uK] using this.symm
    have hCF_c6 : (WS.map (algebraMap S L)).c₆ = uK ^ 6 * algebraMap K L F.c₆ := by
      have := congrArg WeierstrassCurve.c₆ hCF
      simpa [variableChange_c₆, WeierstrassCurve.map_c₆, uK] using this.symm
    have hCF_Δ : (WS.map (algebraMap S L)).Δ = uK ^ 12 * algebraMap K L F.Δ := by
      have := congrArg WeierstrassCurve.Δ hCF
      simpa [variableChange_Δ, WeierstrassCurve.map_Δ, uK] using this.symm
    have h14t_u : IsUnit (1 + 4 * t) := by
      rw [← notMem_maximalIdeal, ← residue_eq_zero_iff, map_add, map_one, map_mul, map_ofNat]
      have h2 := two_eq_zero_res hF2
      intro h0; exact one_ne_zero (by linear_combination h0 - 2 * residue R t * h2 : (1 : ResidueField R) = 0)
    have h14t_v : valuation K (IsDiscreteValuationRing.maximalIdeal R) (algebraMap R K (1 + 4 * t)) = 1 :=
      (valuation_eq_one_iff_notMem _).mpr (notMem_maximalIdeal.mpr h14t_u)
    have huK6_eq : valuation L (IsDiscreteValuationRing.maximalIdeal S) uK ^ 6 *
        valuation K (IsDiscreteValuationRing.maximalIdeal R) c ^ 4 = 1 := by
      have h1 : valuation L (IsDiscreteValuationRing.maximalIdeal S) (uK ^ 6 * algebraMap K L (F.c₆ / 8)) = 1 := by
        have heq : uK ^ 6 * algebraMap K L (F.c₆ / 8) = algebraMap S L WS.a₃ ^ 2 * (1 + 4 * algebraMap S L β) := by
          have h2 : algebraMap S L WS.c₆ = uK ^ 6 * algebraMap K L F.c₆ := by
            simpa [WeierstrassCurve.map_c₆] using hCF_c6
          have h3 := congrArg (algebraMap S L) hWS_c6_eq
          simp only [map_mul, map_pow, map_add, map_one, map_ofNat, h2] at h3
          rw [map_div₀, map_ofNat]; field_simp [h8L]; linear_combination h3
        rw [heq, map_mul, map_pow, ha3_1, one_pow, one_mul, h14β_v]
      rw [map_mul, map_pow, lq.hv, hγ_eq, map_mul, map_pow, h14t_v, mul_one, ← pow_mul] at h1
      exact h1
    obtain ⟨mc, hmc⟩ := WithZero.ne_zero_iff_exists.mp
      ((_root_.map_ne_zero (valuation K (IsDiscreteValuationRing.maximalIdeal R))).mpr hc0)
    obtain ⟨mu, hmu⟩ := WithZero.ne_zero_iff_exists.mp
      ((_root_.map_ne_zero (valuation L (IsDiscreteValuationRing.maximalIdeal S))).mpr CF.u⁻¹.ne_zero)
    have h3j : 6 * Multiplicative.toAdd mu + 4 * Multiplicative.toAdd mc = 0 := by
      rw [← hmu, ← hmc, ← WithZero.coe_pow, ← WithZero.coe_pow, ← WithZero.coe_mul,
        ← WithZero.coe_one, WithZero.coe_inj] at huK6_eq
      have h1 := congrArg Multiplicative.toAdd huK6_eq
      simpa [toAdd_mul, toAdd_pow] using h1
    let k₀ : ℤ := -(Multiplicative.toAdd mc / 3)
    have hmc_eq : Multiplicative.toAdd mc = -(3 * k₀) := by dsimp only [k₀]; omega
    have hmu_eq : Multiplicative.toAdd mu = 2 * k₀ := by omega
    let u₀ : K := (2 : K) ^ k₀
    have hu₀0 : u₀ ≠ 0 := zpow_ne_zero k₀ lq.h2K
    have hu₀_vR : valuation K (IsDiscreteValuationRing.maximalIdeal R) u₀ =
        WithZero.exp (-k₀) := by
      dsimp only [u₀]; rw [map_zpow₀, h2_unif, ← WithZero.exp_zsmul]; congr 1; simp
    have hc_u03 : valuation K (IsDiscreteValuationRing.maximalIdeal R) (c / u₀ ^ 3) = 1 := by
      rw [map_div₀, map_pow, ← hmc, hu₀_vR, ← WithZero.exp_nsmul]
      have : (mc : WithZero (Multiplicative ℤ)) = WithZero.exp (3 • -k₀) := by
        change WithZero.exp (Multiplicative.toAdd mc) = WithZero.exp (3 • -k₀)
        congr 1; simp; omega
      rw [this, div_self WithZero.exp_ne_zero]
    obtain ⟨w, hw⟩ := IsDiscreteValuationRing.exists_lift_of_le_one hc_u03.le
    have hw_u : IsUnit w := notMem_maximalIdeal.mp ((valuation_eq_one_iff_notMem _).mp (hw ▸ hc_u03))
    obtain ⟨tw, htw⟩ := odd_sq_mod_eight hF2 h2_unif w hw_u
    have huK_eq_u0 : valuation L (IsDiscreteValuationRing.maximalIdeal S) uK =
        valuation L (IsDiscreteValuationRing.maximalIdeal S) (algebraMap K L u₀⁻¹) := by
      rw [← hmu, map_inv₀, map_inv₀, lq.hv, hu₀_vR, ← WithZero.exp_nsmul, ← WithZero.exp_neg]
      change WithZero.exp (Multiplicative.toAdd mu) = WithZero.exp (-(2 • -k₀))
      congr 1; simp; omega
    have hc4'_le : valuation K (IsDiscreteValuationRing.maximalIdeal R) (u₀⁻¹ ^ 4 * F.c₄) ≤
        WithZero.exp (-4 : ℤ) := by
      have hsq : valuation K (IsDiscreteValuationRing.maximalIdeal R) (u₀⁻¹ ^ 4 * F.c₄) ^ 2 ≤
          WithZero.exp (-8 : ℤ) := by
        rw [← lq.hv, map_mul, map_pow, map_mul, map_pow, ← huK_eq_u0, ← map_pow, ← map_mul, ← hCF_c4]
        exact hWS_c4_le
      by_cases h0 : u₀⁻¹ ^ 4 * F.c₄ = 0
      · rw [h0, map_zero]; exact zero_le
      · obtain ⟨m4, hm4⟩ := WithZero.ne_zero_iff_exists.mp
          ((_root_.map_ne_zero (valuation K (IsDiscreteValuationRing.maximalIdeal R))).mpr h0)
        have hm4' : valuation K (IsDiscreteValuationRing.maximalIdeal R) (u₀⁻¹ ^ 4 * F.c₄) =
            WithZero.exp (Multiplicative.toAdd m4) := by rw [← hm4]; rfl
        rw [hm4'] at hsq ⊢
        rw [← WithZero.exp_nsmul, exp_le_exp_iff] at hsq
        rw [exp_le_exp_iff]; simp only [nsmul_eq_mul, Nat.cast_ofNat] at hsq; omega
    have hΔ'_v : valuation K (IsDiscreteValuationRing.maximalIdeal R) (u₀⁻¹ ^ 12 * F.Δ) = 1 := by
      have hsq : valuation K (IsDiscreteValuationRing.maximalIdeal R) (u₀⁻¹ ^ 12 * F.Δ) ^ 2 = 1 := by
        rw [← lq.hv, map_mul, map_pow, map_mul, map_pow, ← huK_eq_u0, ← map_pow, ← map_mul, ← hCF_Δ]
        exact hΔ
      exact (pow_eq_one_iff_of_nonneg zero_le (by decide : 2 ≠ 0)).mp hsq
    obtain ⟨c4R, hc4R⟩ := IsDiscreteValuationRing.exists_lift_of_le_one
      (hc4'_le.trans ((exp_le_one_iff _).mpr (by omega)))
    obtain ⟨u16, hu16⟩ := two_pow_dvd_of_val_le h2_unif c4R 4 (by simpa [hc4R] using hc4'_le)
    let c6R : R := 8 + 32 * (t + 2 * tw + 8 * tw * t)
    have hc6R : algebraMap R K c6R = u₀⁻¹ ^ 6 * F.c₆ := by
      have h1 : c6R = 8 * w ^ 2 * (1 + 4 * t) := by dsimp only [c6R]; rw [htw]; ring
      rw [h1, map_mul, map_mul, map_ofNat, map_pow, hw]
      have hF6 : F.c₆ = 8 * (c ^ 2 * algebraMap R K (1 + 4 * t)) := by
        have := (div_eq_iff h8K).mp hγ_eq; linear_combination this
      rw [hF6]; field_simp [hu₀0]
    obtain ⟨W₀, hW₀_c4, hW₀_c6⟩ := exists_model_supersingular hF2 c4R c6R
      ⟨u16, by simpa only [show (2 ^ 4 : R) = 16 by norm_num] using hu16⟩
      ⟨t + 2 * tw + 8 * tw * t, rfl⟩
    let D0 : VariableChange K := ⟨Units.mk0 u₀ hu₀0, 0, 0, 0⟩
    have hD0_c4 : (D0 • F).c₄ = (W₀.map (algebraMap R K)).c₄ := by
      rw [variableChange_c₄, WeierstrassCurve.map_c₄, hW₀_c4, hc4R]; simp [D0, Units.val_inv_eq_inv_val]
    have hD0_c6 : (D0 • F).c₆ = (W₀.map (algebraMap R K)).c₆ := by
      rw [variableChange_c₆, WeierstrassCurve.map_c₆, hW₀_c6, hc6R]; simp [D0, Units.val_inv_eq_inv_val]
    obtain ⟨C1, hC1⟩ := isomorphic_of_eq_c4_c6 lq.h2K h3K (D0 • F) (W₀.map (algebraMap R K)) hD0_c4 hD0_c6
    refine ⟨C1 * D0, W₀, by rw [mul_smul, hC1], Or.inl ?_⟩
    have hW₀_Δ : algebraMap R K W₀.Δ = u₀⁻¹ ^ 12 * F.Δ := by
      have h1728 : (1728 : K) ≠ 0 := by
        rw [show (1728 : K) = 2 ^ 6 * 3 ^ 3 by ring]
        exact mul_ne_zero (pow_ne_zero 6 lq.h2K) (pow_ne_zero 3 h3K)
      apply mul_left_cancel₀ h1728
      have h1 := c4_cube_sub_c6_sq_eq (W₀.map (algebraMap R K))
      have h2 := c4_cube_sub_c6_sq_eq F
      rw [WeierstrassCurve.map_Δ, WeierstrassCurve.map_c₄, WeierstrassCurve.map_c₆, hW₀_c4, hW₀_c6,
        hc4R, hc6R] at h1
      calc 1728 * algebraMap R K W₀.Δ = (u₀⁻¹ ^ 4 * F.c₄) ^ 3 - (u₀⁻¹ ^ 6 * F.c₆) ^ 2 := h1.symm
        _ = u₀⁻¹ ^ 12 * (F.c₄ ^ 3 - F.c₆ ^ 2) := by ring
        _ = 1728 * (u₀⁻¹ ^ 12 * F.Δ) := by rw [h2]; ring
    rw [hW₀_Δ, hΔ'_v]
  let uK : L := (C.u⁻¹ : Lˣ)
  let z : L := algebraMap S L WS.a₃ / uK ^ 3
  have hz : z ≠ 0 := div_ne_zero
    ((map_ne_zero_iff _ (IsFractionRing.injective S L)).mpr ha3_u.ne_zero) (pow_ne_zero 3 C.u⁻¹.ne_zero)
  have hγ_L : algebraMap K L (E.c₆ / 8) = z ^ 2 * (1 + 4 * algebraMap S L β) := by
    have hC6 : algebraMap S L WS.c₆ = uK ^ 6 * algebraMap K L E.c₆ := by
      have := congrArg WeierstrassCurve.c₆ hC
      simpa [variableChange_c₆, WeierstrassCurve.map_c₆, uK] using this.symm
    have hβL := congrArg (algebraMap S L) hWS_c6_eq
    simp only [map_mul, map_pow, map_add, map_one, map_ofNat, hC6] at hβL
    dsimp only [z]; rw [map_div₀, map_ofNat]
    have huK0 : uK ≠ 0 := C.u⁻¹.ne_zero
    field_simp [huK0, h8L]
    linear_combination hβL
  rcases two_adic_square_class lq hF2 h2_unif hd_case (E.c₆ / 8) z hz β hγ_L with
      ⟨c, t, hc0, hγ_eq⟩ | ⟨c, t, hc0, hγ_eq⟩
  · exact Or.inl (hbuild_ss E C hC c t hc0 hγ_eq)
  · have hEd_ell : (twist lq.d E).IsElliptic := twist_isElliptic lq.h2K lq.hd E
    have hr0 : lq.r ≠ 0 := fun h0 => lq.hd ((algebraMap K L).injective (by rw [← lq.hr, h0]; simp))
    let D_tw : VariableChange L :=
      ⟨Units.mk0 lq.r⁻¹ (inv_ne_zero hr0), 0, 0, 0⟩ *
      ⟨1, 0, -(E.map (algebraMap K L)).a₁ / 2, -(E.map (algebraMap K L)).a₃ / 2⟩
    have hD_tw : D_tw • E.map (algebraMap K L) = (twist lq.d E).map (algebraMap K L) := by
      rw [twist_map]; exact twist_isomorphic_of_sq lq.h2L lq.hr hr0 _
    have hC' : (C * D_tw⁻¹) • (twist lq.d E).map (algebraMap K L) = WS.map (algebraMap S L) := by
      rw [mul_smul, ← hD_tw, inv_smul_smul, hC]
    have hγ'_eq : (twist lq.d E).c₆ / 8 = (c * lq.d ^ 2) ^ 2 * algebraMap R K (1 + 4 * t) := by
      rw [twist_c₆ lq.h2K, mul_div_assoc, hγ_eq]; ring
    exact Or.inr (hbuild_ss (twist lq.d E) (C * D_tw⁻¹) hC' (c * lq.d ^ 2) t
      (mul_ne_zero hc0 (pow_ne_zero 2 lq.hd)) hγ'_eq)
theorem localPoly_ramified_char2 (lq : LocalQuadExt R K S L 2)
    (hF2 : Nat.card (ResidueField R) = 2)
    (hL2 : Nat.card (ResidueField S) = 2)
    (h2_unif : valuation K (IsDiscreteValuationRing.maximalIdeal R) 2 =
      WithZero.exp (-1 : ℤ))
    (hd_case : valuation K (IsDiscreteValuationRing.maximalIdeal R) lq.d =
        WithZero.exp (-1 : ℤ) ∨
      ∃ m : R, lq.d = algebraMap R K (3 + 4 * m))
    (E : WeierstrassCurve K) [E.IsElliptic] :
    (E.map (algebraMap K L)).localPolynomial S =
      E.localPolynomial R * (twist lq.d E).localPolynomial R := by
  refine localPoly_ramified_of_exclusivity_and_descent lq (hL2.trans hF2.symm)
    (fun F _ hgm => by
      rcases hd_case with hd_m1 | ⟨m, hd_eq⟩
      · exact localPoly_twist_eq_one_of_odd_val lq.h2K hd_m1 F hgm
      · exact localPoly_twist_eq_one_of_three_mod4 hF2 h2_unif m hd_eq F hgm)
    (fun F _ hgmL => ?_) E
  let M := (F.map (algebraMap K L)).minimal S
  let WS := M.integralModel S
  let C := ((F.map (algebraMap K L)).exists_isMinimal S).choose
  have hWS : C • F.map (algebraMap K L) = WS.map (algebraMap S L) := (baseChange_integralModel_eq S M).symm
  have hgm_WS : valuation L (IsDiscreteValuationRing.maximalIdeal S) (WS.map (algebraMap S L)).Δ = 1 ∨
      valuation L (IsDiscreteValuationRing.maximalIdeal S) (WS.map (algebraMap S L)).c₄ = 1 := by
    rwa [← hWS]
  by_cases hc4 : valuation L (IsDiscreteValuationRing.maximalIdeal S) (WS.map (algebraMap S L)).c₄ = 1
  · exact ramified_char2_converse_ordinary lq hF2 h2_unif hd_case F WS C hWS hc4
  · have hΔ : valuation L (IsDiscreteValuationRing.maximalIdeal S) (WS.map (algebraMap S L)).Δ = 1 :=
      hgm_WS.resolve_right hc4
    have hc4_lt : valuation L (IsDiscreteValuationRing.maximalIdeal S) (WS.map (algebraMap S L)).c₄ < 1 :=
      lt_of_le_of_ne (by rw [WeierstrassCurve.map_c₄]; exact valuation_le_one _ WS.c₄) hc4
    exact ramified_char2_converse_supersingular lq hF2 h2_unif hd_case F WS C hWS hΔ hc4_lt
end RamifiedChar2
end OMA_ArtinQuad_B2

namespace OMA_ArtinQuad_C
open WeierstrassCurve NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
  IsLocalRing Polynomial OMA_ArtinQuad_B OMA_ArtinQuad_B2
open scoped NumberField Classical
section ResidueAndNorm
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/HasseWeil.exists_hasAnalyticContinuation_rat.R1.H1.lean (via LTS Wiki)
lemma res_card_nf {K : Type} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K)) :
    Nat.card (ResidueField (v.adicCompletionIntegers K)) = Ideal.absNorm v.asIdeal := by
  let Kv := v.adicCompletion K
  let Ov := v.adicCompletionIntegers K
  let iO := algebraMap (𝓞 K) K
  let iK := algebraMap K Kv
  have hK (k : K) : Valued.v (iK k) = v.valuation K k := v.valuedAdicCompletion_eq_valuation' k
  let f := (residue Ov).comp (algebraMap (𝓞 K) Ov)
  have hk : RingHom.ker f = v.asIdeal := by
    ext r
    simp only [RingHom.mem_ker, f, RingHom.coe_comp, Function.comp_apply, residue_eq_zero_iff,
      mem_maximalIdeal, mem_nonunits_iff]
    rw [adicCompletionIntegers.isUnit_iff_valued_eq_one, algebraMap_adicCompletionIntegers_apply]
    change Valued.v (iK (iO r)) ≠ 1 ↔ _
    rw [hK, valuation_of_algebraMap, ← intValuation_lt_one_iff_mem]
    exact ⟨fun h ↦ lt_of_le_of_ne (v.intValuation_le_one r) h, ne_of_lt⟩
  have hs : Function.Surjective f := fun y ↦ by
    obtain ⟨x, rfl⟩ := residue_surjective y
    obtain ⟨z, hz⟩ := (denseRange_algebraMap K v).exists_mem_open
      (by convert (Valued.isOpen_ball (R := Kv) 1).preimage (continuous_sub_right x.1); ext; simp; rfl :
        IsOpen {u : Kv | Valued.v (u - x.1) < 1}) ⟨x.1, by simp [Kv]⟩
    have hz : Valued.v (iK z - x.1) < 1 := hz
    obtain ⟨a, b, hb, hq⟩ : z ∈ v.valuationSubringAtPrime K := by
      rw [valuationSubringAtPrime_eq_valuationSubring]
      change v.valuation K z ≤ 1
      rw [← hK, show iK z = (iK z - x.1) + x.1 by ring]
      exact (ValuationClass.map_add_le_max Valued.v _ _).trans (max_le hz.le x.2)
    have : v.asIdeal.IsMaximal := v.isMaximal
    let _ : Field (𝓞 K ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
    obtain ⟨b', hb'⟩ := Ideal.Quotient.mk_surjective (Ideal.Quotient.mk v.asIdeal b)⁻¹
    refine ⟨a * b', ?_⟩
    change residue _ (algebraMap (𝓞 K) Ov (a * b')) = residue _ x
    rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff, mem_maximalIdeal, mem_nonunits_iff,
      adicCompletionIntegers.isUnit_iff_valued_eq_one]
    apply ne_of_lt
    change Valued.v (iK (iO (a * b')) - x.1) < 1
    rw [show iK (iO (a * b')) - x.1 = iK (iO (a * b') - z) + (iK z - x.1) by rw [map_sub]; ring]
    refine (ValuationClass.map_add_le_max Valued.v _ _).trans_lt (max_lt ?_ hz)
    rw [hK]
    have hb0 : iO b ≠ 0 := fun h ↦ hb (by
      have : b = 0 := FaithfulSMul.algebraMap_injective (𝓞 K) K (by simpa [iO] using h)
      rw [this]; exact v.asIdeal.zero_mem)
    rw [show iO (a * b') - z = iO (a * (b * b' - 1)) / iO b by
        rw [show z = iO a / iO b by simpa [iO, div_eq_mul_inv] using hq,
          map_mul, map_mul, map_sub, map_mul, map_one]; field_simp [hb0],
      map_div₀, valuation_of_algebraMap, valuation_of_algebraMap,
      v.intValuation_eq_one_iff.mpr hb, div_one, intValuation_lt_one_iff_mem]
    exact v.asIdeal.mul_mem_left a (by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, map_one, hb',
        mul_inv_cancel₀ (by rwa [ne_eq, Ideal.Quotient.eq_zero_iff_mem]), sub_self])
  rw [← Nat.card_congr (RingHom.quotientKerEquivOfSurjective hs).toEquiv, hk,
    Ideal.absNorm_apply, Submodule.cardQuot_apply]
lemma one_lt_absNorm_nf {K : Type} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K)) :
    1 < Ideal.absNorm v.asIdeal := by
  have : v.asIdeal.IsMaximal := v.isMaximal
  have : Nontrivial (𝓞 K ⧸ v.asIdeal) := Ideal.Quotient.nontrivial_iff.mpr v.isMaximal.ne_top
  have : Finite (𝓞 K ⧸ v.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot v.asIdeal v.ne_bot
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
  exact Finite.one_lt_card
lemma finite_residueField_adic {K : Type} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K)) :
    Finite (ResidueField (v.adicCompletionIntegers K)) :=
  Nat.finite_of_card_ne_zero (by
    rw [res_card_nf]
    exact Nat.ne_of_gt (lt_trans Nat.zero_lt_one (one_lt_absNorm_nf v)))
lemma northcott_res_card (K : Type) [Field K] [NumberField K] :
    Northcott (fun v : HeightOneSpectrum (𝓞 K) =>
      Nat.card (ResidueField (v.adicCompletionIntegers K))) := by
  refine ⟨fun B => ?_⟩
  have hsub : {v : HeightOneSpectrum (𝓞 K) |
      Nat.card (ResidueField (v.adicCompletionIntegers K)) ≤ B} =
      {v : HeightOneSpectrum (𝓞 K) | Ideal.absNorm v.asIdeal ≤ B} := by
    ext v; simp [res_card_nf]
  rw [hsub]
  exact Set.Finite.of_finite_image
    ((Ideal.finite_setOfPred_absNorm_le B).subset fun _ ⟨_, hv, hI⟩ => hI ▸ hv)
    fun _ _ _ _ h => HeightOneSpectrum.ext h
lemma adicCompletion_two_ne_zero {K : Type} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) : (2 : v.adicCompletion K) ≠ 0 := by
  rw [← map_ofNat (algebraMap K (v.adicCompletion K)) 2]
  exact (_root_.map_ne_zero _).mpr (by norm_num)
lemma adicCompletion_intCast_ne_zero {K : Type} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) {d : ℤ} (hd : d ≠ 0) : (d : v.adicCompletion K) ≠ 0 := by
  rw [← map_intCast (algebraMap K (v.adicCompletion K)) d]
  exact (_root_.map_ne_zero _).mpr (by exact_mod_cast hd)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/HasseWeil.exists_hasAnalyticContinuation_rat.R1.H1.lean (via LTS Wiki)
lemma rat_prime_spec (p : HeightOneSpectrum (𝓞 ℚ)) :
    (Ideal.absNorm p.asIdeal).Prime ∧ p.asIdeal = Ideal.span {(Ideal.absNorm p.asIdeal : 𝓞 ℚ)} := by
  let e := Rat.ringOfIntegersEquiv
  let I := p.asIdeal.map e.toRingHom
  have hM (x : 𝓞 ℚ) : x ∈ p.asIdeal ↔ e x ∈ I := by
    simp only [I, Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective]
    exact ⟨fun hx ↦ ⟨x, hx, rfl⟩, fun ⟨y, hy, h⟩ ↦ e.injective h ▸ hy⟩
  have hIc : I = p.asIdeal.comap e.symm.toRingHom := by
    ext z; rw [Ideal.mem_comap]; change z ∈ I ↔ e.symm z ∈ p.asIdeal; rw [hM, e.apply_symm_apply]
  obtain ⟨g, hg⟩ := IsPrincipalIdealRing.principal I
  change I = Ideal.span {g} at hg
  have hg0 : g ≠ 0 := fun h0 ↦ p.ne_bot <| eq_bot_iff.mpr fun x hx ↦ by
    have h1 : e x ∈ Ideal.span {(0 : ℤ)} := h0 ▸ hg ▸ (hM x).mp hx
    rw [Ideal.span_singleton_zero, Ideal.mem_bot] at h1
    exact Ideal.mem_bot.mpr (e.injective (by simpa using h1))
  have hp : g.natAbs.Prime :=
    Int.prime_iff_natAbs_prime.mp
      ((Ideal.span_singleton_prime hg0).mp (hg ▸ hIc ▸ p.isPrime.comap e.symm.toRingHom))
  have hI : I = Ideal.span {(g.natAbs : ℤ)} := by
    rcases Int.natAbs_eq g with h | h <;> rw [hg, h] <;> simp
  have hc : Ideal.absNorm p.asIdeal = g.natAbs := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply,
      Nat.card_congr (Ideal.quotientEquiv p.asIdeal I e rfl).toEquiv, hI,
      Nat.card_congr (Int.quotientSpanNatEquivZMod g.natAbs).toEquiv, Nat.card_zmod]
  refine ⟨hc ▸ hp, ?_⟩
  ext x
  rw [hM, hI, hc, Ideal.mem_span_singleton, Ideal.mem_span_singleton]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨e.symm k, e.injective (by simpa using hk)⟩,
    fun ⟨k, hk⟩ ↦ ⟨e k, by simpa using congrArg e hk⟩⟩
lemma rat_prime_val_q (p : HeightOneSpectrum (𝓞 ℚ)) :
    p.valuation ℚ (Ideal.absNorm p.asIdeal : ℚ) = WithZero.exp (-1 : ℤ) := by
  have ⟨hprime, hspan⟩ := rat_prime_spec p
  have hq0 : (Ideal.absNorm p.asIdeal : 𝓞 ℚ) ≠ 0 := by exact_mod_cast hprime.ne_zero
  have hcast : (Ideal.absNorm p.asIdeal : ℚ) = algebraMap (𝓞 ℚ) ℚ (Ideal.absNorm p.asIdeal : 𝓞 ℚ) := by
    simp
  rw [hcast, p.valuation_of_algebraMap]
  exact p.intValuation_singleton hq0 hspan
lemma two_ne_zero_res_of_absNorm_ne_two (p : HeightOneSpectrum (𝓞 ℚ))
    (hq2 : Ideal.absNorm p.asIdeal ≠ 2) :
    (2 : ResidueField (p.adicCompletionIntegers ℚ)) ≠ 0 := by
  let Zp := p.adicCompletionIntegers ℚ
  have hq_prime : (Ideal.absNorm p.asIdeal).Prime := (rat_prime_spec p).1
  have hres_p : Nat.card (ResidueField Zp) = Ideal.absNorm p.asIdeal := res_card_nf p
  have : Finite (ResidueField Zp) := finite_residueField_adic p
  let _ : Fintype (ResidueField Zp) := Fintype.ofFinite _
  intro h20
  have hchar : ringChar (ResidueField Zp) = 2 := by
    have hdiv : ringChar (ResidueField Zp) ∣ 2 := ringChar.dvd (by exact_mod_cast h20)
    have hne1 : ringChar (ResidueField Zp) ≠ 1 := by
      intro h1
      have := ringChar.spec (ResidueField Zp) 1
      rw [h1] at this
      exact (one_ne_zero : (1 : ResidueField Zp) ≠ 0) (by simpa using this.mpr (dvd_refl 1))
    rcases (Nat.dvd_prime Nat.prime_two).mp hdiv with h1 | h2
    · exact absurd h1 hne1
    · exact h2
  have h2dvd : 2 ∣ Nat.card (ResidueField Zp) := by
    have : CharP (ResidueField Zp) 2 := hchar ▸ ringChar.charP (ResidueField Zp)
    have hdvd_ord : 2 ∣ Fintype.card (ResidueField Zp) := by
      have hcard0 : (Fintype.card (ResidueField Zp) : ResidueField Zp) = 0 := by
        rw [← nsmul_one]; exact card_nsmul_eq_zero
      exact (CharP.cast_eq_zero_iff (ResidueField Zp) 2 _).mp hcard0
    rwa [Nat.card_eq_fintype_card]
  rw [hres_p] at h2dvd
  exact hq2 ((hq_prime.dvd_iff_eq (by decide)).mp h2dvd)
lemma valued_two_eq_one_of_absNorm_ne_two (p : HeightOneSpectrum (𝓞 ℚ))
    (hq2 : Ideal.absNorm p.asIdeal ≠ 2) :
    Valued.v (2 : p.adicCompletion ℚ) = 1 := by
  have h2k := two_ne_zero_res_of_absNorm_ne_two p hq2
  have h2u : IsUnit (2 : p.adicCompletionIntegers ℚ) := by
    rw [← notMem_maximalIdeal, ← residue_eq_zero_iff, map_ofNat]; exact h2k
  have h1 := adicCompletionIntegers.isUnit_iff_valued_eq_one.mp h2u
  have hcoe : ((2 : p.adicCompletionIntegers ℚ) : p.adicCompletion ℚ) = 2 := by
    change (p.adicCompletionIntegers ℚ).subtype 2 = 2
    exact map_ofNat _ 2
  rwa [hcoe] at h1
lemma valued_algebraMap_adic {K : Type} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) (k : K) :
    Valued.v (algebraMap K (v.adicCompletion K) k) = v.valuation K k :=
  v.valuedAdicCompletion_eq_valuation' k
lemma dvr_valuation_eq_valued {K : Type} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) (x : v.adicCompletion K) :
    (IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers K)).valuation
      (v.adicCompletion K) x = Valued.v x := by
  let Kv := v.adicCompletion K
  let Ov := v.adicCompletionIntegers K
  let pM := IsDiscreteValuationRing.maximalIdeal Ov
  obtain ⟨π₀, hπ₀⟩ := v.valuation_exists_uniformizer K
  have hπK : Valued.v (algebraMap K Kv π₀) = WithZero.exp (-1 : ℤ) :=
    (valued_algebraMap_adic v π₀).trans hπ₀
  let π : Ov := ⟨algebraMap K Kv π₀, by
    change Valued.v (algebraMap K Kv π₀) ≤ 1
    rw [hπK, ← WithZero.exp_zero]; exact WithZero.exp_le_exp.mpr (by decide)⟩
  have hπ_val : Valued.v (π : Kv) = WithZero.exp (-1 : ℤ) := hπK
  have hπ_ne : π ≠ 0 := fun h0 => by
    have : Valued.v (π : Kv) = 0 := by rw [h0]; simp
    rw [hπ_val] at this; exact WithZero.coe_ne_zero this
  have hπ_irr : Irreducible π := by
    refine ⟨?_, fun a b hab => ?_⟩
    · rw [adicCompletionIntegers.isUnit_iff_valued_eq_one]; change Valued.v (π : Kv) ≠ 1
      rw [hπ_val, ← WithZero.exp_zero]; intro h
      have := WithZero.exp_injective h
      norm_num at this
    · have hmul : Valued.v (a : Kv) * Valued.v (b : Kv) = WithZero.exp (-1 : ℤ) := by
        rw [← map_mul, show (a : Kv) * (b : Kv) = (π : Kv) from congrArg Subtype.val hab.symm, hπ_val]
      have ha0 : Valued.v (a : Kv) ≠ 0 := fun h0 => by
        rw [h0, zero_mul] at hmul; exact WithZero.coe_ne_zero hmul.symm
      have hb0 : Valued.v (b : Kv) ≠ 0 := fun h0 => by
        rw [h0, mul_zero] at hmul; exact WithZero.coe_ne_zero hmul.symm
      obtain ⟨ma, hma⟩ := WithZero.ne_zero_iff_exists.mp ha0
      obtain ⟨mb, hmb⟩ := WithZero.ne_zero_iff_exists.mp hb0
      have ha_val : Valued.v (a : Kv) = WithZero.exp (Multiplicative.toAdd ma) := by
        rw [← hma]; rfl
      have hb_val : Valued.v (b : Kv) = WithZero.exp (Multiplicative.toAdd mb) := by
        rw [← hmb]; rfl
      have ha_le : Multiplicative.toAdd ma ≤ 0 := by
        have h1 : WithZero.exp (Multiplicative.toAdd ma) ≤ WithZero.exp (0 : ℤ) := by
          rw [← ha_val, WithZero.exp_zero]; exact a.2
        exact WithZero.exp_le_exp.mp h1
      have hb_le : Multiplicative.toAdd mb ≤ 0 := by
        have h1 : WithZero.exp (Multiplicative.toAdd mb) ≤ WithZero.exp (0 : ℤ) := by
          rw [← hb_val, WithZero.exp_zero]; exact b.2
        exact WithZero.exp_le_exp.mp h1
      have hsum : Multiplicative.toAdd ma + Multiplicative.toAdd mb = -1 := by
        rw [ha_val, hb_val, ← WithZero.exp_add] at hmul
        exact WithZero.exp_injective hmul
      have hcase : Multiplicative.toAdd ma = 0 ∨ Multiplicative.toAdd mb = 0 := by omega
      rcases hcase with h | h
      · left; rw [adicCompletionIntegers.isUnit_iff_valued_eq_one]
        change Valued.v (a : Kv) = 1
        rw [ha_val, h, WithZero.exp_zero]
      · right; rw [adicCompletionIntegers.isUnit_iff_valued_eq_one]
        change Valued.v (b : Kv) = 1
        rw [hb_val, h, WithZero.exp_zero]
  have hspan : pM.asIdeal = Ideal.span {π} :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer π).mp hπ_irr
  have hπ_intVal : pM.intValuation π = WithZero.exp (-1 : ℤ) :=
    pM.intValuation_singleton hπ_ne hspan
  have h_ov : ∀ a : Ov, pM.valuation Kv (algebraMap Ov Kv a) = Valued.v (a : Kv) := by
    intro a
    by_cases ha : a = 0
    · subst ha; simp
    · obtain ⟨n, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha hπ_irr
      rw [pM.valuation_of_algebraMap, map_mul, map_pow, hπ_intVal]
      have hu_pM : pM.intValuation (u : Ov) = 1 :=
        pM.intValuation_eq_one_iff.mpr (by
          change (u : Ov) ∉ IsLocalRing.maximalIdeal Ov
          rw [mem_maximalIdeal, mem_nonunits_iff, not_not]; exact u.isUnit)
      have hu_val : Valued.v ((u : Ov) : Kv) = 1 :=
        adicCompletionIntegers.isUnit_iff_valued_eq_one.mp u.isUnit
      rw [hu_pM, one_mul]
      change WithZero.exp (-1 : ℤ) ^ n = Valued.v (((u : Ov) : Kv) * (π : Kv) ^ n)
      rw [map_mul, map_pow, hu_val, one_mul, hπ_val]
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := Ov) x
  rw [map_div₀, map_div₀, h_ov a, h_ov b]
  rfl
end ResidueAndNorm
section ValuedTopology
lemma valued_exp_of_ne_zero {A : Type*} [Ring A] [Valued A (WithZero (Multiplicative ℤ))]
    {x : A} (hx : Valued.v x ≠ 0) : ∃ m : ℤ, Valued.v x = WithZero.exp m := by
  obtain ⟨u, hu⟩ := WithZero.ne_zero_iff_exists.mp hx
  exact ⟨Multiplicative.toAdd u, by rw [← hu]; rfl⟩
lemma norm_eq_toNNReal_exp {K : Type} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) (m : ℤ) :
    (WithZeroMulInt.toNNReal (NumberField.HeightOneSpectrum.absNorm_ne_zero v) (WithZero.exp m) : ℝ) =
      ((Ideal.absNorm v.asIdeal : ℝ) ^ m) := by
  change ((WithZeroMulInt.toNNReal (NumberField.HeightOneSpectrum.absNorm_ne_zero v)
    (↑(Multiplicative.ofAdd m) : WithZero (Multiplicative ℤ)) : NNReal) : ℝ) = _
  rw [WithZeroMulInt.toNNReal_neg_apply _ WithZero.coe_ne_zero]
  have h1 : Multiplicative.toAdd (WithZero.unzero (WithZero.coe_ne_zero (a := Multiplicative.ofAdd m))) = m := by
    simp [WithZero.unzero_coe]
  rw [h1, NNReal.coe_zpow, NNReal.coe_natCast]
lemma norm_le_pow_of_valued_le {K : Type} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) {x : v.adicCompletion K} {m : ℤ}
    (hx : Valued.v x ≤ WithZero.exp m) :
    ‖x‖ ≤ (Ideal.absNorm v.asIdeal : ℝ) ^ m := by
  rw [NumberField.FinitePlace.norm_def, ← norm_eq_toNNReal_exp v m]
  exact_mod_cast (WithZeroMulInt.toNNReal_strictMono
    (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v)).monotone hx
lemma isOpen_valued_ball {K : Type} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) (x : v.adicCompletion K) (m : ℤ) :
    IsOpen {u : v.adicCompletion K | Valued.v (u - x) < WithZero.exp m} := by
  have hset : {u : v.adicCompletion K | Valued.v (u - x) < WithZero.exp m} =
      Metric.ball x ((Ideal.absNorm v.asIdeal : ℝ) ^ m) := by
    ext u
    simp only [Set.mem_ofPred_eq, Metric.mem_ball, dist_eq_norm, NumberField.FinitePlace.norm_def,
      ← norm_eq_toNNReal_exp v m]
    exact_mod_cast (WithZeroMulInt.toNNReal_strictMono
      (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v)).lt_iff_lt.symm
  rw [hset]
  exact Metric.isOpen_ball
lemma cauchySeq_of_valued_geometric {K : Type} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) (x : ℕ → v.adicCompletion K) (c : ℤ)
    (hstep : ∀ n : ℕ, Valued.v (x (n + 1) - x n) ≤ WithZero.exp (c - (n : ℤ))) :
    ∃ L : v.adicCompletion K, Filter.Tendsto x Filter.atTop (nhds L) := by
  let q : ℝ := Ideal.absNorm v.asIdeal
  have hq1 : (1 : ℝ) < q := by dsimp only [q]; exact_mod_cast one_lt_absNorm_nf v
  have hq0 : (0 : ℝ) < q := lt_trans zero_lt_one hq1
  have hr : q⁻¹ < 1 := inv_lt_one_of_one_lt₀ hq1
  have hdist : ∀ n : ℕ, dist (x n) (x (n + 1)) ≤ q ^ c * q⁻¹ ^ n := by
    intro n
    rw [dist_comm, dist_eq_norm]
    refine (norm_le_pow_of_valued_le v (hstep n)).trans ?_
    rw [zpow_sub₀ hq0.ne', zpow_natCast, div_eq_mul_inv, inv_pow]
  exact CompleteSpace.complete (cauchySeq_of_le_geometric q⁻¹ (q ^ c) hr hdist)
lemma tendsto_zero_of_valued_le {K : Type} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) (x : ℕ → v.adicCompletion K) (c : ℤ)
    (hx : ∀ n : ℕ, Valued.v (x n) ≤ WithZero.exp (c - (n : ℤ))) :
    Filter.Tendsto x Filter.atTop (nhds 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  let q : ℝ := Ideal.absNorm v.asIdeal
  have hq1 : (1 : ℝ) < q := by dsimp only [q]; exact_mod_cast one_lt_absNorm_nf v
  have hq0 : (0 : ℝ) < q := lt_trans zero_lt_one hq1
  have hbound : ∀ n : ℕ, ‖x n‖ ≤ q ^ c * q⁻¹ ^ n := fun n => by
    refine (norm_le_pow_of_valued_le v (hx n)).trans ?_
    rw [zpow_sub₀ hq0.ne', zpow_natCast, div_eq_mul_inv, inv_pow]
  have hlim : Filter.Tendsto (fun n : ℕ => q ^ c * q⁻¹ ^ n) Filter.atTop (nhds 0) := by
    simpa [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hq0.le) (inv_lt_one_of_one_lt₀ hq1)).const_mul (q ^ c)
  exact squeeze_zero (fun n => norm_nonneg _) hbound hlim
lemma newton_step {F : Type*} [Field F] {a y : F} (h2 : (2 : F) ≠ 0) (hy : y ≠ 0) :
    (y + a / y) / 2 - y = -(y ^ 2 - a) / (2 * y) ∧
    ((y + a / y) / 2) ^ 2 - a = (y ^ 2 - a) ^ 2 / (4 * y ^ 2) := by
  have h4 : (4 : F) ≠ 0 := by rw [show (4 : F) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2
  constructor
  · field_simp [h2, hy]; ring
  · field_simp [h2, h4, hy]; ring
lemma hensel_sq_odd (p : HeightOneSpectrum (𝓞 ℚ))
    (h2 : Valued.v (2 : p.adicCompletion ℚ) = 1) {a x₀ : p.adicCompletion ℚ}
    (ha : Valued.v a = 1) (hx₀ : Valued.v (x₀ ^ 2 - a) < 1) : IsSquare a := by
  have h20 : (2 : p.adicCompletion ℚ) ≠ 0 := fun h0 => by rw [h0, map_zero] at h2; exact zero_ne_one h2
  have hx₀_v : Valued.v x₀ = 1 := by
    have hsq : Valued.v (x₀ ^ 2) = 1 := by
      have : x₀ ^ 2 = a + (x₀ ^ 2 - a) := by ring
      rw [this, Valuation.map_add_eq_of_lt_left Valued.v (by rwa [ha]), ha]
    rw [map_pow] at hsq
    exact (pow_eq_one_iff_of_nonneg zero_le (by decide : 2 ≠ 0)).mp hsq
  have hlt_exp : Valued.v (x₀ ^ 2 - a) ≤ WithZero.exp (-1 : ℤ) := by
    by_cases h0 : Valued.v (x₀ ^ 2 - a) = 0
    · rw [h0]; exact zero_le
    · obtain ⟨t, ht⟩ := valued_exp_of_ne_zero h0
      rw [ht] at hx₀ ⊢
      have ht_neg : t < 0 := WithZero.exp_lt_exp.mp (by rwa [WithZero.exp_zero])
      exact WithZero.exp_le_exp.mpr (by omega)
  let seq : ℕ → p.adicCompletion ℚ := Nat.rec x₀ (fun _ y => (y + a / y) / 2)
  have hinv : ∀ n, Valued.v (seq n) = 1 ∧ Valued.v (seq n ^ 2 - a) ≤ WithZero.exp (-1 - (n : ℤ)) := by
    intro n
    induction n with
    | zero => exact ⟨hx₀_v, by simpa [seq] using hlt_exp⟩
    | succ n ih =>
      obtain ⟨hv, herr⟩ := ih
      have hy0 : seq n ≠ 0 := fun h0 => by rw [h0, map_zero] at hv; exact zero_ne_one hv
      have ⟨hstep_eq, herr_eq⟩ := newton_step (a := a) h20 hy0
      have hstep_v : Valued.v (seq (n + 1) - seq n) ≤ WithZero.exp (-1 - (n : ℤ)) := by
        change Valued.v ((seq n + a / seq n) / 2 - seq n) ≤ _
        rw [hstep_eq, map_div₀, Valuation.map_neg, map_mul, h2, hv, mul_one, div_one]; exact herr
      have hnext_v : Valued.v (seq (n + 1)) = 1 := by
        have hlt : Valued.v (seq (n + 1) - seq n) < Valued.v (seq n) := by
          rw [hv, ← WithZero.exp_zero]
          exact hstep_v.trans_lt (WithZero.exp_lt_exp.mpr (by omega))
        have heq : seq (n + 1) = seq n + (seq (n + 1) - seq n) := by ring
        rw [heq, Valuation.map_add_eq_of_lt_left Valued.v hlt, hv]
      have h4v : Valued.v (4 : p.adicCompletion ℚ) = 1 := by
        rw [show (4 : p.adicCompletion ℚ) = 2 * 2 by norm_num, map_mul, h2, mul_one]
      have hnext_err : Valued.v (seq (n + 1) ^ 2 - a) ≤ WithZero.exp (-1 - ((n + 1 : ℕ) : ℤ)) := by
        change Valued.v (((seq n + a / seq n) / 2) ^ 2 - a) ≤ _
        rw [herr_eq, map_div₀, map_pow, map_mul, h4v, map_pow, hv, one_pow, mul_one, div_one]
        refine (pow_le_pow_left' herr 2).trans ?_
        rw [← WithZero.exp_nsmul, nsmul_eq_mul]
        exact WithZero.exp_le_exp.mpr (by push_cast; omega)
      exact ⟨hnext_v, hnext_err⟩
  obtain ⟨L, hL⟩ := cauchySeq_of_valued_geometric p seq (-1) fun n => by
    obtain ⟨hv, herr⟩ := hinv n
    have hy0 : seq n ≠ 0 := fun h0 => by rw [h0, map_zero] at hv; exact zero_ne_one hv
    change Valued.v ((seq n + a / seq n) / 2 - seq n) ≤ _
    rw [(newton_step (a := a) h20 hy0).1, map_div₀, Valuation.map_neg, map_mul, h2, hv, mul_one, div_one]
    exact herr
  have hzero : Filter.Tendsto (fun n => seq n ^ 2 - a) Filter.atTop (nhds 0) :=
    tendsto_zero_of_valued_le p _ (-1) fun n => (hinv n).2
  have hlim : Filter.Tendsto (fun n => seq n ^ 2 - a) Filter.atTop (nhds (L ^ 2 - a)) :=
    (hL.pow 2).sub tendsto_const_nhds
  have hsq : L ^ 2 - a = 0 := tendsto_nhds_unique hlim hzero
  exact ⟨L, by linear_combination -hsq⟩
lemma hensel_sq_two (p : HeightOneSpectrum (𝓞 ℚ))
    (h2 : Valued.v (2 : p.adicCompletion ℚ) = WithZero.exp (-1 : ℤ))
    {a : p.adicCompletion ℚ} (ha : Valued.v (a - 1) ≤ WithZero.exp (-3 : ℤ)) : IsSquare a := by
  have h20 : (2 : p.adicCompletion ℚ) ≠ 0 := fun h0 => by
    rw [h0, map_zero] at h2; exact WithZero.coe_ne_zero h2.symm
  let seq : ℕ → p.adicCompletion ℚ := Nat.rec 1 (fun _ y => (y + a / y) / 2)
  have hinv : ∀ n, Valued.v (seq n) = 1 ∧ Valued.v (seq n ^ 2 - a) ≤ WithZero.exp (-3 - (n : ℤ)) := by
    intro n
    induction n with
    | zero =>
      refine ⟨by simp [seq], ?_⟩
      change Valued.v ((1 : p.adicCompletion ℚ) ^ 2 - a) ≤ WithZero.exp (-3 - (0 : ℤ))
      rw [one_pow, Valuation.map_sub_swap, sub_zero]
      exact ha
    | succ n ih =>
      obtain ⟨hv, herr⟩ := ih
      have hy0 : seq n ≠ 0 := fun h0 => by rw [h0, map_zero] at hv; exact zero_ne_one hv
      have ⟨hstep_eq, herr_eq⟩ := newton_step (a := a) h20 hy0
      have hstep_v : Valued.v (seq (n + 1) - seq n) ≤ WithZero.exp (-2 - (n : ℤ)) := by
        change Valued.v ((seq n + a / seq n) / 2 - seq n) ≤ _
        rw [hstep_eq, map_div₀, Valuation.map_neg, map_mul, h2, hv, mul_one]
        refine (div_le_div_of_nonneg_right herr zero_le).trans ?_
        rw [← WithZero.exp_sub]
        exact WithZero.exp_le_exp.mpr (by omega)
      have hnext_v : Valued.v (seq (n + 1)) = 1 := by
        have hlt : Valued.v (seq (n + 1) - seq n) < Valued.v (seq n) := by
          rw [hv, ← WithZero.exp_zero]
          exact hstep_v.trans_lt (WithZero.exp_lt_exp.mpr (by omega))
        have heq : seq (n + 1) = seq n + (seq (n + 1) - seq n) := by ring
        rw [heq, Valuation.map_add_eq_of_lt_left Valued.v hlt, hv]
      have h4v : Valued.v (4 : p.adicCompletion ℚ) = WithZero.exp (-2 : ℤ) := by
        rw [show (4 : p.adicCompletion ℚ) = 2 * 2 by norm_num, map_mul, h2, ← WithZero.exp_add]; norm_num
      have hnext_err : Valued.v (seq (n + 1) ^ 2 - a) ≤ WithZero.exp (-3 - ((n + 1 : ℕ) : ℤ)) := by
        change Valued.v (((seq n + a / seq n) / 2) ^ 2 - a) ≤ _
        rw [herr_eq, map_div₀, map_pow, map_mul, h4v, map_pow, hv, one_pow, mul_one]
        refine (div_le_div_of_nonneg_right (pow_le_pow_left' herr 2) zero_le).trans ?_
        rw [← WithZero.exp_nsmul, nsmul_eq_mul, ← WithZero.exp_sub]
        exact WithZero.exp_le_exp.mpr (by push_cast; omega)
      exact ⟨hnext_v, hnext_err⟩
  obtain ⟨L, hL⟩ := cauchySeq_of_valued_geometric p seq (-2) fun n => by
    obtain ⟨hv, herr⟩ := hinv n
    have hy0 : seq n ≠ 0 := fun h0 => by rw [h0, map_zero] at hv; exact zero_ne_one hv
    change Valued.v ((seq n + a / seq n) / 2 - seq n) ≤ _
    rw [(newton_step (a := a) h20 hy0).1, map_div₀, Valuation.map_neg, map_mul, h2, hv, mul_one]
    refine (div_le_div_of_nonneg_right herr zero_le).trans ?_
    rw [← WithZero.exp_sub]
    exact WithZero.exp_le_exp.mpr (by omega)
  have hzero : Filter.Tendsto (fun n => seq n ^ 2 - a) Filter.atTop (nhds 0) :=
    tendsto_zero_of_valued_le p _ (-3) fun n => (hinv n).2
  have hlim : Filter.Tendsto (fun n => seq n ^ 2 - a) Filter.atTop (nhds (L ^ 2 - a)) :=
    (hL.pow 2).sub tendsto_const_nhds
  have hsq : L ^ 2 - a = 0 := tendsto_nhds_unique hlim hzero
  exact ⟨L, by linear_combination -hsq⟩
lemma continuous_hom_val_pow {K₁ K₂ : Type} [Field K₁] [NumberField K₁]
    [Field K₂] [NumberField K₂]
    (v₁ : HeightOneSpectrum (𝓞 K₁)) (v₂ : HeightOneSpectrum (𝓞 K₂))
    (g : v₁.adicCompletion K₁ →+* v₂.adicCompletion K₂) (hg : Continuous g)
    (e : ℕ) (he : 0 < e)
    (hval : ∀ a : K₁, Valued.v (g (algebraMap K₁ (v₁.adicCompletion K₁) a)) = v₁.valuation K₁ a ^ e)
    (x : v₁.adicCompletion K₁) :
    Valued.v (g x) = Valued.v x ^ e := by
  by_cases hx : x = 0
  · subst hx; simp [zero_pow he.ne']
  · have hvx0 : Valued.v x ≠ 0 := by rw [ne_eq, Valuation.zero_iff]; exact hx
    obtain ⟨m, hm⟩ := valued_exp_of_ne_zero hvx0
    have hm_pow : Valued.v x ^ e = WithZero.exp ((e : ℤ) * m) := by
      rw [hm, ← WithZero.exp_nsmul, nsmul_eq_mul]
    let U₁ : Set (v₁.adicCompletion K₁) := {u | Valued.v (u - x) < WithZero.exp m}
    let U₂ : Set (v₁.adicCompletion K₁) :=
      g ⁻¹' {w | Valued.v (w - g x) < WithZero.exp ((e : ℤ) * m)}
    have hopen : IsOpen (U₁ ∩ U₂) :=
      (isOpen_valued_ball v₁ x m).inter ((isOpen_valued_ball v₂ (g x) ((e : ℤ) * m)).preimage hg)
    have hmem : x ∈ U₁ ∩ U₂ := ⟨by simp [U₁], by simp [U₂]⟩
    obtain ⟨a, ha₁, ha₂⟩ := (denseRange_algebraMap K₁ v₁).exists_mem_open hopen ⟨x, hmem⟩
    have ha_v : Valued.v (algebraMap K₁ (v₁.adicCompletion K₁) a) = Valued.v x := by
      have heq : algebraMap K₁ (v₁.adicCompletion K₁) a =
          x + (algebraMap K₁ (v₁.adicCompletion K₁) a - x) := by ring
      rw [heq, Valuation.map_add_eq_of_lt_left Valued.v (by rw [hm]; exact ha₁)]
    have hga_v : Valued.v (g (algebraMap K₁ (v₁.adicCompletion K₁) a)) = Valued.v x ^ e := by
      rw [hval, ← valued_algebraMap_adic v₁, ha_v]
    have heq2 : g x = g (algebraMap K₁ (v₁.adicCompletion K₁) a) +
        (g x - g (algebraMap K₁ (v₁.adicCompletion K₁) a)) := by ring
    rw [heq2, Valuation.map_add_eq_of_lt_left Valued.v]
    · exact hga_v
    · rw [Valuation.map_sub_swap, hga_v, hm_pow]; exact ha₂
end ValuedTopology
section PowerSeriesHelpers
lemma localPolynomial_constantCoeff_eq_one {R K : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) :
    ((W.localPolynomial R : PowerSeries ℤ)).constantCoeff = 1 := by
  change (W.localPolynomial R).coeff 0 = 1
  unfold WeierstrassCurve.localPolynomial
  split_ifs <;> simp
lemma powerSeries_subst_coe_comp {p : Polynomial ℤ} {k : ℕ} (hk : k ≠ 0) :
    PowerSeries.subst (PowerSeries.X ^ k : PowerSeries ℤ) (p : PowerSeries ℤ) =
      ((p.comp (Polynomial.X ^ k) : Polynomial ℤ) : PowerSeries ℤ) := by
  rw [PowerSeries.subst_coe (PowerSeries.HasSubst.X_pow hk)]
  induction p using Polynomial.induction_on' with
  | add f g hf hg => simp only [map_add, Polynomial.add_comp, Polynomial.coe_add, hf, hg]
  | monomial n a =>
    simp only [Polynomial.aeval_monomial, Polynomial.monomial_comp,
      Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_pow, Polynomial.coe_X]
    simp
lemma localPowerSeries_mul_of_localPoly {P_K P₁ P₂ : Polynomial ℤ}
    (hK : (P_K : PowerSeries ℤ).constantCoeff = 1)
    (h1 : (P₁ : PowerSeries ℤ).constantCoeff = 1)
    (h2 : (P₂ : PowerSeries ℤ).constantCoeff = 1)
    (hpoly : P_K = P₁ * P₂) :
    (P_K : PowerSeries ℤ).invOfUnit 1 =
      (P₁ : PowerSeries ℤ).invOfUnit 1 * (P₂ : PowerSeries ℤ).invOfUnit 1 := by
  have hinvK : (P_K : PowerSeries ℤ).invOfUnit 1 * ((P₁ : PowerSeries ℤ) * (P₂ : PowerSeries ℤ)) = 1 := by
    rw [← Polynomial.coe_mul, ← hpoly]
    exact PowerSeries.invOfUnit_mul _ 1 hK
  have hinv1 : (P₁ : PowerSeries ℤ) * (P₁ : PowerSeries ℤ).invOfUnit 1 = 1 := by
    rw [mul_comm]; exact PowerSeries.invOfUnit_mul _ 1 h1
  have hinv2 : (P₂ : PowerSeries ℤ) * (P₂ : PowerSeries ℤ).invOfUnit 1 = 1 := by
    rw [mul_comm]; exact PowerSeries.invOfUnit_mul _ 1 h2
  calc (P_K : PowerSeries ℤ).invOfUnit 1
      = (P_K : PowerSeries ℤ).invOfUnit 1 *
          ((P₁ : PowerSeries ℤ) * (P₁ : PowerSeries ℤ).invOfUnit 1) *
          ((P₂ : PowerSeries ℤ) * (P₂ : PowerSeries ℤ).invOfUnit 1) := by
        rw [hinv1, hinv2, mul_one, mul_one]
    _ = ((P_K : PowerSeries ℤ).invOfUnit 1 * ((P₁ : PowerSeries ℤ) * (P₂ : PowerSeries ℤ))) *
          ((P₁ : PowerSeries ℤ).invOfUnit 1 * (P₂ : PowerSeries ℤ).invOfUnit 1) := by ring
    _ = (P₁ : PowerSeries ℤ).invOfUnit 1 * (P₂ : PowerSeries ℤ).invOfUnit 1 := by
        rw [hinvK, one_mul]
lemma localPowerSeries_subst_sq_of_localPoly {P_K P₁ P₂ : Polynomial ℤ}
    (hK : (P_K : PowerSeries ℤ).constantCoeff = 1)
    (h1 : (P₁ : PowerSeries ℤ).constantCoeff = 1)
    (h2 : (P₂ : PowerSeries ℤ).constantCoeff = 1)
    (hpoly : P_K.comp (Polynomial.X ^ 2) = P₁ * P₂) :
    PowerSeries.subst (PowerSeries.X ^ 2 : PowerSeries ℤ) ((P_K : PowerSeries ℤ).invOfUnit 1) =
      (P₁ : PowerSeries ℤ).invOfUnit 1 * (P₂ : PowerSeries ℤ).invOfUnit 1 := by
  have hhs : PowerSeries.HasSubst (PowerSeries.X ^ 2 : PowerSeries ℤ) :=
    PowerSeries.HasSubst.X_pow (by decide : 2 ≠ 0)
  have hinvK : (P_K : PowerSeries ℤ).invOfUnit 1 * (P_K : PowerSeries ℤ) = 1 :=
    PowerSeries.invOfUnit_mul _ 1 hK
  have hsubst : PowerSeries.subst (PowerSeries.X ^ 2 : PowerSeries ℤ)
        ((P_K : PowerSeries ℤ).invOfUnit 1) *
      ((P₁ : PowerSeries ℤ) * (P₂ : PowerSeries ℤ)) = 1 := by
    have h0 := congrArg (PowerSeries.subst (PowerSeries.X ^ 2 : PowerSeries ℤ)) hinvK
    rw [PowerSeries.subst_mul hhs, powerSeries_subst_coe_comp (by decide : 2 ≠ 0),
      hpoly, Polynomial.coe_mul, show (1 : PowerSeries ℤ) = PowerSeries.C 1 from (map_one _).symm,
      PowerSeries.subst_C] at h0
    simpa using h0
  have hinv1 : (P₁ : PowerSeries ℤ) * (P₁ : PowerSeries ℤ).invOfUnit 1 = 1 := by
    rw [mul_comm]; exact PowerSeries.invOfUnit_mul _ 1 h1
  have hinv2 : (P₂ : PowerSeries ℤ) * (P₂ : PowerSeries ℤ).invOfUnit 1 = 1 := by
    rw [mul_comm]; exact PowerSeries.invOfUnit_mul _ 1 h2
  calc PowerSeries.subst (PowerSeries.X ^ 2 : PowerSeries ℤ) ((P_K : PowerSeries ℤ).invOfUnit 1)
      = PowerSeries.subst (PowerSeries.X ^ 2 : PowerSeries ℤ) ((P_K : PowerSeries ℤ).invOfUnit 1) *
          ((P₁ : PowerSeries ℤ) * (P₁ : PowerSeries ℤ).invOfUnit 1) *
          ((P₂ : PowerSeries ℤ) * (P₂ : PowerSeries ℤ).invOfUnit 1) := by
        rw [hinv1, hinv2, mul_one, mul_one]
    _ = (PowerSeries.subst (PowerSeries.X ^ 2 : PowerSeries ℤ) ((P_K : PowerSeries ℤ).invOfUnit 1) *
          ((P₁ : PowerSeries ℤ) * (P₂ : PowerSeries ℤ))) *
          ((P₁ : PowerSeries ℤ).invOfUnit 1 * (P₂ : PowerSeries ℤ).invOfUnit 1) := by ring
    _ = (P₁ : PowerSeries ℤ).invOfUnit 1 * (P₂ : PowerSeries ℤ).invOfUnit 1 := by
        rw [hsubst, one_mul]
end PowerSeriesHelpers
section QuadraticField
variable {K : Type} [Field K] [NumberField K]
lemma quad_finrank_ringOfIntegers (hK : Module.finrank ℚ K = 2) :
    Module.finrank (𝓞 ℚ) (𝓞 K) = 2 := by
  have heq : Module.finrank (𝓞 ℚ) (𝓞 K) = Module.finrank ℤ (𝓞 K) :=
    Algebra.finrank_eq_of_equiv_equiv Rat.ringOfIntegersEquiv (RingEquiv.refl (𝓞 K)) (by
      apply RingHom.ext; intro a
      have ha : algebraMap ℤ (𝓞 ℚ) (Rat.ringOfIntegersEquiv a) = a :=
        Rat.ringOfIntegersEquiv.injective (by simp)
      change algebraMap ℤ (𝓞 K) (Rat.ringOfIntegersEquiv a) = algebraMap (𝓞 ℚ) (𝓞 K) a
      rw [IsScalarTower.algebraMap_apply ℤ (𝓞 ℚ) (𝓞 K), ha])
  rw [heq, NumberField.RingOfIntegers.rank K, hK]
noncomputable def quadBasis (hK : Module.finrank ℚ K = 2) {d : ℤ} (hd : d < 0)
    {r : K} (hr : r ^ 2 = (d : K)) : Module.Basis (Fin 2) ℚ K := by
  have hr_not_rat : ∀ q : ℚ, algebraMap ℚ K q ≠ r := by
    intro q hq
    have h1 : algebraMap ℚ K (q ^ 2) = algebraMap ℚ K (d : ℚ) := by
      rw [map_pow, hq, hr]; simp
    have h2 : q ^ 2 = (d : ℚ) := (algebraMap ℚ K).injective h1
    have h3 : (0 : ℚ) ≤ q ^ 2 := sq_nonneg q
    have h4 : (d : ℚ) < 0 := by exact_mod_cast hd
    linarith
  have hli : LinearIndependent ℚ (![(1 : K), r]) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hsum : algebraMap ℚ K (g 0) + algebraMap ℚ K (g 1) * r = 0 := by
      simpa [Fin.sum_univ_two, Algebra.smul_def] using hg
    have hg1 : g 1 = 0 := by
      by_contra h1
      have hq : algebraMap ℚ K (-(g 0 / g 1)) = r := by
        have h1K : algebraMap ℚ K (g 1) ≠ 0 :=
          fun h0 => h1 ((algebraMap ℚ K).injective (by simpa using h0))
        rw [map_neg, map_div₀]
        apply mul_left_cancel₀ h1K
        rw [mul_neg, mul_div_cancel₀ _ h1K]
        linear_combination -hsum
      exact hr_not_rat _ hq
    have hg0 : g 0 = 0 := by
      rw [hg1, map_zero, zero_mul, add_zero] at hsum
      exact (algebraMap ℚ K).injective (by simpa using hsum)
    intro i; fin_cases i <;> assumption
  exact basisOfLinearIndependentOfCardEqFinrank hli (by simp [hK])
noncomputable def quadConj (hK : Module.finrank ℚ K = 2) {d : ℤ} (hd : d < 0)
    {r : K} (hr : r ^ 2 = (d : K)) : K ≃ₐ[ℚ] K := by
  let b := quadBasis hK hd hr
  have hb0 : b 0 = 1 := by simp [b, quadBasis]
  have hb1 : b 1 = r := by simp [b, quadBasis]
  have hdecomp : ∀ x : K, x = algebraMap ℚ K (b.repr x 0) + algebraMap ℚ K (b.repr x 1) * r := by
    intro x
    have h := b.sum_repr x
    rw [Fin.sum_univ_two, hb0, hb1, Algebra.smul_def, Algebra.smul_def, mul_one] at h
    exact h.symm
  have huniq : ∀ (a c : ℚ),
      b.repr (algebraMap ℚ K a + algebraMap ℚ K c * r) 0 = a ∧
      b.repr (algebraMap ℚ K a + algebraMap ℚ K c * r) 1 = c := by
    intro a c
    have heq : algebraMap ℚ K a + algebraMap ℚ K c * r = a • b 0 + c • b 1 := by
      rw [hb0, hb1, Algebra.smul_def, Algebra.smul_def, mul_one]
    rw [heq, map_add, map_smul, map_smul]; simp
  let f : K → K := fun x => algebraMap ℚ K (b.repr x 0) - algebraMap ℚ K (b.repr x 1) * r
  have hf_form (a c : ℚ) :
      f (algebraMap ℚ K a + algebraMap ℚ K c * r) =
        algebraMap ℚ K a - algebraMap ℚ K c * r := by
    dsimp only [f]; rw [(huniq a c).1, (huniq a c).2]
  have hf_inv : ∀ x, f (f x) = x := by
    intro x
    conv_lhs => rw [hdecomp x]
    rw [hf_form, show algebraMap ℚ K (b.repr x 0) - algebraMap ℚ K (b.repr x 1) * r =
        algebraMap ℚ K (b.repr x 0) + algebraMap ℚ K (-b.repr x 1) * r by rw [map_neg]; ring,
      hf_form, map_neg, neg_mul, sub_neg_eq_add, ← hdecomp x]
  refine
    { toFun := f
      invFun := f
      left_inv := hf_inv
      right_inv := hf_inv
      map_mul' := fun x y => by
        let a₁ := b.repr x 0; let b₁ := b.repr x 1
        let a₂ := b.repr y 0; let b₂ := b.repr y 1
        have hx : x = algebraMap ℚ K a₁ + algebraMap ℚ K b₁ * r := hdecomp x
        have hy : y = algebraMap ℚ K a₂ + algebraMap ℚ K b₂ * r := hdecomp y
        have hxy : x * y = algebraMap ℚ K (a₁ * a₂ + (d : ℚ) * b₁ * b₂) +
            algebraMap ℚ K (a₁ * b₂ + b₁ * a₂) * r := by
          rw [hx, hy, map_add, map_add, map_mul, map_mul, map_mul, map_mul, map_mul]
          have hdK : algebraMap ℚ K (d : ℚ) = (d : K) := by simp
          rw [hdK]
          linear_combination (algebraMap ℚ K b₁ * algebraMap ℚ K b₂) * hr
        rw [hxy, hf_form, hx, hy, hf_form, hf_form, map_add, map_add, map_mul, map_mul,
          map_mul, map_mul, map_mul]
        have hdK : algebraMap ℚ K (d : ℚ) = (d : K) := by simp
        rw [hdK]
        linear_combination -(algebraMap ℚ K b₁ * algebraMap ℚ K b₂) * hr
      map_add' := fun x y => by
        dsimp only [f]
        simp only [map_add, Finsupp.coe_add, Pi.add_apply]
        ring
      commutes' := fun q => by
        have hq : algebraMap ℚ K q = algebraMap ℚ K q + algebraMap ℚ K 0 * r := by simp
        conv_lhs => rw [hq]
        rw [hf_form]; simp }
lemma quadConj_r (hK : Module.finrank ℚ K = 2) {d : ℤ} (hd : d < 0)
    {r : K} (hr : r ^ 2 = (d : K)) : quadConj hK hd hr r = -r := by
  let b := quadBasis hK hd hr
  have hb1 : b 1 = r := by simp [b, quadBasis]
  change algebraMap ℚ K (b.repr r 0) - algebraMap ℚ K (b.repr r 1) * r = -r
  rw [← hb1, b.repr_self]; simp
lemma quadConj_involution (hK : Module.finrank ℚ K = 2) {d : ℤ} (hd : d < 0)
    {r : K} (hr : r ^ 2 = (d : K)) (x : K) :
    quadConj hK hd hr (quadConj hK hd hr x) = x :=
  (quadConj hK hd hr).left_inv x
lemma quadConj_add_mem_rat (hK : Module.finrank ℚ K = 2) {d : ℤ} (hd : d < 0)
    {r : K} (hr : r ^ 2 = (d : K)) (x : K) :
    ∃ q : ℚ, x + quadConj hK hd hr x = algebraMap ℚ K q := by
  let b := quadBasis hK hd hr
  have hb0 : b 0 = 1 := by simp [b, quadBasis]
  have hb1 : b 1 = r := by simp [b, quadBasis]
  have hdecomp : x = algebraMap ℚ K (b.repr x 0) + algebraMap ℚ K (b.repr x 1) * r := by
    have h := b.sum_repr x
    rw [Fin.sum_univ_two, hb0, hb1, Algebra.smul_def, Algebra.smul_def, mul_one] at h
    exact h.symm
  refine ⟨2 * b.repr x 0, ?_⟩
  have hcj : quadConj hK hd hr x = algebraMap ℚ K (b.repr x 0) - algebraMap ℚ K (b.repr x 1) * r := rfl
  rw [hcj, map_mul, map_ofNat]
  linear_combination hdecomp
lemma quadConj_mul_mem_rat (hK : Module.finrank ℚ K = 2) {d : ℤ} (hd : d < 0)
    {r : K} (hr : r ^ 2 = (d : K)) (x : K) :
    ∃ q : ℚ, x * quadConj hK hd hr x = algebraMap ℚ K q := by
  let b := quadBasis hK hd hr
  have hb0 : b 0 = 1 := by simp [b, quadBasis]
  have hb1 : b 1 = r := by simp [b, quadBasis]
  have hdecomp : x = algebraMap ℚ K (b.repr x 0) + algebraMap ℚ K (b.repr x 1) * r := by
    have h := b.sum_repr x
    rw [Fin.sum_univ_two, hb0, hb1, Algebra.smul_def, Algebra.smul_def, mul_one] at h
    exact h.symm
  refine ⟨b.repr x 0 ^ 2 - (d : ℚ) * b.repr x 1 ^ 2, ?_⟩
  have hcj : quadConj hK hd hr x = algebraMap ℚ K (b.repr x 0) - algebraMap ℚ K (b.repr x 1) * r := rfl
  rw [hcj, map_sub, map_pow, map_mul, map_pow]
  have hdK : algebraMap ℚ K (d : ℚ) = (d : K) := by simp
  rw [hdK]
  linear_combination (algebraMap ℚ K (b.repr x 0) - algebraMap ℚ K (b.repr x 1) * r) * hdecomp -
    (algebraMap ℚ K (b.repr x 1) ^ 2) * hr
noncomputable def quadConjO (hK : Module.finrank ℚ K = 2) {d : ℤ} (hd : d < 0)
    {r : K} (hr : r ^ 2 = (d : K)) : 𝓞 K ≃+* 𝓞 K := by
  let τ := quadConj hK hd hr
  let mapInt : 𝓞 K → 𝓞 K := fun x =>
    ⟨τ (x : K), by
      have hx : IsIntegral ℤ (x : K) := x.2
      exact IsIntegral.map (τ.toRingHom.toIntAlgHom) hx⟩
  refine
    { toFun := mapInt
      invFun := mapInt
      left_inv := fun x => Subtype.ext (τ.left_inv x.1)
      right_inv := fun x => Subtype.ext (τ.right_inv x.1)
      map_mul' := fun x y => Subtype.ext (map_mul τ x.1 y.1)
      map_add' := fun x y => Subtype.ext (map_add τ x.1 y.1) }
lemma quadConjO_fixes_rat (hK : Module.finrank ℚ K = 2) {d : ℤ} (hd : d < 0)
    {r : K} (hr : r ^ 2 = (d : K)) (a : 𝓞 ℚ) :
    quadConjO hK hd hr (algebraMap (𝓞 ℚ) (𝓞 K) a) = algebraMap (𝓞 ℚ) (𝓞 K) a := by
  apply Subtype.ext
  change quadConj hK hd hr (algebraMap (𝓞 K) K (algebraMap (𝓞 ℚ) (𝓞 K) a)) =
    algebraMap (𝓞 K) K (algebraMap (𝓞 ℚ) (𝓞 K) a)
  rw [← IsScalarTower.algebraMap_apply (𝓞 ℚ) (𝓞 K) K,
    IsScalarTower.algebraMap_apply (𝓞 ℚ) ℚ K, AlgEquiv.commutes]
def primeBelow (hK : Module.finrank ℚ K = 2) {d : ℤ} (hd : d < 0)
    {r : K} (hr : r ^ 2 = (d : K)) (v : HeightOneSpectrum (𝓞 K)) :
    HeightOneSpectrum (𝓞 ℚ) where
  asIdeal := v.asIdeal.comap (algebraMap (𝓞 ℚ) (𝓞 K))
  isPrime := v.isPrime.comap _
  ne_bot := by
    obtain ⟨x, hxv, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot v.ne_bot
    let n : 𝓞 K := x * quadConjO hK hd hr x
    have hnv : n ∈ v.asIdeal := v.asIdeal.mul_mem_right _ hxv
    have hn0 : n ≠ 0 := mul_ne_zero hx0 (fun h0 => hx0 ((quadConjO hK hd hr).injective (by simpa using h0)))
    obtain ⟨q, hq⟩ := quadConj_mul_mem_rat hK hd hr (x : K)
    have hnq : (n : K) = algebraMap ℚ K q := hq
    have hq_int : IsIntegral ℤ q := by
      have hn_int : IsIntegral ℤ (n : K) := n.2
      rw [hnq] at hn_int
      exact (isIntegral_algebraMap_iff (algebraMap ℚ K).injective).mp hn_int
    let y : 𝓞 ℚ := ⟨q, hq_int⟩
    have hy_eq : algebraMap (𝓞 ℚ) (𝓞 K) y = n := by
      apply Subtype.ext
      change algebraMap (𝓞 K) K (algebraMap (𝓞 ℚ) (𝓞 K) y) = (n : K)
      rw [← IsScalarTower.algebraMap_apply (𝓞 ℚ) (𝓞 K) K,
        IsScalarTower.algebraMap_apply (𝓞 ℚ) ℚ K]
      exact hnq.symm
    have hy_mem : y ∈ v.asIdeal.comap (algebraMap (𝓞 ℚ) (𝓞 K)) := by
      rw [Ideal.mem_comap, hy_eq]; exact hnv
    have hy0 : y ≠ 0 := fun h0 => hn0 (by rw [← hy_eq, h0, map_zero])
    exact fun hbot => hy0 (by rwa [hbot, Ideal.mem_bot] at hy_mem)
lemma liesOver_primeBelow (hK : Module.finrank ℚ K = 2) {d : ℤ} (hd : d < 0)
    {r : K} (hr : r ^ 2 = (d : K)) (v : HeightOneSpectrum (𝓞 K)) :
    v.asIdeal.LiesOver (primeBelow hK hd hr v).asIdeal :=
  ⟨rfl⟩
noncomputable def fiberFinset (_hK : Module.finrank ℚ K = 2) {d : ℤ} (_hd : d < 0)
    {r : K} (_hr : r ^ 2 = (d : K)) (p : HeightOneSpectrum (𝓞 ℚ)) :
    Finset (HeightOneSpectrum (𝓞 K)) :=
  (Set.toFinset (p.asIdeal.primesOver (𝓞 K))).attach.image
    fun Q : {I : Ideal (𝓞 K) // I ∈ (p.asIdeal.primesOver (𝓞 K)).toFinset} =>
    have hQ : Q.1 ∈ p.asIdeal.primesOver (𝓞 K) := (Set.mem_toFinset).mp Q.2
    { asIdeal := Q.1
      isPrime := hQ.1
      ne_bot := by
        have hlo : Q.1.LiesOver p.asIdeal := hQ.2
        intro hbot
        apply p.ne_bot
        rw [hlo.over, hbot]
        ext a
        simp only [Ideal.mem_comap, Ideal.mem_bot]
        exact ⟨fun h => FaithfulSMul.algebraMap_injective (𝓞 ℚ) (𝓞 K) (by simpa using h),
          fun h => by rw [h, map_zero]⟩ }
lemma mem_fiberFinset_iff (hK : Module.finrank ℚ K = 2) {d : ℤ} (hd : d < 0)
    {r : K} (hr : r ^ 2 = (d : K)) (p : HeightOneSpectrum (𝓞 ℚ))
    (v : HeightOneSpectrum (𝓞 K)) :
    v ∈ fiberFinset hK hd hr p ↔ primeBelow hK hd hr v = p := by
  constructor
  · intro hv
    simp only [fiberFinset, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at hv
    obtain ⟨Q, hQ, rfl⟩ := hv
    have hQ' : Q ∈ p.asIdeal.primesOver (𝓞 K) := (Set.mem_toFinset).mp hQ
    exact HeightOneSpectrum.ext hQ'.2.over.symm
  · intro hvp
    have hQ : v.asIdeal ∈ p.asIdeal.primesOver (𝓞 K) :=
      ⟨v.isPrime, ⟨by rw [← hvp]; rfl⟩⟩
    simp only [fiberFinset, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
    exact ⟨v.asIdeal, (Set.mem_toFinset).mpr hQ, HeightOneSpectrum.ext rfl⟩
lemma fiber_ef_sum (hK : Module.finrank ℚ K = 2) {d : ℤ} (hd : d < 0)
    {r : K} (hr : r ^ 2 = (d : K)) (p : HeightOneSpectrum (𝓞 ℚ)) :
    ∑ v ∈ fiberFinset hK hd hr p,
      v.asIdeal.ramificationIdx (𝓞 ℚ) * v.asIdeal.inertiaDeg (𝓞 ℚ) = 2 := by
  have : p.asIdeal.IsPrime := p.isPrime
  have hsum := Ideal.sum_ramification_inertia_eq_finrank p.asIdeal (𝓞 K)
  rw [quad_finrank_ringOfIntegers hK] at hsum
  rw [← hsum]
  symm
  refine Finset.sum_nbij
    (fun Q : ↑(p.asIdeal.primesOver (𝓞 K)) =>
      ({ asIdeal := Q.1
         isPrime := Q.2.1
         ne_bot := by
           intro hbot; apply p.ne_bot; rw [Q.2.2.over, hbot]
           ext a; simp only [Ideal.mem_comap, Ideal.mem_bot]
           exact ⟨fun h => FaithfulSMul.algebraMap_injective (𝓞 ℚ) (𝓞 K) (by simpa using h),
             fun h => by rw [h, map_zero]⟩ } : HeightOneSpectrum (𝓞 K)))
    ?_ ?_ ?_ ?_
  · intro Q _; rw [mem_fiberFinset_iff]; exact HeightOneSpectrum.ext Q.2.2.over.symm
  · intro Q₁ _ Q₂ _ h; exact Subtype.ext (congrArg HeightOneSpectrum.asIdeal h)
  · intro v hv
    have hvp : primeBelow hK hd hr v = p := (mem_fiberFinset_iff hK hd hr p v).mp hv
    refine ⟨⟨v.asIdeal, ⟨v.isPrime, ⟨by rw [← hvp]; rfl⟩⟩⟩, Finset.mem_univ _, HeightOneSpectrum.ext rfl⟩
  · intro Q _; rfl
lemma absNorm_eq_pow_inertiaDeg (hK : Module.finrank ℚ K = 2) {d : ℤ} (hd : d < 0)
    {r : K} (hr : r ^ 2 = (d : K)) (p : HeightOneSpectrum (𝓞 ℚ))
    (v : HeightOneSpectrum (𝓞 K)) (hv : v ∈ fiberFinset hK hd hr p) :
    Ideal.absNorm v.asIdeal = Ideal.absNorm p.asIdeal ^ v.asIdeal.inertiaDeg (𝓞 ℚ) := by
  have hvp : primeBelow hK hd hr v = p := (mem_fiberFinset_iff hK hd hr p v).mp hv
  have : v.asIdeal.LiesOver p.asIdeal := hvp ▸ liesOver_primeBelow hK hd hr v
  have : p.asIdeal.IsMaximal := p.isMaximal
  have : v.asIdeal.IsMaximal := v.isMaximal
  let _ : Field (𝓞 ℚ ⧸ p.asIdeal) := Ideal.Quotient.field p.asIdeal
  let _ : Field (𝓞 K ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
  have hf := Ideal.inertiaDeg_eq_of_isMaximal p.asIdeal v.asIdeal
  have : Finite (𝓞 K ⧸ v.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot v.asIdeal v.ne_bot
  have : Module.Finite (𝓞 ℚ ⧸ p.asIdeal) (𝓞 K ⧸ v.asIdeal) := Module.Finite.of_finite
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, Ideal.absNorm_apply, Submodule.cardQuot_apply, hf]
  exact Module.natCard_eq_pow_finrank (K := 𝓞 ℚ ⧸ p.asIdeal) (V := 𝓞 K ⧸ v.asIdeal)
lemma fiber_trichotomy (hK : Module.finrank ℚ K = 2) {d : ℤ} (hd : d < 0)
    {r : K} (hr : r ^ 2 = (d : K)) (p : HeightOneSpectrum (𝓞 ℚ)) :
    (∃ v₁ v₂, v₁ ≠ v₂ ∧ fiberFinset hK hd hr p = {v₁, v₂} ∧
      v₁.asIdeal.ramificationIdx (𝓞 ℚ) = 1 ∧ v₁.asIdeal.inertiaDeg (𝓞 ℚ) = 1 ∧
      v₂.asIdeal.ramificationIdx (𝓞 ℚ) = 1 ∧ v₂.asIdeal.inertiaDeg (𝓞 ℚ) = 1) ∨
    (∃ v, fiberFinset hK hd hr p = {v} ∧
      v.asIdeal.ramificationIdx (𝓞 ℚ) = 1 ∧ v.asIdeal.inertiaDeg (𝓞 ℚ) = 2) ∨
    (∃ v, fiberFinset hK hd hr p = {v} ∧
      v.asIdeal.ramificationIdx (𝓞 ℚ) = 2 ∧ v.asIdeal.inertiaDeg (𝓞 ℚ) = 1) := by
  let S := fiberFinset hK hd hr p
  have hsum : ∑ v ∈ S, v.asIdeal.ramificationIdx (𝓞 ℚ) * v.asIdeal.inertiaDeg (𝓞 ℚ) = 2 :=
    fiber_ef_sum hK hd hr p
  have hpos : ∀ v ∈ S, 1 ≤ v.asIdeal.ramificationIdx (𝓞 ℚ) ∧ 1 ≤ v.asIdeal.inertiaDeg (𝓞 ℚ) := by
    intro v hv
    have hvp : primeBelow hK hd hr v = p := (mem_fiberFinset_iff hK hd hr p v).mp hv
    have : v.asIdeal.LiesOver p.asIdeal := hvp ▸ liesOver_primeBelow hK hd hr v
    have : v.asIdeal.IsPrime := v.isPrime
    have he0 : p.asIdeal.ramificationIdx' v.asIdeal ≠ 0 :=
      Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver v.asIdeal p.ne_bot
    rw [Ideal.ramificationIdx'_eq_ramificationIdx p.asIdeal v.asIdeal p.ne_bot] at he0
    exact ⟨Nat.pos_of_ne_zero he0, Ideal.inertiaDeg_pos v.asIdeal (𝓞 ℚ)⟩
  have hcard_le : S.card ≤ 2 := by
    have hle : ∑ _v ∈ S, 1 ≤ ∑ v ∈ S, v.asIdeal.ramificationIdx (𝓞 ℚ) * v.asIdeal.inertiaDeg (𝓞 ℚ) :=
      Finset.sum_le_sum fun v hv => Nat.mul_le_mul (hpos v hv).1 (hpos v hv).2
    simpa [hsum] using hle
  have hcard_ne0 : S.card ≠ 0 := fun h0 => by
    have hE : S = ∅ := Finset.card_eq_zero.mp h0
    rw [hE, Finset.sum_empty] at hsum; omega
  have hcard_cases : S.card = 1 ∨ S.card = 2 := by omega
  rcases hcard_cases with h1 | h2
  · obtain ⟨v, hvS⟩ := Finset.card_eq_one.mp h1
    have hv_mem : v ∈ S := hvS ▸ Finset.mem_singleton_self v
    rw [hvS, Finset.sum_singleton] at hsum
    have ⟨he, hf⟩ := hpos v hv_mem
    have hef : (v.asIdeal.ramificationIdx (𝓞 ℚ) = 1 ∧ v.asIdeal.inertiaDeg (𝓞 ℚ) = 2) ∨
        (v.asIdeal.ramificationIdx (𝓞 ℚ) = 2 ∧ v.asIdeal.inertiaDeg (𝓞 ℚ) = 1) := by
      have : v.asIdeal.ramificationIdx (𝓞 ℚ) ≤ 2 := by nlinarith
      interval_cases h : v.asIdeal.ramificationIdx (𝓞 ℚ) <;> [left; right] <;> omega
    rcases hef with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
    · exact Or.inr (Or.inl ⟨v, hvS, h1', h2'⟩)
    · exact Or.inr (Or.inr ⟨v, hvS, h1', h2'⟩)
  · obtain ⟨v₁, v₂, hne, hvS⟩ := Finset.card_eq_two.mp h2
    have hv₁ : v₁ ∈ S := hvS ▸ Finset.mem_insert_self v₁ {v₂}
    have hv₂ : v₂ ∈ S := hvS ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v₂)
    rw [hvS, Finset.sum_pair hne] at hsum
    have ⟨he1, hf1⟩ := hpos v₁ hv₁
    have ⟨he2, hf2⟩ := hpos v₂ hv₂
    have hm1 : 1 ≤ v₁.asIdeal.ramificationIdx (𝓞 ℚ) * v₁.asIdeal.inertiaDeg (𝓞 ℚ) :=
      Nat.mul_le_mul he1 hf1
    have hm2 : 1 ≤ v₂.asIdeal.ramificationIdx (𝓞 ℚ) * v₂.asIdeal.inertiaDeg (𝓞 ℚ) :=
      Nat.mul_le_mul he2 hf2
    have hprod1 : v₁.asIdeal.ramificationIdx (𝓞 ℚ) * v₁.asIdeal.inertiaDeg (𝓞 ℚ) = 1 := by omega
    have hprod2 : v₂.asIdeal.ramificationIdx (𝓞 ℚ) * v₂.asIdeal.inertiaDeg (𝓞 ℚ) = 1 := by omega
    exact Or.inl ⟨v₁, v₂, hne, hvS,
      (mul_eq_one.mp hprod1).1, (mul_eq_one.mp hprod1).2,
      (mul_eq_one.mp hprod2).1, (mul_eq_one.mp hprod2).2⟩
end QuadraticField
section CompletionExtension
variable {K : Type} [Field K] [NumberField K]
lemma ramificationIdx_pos (p : HeightOneSpectrum (𝓞 ℚ)) (v : HeightOneSpectrum (𝓞 K))
    [v.asIdeal.LiesOver p.asIdeal] : 0 < v.asIdeal.ramificationIdx (𝓞 ℚ) := by
  have : v.asIdeal.IsPrime := v.isPrime
  have he0 := Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver v.asIdeal p.ne_bot
  rw [Ideal.ramificationIdx'_eq_ramificationIdx p.asIdeal v.asIdeal p.ne_bot] at he0
  exact Nat.pos_of_ne_zero he0
noncomputable def completionHom (p : HeightOneSpectrum (𝓞 ℚ)) (v : HeightOneSpectrum (𝓞 K))
    [v.asIdeal.LiesOver p.asIdeal] : p.adicCompletion ℚ →+* v.adicCompletion K :=
  (adicCompletion.equiv K v).symm.toRingHom.comp
    ((UniformSpace.Completion.mapRingHom _
      (p.uniformContinuous_algebraMap_liesOver ℚ K v).continuous).comp
      (adicCompletion.equiv ℚ p).toRingHom)
lemma completionHom_continuous (p : HeightOneSpectrum (𝓞 ℚ)) (v : HeightOneSpectrum (𝓞 K))
    [v.asIdeal.LiesOver p.asIdeal] : Continuous (completionHom p v) :=
  (adicCompletion.continuous_ofCompletion K v).comp
    (UniformSpace.Completion.continuous_map.comp (adicCompletion.continuous_toCompletion ℚ p))
lemma completionHom_coe (p : HeightOneSpectrum (𝓞 ℚ)) (v : HeightOneSpectrum (𝓞 K))
    [v.asIdeal.LiesOver p.asIdeal] (q : ℚ) :
    completionHom p v (algebraMap ℚ (p.adicCompletion ℚ) q) =
      algebraMap K (v.adicCompletion K) (algebraMap ℚ K q) := by
  apply adicCompletion.ext K v
  change (UniformSpace.Completion.mapRingHom _
    (p.uniformContinuous_algebraMap_liesOver ℚ K v).continuous)
    ((WithVal.equiv (p.valuation ℚ)).symm q : (p.valuation ℚ).Completion) = _
  rw [UniformSpace.Completion.mapRingHom_coe]
  apply congrArg ((↑) : WithVal (v.valuation K) → (v.valuation K).Completion)
  apply (WithVal.equiv (v.valuation K)).injective
  have heq : (((WithVal.equiv (v.valuation K)).toRingHom.comp
      ((@algebraMap (WithVal (p.valuation ℚ)) (WithVal (v.valuation K)) _ _ _).comp
        (WithVal.equiv (p.valuation ℚ)).symm.toRingHom)) : ℚ →+* K) = algebraMap ℚ K :=
    Subsingleton.elim _ _
  exact RingHom.congr_fun heq q
lemma valued_completionHom (p : HeightOneSpectrum (𝓞 ℚ)) (v : HeightOneSpectrum (𝓞 K))
    [v.asIdeal.LiesOver p.asIdeal] (x : p.adicCompletion ℚ) :
    Valued.v (completionHom p v x) = Valued.v x ^ (v.asIdeal.ramificationIdx (𝓞 ℚ)) := by
  refine continuous_hom_val_pow p v (completionHom p v) (completionHom_continuous p v)
    (v.asIdeal.ramificationIdx (𝓞 ℚ)) (ramificationIdx_pos p v) (fun q => ?_) x
  rw [completionHom_coe, valued_algebraMap_adic v]
  have : v.asIdeal.IsPrime := v.isPrime
  rw [← Ideal.ramificationIdx'_eq_ramificationIdx p.asIdeal v.asIdeal p.ne_bot]
  exact (p.valuation_liesOver K v q).symm
noncomputable def completionIntHom (p : HeightOneSpectrum (𝓞 ℚ)) (v : HeightOneSpectrum (𝓞 K))
    [v.asIdeal.LiesOver p.asIdeal] :
    p.adicCompletionIntegers ℚ →+* v.adicCompletionIntegers K where
  toFun x := ⟨completionHom p v x.1, by
    change Valued.v (completionHom p v x.1) ≤ 1
    rw [valued_completionHom]
    exact pow_le_one₀ zero_le x.2⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' x y := Subtype.ext (map_mul _ x.1 y.1)
  map_zero' := Subtype.ext (map_zero _)
  map_add' x y := Subtype.ext (map_add _ x.1 y.1)
lemma baseChange_eq_map_completionHom (p : HeightOneSpectrum (𝓞 ℚ))
    (v : HeightOneSpectrum (𝓞 K)) [v.asIdeal.LiesOver p.asIdeal]
    (E : WeierstrassCurve ℚ) :
    (E.baseChange K).baseChange (v.adicCompletion K) =
      (E.baseChange (p.adicCompletion ℚ)).map (completionHom p v) := by
  change (E.map (algebraMap ℚ K)).map (algebraMap K (v.adicCompletion K)) =
    (E.map (algebraMap ℚ (p.adicCompletion ℚ))).map (completionHom p v)
  rw [WeierstrassCurve.map_map, WeierstrassCurve.map_map]
  congr 1; apply RingHom.ext; intro q; exact (completionHom_coe p v q).symm
lemma completionHom_surjective_of_e1_f1 (p : HeightOneSpectrum (𝓞 ℚ))
    (v : HeightOneSpectrum (𝓞 K)) [v.asIdeal.LiesOver p.asIdeal]
    (he : v.asIdeal.ramificationIdx (𝓞 ℚ) = 1)
    (hcard : Nat.card (ResidueField (v.adicCompletionIntegers K)) =
      Nat.card (ResidueField (p.adicCompletionIntegers ℚ))) :
    Function.Surjective (completionHom p v) := by
  let Qp := p.adicCompletion ℚ
  let Zp := p.adicCompletionIntegers ℚ
  let Kv := v.adicCompletion K
  let Ov := v.adicCompletionIntegers K
  let ι := completionHom p v
  let ιO := completionIntHom p v
  have hval : ∀ x : Qp, Valued.v (ι x) = Valued.v x := fun x => by
    rw [valued_completionHom, he, pow_one]
  let q : ℕ := Ideal.absNorm p.asIdeal
  have hq_val : Valued.v (algebraMap ℚ Qp (q : ℚ)) = WithZero.exp (-1 : ℤ) :=
    (valued_algebraMap_adic p (q : ℚ)).trans (rat_prime_val_q p)
  let π : Zp := ⟨algebraMap ℚ Qp (q : ℚ), by
    change Valued.v (algebraMap ℚ Qp (q : ℚ)) ≤ 1
    rw [hq_val, ← WithZero.exp_zero]; exact WithZero.exp_le_exp.mpr (by decide)⟩
  have hπ_val : Valued.v (π : Qp) = WithZero.exp (-1 : ℤ) := hq_val
  have hιπ_val : Valued.v (ι (π : Qp)) = WithZero.exp (-1 : ℤ) := by rw [hval, hπ_val]
  have hιπ0 : ι (π : Qp) ≠ 0 := fun h0 => by
    rw [h0, map_zero] at hιπ_val; exact WithZero.coe_ne_zero hιπ_val.symm
  have : IsLocalHom ιO := ⟨fun a ha => by
    rw [adicCompletionIntegers.isUnit_iff_valued_eq_one] at ha ⊢
    change Valued.v (ι a.1) = 1 at ha; rwa [hval] at ha⟩
  let resMap : ResidueField Zp →+* ResidueField Ov := IsLocalRing.ResidueField.map ιO
  have : Finite (ResidueField Zp) := finite_residueField_adic p
  have : Finite (ResidueField Ov) := finite_residueField_adic v
  let _ : Fintype (ResidueField Zp) := Fintype.ofFinite _
  let _ : Fintype (ResidueField Ov) := Fintype.ofFinite _
  have hres_surj : Function.Surjective resMap := by
    have hcard' : Fintype.card (ResidueField Zp) = Fintype.card (ResidueField Ov) := by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]; exact hcard.symm
    exact (Fintype.bijective_iff_injective_and_card resMap).mpr ⟨resMap.injective, hcard'⟩ |>.2
  have hstep_lift : ∀ r : Ov, ∃ a : Zp, ∃ r' : Ov, (r : Kv) - ι (a : Qp) = ι (π : Qp) * (r' : Kv) := by
    intro r
    obtain ⟨u, hu⟩ := hres_surj (residue Ov r)
    obtain ⟨a, rfl⟩ := residue_surjective u
    have hdiff_lt : Valued.v ((r : Kv) - ι (a : Qp)) < 1 := by
      have h0 : residue Ov (r - ιO a) = 0 := by rw [map_sub, sub_eq_zero]; exact hu.symm
      rw [residue_eq_zero_iff, mem_maximalIdeal, mem_nonunits_iff,
        adicCompletionIntegers.isUnit_iff_valued_eq_one] at h0
      exact lt_of_le_of_ne (r - ιO a).2 h0
    have hdiff_le : Valued.v ((r : Kv) - ι (a : Qp)) ≤ WithZero.exp (-1 : ℤ) := by
      by_cases hz : Valued.v ((r : Kv) - ι (a : Qp)) = 0
      · rw [hz]; exact zero_le
      · obtain ⟨t, ht⟩ := valued_exp_of_ne_zero hz
        rw [ht] at hdiff_lt ⊢
        have : t < 0 := WithZero.exp_lt_exp.mp (by rwa [WithZero.exp_zero])
        exact WithZero.exp_le_exp.mpr (by omega)
    let r' : Ov := ⟨((r : Kv) - ι (a : Qp)) / ι (π : Qp), by
      change Valued.v (((r : Kv) - ι (a : Qp)) / ι (π : Qp)) ≤ 1
      rw [map_div₀, hιπ_val]
      exact div_le_one_of_le₀ hdiff_le zero_le⟩
    exact ⟨a, r', by change _ = ι (π : Qp) * (((r : Kv) - ι (a : Qp)) / ι (π : Qp)); rw [mul_div_cancel₀ _ hιπ0]⟩
  have hsurj_Ov : ∀ y : Ov, ∃ x : Qp, ι x = (y : Kv) := by
    intro y
    let step : Zp × Ov → ℕ → Zp × Ov := fun ⟨s, r⟩ n =>
      let a := (hstep_lift r).choose
      let r' := (hstep_lift r).choose_spec.choose
      (s + π ^ n * a, r')
    let seq : ℕ → Zp × Ov := Nat.rec (0, y) (fun n cur => step cur n)
    have hinv : ∀ n, (y : Kv) - ι ((seq n).1 : Qp) = ι (π : Qp) ^ n * ((seq n).2 : Kv) := by
      intro n
      induction n with
      | zero => simp [seq]
      | succ n ih =>
        dsimp only [seq, step]
        set a := (hstep_lift (seq n).2).choose
        set r' := (hstep_lift (seq n).2).choose_spec.choose
        have hr' : ((seq n).2 : Kv) - ι (a : Qp) = ι (π : Qp) * (r' : Kv) :=
          (hstep_lift (seq n).2).choose_spec.choose_spec
        change (y : Kv) - ι (((seq n).1 : Qp) + (π : Qp) ^ n * (a : Qp)) =
          ι (π : Qp) ^ (n + 1) * (r' : Kv)
        rw [map_add, map_mul, map_pow, pow_succ]
        calc (y : Kv) - (ι ((seq n).1 : Qp) + ι (π : Qp) ^ n * ι (a : Qp))
            = ((y : Kv) - ι ((seq n).1 : Qp)) - ι (π : Qp) ^ n * ι (a : Qp) := by ring
          _ = ι (π : Qp) ^ n * (((seq n).2 : Kv) - ι (a : Qp)) := by rw [ih]; ring
          _ = ι (π : Qp) ^ n * ι (π : Qp) * (r' : Kv) := by rw [hr']; ring
    have hstep_diff : ∀ n, Valued.v (((seq (n + 1)).1 : Qp) - ((seq n).1 : Qp)) ≤
        WithZero.exp (0 - (n : ℤ)) := by
      intro n
      dsimp only [seq, step]
      set a := (hstep_lift (seq n).2).choose
      change Valued.v (((seq n).1 : Qp) + (π : Qp) ^ n * (a : Qp) - ((seq n).1 : Qp)) ≤ _
      rw [add_sub_cancel_left, map_mul, map_pow, hπ_val, ← WithZero.exp_nsmul, nsmul_eq_mul]
      have h1 : (n : ℤ) * (-1 : ℤ) = 0 - (n : ℤ) := by ring
      rw [h1]
      exact mul_le_of_le_one_right zero_le a.2
    obtain ⟨L, hL⟩ := cauchySeq_of_valued_geometric p (fun n => ((seq n).1 : Qp)) 0 hstep_diff
    have hιL : Filter.Tendsto (fun n => ι ((seq n).1 : Qp)) Filter.atTop (nhds (ι L)) :=
      (completionHom_continuous p v).continuousAt.tendsto.comp hL
    have hdiff0 : Filter.Tendsto (fun n => (y : Kv) - ι ((seq n).1 : Qp)) Filter.atTop (nhds 0) :=
      tendsto_zero_of_valued_le v _ 0 fun n => by
        rw [hinv n, map_mul, map_pow, hιπ_val, ← WithZero.exp_nsmul, nsmul_eq_mul]
        have h1 : (n : ℤ) * (-1 : ℤ) = 0 - (n : ℤ) := by ring
        rw [h1]
        exact mul_le_of_le_one_right zero_le (seq n).2.2
    have hdiffL : Filter.Tendsto (fun n => (y : Kv) - ι ((seq n).1 : Qp))
        Filter.atTop (nhds ((y : Kv) - ι L)) :=
      tendsto_const_nhds.sub hιL
    exact ⟨L, by linear_combination -(tendsto_nhds_unique hdiffL hdiff0)⟩
  intro z
  by_cases hz : Valued.v z ≤ 1
  · exact hsurj_Ov ⟨z, hz⟩
  · have hz0 : Valued.v z ≠ 0 := fun h0 => hz (by rw [h0]; exact zero_le)
    obtain ⟨m, hm⟩ := valued_exp_of_ne_zero hz0
    let k : ℕ := Int.toNat (max m 0)
    have hprod_le : Valued.v (ι ((π : Qp) ^ k) * z) ≤ 1 := by
      rw [map_mul, hval, map_pow, hπ_val, hm, ← WithZero.exp_nsmul, nsmul_eq_mul,
        ← WithZero.exp_add, ← WithZero.exp_zero]
      exact WithZero.exp_le_exp.mpr (by omega)
    let y : Ov := ⟨ι ((π : Qp) ^ k) * z, hprod_le⟩
    obtain ⟨x, hx⟩ := hsurj_Ov y
    have hx' : ι x = ι ((π : Qp) ^ k) * z := hx
    refine ⟨x / (π : Qp) ^ k, ?_⟩
    rw [map_div₀, hx', map_pow, mul_div_cancel_left₀ _ (pow_ne_zero k hιπ0)]
end CompletionExtension
section UniquePrimeLocalQuad
variable {K : Type} [Field K] [NumberField K]
lemma quadConj_val_eq (hK : Module.finrank ℚ K = 2) {d : ℤ} (hd : d < 0)
    {r : K} (hr : r ^ 2 = (d : K)) (p : HeightOneSpectrum (𝓞 ℚ))
    (v : HeightOneSpectrum (𝓞 K)) (huniq : fiberFinset hK hd hr p = {v}) (x : K) :
    v.valuation K (quadConj hK hd hr x) = v.valuation K x := by
  let τO := quadConjO hK hd hr
  have hv_mem : v ∈ fiberFinset hK hd hr p := huniq ▸ Finset.mem_singleton_self v
  have hvp : primeBelow hK hd hr v = p := (mem_fiberFinset_iff hK hd hr p v).mp hv_mem
  let v' : HeightOneSpectrum (𝓞 K) :=
    { asIdeal := v.asIdeal.comap τO.toRingHom
      isPrime := v.isPrime.comap _
      ne_bot := fun hbot => v.ne_bot (by
        ext y; simp only [Ideal.mem_bot]
        refine ⟨fun hy => ?_, fun hy => by rw [hy]; exact v.asIdeal.zero_mem⟩
        have h1 : τO.symm y ∈ v.asIdeal.comap τO.toRingHom := by rw [Ideal.mem_comap]; simpa using hy
        rw [hbot, Ideal.mem_bot] at h1
        exact τO.symm.injective (by simpa using h1)) }
  have hv'_mem : v' ∈ fiberFinset hK hd hr p := by
    rw [mem_fiberFinset_iff, ← hvp]
    apply HeightOneSpectrum.ext; ext a
    simp only [primeBelow, v', Ideal.mem_comap]
    change τO (algebraMap (𝓞 ℚ) (𝓞 K) a) ∈ v.asIdeal ↔ algebraMap (𝓞 ℚ) (𝓞 K) a ∈ v.asIdeal
    rw [quadConjO_fixes_rat]
  have hv'_eq : v' = v := Finset.mem_singleton.mp (huniq ▸ hv'_mem)
  have hfix_ideal : ∀ a : 𝓞 K, τO a ∈ v.asIdeal ↔ a ∈ v.asIdeal := fun a => by
    have h := congrArg (fun w : HeightOneSpectrum (𝓞 K) => a ∈ w.asIdeal) hv'_eq
    simpa [v', Ideal.mem_comap] using h
  have hmap_ideal : v.asIdeal.map τO.toRingHom = v.asIdeal := by
    ext y
    rw [Ideal.mem_map_iff_of_surjective τO.toRingHom τO.surjective]
    refine ⟨fun ⟨a, ha, hay⟩ => hay ▸ (hfix_ideal a).mpr ha, fun hy => ?_⟩
    exact ⟨τO.symm y, (hfix_ideal (τO.symm y)).mp (by simpa using hy), by simp⟩
  have hfix_pow : ∀ (n : ℕ) (a : 𝓞 K), τO a ∈ v.asIdeal ^ n ↔ a ∈ v.asIdeal ^ n := by
    intro n a
    have hpow : (v.asIdeal ^ n).map τO.toRingHom = v.asIdeal ^ n := by rw [Ideal.map_pow, hmap_ideal]
    have h1 : τO a ∈ (v.asIdeal ^ n).map τO.toRingHom ↔ a ∈ v.asIdeal ^ n := by
      rw [Ideal.mem_map_iff_of_surjective τO.toRingHom τO.surjective]
      exact ⟨fun ⟨b, hb, hba⟩ => τO.injective hba ▸ hb, fun ha => ⟨a, ha, rfl⟩⟩
    rwa [hpow] at h1
  have hint_eq : ∀ a : 𝓞 K, v.intValuation (τO a) = v.intValuation a := by
    intro a
    by_cases ha : a = 0
    · subst ha; simp
    · have hτa0 : τO a ≠ 0 := fun h0 => ha (τO.injective (by simpa using h0))
      have h1 : v.intValuation a ≠ 0 := v.intValuation_ne_zero a ha
      have h2 : v.intValuation (τO a) ≠ 0 := v.intValuation_ne_zero (τO a) hτa0
      obtain ⟨u1, hu1⟩ := WithZero.ne_zero_iff_exists.mp h1
      obtain ⟨u2, hu2⟩ := WithZero.ne_zero_iff_exists.mp h2
      have hv1 : v.intValuation a = WithZero.exp (Multiplicative.toAdd u1) := by rw [← hu1]; rfl
      have hv2 : v.intValuation (τO a) = WithZero.exp (Multiplicative.toAdd u2) := by rw [← hu2]; rfl
      have hle1 : Multiplicative.toAdd u1 ≤ 0 :=
        WithZero.exp_le_exp.mp (by rw [← hv1, WithZero.exp_zero]; exact v.intValuation_le_one a)
      have hle2 : Multiplicative.toAdd u2 ≤ 0 :=
        WithZero.exp_le_exp.mp (by rw [← hv2, WithZero.exp_zero]; exact v.intValuation_le_one (τO a))
      let n1 : ℕ := Int.toNat (-Multiplicative.toAdd u1)
      let n2 : ℕ := Int.toNat (-Multiplicative.toAdd u2)
      have hn1 : v.intValuation a = WithZero.exp (-(n1 : ℤ)) := by rw [hv1]; congr 1; omega
      have hn2 : v.intValuation (τO a) = WithZero.exp (-(n2 : ℤ)) := by rw [hv2]; congr 1; omega
      have h12 : n1 ≤ n2 := by
        have hm1 : a ∈ v.asIdeal ^ n1 := (v.intValuation_le_pow_iff_mem a n1).mp (le_of_eq hn1)
        have hle := (v.intValuation_le_pow_iff_mem (τO a) n1).mpr ((hfix_pow n1 a).mpr hm1)
        rw [hn2] at hle; have := WithZero.exp_le_exp.mp hle; omega
      have h21 : n2 ≤ n1 := by
        have hm1 : τO a ∈ v.asIdeal ^ n2 := (v.intValuation_le_pow_iff_mem (τO a) n2).mp (le_of_eq hn2)
        have hle := (v.intValuation_le_pow_iff_mem a n2).mpr ((hfix_pow n2 a).mp hm1)
        rw [hn1] at hle; have := WithZero.exp_le_exp.mp hle; omega
      rw [hn1, hn2, le_antisymm h12 h21]
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 K) x
  have hτ_alg : ∀ c : 𝓞 K, quadConj hK hd hr (algebraMap (𝓞 K) K c) =
      algebraMap (𝓞 K) K (τO c) := fun _ => rfl
  rw [map_div₀, hτ_alg a, hτ_alg b, map_div₀, map_div₀,
    v.valuation_of_algebraMap, v.valuation_of_algebraMap,
    v.valuation_of_algebraMap, v.valuation_of_algebraMap, hint_eq a, hint_eq b]
lemma unique_prime_localQuadExt (hK : Module.finrank ℚ K = 2) {d : ℤ} (hd : d < 0)
    {r : K} (hr : r ^ 2 = (d : K)) (p : HeightOneSpectrum (𝓞 ℚ))
    (v : HeightOneSpectrum (𝓞 K)) [v.asIdeal.LiesOver p.asIdeal]
    (huniq : fiberFinset hK hd hr p = {v})
    {e : ℕ} (he_eq : v.asIdeal.ramificationIdx (𝓞 ℚ) = e) (he : e = 1 ∨ e = 2) :
    let Zp := p.adicCompletionIntegers ℚ
    let Qp := p.adicCompletion ℚ
    let Ov := v.adicCompletionIntegers K
    let Kv := v.adicCompletion K
    let _ : Algebra Zp Ov := (completionIntHom p v).toAlgebra
    let _ : Algebra Qp Kv := (completionHom p v).toAlgebra
    let _ : Algebra Zp Kv := ((completionHom p v).comp (algebraMap Zp Qp)).toAlgebra
    have : IsScalarTower Zp Qp Kv := IsScalarTower.of_algebraMap_eq fun _ => rfl
    have : IsScalarTower Zp Ov Kv := IsScalarTower.of_algebraMap_eq fun _ => rfl
    ∃ (c : Qp) (_hc : c ≠ 0) (lq : LocalQuadExt Zp Qp Ov Kv e),
      lq.d = c ^ 2 * (d : Qp) ∧
      (Valued.v lq.d = 1 ∨ Valued.v lq.d = WithZero.exp (-1 : ℤ)) ∧
      ¬ IsSquare lq.d := by
  intro Zp Qp Ov Kv _ _ _ _ _
  let ι : Qp →+* Kv := completionHom p v
  have hval_ι : ∀ x : Qp, Valued.v (ι x) = Valued.v x ^ e := fun x => by
    rw [valued_completionHom, he_eq]
  let τ : WithVal (v.valuation K) →+* WithVal (v.valuation K) :=
    (WithVal.equiv (v.valuation K)).symm.toRingHom.comp
      ((quadConj hK hd hr).toRingHom.comp (WithVal.equiv (v.valuation K)).toRingHom)
  have hτ_val : ∀ x : WithVal (v.valuation K), Valued.v (τ x) = Valued.v x :=
    fun x => quadConj_val_eq hK hd hr p v huniq (WithVal.equiv (v.valuation K) x)
  have hτ_uc : UniformContinuous τ := by
    rw [(Valued.hasBasis_uniformity (WithVal (v.valuation K)) (WithZero (Multiplicative ℤ))).uniformContinuous_iff
      (Valued.hasBasis_uniformity (WithVal (v.valuation K)) (WithZero (Multiplicative ℤ)))]
    intro γ _
    refine ⟨γ, trivial, fun x y hxy => ?_⟩
    change Valued.v.restrict (τ y - τ x) < (γ : _)
    have hreq : Valued.v.restrict (τ (y - x)) = Valued.v.restrict (y - x) :=
      MonoidWithZeroHom.ValueGroup₀.embedding_strictMono.injective (by
        simp only [Valuation.embedding_restrict]; exact hτ_val (y - x))
    rw [← map_sub, hreq]; exact hxy
  let σHom : Kv →+* Kv :=
    (adicCompletion.equiv K v).symm.toRingHom.comp
      ((UniformSpace.Completion.mapRingHom τ hτ_uc.continuous).comp
        (adicCompletion.equiv K v).toRingHom)
  have hσ_cont : Continuous σHom :=
    (adicCompletion.continuous_ofCompletion K v).comp
      (UniformSpace.Completion.continuous_map.comp (adicCompletion.continuous_toCompletion K v))
  have hσ_coe : ∀ x : K, σHom (algebraMap K Kv x) = algebraMap K Kv (quadConj hK hd hr x) := by
    intro x
    apply adicCompletion.ext K v
    change (UniformSpace.Completion.mapRingHom τ hτ_uc.continuous)
      ((WithVal.equiv (v.valuation K)).symm x : (v.valuation K).Completion) = _
    rw [UniformSpace.Completion.mapRingHom_coe]; rfl
  have hσ_val : ∀ z : Kv, Valued.v (σHom z) = Valued.v z := fun z => by
    simpa [pow_one] using continuous_hom_val_pow v v σHom hσ_cont 1 Nat.one_pos
      (fun a => by rw [hσ_coe, valued_algebraMap_adic v, pow_one]; exact quadConj_val_eq hK hd hr p v huniq a) z
  have hσ_inv : ∀ z : Kv, σHom (σHom z) = z := by
    have heq : (σHom.comp σHom : Kv → Kv) = id :=
      (denseRange_algebraMap K v).equalizer (hσ_cont.comp hσ_cont) continuous_id (funext fun x => by
        change σHom (σHom (algebraMap K Kv x)) = algebraMap K Kv x
        rw [hσ_coe, hσ_coe, quadConj_involution])
    intro z; exact congrFun heq z
  have hσ_comm : ∀ a : Qp, σHom (ι a) = ι a := by
    have heq : (fun a : Qp => σHom (ι a)) = ι :=
      (denseRange_algebraMap ℚ p).equalizer (hσ_cont.comp (completionHom_continuous p v))
        (completionHom_continuous p v) (funext fun q => by
        change σHom (ι (algebraMap ℚ Qp q)) = ι (algebraMap ℚ Qp q)
        rw [completionHom_coe, hσ_coe, AlgEquiv.commutes])
    intro a; exact congrFun heq a
  let σ : Kv ≃ₐ[Qp] Kv :=
    { toFun := σHom
      invFun := σHom
      left_inv := hσ_inv
      right_inv := hσ_inv
      map_mul' := σHom.map_mul
      map_add' := σHom.map_add
      commutes' := hσ_comm }
  have hσ_coe' : ∀ x : K, σ (algebraMap K Kv x) = algebraMap K Kv (quadConj hK hd hr x) := hσ_coe
  have hσ_val' : ∀ z : Kv, Valued.v (σ z) = Valued.v z := hσ_val
  have hσ_inv' : ∀ z : Kv, σ (σ z) = z := hσ_inv
  have hσ_comm' : ∀ a : Qp, σ (ι a) = ι a := hσ_comm
  have hfixed : ∀ z : Kv, σ z = z → ∃ a : Qp, ι a = z := by
    intro z hz
    have h2_ne0 : Valued.v (2 : Kv) ≠ 0 := by
      rw [ne_eq, Valuation.zero_iff]; exact adicCompletion_two_ne_zero v
    obtain ⟨m2, hm2⟩ := valued_exp_of_ne_zero h2_ne0
    have happrox : ∀ n : ℕ, ∃ x : K,
        Valued.v (algebraMap K Kv x - z) < WithZero.exp (m2 - ((e : ℤ) * (n : ℤ))) := fun n => by
      obtain ⟨x, hx⟩ := (denseRange_algebraMap K v).exists_mem_open
        (isOpen_valued_ball v z (m2 - ((e : ℤ) * (n : ℤ))))
        ⟨z, by change Valued.v (z - z) < WithZero.exp _; rw [sub_self, map_zero]; exact WithZero.zero_lt_coe _⟩
      exact ⟨x, hx⟩
    let xSeq : ℕ → K := fun n => (happrox n).choose
    let aSeq : ℕ → ℚ := fun n => (quadConj_add_mem_rat hK hd hr (xSeq n)).choose / 2
    have ha_eq : ∀ n, algebraMap ℚ K (aSeq n) = (xSeq n + quadConj hK hd hr (xSeq n)) / 2 := by
      intro n; dsimp only [aSeq]
      rw [map_div₀, map_ofNat, ← (quadConj_add_mem_rat hK hd hr (xSeq n)).choose_spec]
    have hιa_eq : ∀ n, ι (algebraMap ℚ Qp (aSeq n)) - z =
        ((algebraMap K Kv (xSeq n) - z) + σ (algebraMap K Kv (xSeq n) - z)) / 2 := by
      intro n
      rw [completionHom_coe, ha_eq n, map_div₀, map_add, map_ofNat, map_sub, hσ_coe', hz]
      have h2K : (2 : Kv) ≠ 0 := adicCompletion_two_ne_zero v
      rw [eq_div_iff h2K, sub_mul, div_mul_cancel₀ _ h2K]; ring
    have hιa_dist : ∀ n, Valued.v (ι (algebraMap ℚ Qp (aSeq n)) - z) <
        WithZero.exp (-((e : ℤ) * (n : ℤ))) := by
      intro n
      rw [hιa_eq n, map_div₀, hm2]
      have hnum : Valued.v ((algebraMap K Kv (xSeq n) - z) + σ (algebraMap K Kv (xSeq n) - z)) <
          WithZero.exp (m2 - ((e : ℤ) * (n : ℤ))) := by
        refine (ValuationClass.map_add_le_max Valued.v _ _).trans_lt
          (max_lt (happrox n).choose_spec ?_)
        rw [hσ_val']; exact (happrox n).choose_spec
      have heq_exp : WithZero.exp (m2 - ((e : ℤ) * (n : ℤ))) / WithZero.exp m2 =
          WithZero.exp (-((e : ℤ) * (n : ℤ))) := by
        rw [← WithZero.exp_sub]; congr 1; ring
      rw [← heq_exp]
      exact div_lt_div_of_pos_right hnum (WithZero.zero_lt_coe _)
    have he_pos : 0 < e := by rcases he with rfl | rfl <;> omega
    have hstep_a : ∀ n : ℕ, Valued.v (algebraMap ℚ Qp (aSeq (n + 1)) - algebraMap ℚ Qp (aSeq n)) ≤
        WithZero.exp (0 - (n : ℤ)) := by
      intro n
      have hι_diff : Valued.v (ι (algebraMap ℚ Qp (aSeq (n + 1)) - algebraMap ℚ Qp (aSeq n))) <
          WithZero.exp (-((e : ℤ) * (n : ℤ))) := by
        rw [map_sub, show ι (algebraMap ℚ Qp (aSeq (n + 1))) - ι (algebraMap ℚ Qp (aSeq n)) =
            (ι (algebraMap ℚ Qp (aSeq (n + 1))) - z) + -(ι (algebraMap ℚ Qp (aSeq n)) - z) by ring]
        refine (ValuationClass.map_add_le_max Valued.v _ _).trans_lt (max_lt ?_ ?_)
        · exact (hιa_dist (n + 1)).trans (WithZero.exp_lt_exp.mpr (by push_cast; nlinarith))
        · rw [Valuation.map_neg]; exact hιa_dist n
      rw [hval_ι] at hι_diff
      by_cases h0 : Valued.v (algebraMap ℚ Qp (aSeq (n + 1)) - algebraMap ℚ Qp (aSeq n)) = 0
      · rw [h0]; exact zero_le
      · obtain ⟨t, ht⟩ := valued_exp_of_ne_zero h0
        rw [ht] at hι_diff ⊢
        rw [← WithZero.exp_nsmul, nsmul_eq_mul] at hι_diff
        have hlt := WithZero.exp_lt_exp.mp hι_diff
        refine WithZero.exp_le_exp.mpr ?_
        nlinarith
    obtain ⟨a, ha⟩ := cauchySeq_of_valued_geometric p (fun n => algebraMap ℚ Qp (aSeq n)) 0 hstep_a
    have hι_lim : Filter.Tendsto (fun n => ι (algebraMap ℚ Qp (aSeq n))) Filter.atTop (nhds (ι a)) :=
      (completionHom_continuous p v).continuousAt.tendsto.comp ha
    have hι_z : Filter.Tendsto (fun n => ι (algebraMap ℚ Qp (aSeq n)) - z) Filter.atTop (nhds 0) :=
      tendsto_zero_of_valued_le v _ 0 fun n =>
        (hιa_dist n).le.trans (WithZero.exp_le_exp.mpr (by nlinarith))
    have hι_z' : Filter.Tendsto (fun n => ι (algebraMap ℚ Qp (aSeq n)) - z) Filter.atTop (nhds (ι a - z)) :=
      hι_lim.sub tendsto_const_nhds
    exact ⟨a, by linear_combination tendsto_nhds_unique hι_z' hι_z⟩
  have hd_ne0 : (d : Qp) ≠ 0 := adicCompletion_intCast_ne_zero p (ne_of_lt hd)
  have hd_val0 : Valued.v (d : Qp) ≠ 0 := by rw [ne_eq, Valuation.zero_iff]; exact hd_ne0
  obtain ⟨k, hk⟩ := valued_exp_of_ne_zero hd_val0
  let m : ℤ := (k + 1) / 2
  let q : ℕ := Ideal.absNorm p.asIdeal
  have hq_val : Valued.v (algebraMap ℚ Qp (q : ℚ)) = WithZero.exp (-1 : ℤ) :=
    (valued_algebraMap_adic p (q : ℚ)).trans (rat_prime_val_q p)
  have hq0 : algebraMap ℚ Qp (q : ℚ) ≠ 0 := fun h0 => by
    rw [h0, map_zero] at hq_val; exact WithZero.coe_ne_zero hq_val.symm
  let c : Qp := (algebraMap ℚ Qp (q : ℚ)) ^ m
  have hc0 : c ≠ 0 := zpow_ne_zero m hq0
  have hc_val : Valued.v c = WithZero.exp (-m) := by
    rw [map_zpow₀, hq_val, ← WithZero.exp_zsmul, zsmul_eq_mul]; congr 1; push_cast; ring
  let d₀ : Qp := c ^ 2 * (d : Qp)
  have hd₀_ne0 : d₀ ≠ 0 := mul_ne_zero (pow_ne_zero 2 hc0) hd_ne0
  have hd₀_val : Valued.v d₀ = WithZero.exp (k - 2 * m) := by
    rw [map_mul, map_pow, hc_val, hk, ← WithZero.exp_nsmul, nsmul_eq_mul, ← WithZero.exp_add]
    congr 1; ring
  have hkm : k - 2 * m = 0 ∨ k - 2 * m = -1 := by dsimp [m]; omega
  let r₀ : Kv := ι c * algebraMap K Kv r
  have hr₀_sq : r₀ ^ 2 = ι d₀ := by
    dsimp only [r₀, d₀]
    rw [mul_pow, ← map_pow (algebraMap K Kv), hr, map_intCast, ← map_pow ι, map_mul, map_intCast]
  have hσ_r₀ : σ r₀ = -r₀ := by
    dsimp only [r₀]
    change σHom (ι c * algebraMap K Kv r) = -(ι c * algebraMap K Kv r)
    rw [map_mul, hσ_comm, hσ_coe, quadConj_r, map_neg, mul_neg]
  have hr₀_ne0 : r₀ ≠ 0 := fun h0 => by
    have : ι d₀ = 0 := by rw [← hr₀_sq, h0, zero_pow (by decide : 2 ≠ 0)]
    exact hd₀_ne0 (ι.injective (by simpa using this))
  have hspan : ∀ z : Kv, ∃ a b : Qp, z = ι a + ι b * r₀ := by
    intro z
    have h2Kv : (2 : Kv) ≠ 0 := adicCompletion_two_ne_zero v
    have hfix1 : σ ((z + σ z) / 2) = (z + σ z) / 2 := by
      rw [map_div₀, map_add, map_ofNat, hσ_inv', add_comm]
    have hfix2 : σ ((z - σ z) / (2 * r₀)) = (z - σ z) / (2 * r₀) := by
      rw [map_div₀, map_sub, map_mul, map_ofNat, hσ_inv', hσ_r₀]
      rw [mul_neg, div_neg, ← neg_div, neg_sub]
    obtain ⟨a, ha⟩ := hfixed _ hfix1
    obtain ⟨b, hb⟩ := hfixed _ hfix2
    refine ⟨a, b, ?_⟩
    rw [ha, hb, div_mul_eq_mul_div, mul_div_mul_right _ _ hr₀_ne0, ← add_div,
      show (z + σ z) + (z - σ z) = 2 * z by ring, mul_div_cancel_left₀ _ h2Kv]
  have hnot_sq : ¬ IsSquare d₀ := by
    rintro ⟨w, hw⟩
    have h0 : (r₀ - ι w) * (r₀ + ι w) = 0 := by
      have : r₀ ^ 2 = ι w ^ 2 := by rw [hr₀_sq, ← map_pow, sq, ← hw]
      linear_combination this
    rcases mul_eq_zero.mp h0 with h | h
    · have hrw : r₀ = ι w := sub_eq_zero.mp h
      have h1 : σ r₀ = r₀ := by rw [hrw, hσ_comm']
      rw [hσ_r₀] at h1
      have h2r : (2 : Kv) * r₀ = 0 := by linear_combination -h1
      exact hr₀_ne0 ((mul_eq_zero.mp h2r).resolve_left (adicCompletion_two_ne_zero v))
    · have hrw : r₀ = ι (-w) := by rw [map_neg]; linear_combination h
      have h1 : σ r₀ = r₀ := by rw [hrw, hσ_comm']
      rw [hσ_r₀] at h1
      have h2r : (2 : Kv) * r₀ = 0 := by linear_combination -h1
      exact hr₀_ne0 ((mul_eq_zero.mp h2r).resolve_left (adicCompletion_two_ne_zero v))
  let lq : LocalQuadExt Zp Qp Ov Kv e :=
    { he := he
      h2K := adicCompletion_two_ne_zero p
      hv := fun x => by
        rw [dvr_valuation_eq_valued v, dvr_valuation_eq_valued p]
        exact hval_ι x
      d := d₀
      hd := hd₀_ne0
      r := r₀
      hr := hr₀_sq
      span := hspan
      σ := σ
      hσ_r := hσ_r₀
      hσ_val := fun z => by
        rw [dvr_valuation_eq_valued v, dvr_valuation_eq_valued v]
        exact hσ_val z }
  refine ⟨c, hc0, lq, rfl, ?_, hnot_sq⟩
  rcases hkm with h0 | h1
  · left; rw [hd₀_val, h0, WithZero.exp_zero]
  · right; rw [hd₀_val, h1]
end UniquePrimeLocalQuad
section MainTheorem
lemma dvr_unit_mod8 {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    (hF2 : Nat.card (ResidueField R) = 2)
    (h2_unif : (IsDiscreteValuationRing.maximalIdeal R).valuation K 2 = WithZero.exp (-1 : ℤ))
    (u : R) (hu : IsUnit u) :
    (∃ a : R, u = 1 + 8 * a) ∨
    (∃ k : R, IsUnit k ∧ u = 1 + 4 * k) ∨
    (∃ m : R, u = 3 + 4 * m) := by
  have : Finite (ResidueField R) := Nat.finite_of_card_ne_zero (by omega)
  let _ : Fintype (ResidueField R) := Fintype.ofFinite _
  have h01 : ∀ x : ResidueField R, x = 0 ∨ x = 1 := by
    intro x
    have hcard : Fintype.card (ResidueField R) = 2 := by rwa [← Nat.card_eq_fintype_card]
    have huniv : ({(0 : ResidueField R), 1} : Finset (ResidueField R)) = Finset.univ :=
      Finset.eq_univ_of_card _ (by rw [Finset.card_pair zero_ne_one, hcard])
    have hx : x ∈ ({(0 : ResidueField R), 1} : Finset (ResidueField R)) := by
      rw [huniv]; exact Finset.mem_univ x
    simpa using hx
  have h2_mem : (2 : R) ∈ IsLocalRing.maximalIdeal R := by
    have hlt : (IsDiscreteValuationRing.maximalIdeal R).valuation K (algebraMap R K 2) < 1 := by
      rw [map_ofNat, h2_unif, ← WithZero.exp_zero]; exact WithZero.exp_lt_exp.mpr (by decide)
    exact (IsDedekindDomain.HeightOneSpectrum.valuation_lt_one_iff_mem _ _).mp hlt
  have h2_irr : Irreducible (2 : R) := by
    refine ⟨by rw [← mem_nonunits_iff, ← mem_maximalIdeal]; exact h2_mem, fun a b hab => ?_⟩
    have hmul : (IsDiscreteValuationRing.maximalIdeal R).valuation K (algebraMap R K a) *
        (IsDiscreteValuationRing.maximalIdeal R).valuation K (algebraMap R K b) =
        WithZero.exp (-1 : ℤ) := by
      rw [← map_mul, ← map_mul, ← hab, map_ofNat, h2_unif]
    have ha0 : (IsDiscreteValuationRing.maximalIdeal R).valuation K (algebraMap R K a) ≠ 0 :=
      fun h0 => by rw [h0, zero_mul] at hmul; exact WithZero.coe_ne_zero hmul.symm
    have hb0 : (IsDiscreteValuationRing.maximalIdeal R).valuation K (algebraMap R K b) ≠ 0 :=
      fun h0 => by rw [h0, mul_zero] at hmul; exact WithZero.coe_ne_zero hmul.symm
    obtain ⟨ma, hma⟩ := WithZero.ne_zero_iff_exists.mp ha0
    obtain ⟨mb, hmb⟩ := WithZero.ne_zero_iff_exists.mp hb0
    have ha_val : (IsDiscreteValuationRing.maximalIdeal R).valuation K (algebraMap R K a) =
        WithZero.exp (Multiplicative.toAdd ma) := by rw [← hma]; rfl
    have hb_val : (IsDiscreteValuationRing.maximalIdeal R).valuation K (algebraMap R K b) =
        WithZero.exp (Multiplicative.toAdd mb) := by rw [← hmb]; rfl
    have ha_le : Multiplicative.toAdd ma ≤ 0 := WithZero.exp_le_exp.mp (by
      rw [← ha_val, WithZero.exp_zero]; exact valuation_le_one (IsDiscreteValuationRing.maximalIdeal R) a)
    have hb_le : Multiplicative.toAdd mb ≤ 0 := WithZero.exp_le_exp.mp (by
      rw [← hb_val, WithZero.exp_zero]; exact valuation_le_one (IsDiscreteValuationRing.maximalIdeal R) b)
    have hsum : Multiplicative.toAdd ma + Multiplicative.toAdd mb = -1 := by
      rw [ha_val, hb_val, ← WithZero.exp_add] at hmul
      exact WithZero.exp_injective hmul
    have hcase : Multiplicative.toAdd ma = 0 ∨ Multiplicative.toAdd mb = 0 := by omega
    rcases hcase with h | h
    · left; rw [← notMem_maximalIdeal]
      exact (IsDedekindDomain.HeightOneSpectrum.valuation_eq_one_iff_notMem _).mp (by
        rw [ha_val, h, WithZero.exp_zero])
    · right; rw [← notMem_maximalIdeal]
      exact (IsDedekindDomain.HeightOneSpectrum.valuation_eq_one_iff_notMem _).mp (by
        rw [hb_val, h, WithZero.exp_zero])
  have h2_span : IsLocalRing.maximalIdeal R = Ideal.span {(2 : R)} :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer (2 : R)).mp h2_irr
  have hdvd2 : ∀ x : R, residue R x = 0 → ∃ y : R, x = 2 * y := fun x hx => by
    rw [residue_eq_zero_iff, h2_span, Ideal.mem_span_singleton] at hx; exact hx
  have hsplit2 : ∀ x : R, (∃ y : R, x = 2 * y) ∨ (∃ y : R, x = 1 + 2 * y) := fun x => by
    rcases h01 (residue R x) with h | h
    · exact Or.inl (hdvd2 x h)
    · right
      obtain ⟨y, hy⟩ := hdvd2 (x - 1) (by rw [map_sub, map_one, h, sub_self])
      exact ⟨y, by linear_combination hy⟩
  have hu1 : residue R u = 1 :=
    (h01 (residue R u)).resolve_left (by
      rw [residue_eq_zero_iff, mem_maximalIdeal, mem_nonunits_iff, not_not]; exact hu)
  obtain ⟨a₁, ha₁⟩ := hdvd2 (u - 1) (by rw [map_sub, map_one, hu1, sub_self])
  have hu_eq1 : u = 1 + 2 * a₁ := by linear_combination ha₁
  rcases hsplit2 a₁ with ⟨a₂, rfl⟩ | ⟨a₂, rfl⟩
  · rcases hsplit2 a₂ with ⟨a₃, rfl⟩ | ⟨a₃, rfl⟩
    · exact Or.inl ⟨a₃, by linear_combination hu_eq1⟩
    · refine Or.inr (Or.inl ⟨1 + 2 * a₃, ?_, by linear_combination hu_eq1⟩)
      rw [← notMem_maximalIdeal, ← residue_eq_zero_iff, map_add, map_one, map_mul,
        (residue_eq_zero_iff (2 : R)).mpr h2_mem, zero_mul, add_zero]
      exact one_ne_zero
  · exact Or.inr (Or.inr ⟨a₂, by linear_combination hu_eq1⟩)
lemma not_one_add_eight_mul_of_not_sq (p : HeightOneSpectrum (𝓞 ℚ))
    (h2 : Valued.v (2 : p.adicCompletion ℚ) = WithZero.exp (-1 : ℤ))
    {d₀ : p.adicCompletion ℚ} (hnot_sq : ¬ IsSquare d₀)
    {a : p.adicCompletionIntegers ℚ} (ha : d₀ = 1 + 8 * (a : p.adicCompletion ℚ)) : False := by
  apply hnot_sq
  refine hensel_sq_two p h2 ?_
  have hsub : d₀ - 1 = 8 * (a : p.adicCompletion ℚ) := by linear_combination ha
  rw [hsub, map_mul, show (8 : p.adicCompletion ℚ) = 2 ^ 3 by norm_num, map_pow, h2,
    ← WithZero.exp_nsmul, nsmul_eq_mul]
  exact mul_le_of_le_one_right zero_le a.2
lemma localEuler_split
    (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (K : Type) [Field K] [NumberField K] (d : ℤ)
    (hK : Module.finrank ℚ K = 2) (hd : d < 0) {r : K} (hr : r ^ 2 = (d : K))
    (p : HeightOneSpectrum (𝓞 ℚ)) (v₁ v₂ : HeightOneSpectrum (𝓞 K))
    (hne : v₁ ≠ v₂) (hfib : fiberFinset hK hd hr p = {v₁, v₂})
    (he1 : v₁.asIdeal.ramificationIdx (𝓞 ℚ) = 1) (hf1 : v₁.asIdeal.inertiaDeg (𝓞 ℚ) = 1)
    (he2 : v₂.asIdeal.ramificationIdx (𝓞 ℚ) = 1) (hf2 : v₂.asIdeal.inertiaDeg (𝓞 ℚ) = 1) :
    ∏ v ∈ fiberFinset hK hd hr p,
      ((E.baseChange K).baseChange (v.adicCompletion K)).localEulerFactor
        (v.adicCompletionIntegers K) =
    (E.baseChange (p.adicCompletion ℚ)).localEulerFactor (p.adicCompletionIntegers ℚ) *
      ((twist (d : ℚ) E).baseChange (p.adicCompletion ℚ)).localEulerFactor
        (p.adicCompletionIntegers ℚ) := by
  let Qp := p.adicCompletion ℚ
  let Zp := p.adicCompletionIntegers ℚ
  let E_p : WeierstrassCurve Qp := E.baseChange Qp
  have hEp_ell : E_p.IsElliptic := by
    refine ⟨?_⟩; change IsUnit (E.map (algebraMap ℚ Qp)).Δ
    rw [WeierstrassCurve.map_Δ, ← E.coe_Δ']; exact E.Δ'.isUnit.map _
  have htw_eq : (twist (d : ℚ) E).baseChange Qp = twist (d : Qp) E_p := by
    change (twist (d : ℚ) E).map (algebraMap ℚ Qp) = twist (d : Qp) (E.map (algebraMap ℚ Qp))
    rw [twist_map]; simp
  have hsplit_v : ∀ v ∈ fiberFinset hK hd hr p,
      v.asIdeal.ramificationIdx (𝓞 ℚ) = 1 →
      v.asIdeal.inertiaDeg (𝓞 ℚ) = 1 →
      ((E.baseChange K).baseChange (v.adicCompletion K)).localEulerFactor
          (v.adicCompletionIntegers K) =
        E_p.localEulerFactor Zp ∧ IsSquare (d : Qp) := by
    intro v hv he_v hf_v
    have hvp : primeBelow hK hd hr v = p := (mem_fiberFinset_iff hK hd hr p v).mp hv
    have : v.asIdeal.LiesOver p.asIdeal := hvp ▸ liesOver_primeBelow hK hd hr v
    have hnorm_v : Ideal.absNorm v.asIdeal = Ideal.absNorm p.asIdeal := by
      rw [absNorm_eq_pow_inertiaDeg hK hd hr p v hv, hf_v, pow_one]
    have hcard_v : Nat.card (ResidueField (v.adicCompletionIntegers K)) =
        Nat.card (ResidueField Zp) := by
      rw [res_card_nf v, res_card_nf p, hnorm_v]
    let ι := completionHom p v
    have hsurj := completionHom_surjective_of_e1_f1 p v he_v hcard_v
    let eK : Qp ≃+* v.adicCompletion K := RingEquiv.ofBijective ι ⟨ι.injective, hsurj⟩
    have hval_eK : ∀ x : Qp, Valued.v (eK x) = Valued.v x := fun x => by
      change Valued.v (ι x) = Valued.v x; rw [valued_completionHom, he_v, pow_one]
    let eR : Zp ≃+* v.adicCompletionIntegers K :=
      RingEquiv.ofBijective (completionIntHom p v)
        ⟨fun a b hab => Subtype.ext (eK.injective (congrArg Subtype.val hab)),
         fun y => by
           refine ⟨⟨eK.symm y.1, ?_⟩, Subtype.ext (eK.apply_symm_apply y.1)⟩
           change Valued.v (eK.symm y.1) ≤ 1
           rw [← hval_eK, eK.apply_symm_apply]; exact y.2⟩
    have hlp : ((E.baseChange K).baseChange (v.adicCompletion K)).localPolynomial
        (v.adicCompletionIntegers K) = E_p.localPolynomial Zp := by
      rw [baseChange_eq_map_completionHom p v E]
      exact localPolynomial_ringEquiv eR eK (fun _ => rfl)
        (fun x => by rw [dvr_valuation_eq_valued v, dvr_valuation_eq_valued p]; exact hval_eK x) E_p
    refine ⟨?_, ⟨eK.symm (algebraMap K (v.adicCompletion K) r), ?_⟩⟩
    · unfold WeierstrassCurve.localEulerFactor WeierstrassCurve.localPowerSeries
      rw [hcard_v, hlp]
    · apply eK.injective
      rw [map_mul, eK.apply_symm_apply, ← sq, ← map_pow, hr, map_intCast, map_intCast]
  have h1 := hsplit_v v₁ (hfib ▸ Finset.mem_insert_self v₁ {v₂}) he1 hf1
  have h2 := hsplit_v v₂ (hfib ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v₂)) he2 hf2
  rw [hfib, Finset.prod_pair hne, h1.1, h2.1, htw_eq]
  congr 1
  unfold WeierstrassCurve.localEulerFactor WeierstrassCurve.localPowerSeries
  rw [localPolynomial_twist_of_isSquare Zp (adicCompletion_two_ne_zero p)
    (adicCompletion_intCast_ne_zero p (ne_of_lt hd)) h1.2 E_p]
lemma localEuler_inert
    (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (K : Type) [Field K] [NumberField K] (d : ℤ)
    (hK : Module.finrank ℚ K = 2) (hd : d < 0) {r : K} (hr : r ^ 2 = (d : K))
    (p : HeightOneSpectrum (𝓞 ℚ)) (v : HeightOneSpectrum (𝓞 K))
    (hfib : fiberFinset hK hd hr p = {v})
    (he1 : v.asIdeal.ramificationIdx (𝓞 ℚ) = 1) (hf2 : v.asIdeal.inertiaDeg (𝓞 ℚ) = 2) :
    ∏ w ∈ fiberFinset hK hd hr p,
      ((E.baseChange K).baseChange (w.adicCompletion K)).localEulerFactor
        (w.adicCompletionIntegers K) =
    (E.baseChange (p.adicCompletion ℚ)).localEulerFactor (p.adicCompletionIntegers ℚ) *
      ((twist (d : ℚ) E).baseChange (p.adicCompletion ℚ)).localEulerFactor
        (p.adicCompletionIntegers ℚ) := by
  let Qp := p.adicCompletion ℚ
  let Zp := p.adicCompletionIntegers ℚ
  let Ov := v.adicCompletionIntegers K
  let Kv := v.adicCompletion K
  let E_p : WeierstrassCurve Qp := E.baseChange Qp
  have hEp_ell : E_p.IsElliptic := by
    refine ⟨?_⟩; change IsUnit (E.map (algebraMap ℚ Qp)).Δ
    rw [WeierstrassCurve.map_Δ, ← E.coe_Δ']; exact E.Δ'.isUnit.map _
  have htw_eq : (twist (d : ℚ) E).baseChange Qp = twist (d : Qp) E_p := by
    change (twist (d : ℚ) E).map (algebraMap ℚ Qp) = twist (d : Qp) (E.map (algebraMap ℚ Qp))
    rw [twist_map]; simp
  have hres_p : Nat.card (ResidueField Zp) = Ideal.absNorm p.asIdeal := res_card_nf p
  have : Finite (ResidueField Zp) := finite_residueField_adic p
  let _ : Fintype (ResidueField Zp) := Fintype.ofFinite _
  have hv_mem : v ∈ fiberFinset hK hd hr p := hfib ▸ Finset.mem_singleton_self v
  have hvp : primeBelow hK hd hr v = p := (mem_fiberFinset_iff hK hd hr p v).mp hv_mem
  have : v.asIdeal.LiesOver p.asIdeal := hvp ▸ liesOver_primeBelow hK hd hr v
  have : Finite (ResidueField Ov) := finite_residueField_adic v
  let _ : Fintype (ResidueField Ov) := Fintype.ofFinite _
  let _ : Algebra Zp Ov := (completionIntHom p v).toAlgebra
  let _ : Algebra Qp Kv := (completionHom p v).toAlgebra
  let _ : Algebra Zp Kv := ((completionHom p v).comp (algebraMap Zp Qp)).toAlgebra
  have : IsScalarTower Zp Qp Kv := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower Zp Ov Kv := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨c, hc0, lq, hd₀_eq, hd₀_val_cases, hnot_sq⟩ :=
    unique_prime_localQuadExt hK hd hr p v hfib he1 (Or.inl rfl)
  have hcard_v : Nat.card (ResidueField Ov) = Nat.card (ResidueField Zp) ^ 2 := by
    rw [res_card_nf v, res_card_nf p, absNorm_eq_pow_inertiaDeg hK hd hr p v hv_mem, hf2]
  have hd₀_val1 : Valued.v lq.d = 1 := by
    rcases hd₀_val_cases with h1 | hm1
    · exact h1
    · exfalso
      have hr_v2 : Valued.v lq.r ^ 2 = WithZero.exp (-1 : ℤ) := by
        rw [← map_pow, lq.hr]
        change Valued.v (completionHom p v lq.d) = _
        rw [valued_completionHom, he1, pow_one, hm1]
      have hr_v0 : Valued.v lq.r ≠ 0 := fun h0 => by
        rw [h0, zero_pow (by decide : 2 ≠ 0)] at hr_v2; exact WithZero.coe_ne_zero hr_v2.symm
      obtain ⟨t, ht⟩ := valued_exp_of_ne_zero hr_v0
      rw [ht, ← WithZero.exp_nsmul, nsmul_eq_mul] at hr_v2
      have := WithZero.exp_injective hr_v2; omega
  have hpoly_inert : ((E_p.map (algebraMap Qp Kv)).localPolynomial Ov).comp (Polynomial.X ^ 2) =
      E_p.localPolynomial Zp * (twist lq.d E_p).localPolynomial Zp := by
    by_cases hq2 : Ideal.absNorm p.asIdeal = 2
    · have hF2 : Nat.card (ResidueField Zp) = 2 := by rw [hres_p, hq2]
      have hL4 : Nat.card (ResidueField Ov) = 4 := by rw [hcard_v, hF2]; norm_num
      have h2_val_Qp : Valued.v (2 : Qp) = WithZero.exp (-1 : ℤ) := by
        have := rat_prime_val_q p; rw [hq2] at this
        simpa [Qp] using (valued_algebraMap_adic p (2 : ℚ)).trans this
      have h2_unif : (IsDiscreteValuationRing.maximalIdeal Zp).valuation Qp 2 =
          WithZero.exp (-1 : ℤ) := by rw [dvr_valuation_eq_valued p]; exact h2_val_Qp
      let u : Zp := ⟨lq.d, hd₀_val1.le⟩
      have hu_u : IsUnit u := adicCompletionIntegers.isUnit_iff_valued_eq_one.mpr hd₀_val1
      rcases dvr_unit_mod8 hF2 h2_unif u hu_u with ⟨a, ha⟩ | ⟨k, hk_u, hk⟩ | ⟨m, hm⟩
      · exact False.elim (not_one_add_eight_mul_of_not_sq p h2_val_Qp hnot_sq (congrArg Subtype.val ha))
      · exact localPoly_inert_char2 lq hF2 hL4 k hk_u (congrArg Subtype.val hk) E_p
      · exfalso
        have hd_eq : lq.d = 3 + 4 * (m : Qp) := congrArg Subtype.val hm
        have h2_Kv : Valued.v (2 : Kv) = WithZero.exp (-1 : ℤ) := by
          have : (2 : Kv) = completionHom p v (2 : Qp) := (map_ofNat (completionHom p v) 2).symm
          rw [this, valued_completionHom, he1, pow_one, h2_val_Qp]
        have h4_Kv : Valued.v (4 : Kv) = WithZero.exp (-2 : ℤ) := by
          rw [show (4 : Kv) = 2 * 2 by norm_num, map_mul, h2_Kv, ← WithZero.exp_add]; norm_num
        have hr_v1 : Valued.v lq.r = 1 := by
          have h2 : Valued.v lq.r ^ 2 = 1 := by
            rw [← map_pow, lq.hr]; change Valued.v (completionHom p v lq.d) = 1
            rw [valued_completionHom, he1, pow_one, hd₀_val1]
          exact (pow_eq_one_iff_of_nonneg zero_le (by decide : 2 ≠ 0)).mp h2
        have hsq_eq : (lq.r + 1) ^ 2 = 2 * lq.r + 4 * (1 + completionHom p v (m : Qp)) := by
          have h1 : lq.r ^ 2 = 3 + 4 * completionHom p v (m : Qp) := by
            rw [lq.hr]; change completionHom p v lq.d = _
            rw [hd_eq, map_add, map_mul, map_ofNat, map_ofNat]
          linear_combination h1
        have hlt : Valued.v (4 * (1 + completionHom p v (m : Qp))) < Valued.v (2 * lq.r) := by
          rw [map_mul, h4_Kv, map_mul, h2_Kv, hr_v1, mul_one]
          have hm1 : Valued.v (1 + completionHom p v (m : Qp)) ≤ 1 := by
            refine (ValuationClass.map_add_le_max Valued.v _ _).trans (max_le (by simp) ?_)
            rw [valued_completionHom, he1, pow_one]; exact m.2
          exact (mul_le_of_le_one_right zero_le hm1).trans_lt (WithZero.exp_lt_exp.mpr (by decide))
        have hv_sq : Valued.v (lq.r + 1) ^ 2 = WithZero.exp (-1 : ℤ) := by
          rw [← map_pow, hsq_eq, Valuation.map_add_eq_of_lt_left Valued.v hlt, map_mul, h2_Kv, hr_v1, mul_one]
        have hne0 : Valued.v (lq.r + 1) ≠ 0 := fun h0 => by
          rw [h0, zero_pow (by decide : 2 ≠ 0)] at hv_sq; exact WithZero.coe_ne_zero hv_sq.symm
        obtain ⟨t, ht⟩ := valued_exp_of_ne_zero hne0
        rw [ht, ← WithZero.exp_nsmul, nsmul_eq_mul] at hv_sq
        have := WithZero.exp_injective hv_sq; omega
    · exact localPoly_inert_odd lq (two_ne_zero_res_of_absNorm_ne_two p hq2)
        (by rw [dvr_valuation_eq_valued p]; exact hd₀_val1) hcard_v E_p
  rw [hfib, Finset.prod_singleton, baseChange_eq_map_completionHom p v E, htw_eq]
  have htw_scale : (twist (d : Qp) E_p).localPolynomial Zp = (twist lq.d E_p).localPolynomial Zp := by
    rw [hd₀_eq]
    exact (localPolynomial_twist_scale_sq Zp (adicCompletion_two_ne_zero p) hc0
      (adicCompletion_intCast_ne_zero p (ne_of_lt hd)) E_p).symm
  unfold WeierstrassCurve.localEulerFactor WeierstrassCurve.localPowerSeries
  rw [hcard_v, htw_scale, ArithmeticFunction.ofPowerSeries_pow _ (by decide : 2 ≠ 0), ← map_mul]
  congr 1
  exact localPowerSeries_subst_sq_of_localPoly
    (localPolynomial_constantCoeff_eq_one _) (localPolynomial_constantCoeff_eq_one _)
    (localPolynomial_constantCoeff_eq_one _) hpoly_inert
lemma localPoly_ramified_odd_helper
    {K : Type} [Field K] [NumberField K]
    (p : HeightOneSpectrum (𝓞 ℚ)) (v : HeightOneSpectrum (𝓞 K)) [v.asIdeal.LiesOver p.asIdeal]
    (he2 : v.asIdeal.ramificationIdx (𝓞 ℚ) = 2)
    (hq2 : Ideal.absNorm p.asIdeal ≠ 2)
    (hcard_v : Nat.card (ResidueField (v.adicCompletionIntegers K)) =
      Nat.card (ResidueField (p.adicCompletionIntegers ℚ)))
    [Algebra (p.adicCompletionIntegers ℚ) (v.adicCompletionIntegers K)]
    [Algebra (p.adicCompletion ℚ) (v.adicCompletion K)]
    [Algebra (p.adicCompletionIntegers ℚ) (v.adicCompletion K)]
    [IsScalarTower (p.adicCompletionIntegers ℚ) (p.adicCompletion ℚ) (v.adicCompletion K)]
    [IsScalarTower (p.adicCompletionIntegers ℚ) (v.adicCompletionIntegers K) (v.adicCompletion K)]
    (halg : ∀ x : p.adicCompletion ℚ, algebraMap (p.adicCompletion ℚ) (v.adicCompletion K) x =
      completionHom p v x)
    (lq : LocalQuadExt (p.adicCompletionIntegers ℚ) (p.adicCompletion ℚ)
      (v.adicCompletionIntegers K) (v.adicCompletion K) 2)
    (hd₀_val_cases : Valued.v lq.d = 1 ∨ Valued.v lq.d = WithZero.exp (-1 : ℤ))
    (hnot_sq : ¬ IsSquare lq.d)
    (E_p : WeierstrassCurve (p.adicCompletion ℚ)) [E_p.IsElliptic] :
    (E_p.map (algebraMap (p.adicCompletion ℚ) (v.adicCompletion K))).localPolynomial
        (v.adicCompletionIntegers K) =
      E_p.localPolynomial (p.adicCompletionIntegers ℚ) *
        (twist lq.d E_p).localPolynomial (p.adicCompletionIntegers ℚ) := by
  let Qp := p.adicCompletion ℚ
  let Zp := p.adicCompletionIntegers ℚ
  let Ov := v.adicCompletionIntegers K
  let Kv := v.adicCompletion K
  have : Finite (ResidueField Zp) := finite_residueField_adic p
  let _ : Fintype (ResidueField Zp) := Fintype.ofFinite _
  have : Finite (ResidueField Ov) := finite_residueField_adic v
  let _ : Fintype (ResidueField Ov) := Fintype.ofFinite _
  have h2k : (2 : ResidueField Zp) ≠ 0 := two_ne_zero_res_of_absNorm_ne_two p hq2
  have h2_val_Qp : Valued.v (2 : Qp) = 1 := valued_two_eq_one_of_absNorm_ne_two p hq2
  have hd_m1 : (IsDiscreteValuationRing.maximalIdeal Zp).valuation Qp lq.d =
      WithZero.exp (-1 : ℤ) := by
    rw [dvr_valuation_eq_valued p]
    rcases hd₀_val_cases with hd1 | hdm1
    · exfalso
      apply hnot_sq
      have hr_v1 : Valued.v lq.r = 1 := by
        have h2 : Valued.v lq.r ^ 2 = 1 := by
          rw [← map_pow, lq.hr, halg, valued_completionHom, he2, hd1, one_pow]
        exact (pow_eq_one_iff_of_nonneg zero_le (by decide : 2 ≠ 0)).mp h2
      let rO : Ov := ⟨lq.r, hr_v1.le⟩
      let u : Zp := ⟨lq.d, hd1.le⟩
      have : IsLocalHom (completionIntHom p v) := ⟨fun a ha => by
        rw [adicCompletionIntegers.isUnit_iff_valued_eq_one] at ha ⊢
        change Valued.v (completionHom p v a.1) = 1 at ha
        rw [valued_completionHom, he2] at ha
        exact (pow_eq_one_iff_of_nonneg zero_le (by decide : 2 ≠ 0)).mp ha⟩
      let resMap : ResidueField Zp →+* ResidueField Ov :=
        IsLocalRing.ResidueField.map (completionIntHom p v)
      have hres_surj : Function.Surjective resMap := by
        have hcard' : Fintype.card (ResidueField Zp) = Fintype.card (ResidueField Ov) := by
          rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]; exact hcard_v.symm
        exact (Fintype.bijective_iff_injective_and_card resMap).mpr
          ⟨resMap.injective, hcard'⟩ |>.2
      obtain ⟨y, hy⟩ := hres_surj (residue Ov rO)
      obtain ⟨x₀, rfl⟩ := residue_surjective y
      have hsq_res : resMap (residue Zp (x₀ ^ 2)) = resMap (residue Zp u) := by
        rw [map_pow, map_pow, hy, ← map_pow]
        have hro2 : rO ^ 2 = completionIntHom p v u := Subtype.ext (lq.hr.trans (halg lq.d))
        rw [hro2]; rfl
      have hsq_Zp : residue Zp (x₀ ^ 2 - u) = 0 := by
        rw [map_sub, sub_eq_zero]; exact resMap.injective hsq_res
      have hlt1 : Valued.v ((x₀ : Qp) ^ 2 - lq.d) < 1 := by
        rw [residue_eq_zero_iff, mem_maximalIdeal, mem_nonunits_iff,
          adicCompletionIntegers.isUnit_iff_valued_eq_one] at hsq_Zp
        have hcoe : ((x₀ ^ 2 - u : Zp) : Qp) = (x₀ : Qp) ^ 2 - lq.d := by
          change Zp.subtype (x₀ ^ 2 - u) = _
          rw [map_sub, map_pow]; rfl
        have hle : Valued.v ((x₀ : Qp) ^ 2 - lq.d) ≤ 1 := hcoe ▸ (x₀ ^ 2 - u).2
        have hne : Valued.v ((x₀ : Qp) ^ 2 - lq.d) ≠ 1 := hcoe ▸ hsq_Zp
        exact lt_of_le_of_ne hle hne
      exact hensel_sq_odd p h2_val_Qp hd1 hlt1
    · exact hdm1
  exact localPoly_ramified_odd lq h2k hd_m1 hcard_v E_p
lemma localEuler_ramified
    (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (K : Type) [Field K] [NumberField K] (d : ℤ)
    (hK : Module.finrank ℚ K = 2) (hd : d < 0) {r : K} (hr : r ^ 2 = (d : K))
    (p : HeightOneSpectrum (𝓞 ℚ)) (v : HeightOneSpectrum (𝓞 K))
    (hfib : fiberFinset hK hd hr p = {v})
    (he2 : v.asIdeal.ramificationIdx (𝓞 ℚ) = 2) (hf1 : v.asIdeal.inertiaDeg (𝓞 ℚ) = 1) :
    ∏ w ∈ fiberFinset hK hd hr p,
      ((E.baseChange K).baseChange (w.adicCompletion K)).localEulerFactor
        (w.adicCompletionIntegers K) =
    (E.baseChange (p.adicCompletion ℚ)).localEulerFactor (p.adicCompletionIntegers ℚ) *
      ((twist (d : ℚ) E).baseChange (p.adicCompletion ℚ)).localEulerFactor
        (p.adicCompletionIntegers ℚ) := by
  let Qp := p.adicCompletion ℚ
  let Zp := p.adicCompletionIntegers ℚ
  let Ov := v.adicCompletionIntegers K
  let Kv := v.adicCompletion K
  let E_p : WeierstrassCurve Qp := E.baseChange Qp
  have hEp_ell : E_p.IsElliptic := by
    refine ⟨?_⟩; change IsUnit (E.map (algebraMap ℚ Qp)).Δ
    rw [WeierstrassCurve.map_Δ, ← E.coe_Δ']; exact E.Δ'.isUnit.map _
  have htw_eq : (twist (d : ℚ) E).baseChange Qp = twist (d : Qp) E_p := by
    change (twist (d : ℚ) E).map (algebraMap ℚ Qp) = twist (d : Qp) (E.map (algebraMap ℚ Qp))
    rw [twist_map]; simp
  have hres_p : Nat.card (ResidueField Zp) = Ideal.absNorm p.asIdeal := res_card_nf p
  have : Finite (ResidueField Zp) := finite_residueField_adic p
  let _ : Fintype (ResidueField Zp) := Fintype.ofFinite _
  have hv_mem : v ∈ fiberFinset hK hd hr p := hfib ▸ Finset.mem_singleton_self v
  have hvp : primeBelow hK hd hr v = p := (mem_fiberFinset_iff hK hd hr p v).mp hv_mem
  have : v.asIdeal.LiesOver p.asIdeal := hvp ▸ liesOver_primeBelow hK hd hr v
  have : Finite (ResidueField Ov) := finite_residueField_adic v
  let _ : Fintype (ResidueField Ov) := Fintype.ofFinite _
  let _ : Algebra Zp Ov := (completionIntHom p v).toAlgebra
  let _ : Algebra Qp Kv := (completionHom p v).toAlgebra
  let _ : Algebra Zp Kv := ((completionHom p v).comp (algebraMap Zp Qp)).toAlgebra
  have : IsScalarTower Zp Qp Kv := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower Zp Ov Kv := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨c, hc0, lq, hd₀_eq, hd₀_val_cases, hnot_sq⟩ :=
    unique_prime_localQuadExt hK hd hr p v hfib he2 (Or.inr rfl)
  have hcard_v : Nat.card (ResidueField Ov) = Nat.card (ResidueField Zp) := by
    rw [res_card_nf v, res_card_nf p, absNorm_eq_pow_inertiaDeg hK hd hr p v hv_mem, hf1, pow_one]
  have hpoly_ram : (E_p.map (algebraMap Qp Kv)).localPolynomial Ov =
      E_p.localPolynomial Zp * (twist lq.d E_p).localPolynomial Zp := by
    by_cases hq2 : Ideal.absNorm p.asIdeal = 2
    · have hF2 : Nat.card (ResidueField Zp) = 2 := by rw [hres_p, hq2]
      have hL2 : Nat.card (ResidueField Ov) = 2 := by rw [hcard_v, hF2]
      have h2_val_Qp : Valued.v (2 : Qp) = WithZero.exp (-1 : ℤ) := by
        have := rat_prime_val_q p; rw [hq2] at this
        simpa [Qp] using (valued_algebraMap_adic p (2 : ℚ)).trans this
      have h2_unif : (IsDiscreteValuationRing.maximalIdeal Zp).valuation Qp 2 =
          WithZero.exp (-1 : ℤ) := by rw [dvr_valuation_eq_valued p]; exact h2_val_Qp
      have hd_case : (IsDiscreteValuationRing.maximalIdeal Zp).valuation Qp lq.d =
            WithZero.exp (-1 : ℤ) ∨
          ∃ m : Zp, lq.d = algebraMap Zp Qp (3 + 4 * m) := by
        rcases hd₀_val_cases with hd1 | hdm1
        · let u : Zp := ⟨lq.d, hd1.le⟩
          have hu_u : IsUnit u := adicCompletionIntegers.isUnit_iff_valued_eq_one.mpr hd1
          rcases dvr_unit_mod8 hF2 h2_unif u hu_u with ⟨a, ha⟩ | ⟨k, hk_u, hk⟩ | ⟨m, hm⟩
          · exact False.elim (not_one_add_eight_mul_of_not_sq p h2_val_Qp hnot_sq (congrArg Subtype.val ha))
          · exfalso
            let α : Kv := (lq.r - 1) / 2
            have hα_eq : α ^ 2 + α = completionHom p v (k : Qp) := by
              have h1 : lq.r ^ 2 = 1 + 4 * completionHom p v (k : Qp) := by
                rw [lq.hr]; change completionHom p v lq.d = _
                have hkd : lq.d = 1 + 4 * (k : Qp) := congrArg Subtype.val hk
                rw [hkd, map_add, map_one, map_mul, map_ofNat]
              have h2Kv : (2 : Kv) ≠ 0 := adicCompletion_two_ne_zero v
              dsimp only [α]; field_simp [h2Kv]; linear_combination h1
            have hk_v1 : Valued.v (completionHom p v (k : Qp)) = 1 := by
              rw [valued_completionHom, he2, adicCompletionIntegers.isUnit_iff_valued_eq_one.mp hk_u, one_pow]
            have hα_le : Valued.v α ≤ 1 := by
              by_contra hgt; push Not at hgt
              have hlt : Valued.v α < Valued.v (α ^ 2) := by
                rw [map_pow, sq]; exact lt_mul_of_one_lt_right (lt_trans zero_lt_one hgt) hgt
              have h1 : Valued.v (α ^ 2 + α) = Valued.v (α ^ 2) :=
                Valuation.map_add_eq_of_lt_left Valued.v hlt
              rw [hα_eq, hk_v1, map_pow] at h1
              exact (one_lt_pow₀ hgt (by decide : 2 ≠ 0)).ne h1
            let αO : Ov := ⟨α, hα_le⟩
            have hres_eq := congrArg (residue Ov) (Subtype.ext hα_eq : αO ^ 2 + αO = completionIntHom p v k)
            rw [map_add, map_pow] at hres_eq
            have h01S : ∀ x : ResidueField Ov, x = 0 ∨ x = 1 := by
              intro x
              have hcard : Fintype.card (ResidueField Ov) = 2 := by rwa [← Nat.card_eq_fintype_card]
              have huniv : ({(0 : ResidueField Ov), 1} : Finset (ResidueField Ov)) = Finset.univ :=
                Finset.eq_univ_of_card _ (by rw [Finset.card_pair zero_ne_one, hcard])
              have hx : x ∈ ({(0 : ResidueField Ov), 1} : Finset (ResidueField Ov)) := by
                rw [huniv]; exact Finset.mem_univ x
              simpa using hx
            have h2S : (1 : ResidueField Ov) + 1 = 0 := by
              rcases h01S (1 + 1) with h | h
              · exact h
              · exfalso; exact one_ne_zero (add_left_cancel (h.trans (add_zero _).symm))
            have hlhs0 : residue Ov αO ^ 2 + residue Ov αO = 0 := by
              rcases h01S (residue Ov αO) with h | h
              · rw [h]; simp
              · rw [h, one_pow]; exact h2S
            have hrhs1 : residue Ov (completionIntHom p v k) ≠ 0 := by
              rw [ne_eq, residue_eq_zero_iff, mem_maximalIdeal, mem_nonunits_iff,
                adicCompletionIntegers.isUnit_iff_valued_eq_one, not_not]
              exact hk_v1
            exact hrhs1 (hres_eq.symm.trans hlhs0)
          · exact Or.inr ⟨m, congrArg Subtype.val hm⟩
        · left; rw [dvr_valuation_eq_valued p]; exact hdm1
      exact localPoly_ramified_char2 lq hF2 hL2 h2_unif hd_case E_p
    · exact localPoly_ramified_odd_helper p v he2 hq2 hcard_v (fun _ => rfl) lq hd₀_val_cases hnot_sq E_p
  rw [hfib, Finset.prod_singleton, baseChange_eq_map_completionHom p v E, htw_eq]
  have htw_scale : (twist (d : Qp) E_p).localPolynomial Zp = (twist lq.d E_p).localPolynomial Zp := by
    rw [hd₀_eq]
    exact (localPolynomial_twist_scale_sq Zp (adicCompletion_two_ne_zero p) hc0
      (adicCompletion_intCast_ne_zero p (ne_of_lt hd)) E_p).symm
  unfold WeierstrassCurve.localEulerFactor WeierstrassCurve.localPowerSeries
  rw [hcard_v, htw_scale, ← map_mul]
  congr 1
  exact localPowerSeries_mul_of_localPoly
    (localPolynomial_constantCoeff_eq_one _) (localPolynomial_constantCoeff_eq_one _)
    (localPolynomial_constantCoeff_eq_one _) hpoly_ram
theorem artin_quad_LFunction
    (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (K : Type) [Field K] [NumberField K] (d : ℤ)
    (hK : Module.finrank ℚ K = 2) (hd : d < 0) (hr_ex : ∃ r : K, r ^ 2 = (d : K)) :
    (E.baseChange K).LFunction = E.LFunction * (twist (d : ℚ) E).LFunction := by
  classical
  obtain ⟨r, hr⟩ := hr_ex
  have hlocal : ∀ p : HeightOneSpectrum (𝓞 ℚ),
      ∏ v ∈ fiberFinset hK hd hr p,
        ((E.baseChange K).baseChange (v.adicCompletion K)).localEulerFactor
          (v.adicCompletionIntegers K) =
      (E.baseChange (p.adicCompletion ℚ)).localEulerFactor (p.adicCompletionIntegers ℚ) *
        ((twist (d : ℚ) E).baseChange (p.adicCompletion ℚ)).localEulerFactor
          (p.adicCompletionIntegers ℚ) := fun p => by
    rcases fiber_trichotomy hK hd hr p with
      ⟨v₁, v₂, hne, hfib, he1, hf1, he2, hf2⟩ |
      ⟨v, hfib, he1, hf2⟩ |
      ⟨v, hfib, he2, hf1⟩
    · exact localEuler_split E K d hK hd hr p v₁ v₂ hne hfib he1 hf1 he2 hf2
    · exact localEuler_inert E K d hK hd hr p v hfib he1 hf2
    · exact localEuler_ramified E K d hK hd hr p v hfib he2 hf1
  ext n
  have : Northcott (fun p : HeightOneSpectrum (𝓞 ℚ) =>
      Nat.card (ResidueField (p.adicCompletionIntegers ℚ))) := northcott_res_card ℚ
  have : Northcott (fun v : HeightOneSpectrum (𝓞 K) =>
      Nat.card (ResidueField (v.adicCompletionIntegers K))) := northcott_res_card K
  have hcE : ∀ p : HeightOneSpectrum (𝓞 ℚ),
      ((E.baseChange (p.adicCompletion ℚ)).localPowerSeries
        (p.adicCompletionIntegers ℚ)).constantCoeff = 1 := fun p => by
    unfold WeierstrassCurve.localPowerSeries; rw [PowerSeries.constantCoeff_invOfUnit]; rfl
  have hcT : ∀ p : HeightOneSpectrum (𝓞 ℚ),
      (((twist (d : ℚ) E).baseChange (p.adicCompletion ℚ)).localPowerSeries
        (p.adicCompletionIntegers ℚ)).constantCoeff = 1 := fun p => by
    unfold WeierstrassCurve.localPowerSeries; rw [PowerSeries.constantCoeff_invOfUnit]; rfl
  have hcK : ∀ v : HeightOneSpectrum (𝓞 K),
      (((E.baseChange K).baseChange (v.adicCompletion K)).localPowerSeries
        (v.adicCompletionIntegers K)).constantCoeff = 1 := fun v => by
    unfold WeierstrassCurve.localPowerSeries; rw [PowerSeries.constantCoeff_invOfUnit]; rfl
  have hEvE : ∀ m ∈ Finset.range (n + 1),
      ∀ᶠ S : Finset (HeightOneSpectrum (𝓞 ℚ)) in Filter.atTop,
        (∏ p ∈ S, (E.baseChange (p.adicCompletion ℚ)).localEulerFactor
          (p.adicCompletionIntegers ℚ)) m = E.LFunction m := fun m _ =>
    ArithmeticFunction.tendsTo_eulerProduct_ofPowerSeries _ _ hcE m
  have hEvT : ∀ m ∈ Finset.range (n + 1),
      ∀ᶠ S : Finset (HeightOneSpectrum (𝓞 ℚ)) in Filter.atTop,
        (∏ p ∈ S, ((twist (d : ℚ) E).baseChange (p.adicCompletion ℚ)).localEulerFactor
          (p.adicCompletionIntegers ℚ)) m = (twist (d : ℚ) E).LFunction m := fun m _ =>
    ArithmeticFunction.tendsTo_eulerProduct_ofPowerSeries _ _ hcT m
  have hEvK : ∀ᶠ T : Finset (HeightOneSpectrum (𝓞 K)) in Filter.atTop,
      (∏ v ∈ T, ((E.baseChange K).baseChange (v.adicCompletion K)).localEulerFactor
        (v.adicCompletionIntegers K)) n = (E.baseChange K).LFunction n :=
    ArithmeticFunction.tendsTo_eulerProduct_ofPowerSeries _ _ hcK n
  obtain ⟨S₁, hS₁⟩ := Filter.eventually_atTop.mp ((Filter.eventually_all_finset _).mpr hEvE)
  obtain ⟨S₂, hS₂⟩ := Filter.eventually_atTop.mp ((Filter.eventually_all_finset _).mpr hEvT)
  obtain ⟨T₀, hT₀⟩ := Filter.eventually_atTop.mp hEvK
  let S : Finset (HeightOneSpectrum (𝓞 ℚ)) := S₁ ∪ S₂ ∪ T₀.image (primeBelow hK hd hr)
  let T : Finset (HeightOneSpectrum (𝓞 K)) := S.biUnion (fiberFinset hK hd hr)
  have hS1_sub : S₁ ⊆ S := Finset.subset_union_left.trans Finset.subset_union_left
  have hS2_sub : S₂ ⊆ S := Finset.subset_union_right.trans Finset.subset_union_left
  have hT0_sub : T₀ ⊆ T := fun v hv => by
    refine Finset.mem_biUnion.mpr ⟨primeBelow hK hd hr v, ?_, (mem_fiberFinset_iff hK hd hr _ v).mpr rfl⟩
    exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hv)
  have hdisj : Set.PairwiseDisjoint (S : Set (HeightOneSpectrum (𝓞 ℚ))) (fiberFinset hK hd hr) := by
    intro p₁ _ p₂ _ hne
    change Disjoint (fiberFinset hK hd hr p₁) (fiberFinset hK hd hr p₂)
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    exact hne (((mem_fiberFinset_iff hK hd hr p₁ v).mp hv₁).symm.trans
      ((mem_fiberFinset_iff hK hd hr p₂ v).mp hv₂))
  rw [← hT₀ T hT0_sub]
  have hprod_eq :
      ∏ v ∈ T, ((E.baseChange K).baseChange (v.adicCompletion K)).localEulerFactor
          (v.adicCompletionIntegers K) =
      (∏ p ∈ S, (E.baseChange (p.adicCompletion ℚ)).localEulerFactor (p.adicCompletionIntegers ℚ)) *
      (∏ p ∈ S, ((twist (d : ℚ) E).baseChange (p.adicCompletion ℚ)).localEulerFactor
        (p.adicCompletionIntegers ℚ)) := by
    rw [Finset.prod_biUnion hdisj, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun p _ => hlocal p
  rw [hprod_eq, ArithmeticFunction.mul_apply, ArithmeticFunction.mul_apply]
  refine Finset.sum_congr rfl fun x hx => ?_
  have ⟨hxmul, hn0⟩ := Nat.mem_divisorsAntidiagonal.mp hx
  have hx1_le : x.1 ≤ n := by
    have hx2_pos : 0 < x.2 := Nat.pos_of_ne_zero fun h0 => hn0 (by rw [← hxmul, h0, mul_zero])
    exact hxmul ▸ Nat.le_mul_of_pos_right x.1 hx2_pos
  have hx2_le : x.2 ≤ n := by
    have hx1_pos : 0 < x.1 := Nat.pos_of_ne_zero fun h0 => hn0 (by rw [← hxmul, h0, zero_mul])
    exact hxmul ▸ Nat.le_mul_of_pos_left x.2 hx1_pos
  rw [hS₁ S hS1_sub x.1 (Finset.mem_range.mpr (Nat.lt_succ_of_le hx1_le)),
      hS₂ S hS2_sub x.2 (Finset.mem_range.mpr (Nat.lt_succ_of_le hx2_le))]
theorem artin_quad_convolution
    (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (K : Type) [Field K] [NumberField K] [instA : Algebra ℚ K] (d : ℤ)
    (hK : Module.finrank ℚ K = 2) (hd : d < 0) (hr : ∃ r : K, r ^ 2 = (d : K)) :
    (fun n : ℕ => ((E.baseChange K).LFunction n : ℂ)) =
      LSeries.convolution (fun n : ℕ => (E.LFunction n : ℂ))
        (fun n : ℕ => ((⟨0, d * E.b₂ / 4, 0, d ^ 2 * E.b₄ / 2, d ^ 3 * E.b₆ / 4⟩ :
          WeierstrassCurve ℚ).LFunction n : ℂ)) := by
  have hA : instA = DivisionRing.toRatAlgebra := by
    apply Algebra.algebra_ext
    intro q
    exact RingHom.congr_fun (Subsingleton.elim _ _) q
  subst hA
  have hL := artin_quad_LFunction E K d hK hd hr
  ext n
  rw [LSeries.convolution_def, hL, ArithmeticFunction.mul_apply]
  change ((∑ p ∈ n.divisorsAntidiagonal, E.LFunction p.1 * (twist (d : ℚ) E).LFunction p.2 : ℤ) : ℂ) = _
  push_cast
  rfl
end MainTheorem
end OMA_ArtinQuad_C

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/HasseWeil.exists_hasAnalyticContinuation_rat.R1.H1.lean (via LTS Wiki)
namespace OMA_HWSummable
lemma LSeriesSummable_of_isElliptic (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (s : ℂ) (hs : (3 / 2 : ℝ) < s.re) :
    LSeriesSummable (fun n : ℕ => (W.LFunction n : ℂ)) s := by
  have hz : LSeriesSummable (fun _ => (1 : ℂ)) (((s.re - 1 / 2 : ℝ) : ℂ)) :=
    LSeriesSummable_of_bounded_of_one_lt_re (m := 1) (fun _ _ => by simp) (by simp; linarith)
  have hconv := hz.convolution hz
  refine Summable.of_norm_bounded hconv.norm fun n => ?_
  rw [LSeries.norm_term_eq, LSeries.norm_term_eq]; split_ifs with hn
  · rfl
  · have hbn : ‖(W.LFunction n : ℂ)‖ ≤ ((Nat.divisors n).card : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) := by
      simpa [Real.sqrt_eq_rpow] using OMA_ExactHasse.lfunction_le_divisors_sqrt W.toAffine n hn
    have hc : LSeries.convolution (fun _ => (1 : ℂ)) (fun _ => (1 : ℂ)) n = ((Nat.divisors n).card : ℂ) := by
      simp [LSeries.convolution_def, Nat.sum_divisorsAntidiagonal (f := fun _ _ => (1 : ℂ))]
    rw [hc, Complex.norm_natCast, Complex.ofReal_re]
    have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc ‖(W.LFunction n : ℂ)‖ * (n : ℝ) ^ (s.re - 1 / 2)
        ≤ (((Nat.divisors n).card : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ)) * (n : ℝ) ^ (s.re - 1 / 2) :=
          mul_le_mul_of_nonneg_right hbn (by positivity)
      _ = ((Nat.divisors n).card : ℝ) * ((n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (s.re - 1 / 2)) := by ring
      _ = ((Nat.divisors n).card : ℝ) * (n : ℝ) ^ s.re := by rw [← Real.rpow_add hn0]; ring_nf
end OMA_HWSummable

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H1_R1_H1_R1.H2 := by
  intro E _ K _ _ _ d hK hd hr L V hL hV
  have htw_ell : (OMA_ArtinQuad_B.twist (d : ℚ) E).IsElliptic :=
    OMA_ArtinQuad_B.twist_isElliptic (by norm_num) (by exact_mod_cast ne_of_lt hd) E
  refine ⟨fun z => (hL.1 z).mul (hV.1 z), ?_⟩
  intro z hz
  rw [Pi.mul_apply, hL.2 z hz, hV.2 z hz]
  change LSeries (fun n : ℕ => (E.LFunction n : ℂ)) z *
    LSeries (fun n : ℕ => ((⟨0, d * E.b₂ / 4, 0, d ^ 2 * E.b₄ / 2, d ^ 3 * E.b₆ / 4⟩ : WeierstrassCurve ℚ).LFunction n : ℂ)) z =
    LSeries (fun n : ℕ => ((E.baseChange K).LFunction n : ℂ)) z
  rw [OMA_ArtinQuad_C.artin_quad_convolution E K d hK hd hr]
  exact (LSeries_convolution' (OMA_HWSummable.LSeriesSummable_of_isElliptic E z hz)
    (OMA_HWSummable.LSeriesSummable_of_isElliptic (OMA_ArtinQuad_B.twist (d : ℚ) E) z hz)).symm
