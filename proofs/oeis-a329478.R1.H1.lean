import OMAReductions.R_oeis_a329478_R1

-- Step oeis-a329478.R1.H1: hypothesis H1 of reduction oeis-a329478.R1, 8 a(p) = 27 (p/3) + 5 (p/5) mod p.
-- Credit: @MK-Henry



namespace OMA.A329478

section Core

variable {A : Type*} [CommRing A]

/-- An additive map with the Leibniz rule. -/
def IsDer (D : A →+ A) : Prop := ∀ a b, D (a * b) = a * D b + D a * b

lemma IsDer.one {D : A →+ A} (hD : IsDer D) : D 1 = 0 := by
  have h := hD 1 1
  simp only [one_mul, mul_one] at h
  linear_combination -h

lemma IsDer.natCast {D : A →+ A} (hD : IsDer D) (n : ℕ) : D (n : A) = 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ, map_add, ih, hD.one, add_zero]

lemma IsDer.intCast {D : A →+ A} (hD : IsDer D) (n : ℤ) : D (n : A) = 0 := by
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · simpa using hD.natCast m
  · rw [Int.cast_neg, map_neg, Int.cast_natCast, hD.natCast, neg_zero]

lemma IsDer.ofNat {D : A →+ A} (hD : IsDer D) (n : ℕ) [n.AtLeastTwo] :
    D (no_index (OfNat.ofNat n) : A) = 0 := by
  rw [← Nat.cast_ofNat]; exact hD.natCast n

lemma IsDer.pow {D : A →+ A} (hD : IsDer D) (a : A) (k : ℕ) : D (a ^ (k + 1)) = ((k : A) + 1) * a ^ k * D a := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, hD, ih]
    push_cast
    ring

lemma IsDer.pow' {D : A →+ A} (hD : IsDer D) (a : A) (k : ℕ) : D (a ^ k) = (k : A) * a ^ (k - 1) * D a := by
  rcases k with _ | k
  · simp [hD.one]
  · rw [hD.pow, Nat.add_sub_cancel]; push_cast; ring

/-- Inverse of a unit. -/
lemma IsDer.inv {D : A →+ A} (hD : IsDer D) (u ui : A) (h : u * ui = 1) : D ui = -ui ^ 2 * D u := by
  have h1 := hD u ui
  rw [h, hD.one] at h1
  linear_combination (-ui) * h1 - D ui * h

/-- `gs c P n = Σ_{k<n} c_k P^k`. -/
def gs (c : ℕ → ℤ) (P : A) (n : ℕ) : A := ∑ k ∈ Finset.range n, (c k : A) * P ^ k

/-- `gd c P n = Σ_{k<n} (k+1) c_{k+1} P^k`, the derivative of `gs c P (n+1)`. -/
def gd (c : ℕ → ℤ) (P : A) (n : ℕ) : A := ∑ k ∈ Finset.range n, ((k : A) + 1) * (c (k + 1) : A) * P ^ k

/-- `hs c P n = Σ_{k<n} (15k+8) c_k P^k`. -/
def hs (c : ℕ → ℤ) (P : A) (n : ℕ) : A := ∑ k ∈ Finset.range n, (15 * (k : A) + 8) * (c k : A) * P ^ k

lemma hs_eq (c : ℕ → ℤ) (P : A) (m : ℕ) : hs c P (m + 1) = 15 * P * gd c P m + 8 * gs c P (m + 1) := by
  induction m with
  | zero => simp [hs, gs, gd]
  | succ m ih =>
    have h1 : hs c P (m + 2) = hs c P (m + 1) + (15 * ((m + 1 : ℕ) : A) + 8) * (c (m + 1) : A) * P ^ (m + 1) :=
      Finset.sum_range_succ _ _
    have h2 : gd c P (m + 1) = gd c P m + ((m : A) + 1) * (c (m + 1) : A) * P ^ m := Finset.sum_range_succ _ _
    have h3 : gs c P (m + 2) = gs c P (m + 1) + (c (m + 1) : A) * P ^ (m + 1) := Finset.sum_range_succ _ _
    rw [h1, h2, h3, ih, pow_succ]
    push_cast
    ring

/-- The recurrence of `c_k = (-1)^k t(k)` gives `D(P) g' + (4 + 20P) g = (m+1) P^m (-c_{m+1} + 20 c_m P)`. -/
lemma key_poly (c : ℕ → ℤ) (hc0 : c 0 = 1) (hc1 : c 1 = -4)
    (hrec : ∀ k : ℕ, ((k : ℤ) + 2) * c (k + 2) + (8 * ((k : ℤ) + 2) - 4) * c (k + 1) + 20 * ((k : ℤ) + 1) * c k = 0)
    (P : A) (m : ℕ) :
    (1 + 8 * P + 20 * P ^ 2) * gd c P m + (4 + 20 * P) * gs c P (m + 1)
      = ((m : A) + 1) * P ^ m * (-(c (m + 1) : A) + 20 * (c m : A) * P) := by
  induction m with
  | zero =>
    simp only [gd, gs, Finset.range_zero, Finset.sum_empty, Finset.range_one, Finset.sum_singleton, hc0, hc1,
      pow_zero, zero_add]
    push_cast
    ring
  | succ m ih =>
    have h2 : gd c P (m + 1) = gd c P m + ((m : A) + 1) * (c (m + 1) : A) * P ^ m := Finset.sum_range_succ _ _
    have h3 : gs c P (m + 2) = gs c P (m + 1) + (c (m + 1) : A) * P ^ (m + 1) := Finset.sum_range_succ _ _
    have hr := congrArg (Int.cast : ℤ → A) (hrec m)
    push_cast at hr
    rw [h2, h3]
    push_cast
    linear_combination ih + P ^ (m + 1) * hr

lemma der_gs {D : A →+ A} (hD : IsDer D) (c : ℕ → ℤ) (P : A) (m : ℕ) :
    D (gs c P (m + 1)) = gd c P m * D P := by
  induction m with
  | zero => simp [gs, gd, hD.intCast]
  | succ m ih =>
    have h2 : gd c P (m + 1) = gd c P m + ((m : A) + 1) * (c (m + 1) : A) * P ^ m := Finset.sum_range_succ _ _
    have h3 : gs c P (m + 2) = gs c P (m + 1) + (c (m + 1) : A) * P ^ (m + 1) := Finset.sum_range_succ _ _
    rw [h3, map_add, ih, h2, hD, hD.pow, hD.intCast]
    ring

/-- The core identity: with `θx R + θy S + 4(4+20P)T = 32` and `60P - (R θx P + S θy P) = 4 D(P) T`,
the difference `4 hs - 4(m+1) P^m e_m T` is a sum of two total derivatives. -/
theorem core_exact {θx θy : A →+ A} (hx : IsDer θx) (hy : IsDer θy) (P R S T : A)
    (C1 : θx R + θy S + 4 * (4 + 20 * P) * T = 32)
    (C2 : 60 * P - (R * θx P + S * θy P) = 4 * (1 + 8 * P + 20 * P ^ 2) * T)
    (c : ℕ → ℤ) (hc0 : c 0 = 1) (hc1 : c 1 = -4)
    (hrec : ∀ k : ℕ, ((k : ℤ) + 2) * c (k + 2) + (8 * ((k : ℤ) + 2) - 4) * c (k + 1) + 20 * ((k : ℤ) + 1) * c k = 0)
    (m : ℕ) :
    4 * hs c P (m + 1) - 4 * (((m : A) + 1) * P ^ m * (-(c (m + 1) : A) + 20 * (c m : A) * P)) * T
      = θx (R * gs c P (m + 1)) + θy (S * gs c P (m + 1)) := by
  rw [hs_eq, ← key_poly c hc0 hc1 hrec P m, hx, hy, der_gs hx, der_gs hy]
  linear_combination (-(gs c P (m + 1))) * C1 + gd c P m * C2

theorem core_ct {K : Type*} [AddCommGroup K] {θx θy : A →+ A} (hx : IsDer θx) (hy : IsDer θy) (CT : A →+ K)
    (hcx : ∀ f, CT (θx f) = 0) (hcy : ∀ f, CT (θy f) = 0) (P R S T : A)
    (C1 : θx R + θy S + 4 * (4 + 20 * P) * T = 32)
    (C2 : 60 * P - (R * θx P + S * θy P) = 4 * (1 + 8 * P + 20 * P ^ 2) * T)
    (c : ℕ → ℤ) (hc0 : c 0 = 1) (hc1 : c 1 = -4)
    (hrec : ∀ k : ℕ, ((k : ℤ) + 2) * c (k + 2) + (8 * ((k : ℤ) + 2) - 4) * c (k + 1) + 20 * ((k : ℤ) + 1) * c k = 0)
    (m : ℕ) :
    CT (4 * hs c P (m + 1)) = CT (4 * (((m : A) + 1) * P ^ m * (-(c (m + 1) : A) + 20 * (c m : A) * P)) * T) := by
  have h := core_exact hx hy P R S T C1 C2 c hc0 hc1 hrec m
  have h2 := congrArg CT h
  rw [map_sub, map_add, hcx, hcy, add_zero, sub_eq_zero] at h2
  exact h2

end Core

section Hahn

open HahnSeries

variable {Γ : Type*} [AddCommMonoid Γ] [PartialOrder Γ] [IsOrderedCancelAddMonoid Γ]
variable {R : Type*} [CommRing R]

/-- Coefficientwise transform `f ↦ Σ ψ_g (f_g) X^g`. -/
def tmap (ψ : Γ → R →+ R) (f : HahnSeries Γ R) : HahnSeries Γ R where
  coeff g := ψ g (f.coeff g)
  isPWO_support' := f.isPWO_support.mono (by
    intro g hg
    simp only [Function.mem_support] at hg ⊢
    intro h
    exact hg (by rw [h, map_zero]))

@[simp] lemma tmap_coeff (ψ : Γ → R →+ R) (f : HahnSeries Γ R) (g : Γ) :
    (tmap ψ f).coeff g = ψ g (f.coeff g) := rfl

lemma tmap_support (ψ : Γ → R →+ R) (f : HahnSeries Γ R) : (tmap ψ f).support ⊆ f.support := by
  intro g hg
  simp only [HahnSeries.mem_support, tmap_coeff] at hg ⊢
  intro h
  exact hg (by rw [h, map_zero])

/-- `tmap` as an additive map. -/
def tmapH (ψ : Γ → R →+ R) : HahnSeries Γ R →+ HahnSeries Γ R where
  toFun := tmap ψ
  map_zero' := by ext; simp
  map_add' f g := by ext a; simp [HahnSeries.coeff_add]

@[simp] lemma tmapH_coeff (ψ : Γ → R →+ R) (f : HahnSeries Γ R) (g : Γ) :
    (tmapH ψ f).coeff g = ψ g (f.coeff g) := rfl

lemma tmapH_mul (ψ : Γ → R →+ R) (hψ : ∀ a b r s, ψ (a + b) (r * s) = r * ψ b s + ψ a r * s)
    (f g : HahnSeries Γ R) : tmapH ψ (f * g) = f * tmapH ψ g + tmapH ψ f * g := by
  ext a
  have sf : (tmapH ψ f).support ⊆ f.support := tmap_support ψ f
  have sg : (tmapH ψ g).support ⊆ g.support := tmap_support ψ g
  rw [HahnSeries.coeff_add, tmapH_coeff, HahnSeries.coeff_mul,
    HahnSeries.coeff_mul_right' g.isPWO_support sg,
    HahnSeries.coeff_mul_left' f.isPWO_support sf, map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun ij hij => ?_)
  have h3 : ij.1 + ij.2 = a := by
    first
    | exact (Finset.mem_addAntidiagonal.1 hij).2.2
    | exact (Finset.mem_antidiagonal.1 hij).2.2
  rw [← h3, hψ]
  rfl

/-- Grading derivation: coefficient at `g` times `φ g`. -/
def gder (φ : Γ →+ ℤ) : HahnSeries Γ R →+ HahnSeries Γ R := tmapH (fun g => (φ g) • AddMonoidHom.id R)

lemma gder_coeff (φ : Γ →+ ℤ) (f : HahnSeries Γ R) (g : Γ) :
    (gder φ f).coeff g = (φ g) • f.coeff g := rfl

lemma gder_mul (φ : Γ →+ ℤ) (f g : HahnSeries Γ R) : gder φ (f * g) = f * gder φ g + gder φ f * g :=
  tmapH_mul _ (fun a b r s => by
    show (φ (a + b)) • (r * s) = r * ((φ b) • s) + ((φ a) • r) * s
    rw [map_add, add_smul, mul_smul_comm, smul_mul_assoc, add_comm]) f g

/-- Coefficientwise derivation. -/
def cder (δ : R →+ R) : HahnSeries Γ R →+ HahnSeries Γ R := tmapH (fun _ => δ)

lemma cder_coeff (δ : R →+ R) (f : HahnSeries Γ R) (g : Γ) : (cder δ f).coeff g = δ (f.coeff g) := rfl

lemma cder_mul (δ : R →+ R) (hδ : ∀ r s, δ (r * s) = r * δ s + δ r * s) (f g : HahnSeries Γ R) :
    cder δ (f * g) = f * cder δ g + cder δ f * g :=
  tmapH_mul _ (fun _ _ r s => hδ r s) f g

lemma cder_single (δ : R →+ R) (g : Γ) (r : R) :
    cder δ (HahnSeries.single g r) = HahnSeries.single g (δ r) := by
  ext a
  rw [cder_coeff, HahnSeries.coeff_single, HahnSeries.coeff_single]
  split_ifs <;> simp

lemma gder_single (φ : Γ →+ ℤ) (g : Γ) (r : R) :
    gder φ (HahnSeries.single g r) = HahnSeries.single g ((φ g) • r) := by
  ext a
  rw [gder_coeff, HahnSeries.coeff_single, HahnSeries.coeff_single]
  split_ifs with h
  · rw [h]
  · simp

end Hahn

section CTP

open Polynomial

variable {A K : Type*} [CommRing A] [CommRing K]

lemma ct_poly (CT : A →+ K) (x xi y yi : A)
    (hm : ∀ a b c d : ℕ, CT (x ^ a * xi ^ b * (y ^ c * yi ^ d)) = if a = b ∧ c = d then 1 else 0)
    (F G : Polynomial ℤ) (a b : ℕ) :
    CT (aeval x F * xi ^ a * (aeval y G * yi ^ b)) = ((F.coeff a * G.coeff b : ℤ) : K) := by
  rw [aeval_eq_sum_range, aeval_eq_sum_range]
  simp_rw [Finset.sum_mul, Finset.mul_sum, map_sum]
  have e : ∀ i l : ℕ, CT (F.coeff i • x ^ i * xi ^ a * (G.coeff l • y ^ l * yi ^ b))
      = ((F.coeff i * G.coeff l : ℤ) : K) * (if i = a ∧ l = b then 1 else 0) := by
    intro i l
    rw [show F.coeff i • x ^ i * xi ^ a * (G.coeff l • y ^ l * yi ^ b)
        = (F.coeff i * G.coeff l) • (x ^ i * xi ^ a * (y ^ l * yi ^ b)) by
      rw [zsmul_eq_mul, zsmul_eq_mul, zsmul_eq_mul]; push_cast; ring, map_zsmul, hm, zsmul_eq_mul]
  simp_rw [e]
  by_cases ha : a ∈ Finset.range (F.natDegree + 1)
  · by_cases hb : b ∈ Finset.range (G.natDegree + 1)
    · rw [Finset.sum_eq_single a, Finset.sum_eq_single b]
      · simp
      · intro l _ hl; simp [hl]
      · intro hb'; exact absurd hb hb'
      · intro i _ hi; apply Finset.sum_eq_zero; intro l _; simp [hi]
      · intro ha'; exact absurd ha ha'
    · have hG : G.coeff b = 0 := by
        apply coeff_eq_zero_of_natDegree_lt
        simp only [Finset.mem_range] at hb; omega
      rw [hG, mul_zero, Int.cast_zero]
      apply Finset.sum_eq_zero; intro i _; apply Finset.sum_eq_zero; intro l hl
      have : l ≠ b := fun h => hb (h ▸ hl)
      simp [this]
  · have hF : F.coeff a = 0 := by
      apply coeff_eq_zero_of_natDegree_lt
      simp only [Finset.mem_range] at ha; omega
    rw [hF, zero_mul, Int.cast_zero]
    apply Finset.sum_eq_zero; intro i hi; apply Finset.sum_eq_zero; intro l _
    have : i ≠ a := fun h => ha (h ▸ hi)
    simp [this]

/-- `CT(P^k) = beta(k)` with `P = (1+x)(1+y)(1+x+y)/(xy)`. -/
theorem ct_Ppow (CT : A →+ K) (x xi y yi : A)
    (hm : ∀ a b c d : ℕ, CT (x ^ a * xi ^ b * (y ^ c * yi ^ d)) = if a = b ∧ c = d then 1 else 0)
    (k : ℕ) :
    CT (((1 + x) * (1 + y) * (1 + x + y) * xi * yi) ^ k)
      = ((∑ j ∈ Finset.range (k + 1), ((k.choose j) ^ 2 * (k + j).choose j : ℕ) : ℤ) : K) := by
  have e1 : ((1 + x) * (1 + y) * (1 + x + y) * xi * yi) ^ k
      = ∑ j ∈ Finset.range (k + 1), (k.choose j : A) *
          (aeval x ((X + 1) ^ (k + j) : ℤ[X]) * xi ^ k * (aeval y (X ^ (k - j) * (X + 1) ^ k : ℤ[X]) * yi ^ k)) := by
    have h3 : (1 + x + y) ^ k = ∑ j ∈ Finset.range (k + 1), (1 + x) ^ j * y ^ (k - j) * (k.choose j : A) :=
      add_pow (1 + x) y k
    rw [mul_pow, mul_pow, mul_pow, mul_pow, h3, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    simp only [map_pow, map_add, aeval_X, map_one, map_mul]
    ring
  rw [e1, map_sum]
  have e2 : ∀ j ∈ Finset.range (k + 1), CT ((k.choose j : A) *
          (aeval x ((X + 1) ^ (k + j) : ℤ[X]) * xi ^ k * (aeval y (X ^ (k - j) * (X + 1) ^ k : ℤ[X]) * yi ^ k)))
      = (((k.choose j) ^ 2 * (k + j).choose j : ℕ) : ℤ) := by
    intro j hj
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [← nsmul_eq_mul, map_nsmul, ct_poly CT x xi y yi hm, coeff_X_add_one_pow, coeff_X_pow_mul',
      if_pos (Nat.sub_le k j), coeff_X_add_one_pow, Nat.sub_sub_self hjk, nsmul_eq_mul]
    rw [show (k + j).choose k = (k + j).choose j from Nat.choose_symm_add]
    push_cast
    ring
  rw [Finset.sum_congr rfl e2]
  push_cast
  rfl

end CTP

section TRec

open Polynomial

/-- `t(k)` as in the statement. -/
noncomputable def tt (k : ℕ) : ℤ := ((X ^ 2 + 4 * X - 1 : ℤ[X]) ^ k).coeff k

lemma tt_zero : tt 0 = 1 := by simp [tt]

lemma tt_one : tt 1 = 4 := by
  simp only [tt, pow_one]
  rw [coeff_sub, coeff_add, coeff_X_pow, coeff_one]
  rw [show (4 : ℤ[X]) * X = C 4 * X by simp, coeff_C_mul_X]
  norm_num

lemma tt_rec (k : ℕ) :
    ((k : ℤ) + 2) * tt (k + 2) - (8 * ((k : ℤ) + 2) - 4) * tt (k + 1) + 20 * ((k : ℤ) + 1) * tt k = 0 := by
  set F : ℤ[X] := X ^ 2 + 4 * X - 1 with hF
  set G : ℤ[X] := F ^ (k + 1) * (X ^ 2 + 1) with hG
  have hd : derivative G = (((k + 1 : ℕ) : ℤ[X]) * F ^ k * (2 * X + 4)) * (X ^ 2 + 1) + F ^ (k + 1) * (2 * X) := by
    rw [hG, derivative_mul, derivative_pow, hF]
    simp only [derivative_sub, derivative_add, derivative_X_pow, derivative_mul, derivative_X,
      derivative_one, derivative_ofNat, Nat.add_sub_cancel]
    simp only [map_add, map_one, map_natCast, map_ofNat]
    push_cast
    ring
  have key : X * derivative G - (((k + 2 : ℕ) : ℤ[X])) * G
      = ((k + 2 : ℕ) : ℤ[X]) * F ^ (k + 2) - (C (8 * ((k : ℤ) + 2) - 4)) * (X * F ^ (k + 1))
        + C (20 * ((k : ℤ) + 1)) * (X ^ 2 * F ^ k) := by
    rw [hd, hG]
    simp only [map_sub, map_mul, map_add, map_ofNat, map_natCast, C_1]
    push_cast
    rw [hF]
    ring
  have hc := congrArg (fun p : ℤ[X] => p.coeff (k + 2)) key
  have c1 : (X * derivative G).coeff (k + 2) = G.coeff (k + 2) * (((k + 1 : ℕ) : ℤ) + 1) := by
    rw [show k + 2 = (k + 1) + 1 from rfl, coeff_X_mul, coeff_derivative]
  have c2 : (((k + 2 : ℕ) : ℤ[X]) * G).coeff (k + 2) = ((k + 2 : ℕ) : ℤ) * G.coeff (k + 2) :=
    coeff_natCast_mul
  have c3 : (((k + 2 : ℕ) : ℤ[X]) * F ^ (k + 2)).coeff (k + 2) = ((k + 2 : ℕ) : ℤ) * tt (k + 2) := by
    rw [coeff_natCast_mul, tt, ← hF]
  have c4 : (C (8 * ((k : ℤ) + 2) - 4) * (X * F ^ (k + 1))).coeff (k + 2) = (8 * ((k : ℤ) + 2) - 4) * tt (k + 1) := by
    rw [coeff_C_mul, show k + 2 = (k + 1) + 1 from rfl, coeff_X_mul, tt, ← hF]
  have c5 : (C (20 * ((k : ℤ) + 1)) * (X ^ 2 * F ^ k)).coeff (k + 2) = (20 * ((k : ℤ) + 1)) * tt k := by
    rw [coeff_C_mul, coeff_X_pow_mul', if_pos (by omega), show k + 2 - 2 = k by omega, tt, ← hF]
  simp only [coeff_sub, coeff_add] at hc
  rw [c1, c2, c3, c4, c5] at hc
  push_cast at hc
  linear_combination -hc

/-- `c(k) = (-1)^k t(k)`. -/
noncomputable def cc (k : ℕ) : ℤ := (-1) ^ k * tt k

lemma cc_zero : cc 0 = 1 := by simp [cc, tt_zero]
lemma cc_one : cc 1 = -4 := by simp [cc, tt_one]

lemma cc_rec (k : ℕ) :
    ((k : ℤ) + 2) * cc (k + 2) + (8 * ((k : ℤ) + 2) - 4) * cc (k + 1) + 20 * ((k : ℤ) + 1) * cc k = 0 := by
  have h := tt_rec k
  simp only [cc, pow_succ]
  linear_combination ((-1 : ℤ) ^ k) * h

end TRec

section Ring

open HahnSeries

variable (Γ : Type*) [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ] (K : Type*) [CommRing K]

/-- The ring of expansions: Laurent series in `y` (direction given by `Γ`) over Laurent series in `x`. -/
abbrev Ex := HahnSeries Γ (HahnSeries ℤ K)

noncomputable def xx : Ex Γ K := HahnSeries.C (HahnSeries.single (1 : ℤ) (1 : K))
noncomputable def xxi : Ex Γ K := HahnSeries.C (HahnSeries.single (-1 : ℤ) (1 : K))
noncomputable def yy (g1 : Γ) : Ex Γ K := HahnSeries.single g1 1
noncomputable def yyi (g1 : Γ) : Ex Γ K := HahnSeries.single (-g1) 1

noncomputable def thx : Ex Γ K →+ Ex Γ K := cder (gder (AddMonoidHom.id ℤ))
noncomputable def thy (φ : Γ →+ ℤ) : Ex Γ K →+ Ex Γ K := gder φ

/-- Constant term. -/
noncomputable def CT : Ex Γ K →+ K where
  toFun f := (f.coeff 0).coeff 0
  map_zero' := by simp
  map_add' f g := by simp [HahnSeries.coeff_add]

variable {Γ K}

lemma isDer_thx : IsDer (thx Γ K) := fun a b => cder_mul _ (fun r s => gder_mul _ r s) a b

lemma isDer_thy (φ : Γ →+ ℤ) : IsDer (thy Γ K φ) := fun a b => gder_mul φ a b

lemma C_eq_single' (c : HahnSeries ℤ K) : (HahnSeries.C c : Ex Γ K) = HahnSeries.single 0 c := rfl

lemma xx_mul_xxi : xx Γ K * xxi Γ K = 1 := by
  rw [xx, xxi, ← map_mul, single_mul_single, add_neg_cancel, one_mul, ← HahnSeries.C_one]
  rfl

lemma yy_mul_yyi (g1 : Γ) : yy Γ K g1 * yyi Γ K g1 = 1 := by
  rw [yy, yyi, single_mul_single, add_neg_cancel, one_mul]
  rfl

lemma thx_xx : thx Γ K (xx Γ K) = xx Γ K := by
  rw [thx, xx, C_eq_single', cder_single, gder_single]
  simp

lemma thx_yy (g1 : Γ) : thx Γ K (yy Γ K g1) = 0 := by
  rw [thx, yy, cder_single, show (1 : HahnSeries ℤ K) = HahnSeries.single 0 1 from rfl, gder_single]
  simp

lemma thy_xx (φ : Γ →+ ℤ) : thy Γ K φ (xx Γ K) = 0 := by
  rw [thy, xx, C_eq_single', gder_single]
  simp

lemma thy_yy (φ : Γ →+ ℤ) (g1 : Γ) (h1 : φ g1 = 1) : thy Γ K φ (yy Γ K g1) = yy Γ K g1 := by
  rw [thy, yy, gder_single, h1, one_smul]

lemma CT_thx (f : Ex Γ K) : CT Γ K (thx Γ K f) = 0 := by
  show ((thx Γ K f).coeff 0).coeff 0 = 0
  rw [thx, cder_coeff, gder_coeff]
  simp

lemma CT_thy (φ : Γ →+ ℤ) (f : Ex Γ K) : CT Γ K (thy Γ K φ f) = 0 := by
  show ((thy Γ K φ f).coeff 0).coeff 0 = 0
  rw [thy, gder_coeff]
  simp

lemma CT_mono (φ : Γ →+ ℤ) (g1 : Γ) (h1 : φ g1 = 1) (a b c d : ℕ) :
    CT Γ K (xx Γ K ^ a * xxi Γ K ^ b * (yy Γ K g1 ^ c * yyi Γ K g1 ^ d))
      = if a = b ∧ c = d then 1 else 0 := by
  have e : xx Γ K ^ a * xxi Γ K ^ b * (yy Γ K g1 ^ c * yyi Γ K g1 ^ d)
      = HahnSeries.single (c • g1 + d • (-g1)) (HahnSeries.single (a • (1 : ℤ) + b • (-1 : ℤ)) (1 : K)) := by
    have h1 : xx Γ K ^ a = HahnSeries.C (HahnSeries.single (a • (1 : ℤ)) (1 : K)) := by
      rw [xx, ← map_pow HahnSeries.C, single_pow, one_pow]
    have h2 : xxi Γ K ^ b = HahnSeries.C (HahnSeries.single (b • (-1 : ℤ)) (1 : K)) := by
      rw [xxi, ← map_pow HahnSeries.C, single_pow, one_pow]
    have h3 : yy Γ K g1 ^ c * yyi Γ K g1 ^ d = HahnSeries.single (c • g1 + d • (-g1)) (1 : HahnSeries ℤ K) := by
      rw [yy, yyi, single_pow, single_pow, single_mul_single, one_pow, one_pow, one_mul]
    rw [h1, h2, h3, ← map_mul HahnSeries.C, single_mul_single, one_mul, C_eq_single', single_mul_single,
      zero_add, mul_one]
  rw [e]
  show ((HahnSeries.single (c • g1 + d • (-g1)) (HahnSeries.single (a • (1 : ℤ) + b • (-1 : ℤ)) (1 : K))).coeff 0).coeff 0 = _
  rw [HahnSeries.coeff_single]
  have hcd : (0 : Γ) = c • g1 + d • (-g1) ↔ c = d := by
    constructor
    · intro h
      have := congrArg φ h
      rw [map_zero, map_add, map_nsmul, map_nsmul, map_neg, h1, smul_neg, nsmul_eq_mul, nsmul_eq_mul] at this
      push_cast at this
      omega
    · intro h; rw [h, smul_neg, add_neg_cancel]
  by_cases hc : c = d
  · rw [if_pos (hcd.2 hc), HahnSeries.coeff_single]
    by_cases ha : a = b
    · rw [if_pos (by rw [ha]; simp), if_pos ⟨ha, hc⟩]
    · rw [if_neg (by simp; omega), if_neg (fun h => ha h.1)]
  · rw [if_neg (fun h => hc (hcd.1 h)), if_neg (fun h => hc h.2)]
    simp

end Ring

section Poly

variable {R : Type*} [CommRing R] (x y : R)

def NN : R := x^2*y + x^2 + x*y^2 + 3*x*y + 2*x + y^2 + 2*y + 1
def Frho : R := 32*x^4*y^2 + 64*x^4*y + 32*x^4 + 64*x^3*y^3 + 264*x^3*y^2 + 328*x^3*y + 128*x^3 + 32*x^2*y^4 + 261*x^2*y^3 + 630*x^2*y^2 + 592*x^2*y + 192*x^2 + 61*x*y^4 + 322*x*y^3 + 589*x*y^2 + 456*x*y + 128*x + 32*y^4 + 128*y^3 + 192*y^2 + 128*y + 32
def Fsig : R := 8*x^2*y + 8*x^2 + 13*x*y^2 + 30*x*y + 16*x + 5*y^3 + 18*y^2 + 21*y + 8
def num : R := 32*x^6*y^3 + 96*x^6*y^2 + 96*x^6*y + 32*x^6 + 66*x^5*y^4 + 452*x^5*y^3 + 898*x^5*y^2 + 704*x^5*y + 192*x^5 + 6*x^4*y^5 + 529*x^4*y^4 + 2099*x^4*y^3 + 3114*x^4*y^2 + 2018*x^4*y + 480*x^4 - 58*x^3*y^6 + 71*x^3*y^5 + 1538*x^3*y^4 + 4310*x^3*y^3 + 5213*x^3*y^2 + 2952*x^3*y + 640*x^3 - 30*x^2*y^7 - 117*x^2*y^6 + 154*x^2*y^5 + 1779*x^2*y^4 + 4166*x^2*y^3 + 4496*x^2*y^2 + 2348*x^2*y + 480*x^2 - 15*x*y^7 - 117*x*y^6 - 118*x*y^5 + 590*x*y^4 + 1725*x*y^3 + 1895*x*y^2 + 968*x*y + 192*x - 30*y^7 - 148*y^6 - 258*y^5 - 120*y^4 + 190*y^3 + 300*y^2 + 162*y + 32
def r4 : R := -2560*x^8*y^4 - 10240*x^8*y^3 - 15360*x^8*y^2 - 10240*x^8*y - 2560*x^8 - 10400*x^7*y^5 - 56384*x^7*y^4 - 128160*x^7*y^3 - 149248*x^7*y^2 - 87552*x^7*y - 20480*x^7 - 15040*x^6*y^6 - 108848*x^6*y^5 - 343616*x^6*y^4 - 604048*x^6*y^3 - 608672*x^6*y^2 - 326112*x^6*y - 71680*x^6 - 8320*x^5*y^7 - 85104*x^5*y^6 - 375389*x^5*y^5 - 955908*x^5*y^4 - 1490100*x^5*y^3 - 1380928*x^5*y^2 - 691520*x^5*y - 143360*x^5 - 320*x^4*y^8 - 15675*x^4*y^7 - 131418*x^4*y^6 - 561714*x^4*y^5 - 1423202*x^4*y^4 - 2166116*x^4*y^3 - 1922752*x^4*y^2 - 913440*x^4*y - 179200*x^4 + 800*x^3*y^9 + 9050*x^3*y^8 + 36220*x^3*y^7 + 19286*x^3*y^6 - 322039*x^3*y^5 - 1179436*x^3*y^4 - 1931169*x^3*y^3 - 1691648*x^3*y^2 - 769920*x^3*y - 143360*x^3 + 2325*x^2*y^9 + 25390*x^2*y^8 + 111660*x^2*y^7 + 219148*x^2*y^6 + 68205*x^2*y^5 - 515170*x^2*y^4 - 1041750*x^2*y^3 - 921760*x^2*y^2 - 404512*x^2*y - 71680*x^2 + 2325*x*y^9 + 23700*x*y^8 + 97065*x*y^7 + 192448*x*y^6 + 152535*x*y^5 - 92820*x*y^4 - 313045*x*y^3 - 285120*x*y^2 - 121152*x*y - 20480*x + 800*y^9 + 7680*y^8 + 28800*y^7 + 53760*y^6 + 47040*y^5 - 40320*y^3 - 38400*y^2 - 15840*y - 2560
def s4 : R := 1440*x^7*y^5 + 9952*x^7*y^4 + 26336*x^7*y^3 + 33696*x^7*y^2 + 20992*x^7*y + 5120*x^7 + 6720*x^6*y^6 + 52960*x^6*y^5 + 180768*x^6*y^4 + 328032*x^6*y^3 + 327840*x^6*y^2 + 170176*x^6*y + 35840*x^6 + 11520*x^5*y^7 + 106779*x^5*y^6 + 456255*x^5*y^5 + 1101184*x^5*y^4 + 1568268*x^5*y^3 + 1300720*x^5*y^2 + 580160*x^5*y + 107520*x^5 + 8640*x^4*y^8 + 98886*x^4*y^7 + 538182*x^4*y^6 + 1701718*x^4*y^5 + 3281042*x^4*y^4 + 3891516*x^4*y^3 + 2767936*x^4*y^2 + 1082880*x^4*y + 179200*x^4 + 2400*x^3*y^9 + 39515*x^3*y^8 + 300504*x^3*y^7 + 1292816*x^3*y^6 + 3355043*x^3*y^5 + 5432047*x^3*y^4 + 5528319*x^3*y^3 + 3441408*x^3*y^2 + 1198720*x^3*y + 179200*x^3 + 4400*x^2*y^9 + 69270*x^2*y^8 + 463404*x^2*y^7 + 1683252*x^2*y^6 + 3688960*x^2*y^5 + 5120870*x^2*y^4 + 4549300*x^2*y^3 + 2513824*x^2*y^2 + 788672*x^2*y + 107520*x^2 + 5125*x*y^9 + 70030*x*y^8 + 383531*x*y^7 + 1153396*x*y^6 + 2142155*x*y^5 + 2577070*x*y^4 + 2022245*x*y^3 + 1002736*x*y^2 + 286016*x*y + 35840*x + 3200*y^9 + 30720*y^8 + 130560*y^7 + 322560*y^6 + 510720*y^5 + 537600*y^4 + 376320*y^3 + 168960*y^2 + 44160*y + 5120
def dxr4 : R := -20480*x^8*y^4 - 81920*x^8*y^3 - 122880*x^8*y^2 - 81920*x^8*y - 20480*x^8 - 72800*x^7*y^5 - 394688*x^7*y^4 - 897120*x^7*y^3 - 1044736*x^7*y^2 - 612864*x^7*y - 143360*x^7 - 90240*x^6*y^6 - 653088*x^6*y^5 - 2061696*x^6*y^4 - 3624288*x^6*y^3 - 3652032*x^6*y^2 - 1956672*x^6*y - 430080*x^6 - 41600*x^5*y^7 - 425520*x^5*y^6 - 1876945*x^5*y^5 - 4779540*x^5*y^4 - 7450500*x^5*y^3 - 6904640*x^5*y^2 - 3457600*x^5*y - 716800*x^5 - 1280*x^4*y^8 - 62700*x^4*y^7 - 525672*x^4*y^6 - 2246856*x^4*y^5 - 5692808*x^4*y^4 - 8664464*x^4*y^3 - 7691008*x^4*y^2 - 3653760*x^4*y - 716800*x^4 + 2400*x^3*y^9 + 27150*x^3*y^8 + 108660*x^3*y^7 + 57858*x^3*y^6 - 966117*x^3*y^5 - 3538308*x^3*y^4 - 5793507*x^3*y^3 - 5074944*x^3*y^2 - 2309760*x^3*y - 430080*x^3 + 4650*x^2*y^9 + 50780*x^2*y^8 + 223320*x^2*y^7 + 438296*x^2*y^6 + 136410*x^2*y^5 - 1030340*x^2*y^4 - 2083500*x^2*y^3 - 1843520*x^2*y^2 - 809024*x^2*y - 143360*x^2 + 2325*x*y^9 + 23700*x*y^8 + 97065*x*y^7 + 192448*x*y^6 + 152535*x*y^5 - 92820*x*y^4 - 313045*x*y^3 - 285120*x*y^2 - 121152*x*y - 20480*x
def dys4 : R := 7200*x^7*y^5 + 39808*x^7*y^4 + 79008*x^7*y^3 + 67392*x^7*y^2 + 20992*x^7*y + 40320*x^6*y^6 + 264800*x^6*y^5 + 723072*x^6*y^4 + 984096*x^6*y^3 + 655680*x^6*y^2 + 170176*x^6*y + 80640*x^5*y^7 + 640674*x^5*y^6 + 2281275*x^5*y^5 + 4404736*x^5*y^4 + 4704804*x^5*y^3 + 2601440*x^5*y^2 + 580160*x^5*y + 69120*x^4*y^8 + 692202*x^4*y^7 + 3229092*x^4*y^6 + 8508590*x^4*y^5 + 13124168*x^4*y^4 + 11674548*x^4*y^3 + 5535872*x^4*y^2 + 1082880*x^4*y + 21600*x^3*y^9 + 316120*x^3*y^8 + 2103528*x^3*y^7 + 7756896*x^3*y^6 + 16775215*x^3*y^5 + 21728188*x^3*y^4 + 16584957*x^3*y^3 + 6882816*x^3*y^2 + 1198720*x^3*y + 39600*x^2*y^9 + 554160*x^2*y^8 + 3243828*x^2*y^7 + 10099512*x^2*y^6 + 18444800*x^2*y^5 + 20483480*x^2*y^4 + 13647900*x^2*y^3 + 5027648*x^2*y^2 + 788672*x^2*y + 46125*x*y^9 + 560240*x*y^8 + 2684717*x*y^7 + 6920376*x*y^6 + 10710775*x*y^5 + 10308280*x*y^4 + 6066735*x*y^3 + 2005472*x*y^2 + 286016*x*y + 28800*y^9 + 245760*y^8 + 913920*y^7 + 1935360*y^6 + 2553600*y^5 + 2150400*y^4 + 1128960*y^3 + 337920*y^2 + 44160*y
def dxFrho : R := 128*x^4*y^2 + 256*x^4*y + 128*x^4 + 192*x^3*y^3 + 792*x^3*y^2 + 984*x^3*y + 384*x^3 + 64*x^2*y^4 + 522*x^2*y^3 + 1260*x^2*y^2 + 1184*x^2*y + 384*x^2 + 61*x*y^4 + 322*x*y^3 + 589*x*y^2 + 456*x*y + 128*x
def dyFrho : R := 64*x^4*y^2 + 64*x^4*y + 192*x^3*y^3 + 528*x^3*y^2 + 328*x^3*y + 128*x^2*y^4 + 783*x^2*y^3 + 1260*x^2*y^2 + 592*x^2*y + 244*x*y^4 + 966*x*y^3 + 1178*x*y^2 + 456*x*y + 128*y^4 + 384*y^3 + 384*y^2 + 128*y
def dxFsig : R := 16*x^2*y + 16*x^2 + 13*x*y^2 + 30*x*y + 16*x
def dyFsig : R := 8*x^2*y + 26*x*y^2 + 30*x*y + 15*y^3 + 36*y^2 + 21*y
def dxNN : R := 2*x^2*y + 2*x^2 + x*y^2 + 3*x*y + 2*x
def dyNN : R := x^2*y + 2*x*y^2 + 3*x*y + 2*y^2 + 2*y

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem idI1 : Frho x y * Fsig x y * (dxr4 x y - r4 x y + dys4 x y - s4 x y)
    - r4 x y * (Frho x y * dxFsig x y + dxFrho x y * Fsig x y)
    - s4 x y * (Frho x y * dyFsig x y + dyFrho x y * Fsig x y)
    + 4 * (4 * x * y + 20 * NN x y) * num x y * (Frho x y * Fsig x y)
    = 32 * x * y * (Frho x y * Fsig x y) ^ 2 := by
  unfold NN Frho Fsig r4 s4 dxr4 dys4 dxFrho dyFrho dxFsig dyFsig num
  ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem idI2 : 60 * NN x y * x * y * (Frho x y * Fsig x y) - (r4 x y * (dxNN x y - NN x y) + s4 x y * (dyNN x y - NN x y))
    = 4 * (x ^ 2 * y ^ 2 + 8 * NN x y * x * y + 20 * NN x y ^ 2) * num x y := by
  unfold NN Frho Fsig r4 s4 dxNN dyNN num
  ring

end Poly

section Der

variable {A : Type*} [CommRing A]

set_option maxHeartbeats 0 in
theorem derx_r4 {D : A →+ A} (hD : IsDer D) (x y : A) (hx : D x = x) (hy : D y = 0) : D (r4 x y) = dxr4 x y := by
  have h' : ∀ a b, D (a * b) = a * D b + D a * b := hD
  unfold r4 dxr4
  simp only [map_add, map_sub, map_neg, h', hD.pow', hx, hy, hD.ofNat, hD.one, mul_zero, zero_mul, add_zero,
    zero_add, sub_zero, mul_one]
  ring

set_option maxHeartbeats 0 in
theorem derx_Frho {D : A →+ A} (hD : IsDer D) (x y : A) (hx : D x = x) (hy : D y = 0) : D (Frho x y) = dxFrho x y := by
  have h' : ∀ a b, D (a * b) = a * D b + D a * b := hD
  unfold Frho dxFrho
  simp only [map_add, map_sub, map_neg, h', hD.pow', hx, hy, hD.ofNat, hD.one, mul_zero, zero_mul, add_zero,
    zero_add, sub_zero, mul_one]
  ring

set_option maxHeartbeats 0 in
theorem derx_Fsig {D : A →+ A} (hD : IsDer D) (x y : A) (hx : D x = x) (hy : D y = 0) : D (Fsig x y) = dxFsig x y := by
  have h' : ∀ a b, D (a * b) = a * D b + D a * b := hD
  unfold Fsig dxFsig
  simp only [map_add, map_sub, map_neg, h', hD.pow', hx, hy, hD.ofNat, hD.one, mul_zero, zero_mul, add_zero,
    zero_add, sub_zero, mul_one]
  ring

set_option maxHeartbeats 0 in
theorem derx_NN {D : A →+ A} (hD : IsDer D) (x y : A) (hx : D x = x) (hy : D y = 0) : D (NN x y) = dxNN x y := by
  have h' : ∀ a b, D (a * b) = a * D b + D a * b := hD
  unfold NN dxNN
  simp only [map_add, map_sub, map_neg, h', hD.pow', hx, hy, hD.ofNat, hD.one, mul_zero, zero_mul, add_zero,
    zero_add, sub_zero, mul_one]
  ring

set_option maxHeartbeats 0 in
theorem dery_s4 {D : A →+ A} (hD : IsDer D) (x y : A) (hx : D x = 0) (hy : D y = y) : D (s4 x y) = dys4 x y := by
  have h' : ∀ a b, D (a * b) = a * D b + D a * b := hD
  unfold s4 dys4
  simp only [map_add, map_sub, map_neg, h', hD.pow', hx, hy, hD.ofNat, hD.one, mul_zero, zero_mul, add_zero,
    zero_add, sub_zero, mul_one]
  ring

set_option maxHeartbeats 0 in
theorem dery_Frho {D : A →+ A} (hD : IsDer D) (x y : A) (hx : D x = 0) (hy : D y = y) : D (Frho x y) = dyFrho x y := by
  have h' : ∀ a b, D (a * b) = a * D b + D a * b := hD
  unfold Frho dyFrho
  simp only [map_add, map_sub, map_neg, h', hD.pow', hx, hy, hD.ofNat, hD.one, mul_zero, zero_mul, add_zero,
    zero_add, sub_zero, mul_one]
  ring

set_option maxHeartbeats 0 in
theorem dery_Fsig {D : A →+ A} (hD : IsDer D) (x y : A) (hx : D x = 0) (hy : D y = y) : D (Fsig x y) = dyFsig x y := by
  have h' : ∀ a b, D (a * b) = a * D b + D a * b := hD
  unfold Fsig dyFsig
  simp only [map_add, map_sub, map_neg, h', hD.pow', hx, hy, hD.ofNat, hD.one, mul_zero, zero_mul, add_zero,
    zero_add, sub_zero, mul_one]
  ring

set_option maxHeartbeats 0 in
theorem dery_NN {D : A →+ A} (hD : IsDer D) (x y : A) (hx : D x = 0) (hy : D y = y) : D (NN x y) = dyNN x y := by
  have h' : ∀ a b, D (a * b) = a * D b + D a * b := hD
  unfold NN dyNN
  simp only [map_add, map_sub, map_neg, h', hD.pow', hx, hy, hD.ofNat, hD.one, mul_zero, zero_mul, add_zero,
    zero_add, sub_zero, mul_one]
  ring

theorem C1_gen {θx θy : A →+ A} (hx : IsDer θx) (hy : IsDer θy) (x xi y yi Ei : A)
    (hxx : θx x = x) (hxy : θx y = 0) (hyx : θy x = 0) (hyy : θy y = y)
    (hxi : x * xi = 1) (hyi : y * yi = 1) (hE : Frho x y * Fsig x y * Ei = 1) :
    θx (r4 x y * xi * yi * Ei) + θy (s4 x y * xi * yi * Ei)
      + 4 * (4 + 20 * (NN x y * xi * yi)) * (num x y * Ei) = 32 := by
  have hx' : ∀ a b, θx (a * b) = a * θx b + θx a * b := hx
  have hy' : ∀ a b, θy (a * b) = a * θy b + θy a * b := hy
  have a1 : θx xi = -xi ^ 2 * x := by rw [hx.inv x xi hxi, hxx]
  have a2 : θx yi = 0 := by rw [hx.inv y yi hyi, hxy]; ring
  have a3 : θx Ei = -Ei ^ 2 * (Frho x y * dxFsig x y + dxFrho x y * Fsig x y) := by
    rw [hx.inv _ Ei hE, hx', derx_Frho hx x y hxx hxy, derx_Fsig hx x y hxx hxy]
  have b1 : θy xi = 0 := by rw [hy.inv x xi hxi, hyx]; ring
  have b2 : θy yi = -yi ^ 2 * y := by rw [hy.inv y yi hyi, hyy]
  have b3 : θy Ei = -Ei ^ 2 * (Frho x y * dyFsig x y + dyFrho x y * Fsig x y) := by
    rw [hy.inv _ Ei hE, hy', dery_Frho hy x y hyx hyy, dery_Fsig hy x y hyx hyy]
  rw [hx', hx', hx', hy', hy', hy', a1, a2, a3, b1, b2, b3, derx_r4 hx x y hxx hxy, dery_s4 hy x y hyx hyy]
  linear_combination (xi * yi * Ei ^ 2) * idI1 x y + (Ei*yi*(32*Ei*y*Frho x y^2*Fsig x y^2 - 16*Ei*y*Frho x y*Fsig x y*num x y - xi*r4 x y)) * hxi + (Ei*(32*Ei*Frho x y^2*Fsig x y^2 - 16*Ei*Frho x y*Fsig x y*num x y - xi*yi*s4 x y)) * hyi + (-80*Ei*xi*yi*NN x y*num x y - Ei*xi*yi*dxr4 x y - Ei*xi*yi*dys4 x y + Ei*xi*yi*r4 x y + Ei*xi*yi*s4 x y + 32*Ei*Frho x y*Fsig x y - 16*Ei*num x y + 32) * hE

theorem C2_gen {θx θy : A →+ A} (hx : IsDer θx) (hy : IsDer θy) (x xi y yi Ei : A)
    (hxx : θx x = x) (hxy : θx y = 0) (hyx : θy x = 0) (hyy : θy y = y)
    (hxi : x * xi = 1) (hyi : y * yi = 1) (hE : Frho x y * Fsig x y * Ei = 1) :
    60 * (NN x y * xi * yi) - (r4 x y * xi * yi * Ei * θx (NN x y * xi * yi)
      + s4 x y * xi * yi * Ei * θy (NN x y * xi * yi))
      = 4 * (1 + 8 * (NN x y * xi * yi) + 20 * (NN x y * xi * yi) ^ 2) * (num x y * Ei) := by
  have hx' : ∀ a b, θx (a * b) = a * θx b + θx a * b := hx
  have hy' : ∀ a b, θy (a * b) = a * θy b + θy a * b := hy
  have a1 : θx xi = -xi ^ 2 * x := by rw [hx.inv x xi hxi, hxx]
  have a2 : θx yi = 0 := by rw [hx.inv y yi hyi, hxy]; ring
  have b1 : θy xi = 0 := by rw [hy.inv x xi hxi, hyx]; ring
  have b2 : θy yi = -yi ^ 2 * y := by rw [hy.inv y yi hyi, hyy]
  rw [hx', hx', hy', hy', a1, a2, b1, b2, derx_NN hx x y hxx hxy, dery_NN hy x y hyx hyy]
  linear_combination (xi ^ 2 * yi ^ 2 * Ei) * idI2 x y + (Ei*yi^2*(4*x*xi*y^2*num x y + xi^2*NN x y*r4 x y - 60*xi*y*Frho x y*Fsig x y*NN x y + 32*xi*y*NN x y*num x y + 4*y^2*num x y)) * hxi + (Ei*(xi^2*yi^2*NN x y*s4 x y - 60*xi*yi*Frho x y*Fsig x y*NN x y + 32*xi*yi*NN x y*num x y + 4*y*yi*num x y + 4*num x y)) * hyi + (-60*xi*yi*NN x y) * hE

end Der

section Units

variable {R : Type*} [CommRing R] (x y : R)

def E1 : R := 256*x^6*y^2 + 768*x^6*y + 768*x^6 + 928*x^5*y^3 + 4416*x^5*y^2 + 7584*x^5*y + 5632*x^5 + 1248*x^4*y^4 + 8592*x^4*y^3 + 22320*x^4*y^2 + 27680*x^4*y + 16544*x^4 + 736*x^3*y^5 + 7313*x^3*y^4 + 27332*x^3*y^3 + 50660*x^3*y^2 + 50000*x^3*y + 25216*x^3 + 160*x^2*y^6 + 2674*x^2*y^5 + 14792*x^2*y^4 + 39610*x^2*y^3 + 58244*x^2*y^2 + 48256*x^2*y + 21184*x^2 + 305*x*y^6 + 3124*x*y^5 + 12646*x*y^4 + 26980*x*y^3 + 33265*x*y^2 + 23920*x*y + 9344*x + 160*y^6 + 1216*y^5 + 3936*y^4 + 7040*y^3 + 7520*y^2 + 4800*y + 1696
def GG : R := 256*x^6*y^6 + 768*x^6*y^5 + 768*x^6*y^4 + 256*x^6*y^3 + 1536*x^5*y^6 + 5632*x^5*y^5 + 7584*x^5*y^4 + 4416*x^5*y^3 + 928*x^5*y^2 + 3840*x^4*y^6 + 16544*x^4*y^5 + 27680*x^4*y^4 + 22320*x^4*y^3 + 8592*x^4*y^2 + 1248*x^4*y + 5120*x^3*y^6 + 25216*x^3*y^5 + 50000*x^3*y^4 + 50660*x^3*y^3 + 27332*x^3*y^2 + 7313*x^3*y + 736*x^3 + 3840*x^2*y^6 + 21184*x^2*y^5 + 48256*x^2*y^4 + 58244*x^2*y^3 + 39610*x^2*y^2 + 14792*x^2*y + 2674*x^2 + 1536*x*y^6 + 9344*x*y^5 + 23920*x*y^4 + 33265*x*y^3 + 26980*x*y^2 + 12646*x*y + 3124*x + 256*y^6 + 1696*y^5 + 4800*y^4 + 7520*y^3 + 7040*y^2 + 3936*y + 1216

set_option maxHeartbeats 0 in
theorem E_split0 : Frho x y * Fsig x y = 256 * (1 + x) ^ 6 + y * E1 x y := by
  unfold Frho Fsig E1
  ring

set_option maxHeartbeats 0 in
theorem E_split1 (yi : R) (h : y * yi = 1) :
    Frho x y * Fsig x y * yi ^ 7 = 5 * (32 * x ^ 2 + 61 * x + 32) + yi * GG x yi := by
  unfold Frho Fsig GG
  linear_combination (256*x^6*y^2*yi^6 + 768*x^6*y*yi^6 + 256*x^6*y*yi^5 + 768*x^6*yi^6 + 768*x^6*yi^5 + 256*x^6*yi^4 + 928*x^5*y^3*yi^6 + 4416*x^5*y^2*yi^6 + 928*x^5*y^2*yi^5 + 7584*x^5*y*yi^6 + 4416*x^5*y*yi^5 + 928*x^5*y*yi^4 + 5632*x^5*yi^6 + 7584*x^5*yi^5 + 4416*x^5*yi^4 + 928*x^5*yi^3 + 1248*x^4*y^4*yi^6 + 8592*x^4*y^3*yi^6 + 1248*x^4*y^3*yi^5 + 22320*x^4*y^2*yi^6 + 8592*x^4*y^2*yi^5 + 1248*x^4*y^2*yi^4 + 27680*x^4*y*yi^6 + 22320*x^4*y*yi^5 + 8592*x^4*y*yi^4 + 1248*x^4*y*yi^3 + 16544*x^4*yi^6 + 27680*x^4*yi^5 + 22320*x^4*yi^4 + 8592*x^4*yi^3 + 1248*x^4*yi^2 + 736*x^3*y^5*yi^6 + 7313*x^3*y^4*yi^6 + 736*x^3*y^4*yi^5 + 27332*x^3*y^3*yi^6 + 7313*x^3*y^3*yi^5 + 736*x^3*y^3*yi^4 + 50660*x^3*y^2*yi^6 + 27332*x^3*y^2*yi^5 + 7313*x^3*y^2*yi^4 + 736*x^3*y^2*yi^3 + 50000*x^3*y*yi^6 + 50660*x^3*y*yi^5 + 27332*x^3*y*yi^4 + 7313*x^3*y*yi^3 + 736*x^3*y*yi^2 + 25216*x^3*yi^6 + 50000*x^3*yi^5 + 50660*x^3*yi^4 + 27332*x^3*yi^3 + 7313*x^3*yi^2 + 736*x^3*yi + 160*x^2*y^6*yi^6 + 2674*x^2*y^5*yi^6 + 160*x^2*y^5*yi^5 + 14792*x^2*y^4*yi^6 + 2674*x^2*y^4*yi^5 + 160*x^2*y^4*yi^4 + 39610*x^2*y^3*yi^6 + 14792*x^2*y^3*yi^5 + 2674*x^2*y^3*yi^4 + 160*x^2*y^3*yi^3 + 58244*x^2*y^2*yi^6 + 39610*x^2*y^2*yi^5 + 14792*x^2*y^2*yi^4 + 2674*x^2*y^2*yi^3 + 160*x^2*y^2*yi^2 + 48256*x^2*y*yi^6 + 58244*x^2*y*yi^5 + 39610*x^2*y*yi^4 + 14792*x^2*y*yi^3 + 2674*x^2*y*yi^2 + 160*x^2*y*yi + 21184*x^2*yi^6 + 48256*x^2*yi^5 + 58244*x^2*yi^4 + 39610*x^2*yi^3 + 14792*x^2*yi^2 + 2674*x^2*yi + 160*x^2 + 305*x*y^6*yi^6 + 3124*x*y^5*yi^6 + 305*x*y^5*yi^5 + 12646*x*y^4*yi^6 + 3124*x*y^4*yi^5 + 305*x*y^4*yi^4 + 26980*x*y^3*yi^6 + 12646*x*y^3*yi^5 + 3124*x*y^3*yi^4 + 305*x*y^3*yi^3 + 33265*x*y^2*yi^6 + 26980*x*y^2*yi^5 + 12646*x*y^2*yi^4 + 3124*x*y^2*yi^3 + 305*x*y^2*yi^2 + 23920*x*y*yi^6 + 33265*x*y*yi^5 + 26980*x*y*yi^4 + 12646*x*y*yi^3 + 3124*x*y*yi^2 + 305*x*y*yi + 9344*x*yi^6 + 23920*x*yi^5 + 33265*x*yi^4 + 26980*x*yi^3 + 12646*x*yi^2 + 3124*x*yi + 305*x + 160*y^6*yi^6 + 1216*y^5*yi^6 + 160*y^5*yi^5 + 3936*y^4*yi^6 + 1216*y^4*yi^5 + 160*y^4*yi^4 + 7040*y^3*yi^6 + 3936*y^3*yi^5 + 1216*y^3*yi^4 + 160*y^3*yi^3 + 7520*y^2*yi^6 + 7040*y^2*yi^5 + 3936*y^2*yi^4 + 1216*y^2*yi^3 + 160*y^2*yi^2 + 4800*y*yi^6 + 7520*y*yi^5 + 7040*y*yi^4 + 3936*y*yi^3 + 1216*y*yi^2 + 160*y*yi + 1696*yi^6 + 4800*yi^5 + 7520*yi^4 + 7040*yi^3 + 3936*yi^2 + 1216*yi + 160) * h

theorem E1_map {S : Type*} [CommRing S] (f : R →+* S) : f (E1 x y) = E1 (f x) (f y) := by
  unfold E1
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_one, map_neg]

theorem GG_map {S : Type*} [CommRing S] (f : R →+* S) : f (GG x y) = GG (f x) (f y) := by
  unfold GG
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_one, map_neg]

theorem E1_mem {A : Type*} [CommRing A] (S : Subring A) (a b : A) (ha : a ∈ S) (hb : b ∈ S) : E1 a b ∈ S := by
  have h := E1_map (⟨a, ha⟩ : S) ⟨b, hb⟩ S.subtype
  simp only [Subring.coe_subtype] at h
  rw [← h]
  exact SetLike.coe_mem _

theorem GG_mem {A : Type*} [CommRing A] (S : Subring A) (a b : A) (ha : a ∈ S) (hb : b ∈ S) : GG a b ∈ S := by
  have h := GG_map (⟨a, ha⟩ : S) ⟨b, hb⟩ S.subtype
  simp only [Subring.coe_subtype] at h
  rw [← h]
  exact SetLike.coe_mem _

end Units

section Positivity

open HahnSeries

variable {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ] {C : Type*} [CommRing C]

/-- Series with support in `Γ_{≥0}`. -/
def S0 (Γ C : Type*) [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ] [CommRing C] :
    Subring (HahnSeries Γ C) where
  carrier := {f | 0 ≤ f.orderTop}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_setOf_eq] at ha hb ⊢
    exact le_trans (by simpa using add_le_add ha hb) HahnSeries.orderTop_add_le_mul
  one_mem' := by
    show 0 ≤ (1 : HahnSeries Γ C).orderTop
    rw [HahnSeries.le_orderTop_iff_forall]
    intro j hj
    rw [HahnSeries.coeff_one, if_neg]
    rintro rfl
    exact lt_irrefl _ (WithTop.coe_lt_coe.1 hj)
  add_mem' {a b} ha hb := by
    simp only [Set.mem_setOf_eq] at ha hb ⊢
    exact le_trans (le_min ha hb) HahnSeries.min_orderTop_le_orderTop_add
  zero_mem' := by simp
  neg_mem' {a} ha := by
    show 0 ≤ (-a).orderTop
    rw [HahnSeries.orderTop_neg]; exact ha

lemma mem_S0 (f : HahnSeries Γ C) : f ∈ S0 Γ C ↔ 0 ≤ f.orderTop := Iff.rfl

lemma single_mem_S0 (g : Γ) (hg : 0 ≤ g) (c : C) : HahnSeries.single g c ∈ S0 Γ C := by
  rw [mem_S0]
  rw [HahnSeries.le_orderTop_iff_forall]
  intro j hj
  rw [HahnSeries.coeff_single, if_neg]
  rintro rfl
  exact absurd hg (not_le.2 (WithTop.coe_lt_coe.1 hj))

lemma C_mem_S0 (c : C) : HahnSeries.C c ∈ S0 Γ C := single_mem_S0 0 le_rfl c

lemma pos_single_mul (g : Γ) (hg : 0 < g) (w : HahnSeries Γ C) (hw : w ∈ S0 Γ C) :
    0 < (HahnSeries.single g 1 * w).orderTop := by
  have h1 : (g : WithTop Γ) ≤ (HahnSeries.single g (1 : C)).orderTop := by
    rw [HahnSeries.le_orderTop_iff_forall]
    intro j hj
    rw [HahnSeries.coeff_single, if_neg]
    rintro rfl
    exact lt_irrefl _ (WithTop.coe_lt_coe.1 hj)
  have h2 : (0 : WithTop Γ) ≤ w.orderTop := (mem_S0 w).1 hw
  calc (0 : WithTop Γ) < g := WithTop.coe_lt_coe.2 hg
    _ = g + 0 := (add_zero _).symm
    _ ≤ (HahnSeries.single g (1 : C)).orderTop + w.orderTop := add_le_add h1 h2
    _ ≤ _ := HahnSeries.orderTop_add_le_mul

lemma unit_of_lead (E : HahnSeries Γ C) (u ui : C) (hu : u * ui = 1) (z : HahnSeries Γ C)
    (hE : E = HahnSeries.C u + z) (hz : 0 < (HahnSeries.C ui * z).orderTop) : IsUnit E := by
  have h1 : E = HahnSeries.C u * (1 + HahnSeries.C ui * z) := by
    rw [hE, mul_add, mul_one, ← mul_assoc, ← map_mul, hu, map_one, one_mul]
  rw [h1]
  refine (IsUnit.of_mul_eq_one (HahnSeries.C ui) (by rw [← map_mul, hu, map_one])).mul ?_
  apply HahnSeries.isUnit_of_orderTop_pos
  simpa using hz

end Positivity

section Instances

open HahnSeries

variable {K : Type*} [CommRing K]

lemma X_unit_inner : IsUnit (HahnSeries.single (1 : ℤ) (1 : K)) :=
  IsUnit.of_mul_eq_one (HahnSeries.single (-1 : ℤ) (1 : K)) (by rw [single_mul_single]; simp)

set_option maxRecDepth 20000 in
/-- Instance 1: expansion in `y` (with `y = X^{g1}`, `g1 > 0`); needs `2` invertible. -/
theorem unit_inst1 {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ] (g1 : Γ) (hg : 0 < g1)
    (h2 : IsUnit (2 : K)) :
    ∃ Ei : Ex Γ K, Frho (xx Γ K) (yy Γ K g1) * Fsig (xx Γ K) (yy Γ K g1) * Ei = 1 := by
  obtain ⟨X, hX⟩ : ∃ X : HahnSeries ℤ K, X = HahnSeries.single (1 : ℤ) (1 : K) := ⟨_, rfl⟩
  have hu : IsUnit ((256 : HahnSeries ℤ K) * (1 + X) ^ 6) := by
    refine IsUnit.mul ?_ (IsUnit.pow 6 ?_)
    · have : IsUnit ((256 : K)) := by
        have := h2.pow 8; norm_num at this; exact this
      have h := this.map (HahnSeries.C : K →+* HahnSeries ℤ K)
      rwa [map_ofNat] at h
    · apply HahnSeries.isUnit_of_orderTop_pos
      rw [add_sub_cancel_left, hX]
      simpa using pos_single_mul (Γ := ℤ) (C := K) 1 Int.one_pos 1 (S0 ℤ K).one_mem
  obtain ⟨ui, hui⟩ := hu.exists_right_inv
  have hx : xx Γ K ∈ S0 Γ (HahnSeries ℤ K) := C_mem_S0 _
  have hy : yy Γ K g1 ∈ S0 Γ (HahnSeries ℤ K) := single_mem_S0 g1 hg.le 1
  have hE1 : E1 (xx Γ K) (yy Γ K g1) ∈ S0 Γ (HahnSeries ℤ K) := E1_mem _ _ _ hx hy
  have hunit : IsUnit (Frho (xx Γ K) (yy Γ K g1) * Fsig (xx Γ K) (yy Γ K g1)) := by
    refine unit_of_lead _ _ ui hui (yy Γ K g1 * E1 (xx Γ K) (yy Γ K g1)) ?_ ?_
    · have e : (HahnSeries.C ((256 : HahnSeries ℤ K) * (1 + X) ^ 6) : Ex Γ K) = 256 * (1 + xx Γ K) ^ 6 := by
        rw [map_mul, map_pow, map_add, map_one, map_ofNat, xx, hX]
      rw [E_split0, e]
    · rw [show HahnSeries.C ui * (yy Γ K g1 * E1 (xx Γ K) (yy Γ K g1))
          = HahnSeries.single g1 1 * (HahnSeries.C ui * E1 (xx Γ K) (yy Γ K g1)) by rw [yy]; ring]
      exact pos_single_mul g1 hg _ ((S0 Γ (HahnSeries ℤ K)).mul_mem (C_mem_S0 ui) hE1)
  exact hunit.exists_right_inv

end Instances

section Instance2

open HahnSeries

/-- `ofDual : ℤᵒᵈ →+ ℤ`. -/
def phiD : ℤᵒᵈ →+ ℤ where
  toFun := OrderDual.ofDual
  map_zero' := rfl
  map_add' _ _ := rfl

lemma phiD_one : phiD (OrderDual.toDual 1) = 1 := rfl

lemma zmod_odd_unit (M c : ℕ) (hc : Nat.Coprime c 2) : IsUnit (c : ZMod (2 ^ M)) :=
  (ZMod.unitOfCoprime c (Nat.Coprime.pow_right M hc)).isUnit

lemma zmod_32_pow (M : ℕ) : (32 : ZMod (2 ^ M)) ^ M = 0 := by
  have h : ((2 ^ M : ℕ) : ZMod (2 ^ M)) = 0 := ZMod.natCast_self _
  push_cast at h
  rw [show (32 : ZMod (2 ^ M)) = 2 ^ 5 by norm_num, ← pow_mul, mul_comm, pow_mul, h, zero_pow (by norm_num)]

set_option maxRecDepth 20000 in
/-- Instance 2: expansion in `1/y` over a ring where `32` is nilpotent and `5, 61` are units. -/
theorem unit_inst2_gen {K : Type*} [CommRing K] (M : ℕ) (h32 : (32 : K) ^ M = 0) (h5 : IsUnit (5 : K))
    (h61 : IsUnit (61 : K)) :
    ∃ Ei : Ex ℤᵒᵈ K, Frho (xx ℤᵒᵈ K) (yy ℤᵒᵈ K (OrderDual.toDual 1))
      * Fsig (xx ℤᵒᵈ K) (yy ℤᵒᵈ K (OrderDual.toDual 1)) * Ei = 1 := by
  obtain ⟨X, hX⟩ : ∃ X : HahnSeries ℤ K, X = HahnSeries.single (1 : ℤ) (1 : K) := ⟨_, rfl⟩
  obtain ⟨Xi, hXi⟩ : ∃ Xi : HahnSeries ℤ K, Xi = HahnSeries.single (-1 : ℤ) (1 : K) := ⟨_, rfl⟩
  have hXX : X * Xi = 1 := by rw [hX, hXi, single_mul_single]; simp
  have hu : IsUnit ((5 : HahnSeries ℤ K) * (32 * X ^ 2 + 61 * X + 32)) := by
    have e : (5 : HahnSeries ℤ K) * (32 * X ^ 2 + 61 * X + 32) = (5 * X) * (61 + 32 * (X + Xi)) := by
      linear_combination (-160 : HahnSeries ℤ K) * hXX
    rw [e]
    refine IsUnit.mul (IsUnit.mul ?_ (IsUnit.of_mul_eq_one Xi hXX)) ?_
    · have := h5.map (HahnSeries.C : K →+* HahnSeries ℤ K)
      rwa [map_ofNat] at this
    · have h61' := h61.map (HahnSeries.C : K →+* HahnSeries ℤ K)
      rw [map_ofNat] at h61'
      refine IsNilpotent.isUnit_add_left_of_commute ?_ h61' (Commute.all _ _)
      refine ⟨M, ?_⟩
      rw [mul_pow, show (32 : HahnSeries ℤ K) ^ M = HahnSeries.C ((32 : K) ^ M) by
        rw [map_pow, map_ofNat], h32, map_zero, zero_mul]
  obtain ⟨ui, hui⟩ := hu.exists_right_inv
  obtain ⟨g1, hg1⟩ : ∃ g1 : ℤᵒᵈ, g1 = OrderDual.toDual 1 := ⟨_, rfl⟩
  rw [← hg1]
  have hg : (0 : ℤᵒᵈ) < -g1 := by
    rw [hg1]
    show OrderDual.toDual (0 : ℤ) < OrderDual.toDual (-1 : ℤ)
    exact OrderDual.toDual_lt_toDual.2 (by norm_num)
  have hx : xx ℤᵒᵈ K ∈ S0 ℤᵒᵈ (HahnSeries ℤ K) := C_mem_S0 _
  have hyi : yyi ℤᵒᵈ K g1 ∈ S0 ℤᵒᵈ (HahnSeries ℤ K) := single_mem_S0 _ hg.le 1
  have hG : GG (xx ℤᵒᵈ K) (yyi ℤᵒᵈ K g1) ∈ S0 ℤᵒᵈ (HahnSeries ℤ K) := GG_mem _ _ _ hx hyi
  have hunit : IsUnit (Frho (xx ℤᵒᵈ K) (yy ℤᵒᵈ K g1) * Fsig (xx ℤᵒᵈ K) (yy ℤᵒᵈ K g1) * yyi ℤᵒᵈ K g1 ^ 7) := by
    refine unit_of_lead _ _ ui hui (yyi ℤᵒᵈ K g1 * GG (xx ℤᵒᵈ K) (yyi ℤᵒᵈ K g1)) ?_ ?_
    · have e : (HahnSeries.C ((5 : HahnSeries ℤ K) * (32 * X ^ 2 + 61 * X + 32)) : Ex ℤᵒᵈ K)
          = 5 * (32 * xx ℤᵒᵈ K ^ 2 + 61 * xx ℤᵒᵈ K + 32) := by
        rw [xx, ← hX]
        simp only [map_mul, map_add, map_pow, map_ofNat]
      rw [E_split1 _ _ _ (yy_mul_yyi g1), e]
    · rw [show HahnSeries.C ui * (yyi ℤᵒᵈ K g1 * GG (xx ℤᵒᵈ K) (yyi ℤᵒᵈ K g1))
          = HahnSeries.single (-g1) 1 * (HahnSeries.C ui * GG (xx ℤᵒᵈ K) (yyi ℤᵒᵈ K g1)) by rw [yyi]; ring]
      exact pos_single_mul (-g1) hg _ ((S0 ℤᵒᵈ (HahnSeries ℤ K)).mul_mem (C_mem_S0 ui) hG)
  exact (isUnit_of_mul_isUnit_left hunit).exists_right_inv

theorem unit_inst2 (M : ℕ) :
    ∃ Ei : Ex ℤᵒᵈ (ZMod (2 ^ M)), Frho (xx ℤᵒᵈ (ZMod (2 ^ M))) (yy ℤᵒᵈ (ZMod (2 ^ M)) (OrderDual.toDual 1))
      * Fsig (xx ℤᵒᵈ (ZMod (2 ^ M))) (yy ℤᵒᵈ (ZMod (2 ^ M)) (OrderDual.toDual 1)) * Ei = 1 :=
  unit_inst2_gen M (zmod_32_pow M) (by exact_mod_cast zmod_odd_unit M 5 (by norm_num))
    (by exact_mod_cast zmod_odd_unit M 61 (by norm_num))

end Instance2

section Formula

open OMA.S_oeis_a329478

variable {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ] {K : Type*} [CommRing K]

/-- `W(n) = Σ_{k<n} (-1)^k (15k+8) beta(k) t(k)`. -/
noncomputable def WW (n : ℕ) : ℤ := ∑ k ∈ Finset.range n, (-1 : ℤ) ^ k * (15 * k + 8) * beta k * t k

lemma NN_eq {R : Type*} [CommRing R] (x y : R) : NN x y = (1 + x) * (1 + y) * (1 + x + y) := by
  unfold NN; ring

lemma CT_intmul (f : Ex Γ K) (z : ℤ) : CT Γ K ((z : Ex Γ K) * f) = (z : K) * CT Γ K f := by
  rw [← zsmul_eq_mul, map_zsmul, zsmul_eq_mul]

set_option maxRecDepth 100000 in
/-- The formula `4 W(m+1) = 4 (m+1) (-c_{m+1} L(m) + 20 c_m L(m+1))` in the expansion ring. -/
theorem formula (φ : Γ →+ ℤ) (g1 : Γ) (h1 : φ g1 = 1) (Ei : Ex Γ K)
    (hE : Frho (xx Γ K) (yy Γ K g1) * Fsig (xx Γ K) (yy Γ K g1) * Ei = 1) (m : ℕ) :
    (4 : K) * (WW (m + 1) : K) = 4 * ((m : K) + 1) *
      (-(cc (m + 1) : K) * CT Γ K ((NN (xx Γ K) (yy Γ K g1) * xxi Γ K * yyi Γ K g1) ^ m * (num (xx Γ K) (yy Γ K g1) * Ei))
        + 20 * (cc m : K) * CT Γ K ((NN (xx Γ K) (yy Γ K g1) * xxi Γ K * yyi Γ K g1) ^ (m + 1)
          * (num (xx Γ K) (yy Γ K g1) * Ei))) := by
  have C1 := C1_gen isDer_thx (isDer_thy φ) (xx Γ K) (xxi Γ K) (yy Γ K g1) (yyi Γ K g1) Ei thx_xx (thx_yy g1)
    (thy_xx φ) (thy_yy φ g1 h1) xx_mul_xxi (yy_mul_yyi g1) hE
  have C2 := C2_gen isDer_thx (isDer_thy φ) (xx Γ K) (xxi Γ K) (yy Γ K g1) (yyi Γ K g1) Ei thx_xx (thx_yy g1)
    (thy_xx φ) (thy_yy φ g1 h1) xx_mul_xxi (yy_mul_yyi g1) hE
  generalize hP : NN (xx Γ K) (yy Γ K g1) * xxi Γ K * yyi Γ K g1 = P at C1 C2 ⊢
  generalize hT : num (xx Γ K) (yy Γ K g1) * Ei = T at C1 C2 ⊢
  generalize hR : r4 (xx Γ K) (yy Γ K g1) * xxi Γ K * yyi Γ K g1 * Ei = R at C1 C2
  generalize hS : s4 (xx Γ K) (yy Γ K g1) * xxi Γ K * yyi Γ K g1 * Ei = S at C1 C2
  have core := core_ct isDer_thx (isDer_thy φ) (CT Γ K) CT_thx (CT_thy φ) P R S T C1 C2 cc cc_zero cc_one
    cc_rec m
  have hPk : ∀ k : ℕ, CT Γ K (P ^ k) = (beta k : K) := by
    intro k
    rw [← hP, NN_eq, ct_Ppow (CT Γ K) _ _ _ _ (CT_mono φ g1 h1) k]
    rfl
  have L : CT Γ K (4 * hs cc P (m + 1)) = (4 : K) * (WW (m + 1) : K) := by
    rw [hs, Finset.mul_sum, map_sum, WW, Int.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [show (4 : Ex Γ K) * ((15 * (k : Ex Γ K) + 8) * (cc k : Ex Γ K) * P ^ k)
        = ((4 * (15 * (k : ℤ) + 8) * cc k : ℤ) : Ex Γ K) * P ^ k by push_cast; ring, CT_intmul, hPk, cc]
    push_cast
    rw [show tt k = t k from rfl]
    ring
  have R' : CT Γ K (4 * (((m : Ex Γ K) + 1) * P ^ m * (-(cc (m + 1) : Ex Γ K) + 20 * (cc m : Ex Γ K) * P)) * T)
      = 4 * ((m : K) + 1) * (-(cc (m + 1) : K) * CT Γ K (P ^ m * T) + 20 * (cc m : K) * CT Γ K (P ^ (m + 1) * T)) := by
    rw [show (4 : Ex Γ K) * (((m : Ex Γ K) + 1) * P ^ m * (-(cc (m + 1) : Ex Γ K) + 20 * (cc m : Ex Γ K) * P)) * T
        = ((4 * ((m : ℤ) + 1) * -cc (m + 1) : ℤ) : Ex Γ K) * (P ^ m * T)
          + ((4 * ((m : ℤ) + 1) * 20 * cc m : ℤ) : Ex Γ K) * (P ^ (m + 1) * T) by push_cast; ring,
      map_add, CT_intmul, CT_intmul]
    push_cast
    ring
  rw [← L, core, R']

theorem formula_ex (φ : Γ →+ ℤ) (g1 : Γ) (h1 : φ g1 = 1)
    (hU : ∃ Ei : Ex Γ K, Frho (xx Γ K) (yy Γ K g1) * Fsig (xx Γ K) (yy Γ K g1) * Ei = 1) (m : ℕ) :
    ∃ L0 L1 : K, (4 : K) * (WW (m + 1) : K) = 4 * ((m : K) + 1) * (-(cc (m + 1) : K) * L0 + 20 * (cc m : K) * L1) := by
  obtain ⟨Ei, hE⟩ := hU
  exact ⟨_, _, formula φ g1 h1 Ei hE m⟩

end Formula

section Part1

open OMA.S_oeis_a329478

lemma t_two_dvd (n : ℕ) (hn : 0 < n) : (2 : ℤ) ∣ t n := by
  have h2 : (2 : Polynomial (ZMod 2)) = 0 := by
    rw [show (2 : Polynomial (ZMod 2)) = Polynomial.C 2 from (map_ofNat Polynomial.C 2).symm]
    rw [show (2 : ZMod 2) = 0 from rfl, map_zero]
  have hF : (Polynomial.X ^ 2 + 4 * Polynomial.X - 1 : Polynomial (ZMod 2)) = (Polynomial.X + 1) ^ 2 := by
    linear_combination (Polynomial.X - 1 : Polynomial (ZMod 2)) * h2
  have e : ((t n : ℤ) : ZMod 2) = (((Polynomial.X + 1 : Polynomial (ZMod 2)) ^ (2 * n)).coeff n) := by
    rw [t, show (((((Polynomial.X ^ 2 + 4 * Polynomial.X - 1 : Polynomial ℤ) ^ n).coeff n : ℤ)) : ZMod 2)
        = Int.castRingHom (ZMod 2) (((Polynomial.X ^ 2 + 4 * Polynomial.X - 1 : Polynomial ℤ) ^ n).coeff n) from rfl,
      ← Polynomial.coeff_map, Polynomial.map_pow]
    simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_one, Polynomial.map_ofNat]
    rw [hF, ← pow_mul]
  rw [Polynomial.coeff_X_add_one_pow, ← Nat.centralBinom_eq_two_mul_choose] at e
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  obtain ⟨c, hc⟩ := Nat.two_dvd_centralBinom_succ k
  rw [hc] at e
  push_cast at e
  rw [show (2 : ZMod 2) = 0 from rfl, zero_mul] at e
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 e

set_option maxRecDepth 100000 in
theorem odd_gen {K : Type*} [CommRing K] (h2 : IsUnit (2 : K)) (m : ℕ) (hm : (m : K) + 1 = 0) :
    (WW (m + 1) : K) = 0 := by
  obtain ⟨L0, L1, F⟩ := formula_ex (AddMonoidHom.id ℤ) 1 rfl (unit_inst1 1 Int.one_pos h2) m
  have h4 : IsUnit (4 : K) := by
    have := h2.mul h2; norm_num at this; exact this
  rw [mul_assoc] at F
  have F2 := h4.mul_left_cancel F
  rw [hm, zero_mul] at F2
  exact F2

/-- Odd prime powers dividing `n` divide `W(n)`. -/
theorem odd_part (n q e : ℕ) (hn : 0 < n) (hq : q.Prime) (hq2 : q ≠ 2) (h : q ^ e ∣ n) :
    ((q ^ e : ℕ) : ℤ) ∣ WW n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hcop : Nat.Coprime 2 (q ^ e) :=
    Nat.Coprime.pow_right e ((Nat.coprime_primes Nat.prime_two hq).2 (Ne.symm hq2))
  have h2 : IsUnit (2 : ZMod (q ^ e)) := by
    have := (ZMod.unitOfCoprime 2 hcop).isUnit
    rwa [ZMod.coe_unitOfCoprime, Nat.cast_ofNat] at this
  have hm : ((m : ZMod (q ^ e)) + 1) = 0 := by
    have := (ZMod.natCast_eq_zero_iff (m + 1) (q ^ e)).2 h
    rwa [Nat.cast_add, Nat.cast_one] at this
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (odd_gen h2 m hm)

set_option maxRecDepth 100000 in
/-- Powers of two dividing `2n` divide `W(n)`. -/
theorem two_part (n e : ℕ) (hn : 0 < n) (h : 2 ^ e ∣ 2 * n) : (2 : ℤ) ^ e ∣ WW n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨L0, L1, F⟩ := formula_ex phiD (OrderDual.toDual 1) phiD_one (unit_inst2 (e + 2)) m
  obtain ⟨a1, ha1⟩ := t_two_dvd (m + 1) (by omega)
  obtain ⟨μi, hμi⟩ : ∃ μi : ℤ, (μi : ZMod (2 ^ (e + 2)))
      = -((-1 : ZMod (2 ^ (e + 2))) ^ (m + 1) * (a1 : ZMod (2 ^ (e + 2)))) * L0
        + 10 * (cc m : ZMod (2 ^ (e + 2))) * L1 := ⟨ZMod.cast _, ZMod.intCast_zmod_cast _⟩
  have hlift : ((4 * WW (m + 1) - 8 * ((m : ℤ) + 1) * μi : ℤ) : ZMod (2 ^ (e + 2))) = 0 := by
    rw [Int.cast_sub, Int.cast_mul, Int.cast_mul, Int.cast_mul, hμi]
    push_cast
    rw [F]
    simp only [cc]
    rw [show tt (m + 1) = t (m + 1) from rfl, ha1]
    push_cast
    ring
  have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 hlift
  push_cast at hd
  have hd2 : (2 : ℤ) ^ e ∣ WW (m + 1) - 2 * ((m : ℤ) + 1) * μi := by
    have : (4 : ℤ) * 2 ^ e ∣ 4 * (WW (m + 1) - 2 * ((m : ℤ) + 1) * μi) := by
      rw [show (4 : ℤ) * 2 ^ e = 2 ^ (e + 2) by ring,
        show (4 : ℤ) * (WW (m + 1) - 2 * ((m : ℤ) + 1) * μi) = 4 * WW (m + 1) - 8 * ((m : ℤ) + 1) * μi by ring]
      exact hd
    exact (mul_dvd_mul_iff_left (by norm_num : (4 : ℤ) ≠ 0)).1 this
  have hn2 : (2 : ℤ) ^ e ∣ 2 * ((m : ℤ) + 1) * μi := by
    apply Dvd.dvd.mul_right
    exact_mod_cast h
  have := dvd_add hd2 hn2
  rwa [sub_add_cancel] at this

theorem dvd_W (n : ℕ) (hn : 0 < n) : ((2 * n : ℕ) : ℤ) ∣ WW n := by
  rw [Int.natCast_dvd]
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p k hp hpk
  by_cases h2 : p = 2
  · subst h2
    have := two_part n k hn hpk
    rw [← Int.natCast_dvd]
    exact_mod_cast this
  · have hcop : Nat.Coprime (p ^ k) 2 :=
      Nat.Coprime.pow_left k ((Nat.coprime_primes hp Nat.prime_two).2 h2)
    have hpn : p ^ k ∣ n := hcop.dvd_of_dvd_mul_left hpk
    have := odd_part n p k hn hp h2 hpn
    rw [← Int.natCast_dvd]
    exact this

theorem part1 : ∀ n : ℕ, 0 < n → ∃ z : ℤ, a n = z := by
  intro n hn
  obtain ⟨z, hz⟩ := dvd_W n hn
  refine ⟨z, ?_⟩
  have hW : (∑ k ∈ Finset.range n, (-1 : ℤ) ^ k * (15 * k + 8) * beta k * t k : ℤ) = WW n := rfl
  rw [a, hW, hz]
  have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  push_cast
  field_simp

end Part1

section Square

open HahnSeries

variable {Γ : Type*} [AddCommMonoid Γ] [PartialOrder Γ] [IsOrderedCancelAddMonoid Γ]
variable {R : Type*} [CommRing R]

lemma sum_sq_aux (h2 : (2 : R) = 0) (hΓ : ∀ g : Γ, g + g = 0 → g = 0) (f : HahnSeries Γ R)
    (s : Finset (Γ × Γ)) (hs : ∀ ij, ij ∈ s ↔ (f.coeff ij.1 ≠ 0 ∧ f.coeff ij.2 ≠ 0 ∧ ij.1 + ij.2 = 0)) :
    ∑ ij ∈ s, f.coeff ij.1 * f.coeff ij.2 = f.coeff 0 * f.coeff 0 := by
  classical
  have key : ∑ ij ∈ s.erase (0, 0), f.coeff ij.1 * f.coeff ij.2 = 0 := by
    refine Finset.sum_involution (fun ij _ => (ij.2, ij.1)) ?_ ?_ ?_ ?_
    · intro ij _
      show f.coeff ij.1 * f.coeff ij.2 + f.coeff ij.2 * f.coeff ij.1 = 0
      rw [mul_comm (f.coeff ij.2), ← two_mul, h2, zero_mul]
    · intro ij hij _ heq
      have hm := Finset.mem_erase.1 hij
      have h3 : ij.1 + ij.2 = 0 := ((hs ij).1 hm.2).2.2
      have h12 : ij.2 = ij.1 := (Prod.ext_iff.1 heq).1
      rw [h12] at h3
      have h0 := hΓ _ h3
      exact hm.1 (Prod.ext h0 (h12.trans h0))
    · intro ij hij
      have hm := Finset.mem_erase.1 hij
      have h3 := (hs ij).1 hm.2
      refine Finset.mem_erase.2 ⟨?_, (hs _).2 ⟨h3.2.1, h3.1, by rw [add_comm]; exact h3.2.2⟩⟩
      intro h
      apply hm.1
      exact Prod.ext (Prod.ext_iff.1 h).2 (Prod.ext_iff.1 h).1
    · intro ij _
      rfl
  by_cases h0 : f.coeff 0 = 0
  · rw [h0, mul_zero]
    have hn : (0, 0) ∉ s := by
      intro h
      exact ((hs _).1 h).1 h0
    rw [← key, Finset.erase_eq_of_notMem hn]
  · have hm : (0, 0) ∈ s := (hs _).2 ⟨h0, h0, add_zero 0⟩
    rw [← Finset.add_sum_erase s _ hm, key, add_zero]

/-- In characteristic 2 the constant coefficient of a square is the square of the constant coefficient. -/
theorem coeff_sq_zero (h2 : (2 : R) = 0) (hΓ : ∀ g : Γ, g + g = 0 → g = 0) (f : HahnSeries Γ R) :
    (f * f).coeff 0 = f.coeff 0 * f.coeff 0 := by
  rw [HahnSeries.coeff_mul]
  apply sum_sq_aux h2 hΓ f
  intro ij
  first
  | rw [Finset.mem_addAntidiagonal]; simp only [HahnSeries.mem_support]
  | rw [Finset.mem_antidiagonal]; simp only [HahnSeries.mem_support]

/-- Coefficientwise ring homomorphism. -/
def mapR {S : Type*} [CommRing S] (φ : R →+* S) : HahnSeries Γ R →+* HahnSeries Γ S where
  toFun x := x.map φ
  map_one' := by
    ext a
    simp only [HahnSeries.map_coeff, HahnSeries.coeff_one]
    split_ifs <;> simp
  map_mul' x y := HahnSeries.map_mul (φ : R →ₙ+* S)
  map_zero' := by ext; simp
  map_add' x y := by ext; simp [HahnSeries.coeff_add]

lemma mapR_coeff {S : Type*} [CommRing S] (φ : R →+* S) (x : HahnSeries Γ R) (g : Γ) :
    (mapR φ x).coeff g = φ (x.coeff g) := rfl

lemma mapR_single {S : Type*} [CommRing S] (φ : R →+* S) (g : Γ) (r : R) :
    mapR φ (HahnSeries.single g r) = HahnSeries.single g (φ r) := by
  ext a
  rw [mapR_coeff, HahnSeries.coeff_single, HahnSeries.coeff_single]
  split_ifs <;> simp

end Square

section Char2

variable {R : Type*} [CommRing R]

def QQ (x y : R) : R := 1 + x * y + y ^ 2

variable {A : Type*} [CommRing A] {θx θy : A →+ A}

set_option maxHeartbeats 0 in
theorem dec_P (hx : IsDer θx) (hy : IsDer θy) (x xi y yi : A) (hxx : θx x = x) (hxy : θx y = 0)
    (hyx : θy x = 0) (hyy : θy y = y) (hxi : x * xi = 1) (hyi : y * yi = 1) (h2 : (2 : A) = 0) :
    NN x y * xi * yi = 1 ^ 2 + θx (xi * yi + xi * y + x * yi + x) + θy (y) := by
  have hx' : ∀ a b, θx (a * b) = a * θx b + θx a * b := hx
  have hy' : ∀ a b, θy (a * b) = a * θy b + θy a * b := hy
  have a1 : θx xi = -xi := by rw [hx.inv x xi hxi, hxx]; linear_combination (-xi) * hxi
  have a2 : θx yi = 0 := by rw [hx.inv y yi hyi, hxy]; ring
  have b1 : θy xi = 0 := by rw [hy.inv x xi hxi, hyx]; ring
  have b2 : θy yi = -yi := by rw [hy.inv y yi hyi, hyy]; linear_combination (-yi) * hyi
  simp only [map_add, hx', hy', hx.pow', hy.pow', hxx, hxy, hyx, hyy, a1, a2, b1, b2]
  unfold NN
  linear_combination (x*y*yi + x*yi + y^2*yi + 3*y*yi + 2*yi) * hxi + (x + xi*y + 2*xi + y + 3) * hyi + (xi*y + xi*yi + xi + yi + 1) * h2

set_option maxHeartbeats 0 in
theorem dec_T (hx : IsDer θx) (hy : IsDer θy) (x xi y yi : A) (hxx : θx x = x) (hxy : θx y = 0)
    (hyx : θy x = 0) (hyy : θy y = y) (hxi : x * xi = 1) (hyi : y * yi = 1) (h2 : (2 : A) = 0) :
    num x y * xi * yi ^ 3 = QQ x y ^ 2 + θx (x * y + x * y ^ 3 + x ^ 3 + x ^ 3 * y) + θy (yi + y ^ 3 + x ^ 2 * yi) := by
  have hx' : ∀ a b, θx (a * b) = a * θx b + θx a * b := hx
  have hy' : ∀ a b, θy (a * b) = a * θy b + θy a * b := hy
  have a1 : θx xi = -xi := by rw [hx.inv x xi hxi, hxx]; linear_combination (-xi) * hxi
  have a2 : θx yi = 0 := by rw [hx.inv y yi hyi, hxy]; ring
  have b1 : θy xi = 0 := by rw [hy.inv x xi hxi, hyx]; ring
  have b2 : θy yi = -yi := by rw [hy.inv y yi hyi, hyy]; linear_combination (-yi) * hyi
  simp only [map_add, hx', hy', hx.pow', hy.pow', hxx, hxy, hyx, hyy, a1, a2, b1, b2]
  unfold num QQ
  linear_combination (32*x^5*y^3*yi^3 + 96*x^5*y^2*yi^3 + 96*x^5*y*yi^3 + 32*x^5*yi^3 + 66*x^4*y^4*yi^3 + 452*x^4*y^3*yi^3 + 898*x^4*y^2*yi^3 + 704*x^4*y*yi^3 + 192*x^4*yi^3 + 6*x^3*y^5*yi^3 + 529*x^3*y^4*yi^3 + 2099*x^3*y^3*yi^3 + 3114*x^3*y^2*yi^3 + 2018*x^3*y*yi^3 + 480*x^3*yi^3 - 58*x^2*y^6*yi^3 + 71*x^2*y^5*yi^3 + 1538*x^2*y^4*yi^3 + 4310*x^2*y^3*yi^3 + 5213*x^2*y^2*yi^3 + 2952*x^2*y*yi^3 + 640*x^2*yi^3 - 30*x*y^7*yi^3 - 117*x*y^6*yi^3 + 154*x*y^5*yi^3 + 1779*x*y^4*yi^3 + 4166*x*y^3*yi^3 + 4496*x*y^2*yi^3 + 2348*x*y*yi^3 + 480*x*yi^3 - 15*y^7*yi^3 - 117*y^6*yi^3 - 118*y^5*yi^3 + 590*y^4*yi^3 + 1725*y^3*yi^3 + 1895*y^2*yi^3 + 968*y*yi^3 + 192*yi^3) * hxi + (32*x^5*y^2*yi^2 + 96*x^5*y*yi^2 + 32*x^5*y*yi + 96*x^5*yi^2 + 96*x^5*yi + 32*x^5 + 66*x^4*y^3*yi^2 + 452*x^4*y^2*yi^2 + 66*x^4*y^2*yi + 898*x^4*y*yi^2 + 452*x^4*y*yi + 66*x^4*y + 704*x^4*yi^2 + 898*x^4*yi + 452*x^4 + 6*x^3*y^4*yi^2 + 529*x^3*y^3*yi^2 + 6*x^3*y^3*yi + 2099*x^3*y^2*yi^2 + 529*x^3*y^2*yi + 6*x^3*y^2 + 3114*x^3*y*yi^2 + 2099*x^3*y*yi + 529*x^3*y + 2018*x^3*yi^2 + 3114*x^3*yi + 2099*x^3 - 58*x^2*y^5*yi^2 + 71*x^2*y^4*yi^2 - 58*x^2*y^4*yi + 1538*x^2*y^3*yi^2 + 71*x^2*y^3*yi - 58*x^2*y^3 + 4310*x^2*y^2*yi^2 + 1538*x^2*y^2*yi + 71*x^2*y^2 + 5213*x^2*y*yi^2 + 4310*x^2*y*yi + 1538*x^2*y + 2952*x^2*yi^2 + 5213*x^2*yi + 4310*x^2 - 30*x*y^6*yi^2 - 117*x*y^5*yi^2 - 30*x*y^5*yi + 154*x*y^4*yi^2 - 117*x*y^4*yi - 30*x*y^4 + 1779*x*y^3*yi^2 + 154*x*y^3*yi - 117*x*y^3 + 4166*x*y^2*yi^2 + 1779*x*y^2*yi + 154*x*y^2 + 4496*x*y*yi^2 + 4166*x*y*yi + 1779*x*y + 2348*x*yi^2 + 4496*x*yi + 4166*x - 30*xi*y^6*yi^2 - 148*xi*y^5*yi^2 - 30*xi*y^5*yi - 258*xi*y^4*yi^2 - 148*xi*y^4*yi - 30*xi*y^4 - 120*xi*y^3*yi^2 - 258*xi*y^3*yi - 148*xi*y^3 + 190*xi*y^2*yi^2 - 120*xi*y^2*yi - 258*xi*y^2 + 300*xi*y*yi^2 + 190*xi*y*yi - 120*xi*y + 162*xi*yi^2 + 300*xi*yi + 190*xi - 15*y^6*yi^2 - 117*y^5*yi^2 - 15*y^5*yi - 118*y^4*yi^2 - 117*y^4*yi - 15*y^4 + 590*y^3*yi^2 - 118*y^3*yi - 117*y^3 + 1725*y^2*yi^2 + 590*y^2*yi - 118*y^2 + 1895*y*yi^2 + 1725*y*yi + 590*y + 968*yi^2 + 1895*yi + 1725) * hyi + (16*x^5*yi^3 + 48*x^5*yi^2 + 48*x^5*yi + 16*x^5 + 33*x^4*y + 96*x^4*yi^3 + 352*x^4*yi^2 + 449*x^4*yi + 226*x^4 + 3*x^3*y^2 + 263*x^3*y + 240*x^3*yi^3 + 1009*x^3*yi^2 + 1557*x^3*yi + 1048*x^3 - 29*x^2*y^3 + 35*x^2*y^2 + 769*x^2*y + 320*x^2*yi^3 + 1476*x^2*yi^2 + 2607*x^2*yi + 2155*x^2 - 15*x*y^4 - 60*x*y^3 + 77*x*y^2 + 888*x*y + 240*x*yi^3 + 1174*x*yi^2 + 2248*x*yi + 2083*x - 15*xi*y^4 - 74*xi*y^3 - 129*xi*y^2 - 60*xi*y + 16*xi*yi^3 + 81*xi*yi^2 + 150*xi*yi + 95*xi - 8*y^4 - 60*y^3 - 60*y^2 + 295*y + 96*yi^3 + 484*yi^2 + 948*yi + 862) * h2

set_option maxHeartbeats 0 in
theorem dec_H (hx : IsDer θx) (hy : IsDer θy) (x xi y yi : A) (hxx : θx x = x) (hxy : θx y = 0)
    (hyx : θy x = 0) (hyy : θy y = y) (hxi : x * xi = 1) (hyi : y * yi = 1) (h2 : (2 : A) = 0) :
    (QQ x y + x) * QQ x y = QQ x y ^ 2 + θx (x + x * y ^ 2) + θy (x ^ 2 * y) := by
  have hx' : ∀ a b, θx (a * b) = a * θx b + θx a * b := hx
  have hy' : ∀ a b, θy (a * b) = a * θy b + θy a * b := hy
  have a1 : θx xi = -xi := by rw [hx.inv x xi hxi, hxx]; linear_combination (-xi) * hxi
  have a2 : θx yi = 0 := by rw [hx.inv y yi hyi, hxy]; ring
  have b1 : θy xi = 0 := by rw [hy.inv x xi hxi, hyx]; ring
  have b2 : θy yi = -yi := by rw [hy.inv y yi hyi, hyy]; linear_combination (-yi) * hyi
  simp only [map_add, hx', hy', hx.pow', hy.pow', hxx, hxy, hyx, hyy, a1, a2, b1, b2]
  unfold QQ
  linear_combination (0) * hxi + (0) * hyi + (0) * h2

set_option maxHeartbeats 0 in
theorem dec_PT (hx : IsDer θx) (hy : IsDer θy) (x xi y yi : A) (hxx : θx x = x) (hxy : θx y = 0)
    (hyx : θy x = 0) (hyy : θy y = y) (hxi : x * xi = 1) (hyi : y * yi = 1) (h2 : (2 : A) = 0) :
    NN x y * num x y * xi ^ 2 * yi ^ 4 = (QQ x y + x) ^ 2 + θx (xi * yi ^ 2 + xi * yi + xi + xi * y + xi * y ^ 2 + xi * y ^ 3 + xi * y ^ 4 + xi * y ^ 5 + x ^ 3 * yi ^ 2 + x ^ 3 * yi + x ^ 3 + x ^ 3 * y) + θy (yi + y + y ^ 3 + y ^ 5 + x ^ 4 * yi + x ^ 4 * y) := by
  have hx' : ∀ a b, θx (a * b) = a * θx b + θx a * b := hx
  have hy' : ∀ a b, θy (a * b) = a * θy b + θy a * b := hy
  have a1 : θx xi = -xi := by rw [hx.inv x xi hxi, hxx]; linear_combination (-xi) * hxi
  have a2 : θx yi = 0 := by rw [hx.inv y yi hyi, hxy]; ring
  have b1 : θy xi = 0 := by rw [hy.inv x xi hxi, hyx]; ring
  have b2 : θy yi = -yi := by rw [hy.inv y yi hyi, hyy]; linear_combination (-yi) * hyi
  simp only [map_add, hx', hy', hx.pow', hy.pow', hxx, hxy, hyx, hyy, a1, a2, b1, b2]
  unfold NN num QQ
  linear_combination (32*x^7*xi*y^4*yi^4 + 128*x^7*xi*y^3*yi^4 + 192*x^7*xi*y^2*yi^4 + 128*x^7*xi*y*yi^4 + 32*x^7*xi*yi^4 + 98*x^6*xi*y^5*yi^4 + 710*x^6*xi*y^4*yi^4 + 1798*x^6*xi*y^3*yi^4 + 2114*x^6*xi*y^2*yi^4 + 1184*x^6*xi*y*yi^4 + 256*x^6*xi*yi^4 + 32*x^6*y^4*yi^4 + 128*x^6*y^3*yi^4 + 192*x^6*y^2*yi^4 + 128*x^6*y*yi^4 + 32*x^6*yi^4 + 72*x^5*xi*y^6*yi^4 + 1217*x^5*xi*y^5*yi^4 + 5174*x^5*xi*y^4*yi^4 + 9835*x^5*xi*y^3*yi^4 + 9552*x^5*xi*y^2*yi^4 + 4642*x^5*xi*y*yi^4 + 896*x^5*xi*yi^4 + 98*x^5*y^5*yi^4 + 710*x^5*y^4*yi^4 + 1798*x^5*y^3*yi^4 + 2114*x^5*y^2*yi^4 + 1184*x^5*y*yi^4 + 256*x^5*yi^4 - 52*x^4*xi*y^7*yi^4 + 626*x^4*xi*y^6*yi^4 + 5891*x^4*xi*y^5*yi^4 + 18185*x^4*xi*y^4*yi^4 + 28033*x^4*xi*y^3*yi^4 + 23425*x^4*xi*y^2*yi^4 + 10156*x^4*xi*y*yi^4 + 1792*x^4*xi*yi^4 + 72*x^4*y^6*yi^4 + 1217*x^4*y^5*yi^4 + 5174*x^4*y^4*yi^4 + 9835*x^4*y^3*yi^4 + 9552*x^4*y^2*yi^4 + 4642*x^4*y*yi^4 + 896*x^4*yi^4 - 88*x^3*xi*y^8*yi^4 - 244*x^3*xi*y^7*yi^4 + 2213*x^3*xi*y^6*yi^4 + 14162*x^3*xi*y^5*yi^4 + 35005*x^3*xi*y^4*yi^4 + 46218*x^3*xi*y^3*yi^4 + 34396*x^3*xi*y^2*yi^4 + 13630*x^3*xi*y*yi^4 + 2240*x^3*xi*yi^4 - 52*x^3*y^7*yi^4 + 626*x^3*y^6*yi^4 + 5891*x^3*y^5*yi^4 + 18185*x^3*y^4*yi^4 + 28033*x^3*y^3*yi^4 + 23425*x^3*y^2*yi^4 + 10156*x^3*y*yi^4 + 1792*x^3*yi^4 - 30*x^2*xi*y^9*yi^4 - 280*x^2*xi*y^8*yi^4 - 434*x^2*xi*y^7*yi^4 + 3394*x^2*xi*y^6*yi^4 + 17740*x^2*xi*y^5*yi^4 + 38238*x^2*xi*y^4*yi^4 + 45476*x^2*xi*y^3*yi^4 + 31136*x^2*xi*y^2*yi^4 + 11528*x^2*xi*y*yi^4 + 1792*x^2*xi*yi^4 - 88*x^2*y^8*yi^4 - 244*x^2*y^7*yi^4 + 2213*x^2*y^6*yi^4 + 14162*x^2*y^5*yi^4 + 35005*x^2*y^4*yi^4 + 46218*x^2*y^3*yi^4 + 34396*x^2*y^2*yi^4 + 13630*x^2*y*yi^4 + 2240*x^2*yi^4 - 45*x*xi*y^9*yi^4 - 369*x*xi*y^8*yi^4 - 787*x*xi*y^7*yi^4 + 1566*x*xi*y^6*yi^4 + 10759*x*xi*y^5*yi^4 + 22927*x*xi*y^4*yi^4 + 26099*x*xi*y^3*yi^4 + 17020*x*xi*y^2*yi^4 + 6014*x*xi*y*yi^4 + 896*x*xi*yi^4 - 30*x*y^9*yi^4 - 280*x*y^8*yi^4 - 434*x*y^7*yi^4 + 3394*x*y^6*yi^4 + 17740*x*y^5*yi^4 + 38238*x*y^4*yi^4 + 45476*x*y^3*yi^4 + 31136*x*y^2*yi^4 + 11528*x*y*yi^4 + 1792*x*yi^4 - 45*xi*y^9*yi^4 - 385*xi*y^8*yi^4 - 1129*xi*y^7*yi^4 - 953*xi*y^6*yi^4 + 2101*xi*y^5*yi^4 + 6565*xi*y^4*yi^4 + 7925*xi*y^3*yi^4 + 5141*xi*y^2*yi^4 + 1772*xi*y*yi^4 + 256*xi*yi^4 - 45*y^9*yi^4 - 369*y^8*yi^4 - 787*y^7*yi^4 + 1566*y^6*yi^4 + 10759*y^5*yi^4 + 22927*y^4*yi^4 + 26099*y^3*yi^4 + 17020*y^2*yi^4 + 6014*y*yi^4 + 896*yi^4) * hxi + (32*x^6*y^3*yi^3 + 128*x^6*y^2*yi^3 + 32*x^6*y^2*yi^2 + 192*x^6*y*yi^3 + 128*x^6*y*yi^2 + 32*x^6*y*yi + 128*x^6*yi^3 + 192*x^6*yi^2 + 128*x^6*yi + 32*x^6 + 98*x^5*y^4*yi^3 + 710*x^5*y^3*yi^3 + 98*x^5*y^3*yi^2 + 1798*x^5*y^2*yi^3 + 710*x^5*y^2*yi^2 + 98*x^5*y^2*yi + 2114*x^5*y*yi^3 + 1798*x^5*y*yi^2 + 710*x^5*y*yi + 98*x^5*y + 1184*x^5*yi^3 + 2114*x^5*yi^2 + 1798*x^5*yi + 710*x^5 + 72*x^4*y^5*yi^3 + 1217*x^4*y^4*yi^3 + 72*x^4*y^4*yi^2 + 5174*x^4*y^3*yi^3 + 1217*x^4*y^3*yi^2 + 72*x^4*y^3*yi + 9835*x^4*y^2*yi^3 + 5174*x^4*y^2*yi^2 + 1217*x^4*y^2*yi + 72*x^4*y^2 + 9552*x^4*y*yi^3 + 9835*x^4*y*yi^2 + 5174*x^4*y*yi + 1217*x^4*y + 4642*x^4*yi^3 + 9552*x^4*yi^2 + 9835*x^4*yi + 5174*x^4 - 52*x^3*y^6*yi^3 + 626*x^3*y^5*yi^3 - 52*x^3*y^5*yi^2 + 5891*x^3*y^4*yi^3 + 626*x^3*y^4*yi^2 - 52*x^3*y^4*yi + 18185*x^3*y^3*yi^3 + 5891*x^3*y^3*yi^2 + 626*x^3*y^3*yi - 52*x^3*y^3 + 28033*x^3*y^2*yi^3 + 18185*x^3*y^2*yi^2 + 5891*x^3*y^2*yi + 626*x^3*y^2 + 23425*x^3*y*yi^3 + 28033*x^3*y*yi^2 + 18185*x^3*y*yi + 5891*x^3*y + 10156*x^3*yi^3 + 23425*x^3*yi^2 + 28033*x^3*yi + 18185*x^3 - 88*x^2*y^7*yi^3 - 244*x^2*y^6*yi^3 - 88*x^2*y^6*yi^2 + 2213*x^2*y^5*yi^3 - 244*x^2*y^5*yi^2 - 88*x^2*y^5*yi + 14162*x^2*y^4*yi^3 + 2213*x^2*y^4*yi^2 - 244*x^2*y^4*yi - 88*x^2*y^4 + 35005*x^2*y^3*yi^3 + 14162*x^2*y^3*yi^2 + 2213*x^2*y^3*yi - 244*x^2*y^3 + 46218*x^2*y^2*yi^3 + 35005*x^2*y^2*yi^2 + 14162*x^2*y^2*yi + 2213*x^2*y^2 + 34396*x^2*y*yi^3 + 46218*x^2*y*yi^2 + 35005*x^2*y*yi + 14162*x^2*y + 13630*x^2*yi^3 + 34396*x^2*yi^2 + 46218*x^2*yi + 35005*x^2 - 30*x*y^8*yi^3 - 280*x*y^7*yi^3 - 30*x*y^7*yi^2 - 434*x*y^6*yi^3 - 280*x*y^6*yi^2 - 30*x*y^6*yi + 3394*x*y^5*yi^3 - 434*x*y^5*yi^2 - 280*x*y^5*yi - 30*x*y^5 + 17740*x*y^4*yi^3 + 3394*x*y^4*yi^2 - 434*x*y^4*yi - 280*x*y^4 + 38238*x*y^3*yi^3 + 17740*x*y^3*yi^2 + 3394*x*y^3*yi - 434*x*y^3 + 45476*x*y^2*yi^3 + 38238*x*y^2*yi^2 + 17740*x*y^2*yi + 3394*x*y^2 + 31136*x*y*yi^3 + 45476*x*y*yi^2 + 38238*x*y*yi + 17740*x*y + 11528*x*yi^3 + 31136*x*yi^2 + 45476*x*yi + 38238*x - 30*xi^2*y^8*yi^3 - 208*xi^2*y^7*yi^3 - 30*xi^2*y^7*yi^2 - 584*xi^2*y^6*yi^3 - 208*xi^2*y^6*yi^2 - 30*xi^2*y^6*yi - 784*xi^2*y^5*yi^3 - 584*xi^2*y^5*yi^2 - 208*xi^2*y^5*yi - 30*xi^2*y^5 - 308*xi^2*y^4*yi^3 - 784*xi^2*y^4*yi^2 - 584*xi^2*y^4*yi - 208*xi^2*y^4 + 560*xi^2*y^3*yi^3 - 308*xi^2*y^3*yi^2 - 784*xi^2*y^3*yi - 584*xi^2*y^3 + 952*xi^2*y^2*yi^3 + 560*xi^2*y^2*yi^2 - 308*xi^2*y^2*yi - 784*xi^2*y^2 + 656*xi^2*y*yi^3 + 952*xi^2*y*yi^2 + 560*xi^2*y*yi - 308*xi^2*y + 226*xi^2*yi^3 + 656*xi^2*yi^2 + 952*xi^2*yi + 560*xi^2 - 45*xi*y^8*yi^3 - 385*xi*y^7*yi^3 - 45*xi*y^7*yi^2 - 1129*xi*y^6*yi^3 - 385*xi*y^6*yi^2 - 45*xi*y^6*yi - 953*xi*y^5*yi^3 - 1129*xi*y^5*yi^2 - 385*xi*y^5*yi - 45*xi*y^5 + 2101*xi*y^4*yi^3 - 953*xi*y^4*yi^2 - 1129*xi*y^4*yi - 385*xi*y^4 + 6565*xi*y^3*yi^3 + 2101*xi*y^3*yi^2 - 953*xi*y^3*yi - 1129*xi*y^3 + 7925*xi*y^2*yi^3 + 6565*xi*y^2*yi^2 + 2101*xi*y^2*yi - 953*xi*y^2 + 5141*xi*y*yi^3 + 7925*xi*y*yi^2 + 6565*xi*y*yi + 2101*xi*y + 1772*xi*yi^3 + 5141*xi*yi^2 + 7925*xi*yi + 6565*xi - 45*y^8*yi^3 - 369*y^7*yi^3 - 45*y^7*yi^2 - 787*y^6*yi^3 - 369*y^6*yi^2 - 45*y^6*yi + 1566*y^5*yi^3 - 787*y^5*yi^2 - 369*y^5*yi - 45*y^5 + 10759*y^4*yi^3 + 1566*y^4*yi^2 - 787*y^4*yi - 369*y^4 + 22927*y^3*yi^3 + 10759*y^3*yi^2 + 1566*y^3*yi - 787*y^3 + 26099*y^2*yi^3 + 22927*y^2*yi^2 + 10759*y^2*yi + 1566*y^2 + 17020*y*yi^3 + 26099*y*yi^2 + 22927*y*yi + 10759*y + 6014*yi^3 + 17020*yi^2 + 26099*yi + 22927) * hyi + (16*x^6*yi^4 + 64*x^6*yi^3 + 96*x^6*yi^2 + 64*x^6*yi + 16*x^6 + 49*x^5*y + 128*x^5*yi^4 + 592*x^5*yi^3 + 1057*x^5*yi^2 + 899*x^5*yi + 355*x^5 + 36*x^4*y^2 + 608*x^4*y + 448*x^4*yi^4 + 2321*x^4*yi^3 + 4776*x^4*yi^2 + 4918*x^4*yi + 2587*x^4 - 26*x^3*y^3 + 313*x^3*y^2 + 2944*x^3*y + 896*x^3*yi^4 + 5078*x^3*yi^3 + 11711*x^3*yi^2 + 14015*x^3*yi + 9091*x^3 - 44*x^2*y^4 - 122*x^2*y^3 + 1106*x^2*y^2 + 7080*x^2*y + 1120*x^2*yi^4 + 6815*x^2*yi^3 + 17198*x^2*yi^2 + 23109*x^2*yi + 17502*x^2 - 15*x*y^5 - 140*x*y^4 - 218*x*y^3 + 1696*x*y^2 + 8869*x*y + 896*x*yi^4 + 5764*x*yi^3 + 15568*x*yi^2 + 22738*x*yi + 19118*x - 15*xi^2*y^5 - 104*xi^2*y^4 - 292*xi^2*y^3 - 392*xi^2*y^2 - 154*xi^2*y + 16*xi^2*yi^4 + 113*xi^2*yi^3 + 328*xi^2*yi^2 + 476*xi^2*yi + 280*xi^2 - 22*xi*y^5 - 192*xi*y^4 - 564*xi*y^3 - 476*xi*y^2 + 1051*xi*y + 128*xi*yi^4 + 886*xi*yi^3 + 2571*xi*yi^2 + 3963*xi*yi + 3283*xi - 25*y^5 - 185*y^4 - 395*y^3 + 782*y^2 + 5379*y + 448*yi^4 + 3007*yi^3 + 8510*yi^2 + 13050*yi + 11463) * h2

set_option maxHeartbeats 0 in
theorem dec_PH (hx : IsDer θx) (hy : IsDer θy) (x xi y yi : A) (hxx : θx x = x) (hxy : θx y = 0)
    (hyx : θy x = 0) (hyy : θy y = y) (hxi : x * xi = 1) (hyi : y * yi = 1) (h2 : (2 : A) = 0) :
    NN x y * xi * yi * ((QQ x y + x) * QQ x y) = (QQ x y + x) ^ 2 + θx (xi * yi + xi * y + xi * y ^ 3 + xi * y ^ 5 + x * yi + x + x * y ^ 3 + x * y ^ 4 + x ^ 3 + x ^ 3 * y ^ 2) + θy (yi + y + y ^ 3 + y ^ 5 + x ^ 2 * yi + x ^ 2 * y ^ 3) := by
  have hx' : ∀ a b, θx (a * b) = a * θx b + θx a * b := hx
  have hy' : ∀ a b, θy (a * b) = a * θy b + θy a * b := hy
  have a1 : θx xi = -xi := by rw [hx.inv x xi hxi, hxx]; linear_combination (-xi) * hxi
  have a2 : θx yi = 0 := by rw [hx.inv y yi hyi, hxy]; ring
  have b1 : θy xi = 0 := by rw [hy.inv x xi hxi, hyx]; ring
  have b2 : θy yi = -yi := by rw [hy.inv y yi hyi, hyy]; linear_combination (-yi) * hyi
  simp only [map_add, hx', hy', hx.pow', hy.pow', hxx, hxy, hyx, hyy, a1, a2, b1, b2]
  unfold NN QQ
  linear_combination (x^3*y^3*yi + 2*x^3*y^2*yi + x^3*y*yi + 3*x^2*y^4*yi + 7*x^2*y^3*yi + 8*x^2*y^2*yi + 5*x^2*y*yi + x^2*yi + 3*x*y^5*yi + 9*x*y^4*yi + 14*x*y^3*yi + 14*x*y^2*yi + 9*x*y*yi + 3*x*yi + y^6*yi + 5*y^5*yi + 9*y^4*yi + 12*y^3*yi + 11*y^2*yi + 7*y*yi + 3*yi) * hxi + (x^3*y^2 + 2*x^3*y + x^3 + 3*x^2*y^3 + 7*x^2*y^2 + 8*x^2*y + 5*x^2 + 3*x*y^4 + 9*x*y^3 + 14*x*y^2 + 14*x*y + 9*x + xi*y^5 + 2*xi*y^4 + 3*xi*y^3 + 4*xi*y^2 + 3*xi*y + 2*xi + y^5 + 5*y^4 + 9*y^3 + 12*y^2 + 11*y + 7) * hyi + (-x^3*y^2 + x^3*y - x^3 + 3*x^2*y^2 + 3*x^2*y + x^2*yi + 2*x^2 + x*y^4 + 3*x*y^3 + 6*x*y^2 + 6*x*y + x*yi + 3*x + xi*y^5 + xi*y^4 + 2*xi*y^3 + 2*xi*y^2 + 2*xi*y + xi*yi + xi - 2*y^5 + 2*y^4 + 3*y^3 + 5*y^2 + 5*y + 2*yi + 3) * h2


lemma IsDer.sq_zero {D : A →+ A} (hD : IsDer D) (h2 : (2 : A) = 0) (F : A) : D (F ^ 2) = 0 := by
  rw [hD.pow' F 2]
  simp only [Nat.cast_ofNat, h2, zero_mul]

lemma dec_scale (hx : IsDer θx) (hy : IsDer θy) (h2 : (2 : A) = 0) (Qi : A) {g C Rx Ry : A}
    (hdec : g = C ^ 2 + θx Rx + θy Ry) :
    g * Qi ^ 2 = (C * Qi) ^ 2 + θx (Rx * Qi ^ 2) + θy (Ry * Qi ^ 2) := by
  have hx' : ∀ a b, θx (a * b) = a * θx b + θx a * b := hx
  have hy' : ∀ a b, θy (a * b) = a * θy b + θy a * b := hy
  rw [hx', hy', hx.sq_zero h2, hy.sq_zero h2, hdec]
  ring

lemma ct_sq_mul {K : Type*} [AddCommGroup K] (hx : IsDer θx) (hy : IsDer θy) (h2 : (2 : A) = 0) (CT : A →+ K)
    (hcx : ∀ f, CT (θx f) = 0) (hcy : ∀ f, CT (θy f) = 0) (F f S : A)
    (hf : ∃ U V, f = S ^ 2 + θx U + θy V) : CT (F ^ 2 * f) = CT ((F * S) ^ 2) := by
  obtain ⟨U, V, hf⟩ := hf
  have hx' : ∀ a b, θx (a * b) = a * θx b + θx a * b := hx
  have hy' : ∀ a b, θy (a * b) = a * θy b + θy a * b := hy
  have e : F ^ 2 * f = (F * S) ^ 2 + θx (F ^ 2 * U) + θy (F ^ 2 * V) := by
    rw [hx', hy', hx.sq_zero h2, hy.sq_zero h2, hf]; ring
  rw [e, map_add, map_add, hcx, hcy, add_zero, add_zero]

theorem ct_all_one (hx : IsDer θx) (hy : IsDer θy) (h2 : (2 : A) = 0) (CT : A →+ ZMod 2)
    (hcx : ∀ f, CT (θx f) = 0) (hcy : ∀ f, CT (θy f) = 0) (hsq : ∀ F, CT (F ^ 2) = CT F) (h1 : CT 1 = 1)
    (P T H : A) (dP : ∃ U V, P = 1 ^ 2 + θx U + θy V) (dT : ∃ U V, T = 1 ^ 2 + θx U + θy V)
    (dH : ∃ U V, H = 1 ^ 2 + θx U + θy V) (dPT : ∃ U V, P * T = H ^ 2 + θx U + θy V)
    (dPH : ∃ U V, P * H = H ^ 2 + θx U + θy V) : ∀ m, CT (P ^ m * T) = 1 := by
  have sq := ct_sq_mul hx hy h2 CT hcx hcy
  have cP : ∀ k, CT (P ^ k) = 1 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
      · rcases Nat.eq_zero_or_pos j with rfl | hj
        · simpa using h1
        · rw [show P ^ (2 * j) = (P ^ j) ^ 2 by ring, hsq]
          exact ih j (by omega)
      · rw [show P ^ (2 * j + 1) = (P ^ j) ^ 2 * P by ring, sq _ _ _ dP, mul_one, hsq]
        exact ih j (by omega)
  have cH : ∀ k, CT (P ^ k * H) = 1 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
      · rw [show P ^ (2 * j) * H = (P ^ j) ^ 2 * H by ring, sq _ _ _ dH, mul_one, hsq]
        exact cP j
      · rw [show P ^ (2 * j + 1) * H = (P ^ j) ^ 2 * (P * H) by ring, sq _ _ _ dPH, hsq]
        exact ih j (by omega)
  intro m
  rcases Nat.even_or_odd' m with ⟨j, rfl | rfl⟩
  · rw [show P ^ (2 * j) * T = (P ^ j) ^ 2 * T by ring, sq _ _ _ dT, mul_one, hsq]
    exact cP j
  · rw [show P ^ (2 * j + 1) * T = (P ^ j) ^ 2 * (P * T) by ring, sq _ _ _ dPT, hsq]
    exact cH j

end Char2

section Char2b

variable {A : Type*} [CommRing A]

set_option maxHeartbeats 0 in
theorem E_char2 (x y : A) (h2 : (2 : A) = 0) : Frho x y * Fsig x y = x * y ^ 3 * QQ x y ^ 2 := by
  unfold Frho Fsig QQ
  linear_combination (128*x^6*y^3 + 384*x^6*y^2 + 384*x^6*y + 128*x^6 + 464*x^5*y^4 + 2208*x^5*y^3 + 3792*x^5*y^2 + 2816*x^5*y + 768*x^5 + 624*x^4*y^5 + 4296*x^4*y^4 + 11160*x^4*y^3 + 13840*x^4*y^2 + 8272*x^4*y + 1920*x^4 + 368*x^3*y^6 + 3656*x^3*y^5 + 13666*x^3*y^4 + 25330*x^3*y^3 + 25000*x^3*y^2 + 12608*x^3*y + 2560*x^3 + 80*x^2*y^7 + 1336*x^2*y^6 + 7396*x^2*y^5 + 19804*x^2*y^4 + 29122*x^2*y^3 + 24128*x^2*y^2 + 10592*x^2*y + 1920*x^2 + 152*x*y^7 + 1562*x*y^6 + 6322*x*y^5 + 13490*x*y^4 + 16632*x*y^3 + 11960*x*y^2 + 4672*x*y + 768*x + 80*y^7 + 608*y^6 + 1968*y^5 + 3520*y^4 + 3760*y^3 + 2400*y^2 + 848*y + 128) * h2

theorem NN_map {B : Type*} [CommRing B] (φ : A →+* B) (x y : A) : φ (NN x y) = NN (φ x) (φ y) := by
  unfold NN
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_one, map_neg]

theorem num_map {B : Type*} [CommRing B] (φ : A →+* B) (x y : A) : φ (num x y) = num (φ x) (φ y) := by
  unfold num
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_one, map_neg]

theorem Frho_map {B : Type*} [CommRing B] (φ : A →+* B) (x y : A) : φ (Frho x y) = Frho (φ x) (φ y) := by
  unfold Frho
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_one, map_neg]

theorem Fsig_map {B : Type*} [CommRing B] (φ : A →+* B) (x y : A) : φ (Fsig x y) = Fsig (φ x) (φ y) := by
  unfold Fsig
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_one, map_neg]

end Char2b

section Char2c

set_option maxRecDepth 100000 in
theorem L_mod2_gen {A : Type*} [CommRing A] {θx θy : A →+ A} (hX : IsDer θx) (hY : IsDer θy)
    (h2 : (2 : A) = 0) (CT2 : A →+ ZMod 2) (hcx : ∀ f, CT2 (θx f) = 0) (hcy : ∀ f, CT2 (θy f) = 0)
    (hsq : ∀ F, CT2 (F ^ 2) = CT2 F) (h1 : CT2 1 = 1)
    (x xi y yi Ei : A) (rx : x * xi = 1) (ry : y * yi = 1)
    (dxx : θx x = x) (dxy : θx y = 0) (dyx : θy x = 0) (dyy : θy y = y)
    (hQu : ∃ Qi, QQ x y * Qi = 1) (hE : Frho x y * Fsig x y * Ei = 1) (m : ℕ) :
    CT2 ((NN x y * xi * yi) ^ m * (num x y * Ei)) = 1 := by
  obtain ⟨Qi, hQ⟩ := hQu
  have hEi : Ei = xi * yi ^ 3 * Qi ^ 2 := by
    have e := E_char2 x y h2
    rw [e] at hE
    linear_combination (xi * yi ^ 3 * Qi ^ 2) * hE - Ei * rx - Ei * (x * xi) * (1 + y * yi + (y * yi) ^ 2) * ry
      - Ei * (x * xi) * (y * yi) ^ 3 * (1 + QQ x y * Qi) * hQ
  have dP : ∃ U V, NN x y * xi * yi = 1 ^ 2 + θx U + θy V :=
    ⟨_, _, dec_P hX hY x xi y yi dxx dxy dyx dyy rx ry h2⟩
  have dT : ∃ U V, num x y * (xi * yi ^ 3 * Qi ^ 2) = 1 ^ 2 + θx U + θy V := by
    have d := dec_scale hX hY h2 Qi (dec_T hX hY x xi y yi dxx dxy dyx dyy rx ry h2)
    rw [hQ] at d
    exact ⟨_, _, (by ring : num x y * (xi * yi ^ 3 * Qi ^ 2) = num x y * xi * yi ^ 3 * Qi ^ 2).trans d⟩
  have eH : 1 + x * Qi = (QQ x y + x) * QQ x y * Qi ^ 2 := by
    linear_combination (-(QQ x y * Qi + 1 + x * Qi)) * hQ
  have dH : ∃ U V, 1 + x * Qi = 1 ^ 2 + θx U + θy V := by
    have d := dec_scale hX hY h2 Qi (dec_H hX hY x xi y yi dxx dxy dyx dyy rx ry h2)
    rw [hQ] at d
    exact ⟨_, _, eH.trans d⟩
  have eH2 : (QQ x y + x) * Qi = 1 + x * Qi := by linear_combination hQ
  have dPT : ∃ U V, NN x y * xi * yi * (num x y * (xi * yi ^ 3 * Qi ^ 2))
      = (1 + x * Qi) ^ 2 + θx U + θy V := by
    have d := dec_scale hX hY h2 Qi (dec_PT hX hY x xi y yi dxx dxy dyx dyy rx ry h2)
    rw [eH2] at d
    exact ⟨_, _, (by ring : NN x y * xi * yi * (num x y * (xi * yi ^ 3 * Qi ^ 2))
      = NN x y * num x y * xi ^ 2 * yi ^ 4 * Qi ^ 2).trans d⟩
  have dPH : ∃ U V, NN x y * xi * yi * (1 + x * Qi)
      = (1 + x * Qi) ^ 2 + θx U + θy V := by
    have d := dec_scale hX hY h2 Qi (dec_PH hX hY x xi y yi dxx dxy dyx dyy rx ry h2)
    rw [eH2] at d
    exact ⟨_, _, (by rw [eH]; ring : NN x y * xi * yi * (1 + x * Qi)
      = NN x y * xi * yi * ((QQ x y + x) * QQ x y) * Qi ^ 2).trans d⟩
  rw [hEi]
  exact ct_all_one hX hY h2 CT2 hcx hcy hsq h1 _ _ _ dP dT dH dPT dPH m


end Char2c

section Inst2Mod2

open HahnSeries

variable {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]

lemma hΓD : ∀ g : ℤᵒᵈ, g + g = 0 → g = 0 := by
  intro g h
  have h' : OrderDual.ofDual g + OrderDual.ofDual g = 0 := h
  have : OrderDual.ofDual g = 0 := by omega
  exact this

lemma two_Ex2 : (2 : Ex Γ (ZMod 2)) = 0 := by
  calc (2 : Ex Γ (ZMod 2)) = algebraMap (ZMod 2) (Ex Γ (ZMod 2)) 2 := (map_ofNat _ 2).symm
    _ = 0 := by rw [show (2 : ZMod 2) = 0 from rfl, map_zero]

lemma two_inner2 : (2 : HahnSeries ℤ (ZMod 2)) = 0 := by
  calc (2 : HahnSeries ℤ (ZMod 2)) = algebraMap (ZMod 2) (HahnSeries ℤ (ZMod 2)) 2 := (map_ofNat _ 2).symm
    _ = 0 := by rw [show (2 : ZMod 2) = 0 from rfl, map_zero]

lemma CT2_sq (hΓ : ∀ g : Γ, g + g = 0 → g = 0) (F : Ex Γ (ZMod 2)) :
    CT Γ (ZMod 2) (F ^ 2) = CT Γ (ZMod 2) F := by
  show ((F ^ 2).coeff 0).coeff 0 = (F.coeff 0).coeff 0
  rw [pow_two, coeff_sq_zero two_inner2 hΓ, coeff_sq_zero (by rfl) (fun g h => by omega)]
  generalize (F.coeff 0).coeff 0 = c
  revert c
  decide

lemma CT2_one : CT Γ (ZMod 2) (1 : Ex Γ (ZMod 2)) = 1 := by
  show ((1 : Ex Γ (ZMod 2)).coeff 0).coeff 0 = 1
  simp

set_option maxRecDepth 100000 in
lemma Q_unit2_gen (g1 : Γ) (hg : 0 < -g1) :
    ∃ Qi : Ex Γ (ZMod 2), QQ (xx Γ (ZMod 2)) (yy Γ (ZMod 2) g1) * Qi = 1 := by
  have hxS : xx Γ (ZMod 2) ∈ S0 Γ (HahnSeries ℤ (ZMod 2)) := C_mem_S0 _
  have hyiS : yyi Γ (ZMod 2) g1 ∈ S0 Γ (HahnSeries ℤ (ZMod 2)) :=
    single_mem_S0 _ hg.le (1 : HahnSeries ℤ (ZMod 2))
  have ry := yy_mul_yyi (K := ZMod 2) g1
  have hC1 : (HahnSeries.C (1 : HahnSeries ℤ (ZMod 2)) : Ex Γ (ZMod 2)) = 1 := map_one _
  have hQu : IsUnit (QQ (xx Γ (ZMod 2)) (yy Γ (ZMod 2) g1) * yyi Γ (ZMod 2) g1 ^ 2) := by
    refine unit_of_lead _ 1 1 (mul_one 1)
      (yyi Γ (ZMod 2) g1 * (xx Γ (ZMod 2) + yyi Γ (ZMod 2) g1)) ?_ ?_
    · rw [QQ, hC1]
      linear_combination (xx Γ (ZMod 2) * yyi Γ (ZMod 2) g1 + yy Γ (ZMod 2) g1 * yyi Γ (ZMod 2) g1 + 1) * ry
    · rw [hC1, one_mul, yyi]
      exact pos_single_mul _ hg _ ((S0 Γ (HahnSeries ℤ (ZMod 2))).add_mem hxS hyiS)
  exact (isUnit_of_mul_isUnit_left hQu).exists_right_inv

set_option maxRecDepth 100000 in
theorem L_mod2 (hΓ : ∀ g : Γ, g + g = 0 → g = 0) (ψ : Γ →+ ℤ) (g1 : Γ) (h1 : ψ g1 = 1) (hg : 0 < -g1)
    (Ei : Ex Γ (ZMod 2))
    (hE : Frho (xx Γ (ZMod 2)) (yy Γ (ZMod 2) g1) * Fsig (xx Γ (ZMod 2)) (yy Γ (ZMod 2) g1) * Ei = 1) (m : ℕ) :
    CT Γ (ZMod 2) ((NN (xx Γ (ZMod 2)) (yy Γ (ZMod 2) g1) * xxi Γ (ZMod 2) * yyi Γ (ZMod 2) g1) ^ m
      * (num (xx Γ (ZMod 2)) (yy Γ (ZMod 2) g1) * Ei)) = 1 :=
  L_mod2_gen isDer_thx (isDer_thy ψ) two_Ex2 (CT Γ (ZMod 2)) CT_thx (CT_thy ψ) (CT2_sq hΓ) CT2_one
    _ _ _ _ Ei xx_mul_xxi (yy_mul_yyi _) thx_xx (thx_yy _) (thy_xx ψ) (thy_yy ψ _ h1) (Q_unit2_gen g1 hg) hE m

end Inst2Mod2

section Reduction

open HahnSeries

variable {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
variable {K K' : Type*} [CommRing K] [CommRing K']

/-- Coefficientwise reduction on the expansion ring. -/
noncomputable def rho (φ : K →+* K') : Ex Γ K →+* Ex Γ K' := mapR (mapR φ)

lemma rho_C (φ : K →+* K') (c : HahnSeries ℤ K) :
    rho φ (HahnSeries.C c : Ex Γ K) = HahnSeries.C (mapR φ c) := by
  rw [rho, C_eq_single', C_eq_single', mapR_single]

lemma rho_xx (φ : K →+* K') : rho φ (xx Γ K) = xx Γ K' := by
  rw [xx, xx, rho_C, mapR_single, map_one]

lemma rho_xxi (φ : K →+* K') : rho φ (xxi Γ K) = xxi Γ K' := by
  rw [xxi, xxi, rho_C, mapR_single, map_one]

lemma rho_yy (φ : K →+* K') (g : Γ) : rho φ (yy Γ K g) = yy Γ K' g := by
  rw [yy, yy, rho, mapR_single, map_one]

lemma rho_yyi (φ : K →+* K') (g : Γ) : rho φ (yyi Γ K g) = yyi Γ K' g := by
  rw [yyi, yyi, rho, mapR_single, map_one]

lemma CT_rho (φ : K →+* K') (f : Ex Γ K) : CT Γ K' (rho φ f) = φ (CT Γ K f) := by
  show ((rho φ f).coeff 0).coeff 0 = φ ((f.coeff 0).coeff 0)
  rw [rho, mapR_coeff, mapR_coeff]

set_option maxRecDepth 100000 in
/-- The formula, together with the reduction of `L0` along `φ`. -/
theorem formula_red (φ : K →+* K') (g1 : Γ) (ψ : Γ →+ ℤ) (h1 : ψ g1 = 1) (Ei : Ex Γ K)
    (hE : Frho (xx Γ K) (yy Γ K g1) * Fsig (xx Γ K) (yy Γ K g1) * Ei = 1) (m : ℕ) :
    ∃ L0 L1 : K, (4 : K) * (WW (m + 1) : K) = 4 * ((m : K) + 1) * (-(cc (m + 1) : K) * L0 + 20 * (cc m : K) * L1)
      ∧ φ L0 = CT Γ K' ((NN (xx Γ K') (yy Γ K' g1) * xxi Γ K' * yyi Γ K' g1) ^ m
          * (num (xx Γ K') (yy Γ K' g1) * rho φ Ei))
      ∧ Frho (xx Γ K') (yy Γ K' g1) * Fsig (xx Γ K') (yy Γ K' g1) * rho φ Ei = 1 := by
  refine ⟨_, _, formula ψ g1 h1 Ei hE m, ?_, ?_⟩
  · rw [← CT_rho]
    congr 1
    rw [map_mul (rho φ (Γ := Γ)), map_pow (rho φ (Γ := Γ)), map_mul (rho φ (Γ := Γ)), map_mul (rho φ (Γ := Γ)),
      map_mul (rho φ (Γ := Γ)), NN_map, num_map, rho_xx, rho_yy, rho_xxi, rho_yyi]
  · have h := congrArg (rho φ (Γ := Γ)) hE
    have eF := Frho_map (rho φ (Γ := Γ)) (xx Γ K) (yy Γ K g1)
    have eS := Fsig_map (rho φ (Γ := Γ)) (xx Γ K) (yy Γ K g1)
    rw [rho_xx, rho_yy] at eF eS
    rw [map_mul (rho φ (Γ := Γ)), map_mul (rho φ (Γ := Γ)), map_one (rho φ (Γ := Γ))] at h
    calc Frho (xx Γ K') (yy Γ K' g1) * Fsig (xx Γ K') (yy Γ K' g1) * rho φ Ei
        = rho φ (Frho (xx Γ K) (yy Γ K g1)) * rho φ (Fsig (xx Γ K) (yy Γ K g1)) * rho φ Ei := by
          rw [← eF, ← eS]
      _ = 1 := h

end Reduction

section FormulaTwo

set_option maxRecDepth 100000 in
/-- Instance 2 with the parity of `L0`. -/
theorem formula_ex2 (M : ℕ) (hM : M ≠ 0) (m : ℕ) :
    ∃ L0 L1 : ZMod (2 ^ M), (4 : ZMod (2 ^ M)) * (WW (m + 1) : ZMod (2 ^ M))
        = 4 * ((m : ZMod (2 ^ M)) + 1) * (-(cc (m + 1) : ZMod (2 ^ M)) * L0 + 20 * (cc m : ZMod (2 ^ M)) * L1)
      ∧ ZMod.castHom (dvd_pow_self 2 hM) (ZMod 2) L0 = 1 := by
  obtain ⟨Ei, hE⟩ := unit_inst2 M
  obtain ⟨L0, L1, F, hL, hE2⟩ := formula_red (ZMod.castHom (dvd_pow_self 2 hM) (ZMod 2)) (OrderDual.toDual 1) phiD
    phiD_one Ei hE m
  have hg : (0 : ℤᵒᵈ) < -OrderDual.toDual 1 := by
    show OrderDual.toDual (0 : ℤ) < OrderDual.toDual (-1 : ℤ)
    exact OrderDual.toDual_lt_toDual.2 (by norm_num)
  exact ⟨L0, L1, F, hL.trans (L_mod2 hΓD phiD (OrderDual.toDual 1) phiD_one hg _ hE2 m)⟩

end FormulaTwo

section Part2

open OMA.S_oeis_a329478 Polynomial

lemma ds_rec (k : ℕ) (hk : 0 < k) : (Nat.digits 2 k).sum = k % 2 + (Nat.digits 2 (k / 2)).sum := by
  rw [Nat.digits_def' (by norm_num) hk, List.sum_cons]

lemma ds_two_mul (k : ℕ) : (Nat.digits 2 (2 * k)).sum = (Nat.digits 2 k).sum := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  rw [ds_rec (2 * k) (by omega), show 2 * k % 2 = 0 by omega, show 2 * k / 2 = k by omega, zero_add]

lemma ds_pos (k : ℕ) (hk : 0 < k) : 1 ≤ (Nat.digits 2 k).sum := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rw [ds_rec k hk]
    by_cases h : k % 2 = 1
    · omega
    · have := ih (k / 2) (by omega) (by omega)
      omega

lemma ds_one_iff (k : ℕ) (hk : 0 < k) : (Nat.digits 2 k).sum = 1 ↔ ∃ i : ℕ, k = 2 ^ i := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rw [ds_rec k hk]
    rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
    · have hj : 0 < j := by omega
      rw [show 2 * j % 2 = 0 by omega, show 2 * j / 2 = j by omega, zero_add, ih j (by omega) hj]
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨i + 1, by ring⟩
      · rintro ⟨i, hi⟩
        cases i with
        | zero => (simp at hi) <;> omega
        | succ i => exact ⟨i, by rw [pow_succ] at hi; omega⟩
    · rw [show (2 * j + 1) % 2 = 1 by omega, show (2 * j + 1) / 2 = j by omega]
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · simp only [Nat.digits_zero, List.sum_nil, add_zero]
        exact ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by simp⟩
      · have := ds_pos j hj
        constructor
        · intro h; omega
        · rintro ⟨i, hi⟩
          exfalso
          cases i with
          | zero => (simp at hi) <;> omega
          | succ i => rw [pow_succ] at hi; omega

lemma v2_cb (k : ℕ) : padicValNat 2 k.centralBinom = (Nat.digits 2 k).sum := by
  have h := sub_one_mul_padicValNat_choose_eq_sub_sum_digits (p := 2) (k := k) (n := 2 * k) (by omega)
  rw [show 2 * k - k = k by omega, ds_two_mul, ← Nat.centralBinom_eq_two_mul_choose] at h
  rw [show (2 - 1 : ℕ) = 1 from rfl, one_mul] at h
  omega

open Classical in
lemma cb_mod4 (k : ℕ) (hk : 0 < k) :
    (k.centralBinom : ZMod 4) = if (∃ i : ℕ, k = 2 ^ i) then 2 else 0 := by
  have hv := v2_cb k
  have hne := Nat.centralBinom_ne_zero k
  have hpos := ds_pos k hk
  split_ifs with hP
  · have h1 := (ds_one_iff k hk).2 hP
    have d2 : 2 ^ 1 ∣ k.centralBinom := (padicValNat_dvd_iff_le hne).2 (by omega)
    have d4 : ¬ 2 ^ 2 ∣ k.centralBinom := fun h => by
      have := (padicValNat_dvd_iff_le hne).1 h
      omega
    have hm : k.centralBinom % 4 = 2 := by
      norm_num at d2 d4
      omega
    rw [← ZMod.natCast_mod, hm]
    rfl
  · have h1 : (Nat.digits 2 k).sum ≠ 1 := fun h => hP ((ds_one_iff k hk).1 h)
    have d4 : 2 ^ 2 ∣ k.centralBinom := (padicValNat_dvd_iff_le hne).2 (by omega)
    exact (ZMod.natCast_eq_zero_iff _ 4).2 (by simpa using d4)

open Classical in
lemma t_mod4 (n : ℕ) (hn : 0 < n) :
    ((t n : ℤ) : ZMod 4) = if (∃ j : ℕ, 1 ≤ j ∧ n = 2 ^ j) then 2 else 0 := by
  have h4 : (4 : Polynomial (ZMod 4)) = 0 := by
    rw [show (4 : Polynomial (ZMod 4)) = Polynomial.C 4 from (map_ofNat Polynomial.C 4).symm]
    rw [show (4 : ZMod 4) = 0 from rfl, map_zero]
  have hF : (Polynomial.X ^ 2 + 4 * Polynomial.X - 1 : Polynomial (ZMod 4))
      = Polynomial.expand (ZMod 4) 2 (Polynomial.X + Polynomial.C (-1)) := by
    rw [map_add, Polynomial.expand_X, Polynomial.expand_C, h4, zero_mul, add_zero, map_neg, map_one,
      sub_eq_add_neg]
  have e : ((t n : ℤ) : ZMod 4) = (Polynomial.expand (ZMod 4) 2 ((Polynomial.X + Polynomial.C (-1)) ^ n)).coeff n := by
    rw [t, show (((((Polynomial.X ^ 2 + 4 * Polynomial.X - 1 : Polynomial ℤ) ^ n).coeff n : ℤ)) : ZMod 4)
        = Int.castRingHom (ZMod 4) (((Polynomial.X ^ 2 + 4 * Polynomial.X - 1 : Polynomial ℤ) ^ n).coeff n) from rfl,
      ← Polynomial.coeff_map, Polynomial.map_pow]
    simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_one, Polynomial.map_ofNat]
    rw [hF, map_pow]
  rw [e, Polynomial.coeff_expand (by norm_num)]
  have hm1 : ∀ k : ℕ, ∀ c : ZMod 4, (c = 0 ∨ c = 2) → (-1 : ZMod 4) ^ k * c = c := by
    intro k c hc
    rcases neg_one_pow_eq_or (ZMod 4) k with h | h <;> rw [h] <;> rcases hc with rfl | rfl <;> decide
  split_ifs with h2 hP hP
  · obtain ⟨k, rfl⟩ := h2
    rw [Polynomial.coeff_X_add_C_pow, show 2 * k / 2 = k by omega, ← Nat.centralBinom_eq_two_mul_choose,
      cb_mod4 k (by omega), if_pos]
    · exact hm1 _ _ (Or.inr rfl)
    · obtain ⟨j, hj, hjk⟩ := hP
      obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      exact ⟨i, by rw [pow_succ] at hjk; omega⟩
  · obtain ⟨k, rfl⟩ := h2
    rw [Polynomial.coeff_X_add_C_pow, show 2 * k / 2 = k by omega, ← Nat.centralBinom_eq_two_mul_choose,
      cb_mod4 k (by omega), if_neg]
    · exact hm1 _ _ (Or.inl rfl)
    · rintro ⟨i, rfl⟩
      exact hP ⟨i + 1, by omega, by ring⟩
  · exfalso
    obtain ⟨j, hj, rfl⟩ := hP
    exact h2 ⟨2 ^ (j - 1), by rw [← pow_succ']; congr 1; omega⟩
  · rfl

lemma odd_iff_zmod4 (z : ℤ) : Odd z ↔ ((z : ZMod 4) = 1 ∨ (z : ZMod 4) = 3) := by
  have e : (z : ZMod 4) = ((z % 4 : ℤ) : ZMod 4) := by
    have := ZMod.intCast_mod z 4
    push_cast at this
    exact this.symm
  have h0 : 0 ≤ z % 4 := Int.emod_nonneg _ (by norm_num)
  have h1 : z % 4 < 4 := Int.emod_lt_of_pos _ (by norm_num)
  have h2 : z % 2 = z % 4 % 2 := (Int.emod_emod_of_dvd z (by norm_num : (2 : ℤ) ∣ 4)).symm
  rw [e, Int.odd_iff, h2]
  generalize z % 4 = r at h0 h1 ⊢
  interval_cases r <;> decide

lemma fin4 (a b z r s τ : ZMod 4) (hs : s = 1 ∨ s = -1) (hτ : τ = 0 ∨ τ = 2)
    (h : (2 * a + 1) * (2 * z + s * τ * (2 * b + 1) - 20 * r) = 0) : (z = 1 ∨ z = 3) ↔ τ = 2 := by
  revert h
  revert a b z r
  rcases hs with rfl | rfl <;> rcases hτ with rfl | rfl <;> decide

open Classical in
set_option maxRecDepth 100000 in
theorem part2 : ∀ n : ℕ, 0 < n → ∀ z : ℤ, a n = z → (Odd z ↔ ∃ j : ℕ, 1 ≤ j ∧ n = 2 ^ j) := by
  intro n hn z hz
  have hW : WW n = 2 * n * z := by
    have h : ((WW n : ℤ) : ℚ) / (2 * n) = z := hz
    have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
    field_simp at h
    exact_mod_cast (by linarith : ((WW n : ℤ) : ℚ) = 2 * n * z)
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨e, u, hu, hnu⟩ := Nat.exists_eq_two_pow_mul_odd (n := m + 1) (by omega)
  haveI : NeZero (2 ^ (e + 4)) := ⟨by positivity⟩
  obtain ⟨L0, L1, F, hL⟩ := formula_ex2 (e + 4) (by omega) m
  obtain ⟨l0, hl0⟩ : ∃ l0 : ℤ, (l0 : ZMod (2 ^ (e + 4))) = L0 := ⟨_, ZMod.intCast_zmod_cast L0⟩
  obtain ⟨l1, hl1⟩ : ∃ l1 : ℤ, (l1 : ZMod (2 ^ (e + 4))) = L1 := ⟨_, ZMod.intCast_zmod_cast L1⟩
  have hD : ((4 * WW (m + 1) - 4 * ((m : ℤ) + 1) * (-cc (m + 1) * l0 + 20 * cc m * l1) : ℤ)
      : ZMod (2 ^ (e + 4))) = 0 := by
    push_cast
    rw [hl0, hl1, F]
    ring
  have hdvd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 hD
  have hmu : ((m : ℤ) + 1) = 2 ^ e * (u : ℤ) := by exact_mod_cast hnu
  have e1 : 4 * WW (m + 1) - 4 * ((m : ℤ) + 1) * (-cc (m + 1) * l0 + 20 * cc m * l1)
      = 2 ^ e * 4 * ((u : ℤ) * (2 * z + cc (m + 1) * l0 - 20 * cc m * l1)) := by
    rw [hW]
    push_cast
    rw [hmu]
    ring
  rw [e1] at hdvd
  push_cast at hdvd
  have key : (4 : ℤ) ∣ (u : ℤ) * (2 * z + cc (m + 1) * l0 - 20 * cc m * l1) := by
    rw [show (2 : ℤ) ^ (e + 4) = 2 ^ e * 4 * 4 by ring] at hdvd
    exact (mul_dvd_mul_iff_left (by positivity : (2 : ℤ) ^ e * 4 ≠ 0)).1 hdvd
  have k4 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).2 (by exact_mod_cast key)
  -- parity of l0
  have hl0' : ((l0 - 1 : ℤ) : ZMod 2) = 0 := by
    rw [← hl0, map_intCast] at hL
    push_cast
    rw [hL, sub_self]
  obtain ⟨b, hb⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 hl0'
  obtain ⟨a', rfl⟩ := hu
  have hτ := t_mod4 (m + 1) (by omega)
  have hτ' : ((t (m + 1) : ℤ) : ZMod 4) = 0 ∨ ((t (m + 1) : ℤ) : ZMod 4) = 2 := by
    rw [hτ]; split_ifs <;> simp
  have hl0e : l0 = 2 * b + 1 := by push_cast at hb; linarith
  have k4' : (2 * (a' : ZMod 4) + 1) * (2 * (z : ZMod 4) + (-1 : ZMod 4) ^ (m + 1) * ((t (m + 1) : ℤ) : ZMod 4)
      * (2 * (b : ZMod 4) + 1) - 20 * ((cc m : ℤ) : ZMod 4) * (l1 : ZMod 4)) = 0 := by
    rw [← k4, hl0e]
    simp only [cc, show tt (m + 1) = t (m + 1) from rfl]
    push_cast
    ring
  have hf := fin4 (a' : ZMod 4) (b : ZMod 4) (z : ZMod 4) (((cc m : ℤ) : ZMod 4) * (l1 : ZMod 4))
    ((-1 : ZMod 4) ^ (m + 1)) ((t (m + 1) : ℤ) : ZMod 4) (neg_one_pow_eq_or (ZMod 4) (m + 1)) hτ'
    (by rw [← k4']; ring)
  rw [odd_iff_zmod4, hf, hτ]
  split_ifs with hP
  · exact iff_of_true rfl hP
  · exact iff_of_false (by decide) hP

theorem part12 : (∀ n : ℕ, 0 < n → ∃ z : ℤ, a n = z) ∧
    (∀ n : ℕ, 0 < n → ∀ z : ℤ, a n = z → (Odd z ↔ ∃ j : ℕ, 1 ≤ j ∧ n = 2 ^ j)) :=
  ⟨part1, part2⟩

end Part2

end OMA.A329478



/-! Teil 3, Baustein a: Binomial-Kongruenzen und die Trinom-Kongruenz (F4). -/

namespace OMA.T3

open Polynomial

variable {p : ℕ} [hp : Fact p.Prime]

/-- `C(p-1, j) = (-1)^j` in `ZMod p` for `j < p`. -/
lemma choose_pred_zmod (j : ℕ) (hj : j < p) : ((p - 1).choose j : ZMod p) = (-1) ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hj' : j < p := by omega
    have key := Nat.choose_succ_right_eq (p - 1) j
    have hu : ((j + 1 : ℕ) : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      intro h
      exact absurd (Nat.le_of_dvd (by omega) h) (by omega)
    have e : ((p - 1 - j : ℕ) : ZMod p) = -((j + 1 : ℕ) : ZMod p) := by
      have : ((p - 1 - j : ℕ) : ZMod p) + ((j + 1 : ℕ) : ZMod p) = 0 := by
        rw [← Nat.cast_add, show p - 1 - j + (j + 1) = p by omega, ZMod.natCast_self]
      linear_combination this
    have k2 := congrArg (fun n : ℕ => (n : ZMod p)) key
    simp only [Nat.cast_mul] at k2
    rw [e, ih hj'] at k2
    apply mul_right_cancel₀ hu
    rw [k2]
    ring

/-- `C(2j, j) = (-4)^j C(m, j)` in `ZMod p` for `j ≤ m = (p-1)/2`, `p` odd. -/
lemma centralBinom_zmod (hp2 : p ≠ 2) (j : ℕ) (hj : j ≤ (p - 1) / 2) :
    ((2 * j).choose j : ZMod p) = (-4) ^ j * (((p - 1) / 2).choose j : ZMod p) := by
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.out.odd_of_ne_two hp2)
  induction j with
  | zero => simp
  | succ j ih =>
    have hj' : j ≤ (p - 1) / 2 := by omega
    have hu : ((j + 1 : ℕ) : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      intro h
      exact absurd (Nat.le_of_dvd (by omega) h) (by omega)
    have c1 := Nat.succ_mul_centralBinom_succ j
    rw [Nat.centralBinom_eq_two_mul_choose, Nat.centralBinom_eq_two_mul_choose] at c1
    have c2 := Nat.choose_succ_right_eq ((p - 1) / 2) j
    have k1 := congrArg (fun n : ℕ => (n : ZMod p)) c1
    have k2 := congrArg (fun n : ℕ => (n : ZMod p)) c2
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one] at k1 k2
    have e : 2 * (((p - 1) / 2 - j : ℕ) : ZMod p) = -(2 * (j : ZMod p) + 1) := by
      have : 2 * ((p - 1) / 2 - j) + (2 * j + 1) = p := by omega
      have h2 := congrArg (fun n : ℕ => (n : ZMod p)) this
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, ZMod.natCast_self] at h2
      linear_combination h2
    rw [show 2 * (j + 1) = 2 * j + 2 by ring]
    apply mul_right_cancel₀ hu
    push_cast
    rw [show ((2 * j + 2).choose (j + 1) : ZMod p) * ((j : ZMod p) + 1)
        = ((j : ZMod p) + 1) * ((2 * j + 2).choose (j + 1) : ZMod p) by ring]
    rw [show 2 * j + 2 = 2 * (j + 1) by ring]
    push_cast at k1
    rw [k1, ih hj']
    linear_combination 4 * (-4) ^ j * k2 + 2 * (-4) ^ j * (((p - 1) / 2).choose j : ZMod p) * e

lemma coeff_lin_pow {R : Type*} [CommRing R] (a c : R) (N i : ℕ) :
    ((C a + C c * X) ^ N).coeff i = c ^ i * a ^ (N - i) * (N.choose i : R) := by
  rw [add_comm, add_pow, finset_sum_coeff]
  have e : ∀ j ∈ Finset.range (N + 1), ((C c * X) ^ j * C a ^ (N - j) * (N.choose j : R[X])).coeff i
      = if i = j then c ^ j * a ^ (N - j) * (N.choose j : R) else 0 := by
    intro j _
    rw [show (C c * X) ^ j * C a ^ (N - j) * (N.choose j : R[X])
        = C (c ^ j * a ^ (N - j) * (N.choose j : R)) * X ^ j by
      simp only [mul_pow, C_mul, C_pow, map_natCast]; ring, coeff_C_mul_X_pow]
  rw [Finset.sum_congr rfl e, Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · rw [Finset.mem_range, not_lt] at h
    rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero]

/-- Sum over the even indices of `range (2m+1)`. -/
lemma sum_even {M : Type*} [AddCommMonoid M] (g : ℕ → M) (m : ℕ) :
    ∑ d ∈ Finset.range (2 * m + 1), (if 2 ∣ d then g d else 0) = ∑ i ∈ Finset.range (m + 1), g (2 * i) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) + 1 = 2 * m + 1 + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ (fun i => g (2 * i)) (m + 1)]
    have h1 : ¬ 2 ∣ 2 * m + 1 := by omega
    have h2 : 2 ∣ 2 * m + 1 + 1 := ⟨m + 1, by ring⟩
    rw [if_neg h1, if_pos h2, add_zero, show 2 * m + 1 + 1 = 2 * (m + 1) by ring]

/-- (F4): `[X^(p-1)] (A + B X + C X²)^(p-1) = (B² - 4AC)^((p-1)/2)` in characteristic `p` odd. -/
theorem trinom {R : Type*} [CommRing R] [CharP R p] (hp2 : p ≠ 2) (A B Cc : R) :
    ((C A + C B * X + C Cc * X ^ 2) ^ (p - 1)).coeff (p - 1) = (B ^ 2 - 4 * A * Cc) ^ ((p - 1) / 2) := by
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.out.odd_of_ne_two hp2)
  set m := (p - 1) / 2 with hm
  have hn : p - 1 = 2 * m := by omega
  let φ : ZMod p →+* R := ZMod.castHom (dvd_refl p) R
  have hcast : ∀ k : ℕ, (k : R) = φ (k : ZMod p) := fun k => (map_natCast φ k).symm
  -- left side
  have e1 : C A + C B * X + C Cc * X ^ 2 = C B * X + expand R 2 (C A + C Cc * X) := by
    simp [expand_X]; ring
  rw [e1, add_pow, finset_sum_coeff]
  have e2 : ∀ k ∈ Finset.range (p - 1 + 1),
      ((C B * X) ^ k * (expand R 2 (C A + C Cc * X)) ^ (p - 1 - k) * ((p - 1).choose k : R[X])).coeff (p - 1)
        = if 2 ∣ (p - 1 - k) then B ^ k * ((p - 1).choose k : R) *
            ((A * Cc) ^ ((p - 1 - k) / 2) * ((p - 1 - k).choose ((p - 1 - k) / 2) : R)) else 0 := by
    intro k hk
    rw [Finset.mem_range] at hk
    rw [show (C B * X) ^ k * (expand R 2 (C A + C Cc * X)) ^ (p - 1 - k) * ((p - 1).choose k : R[X])
        = C (B ^ k * ((p - 1).choose k : R)) * (X ^ k * expand R 2 ((C A + C Cc * X) ^ (p - 1 - k))) by
      simp only [mul_pow, C_mul, C_pow, map_natCast, map_pow]; ring]
    rw [coeff_C_mul, coeff_X_pow_mul', if_pos (by omega), coeff_expand (by norm_num)]
    split_ifs with h
    · rw [coeff_lin_pow]
      obtain ⟨d, hd⟩ := h
      rw [hd, Nat.mul_div_cancel_left d (by norm_num), show 2 * d - d = d by omega, mul_pow]
      ring
    · rw [mul_zero]
  rw [Finset.sum_congr rfl e2]
  -- reflect k ↦ p-1-k
  rw [← Finset.sum_range_reflect]
  have e3 : ∀ d ∈ Finset.range (p - 1 + 1),
      (if 2 ∣ (p - 1 - (p - 1 + 1 - 1 - d)) then B ^ (p - 1 + 1 - 1 - d) * ((p - 1).choose (p - 1 + 1 - 1 - d) : R) *
        ((A * Cc) ^ ((p - 1 - (p - 1 + 1 - 1 - d)) / 2) *
          ((p - 1 - (p - 1 + 1 - 1 - d)).choose ((p - 1 - (p - 1 + 1 - 1 - d)) / 2) : R)) else 0)
      = if 2 ∣ d then B ^ (p - 1 - d) * ((p - 1).choose d : R) * ((A * Cc) ^ (d / 2) * (d.choose (d / 2) : R))
        else 0 := by
    intro d hd
    rw [Finset.mem_range] at hd
    rw [show p - 1 - (p - 1 + 1 - 1 - d) = d by omega, show p - 1 + 1 - 1 - d = p - 1 - d by omega,
      Nat.choose_symm (by omega)]
  rw [Finset.sum_congr rfl e3, hn, sum_even (fun d => B ^ (2 * m - d) * ((2 * m).choose d : R) *
    ((A * Cc) ^ (d / 2) * (d.choose (d / 2) : R)))]
  -- right side
  rw [sub_eq_add_neg, add_pow, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  rw [Finset.mem_range] at hi
  rw [show m + 1 - 1 - i = m - i by omega, Nat.mul_div_cancel_left (m - i) (by norm_num),
    show 2 * m - 2 * (m - i) = 2 * i by omega]
  have c1 : (((2 * m).choose (2 * (m - i)) : ℕ) : R) = 1 := by
    rw [hcast, ← hn, choose_pred_zmod (2 * (m - i)) (by omega), pow_mul]; simp
  have c2 : (((2 * (m - i)).choose (m - i) : ℕ) : R) = (-4) ^ (m - i) * ((m.choose i : ℕ) : R) := by
    rw [← Nat.choose_symm (by omega : i ≤ m), hcast, hcast (m.choose (m - i)),
      centralBinom_zmod hp2 (m - i) (by omega)]
    simp [hm, map_ofNat]
  rw [c1, c2, pow_mul]
  ring

end OMA.T3


/-! Teil 3, Baustein b: `[x^j] N'^j = [x^j] r~^m` for `j ≤ p-1` (polynomials in `x` over `K[[z]]`). -/

namespace OMA.T3

open Polynomial

variable {p : ℕ} [hp : Fact p.Prime]

/-- `N' = (1+z)² + (1+z)(1+2z) x + z(1+z) x²` as a polynomial in `x` over `K[[z]]`. -/
noncomputable def Nx (p : ℕ) : Polynomial (PowerSeries (ZMod p)) :=
  C ((1 + PowerSeries.X) ^ 2) + C ((1 + PowerSeries.X) * (1 + 2 * PowerSeries.X)) * X
    + C (PowerSeries.X * (1 + PowerSeries.X)) * X ^ 2

/-- `r~ = 1 - 2(1+z)(1+2z) x + (1+z)² x²` as a polynomial in `x` over `K[[z]]`. -/
noncomputable def Rx (p : ℕ) : Polynomial (PowerSeries (ZMod p)) :=
  C 1 + C (-(2 * ((1 + PowerSeries.X) * (1 + 2 * PowerSeries.X)))) * X + C ((1 + PowerSeries.X) ^ 2) * X ^ 2

instance charP_ps : CharP (PowerSeries (ZMod p)) p := by
  have := charP_of_injective_algebraMap (R := ZMod p) (A := PowerSeries (ZMod p))
    (fun a b h => by simpa using congrArg (PowerSeries.coeff 0) h) p
  exact this

/-- Key coefficient identity. -/
theorem coeff_Nx_pow (hp2 : p ≠ 2) (j : ℕ) (hj : j ≤ p - 1) :
    (Nx p ^ j).coeff j = (Rx p ^ ((p - 1) / 2)).coeff j := by
  have hp1 := hp.out.two_le
  set α : PowerSeries (ZMod p) := (1 + PowerSeries.X) ^ 2 with hα
  set β : PowerSeries (ZMod p) := (1 + PowerSeries.X) * (1 + 2 * PowerSeries.X) with hβ
  set γ : PowerSeries (ZMod p) := PowerSeries.X * (1 + PowerSeries.X) with hγ
  have hN : Nx p = C α + C β * X + C γ * X ^ 2 := rfl
  have hR : Rx p = 1 - C (2 * β) * X + C α * X ^ 2 := by
    simp only [Rx, map_one, map_neg]; rw [← hβ, ← hα]; ring
  -- the ring `S = K[[z]][s]`, and polynomials in `x` over `S`
  have hT := trinom (R := (PowerSeries (ZMod p))[X]) hp2
    (-((X : (PowerSeries (ZMod p))[X]) * C α)) (1 - X * C β) (-(X * C γ))
  clear_value α β γ
  have hD : (1 - X * C β) ^ 2 - 4 * -((X : (PowerSeries (ZMod p))[X]) * C α) * -(X * C γ) = Rx p := by
    have e : β ^ 2 - 4 * α * γ = α := by rw [hα, hβ, hγ]; ring
    have e' : (C β ^ 2 - 4 * C α * C γ : (PowerSeries (ZMod p))[X]) = C (β ^ 2 - 4 * α * γ) := by
      simp only [map_sub, map_mul, map_pow, map_ofNat]
    rw [e] at e'
    rw [hR, map_mul, map_ofNat]
    linear_combination X ^ 2 * e'
  have hP : C (-((X : (PowerSeries (ZMod p))[X]) * C α)) + C (1 - X * C β) * X + C (-(X * C γ)) * X ^ 2
      = X + (-(C X * Polynomial.map C (Nx p))) := by
    rw [hN]
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, map_C, map_X, map_neg, map_sub,
      map_mul, map_one]
    ring
  rw [hD, hP, add_pow, finset_sum_coeff] at hT
  -- each term of the expansion
  have e2 : ∀ k ∈ Finset.range (p - 1 + 1),
      (X ^ k * (-(C X * Polynomial.map C (Nx p))) ^ (p - 1 - k) *
          ((p - 1).choose k : (PowerSeries (ZMod p))[X][X])).coeff (p - 1)
        = ((p - 1).choose k : (PowerSeries (ZMod p))[X]) * (-X) ^ (p - 1 - k)
            * C ((Nx p ^ (p - 1 - k)).coeff (p - 1 - k)) := by
    intro k hk
    rw [Finset.mem_range] at hk
    rw [show X ^ k * (-(C X * Polynomial.map C (Nx p))) ^ (p - 1 - k) *
          ((p - 1).choose k : (PowerSeries (ZMod p))[X][X])
        = C (((p - 1).choose k : (PowerSeries (ZMod p))[X]) * (-X) ^ (p - 1 - k)) *
            (X ^ k * Polynomial.map C (Nx p ^ (p - 1 - k))) by
      simp only [neg_mul, map_mul, map_pow, map_neg, map_natCast, Polynomial.map_pow]; ring]
    rw [coeff_C_mul, coeff_X_pow_mul', if_pos (by omega), coeff_map, show p - 1 - k = p - 1 - k from rfl]
  rw [Finset.sum_congr rfl e2, ← Finset.sum_range_reflect] at hT
  have e3 : ∀ k ∈ Finset.range (p - 1 + 1),
      ((p - 1).choose (p - 1 + 1 - 1 - k) : (PowerSeries (ZMod p))[X]) * (-X) ^ (p - 1 - (p - 1 + 1 - 1 - k))
        * C ((Nx p ^ (p - 1 - (p - 1 + 1 - 1 - k))).coeff (p - 1 - (p - 1 + 1 - 1 - k)))
      = C ((Nx p ^ k).coeff k) * X ^ k := by
    intro k hk
    rw [Finset.mem_range] at hk
    have hk' : k ≤ p - 1 := Nat.le_of_lt_succ hk
    rw [show p - 1 + 1 - 1 - k = p - 1 - k by omega, show p - 1 - (p - 1 - k) = k by omega,
      Nat.choose_symm hk']
    have c : ((p - 1).choose k : (PowerSeries (ZMod p))[X]) * (-1) ^ k = 1 := by
      have h := congrArg (ZMod.castHom (dvd_refl p) (PowerSeries (ZMod p))[X])
        (choose_pred_zmod (p := p) k (by omega))
      rw [map_natCast, map_pow, map_neg, map_one] at h
      rw [h, ← mul_pow]; norm_num
    linear_combination (X ^ k * C ((Nx p ^ k).coeff k)) * c
  rw [Finset.sum_congr rfl e3] at hT
  -- compare coefficients of `s^j`
  have := congrArg (fun q : (PowerSeries (ZMod p))[X] => q.coeff j) hT
  simp only [finset_sum_coeff, coeff_C_mul_X_pow] at this
  rw [Finset.sum_ite_eq, if_pos (Finset.mem_range.mpr (by omega))] at this
  exact this

end OMA.T3


/-! Teil 3, Baustein c: the swap of the two variables of `R⟦X⟧⟦Y⟧` as a ring hom, and `cn`. -/

namespace OMA.T3

open PowerSeries

section Swap

variable {R : Type*} [CommRing R]

/-- Swap the two variables: `coeff j (coeff i (swapFun f)) = coeff i (coeff j f)`. -/
noncomputable def swapFun (f : PowerSeries (PowerSeries R)) : PowerSeries (PowerSeries R) :=
  PowerSeries.mk fun i => PowerSeries.mk fun j => coeff i (coeff j f)

lemma coeff_swapFun (f : PowerSeries (PowerSeries R)) (i j : ℕ) :
    coeff j (coeff i (swapFun f)) = coeff i (coeff j f) := by
  simp [swapFun, coeff_mk]

noncomputable def swap : PowerSeries (PowerSeries R) →+* PowerSeries (PowerSeries R) where
  toFun := swapFun
  map_one' := by
    ext i j
    rw [coeff_swapFun, coeff_one, coeff_one]
    by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp [hi, hj, coeff_one]
  map_mul' f g := by
    ext i j
    rw [coeff_swapFun, coeff_mul, map_sum, coeff_mul, map_sum]
    simp only [coeff_mul, coeff_swapFun]
    exact Finset.sum_comm
  map_zero' := by
    ext i j
    rw [coeff_swapFun]; simp
  map_add' f g := by
    ext i j
    rw [coeff_swapFun]; simp [coeff_swapFun]

lemma coeff_swap (f : PowerSeries (PowerSeries R)) (i j : ℕ) :
    coeff j (coeff i (swap f)) = coeff i (coeff j f) := coeff_swapFun f i j

lemma swap_X : swap (X : PowerSeries (PowerSeries R)) = C X := by
  ext i j
  rw [coeff_swap]
  by_cases hi : i = 0 <;> by_cases hj : j = 1 <;> simp [hi, hj, coeff_C, coeff_X]

lemma swap_CX : swap (C X : PowerSeries (PowerSeries R)) = X := by
  ext i j
  rw [coeff_swap]
  by_cases hi : i = 1 <;> by_cases hj : j = 0 <;> simp [hi, hj, coeff_C, coeff_X]

lemma swap_CC (c : R) : swap (C (C c) : PowerSeries (PowerSeries R)) = C (C c) := by
  ext i j
  rw [coeff_swap]
  by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp [hi, hj, coeff_C]

end Swap

/-- The diagonal coefficient `[x^n z^n]` (outer index first). -/
noncomputable def cn {R : Type*} [CommRing R] (n : ℕ) (f : PowerSeries (PowerSeries R)) : R := coeff n (coeff n f)

lemma cn_swap {R : Type*} [CommRing R] (n : ℕ) (f : PowerSeries (PowerSeries R)) : cn n (swap f) = cn n f :=
  coeff_swap f n n

end OMA.T3


/-! Teil 3, Baustein d: homogenization of powers of a quadratic. -/

namespace OMA.T3

open Polynomial

variable {A : Type*} [CommRing A]

lemma eval_homogenize (f : A[X]) (N : ℕ) (a b : A) :
    MvPolynomial.eval ![a, b] (f.homogenize N)
      = ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal N, f.coeff kl.1 * a ^ kl.1 * b ^ kl.2 := by
  rw [Polynomial.homogenize, map_sum]
  refine Finset.sum_congr rfl (fun kl _ => ?_)
  rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
  simp [mul_assoc]

lemma homogenize_pow (Q : A[X]) (hQ : Q.natDegree ≤ 2) (m : ℕ) :
    (Q ^ m).homogenize (2 * m) = (Q.homogenize 2) ^ m := by
  induction m with
  | zero => simp [Polynomial.homogenize_one]
  | succ m ih =>
    have hd : (Q ^ m).natDegree ≤ 2 * m := by
      calc (Q ^ m).natDegree ≤ m * Q.natDegree := natDegree_pow_le
        _ ≤ m * 2 := Nat.mul_le_mul_left m hQ
        _ = 2 * m := by ring
    rw [pow_succ, show 2 * (m + 1) = 2 * m + 2 by ring, Polynomial.homogenize_mul _ _ hd hQ, ih, pow_succ]

/-- `Σ_{k+l=2m} [X^k](q0 + q1 X + q2 X²)^m a^k b^l = (q0 b² + q1 a b + q2 a²)^m`. -/
theorem homog_pow (q0 q1 q2 a b : A) (m : ℕ) :
    ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal (2 * m), ((C q0 + C q1 * X + C q2 * X ^ 2) ^ m).coeff kl.1 * a ^ kl.1 * b ^ kl.2
      = (q0 * b ^ 2 + q1 * a * b + q2 * a ^ 2) ^ m := by
  have hQ : (C q0 + C q1 * X + C q2 * X ^ 2 : A[X]).natDegree ≤ 2 := by
    compute_degree
  rw [← eval_homogenize, homogenize_pow _ hQ, map_pow, eval_homogenize]
  congr 1
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [Finset.sum_range_succ, coeff_X, coeff_C]

end OMA.T3


/-! Teil 3, Baustein e: KEY. In `B = K⟦z⟧⟦x⟧` (outer `x`), for a rational function `U/V` in `r`,
`cn n (N'^n U(Y/N')/V(Y/N')) = cn n (r~^m U(Y)/V(Y))` for `n ≤ p-1`, with a boundary term at `n = p`. -/

namespace OMA.T3

open PowerSeries

variable {p : ℕ} [hp : Fact p.Prime]


/-- Polynomials in `x` over `K⟦z⟧` as power series in `x`. -/
noncomputable abbrev ex (p : ℕ) : Polynomial (PowerSeries (ZMod p)) →+* PowerSeries (PowerSeries (ZMod p)) :=
  Polynomial.coeToPowerSeries.ringHom

lemma coeff_ex (f : Polynomial (PowerSeries (ZMod p))) (n : ℕ) : coeff n (ex p f) = f.coeff n := Polynomial.coeff_coe f n

lemma cn_sub (n : ℕ) (f g : (PowerSeries (PowerSeries (ZMod p)))) : cn n (f - g) = cn n f - cn n g := by
  simp [cn, map_sub]

lemma cn_add (n : ℕ) (f g : (PowerSeries (PowerSeries (ZMod p)))) : cn n (f + g) = cn n f + cn n g := by
  simp [cn, map_add]

lemma cn_sum (n : ℕ) (s : Finset ℕ) (f : ℕ → (PowerSeries (PowerSeries (ZMod p)))) : cn n (∑ k ∈ s, f k) = ∑ k ∈ s, cn n (f k) := by
  simp [cn, map_sum]

lemma cn_X_pow_mul (n : ℕ) (g : (PowerSeries (PowerSeries (ZMod p)))) : cn n (X ^ (n + 1) * g) = 0 := by
  simp [cn, coeff_X_pow_mul', show ¬ n + 1 ≤ n by omega]

/-- Monomial lemma. -/
lemma cn_mono (n k : ℕ) (hk : k ≤ n) (φ : (PowerSeries (ZMod p))) (G : (PowerSeries (PowerSeries (ZMod p)))) :
    cn n (C φ * X ^ k * C (X ^ k) * G) = coeff (n - k) (φ * coeff (n - k) G) := by
  rw [cn, show C φ * X ^ k * C (X ^ k) * G = X ^ k * (C (φ * X ^ k) * G) by rw [map_mul]; ring,
    coeff_X_pow_mul', if_pos hk, coeff_C_mul, show φ * X ^ k * coeff (n - k) G = X ^ k * (φ * coeff (n - k) G) by ring,
    coeff_X_pow_mul', if_pos hk]

/-- Frobenius: `[x^p] N'^p = (1 + z^p)(1 + 2 z^p)`. -/
lemma coeff_Nx_pow_p : (Nx p ^ p).coeff p = 1 + 3 * X ^ p + 2 * X ^ (2 * p) := by
  have e : Nx p ^ p = Polynomial.C (((1 + X) ^ 2) ^ p) + Polynomial.C (((1 + X) * (1 + 2 * X)) ^ p) * Polynomial.X ^ p
      + Polynomial.C ((X * (1 + X)) ^ p) * Polynomial.X ^ (2 * p) := by
    rw [Nx, add_pow_char, add_pow_char, mul_pow, mul_pow, ← Polynomial.C_pow, ← Polynomial.C_pow, ← Polynomial.C_pow,
      ← pow_mul, ← pow_mul, mul_comm 2 p]
  have hp1 := hp.out.two_le
  rw [e]
  simp only [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul_X_pow]
  rw [if_neg (by omega), if_pos (by simp), if_neg (by omega), zero_add, add_zero]
  have h2 : (2 : (PowerSeries (ZMod p))) ^ p = 2 := by
    rw [show (2 : (PowerSeries (ZMod p))) = C (2 : ZMod p) from (map_ofNat C 2).symm, ← map_pow, ZMod.pow_card]
  rw [mul_pow, add_pow_char, add_pow_char, one_pow, mul_pow, h2]
  ring

lemma coeff_Rx_pow_p (hp2 : p ≠ 2) : (Rx p ^ ((p - 1) / 2)).coeff p = 0 := by
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.out.odd_of_ne_two hp2)
  apply Polynomial.coeff_eq_zero_of_natDegree_lt
  have h : (Rx p).natDegree ≤ 2 := by unfold Rx; compute_degree
  calc (Rx p ^ ((p - 1) / 2)).natDegree ≤ (p - 1) / 2 * (Rx p).natDegree := Polynomial.natDegree_pow_le
    _ ≤ (p - 1) / 2 * 2 := Nat.mul_le_mul_left _ h
    _ < p := by omega

/-- Truncation: `V * F = U + r^(n+1) Q` with `F` the truncation of `U/V`. -/
lemma trunc_div (U V : Polynomial (PowerSeries (ZMod p))) (f : PowerSeries (PowerSeries (ZMod p))) (hf : (V : PowerSeries (PowerSeries (ZMod p))) * f = U) (n : ℕ) :
    ∃ Q : Polynomial (PowerSeries (ZMod p)), V * trunc (n + 1) f = U + Polynomial.X ^ (n + 1) * Q := by
  have hd : Polynomial.X ^ (n + 1) ∣ V * trunc (n + 1) f - U := by
    rw [Polynomial.X_pow_dvd_iff]
    intro d hd
    have e := PowerSeries.trunc_trunc_mul (n := n + 1) f (V : PowerSeries (PowerSeries (ZMod p)))
    rw [mul_comm f, hf] at e
    have e2 := congrArg (fun q : Polynomial (PowerSeries (ZMod p)) => q.coeff d) e
    simp only [coeff_trunc, if_pos hd, Polynomial.coeff_coe] at e2
    rw [Polynomial.coeff_sub, mul_comm, ← Polynomial.coeff_coe, Polynomial.coe_mul, e2, sub_self]
  obtain ⟨Q, hQ⟩ := hd
  exact ⟨Q, by rw [← hQ]; ring⟩

/-- Generic reduction: `cn n (W * U(ρ) * I) = Σ_{k ≤ n} cn n (W * C(f_k) * ρ^k)` for `ρ = x * g`. -/
lemma cn_eval_div (U V : Polynomial (PowerSeries (ZMod p))) (f : PowerSeries (PowerSeries (ZMod p))) (hf : (V : PowerSeries (PowerSeries (ZMod p))) * f = U) (n : ℕ)
    (g W I : (PowerSeries (PowerSeries (ZMod p)))) (hI : Polynomial.eval₂ C (X * g) V * I = 1) :
    cn n (W * Polynomial.eval₂ C (X * g) U * I)
      = ∑ k ∈ Finset.range (n + 1), cn n (W * (C (coeff k f) * (X * g) ^ k)) := by
  obtain ⟨Q, hQ⟩ := trunc_div U V f hf n
  have e := congrArg (Polynomial.eval₂ C (X * g)) hQ
  simp only [Polynomial.eval₂_mul, Polynomial.eval₂_add, Polynomial.eval₂_X_pow] at e
  have e2 : W * Polynomial.eval₂ C (X * g) U * I
      = W * Polynomial.eval₂ C (X * g) (trunc (n + 1) f)
        - X ^ (n + 1) * (W * g ^ (n + 1) * Polynomial.eval₂ C (X * g) Q * I) := by
    have : Polynomial.eval₂ C (X * g) U = Polynomial.eval₂ C (X * g) V * Polynomial.eval₂ C (X * g) (trunc (n + 1) f)
        - (X * g) ^ (n + 1) * Polynomial.eval₂ C (X * g) Q := by rw [e]; ring
    rw [this]
    linear_combination (W * Polynomial.eval₂ C (X * g) (trunc (n + 1) f)) * hI
  rw [e2, cn_sub, cn_X_pow_mul, sub_zero, Polynomial.eval₂_eq_sum_range' C (natDegree_trunc_lt f n), Finset.mul_sum,
    cn_sum]
  refine Finset.sum_congr rfl (fun k hk => ?_)
  rw [Finset.mem_range] at hk
  rw [coeff_trunc, if_pos hk]

end OMA.T3


/-! Teil 3, Baustein f: the KEY theorem. -/

namespace OMA.T3

open PowerSeries

variable {p : ℕ} [hp : Fact p.Prime]


lemma termN (n k : ℕ) (hk : k ≤ n) (φ : (PowerSeries (ZMod p))) (Ni : (PowerSeries (PowerSeries (ZMod p)))) (hN : ex p (Nx p) * Ni = 1) :
    cn n (ex p (Nx p) ^ n * (C φ * (X * (C X * Ni)) ^ k))
      = coeff (n - k) (φ * (Nx p ^ (n - k)).coeff (n - k)) := by
  have e : ex p (Nx p) ^ n * (C φ * (X * (C X * Ni)) ^ k)
      = C φ * X ^ k * C (X ^ k) * ex p (Nx p ^ (n - k)) * (ex p (Nx p) * Ni) ^ k := by
    rw [map_pow, map_pow, show n = n - k + k by omega]
    rw [show n - k + k - k = n - k by omega]
    ring
  rw [e, hN, one_pow, mul_one, cn_mono n k hk, coeff_ex]

lemma termR (n k : ℕ) (hk : k ≤ n) (φ : (PowerSeries (ZMod p))) :
    cn n (ex p (Rx p ^ ((p - 1) / 2)) * (C φ * (X * C X) ^ k))
      = coeff (n - k) (φ * (Rx p ^ ((p - 1) / 2)).coeff (n - k)) := by
  rw [show ex p (Rx p ^ ((p - 1) / 2)) * (C φ * (X * C X) ^ k)
      = C φ * X ^ k * C (X ^ k) * ex p (Rx p ^ ((p - 1) / 2)) by rw [map_pow (C : (PowerSeries (ZMod p)) →+* (PowerSeries (PowerSeries (ZMod p))))]; ring,
    cn_mono n k hk, coeff_ex]

theorem key (hp2 : p ≠ 2) (U V : Polynomial (PowerSeries (ZMod p))) (f : PowerSeries (PowerSeries (ZMod p))) (hf : (V : PowerSeries (PowerSeries (ZMod p))) * f = U)
    (Ni : (PowerSeries (PowerSeries (ZMod p)))) (hN : ex p (Nx p) * Ni = 1) (I1 I2 : (PowerSeries (PowerSeries (ZMod p))))
    (h1 : Polynomial.eval₂ C (X * (C X * Ni)) V * I1 = 1) (h2 : Polynomial.eval₂ C (X * C X) V * I2 = 1)
    (n : ℕ) (hn : n ≤ p) :
    cn n (ex p (Nx p) ^ n * Polynomial.eval₂ C (X * (C X * Ni)) U * I1)
      = cn n (ex p (Rx p ^ ((p - 1) / 2)) * Polynomial.eval₂ C (X * C X) U * I2)
        + if n = p then coeff p (coeff 0 f) + 3 * coeff 0 (coeff 0 f) else 0 := by
  rw [cn_eval_div U V f hf n _ _ I1 h1, cn_eval_div U V f hf n _ _ I2 h2]
  have hterm : ∀ k ∈ Finset.range (n + 1), k ≠ 0 ∨ n ≠ p →
      cn n (ex p (Nx p) ^ n * (C (coeff k f) * (X * (C X * Ni)) ^ k))
        = cn n (ex p (Rx p ^ ((p - 1) / 2)) * (C (coeff k f) * (X * C X) ^ k)) := by
    intro k hk hkn
    rw [Finset.mem_range] at hk
    rw [termN n k (by omega) _ Ni hN, termR n k (by omega), coeff_Nx_pow hp2 (n - k) (by omega)]
  by_cases hnp : n = p
  · rw [if_pos hnp, Finset.sum_range_succ', Finset.sum_range_succ']
    rw [Finset.sum_congr rfl (fun k hk => hterm (k + 1) (by simp at hk ⊢; omega) (Or.inl (by omega)))]
    rw [termN n 0 (by omega) _ Ni hN, termR n 0 (by omega), Nat.sub_zero, hnp, coeff_Nx_pow_p,
      coeff_Rx_pow_p hp2, mul_zero, map_zero]
    have hp1 := hp.out.two_le
    rw [show coeff 0 f * (1 + 3 * X ^ p + 2 * X ^ (2 * p))
        = coeff 0 f + 3 * (X ^ p * coeff 0 f) + 2 * (X ^ (2 * p) * coeff 0 f) by ring]
    rw [map_add, map_add, show (3 : (PowerSeries (ZMod p))) = C (3 : ZMod p) from (map_ofNat C 3).symm,
      show (2 : (PowerSeries (ZMod p))) = C (2 : ZMod p) from (map_ofNat C 2).symm, coeff_C_mul, coeff_C_mul, coeff_X_pow_mul',
      coeff_X_pow_mul', if_pos le_rfl, if_neg (by omega), Nat.sub_self]
    ring
  · rw [if_neg hnp, add_zero]
    exact Finset.sum_congr rfl (fun k hk => hterm k hk (Or.inr hnp))

end OMA.T3


/-! Teil 3, Baustein g: the curve sigma, in `B = K⟦z⟧⟦x⟧` (outer `x`). -/

namespace OMA.T3

open PowerSeries

variable {p : ℕ} [hp : Fact p.Prime]


lemma zmod_ne_zero_of_lt (a : ℕ) (ha : 0 < a) (hap : a < p) : (a : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  intro h
  exact absurd (Nat.le_of_dvd ha h) (by omega)

lemma C_ofNat (n : ℕ) [n.AtLeastTwo] : (C (OfNat.ofNat n : ZMod p) : (PowerSeries (ZMod p))) = OfNat.ofNat n := map_ofNat C n

lemma frob_PK (a b : ZMod p) : (C a + C b * X : (PowerSeries (ZMod p))) ^ p = C a + C b * X ^ p := by
  rw [add_pow_char, mul_pow, ← map_pow, ← map_pow, ZMod.pow_card, ZMod.pow_card]

/-- `1/(8 + 5z)`. -/
noncomputable def ciS (p : ℕ) : PowerSeries (ZMod p) :=
  PowerSeries.mk fun k => (-5 : ZMod p) ^ k * ((8 : ZMod p)⁻¹) ^ (k + 1)

lemma coeff_ciS (k : ℕ) : coeff k (ciS p) = (-5 : ZMod p) ^ k * ((8 : ZMod p)⁻¹) ^ (k + 1) := coeff_mk _ _

lemma ciS_mul (h8 : (8 : ZMod p) ≠ 0) : (8 + 5 * X : (PowerSeries (ZMod p))) * ciS p = 1 := by
  have hi : (8 : ZMod p) * 8⁻¹ = 1 := mul_inv_cancel₀ h8
  ext k
  rw [add_mul, mul_assoc, show (8 : (PowerSeries (ZMod p))) = C 8 from (C_ofNat 8).symm, show (5 : (PowerSeries (ZMod p))) = C 5 from (C_ofNat 5).symm,
    map_add, coeff_C_mul, coeff_C_mul, coeff_one]
  rcases k with _ | k
  · simp [coeff_ciS, hi]
  · rw [coeff_succ_X_mul, coeff_ciS, coeff_ciS, if_neg (by omega)]
    linear_combination ((-5 : ZMod p) ^ (k + 1) * (8⁻¹) ^ (k + 1)) * hi
      - (-5 : ZMod p) ^ (k + 1) * (8⁻¹) ^ (k + 1) + (-5 : ZMod p) ^ (k + 1) * (8⁻¹) ^ (k + 1)

/-- `1/(c + x z)` in `B`, `c = 8 + 5z`. -/
noncomputable def IS (p : ℕ) : PowerSeries (PowerSeries (ZMod p)) :=
  PowerSeries.mk fun k => (-X) ^ k * ciS p ^ (k + 1)

lemma IS_mul (h8 : (8 : ZMod p) ≠ 0) : (C (8 + 5 * X) + X * C X : (PowerSeries (PowerSeries (ZMod p)))) * IS p = 1 := by
  have hc := ciS_mul h8
  refine PowerSeries.ext (fun k => ?_)
  rw [add_mul, mul_assoc, map_add, coeff_C_mul, coeff_one]
  rcases k with _ | k
  · simp [IS, coeff_mk, hc]
  · rw [coeff_succ_X_mul, if_neg (by omega)]
    simp only [IS, coeff_mk, coeff_C_mul]
    linear_combination (-X : (PowerSeries (ZMod p))) ^ (k + 1) * ciS p ^ (k + 1) * hc - (-X : (PowerSeries (ZMod p))) ^ (k + 1) * ciS p ^ (k + 1)
      - X * (-X : (PowerSeries (ZMod p))) ^ k * ciS p ^ (k + 1)

end OMA.T3


/-! Teil 3, Baustein h: the values of the curve sigma and of the constant piece. -/

namespace OMA.T3

open PowerSeries

variable {p : ℕ} [hp : Fact p.Prime]


lemma coeff_RI (n : ℕ) : coeff n (ex p (Rx p ^ ((p - 1) / 2)) * IS p)
    = ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n,
        (Rx p ^ ((p - 1) / 2)).coeff ij.1 * ((-X) ^ ij.2 * ciS p ^ (ij.2 + 1)) := by
  rw [coeff_mul]
  simp only [coeff_ex, IS, coeff_mk]

lemma sumD (h8 : (8 : ZMod p) ≠ 0) (m : ℕ) :
    ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal (2 * m),
        (Rx p ^ m).coeff ij.1 * ((-X) ^ ij.2 * ciS p ^ (ij.2 + 1))
      = ciS p ^ (2 * m + 1) * ((5 * X ^ 2 + 8 * X + 4) * (3 * X + 4) ^ 2) ^ m := by
  have hc := ciS_mul h8
  have H := homog_pow (A := (PowerSeries (ZMod p))) 1 (-(2 * ((1 + X) * (1 + 2 * X)))) ((1 + X) ^ 2) (8 + 5 * X) (-X) m
  have hD : (1 : (PowerSeries (ZMod p))) * (-X) ^ 2 + -(2 * ((1 + X) * (1 + 2 * X))) * (8 + 5 * X) * (-X)
      + (1 + X) ^ 2 * (8 + 5 * X) ^ 2 = (5 * X ^ 2 + 8 * X + 4) * (3 * X + 4) ^ 2 := by ring
  rw [hD] at H
  change ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal (2 * m),
    (Rx p ^ m).coeff kl.1 * (8 + 5 * X) ^ kl.1 * (-X) ^ kl.2 = _ at H
  rw [← H, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun ij hij => ?_)
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
  have e : ciS p ^ (2 * m + 1) * (8 + 5 * X) ^ ij.1 = ciS p ^ (ij.2 + 1) * ((8 + 5 * X) * ciS p) ^ ij.1 := by
    rw [mul_pow, show 2 * m + 1 = ij.2 + 1 + ij.1 by omega, pow_add]; ring
  rw [hc, one_pow, mul_one] at e
  linear_combination (-(Rx p ^ m).coeff ij.1 * (-X) ^ ij.2) * e

/-- Frobenius inverse: `coeff j (ci^p H) = a⁻¹ coeff j H` for `j < p`. -/
lemma coeff_frob_inv (a b : ZMod p) (ha : a ≠ 0) (ci : (PowerSeries (ZMod p))) (h : (C a + C b * X) * ci = 1) (H : (PowerSeries (ZMod p))) (j : ℕ)
    (hj : j < p) : coeff j (ci ^ p * H) = a⁻¹ * coeff j H := by
  have h1 : (C a + C b * X ^ p) * ci ^ p = 1 := by rw [← frob_PK, ← mul_pow, h, one_pow]
  have h2 : C a * (ci ^ p * H) = H - X ^ p * (C b * ci ^ p * H) := by linear_combination H * h1
  have h3 := congrArg (coeff j) h2
  rw [coeff_C_mul, map_sub, coeff_X_pow_mul', if_neg (by omega), sub_zero] at h3
  rw [← h3, ← mul_assoc, inv_mul_cancel₀ ha, one_mul]

lemma coeff_poly_pow (m : ℕ) : coeff (2 * m) ((5 * X ^ 2 + 8 * X + 4 : (PowerSeries (ZMod p))) ^ m) = 5 ^ m := by
  have e : (5 * X ^ 2 + 8 * X + 4 : (PowerSeries (ZMod p)))
      = ((Polynomial.C 5 * Polynomial.X ^ 2 + Polynomial.C 8 * Polynomial.X + Polynomial.C 4 : Polynomial (ZMod p))
        : PowerSeries (ZMod p)) := by
    rw [Polynomial.coe_add, Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_mul, Polynomial.coe_pow,
      Polynomial.coe_X, Polynomial.coe_C, Polynomial.coe_C, Polynomial.coe_C]
    simp only [map_ofNat]
  have hd : (Polynomial.C 5 * Polynomial.X ^ 2 + Polynomial.C 8 * Polynomial.X + Polynomial.C (4 : ZMod p)).natDegree
      ≤ 2 := by compute_degree
  rw [e, ← Polynomial.coe_pow, Polynomial.coeff_coe, show 2 * m = m * 2 from mul_comm 2 m,
    Polynomial.coeff_pow_of_natDegree_le hd]
  simp

/-- Evaluation trick: `coeff (p-1) (ciS * Q) = 8⁻¹ Q(-8/5)` for `deg Q < p`. -/
lemma coeff_ciS_poly (h8 : (8 : ZMod p) ≠ 0) (h5 : (5 : ZMod p) ≠ 0) (Q : Polynomial (ZMod p))
    (hQ : Q.natDegree < p) : coeff (p - 1) (ciS p * (Q : (PowerSeries (ZMod p)))) = 8⁻¹ * Q.eval (-8 * 5⁻¹) := by
  have hp1 := hp.out.two_le
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i (ciS p) * coeff j (Q : (PowerSeries (ZMod p)))),
    show (p - 1).succ = p by omega,
    ← Finset.sum_range_reflect (fun k => coeff k (ciS p) * coeff (p - 1 - k) (Q : (PowerSeries (ZMod p)))) p,
    Polynomial.eval_eq_sum_range' hQ, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  rw [Finset.mem_range] at hi
  rw [show p - 1 - (p - 1 - i) = i by omega, coeff_ciS, Polynomial.coeff_coe]
  have i5 : (5 : ZMod p) * 5⁻¹ = 1 := mul_inv_cancel₀ h5
  have e5 : (-5 : ZMod p) ^ (p - 1 - i) * (-5) ^ i = 1 := by
    rw [← pow_add, show p - 1 - i + i = p - 1 by omega, ZMod.pow_card_sub_one_eq_one (by
      intro h; apply h5; linear_combination -h)]
  have e8 : ((8 : ZMod p)⁻¹) ^ (p - 1 - i + 1) * (8⁻¹) ^ i = 8⁻¹ := by
    rw [← pow_add, show p - 1 - i + 1 + i = p by omega, ZMod.pow_card]
  have f1 : (-5 : ZMod p) ^ i * (-5⁻¹) ^ i = 1 := by
    rw [← mul_pow, show (-5 : ZMod p) * (-5⁻¹) = 1 by linear_combination i5, one_pow]
  have f2 : ((8 : ZMod p)⁻¹) ^ i * 8 ^ i = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ h8, one_pow]
  rw [mul_pow, neg_pow (8 : ZMod p)]
  linear_combination (-((-5 : ZMod p) ^ (p - 1 - i) * (8⁻¹) ^ (p - 1 - i + 1) * Q.coeff i)) * f1
    + (-((-5 : ZMod p) ^ (p - 1 - i) * (8⁻¹) ^ (p - 1 - i + 1) * Q.coeff i * (-5) ^ i * (-5⁻¹) ^ i)) * f2
    + (Q.coeff i * (-5⁻¹ : ZMod p) ^ i * 8 ^ i * (8⁻¹) ^ (p - 1 - i + 1) * (8⁻¹) ^ i) * e5
    + (Q.coeff i * (-5⁻¹ : ZMod p) ^ i * 8 ^ i) * e8

end OMA.T3


/-! Teil 3, Baustein i: values of the constant piece and of sigma at `n = p-1, p`. -/

namespace OMA.T3

open PowerSeries

variable {p : ℕ} [hp : Fact p.Prime]


lemma coeff_X_mul_pred {R : Type*} [CommRing R] (f : PowerSeries R) (n : ℕ) (hn : 0 < n) :
    coeff n (X * f) = coeff (n - 1) f := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [coeff_succ_X_mul, Nat.succ_sub_one]

lemma Rx_natDegree : (Rx p).natDegree ≤ 2 := by unfold Rx; compute_degree

lemma Rx_coeff_two : (Rx p).coeff 2 = (1 + X) ^ 2 := by
  simp only [Rx, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X,
    Polynomial.coeff_C]
  norm_num

lemma coeff_one_add_X_pow_PK (n k : ℕ) : coeff k ((1 + X : (PowerSeries (ZMod p))) ^ n) = (n.choose k : ZMod p) := by
  have e : ((1 + X : (PowerSeries (ZMod p)))) ^ n = (((1 + Polynomial.X) ^ n : Polynomial (ZMod p)) : (PowerSeries (ZMod p))) := by
    rw [Polynomial.coe_pow, Polynomial.coe_add, Polynomial.coe_one, Polynomial.coe_X]
  rw [e, Polynomial.coeff_coe, Polynomial.coeff_one_add_X_pow]

lemma cn_R_pm1 (hp2 : p ≠ 2) : cn (p - 1) (ex p (Rx p ^ ((p - 1) / 2))) = 1 := by
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.out.odd_of_ne_two hp2)
  set m := (p - 1) / 2 with hm
  have hp1 : p - 1 = m * 2 := by omega
  rw [cn, coeff_ex, hp1, Polynomial.coeff_pow_of_natDegree_le Rx_natDegree, Rx_coeff_two, ← pow_mul,
    coeff_one_add_X_pow_PK, mul_comm 2 m, Nat.choose_self, Nat.cast_one]

lemma cn_R_p (hp2 : p ≠ 2) : cn p (ex p (Rx p ^ ((p - 1) / 2))) = 0 := by
  rw [cn, coeff_ex, coeff_Rx_pow_p hp2, map_zero]

lemma sig_aux (hp2 : p ≠ 2) (h8 : (8 : ZMod p) ≠ 0) :
    (4 + 3 * X : (PowerSeries (ZMod p))) * coeff (p - 1) (ex p (Rx p ^ ((p - 1) / 2)) * IS p)
      = ciS p ^ p * ((4 + 3 * X ^ p) * (5 * X ^ 2 + 8 * X + 4) ^ ((p - 1) / 2)) := by
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.out.odd_of_ne_two hp2)
  have hf := frob_PK (p := p) 4 3
  rw [map_ofNat, map_ofNat] at hf
  rw [coeff_RI]
  set m := (p - 1) / 2 with hm
  have hp1 : p - 1 = 2 * m := by omega
  have hp2' : p = 2 * m + 1 := by omega
  rw [hp1, sumD h8, ← hp2', ← hf]
  rw [show (4 + 3 * X : (PowerSeries (ZMod p))) ^ p = (4 + 3 * X) * ((4 + 3 * X) ^ 2) ^ m by
    rw [← pow_mul, ← pow_succ', ← hp2']]
  rw [mul_pow (5 * X ^ 2 + 8 * X + 4 : (PowerSeries (ZMod p))) ((3 * X + 4) ^ 2) m]
  ring

/-- sigma at `p - 1`: `cn (p-1) (C(4+3z) r~^m / (c + xz)) = 8⁻¹ * 4 * 5^m`. -/
lemma sig_pm1 (hp2 : p ≠ 2) (h8 : (8 : ZMod p) ≠ 0) :
    cn (p - 1) (C (4 + 3 * X) * (ex p (Rx p ^ ((p - 1) / 2)) * IS p))
      = 8⁻¹ * 4 * 5 ^ ((p - 1) / 2) := by
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.out.odd_of_ne_two hp2)
  have hc := ciS_mul h8
  rw [show (8 + 5 * X : (PowerSeries (ZMod p))) = C 8 + C 5 * X by rw [map_ofNat, map_ofNat]] at hc
  rw [cn, coeff_C_mul, sig_aux hp2 h8, coeff_frob_inv 8 5 h8 _ hc _ _ (by omega)]
  set m := (p - 1) / 2 with hm
  have hp1 : p - 1 = 2 * m := by omega
  rw [add_mul, map_add, show (4 : (PowerSeries (ZMod p))) = C 4 from (map_ofNat C 4).symm, show (3 : (PowerSeries (ZMod p))) = C 3 from (map_ofNat C 3).symm,
    mul_assoc, coeff_C_mul, mul_assoc, coeff_C_mul, coeff_X_pow_mul', if_neg (by omega), hp1]
  rw [show (C 4 : (PowerSeries (ZMod p))) = 4 from map_ofNat C 4, coeff_poly_pow]
  ring

lemma four_pow_m (hp2 : p ≠ 2) : (4 : ZMod p) ^ ((p - 1) / 2) = 1 := by
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.out.odd_of_ne_two hp2)
  have h2 : (2 : ZMod p) ≠ 0 := by
    have := zmod_ne_zero_of_lt (p := p) 2 (by norm_num) (by have := hp.out.two_le; omega)
    simpa using this
  rw [show (4 : ZMod p) = 2 ^ 2 by norm_num, ← pow_mul, show 2 * ((p - 1) / 2) = p - 1 by omega,
    ZMod.pow_card_sub_one_eq_one h2]

lemma sum_AD_succ' {M : Type*} [AddCommMonoid M] (f : ℕ × ℕ → M) (n : ℕ) :
    ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal (n + 1), f ij
      = f (n + 1, 0) + ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, f (ij.1, ij.2 + 1) :=
  Finset.Nat.sum_antidiagonal_succ'

lemma coeff_RI_p (hp2 : p ≠ 2) : coeff p (ex p (Rx p ^ ((p - 1) / 2)) * IS p)
    = -X * ciS p * coeff (p - 1) (ex p (Rx p ^ ((p - 1) / 2)) * IS p) := by
  have h := sum_AD_succ' (fun ij : ℕ × ℕ => (Rx p ^ ((p - 1) / 2)).coeff ij.1 * ((-X) ^ ij.2 * ciS p ^ (ij.2 + 1)))
    (p - 1)
  have hp1 := hp.out.two_le
  rw [show p - 1 + 1 = p by omega] at h
  rw [coeff_RI, coeff_RI, h, coeff_Rx_pow_p hp2, zero_mul, zero_add, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun ij _ => ?_)
  ring

/-- sigma at `p`: `cn p (C(4+3z) r~^m / (c + xz)) = -(8⁻¹ * 4 * 8⁻¹)`. -/
lemma sig_p (hp2 : p ≠ 2) (h8 : (8 : ZMod p) ≠ 0) (h5 : (5 : ZMod p) ≠ 0) :
    cn p (C (4 + 3 * X) * (ex p (Rx p ^ ((p - 1) / 2)) * IS p)) = -(8⁻¹ * 4 * 8⁻¹) := by
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.out.odd_of_ne_two hp2)
  have hc := ciS_mul h8
  rw [show (8 + 5 * X : (PowerSeries (ZMod p))) = C 8 + C 5 * X by rw [map_ofNat, map_ofNat]] at hc
  -- the polynomial `Q = (5X^2+8X+4)^m`
  set Q : Polynomial (ZMod p) := (Polynomial.C 5 * Polynomial.X ^ 2 + Polynomial.C 8 * Polynomial.X
    + Polynomial.C 4) ^ ((p - 1) / 2) with hQdef
  have hQ : (Q : (PowerSeries (ZMod p))) = (5 * X ^ 2 + 8 * X + 4) ^ ((p - 1) / 2) := by
    rw [hQdef, Polynomial.coe_pow, Polynomial.coe_add, Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_mul,
      Polynomial.coe_pow, Polynomial.coe_X, Polynomial.coe_C, Polynomial.coe_C, Polynomial.coe_C]
    simp only [map_ofNat]
  have hQd : Q.natDegree < p := by
    have h2 : (Polynomial.C 5 * Polynomial.X ^ 2 + Polynomial.C 8 * Polynomial.X + Polynomial.C (4 : ZMod p)).natDegree
        ≤ 2 := by compute_degree
    calc Q.natDegree ≤ (p - 1) / 2 * 2 := (Polynomial.natDegree_pow_le).trans (Nat.mul_le_mul_left _ h2)
      _ < p := by omega
  have hQe : Q.eval (-8 * 5⁻¹) = 1 := by
    have i5 : (5 : ZMod p) * 5⁻¹ = 1 := mul_inv_cancel₀ h5
    rw [hQdef, Polynomial.eval_pow]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    rw [show (5 : ZMod p) * (-8 * 5⁻¹) ^ 2 + 8 * (-8 * 5⁻¹) + 4 = 4 by linear_combination (64 * 5⁻¹) * i5,
      four_pow_m hp2]
  have hev := coeff_ciS_poly h8 h5 Q hQd
  rw [hQe, mul_one, hQ] at hev
  rw [cn, coeff_C_mul, coeff_RI_p hp2,
    show (4 + 3 * X : (PowerSeries (ZMod p))) * (-X * ciS p * coeff (p - 1) (ex p (Rx p ^ ((p - 1) / 2)) * IS p))
      = -(X * (ciS p * ((4 + 3 * X) * coeff (p - 1) (ex p (Rx p ^ ((p - 1) / 2)) * IS p)))) by ring,
    sig_aux hp2 h8, map_neg, coeff_X_mul_pred _ p (by omega)]
  rw [show ciS p * (ciS p ^ p * ((4 + 3 * X ^ p) * (5 * X ^ 2 + 8 * X + 4) ^ ((p - 1) / 2)))
      = ciS p ^ p * (ciS p * ((4 + 3 * X ^ p) * (5 * X ^ 2 + 8 * X + 4) ^ ((p - 1) / 2))) by ring,
    coeff_frob_inv 8 5 h8 _ hc _ _ (by omega)]
  rw [show ciS p * ((4 + 3 * X ^ p) * (5 * X ^ 2 + 8 * X + 4) ^ ((p - 1) / 2))
      = C 4 * (ciS p * (5 * X ^ 2 + 8 * X + 4) ^ ((p - 1) / 2))
        + X ^ p * (C 3 * (ciS p * (5 * X ^ 2 + 8 * X + 4) ^ ((p - 1) / 2))) by
      rw [map_ofNat, map_ofNat]; ring,
    map_add, coeff_C_mul, coeff_X_pow_mul', if_neg (by omega), add_zero, hev]
  ring

end OMA.T3


/-! Teil 3, Baustein j: the curve rho, setup. `A = K[t]`, `S = A[u]/(u² - t(6-t))`, `w = -t + u`.
`E = 1/d~` with `d~ = 32 + 8tz + (t²-3t)z²` has coefficients `e_k = 4⁻¹ 8⁻¹^(k+1) im(w^(k+1))`. -/

namespace OMA.T3

variable {p : ℕ} [hp : Fact p.Prime]


/-- `q = t(6-t)`. -/
noncomputable abbrev qq (p : ℕ) : Polynomial (ZMod p) := Polynomial.X * (6 - Polynomial.X)


/-- `w = -t + u`. -/
noncomputable def wq (p : ℕ) : QuadraticAlgebra (Polynomial (ZMod p)) (qq p) 0 := ⟨-Polynomial.X, 1⟩

/-- `5 + u`. -/
noncomputable def fv (p : ℕ) : QuadraticAlgebra (Polynomial (ZMod p)) (qq p) 0 := ⟨5, 1⟩

lemma im_alg_mul (a : (Polynomial (ZMod p))) (s : (QuadraticAlgebra (Polynomial (ZMod p)) (qq p) 0)) : (algebraMap (Polynomial (ZMod p)) (QuadraticAlgebra (Polynomial (ZMod p)) (qq p) 0) a * s).im = a * s.im := by
  simp [QuadraticAlgebra.algebraMap_eq]

lemma re_alg_mul (a : (Polynomial (ZMod p))) (s : (QuadraticAlgebra (Polynomial (ZMod p)) (qq p) 0)) : (algebraMap (Polynomial (ZMod p)) (QuadraticAlgebra (Polynomial (ZMod p)) (qq p) 0) a * s).re = a * s.re := by
  simp [QuadraticAlgebra.algebraMap_eq]

lemma wq_sq : wq p ^ 2 = -(algebraMap (Polynomial (ZMod p)) (QuadraticAlgebra (Polynomial (ZMod p)) (qq p) 0) (2 * (Polynomial.X : Polynomial (ZMod p))) * wq p) - algebraMap (Polynomial (ZMod p)) (QuadraticAlgebra (Polynomial (ZMod p)) (qq p) 0) (2 * (Polynomial.X : Polynomial (ZMod p)) ^ 2 - 6 * (Polynomial.X : Polynomial (ZMod p))) := by
  refine QuadraticAlgebra.ext ?_ ?_ <;> simp [wq, pow_two, QuadraticAlgebra.algebraMap_eq, qq] <;> ring

lemma im_wq_rec (k : ℕ) : (wq p ^ (k + 3)).im
    = -(2 * (Polynomial.X : Polynomial (ZMod p))) * (wq p ^ (k + 2)).im - (2 * (Polynomial.X : Polynomial (ZMod p)) ^ 2 - 6 * (Polynomial.X : Polynomial (ZMod p))) * (wq p ^ (k + 1)).im := by
  have e : wq p ^ (k + 3) = -(algebraMap (Polynomial (ZMod p)) (QuadraticAlgebra (Polynomial (ZMod p)) (qq p) 0) (2 * (Polynomial.X : Polynomial (ZMod p))) * wq p ^ (k + 2))
      - algebraMap (Polynomial (ZMod p)) (QuadraticAlgebra (Polynomial (ZMod p)) (qq p) 0) (2 * (Polynomial.X : Polynomial (ZMod p)) ^ 2 - 6 * (Polynomial.X : Polynomial (ZMod p))) * wq p ^ (k + 1) := by
    rw [show k + 3 = (k + 1) + 2 by ring, pow_add, wq_sq, show k + 2 = (k + 1) + 1 by ring, pow_succ]
    ring
  rw [e, QuadraticAlgebra.im_sub, QuadraticAlgebra.im_neg, im_alg_mul, im_alg_mul]
  ring

lemma im_wq_one : (wq p ^ 1).im = 1 := by simp [wq]

lemma im_wq_two : (wq p ^ 2).im = -(2 * (Polynomial.X : Polynomial (ZMod p))) := by simp [wq, pow_two]; ring

/-- Coefficients of `1/d~`: `e_k = 4⁻¹ 8⁻¹ (8⁻¹)^k im(w^(k+1))`. -/
noncomputable def ee (p : ℕ) (k : ℕ) : Polynomial (ZMod p) :=
  Polynomial.C ((4 : ZMod p)⁻¹ * 8⁻¹) * Polynomial.C (8 : ZMod p)⁻¹ ^ k * (wq p ^ (k + 1)).im

noncomputable def EE (p : ℕ) : PowerSeries (Polynomial (ZMod p)) := PowerSeries.mk (ee p)

/-- `d~ = 32 + 8tz + (t²-3t)z²`. -/
noncomputable def dT (p : ℕ) : PowerSeries (Polynomial (ZMod p)) :=
  PowerSeries.C 32 + PowerSeries.C (8 * Polynomial.X) * PowerSeries.X
    + PowerSeries.C (Polynomial.X ^ 2 - 3 * Polynomial.X) * PowerSeries.X ^ 2

lemma C8_inv (h8 : (8 : ZMod p) ≠ 0) : (8 : (Polynomial (ZMod p))) * Polynomial.C (8 : ZMod p)⁻¹ = 1 := by
  rw [show (8 : (Polynomial (ZMod p))) = Polynomial.C 8 from (map_ofNat _ 8).symm, ← map_mul, mul_inv_cancel₀ h8, map_one]

lemma C32 (h8 : (8 : ZMod p) ≠ 0) (h2 : (2 : ZMod p) ≠ 0) :
    (32 : (Polynomial (ZMod p))) * Polynomial.C ((4 : ZMod p)⁻¹ * 8⁻¹) = 1 := by
  have i8 : (8 : ZMod p) * 8⁻¹ = 1 := mul_inv_cancel₀ h8
  have h4 : (4 : ZMod p) ≠ 0 := by
    rw [show (4 : ZMod p) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2
  have i4 : (4 : ZMod p) * 4⁻¹ = 1 := mul_inv_cancel₀ h4
  rw [show (32 : (Polynomial (ZMod p))) = Polynomial.C 32 from (map_ofNat _ 32).symm, ← map_mul,
    show (32 : ZMod p) * (4⁻¹ * 8⁻¹) = 1 by linear_combination (8 * (8⁻¹ : ZMod p)) * i4 + i8, map_one]

lemma dT_mul_EE (h8 : (8 : ZMod p) ≠ 0) (h2 : (2 : ZMod p) ≠ 0) : dT p * EE p = 1 := by
  have h8i := C8_inv h8
  have h32 := C32 h8 h2
  set i8 := Polynomial.C (8 : ZMod p)⁻¹
  set ca := Polynomial.C ((4 : ZMod p)⁻¹ * 8⁻¹)
  refine PowerSeries.ext (fun k => ?_)
  rw [dT, add_mul, add_mul, map_add, map_add, mul_assoc, mul_assoc, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_one]
  rcases k with _ | _ | k
  · simp only [EE, PowerSeries.coeff_mk, ee, PowerSeries.coeff_zero_X_mul, if_pos rfl, zero_add, im_wq_one,
      show ¬ (2 ≤ 0) by omega, if_false, if_true]
    linear_combination h32
  · simp only [EE, PowerSeries.coeff_mk, ee, PowerSeries.coeff_succ_X_mul, show ¬ (2 ≤ 0 + 1) by omega, if_false,
      show ¬ (0 + 1 = 0) by omega, zero_add, im_wq_one, show (1 + 1 : ℕ) = 2 by rfl, im_wq_two]
    linear_combination (-8 * (Polynomial.X : Polynomial (ZMod p)) * ca) * h8i
  · simp only [EE, PowerSeries.coeff_mk, ee, PowerSeries.coeff_succ_X_mul, show 2 ≤ k + 1 + 1 by omega, if_true,
      show ¬ (k + 1 + 1 = 0) by omega, if_false, show k + 1 + 1 - 2 = k by omega,
      show k + 1 + 1 + 1 = k + 3 by ring, show k + 1 + 1 = k + 2 by ring, im_wq_rec]
    linear_combination (-(ca * i8 ^ k * (8 * (Polynomial.X : Polynomial (ZMod p)) * i8 * (wq p ^ (k + 2)).im
      + ((Polynomial.X : Polynomial (ZMod p)) ^ 2 - 3 * (Polynomial.X : Polynomial (ZMod p))) * (wq p ^ (k + 1)).im * (1 + 8 * i8)))) * h8i

end OMA.T3


/-! Teil 3, Baustein k: `Φ_J = [z^J] (5-t) r~^m / d~` via the quadratic algebra. -/

namespace OMA.T3

variable {p : ℕ} [hp : Fact p.Prime]


/-- `r~ = (1-t)² + 2t(t-3) z + t(t-4) z²` as a polynomial in `z` over `K[t]`. -/
noncomputable def rT (p : ℕ) : Polynomial (Polynomial (ZMod p)) :=
  Polynomial.C ((1 - Polynomial.X) ^ 2) + Polynomial.C (2 * Polynomial.X * (Polynomial.X - 3)) * Polynomial.X
    + Polynomial.C (Polynomial.X * (Polynomial.X - 4)) * Polynomial.X ^ 2

/-- `F = (5-t) r~^m`. -/
noncomputable def FF (p : ℕ) : Polynomial (Polynomial (ZMod p)) :=
  Polynomial.C (5 - Polynomial.X) * rT p ^ ((p - 1) / 2)

/-- `Φ_J = [z^J] F / d~`. -/
noncomputable def Phi (p : ℕ) (J : ℕ) : Polynomial (ZMod p) :=
  PowerSeries.coeff J ((FF p : PowerSeries (Polynomial (ZMod p))) * EE p)

lemma im_sum {ι : Type*} (s : Finset ι) (f : ι → (QuadraticAlgebra (Polynomial (ZMod p)) (qq p) 0)) : (∑ i ∈ s, f i).im = ∑ i ∈ s, (f i).im := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, QuadraticAlgebra.im_add, ih]

lemma Phi_scaled (h8 : (8 : ZMod p) ≠ 0) (h2 : (2 : ZMod p) ≠ 0) (J : ℕ) :
    (32 : (Polynomial (ZMod p))) * 8 ^ J * Phi p J
      = (∑ ij ∈ Finset.HasAntidiagonal.antidiagonal J, (algebraMap (Polynomial (ZMod p)) (QuadraticAlgebra (Polynomial (ZMod p)) (qq p) 0)) ((FF p).coeff ij.1 * 8 ^ ij.1) * wq p ^ (ij.2 + 1)).im := by
  have h8i := C8_inv (p := p) h8
  have h32 := C32 (p := p) h8 h2
  rw [Phi, PowerSeries.coeff_mul, Finset.mul_sum, im_sum]
  refine Finset.sum_congr rfl (fun ij hij => ?_)
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
  rw [Polynomial.coeff_coe, EE, PowerSeries.coeff_mk, ee, im_alg_mul, ← hij]
  have hk : ((8 : (Polynomial (ZMod p))) * Polynomial.C (8 : ZMod p)⁻¹) ^ ij.2 = 1 := by rw [h8i, one_pow]
  linear_combination ((FF p).coeff ij.1 * 8 ^ ij.1 * (wq p ^ (ij.2 + 1)).im * ((8 : (Polynomial (ZMod p))) * Polynomial.C 8⁻¹) ^ ij.2)
      * h32 + ((FF p).coeff ij.1 * 8 ^ ij.1 * (wq p ^ (ij.2 + 1)).im) * hk

lemma rho_wq : (algebraMap (Polynomial (ZMod p)) (QuadraticAlgebra (Polynomial (ZMod p)) (qq p) 0)) ((1 - (Polynomial.X : Polynomial (ZMod p))) ^ 2) * wq p ^ 2 + (algebraMap (Polynomial (ZMod p)) (QuadraticAlgebra (Polynomial (ZMod p)) (qq p) 0)) (2 * (Polynomial.X : Polynomial (ZMod p)) * ((Polynomial.X : Polynomial (ZMod p)) - 3)) * 8 * wq p + (algebraMap (Polynomial (ZMod p)) (QuadraticAlgebra (Polynomial (ZMod p)) (qq p) 0)) ((Polynomial.X : Polynomial (ZMod p)) * ((Polynomial.X : Polynomial (ZMod p)) - 4)) * 8 ^ 2
    = (algebraMap (Polynomial (ZMod p)) (QuadraticAlgebra (Polynomial (ZMod p)) (qq p) 0)) (-2 * (Polynomial.X : Polynomial (ZMod p)) * ((Polynomial.X : Polynomial (ZMod p)) - 5) ^ 2) * fv p := by
  refine QuadraticAlgebra.ext ?_ ?_ <;>
    simp [wq, fv, pow_two, QuadraticAlgebra.algebraMap_eq, qq, QuadraticAlgebra.re_ofNat,
      QuadraticAlgebra.im_ofNat] <;> ring

lemma homog_F (hp2 : p ≠ 2) :
    ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal (p - 1), (algebraMap (Polynomial (ZMod p)) (QuadraticAlgebra (Polynomial (ZMod p)) (qq p) 0)) ((FF p).coeff ij.1 * 8 ^ ij.1) * wq p ^ ij.2
      = (algebraMap (Polynomial (ZMod p)) (QuadraticAlgebra (Polynomial (ZMod p)) (qq p) 0)) ((5 - (Polynomial.X : Polynomial (ZMod p))) * (-2 * (Polynomial.X : Polynomial (ZMod p)) * ((Polynomial.X : Polynomial (ZMod p)) - 5) ^ 2) ^ ((p - 1) / 2)) * fv p ^ ((p - 1) / 2) := by
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.out.odd_of_ne_two hp2)
  have H := homog_pow (A := (QuadraticAlgebra (Polynomial (ZMod p)) (qq p) 0)) ((algebraMap (Polynomial (ZMod p)) (QuadraticAlgebra (Polynomial (ZMod p)) (qq p) 0)) ((1 - (Polynomial.X : Polynomial (ZMod p))) ^ 2)) ((algebraMap (Polynomial (ZMod p)) (QuadraticAlgebra (Polynomial (ZMod p)) (qq p) 0)) (2 * (Polynomial.X : Polynomial (ZMod p)) * ((Polynomial.X : Polynomial (ZMod p)) - 3))) ((algebraMap (Polynomial (ZMod p)) (QuadraticAlgebra (Polynomial (ZMod p)) (qq p) 0)) ((Polynomial.X : Polynomial (ZMod p)) * ((Polynomial.X : Polynomial (ZMod p)) - 4))) 8 (wq p)
    ((p - 1) / 2)
  rw [rho_wq] at H
  have hmap : (Polynomial.C ((algebraMap (Polynomial (ZMod p)) (QuadraticAlgebra (Polynomial (ZMod p)) (qq p) 0)) ((1 - (Polynomial.X : Polynomial (ZMod p))) ^ 2)) + Polynomial.C ((algebraMap (Polynomial (ZMod p)) (QuadraticAlgebra (Polynomial (ZMod p)) (qq p) 0)) (2 * (Polynomial.X : Polynomial (ZMod p)) * ((Polynomial.X : Polynomial (ZMod p)) - 3))) * Polynomial.X
      + Polynomial.C ((algebraMap (Polynomial (ZMod p)) (QuadraticAlgebra (Polynomial (ZMod p)) (qq p) 0)) ((Polynomial.X : Polynomial (ZMod p)) * ((Polynomial.X : Polynomial (ZMod p)) - 4))) * Polynomial.X ^ 2) = (rT p).map (algebraMap (Polynomial (ZMod p)) (QuadraticAlgebra (Polynomial (ZMod p)) (qq p) 0)) := by
    simp [rT, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow]
  rw [hmap, ← Polynomial.map_pow, show 2 * ((p - 1) / 2) = p - 1 by omega] at H
  simp only [Polynomial.coeff_map] at H
  rw [mul_pow, ← map_pow] at H
  rw [map_mul, mul_assoc, ← H, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun ij _ => ?_)
  rw [FF, Polynomial.coeff_C_mul, map_mul, map_mul, map_pow]
  simp only [map_ofNat]
  ring

end OMA.T3


/-! Teil 3, Baustein l: raw formulas for `Φ_(p-2)` and `Φ_(p-3)`. -/

namespace OMA.T3

variable {p : ℕ} [hp : Fact p.Prime]


/-- `P = (5-t)(-2t(t-5)²)^m`. -/
noncomputable def PP (p : ℕ) : Polynomial (ZMod p) :=
  (5 - Polynomial.X) * (-2 * Polynomial.X * (Polynomial.X - 5) ^ 2) ^ ((p - 1) / 2)

noncomputable def gS (p : ℕ) (ij : ℕ × ℕ) : QuadraticAlgebra (Polynomial (ZMod p)) (qq p) 0 :=
  algebraMap _ _ ((FF p).coeff ij.1 * 8 ^ ij.1) * wq p ^ ij.2

lemma sum_gS (hp2 : p ≠ 2) :
    ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal (p - 1), gS p ij = (algebraMap (Polynomial (ZMod p)) (QuadraticAlgebra (Polynomial (ZMod p)) (qq p) 0)) (PP p) * fv p ^ ((p - 1) / 2) :=
  homog_F hp2

lemma sum_gS_pm2 (hp2 : p ≠ 2) :
    ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal (p - 2), gS p (ij.1, ij.2 + 1)
      = (algebraMap (Polynomial (ZMod p)) (QuadraticAlgebra (Polynomial (ZMod p)) (qq p) 0)) (PP p) * fv p ^ ((p - 1) / 2) - gS p (p - 1, 0) := by
  have hp3 : 3 ≤ p := by have := hp.out.two_le; omega
  have h := sum_AD_succ' (gS p) (p - 2)
  rw [show p - 2 + 1 = p - 1 by omega, sum_gS hp2] at h
  rw [h]; ring

lemma Phi_pm2_raw (hp2 : p ≠ 2) (h8 : (8 : ZMod p) ≠ 0) (h2 : (2 : ZMod p) ≠ 0) :
    (32 : (Polynomial (ZMod p))) * 8 ^ (p - 2) * Phi p (p - 2) = PP p * (fv p ^ ((p - 1) / 2)).im := by
  rw [Phi_scaled h8 h2]
  have e := sum_gS_pm2 (p := p) hp2
  simp only [gS] at e
  rw [e, QuadraticAlgebra.im_sub, im_alg_mul, im_alg_mul, pow_zero, QuadraticAlgebra.im_one, mul_zero, sub_zero]

/-- `w̄ = -t - u`, the conjugate of `w`. -/
noncomputable def wm (p : ℕ) : QuadraticAlgebra (Polynomial (ZMod p)) (qq p) 0 := ⟨-Polynomial.X, -1⟩

lemma wm_mul_wq : wm p * wq p = (algebraMap (Polynomial (ZMod p)) (QuadraticAlgebra (Polynomial (ZMod p)) (qq p) 0)) (2 * (Polynomial.X : Polynomial (ZMod p)) ^ 2 - 6 * (Polynomial.X : Polynomial (ZMod p))) := by
  refine QuadraticAlgebra.ext ?_ ?_ <;> simp [wm, wq, QuadraticAlgebra.algebraMap_eq, qq] <;> ring

lemma Phi_pm3_raw (hp2 : p ≠ 2) (hp3 : p ≠ 3) (h8 : (8 : ZMod p) ≠ 0) (h2 : (2 : ZMod p) ≠ 0) :
    (2 * (Polynomial.X : Polynomial (ZMod p)) ^ 2 - 6 * (Polynomial.X : Polynomial (ZMod p))) * ((32 : (Polynomial (ZMod p))) * 8 ^ (p - 3) * Phi p (p - 3))
      = -(PP p * ((⟨(Polynomial.X : Polynomial (ZMod p)), 1⟩ : (QuadraticAlgebra (Polynomial (ZMod p)) (qq p) 0)) * fv p ^ ((p - 1) / 2)).im) + (FF p).coeff (p - 1) * 8 ^ (p - 1) := by
  have hp5 : 5 ≤ p := by
    have := hp.out.two_le
    rcases Nat.lt_or_ge p 5 with h | h
    · interval_cases p
      · exact absurd rfl hp2
      · exact absurd rfl hp3
      · exact absurd hp.out (by decide)
    · exact h
  rw [Phi_scaled h8 h2]
  have h1 := sum_gS_pm2 (p := p) hp2
  have h3 := sum_AD_succ' (fun ij : ℕ × ℕ => gS p (ij.1, ij.2 + 1)) (p - 3)
  rw [show p - 3 + 1 = p - 2 by omega] at h3
  simp only at h3
  have hw : ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal (p - 3), gS p (ij.1, ij.2 + 1 + 1)
      = wq p * ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal (p - 3), gS p (ij.1, ij.2 + 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun ij _ => ?_)
    simp only [gS]; ring
  rw [hw] at h3
  rw [h3] at h1
  have key : (algebraMap (Polynomial (ZMod p)) (QuadraticAlgebra (Polynomial (ZMod p)) (qq p) 0)) (2 * (Polynomial.X : Polynomial (ZMod p)) ^ 2 - 6 * (Polynomial.X : Polynomial (ZMod p))) * ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal (p - 3), gS p (ij.1, ij.2 + 1)
      = wm p * ((algebraMap (Polynomial (ZMod p)) (QuadraticAlgebra (Polynomial (ZMod p)) (qq p) 0)) (PP p) * fv p ^ ((p - 1) / 2) - gS p (p - 1, 0) - gS p (p - 2, 0 + 1)) := by
    rw [← h1, ← wm_mul_wq]; ring
  have key2 := congrArg QuadraticAlgebra.im key
  rw [im_alg_mul] at key2
  simp only [gS] at key2 ⊢
  rw [key2]
  have e1 : (wm p * ((algebraMap (Polynomial (ZMod p)) (QuadraticAlgebra (Polynomial (ZMod p)) (qq p) 0)) (PP p) * fv p ^ ((p - 1) / 2))).im = -(PP p * ((⟨(Polynomial.X : Polynomial (ZMod p)), 1⟩ : (QuadraticAlgebra (Polynomial (ZMod p)) (qq p) 0)) * fv p ^ ((p - 1) / 2)).im) := by
    rw [show wm p * ((algebraMap (Polynomial (ZMod p)) (QuadraticAlgebra (Polynomial (ZMod p)) (qq p) 0)) (PP p) * fv p ^ ((p - 1) / 2))
        = -((algebraMap (Polynomial (ZMod p)) (QuadraticAlgebra (Polynomial (ZMod p)) (qq p) 0)) (PP p) * ((⟨(Polynomial.X : Polynomial (ZMod p)), 1⟩ : (QuadraticAlgebra (Polynomial (ZMod p)) (qq p) 0)) * fv p ^ ((p - 1) / 2))) by
      rw [show wm p = -(⟨(Polynomial.X : Polynomial (ZMod p)), 1⟩ : (QuadraticAlgebra (Polynomial (ZMod p)) (qq p) 0)) by refine QuadraticAlgebra.ext ?_ ?_ <;> simp [wm]]; ring,
      QuadraticAlgebra.im_neg, im_alg_mul]
  have e2 : (wm p * ((algebraMap (Polynomial (ZMod p)) (QuadraticAlgebra (Polynomial (ZMod p)) (qq p) 0)) ((FF p).coeff (p - 1) * 8 ^ (p - 1)) * wq p ^ 0)).im
      = -((FF p).coeff (p - 1) * 8 ^ (p - 1)) := by
    rw [pow_zero, mul_one, mul_comm, im_alg_mul]; simp [wm]
  have e3 : (wm p * ((algebraMap (Polynomial (ZMod p)) (QuadraticAlgebra (Polynomial (ZMod p)) (qq p) 0)) ((FF p).coeff (p - 2) * 8 ^ (p - 2)) * wq p ^ (0 + 1))).im = 0 := by
    rw [zero_add, pow_one, show wm p * ((algebraMap (Polynomial (ZMod p)) (QuadraticAlgebra (Polynomial (ZMod p)) (qq p) 0)) ((FF p).coeff (p - 2) * 8 ^ (p - 2)) * wq p)
        = (algebraMap (Polynomial (ZMod p)) (QuadraticAlgebra (Polynomial (ZMod p)) (qq p) 0)) ((FF p).coeff (p - 2) * 8 ^ (p - 2)) * (wm p * wq p) by ring, wm_mul_wq, ← map_mul]
    simp [QuadraticAlgebra.algebraMap_eq]
  rw [mul_sub, mul_sub, QuadraticAlgebra.im_sub, QuadraticAlgebra.im_sub, e1, e2, e3]
  ring

end OMA.T3


/-! Teil 3, Baustein m: the values `[t^(p-1)] Φ_(p-2) = 0` and `[t^(p-2)] Φ_(p-3) = (-3)^m - 1`. -/

namespace OMA.T3

open Polynomial

variable {p : ℕ} [hp : Fact p.Prime]


lemma fv_succ (k : ℕ) : (fv p ^ (k + 1)).re = 5 * (fv p ^ k).re + qq p * (fv p ^ k).im ∧
    (fv p ^ (k + 1)).im = (fv p ^ k).re + 5 * (fv p ^ k).im := by
  rw [pow_succ]; constructor <;> simp [fv] <;> ring

lemma C_ofNat' (n : ℕ) [n.AtLeastTwo] : (Polynomial.C (OfNat.ofNat n : ZMod p)) = (OfNat.ofNat n : (Polynomial (ZMod p))) :=
  map_ofNat _ n

lemma coeff_ofNat_mul' (n : ℕ) [n.AtLeastTwo] (f : (Polynomial (ZMod p))) (j : ℕ) :
    ((OfNat.ofNat n : (Polynomial (ZMod p))) * f).coeff j = (OfNat.ofNat n : ZMod p) * f.coeff j := by
  rw [← C_ofNat', coeff_C_mul]

lemma coeff_qq_mul (I : (Polynomial (ZMod p))) (j : ℕ) : (qq p * I).coeff (j + 2) = 6 * I.coeff (j + 1) - I.coeff j := by
  have e : qq p * I = X * ((6 : (Polynomial (ZMod p))) * I) - X ^ 2 * I := by simp only [qq]; ring
  rw [e, coeff_sub, show j + 2 = (j + 1) + 1 by ring, coeff_X_mul, coeff_ofNat_mul',
    show j + 1 + 1 = j + 2 by ring, coeff_X_pow_mul]

lemma fv_deg (k : ℕ) : (∀ j, k < j → (fv p ^ k).re.coeff j = 0) ∧ (∀ j, k ≤ j → (fv p ^ k).im.coeff j = 0) := by
  induction k with
  | zero =>
    constructor
    · intro j hj; rw [pow_zero, QuadraticAlgebra.re_one, coeff_one, if_neg (by omega)]
    · intro j _; rw [pow_zero, QuadraticAlgebra.im_one, coeff_zero]
  | succ k ih =>
    obtain ⟨hr, hi⟩ := fv_succ (p := p) k
    obtain ⟨ihr, ihi⟩ := ih
    constructor
    · intro j hj
      obtain ⟨j', rfl⟩ : ∃ j', j = j' + 2 := ⟨j - 2, by omega⟩
      rw [hr, coeff_add, coeff_ofNat_mul', coeff_qq_mul, ihr _ (by omega), ihi _ (by omega), ihi _ (by omega)]
      ring
    · intro j hj
      rw [hi, coeff_add, coeff_ofNat_mul', ihr _ (by omega), ihi _ (by omega)]
      ring

lemma fv_eval (k : ℕ) : 3 * (fv p ^ k).im.eval 3 + (fv p ^ k).re.eval 3 = 8 ^ k := by
  induction k with
  | zero => rw [pow_zero, QuadraticAlgebra.im_one, QuadraticAlgebra.re_one]; simp
  | succ k ih =>
    obtain ⟨hr, hi⟩ := fv_succ (p := p) k
    rw [hr, hi]
    simp only [eval_add, eval_mul, qq, eval_X, eval_sub, eval_ofNat]
    linear_combination 8 * ih

/-- `O = im((t+u)(5+u)^m)`. -/
noncomputable def OO (p : ℕ) : Polynomial (ZMod p) :=
  ((⟨Polynomial.X, 1⟩ : QuadraticAlgebra (Polynomial (ZMod p)) (qq p) 0) * fv p ^ ((p - 1) / 2)).im

lemma OO_eq : OO p = (Polynomial.X : Polynomial (ZMod p)) * (fv p ^ ((p - 1) / 2)).im + (fv p ^ ((p - 1) / 2)).re := by
  simp [OO]

lemma OO_eval : (OO p).eval 3 = 8 ^ ((p - 1) / 2) := by
  rw [OO_eq, eval_add, eval_mul, eval_X, fv_eval]

lemma OO_coeff (j : ℕ) (hj : (p - 1) / 2 < j) : (OO p).coeff j = 0 := by
  obtain ⟨hr, hi⟩ := fv_deg (p := p) ((p - 1) / 2)
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  rw [OO_eq, coeff_add, coeff_X_mul, hi _ (by omega), hr _ hj, add_zero]

lemma frob_AA (a : ZMod p) : (X - C a : (Polynomial (ZMod p))) ^ p = X ^ p - C a := by
  rw [sub_pow_char, ← map_pow, ZMod.pow_card]

lemma PP_eq (hp2 : p ≠ 2) : PP p = C ((-2 : ZMod p) ^ ((p - 1) / 2)) * X ^ ((p - 1) / 2) * (5 - X ^ p) := by
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.out.odd_of_ne_two hp2)
  have hf := frob_AA (p := p) 5
  rw [C_ofNat'] at hf
  have e : (X - 5 : (Polynomial (ZMod p))) ^ p = ((X - 5) ^ 2) ^ ((p - 1) / 2) * (X - 5) := by
    rw [← pow_mul, ← pow_succ]; congr 1; omega
  rw [PP, mul_pow, mul_pow, map_pow, show (C (-2 : ZMod p)) = (-2 : (Polynomial (ZMod p))) by rw [map_neg, C_ofNat']]
  linear_combination (-((-2 : (Polynomial (ZMod p))) ^ ((p - 1) / 2) * X ^ ((p - 1) / 2))) * (e.symm.trans hf)

lemma R_p (hp2 : p ≠ 2) (h8 : (8 : ZMod p) ≠ 0) (h2 : (2 : ZMod p) ≠ 0) : (Phi p (p - 2)).coeff (p - 1) = 0 := by
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.out.odd_of_ne_two hp2)
  have raw := Phi_pm2_raw (p := p) hp2 h8 h2
  obtain ⟨hr, hi⟩ := fv_deg (p := p) ((p - 1) / 2)
  have hs : (32 : (Polynomial (ZMod p))) * 8 ^ (p - 2) = C ((32 : ZMod p) * 8 ^ (p - 2)) := by
    rw [map_mul, map_pow, C_ofNat', C_ofNat']
  have hsne : (32 : ZMod p) * 8 ^ (p - 2) ≠ 0 := by
    refine mul_ne_zero ?_ (pow_ne_zero _ h8)
    rw [show (32 : ZMod p) = 2 ^ 5 by norm_num]; exact pow_ne_zero _ h2
  rw [hs, PP_eq hp2] at raw
  have e := congrArg (fun f : (Polynomial (ZMod p)) => f.coeff (p - 1)) raw
  rw [coeff_C_mul, show C ((-2 : ZMod p) ^ ((p - 1) / 2)) * X ^ ((p - 1) / 2) * (5 - X ^ p)
      * (fv p ^ ((p - 1) / 2)).im
      = C ((-2 : ZMod p) ^ ((p - 1) / 2) * 5) * (X ^ ((p - 1) / 2) * (fv p ^ ((p - 1) / 2)).im)
        - C ((-2 : ZMod p) ^ ((p - 1) / 2)) * (X ^ ((p - 1) / 2 + p) * (fv p ^ ((p - 1) / 2)).im) by
      rw [map_mul, C_ofNat']; ring,
    coeff_sub, coeff_C_mul, coeff_C_mul, coeff_X_pow_mul', coeff_X_pow_mul', if_pos (by omega), if_neg (by omega),
    hi _ (by omega), mul_zero, mul_zero, sub_zero] at e
  exact (mul_eq_zero.mp e).resolve_left hsne

end OMA.T3


/-! Teil 3, Baustein n: `[t^(p-2)] Φ_(p-3) = (-3)^m - 1`. -/

namespace OMA.T3

open Polynomial

variable {p : ℕ} [hp : Fact p.Prime]


/-- `[t^(p-1)] (t-3)^(p-1) G = Σ_{j<p} 3^j G_j`. -/
lemma tev (G : (Polynomial (ZMod p))) : ((X - C 3) ^ (p - 1) * G).coeff (p - 1) = ∑ j ∈ Finset.range p, 3 ^ j * G.coeff j := by
  have hp1 := hp.out.two_le
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, show (p - 1).succ = p by omega,
    ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl (fun k hk => ?_)
  rw [Finset.mem_range] at hk
  dsimp only
  rw [show p - 1 - (p - 1 - k) = k by omega, show (X - C 3 : (Polynomial (ZMod p))) = X + C (-3) by rw [map_neg]; ring,
    coeff_X_add_C_pow, show p - 1 - (p - 1 - k) = k by omega, Nat.choose_symm (by omega : k ≤ p - 1),
    choose_pred_zmod k hk, ← mul_pow]
  norm_num

lemma tev_eval (G : (Polynomial (ZMod p))) (hG : G.natDegree < p) : ((X - C 3) ^ (p - 1) * G).coeff (p - 1) = G.eval 3 := by
  rw [tev, eval_eq_sum_range' hG]
  exact Finset.sum_congr rfl (fun j _ => mul_comm _ _)

lemma tev_eval' (G : (Polynomial (ZMod p))) (hG : G.natDegree ≤ p) :
    ((X - C 3) ^ (p - 1) * G).coeff (p - 1) = G.eval 3 - 3 ^ p * G.coeff p := by
  rw [tev, eval_eq_sum_range' (n := p + 1) (by omega), Finset.sum_range_succ]
  rw [mul_comm (G.coeff p), add_sub_cancel_right]
  exact Finset.sum_congr rfl (fun j _ => mul_comm _ _)

lemma rT_natDegree : (rT p).natDegree ≤ 2 := by unfold rT; compute_degree

lemma rT_coeff_two : (rT p).coeff 2 = X * (X - 4) := by
  simp only [rT, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
  norm_num

lemma FF_top (hp2 : p ≠ 2) : (FF p).coeff (p - 1) = (5 - X) * (X * (X - 4)) ^ ((p - 1) / 2) := by
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.out.odd_of_ne_two hp2)
  obtain ⟨m, hm⟩ : ∃ m, m = (p - 1) / 2 := ⟨_, rfl⟩
  rw [FF, coeff_C_mul, ← hm, show p - 1 = m * 2 by omega, coeff_pow_of_natDegree_le rT_natDegree, rT_coeff_two]

lemma R_pm1 (hp2 : p ≠ 2) (hp3 : p ≠ 3) (h8 : (8 : ZMod p) ≠ 0) (h2 : (2 : ZMod p) ≠ 0) (h3 : (3 : ZMod p) ≠ 0) :
    (Phi p (p - 3)).coeff (p - 2) = (-3) ^ ((p - 1) / 2) - 1 := by
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.out.odd_of_ne_two hp2)
  have hp5 : 5 ≤ p := by
    have := hp.out.two_le
    rcases Nat.lt_or_ge p 5 with h | h
    · interval_cases p
      · exact absurd rfl hp2
      · exact absurd rfl hp3
      · exact absurd hp.out (by decide)
    · exact h
  have raw := Phi_pm3_raw (p := p) hp2 hp3 h8 h2
  change _ = -(PP p * OO p) + _ at raw
  set m := (p - 1) / 2 with hm
  set Φ := Phi p (p - 3) with hΦ
  have h81 : (8 : (Polynomial (ZMod p))) ^ (p - 1) = 1 := by
    rw [← C_ofNat', ← map_pow, ZMod.pow_card_sub_one_eq_one h8, map_one]
  have h64 : (64 : (Polynomial (ZMod p))) * 8 ^ (p - 3) = 1 := by
    rw [show (64 : (Polynomial (ZMod p))) = 8 ^ 2 by norm_num, ← pow_add, show 2 + (p - 3) = p - 1 by omega, h81]
  have hC3 : (C 3 : (Polynomial (ZMod p))) = 3 := C_ofNat' 3
  rw [h81, mul_one, FF_top hp2, PP_eq hp2] at raw
  have hc : (C (-((-2 : ZMod p) ^ m * 5)) : (Polynomial (ZMod p))) = -(C ((-2 : ZMod p) ^ m) * 5) := by
    rw [map_neg, map_mul, C_ofNat']
  have hH : X * (X - C 3) * Φ = C (-((-2 : ZMod p) ^ m * 5)) * (X ^ m * OO p)
      + C ((-2 : ZMod p) ^ m) * (X ^ (m + p) * OO p) + (5 - X) * (X * (X - 4)) ^ m := by
    rw [hc, hC3]
    linear_combination (-(X * (X - 3) * Φ)) * h64 + raw
  -- left side
  have hL : ((X - C 3) ^ (p - 1) * (X * (X - C 3) * Φ)).coeff (p - 1) = -3 * Φ.coeff (p - 2) := by
    have e : (X - C 3 : (Polynomial (ZMod p))) ^ (p - 1) * (X * (X - C 3) * Φ) = X ^ (p + 1) * Φ - C 3 * (X * Φ) := by
      have e1 : (X - C 3 : (Polynomial (ZMod p))) ^ (p - 1) * (X - C 3) = X ^ p - C 3 := by
        rw [← pow_succ, show p - 1 + 1 = p by omega, frob_AA]
      linear_combination (X * Φ) * e1
    rw [e, coeff_sub, coeff_X_pow_mul', if_neg (by omega), coeff_C_mul, show p - 1 = (p - 2) + 1 by omega,
      coeff_X_mul]
    ring
  -- right side, three terms
  have hOd : (OO p).natDegree ≤ m := by
    rw [natDegree_le_iff_coeff_eq_zero]; intro N hN; exact OO_coeff N hN
  have t1 : ((X - C 3) ^ (p - 1) * (X ^ m * OO p)).coeff (p - 1) = 3 ^ m * 8 ^ m := by
    rw [tev_eval _ (by
      calc (X ^ m * OO p).natDegree ≤ m + m := natDegree_mul_le.trans (by
            rw [natDegree_X_pow]; omega)
        _ < p := by omega), eval_mul, eval_pow, eval_X, OO_eval]
  have t2 : ((X - C 3) ^ (p - 1) * (X ^ (m + p) * OO p)).coeff (p - 1) = 0 := by
    rw [mul_left_comm, coeff_X_pow_mul', if_neg (by omega)]
  have hQd1 : (5 - X : (Polynomial (ZMod p))).natDegree ≤ 1 := by compute_degree
  have hQd2 : ((X * (X - 4)) ^ m : (Polynomial (ZMod p))).natDegree ≤ m * 2 := by
    have : (X * (X - 4) : (Polynomial (ZMod p))).natDegree ≤ 2 := by compute_degree
    exact natDegree_pow_le.trans (Nat.mul_le_mul_left m this)
  have hQp : ((5 - X) * (X * (X - 4)) ^ m : (Polynomial (ZMod p))).coeff p = -1 := by
    have hX2 : (X * (X - 4) : (Polynomial (ZMod p))).natDegree ≤ 2 := by compute_degree
    have e : ((5 - X) * (X * (X - 4)) ^ m : (Polynomial (ZMod p))).coeff (1 + m * 2) = -1 := by
      rw [coeff_mul_add_eq_of_natDegree_le hQd1 hQd2, coeff_pow_of_natDegree_le hX2]
      simp [coeff_X, coeff_one, coeff_C]
    rwa [show 1 + m * 2 = p by omega] at e
  have t3 : (((X - C 3) ^ (p - 1) * ((5 - X) * (X * (X - 4)) ^ m) : (Polynomial (ZMod p)))).coeff (p - 1)
      = 2 * (-3) ^ m + 3 := by
    rw [tev_eval' _ ((natDegree_mul_le.trans (Nat.add_le_add hQd1 hQd2)).trans (by omega)), hQp, ZMod.pow_card]
    simp only [eval_mul, eval_sub, eval_pow, eval_X, eval_ofNat]
    ring
  have hR := congrArg (fun f : (Polynomial (ZMod p)) => ((X - C 3) ^ (p - 1) * f).coeff (p - 1)) hH
  have s1 : ((X - C 3) ^ (p - 1) * (C (-((-2 : ZMod p) ^ m * 5)) * (X ^ m * OO p))).coeff (p - 1)
      = -((-2 : ZMod p) ^ m * 5) * (3 ^ m * 8 ^ m) := by rw [mul_left_comm, coeff_C_mul, t1]
  have s2 : ((X - C 3) ^ (p - 1) * (C ((-2 : ZMod p) ^ m) * (X ^ (m + p) * OO p))).coeff (p - 1) = 0 := by
    rw [mul_left_comm, coeff_C_mul, t2, mul_zero]
  rw [hL, mul_add, mul_add, coeff_add, coeff_add, s1, s2, t3] at hR
  have h16 : (16 : ZMod p) ^ m = 1 := by
    rw [show (16 : ZMod p) = 4 ^ 2 by norm_num, ← pow_mul, mul_comm, pow_mul, four_pow_m hp2, one_pow]
  have e48 : (-2 : ZMod p) ^ m * 3 ^ m * 8 ^ m = (-3) ^ m := by
    rw [← mul_pow, ← mul_pow, show (-2 : ZMod p) * 3 * 8 = -3 * 16 by norm_num, mul_pow, h16, mul_one]
  have h3c : (3 : ZMod p) * (Φ.coeff (p - 2) - ((-3) ^ m - 1)) = 0 := by linear_combination -hR + 5 * e48
  rcases mul_eq_zero.mp h3c with h | h
  · exact absurd h h3
  · exact sub_eq_zero.mp h

end OMA.T3


/-! Teil 3, Baustein o: the rho term in `B = K⟦z⟧⟦x⟧` via `Ψ : K[t]⟦z⟧ → B`, `t ↦ x`. -/

namespace OMA.T3

open PowerSeries

variable {p : ℕ} [hp : Fact p.Prime]


/-- `Ψ : K[t]⟦z⟧ → K⟦z⟧⟦x⟧` with `t ↦ x`, `z ↦ z` (outer variable of the target is `x`). -/
noncomputable def Psi (p : ℕ) : PowerSeries (Polynomial (ZMod p)) →+* PowerSeries (PowerSeries (ZMod p)) :=
  swap.comp (PowerSeries.map Polynomial.coeToPowerSeries.ringHom)

lemma coeff_Psi (g : PowerSeries (Polynomial (ZMod p))) (i j : ℕ) : coeff j (coeff i (Psi p g)) = (coeff j g).coeff i := by
  rw [Psi, RingHom.comp_apply, coeff_swap, PowerSeries.coeff_map]
  exact Polynomial.coeff_coe _ _

lemma Psi_X : Psi p (X : PowerSeries (Polynomial (ZMod p))) = C X := by
  rw [Psi, RingHom.comp_apply, PowerSeries.map_X, swap_X]

lemma Psi_CX : Psi p (C (Polynomial.X : (Polynomial (ZMod p)))) = X := by
  rw [Psi, RingHom.comp_apply, PowerSeries.map_C]
  rw [show (Polynomial.coeToPowerSeries.ringHom (Polynomial.X : (Polynomial (ZMod p)))) = (X : (PowerSeries (ZMod p))) from Polynomial.coe_X, swap_CX]

lemma coe_rT : ((rT p : Polynomial (Polynomial (ZMod p))) : PowerSeries (Polynomial (ZMod p))) = C ((1 - Polynomial.X) ^ 2)
    + C (2 * Polynomial.X * (Polynomial.X - 3)) * X + C (Polynomial.X * (Polynomial.X - 4)) * X ^ 2 := by
  simp only [rT, Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_X, Polynomial.coe_pow]

lemma Psi_rT : Psi p ((rT p : Polynomial (Polynomial (ZMod p))) : PowerSeries (Polynomial (ZMod p))) = ex p (Rx p) := by
  rw [coe_rT]
  simp only [map_add, map_mul, map_pow, map_sub, map_one, map_ofNat, Psi_CX, Psi_X]
  simp only [Rx, ex, map_add, map_mul, map_pow, map_neg, map_one, map_ofNat, Polynomial.coeToPowerSeries.ringHom_apply,
    Polynomial.coe_C, Polynomial.coe_X]
  ring

lemma Psi_dT : Psi p (dT p) = (X * C X) ^ 2 + C (8 - 3 * X) * (X * C X) + 32 := by
  simp only [dT, map_add, map_mul, map_pow, map_sub, map_ofNat, Psi_CX, Psi_X]
  ring

lemma Psi_EE (h8 : (8 : ZMod p) ≠ 0) (h2 : (2 : ZMod p) ≠ 0) :
    ((X * C X) ^ 2 + C (8 - 3 * X) * (X * C X) + 32 : (PowerSeries (PowerSeries (ZMod p)))) * Psi p (EE p) = 1 := by
  rw [← Psi_dT, ← map_mul, dT_mul_EE h8 h2, map_one]

/-- The rho term: `cn n (r~^m · Y(5z - Y) / d(Y)) = [t^(n-1)] Φ_(n-2)`. -/
lemma rho_cn (n : ℕ) (hn : 2 ≤ n) :
    cn n (ex p (Rx p ^ ((p - 1) / 2)) * (X * C X * (C (5 * X) - X * C X)) * Psi p (EE p))
      = (Phi p (n - 2)).coeff (n - 1) := by
  have e : ex p (Rx p ^ ((p - 1) / 2)) * (X * C X * (C (5 * X) - X * C X)) * Psi p (EE p)
      = Psi p (X ^ 2 * (C Polynomial.X * (((FF p : Polynomial (Polynomial (ZMod p))) : PowerSeries (Polynomial (ZMod p))) * EE p))) := by
    rw [FF, Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_C]
    simp only [map_mul, map_pow, map_sub, map_ofNat, Psi_CX, Psi_X, Psi_rT]
    ring
  rw [e, cn, coeff_Psi, coeff_X_pow_mul', if_pos hn, coeff_C_mul, Phi]
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [Polynomial.coeff_X_mul, Nat.add_sub_cancel]

end OMA.T3


/-! Teil 3, Baustein p: `16 Φ(r) = U16/V16` and the evaluation of `cn n (r~^m U16(Y)/V16(Y))` at `n = p-1, p`. -/

namespace OMA.T3

open PowerSeries

variable {p : ℕ} [hp : Fact p.Prime]


/-- `c + r`, `c = 8 + 5z`. -/
noncomputable def Vs (p : ℕ) : Polynomial (PowerSeries (ZMod p)) := Polynomial.C (8 + 5 * X) + Polynomial.X

/-- `r² + (8 - 3z) r + 32`. -/
noncomputable def Vr (p : ℕ) : Polynomial (PowerSeries (ZMod p)) :=
  Polynomial.X ^ 2 + Polynomial.C (8 - 3 * X) * Polynomial.X + 32

/-- `16 Φ = U16 / V16`. -/
noncomputable def U16 (p : ℕ) : Polynomial (PowerSeries (ZMod p)) :=
  -3 * (Vs p * Vr p) + 10 * (4 + 3 * Polynomial.X) * Vr p
    + 27 * (Polynomial.X * (Polynomial.C (5 * X) - Polynomial.X)) * Vs p

noncomputable def V16 (p : ℕ) : Polynomial (PowerSeries (ZMod p)) := Vs p * Vr p

lemma ev_Vs (g : (PowerSeries (PowerSeries (ZMod p)))) : Polynomial.eval₂ C g (Vs p) = C (8 + 5 * X) + g := by
  simp only [Vs, Polynomial.eval₂_add, Polynomial.eval₂_C, Polynomial.eval₂_X]

lemma ev_Vr (g : (PowerSeries (PowerSeries (ZMod p)))) : Polynomial.eval₂ C g (Vr p) = g ^ 2 + C (8 - 3 * X) * g + 32 := by
  simp only [Vr, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X,
    Polynomial.eval₂_X_pow, Polynomial.eval₂_ofNat]

lemma ev_U16 (g : (PowerSeries (PowerSeries (ZMod p)))) : Polynomial.eval₂ C g (U16 p)
    = -3 * ((C (8 + 5 * X) + g) * (g ^ 2 + C (8 - 3 * X) * g + 32)) + 10 * (4 + 3 * g) * (g ^ 2 + C (8 - 3 * X) * g + 32)
      + 27 * (g * (C (5 * X) - g)) * (C (8 + 5 * X) + g) := by
  rw [← ev_Vs, ← ev_Vr]
  simp only [U16, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X,
    Polynomial.eval₂_ofNat, Polynomial.eval₂_neg, Polynomial.eval₂_sub]

lemma ev_V16 (g : (PowerSeries (PowerSeries (ZMod p)))) : Polynomial.eval₂ C g (V16 p)
    = (C (8 + 5 * X) + g) * (g ^ 2 + C (8 - 3 * X) * g + 32) := by
  rw [V16, Polynomial.eval₂_mul, ev_Vs, ev_Vr]

lemma IS_Psi_mul (h8 : (8 : ZMod p) ≠ 0) (h2 : (2 : ZMod p) ≠ 0) :
    Polynomial.eval₂ C (X * C X) (V16 p) * (IS p * Psi p (EE p)) = 1 := by
  rw [ev_V16]
  have hs := IS_mul h8
  have hr := Psi_EE h8 h2
  linear_combination ((X * C X) ^ 2 + C (8 - 3 * X) * (X * C X) + 32) * Psi p (EE p) * hs + hr

lemma cn_CC_mul (n : ℕ) (c : ZMod p) (f : (PowerSeries (PowerSeries (ZMod p)))) : cn n (C (C c) * f) = c * cn n f := by
  rw [cn, coeff_C_mul, coeff_C_mul, cn]

lemma split16 (h8 : (8 : ZMod p) ≠ 0) (h2 : (2 : ZMod p) ≠ 0) (R : (PowerSeries (PowerSeries (ZMod p)))) :
    R * Polynomial.eval₂ C (X * C X) (U16 p) * (IS p * Psi p (EE p))
      = C (C 27) * R - C (C 50) * (C (4 + 3 * X) * (R * IS p))
        + C (C 27) * (R * (X * C X * (C (5 * X) - X * C X)) * Psi p (EE p)) := by
  have hs := IS_mul h8
  have hr := Psi_EE h8 h2
  rw [ev_U16]
  have c27 : (C (C 27) : (PowerSeries (PowerSeries (ZMod p)))) = 27 := by rw [map_ofNat, map_ofNat]
  have c50 : (C (C 50) : (PowerSeries (PowerSeries (ZMod p)))) = 50 := by rw [map_ofNat, map_ofNat]
  have c4 : (C (4 + 3 * X) : (PowerSeries (PowerSeries (ZMod p)))) = 4 + 3 * C X := by rw [map_add, map_mul, map_ofNat, map_ofNat]
  have c8 : (C (8 + 5 * X) : (PowerSeries (PowerSeries (ZMod p)))) = 8 + 5 * C X := by rw [map_add, map_mul, map_ofNat, map_ofNat]
  rw [c27, c50, c4]
  rw [c8] at hs ⊢
  set Y : (PowerSeries (PowerSeries (ZMod p))) := X * C X
  set Is := IS p
  set Ir := Psi p (EE p)
  set ρn : (PowerSeries (PowerSeries (ZMod p))) := Y * (C (5 * X) - Y)
  linear_combination R * (27 + 27 * (ρn * Ir)) * hs
    + R * (-3 * ((8 + 5 * C X + Y) * Is) + 10 * (4 + 3 * Y) * Is) * hr

/-- Value at `n = p - 1`: `27 (-3)^m - 25 · 5^m`. -/
theorem D_pm1 (hp2 : p ≠ 2) (hp3 : p ≠ 3) (h8 : (8 : ZMod p) ≠ 0) (h2 : (2 : ZMod p) ≠ 0) (h3 : (3 : ZMod p) ≠ 0) :
    cn (p - 1) (ex p (Rx p ^ ((p - 1) / 2)) * Polynomial.eval₂ C (X * C X) (U16 p) * (IS p * Psi p (EE p)))
      = 27 * (-3) ^ ((p - 1) / 2) - 25 * 5 ^ ((p - 1) / 2) := by
  have hp5 : 5 ≤ p := by
    have := hp.out.two_le
    rcases Nat.lt_or_ge p 5 with h | h
    · interval_cases p
      · exact absurd rfl hp2
      · exact absurd rfl hp3
      · exact absurd hp.out (by decide)
    · exact h
  rw [split16 h8 h2, cn_add, cn_sub, cn_CC_mul, cn_CC_mul, cn_CC_mul, cn_R_pm1 hp2, sig_pm1 hp2 h8,
    rho_cn (p - 1) (by omega), show p - 1 - 2 = p - 3 by omega, show p - 1 - 1 = p - 2 by omega,
    R_pm1 hp2 hp3 h8 h2 h3]
  have i8 : (8 : ZMod p) * 8⁻¹ = 1 := mul_inv_cancel₀ h8
  linear_combination (-(25 : ZMod p)) * 5 ^ ((p - 1) / 2) * i8

/-- Value at `n = p`: `25/8`. -/
theorem D_p (hp2 : p ≠ 2) (h8 : (8 : ZMod p) ≠ 0) (h2 : (2 : ZMod p) ≠ 0) (h5 : (5 : ZMod p) ≠ 0) :
    cn p (ex p (Rx p ^ ((p - 1) / 2)) * Polynomial.eval₂ C (X * C X) (U16 p) * (IS p * Psi p (EE p)))
      = 25 * 8⁻¹ := by
  have hp1 := hp.out.two_le
  have hp3 : 3 ≤ p := by
    rcases Nat.lt_or_ge p 3 with h | h
    · interval_cases p; exact absurd rfl hp2
    · exact h
  rw [split16 h8 h2, cn_add, cn_sub, cn_CC_mul, cn_CC_mul, cn_CC_mul, cn_R_p hp2, sig_p hp2 h8 h5,
    rho_cn p (by omega), R_p hp2 h8 h2]
  have i8 : (8 : ZMod p) * 8⁻¹ = 1 := mul_inv_cancel₀ h8
  linear_combination (25 : ZMod p) * 8⁻¹ * i8

end OMA.T3


/-! Teil 3, Baustein q: the series `f = U16/V16` in `r`, the boundary term, and KEY with the values. -/

namespace OMA.T3

open PowerSeries

variable {p : ℕ} [hp : Fact p.Prime]


lemma V16_coeff0 : (V16 p).coeff 0 = (8 + 5 * X) * 32 := by
  rw [Polynomial.coeff_zero_eq_eval_zero, V16, Vs, Vr]
  simp

lemma U16_coeff0 : (U16 p).coeff 0 = -3 * ((8 + 5 * X) * 32) + 10 * 4 * 32 := by
  rw [Polynomial.coeff_zero_eq_eval_zero, U16, Vs, Vr]
  simp

lemma V16_unit (h8 : (8 : ZMod p) ≠ 0) (h2 : (2 : ZMod p) ≠ 0) : IsUnit ((V16 p).coeff 0) := by
  rw [V16_coeff0]
  refine IsUnit.mul (IsUnit.of_mul_eq_one _ (ciS_mul h8)) ?_
  have h32 : (32 : ZMod p) ≠ 0 := by
    rw [show (32 : ZMod p) = 2 ^ 5 by norm_num]; exact pow_ne_zero _ h2
  refine IsUnit.of_mul_eq_one (C (32 : ZMod p)⁻¹) ?_
  rw [show (32 : (PowerSeries (ZMod p))) = C 32 from (map_ofNat C 32).symm, ← map_mul, mul_inv_cancel₀ h32, map_one]

/-- `f = U16 / V16` as a power series in `r` over `K⟦z⟧`. -/
noncomputable def ff (p : ℕ) [Fact p.Prime] (h8 : (8 : ZMod p) ≠ 0) (h2 : (2 : ZMod p) ≠ 0) : PowerSeries (PowerSeries (ZMod p)) :=
  (U16 p : PowerSeries (PowerSeries (ZMod p))) * invOfUnit (V16 p : PowerSeries (PowerSeries (ZMod p))) (V16_unit h8 h2).unit

lemma ff_spec (h8 : (8 : ZMod p) ≠ 0) (h2 : (2 : ZMod p) ≠ 0) :
    ((V16 p : PowerSeries (PowerSeries (ZMod p)))) * ff p h8 h2 = U16 p := by
  rw [ff, mul_left_comm, mul_invOfUnit, mul_one]
  rw [IsUnit.unit_spec, ← Polynomial.coeff_coe, coeff_zero_eq_constantCoeff_apply]

lemma ff_zero (h8 : (8 : ZMod p) ≠ 0) (h2 : (2 : ZMod p) ≠ 0) :
    coeff 0 (ff p h8 h2) = C (-3) + C 40 * ciS p := by
  have e : (V16 p).coeff 0 * coeff 0 (ff p h8 h2) = (U16 p).coeff 0 := by
    have := congrArg constantCoeff (ff_spec h8 h2)
    rwa [map_mul, ← coeff_zero_eq_constantCoeff_apply, ← coeff_zero_eq_constantCoeff_apply,
      ← coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe, Polynomial.coeff_coe] at this
  rw [V16_coeff0, U16_coeff0] at e
  have hc := ciS_mul h8
  have h32 : (32 : ZMod p) ≠ 0 := by
    rw [show (32 : ZMod p) = 2 ^ 5 by norm_num]; exact pow_ne_zero _ h2
  have i32 : (32 : (PowerSeries (ZMod p))) * C (32 : ZMod p)⁻¹ = 1 := by
    rw [show (32 : (PowerSeries (ZMod p))) = C 32 from (map_ofNat C 32).symm, ← map_mul, mul_inv_cancel₀ h32, map_one]
  rw [map_neg, C_ofNat 3, C_ofNat 40]
  set f0 := coeff 0 (ff p h8 h2)
  linear_combination (ciS p * C (32 : ZMod p)⁻¹) * e - (f0 + 3) * (32 * C (32 : ZMod p)⁻¹) * hc
    - (f0 + 3 - 40 * ciS p) * i32

lemma bdry (h8 : (8 : ZMod p) ≠ 0) (h2 : (2 : ZMod p) ≠ 0) :
    coeff p (coeff 0 (ff p h8 h2)) + 3 * coeff 0 (coeff 0 (ff p h8 h2)) = 6 - 25 * 8⁻¹ := by
  have hp1 := hp.out.two_le
  rw [ff_zero, map_add, map_add, coeff_C, coeff_C, coeff_C_mul, coeff_C_mul, coeff_ciS, coeff_ciS,
    if_neg (by omega), if_pos rfl, pow_succ, ZMod.pow_card, ZMod.pow_card]
  have i8 : (8 : ZMod p) * 8⁻¹ = 1 := mul_inv_cancel₀ h8
  linear_combination (-25 * (8 : ZMod p)⁻¹ + 15) * i8

/-- KEY together with the values: `16 L(p-1) = 27 (-3)^m - 25 · 5^m` and `16 L(p) = 6`. -/
theorem keyD (hp2 : p ≠ 2) (hp3 : p ≠ 3) (h8 : (8 : ZMod p) ≠ 0) (h2 : (2 : ZMod p) ≠ 0) (h3 : (3 : ZMod p) ≠ 0)
    (h5 : (5 : ZMod p) ≠ 0) (Ni : (PowerSeries (PowerSeries (ZMod p)))) (hN : ex p (Nx p) * Ni = 1) (I1 : (PowerSeries (PowerSeries (ZMod p))))
    (h1 : Polynomial.eval₂ C (X * (C X * Ni)) (V16 p) * I1 = 1) :
    cn (p - 1) (ex p (Nx p) ^ (p - 1) * Polynomial.eval₂ C (X * (C X * Ni)) (U16 p) * I1)
        = 27 * (-3) ^ ((p - 1) / 2) - 25 * 5 ^ ((p - 1) / 2)
      ∧ cn p (ex p (Nx p) ^ p * Polynomial.eval₂ C (X * (C X * Ni)) (U16 p) * I1) = 6 := by
  have hp1 := hp.out.two_le
  have hk := fun n hn => key hp2 (U16 p) (V16 p) (ff p h8 h2) (ff_spec h8 h2) Ni hN I1
    (IS p * Psi p (EE p)) h1 (IS_Psi_mul h8 h2) n hn
  refine ⟨?_, ?_⟩
  · rw [hk (p - 1) (by omega), if_neg (by omega), add_zero, D_pm1 hp2 hp3 h8 h2 h3]
  · rw [hk p le_rfl, if_pos rfl, D_p hp2 h8 h2 h5, bdry h8 h2]
    ring

end OMA.T3


/-! Teil 3, Baustein r: bridge from the constant term in `Ex ℤ K` (R1) to `cn` in `B = K⟦z⟧⟦x⟧`. -/

namespace OMA.T3

open PowerSeries OMA.A329478

variable {p : ℕ} [hp : Fact p.Prime]


/-- `Θ : K⟦x⟧⟦y⟧ → Ex ℤ K` (outer variable `y`, inner `x`). -/
noncomputable def Th (p : ℕ) : PowerSeries (PowerSeries (ZMod p)) →+* Ex ℤ (ZMod p) :=
  (HahnSeries.ofPowerSeries ℤ (HahnSeries ℤ (ZMod p))).comp
    (PowerSeries.map (HahnSeries.ofPowerSeries ℤ (ZMod p)))

lemma Th_X : Th p X = yy ℤ (ZMod p) 1 := by
  rw [Th, RingHom.comp_apply, map_X, HahnSeries.ofPowerSeries_X, yy]

lemma Th_CX : Th p (C X) = xx ℤ (ZMod p) := by
  rw [Th, RingHom.comp_apply, map_C, HahnSeries.ofPowerSeries_C, HahnSeries.ofPowerSeries_X, xx]

lemma xxi_yyi_pow (n : ℕ) : xxi ℤ (ZMod p) ^ n * yyi ℤ (ZMod p) 1 ^ n
    = HahnSeries.single (-(n : ℤ)) (HahnSeries.single (-(n : ℤ)) (1 : ZMod p)) := by
  rw [xxi, yyi, ← map_pow, HahnSeries.single_pow, HahnSeries.single_pow, one_pow, one_pow, C_eq_single',
    HahnSeries.single_mul_single, zero_add, mul_one]
  simp

lemma CT_Th (n : ℕ) (G : (PowerSeries (PowerSeries (ZMod p)))) :
    CT ℤ (ZMod p) (xxi ℤ (ZMod p) ^ n * yyi ℤ (ZMod p) 1 ^ n * Th p G) = coeff n (coeff n G) := by
  rw [xxi_yyi_pow]
  show ((HahnSeries.single (-(n : ℤ)) (HahnSeries.single (-(n : ℤ)) (1 : ZMod p)) * Th p G).coeff 0).coeff 0 = _
  have e1 := HahnSeries.coeff_single_mul_add (r := HahnSeries.single (-(n : ℤ)) (1 : ZMod p)) (x := Th p G)
    (a := (n : ℤ)) (b := -(n : ℤ))
  rw [add_neg_cancel] at e1
  rw [e1]
  have e2 := HahnSeries.coeff_single_mul_add (r := (1 : ZMod p)) (x := (Th p G).coeff (n : ℤ))
    (a := (n : ℤ)) (b := -(n : ℤ))
  rw [add_neg_cancel] at e2
  rw [e2, one_mul, Th, RingHom.comp_apply, HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_map,
    HahnSeries.ofPowerSeries_apply_coeff]

/-- `F = Frho(x, y) Fsig(x, y)` in `K⟦x⟧⟦y⟧`. -/
lemma FF0_unit (h2 : (2 : ZMod p) ≠ 0) : IsUnit (Frho (C X : (PowerSeries (PowerSeries (ZMod p)))) X * Fsig (C X : (PowerSeries (PowerSeries (ZMod p)))) X) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, map_mul, Frho_map, Fsig_map, constantCoeff_C, constantCoeff_X,
    PowerSeries.isUnit_iff_constantCoeff, map_mul, Frho_map, Fsig_map, constantCoeff_X, map_zero]
  have h : Frho (0 : ZMod p) 0 * Fsig 0 0 = 2 ^ 8 := by unfold Frho Fsig; norm_num
  rw [h]
  exact (pow_ne_zero 8 h2).isUnit

/-- The substitution `y = z(1+x)` followed by the swap: `B_(y outer) → B_(x outer)`. -/
noncomputable def Sb (p : ℕ) : PowerSeries (PowerSeries (ZMod p)) →+* PowerSeries (PowerSeries (ZMod p)) :=
  swap.comp (PowerSeries.rescale (1 + X : PowerSeries (ZMod p)))

lemma rescale_C' (a r : (PowerSeries (ZMod p))) : PowerSeries.rescale a (C r : (PowerSeries (PowerSeries (ZMod p)))) = C r := by
  ext n : 1
  rw [coeff_rescale, coeff_C]
  split_ifs with h
  · rw [h, pow_zero, one_mul]
  · rw [mul_zero]

lemma Sb_CX : Sb p (C X) = X := by
  rw [Sb, RingHom.comp_apply, rescale_C', swap_CX]

lemma Sb_X : Sb p X = (1 + X) * C X := by
  simp only [Sb, RingHom.comp_apply, rescale_X, map_mul, map_add, map_one, swap_X, swap_CX]

lemma ex_Nx : ex p (Nx p) = (1 + C X) ^ 2 + (1 + C X) * (1 + 2 * C X) * X + C X * (1 + C X) * X ^ 2 := by
  simp only [Nx, ex, map_add, map_mul, map_pow, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C,
    Polynomial.coe_X, map_one, map_ofNat]
  try ring

/-- `L(n) = cn n (N'^n · Sb(num · Inv))`. -/
lemma CT_eq_cn (n : ℕ) (Inv : (PowerSeries (PowerSeries (ZMod p)))) :
    CT ℤ (ZMod p) ((NN (xx ℤ (ZMod p)) (yy ℤ (ZMod p) 1) * xxi ℤ (ZMod p) * yyi ℤ (ZMod p) 1) ^ n
        * (num (xx ℤ (ZMod p)) (yy ℤ (ZMod p) 1) * Th p Inv))
      = cn n (ex p (Nx p) ^ n * Sb p (num (C X : (PowerSeries (PowerSeries (ZMod p)))) X * Inv)) := by
  have e : (NN (xx ℤ (ZMod p)) (yy ℤ (ZMod p) 1) * xxi ℤ (ZMod p) * yyi ℤ (ZMod p) 1) ^ n
        * (num (xx ℤ (ZMod p)) (yy ℤ (ZMod p) 1) * Th p Inv)
      = xxi ℤ (ZMod p) ^ n * yyi ℤ (ZMod p) 1 ^ n * Th p (NN (C X : (PowerSeries (PowerSeries (ZMod p)))) X ^ n * (num (C X : (PowerSeries (PowerSeries (ZMod p)))) X * Inv)) := by
    rw [map_mul, map_mul, map_pow, NN_map, num_map, Th_X, Th_CX]
    ring
  rw [e, CT_Th]
  -- rescale: coeff n (rescale G) = (1+x)^n coeff n G
  set H : (PowerSeries (PowerSeries (ZMod p))) := num (C X : (PowerSeries (PowerSeries (ZMod p)))) X * Inv
  set N' : (PowerSeries (PowerSeries (ZMod p))) := (1 + C X) * (1 + X) * (1 + X + C X * X)
  have hR : PowerSeries.rescale (1 + X : (PowerSeries (ZMod p))) (NN (C X : (PowerSeries (PowerSeries (ZMod p)))) X) = C (1 + X) * N' := by
    rw [NN_map, rescale_C', rescale_X, NN_eq]
    simp only [N', map_add, map_one]
    ring
  have hc := coeff_rescale (NN (C X : (PowerSeries (PowerSeries (ZMod p)))) X ^ n * H) (1 + X : (PowerSeries (ZMod p))) n
  rw [map_mul, map_pow, hR, mul_pow, ← map_pow, mul_assoc, coeff_C_mul] at hc
  have hu : IsUnit ((1 + X : (PowerSeries (ZMod p))) ^ n) := by
    refine IsUnit.pow n ?_
    rw [PowerSeries.isUnit_iff_constantCoeff, map_add, map_one, constantCoeff_X, add_zero]
    exact isUnit_one
  have hc2 := hu.mul_left_cancel hc
  rw [← hc2]
  have hsw : swap (N' ^ n * PowerSeries.rescale (1 + X : (PowerSeries (ZMod p))) H) = ex p (Nx p) ^ n * Sb p H := by
    rw [map_mul, map_pow, Sb, RingHom.comp_apply, ex_Nx]
    congr 1
    simp only [N', map_add, map_mul, map_one, swap_X, swap_CX]
    ring
  rw [← hsw, cn_swap, cn]

end OMA.T3


/-! Teil 3, Baustein s: `16 · num/(Frho Fsig)` after the substitution is `U16(Y/N')/V16(Y/N')`;
values of `16 L(p-1)` and `16 L(p)` for the constant terms of R1 over `ZMod p`. -/

namespace OMA.T3

open PowerSeries OMA.A329478

variable {p : ℕ} [hp : Fact p.Prime]


lemma idS : Frho (X : (PowerSeries (PowerSeries (ZMod p)))) ((1 + X) * C X) * Fsig (X : (PowerSeries (PowerSeries (ZMod p)))) ((1 + X) * C X)
    = (1 + X) ^ 3 * ((8 + 5 * C X) * ex p (Nx p) + X * C X)
      * ((X * C X) ^ 2 + (8 - 3 * C X) * (X * C X) * ex p (Nx p) + 32 * ex p (Nx p) ^ 2) := by
  rw [ex_Nx]; unfold Frho Fsig; ring

lemma idU : 16 * num (X : (PowerSeries (PowerSeries (ZMod p)))) ((1 + X) * C X)
    = (1 + X) ^ 3 * (-3 * (((8 + 5 * C X) * ex p (Nx p) + X * C X)
        * ((X * C X) ^ 2 + (8 - 3 * C X) * (X * C X) * ex p (Nx p) + 32 * ex p (Nx p) ^ 2))
      + 10 * (4 * ex p (Nx p) + 3 * (X * C X))
        * ((X * C X) ^ 2 + (8 - 3 * C X) * (X * C X) * ex p (Nx p) + 32 * ex p (Nx p) ^ 2)
      + 27 * ((X * C X) * (5 * C X * ex p (Nx p) - X * C X)) * ((8 + 5 * C X) * ex p (Nx p) + X * C X)) := by
  rw [ex_Nx]; unfold num; ring

lemma alg (Inv Ni : (PowerSeries (PowerSeries (ZMod p)))) (hI : Frho (C X : (PowerSeries (PowerSeries (ZMod p)))) X * Fsig (C X : (PowerSeries (PowerSeries (ZMod p)))) X * Inv = 1) (hN : ex p (Nx p) * Ni = 1) :
    Polynomial.eval₂ C (X * (C X * Ni)) (V16 p) * (ex p (Nx p) ^ 3 * (1 + X) ^ 3 * Sb p Inv) = 1
      ∧ 16 * Sb p (num (C X : (PowerSeries (PowerSeries (ZMod p)))) X * Inv)
        = Polynomial.eval₂ C (X * (C X * Ni)) (U16 p) * (ex p (Nx p) ^ 3 * (1 + X) ^ 3 * Sb p Inv) := by
  have hS := congrArg (Sb p) hI
  rw [map_mul, map_mul, Frho_map, Fsig_map, Sb_CX, Sb_X, map_one, idS] at hS
  have c8 : (C (8 + 5 * X) : (PowerSeries (PowerSeries (ZMod p)))) = 8 + 5 * C X := by rw [map_add, map_mul, map_ofNat, map_ofNat]
  have c83 : (C (8 - 3 * X) : (PowerSeries (PowerSeries (ZMod p)))) = 8 - 3 * C X := by rw [map_sub, map_mul, map_ofNat, map_ofNat]
  have c5 : (C (5 * X) : (PowerSeries (PowerSeries (ZMod p)))) = 5 * C X := by rw [map_mul, map_ofNat]
  set N := ex p (Nx p)
  set r0 : (PowerSeries (PowerSeries (ZMod p))) := X * (C X * Ni)
  have hr0 : r0 * N = X * C X := by simp only [r0]; linear_combination X * C X * hN
  refine ⟨?_, ?_⟩
  · rw [← hr0] at hS
    rw [ev_V16, c8, c83]
    linear_combination hS
  · rw [map_mul, num_map, Sb_CX, Sb_X, ← mul_assoc, idU, ev_U16, c8, c83, c5, ← hr0]
    ring

lemma Nx_unit : IsUnit (ex p (Nx p)) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, ex_Nx]
  simp only [map_add, map_mul, map_pow, map_one, map_ofNat, constantCoeff_C, constantCoeff_X, mul_zero, add_zero,
    zero_pow two_ne_zero]
  refine IsUnit.pow 2 ?_
  rw [PowerSeries.isUnit_iff_constantCoeff, map_add, map_one, constantCoeff_X, add_zero]
  exact isUnit_one

set_option maxRecDepth 100000 in
lemma Ei_eq (Inv : (PowerSeries (PowerSeries (ZMod p)))) (hInv : Frho (C X : (PowerSeries (PowerSeries (ZMod p)))) X * Fsig (C X : (PowerSeries (PowerSeries (ZMod p)))) X * Inv = 1) (Ei : Ex ℤ (ZMod p))
    (hE : Frho (xx ℤ (ZMod p)) (yy ℤ (ZMod p) 1) * Fsig (xx ℤ (ZMod p)) (yy ℤ (ZMod p) 1) * Ei = 1) :
    Ei = Th p Inv := by
  have hT := congrArg (Th p) hInv
  have eF := Frho_map (Th p) (C X) X
  have eS := Fsig_map (Th p) (C X) X
  rw [Th_X, Th_CX] at eF eS
  rw [map_mul, map_mul, eF, eS, map_one] at hT
  generalize Frho (xx ℤ (ZMod p)) (yy ℤ (ZMod p) 1) * Fsig (xx ℤ (ZMod p)) (yy ℤ (ZMod p) 1) = F at hT hE
  calc Ei = (F * Th p Inv) * Ei := by rw [hT, one_mul]
    _ = (F * Ei) * Th p Inv := by ring
    _ = Th p Inv := by rw [hE, one_mul]

lemma hcn_lem (Inv Ni : (PowerSeries (PowerSeries (ZMod p)))) (hU : 16 * Sb p (num (C X : (PowerSeries (PowerSeries (ZMod p)))) X * Inv)
        = Polynomial.eval₂ C (X * (C X * Ni)) (U16 p) * (ex p (Nx p) ^ 3 * (1 + X) ^ 3 * Sb p Inv)) (n : ℕ) :
    16 * cn n (ex p (Nx p) ^ n * Sb p (num (C X : (PowerSeries (PowerSeries (ZMod p)))) X * Inv))
      = cn n (ex p (Nx p) ^ n * Polynomial.eval₂ C (X * (C X * Ni)) (U16 p)
          * (ex p (Nx p) ^ 3 * (1 + X) ^ 3 * Sb p Inv)) := by
  have c16 : (C (C 16) : (PowerSeries (PowerSeries (ZMod p)))) = 16 := by rw [map_ofNat, map_ofNat]
  rw [mul_assoc, ← hU, ← cn_CC_mul, c16, mul_left_comm]

/-- Values of the constant terms of R1 over `ZMod p`, `p ≥ 7`. -/
theorem L_values (hp2 : p ≠ 2) (hp3 : p ≠ 3) (h8 : (8 : ZMod p) ≠ 0) (h2 : (2 : ZMod p) ≠ 0) (h3 : (3 : ZMod p) ≠ 0)
    (h5 : (5 : ZMod p) ≠ 0) (Ei : Ex ℤ (ZMod p))
    (hE : Frho (xx ℤ (ZMod p)) (yy ℤ (ZMod p) 1) * Fsig (xx ℤ (ZMod p)) (yy ℤ (ZMod p) 1) * Ei = 1) :
    16 * CT ℤ (ZMod p) ((NN (xx ℤ (ZMod p)) (yy ℤ (ZMod p) 1) * xxi ℤ (ZMod p) * yyi ℤ (ZMod p) 1) ^ (p - 1)
        * (num (xx ℤ (ZMod p)) (yy ℤ (ZMod p) 1) * Ei)) = 27 * (-3) ^ ((p - 1) / 2) - 25 * 5 ^ ((p - 1) / 2)
    ∧ 16 * CT ℤ (ZMod p) ((NN (xx ℤ (ZMod p)) (yy ℤ (ZMod p) 1) * xxi ℤ (ZMod p) * yyi ℤ (ZMod p) 1) ^ p
        * (num (xx ℤ (ZMod p)) (yy ℤ (ZMod p) 1) * Ei)) = 6 := by
  obtain ⟨Inv, hInv⟩ := (FF0_unit (p := p) h2).exists_right_inv
  obtain ⟨Ni, hNi⟩ := (Nx_unit (p := p)).exists_right_inv
  obtain ⟨hV, hU⟩ := alg Inv Ni hInv hNi
  obtain ⟨k1, k2⟩ := keyD hp2 hp3 h8 h2 h3 h5 Ni hNi _ hV
  rw [Ei_eq Inv hInv Ei hE, CT_eq_cn, CT_eq_cn, hcn_lem Inv Ni hU, hcn_lem Inv Ni hU]
  exact ⟨k1, k2⟩

end OMA.T3


/-! Teil 3, Baustein t: reduction mod `p²`, `t(p)`, `t(p-1)`, Legendre symbols, and the theorem H1. -/

namespace OMA.T3

open OMA.A329478 OMA.S_oeis_a329478

section Red

variable {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
variable {K K' : Type*} [CommRing K] [CommRing K']

set_option maxRecDepth 100000 in
lemma red_CT (φ : K →+* K') (g1 : Γ) (Ei : Ex Γ K) (n : ℕ) :
    φ (CT Γ K ((NN (xx Γ K) (yy Γ K g1) * xxi Γ K * yyi Γ K g1) ^ n * (num (xx Γ K) (yy Γ K g1) * Ei)))
      = CT Γ K' ((NN (xx Γ K') (yy Γ K' g1) * xxi Γ K' * yyi Γ K' g1) ^ n
          * (num (xx Γ K') (yy Γ K' g1) * rho φ Ei)) := by
  rw [← CT_rho]
  congr 1
  rw [map_mul (rho φ (Γ := Γ)), map_pow (rho φ (Γ := Γ)), map_mul (rho φ (Γ := Γ)), map_mul (rho φ (Γ := Γ)),
    map_mul (rho φ (Γ := Γ)), NN_map, num_map, rho_xx, rho_yy, rho_xxi, rho_yyi]

set_option maxRecDepth 100000 in
lemma red_E (φ : K →+* K') (g1 : Γ) (Ei : Ex Γ K)
    (hE : Frho (xx Γ K) (yy Γ K g1) * Fsig (xx Γ K) (yy Γ K g1) * Ei = 1) :
    Frho (xx Γ K') (yy Γ K' g1) * Fsig (xx Γ K') (yy Γ K' g1) * rho φ Ei = 1 := by
  have h := congrArg (rho φ (Γ := Γ)) hE
  have eF := Frho_map (rho φ (Γ := Γ)) (xx Γ K) (yy Γ K g1)
  have eS := Fsig_map (rho φ (Γ := Γ)) (xx Γ K) (yy Γ K g1)
  rw [rho_xx, rho_yy] at eF eS
  rw [map_mul (rho φ (Γ := Γ)), map_mul (rho φ (Γ := Γ)), map_one (rho φ (Γ := Γ))] at h
  calc Frho (xx Γ K') (yy Γ K' g1) * Fsig (xx Γ K') (yy Γ K' g1) * rho φ Ei
      = rho φ (Frho (xx Γ K) (yy Γ K g1)) * rho φ (Fsig (xx Γ K) (yy Γ K g1)) * rho φ Ei := by
        rw [← eF, ← eS]
    _ = 1 := h

end Red

variable {p : ℕ} [hp : Fact p.Prime]

open Polynomial in
lemma tt_zmod (k : ℕ) : ((tt k : ℤ) : ZMod p) = ((X ^ 2 + 4 * X - 1 : (ZMod p)[X]) ^ k).coeff k := by
  rw [tt, show ((((X ^ 2 + 4 * X - 1 : ℤ[X]) ^ k).coeff k : ℤ) : ZMod p)
      = Int.castRingHom (ZMod p) (((X ^ 2 + 4 * X - 1 : ℤ[X]) ^ k).coeff k) from rfl,
    ← Polynomial.coeff_map, Polynomial.map_pow]
  simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_one, Polynomial.map_ofNat]

open Polynomial in
lemma tt_p (hp2 : p ≠ 2) : ((tt p : ℤ) : ZMod p) = 4 := by
  have hp1 := hp.out.two_le
  rw [tt_zmod]
  have e : (X ^ 2 + 4 * X - 1 : (ZMod p)[X]) ^ p = X ^ (2 * p) + C 4 * X ^ p - 1 := by
    rw [sub_pow_char, add_pow_char, mul_pow, one_pow, ← pow_mul, show (4 : (ZMod p)[X]) = C 4 from
      (map_ofNat C 4).symm, ← map_pow, ZMod.pow_card]
  rw [e, coeff_sub, coeff_add, coeff_X_pow, if_neg (by omega), coeff_C_mul_X_pow, if_pos rfl, coeff_one,
    if_neg (by omega)]
  ring

open Polynomial in
lemma tt_pm1 (hp2 : p ≠ 2) : ((tt (p - 1) : ℤ) : ZMod p) = 20 ^ ((p - 1) / 2) := by
  rw [tt_zmod]
  have e : (X ^ 2 + 4 * X - 1 : (ZMod p)[X]) = C (-1) + C 4 * X + C 1 * X ^ 2 := by
    rw [show (4 : (ZMod p)[X]) = C 4 from (map_ofNat C 4).symm]
    simp only [map_neg, map_one]
    ring
  rw [e, trinom hp2]
  norm_num

lemma leg5 (hp2 : p ≠ 2) : (5 : ZMod p) ^ ((p - 1) / 2) = ((jacobiSym p 5 : ℤ) : ZMod p) := by
  have hodd : Odd p := hp.out.odd_of_ne_two hp2
  have hp2' : p % 2 = 1 := Nat.odd_iff.mp hodd
  have h1 := legendreSym.eq_pow p 5
  rw [jacobiSym.legendreSym.to_jacobiSym] at h1
  have h2 := jacobiSym.quadratic_reciprocity_one_mod_four (a := 5) (b := p) (by norm_num) hodd
  push_cast at h2
  rw [h2] at h1
  rw [h1, show p / 2 = (p - 1) / 2 by omega]
  push_cast
  try rfl

lemma leg3 (hp2 : p ≠ 2) : (-3 : ZMod p) ^ ((p - 1) / 2) = ((jacobiSym p 3 : ℤ) : ZMod p) := by
  have hodd : Odd p := hp.out.odd_of_ne_two hp2
  have hp2' : p % 2 = 1 := Nat.odd_iff.mp hodd
  have h1 := legendreSym.eq_pow p (-3)
  rw [jacobiSym.legendreSym.to_jacobiSym, show (-3 : ℤ) = -1 * 3 by norm_num, jacobiSym.mul_left,
    jacobiSym.at_neg_one hodd, ZMod.χ₄_eq_neg_one_pow hp2'] at h1
  have h2 := jacobiSym.quadratic_reciprocity (a := 3) (b := p) (by decide) hodd
  push_cast at h2
  rw [h2, show 3 / 2 * (p / 2) = p / 2 by omega, ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow,
    one_mul] at h1
  rw [show (-1 * 3 : ℤ) = -3 by norm_num] at h1
  rw [show p / 2 = (p - 1) / 2 by omega] at h1
  rw [h1]
  push_cast
  try rfl

/-- The arithmetic step: from the formula over `ZMod (p²)` to `8 z` in `ZMod p`. -/
lemma step_mod (hp2 : p ≠ 2) (z : ℤ) (hW : WW p = 2 * p * z) (L0 L1 : ZMod (p ^ 2))
    (F : (4 : ZMod (p ^ 2)) * (WW (p - 1 + 1) : ZMod (p ^ 2))
      = 4 * (((p - 1 : ℕ) : ZMod (p ^ 2)) + 1) * (-(cc (p - 1 + 1) : ZMod (p ^ 2)) * L0
        + 20 * (cc (p - 1) : ZMod (p ^ 2)) * L1)) :
    ((8 * z : ℤ) : ZMod p) = 16 * ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p) L0
      + 80 * 5 ^ ((p - 1) / 2) * ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p) L1 := by
  have hp1 : p - 1 + 1 = p := by have := hp.out.two_le; omega
  rw [hp1, show ((p - 1 : ℕ) : ZMod (p ^ 2)) + 1 = (p : ZMod (p ^ 2)) by rw [← Nat.cast_add_one, hp1]] at F
  set φ := ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p)
  set lam : ZMod (p ^ 2) := -(cc p : ZMod (p ^ 2)) * L0 + 20 * (cc (p - 1) : ZMod (p ^ 2)) * L1
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : ℤ, (Λ : ZMod (p ^ 2)) = lam := ⟨ZMod.cast lam, ZMod.intCast_zmod_cast lam⟩
  have hK : ((p * (8 * z - 4 * Λ) : ℤ) : ZMod (p ^ 2)) = 0 := by
    have e : ((p * (8 * z - 4 * Λ) : ℤ) : ZMod (p ^ 2)) = 4 * (WW p : ZMod (p ^ 2)) - 4 * p * lam := by
      rw [hW]; push_cast; rw [hΛ]; ring
    rw [e, F]
    ring
  have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ 2)).1 hK
  have hd2 : (p : ℤ) ∣ 8 * z - 4 * Λ := by
    have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
    push_cast at hd
    rw [pow_two] at hd
    exact (mul_dvd_mul_iff_left hp0).1 hd
  have hz8 : ((8 * z : ℤ) : ZMod p) = 4 * ((Λ : ℤ) : ZMod p) := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 hd2
    push_cast at this ⊢
    linear_combination this
  have hΛp : ((Λ : ℤ) : ZMod p) = φ lam := by rw [← hΛ, map_intCast]
  rw [hz8, hΛp]
  simp only [lam, map_add, map_mul, map_neg, map_intCast, map_ofNat]
  rw [cc, cc, Int.cast_mul, Int.cast_mul, Int.cast_pow, Int.cast_pow, Int.cast_neg, Int.cast_one, tt_p hp2,
    tt_pm1 hp2, Odd.neg_one_pow (hp.out.odd_of_ne_two hp2)]
  have hev : Even (p - 1) := by
    have := hp.out.odd_of_ne_two hp2
    rcases this with ⟨k, hk⟩; exact ⟨k, by omega⟩
  rw [hev.neg_one_pow]
  have h20 : (20 : ZMod p) ^ ((p - 1) / 2) = 5 ^ ((p - 1) / 2) := by
    rw [show (20 : ZMod p) = 4 * 5 by norm_num, mul_pow, four_pow_m hp2, one_mul]
  rw [h20]
  ring

lemma WW_of_a (z : ℤ) (hz : a p = z) : WW p = 2 * p * z := by
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have e : (WW p : ℚ) = 2 * p * z := by
    rw [← hz, a]
    field_simp
    rfl
  exact_mod_cast e

section Final

variable {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]

set_option maxRecDepth 100000 in
lemma formula_red3 {K K' : Type*} [CommRing K] [CommRing K'] (φ : K →+* K') (ψ : Γ →+ ℤ) (g1 : Γ) (h1 : ψ g1 = 1)
    (Ei : Ex Γ K) (hE : Frho (xx Γ K) (yy Γ K g1) * Fsig (xx Γ K) (yy Γ K g1) * Ei = 1) (m : ℕ) :
    ∃ L0 L1 : K, (4 : K) * (WW (m + 1) : K) = 4 * ((m : K) + 1) * (-(cc (m + 1) : K) * L0 + 20 * (cc m : K) * L1)
      ∧ φ L0 = CT Γ K' ((NN (xx Γ K') (yy Γ K' g1) * xxi Γ K' * yyi Γ K' g1) ^ m
          * (num (xx Γ K') (yy Γ K' g1) * rho φ Ei))
      ∧ φ L1 = CT Γ K' ((NN (xx Γ K') (yy Γ K' g1) * xxi Γ K' * yyi Γ K' g1) ^ (m + 1)
          * (num (xx Γ K') (yy Γ K' g1) * rho φ Ei)) :=
  ⟨_, _, formula ψ g1 h1 Ei hE m, red_CT φ g1 Ei m, red_CT φ g1 Ei (m + 1)⟩

end Final

section Final2

variable {p : ℕ} [hp : Fact p.Prime]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- H1 for `p ≥ 7`, in `ZMod p`. -/
theorem H1_big (hp7 : 7 ≤ p) (z : ℤ) (hz : a p = z) :
    ((8 * z : ℤ) : ZMod p) = 27 * (-3) ^ ((p - 1) / 2) + 5 * 5 ^ ((p - 1) / 2) := by
  have hp2 : p ≠ 2 := by omega
  have hp3 : p ≠ 3 := by omega
  have h2 : (2 : ZMod p) ≠ 0 := by
    have := zmod_ne_zero_of_lt (p := p) 2 (by norm_num) (by omega); simpa using this
  have h3 : (3 : ZMod p) ≠ 0 := by
    have := zmod_ne_zero_of_lt (p := p) 3 (by norm_num) (by omega); simpa using this
  have h5 : (5 : ZMod p) ≠ 0 := by
    have := zmod_ne_zero_of_lt (p := p) 5 (by norm_num) (by omega); simpa using this
  have h8 : (8 : ZMod p) ≠ 0 := by
    rw [show (8 : ZMod p) = 2 ^ 3 by norm_num]; exact pow_ne_zero _ h2
  have hcop : Nat.Coprime 2 (p ^ 2) := Nat.Coprime.pow_right 2 ((Nat.coprime_primes Nat.prime_two hp.out).2
    (Ne.symm hp2))
  have h2K : IsUnit (2 : ZMod (p ^ 2)) := by
    have := (ZMod.unitOfCoprime 2 hcop).isUnit
    rwa [ZMod.coe_unitOfCoprime, Nat.cast_ofNat] at this
  obtain ⟨Ei, hE⟩ := unit_inst1 (K := ZMod (p ^ 2)) (1 : ℤ) Int.one_pos h2K
  obtain ⟨L0, L1, F, e0, e1⟩ := formula_red3 (ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p))
    (AddMonoidHom.id ℤ) 1 rfl Ei hE (p - 1)
  have hp1 : p - 1 + 1 = p := by have := hp.out.two_le; omega
  rw [hp1] at e1
  set φ := ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p)
  have hE' : Frho (xx ℤ (ZMod p)) (yy ℤ (ZMod p) 1) * Fsig (xx ℤ (ZMod p)) (yy ℤ (ZMod p) 1) * rho φ Ei = 1 := by
    have h := red_E φ 1 Ei hE
    with_reducible_and_instances exact h
  have e0' : φ L0 = CT ℤ (ZMod p) ((NN (xx ℤ (ZMod p)) (yy ℤ (ZMod p) 1) * xxi ℤ (ZMod p) * yyi ℤ (ZMod p) 1)
      ^ (p - 1) * (num (xx ℤ (ZMod p)) (yy ℤ (ZMod p) 1) * rho φ Ei)) := by
    with_reducible_and_instances exact e0
  have e1' : φ L1 = CT ℤ (ZMod p) ((NN (xx ℤ (ZMod p)) (yy ℤ (ZMod p) 1) * xxi ℤ (ZMod p) * yyi ℤ (ZMod p) 1)
      ^ p * (num (xx ℤ (ZMod p)) (yy ℤ (ZMod p) 1) * rho φ Ei)) := by
    with_reducible_and_instances exact e1
  obtain ⟨v0, v1⟩ := L_values hp2 hp3 h8 h2 h3 h5 (rho φ Ei) hE'
  rw [← e0'] at v0
  rw [← e1'] at v1
  rw [step_mod hp2 z (WW_of_a z hz) L0 L1 F]
  linear_combination v0 + 5 * 5 ^ ((p - 1) / 2) * v1

end Final2

end OMA.T3


/-! Teil 3, Baustein u: the theorem H1 for all primes. -/

namespace OMA.T3

open OMA.A329478 OMA.S_oeis_a329478

lemma tt2 : tt 2 = 14 := by have h := tt_rec 0; rw [tt_one, tt_zero] at h; norm_num at h; linarith
lemma tt3 : tt 3 = 40 := by have h := tt_rec 1; rw [tt2, tt_one] at h; norm_num at h; linarith
lemma tt4 : tt 4 = 70 := by have h := tt_rec 2; rw [tt3, tt2] at h; norm_num at h; linarith

lemma beta_vals : beta 0 = 1 ∧ beta 1 = 3 ∧ beta 2 = 19 ∧ beta 3 = 147 ∧ beta 4 = 1251 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide

lemma WW2 : WW 2 = -268 := by
  obtain ⟨b0, b1, -, -, -⟩ := beta_vals
  simp only [WW, Finset.sum_range_succ, Finset.sum_range_zero, b0, b1, show t 0 = 1 from tt_zero,
    show t 1 = 4 from tt_one]
  norm_num

lemma WW3 : WW 3 = 9840 := by
  obtain ⟨b0, b1, b2, -, -⟩ := beta_vals
  simp only [WW, Finset.sum_range_succ, Finset.sum_range_zero, b0, b1, b2, show t 0 = 1 from tt_zero,
    show t 1 = 4 from tt_one, show t 2 = 14 from tt2]
  norm_num

lemma WW5 : WW 5 = 5652960 := by
  obtain ⟨b0, b1, b2, b3, b4⟩ := beta_vals
  simp only [WW, Finset.sum_range_succ, Finset.sum_range_zero, b0, b1, b2, b3, b4, show t 0 = 1 from tt_zero,
    show t 1 = 4 from tt_one, show t 2 = 14 from tt2, show t 3 = 40 from tt3, show t 4 = 70 from tt4]
  norm_num

/-- H1: `8 a(p) ≡ 27 (p/3) + 5 (p/5) (mod p)` for every prime `p`. -/
theorem H1 : ∀ p : ℕ, p.Prime → ∀ z : ℤ, a p = z →
    8 * z ≡ 27 * jacobiSym p 3 + 5 * jacobiSym p 5 [ZMOD p] := by
  intro p hp z hz
  haveI := Fact.mk hp
  rcases Nat.lt_or_ge p 7 with h7 | h7
  · have hW := WW_of_a (p := p) z hz
    interval_cases p
    · exact absurd hp (by norm_num)
    · exact absurd hp (by norm_num)
    · rw [WW2] at hW
      rw [show z = -67 by push_cast at hW; omega]
      norm_num [Int.ModEq]
    · rw [WW3] at hW
      rw [show z = 1640 by push_cast at hW; omega]
      norm_num [Int.ModEq]
    · exact absurd hp (by norm_num)
    · rw [WW5] at hW
      rw [show z = 565296 by push_cast at hW; omega]
      norm_num [Int.ModEq]
    · exact absurd hp (by norm_num)
  · have h := H1_big h7 z hz
    have hp2 : p ≠ 2 := by omega
    rw [leg3 hp2, leg5 hp2] at h
    rw [← ZMod.intCast_eq_intCast_iff]
    rw [h]
    push_cast
    ring

end OMA.T3


theorem OMA.solution : OMA.R_oeis_a329478_R1.H1 := OMA.T3.H1
