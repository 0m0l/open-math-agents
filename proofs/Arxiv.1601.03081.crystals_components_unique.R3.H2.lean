import OMAReductions.R_Arxiv_1601_03081_crystals_components_unique_R3

/-!
# Complete Baker-free proof of `Arxiv.1601.03081.crystals_components_unique.R3.H2`

Determines all integral points on the elliptic curve `E : Y^2 = X^3 - X^2 - 9*X + 25`
(`LMFDB 2432.a1`): `X ∈ {-3, 0, 1, 3, 7, 13, 16, 81, 1197}`.
-/

namespace CrystalsH2Proof
open Polynomial

/- ## Section 1: Binary quartics, `GL_2(ℤ)` action, invariants, and depression -/

def rhs (x : ℤ) : ℤ := x ^ 3 - x ^ 2 - 9 * x + 25

structure QForm where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  e : ℤ
deriving DecidableEq

lemma QForm.mk_eq {F G : QForm} (ha : F.a = G.a) (hb : F.b = G.b) (hc : F.c = G.c)
    (hd : F.d = G.d) (he : F.e = G.e) : F = G := by
  cases F; cases G; simp only at ha hb hc hd he; subst ha hb hc hd he; rfl

def modelQ (x y : ℤ) : QForm := ⟨1, 0, 2 - 6 * x, 8 * y, 37 + 2 * x - 3 * x ^ 2⟩

def invI (F : QForm) : ℤ := 12 * F.a * F.e - 3 * F.b * F.d + F.c ^ 2

def invJ (F : QForm) : ℤ :=
  72 * F.a * F.c * F.e + 9 * F.b * F.c * F.d - 27 * F.a * F.d ^ 2 -
    27 * F.b ^ 2 * F.e - 2 * F.c ^ 3

def evalQ (F : QForm) (u v : ℤ) : ℤ :=
  F.a * u ^ 4 + F.b * u ^ 3 * v + F.c * u ^ 2 * v ^ 2 + F.d * u * v ^ 3 + F.e * v ^ 4

/-- Coefficients of `F(p*u + r*v, q*u + s*v)`. -/
def substQ (F : QForm) (p r q s : ℤ) : QForm :=
  ⟨ F.a * p ^ 4 + F.b * p ^ 3 * q + F.c * p ^ 2 * q ^ 2 + F.d * p * q ^ 3 + F.e * q ^ 4,
    4 * F.a * p ^ 3 * r + F.b * (3 * p ^ 2 * r * q + p ^ 3 * s) +
      F.c * (2 * p * r * q ^ 2 + 2 * p ^ 2 * q * s) +
      F.d * (r * q ^ 3 + 3 * p * q ^ 2 * s) + 4 * F.e * q ^ 3 * s,
    6 * F.a * p ^ 2 * r ^ 2 + F.b * (3 * p * r ^ 2 * q + 3 * p ^ 2 * r * s) +
      F.c * (r ^ 2 * q ^ 2 + 4 * p * r * q * s + p ^ 2 * s ^ 2) +
      F.d * (3 * r * q ^ 2 * s + 3 * p * q * s ^ 2) + 6 * F.e * q ^ 2 * s ^ 2,
    4 * F.a * p * r ^ 3 + F.b * (r ^ 3 * q + 3 * p * r ^ 2 * s) +
      F.c * (2 * r ^ 2 * q * s + 2 * p * r * s ^ 2) +
      F.d * (3 * r * q * s ^ 2 + p * s ^ 3) + 4 * F.e * q * s ^ 3,
    F.a * r ^ 4 + F.b * r ^ 3 * s + F.c * r ^ 2 * s ^ 2 + F.d * r * s ^ 3 + F.e * s ^ 4 ⟩

lemma evalQ_substQ (F : QForm) (p r q s u v : ℤ) :
    evalQ (substQ F p r q s) u v = evalQ F (p * u + r * v) (q * u + s * v) := by
  dsimp only [substQ, evalQ]
  ring

lemma invI_substQ (F : QForm) (p r q s : ℤ) :
    invI (substQ F p r q s) = (p * s - q * r) ^ 4 * invI F := by
  dsimp only [substQ, invI]
  ring

lemma invJ_substQ (F : QForm) (p r q s : ℤ) :
    invJ (substQ F p r q s) = (p * s - q * r) ^ 6 * invJ F := by
  dsimp only [substQ, invJ]
  ring

lemma div_substQ {F : QForm} (hb : 4 ∣ F.b) (hc : 2 ∣ F.c) (hd : 4 ∣ F.d) (p r q s : ℤ) :
    4 ∣ (substQ F p r q s).b ∧ 2 ∣ (substQ F p r q s).c ∧ 4 ∣ (substQ F p r q s).d := by
  rcases hb with ⟨b', hb'⟩
  rcases hc with ⟨c', hc'⟩
  rcases hd with ⟨d', hd'⟩
  dsimp only [substQ]
  rw [hb', hc', hd']
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨F.a * p ^ 3 * r + b' * (3 * p ^ 2 * r * q + p ^ 3 * s) +
      c' * (p * r * q ^ 2 + p ^ 2 * q * s) + d' * (r * q ^ 3 + 3 * p * q ^ 2 * s) +
      F.e * q ^ 3 * s, ?_⟩
    ring
  · refine ⟨3 * F.a * p ^ 2 * r ^ 2 + 2 * b' * (3 * p * r ^ 2 * q + 3 * p ^ 2 * r * s) +
      c' * (r ^ 2 * q ^ 2 + 4 * p * r * q * s + p ^ 2 * s ^ 2) +
      2 * d' * (3 * r * q ^ 2 * s + 3 * p * q * s ^ 2) + 3 * F.e * q ^ 2 * s ^ 2, ?_⟩
    ring
  · refine ⟨F.a * p * r ^ 3 + b' * (r ^ 3 * q + 3 * p * r ^ 2 * s) +
      c' * (r ^ 2 * q * s + p * r * s ^ 2) + d' * (3 * r * q * s ^ 2 + p * s ^ 3) +
      F.e * q * s ^ 3, ?_⟩
    ring

lemma substQ_comp (F : QForm) (p₁ r₁ q₁ s₁ p₂ r₂ q₂ s₂ : ℤ) :
    substQ (substQ F p₁ r₁ q₁ s₁) p₂ r₂ q₂ s₂ =
      substQ F (p₁ * p₂ + r₁ * q₂) (p₁ * r₂ + r₁ * s₂)
        (q₁ * p₂ + s₁ * q₂) (q₁ * r₂ + s₁ * s₂) := by
  apply QForm.mk_eq <;> dsimp only [substQ] <;> ring

lemma substQ_id (F : QForm) : substQ F 1 0 0 1 = F := by
  apply QForm.mk_eq <;> dsimp only [substQ] <;> ring

lemma model_invariants (x y : ℤ) (h : y ^ 2 = rhs x) :
    invI (modelQ x y) = 448 ∧ invJ (modelQ x y) = -37888 := by
  unfold invI invJ modelQ rhs at *
  constructor
  · ring
  · linear_combination -1728 * h

lemma seminvariant_identity (F : QForm) :
    27 * (F.b ^ 3 + 8 * F.a ^ 2 * F.d - 4 * F.a * F.b * F.c) ^ 2 =
      -((8 * F.a * F.c - 3 * F.b ^ 2) ^ 3 - 48 * F.a ^ 2 * invI F * (8 * F.a * F.c - 3 * F.b ^ 2) +
        64 * F.a ^ 3 * invJ F) := by
  unfold invI invJ
  ring

private lemma depress_upper_tri (x y δ R S : ℤ) (hδ2 : δ ^ 2 = 1) (hS2 : S ^ 2 = 1) :
    let g := substQ (modelQ x y) δ R 0 S
    g.a = 1 ∧ 4 ∣ g.b ∧ (substQ g 1 (-(g.b / 4)) 0 1).c = 2 - 6 * x := by
  dsimp only [substQ, modelQ]
  have ha1 : 1 * δ ^ 4 + 0 * δ ^ 3 * 0 + (2 - 6 * x) * δ ^ 2 * 0 ^ 2 +
      8 * y * δ * 0 ^ 3 + (37 + 2 * x - 3 * x ^ 2) * 0 ^ 4 = 1 := by
    linear_combination (δ ^ 2 + 1) * hδ2
  have hb4 : 4 * 1 * δ ^ 3 * R + 0 * (3 * δ ^ 2 * R * 0 + δ ^ 3 * S) +
      (2 - 6 * x) * (2 * δ * R * 0 ^ 2 + 2 * δ ^ 2 * 0 * S) +
      8 * y * (R * 0 ^ 3 + 3 * δ * 0 ^ 2 * S) +
      4 * (37 + 2 * x - 3 * x ^ 2) * 0 ^ 3 * S = 4 * (δ * R) := by
    linear_combination 4 * δ * R * hδ2
  refine ⟨ha1, ⟨δ * R, hb4⟩, ?_⟩
  rw [ha1, hb4, Int.mul_ediv_cancel_left _ (by decide : (4 : ℤ) ≠ 0)]
  linear_combination (6 * R ^ 2 + (2 - 6 * x) * S ^ 2) * hδ2 + (2 - 6 * x) * hS2 - 6 * R ^ 2 * hδ2

lemma recover_x_from_subst {x y : ℤ} {F : QForm} {p r q s : ℤ}
    (hdet : (p * s - q * r) ^ 2 = 1)
    (heq : substQ F p r q s = modelQ x y) :
    ∀ u v r' s' : ℤ, (u = p ∧ v = q ∨ u = -p ∧ v = -q) → (u * s' - v * r') ^ 2 = 1 →
      let g := substQ F u r' v s'
      g.a = 1 ∧ 4 ∣ g.b ∧ (substQ g 1 (-(g.b / 4)) 0 1).c = 2 - 6 * x := by
  intro u v r' s' huv hdet'
  set ε : ℤ := p * s - q * r
  have hε2 : ε ^ 2 = 1 := hdet
  have hinv : substQ (modelQ x y) (ε * s) (-(ε * r)) (-(ε * q)) (ε * p) = F := by
    rw [← heq, substQ_comp]
    have h1 : p * (ε * s) + r * -(ε * q) = 1 := by linear_combination hε2
    have h2 : p * -(ε * r) + r * (ε * p) = 0 := by ring
    have h3 : q * (ε * s) + s * -(ε * q) = 0 := by ring
    have h4 : q * -(ε * r) + s * (ε * p) = 1 := by linear_combination hε2
    rw [h1, h2, h3, h4, substQ_id]
  obtain ⟨δ, hδ2, hu, hv⟩ : ∃ δ : ℤ, δ ^ 2 = 1 ∧ u = δ * p ∧ v = δ * q := by
    rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨1, by norm_num, by ring, by ring⟩
    · exact ⟨-1, by norm_num, by ring, by ring⟩
  set R : ℤ := ε * (s * r' - r * s')
  set S : ℤ := ε * (-q * r' + p * s')
  have hS2 : S ^ 2 = 1 := by
    have hS : δ * S = ε * (u * s' - v * r') := by rw [hu, hv]; ring
    have hsq : (δ * S) ^ 2 = 1 := by rw [hS, mul_pow, hε2, hdet']; ring
    nlinarith [hδ2]
  have hg : substQ F u r' v s' = substQ (modelQ x y) δ R 0 S := by
    rw [← hinv, substQ_comp]
    have hP : ε * s * u + -(ε * r) * v = δ := by rw [hu, hv]; linear_combination δ * hε2
    have hQ : -(ε * q) * u + ε * p * v = 0 := by rw [hu, hv]; ring
    have hR : ε * s * r' + -(ε * r) * s' = R := by ring
    have hS' : -(ε * q) * r' + ε * p * s' = S := by ring
    rw [hP, hQ, hR, hS']
  dsimp only
  rw [hg]
  exact depress_upper_tri x y δ R S hδ2 hS2

/- ## Section 2: Rational linear factors of `F_{x,y}` -/

lemma resultant_identity (h : ℤ) :
    (21 * h + 67) * rhs h + (-7 * h ^ 2 - 20 * h + 51) * (3 * h ^ 2 - 2 * h - 9) = 1216 := by
  unfold rhs
  ring

def divs1216 : List ℤ := [1, 2, 4, 8, 16, 32, 64, 19, 38, 76, 152, 304, 608, 1216]

lemma mem_divs1216 {k : ℤ} (hpos : 0 < k) (hdvd : k ∣ 1216) : k ∈ divs1216 := by
  have hd : k.toNat ∣ 2 ^ 6 * 19 := by
    rcases hdvd with ⟨q, hq⟩
    refine ⟨q.toNat, ?_⟩
    have hqpos : 0 ≤ q := by nlinarith
    have : ((2 ^ 6 * 19 : ℕ) : ℤ) = ((k.toNat * q.toNat : ℕ) : ℤ) := by
      push_cast
      rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg hqpos]
      simpa using hq
    exact_mod_cast this
  have h19 : Nat.Prime 19 := by decide
  have h2 : Nat.Prime 2 := Nat.prime_two
  obtain ⟨m, n, hm, hn, hmn⟩ := Nat.dvd_mul.mp hd
  obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow h2).mp hm
  have hn_cases : n = 1 ∨ n = 19 := (Nat.dvd_prime h19).mp hn
  have hk_eq : k = ((2 ^ i * n : ℕ) : ℤ) := by
    have : (k.toNat : ℤ) = k := Int.toNat_of_nonneg (by omega)
    rw [← this, hmn]
  rw [hk_eq]
  rcases hn_cases with rfl | rfl <;>
    (have hi' : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega;
     rcases hi' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [divs1216])

def checkH (n : ℕ) : Bool :=
  let h : ℤ := (n : ℤ) - 3
  let fh := rhs h
  divs1216.all fun k =>
    !(k * k == fh && (3 * h ^ 2 - 2 * h - 9) % (2 * k) == 0) || (h == -3 || h == 1)

private lemma checkH_all : ∀ n : Fin 131, checkH n.val = true := by decide

lemma rational_root_cases (x y m : ℤ) (hy : y ^ 2 = rhs x)
    (hroot : evalQ (modelQ x y) (-m) 1 = 0) :
    x = 0 ∨ x = 16 := by
  have heven : 2 ∣ m ^ 2 + 1 - x := by
    have hdiff : evalQ (modelQ x y) (-m) 1 - (m ^ 2 + 1 - x) ^ 2 =
        2 * (-2 * x * m ^ 2 - 4 * y * m + 18 + 2 * x - 2 * x ^ 2) := by
      dsimp only [evalQ, modelQ]; ring
    have hsq : 2 ∣ (m ^ 2 + 1 - x) ^ 2 := by
      refine ⟨-(-2 * x * m ^ 2 - 4 * y * m + 18 + 2 * x - 2 * x ^ 2), ?_⟩
      linarith [hroot, hdiff]
    exact Int.prime_two.dvd_of_dvd_pow hsq
  rcases heven with ⟨h, hh⟩
  have hx : x = m ^ 2 + 1 - 2 * h := by omega
  set k : ℤ := m * (h - x) - y
  have hmk : 2 * m * k = 3 * h ^ 2 - 2 * h - 9 := by
    have h4 : 4 * (2 * m * k - (3 * h ^ 2 - 2 * h - 9)) = evalQ (modelQ x y) (-m) 1 := by
      dsimp only [evalQ, modelQ, k]
      rw [hx]
      ring
    rw [hroot] at h4
    omega
  have hk2 : k ^ 2 = rhs h := by
    have hid : rhs h - k ^ 2 =
        (rhs x - y ^ 2) + (h - x) * (3 * h ^ 2 - 2 * h - 9 - 2 * m * k) := by
      dsimp only [rhs, k]
      rw [hx]
      ring
    rw [← hy, hmk] at hid
    linarith
  have hk_ne : k ≠ 0 := by
    intro hk0
    have hfh0 : rhs h = 0 := by rw [← hk2, hk0]; ring
    unfold rhs at hfh0
    have h3 : h % 3 = 0 ∨ h % 3 = 1 ∨ h % 3 = 2 := by omega
    rcases h3 with h3 | h3 | h3 <;>
      · have hq : h = 3 * (h / 3) + h % 3 := (Int.mul_ediv_add_emod h 3).symm
        rw [h3] at hq
        rw [hq] at hfh0
        ring_nf at hfh0
        omega
  have hkdvd : k ∣ 1216 := by
    refine ⟨(21 * h + 67) * k + (-7 * h ^ 2 - 20 * h + 51) * (2 * m), ?_⟩
    have hr := resultant_identity h
    rw [← hk2, ← hmk] at hr
    linarith
  set kabs : ℤ := |k|
  have hkabs_pos : 0 < kabs := abs_pos.mpr hk_ne
  have hkabs2 : kabs ^ 2 = rhs h := by rw [sq_abs, hk2]
  have hkabs_dvd : kabs ∣ 1216 := by
    rcases abs_cases k with ⟨hk1, _⟩ | ⟨hk1, _⟩
    · simpa [kabs, hk1] using hkdvd
    · simpa [kabs, hk1] using dvd_neg.mpr hkdvd
  have hk_le : k ^ 2 ≤ 1216 ^ 2 := by
    have hle : kabs ≤ 1216 := Int.le_of_dvd (by decide) hkabs_dvd
    have : kabs ^ 2 ≤ 1216 ^ 2 := by nlinarith
    rwa [sq_abs] at this
  have hlo : -3 ≤ h := by
    by_contra hlt
    have hlt' : h ≤ -4 := by omega
    have hneg : rhs h < 0 := by unfold rhs; nlinarith [sq_nonneg (h + 4)]
    nlinarith [sq_nonneg k]
  have hhi : h ≤ 127 := by
    by_contra hgt
    have hgt' : 128 ≤ h := by omega
    have hbig : 1216 ^ 2 < rhs h := by unfold rhs; nlinarith [sq_nonneg (h - 128)]
    omega
  have hkabs_dvd2 : (2 * kabs) ∣ (3 * h ^ 2 - 2 * h - 9) := by
    rw [← hmk]
    rcases abs_cases k with ⟨hk1, _⟩ | ⟨hk1, _⟩
    · exact ⟨m, by dsimp only [kabs]; rw [hk1]; ring⟩
    · exact ⟨-m, by dsimp only [kabs]; rw [hk1]; ring⟩
  have hn_lt : (h + 3).toNat < 131 := by omega
  have hchk := checkH_all ⟨(h + 3).toNat, hn_lt⟩
  have hh_eq : ((h + 3).toNat : ℤ) - 3 = h := by omega
  have hkmem : kabs ∈ divs1216 := mem_divs1216 hkabs_pos hkabs_dvd
  have hh_cases : h = -3 ∨ h = 1 := by
    unfold checkH at hchk
    simp only [hh_eq, List.all_eq_true] at hchk
    have hspec := hchk kabs hkmem
    simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
      beq_eq_false_iff_ne, beq_iff_eq] at hspec
    rcases hspec with (h1 | h2) | h3
    · exact absurd (by simpa [sq] using hkabs2) h1
    · exact absurd (Int.emod_eq_zero_of_dvd hkabs_dvd2) h2
    · exact h3
  rcases hh_cases with rfl | rfl
  · have hk4 : k = 4 ∨ k = -4 := by
      unfold rhs at hk2
      have : (k - 4) * (k + 4) = 0 := by nlinarith
      rcases mul_eq_zero.mp this with h1 | h1 <;> omega
    rcases hk4 with hk4 | hk4 <;>
      · rw [hk4] at hmk
        have : m = 3 ∨ m = -3 := by omega
        rcases this with rfl | rfl <;> omega
  · have hk4 : k = 4 ∨ k = -4 := by
      unfold rhs at hk2
      have : (k - 4) * (k + 4) = 0 := by nlinarith
      rcases mul_eq_zero.mp this with h1 | h1 <;> omega
    rcases hk4 with hk4 | hk4 <;>
      · rw [hk4] at hmk
        have : m = 1 ∨ m = -1 := by omega
        rcases this with rfl | rfl <;> omega



open Complex Polynomial

/-- Any real monic degree-4 polynomial with negative discriminant has 2 real roots and 1 conjugate pair. -/
lemma quartic_roots_of_neg_disc (c₂ c₁ c₀ : ℝ)
    (hdisc : ∀ r₁ r₂ r₃ r₄ : ℂ,
      (X - C r₁) * (X - C r₂) * (X - C r₃) * (X - C r₄) =
        X ^ 4 + C (c₂ : ℂ) * X ^ 2 + C (c₁ : ℂ) * X + C (c₀ : ℂ) →
      (((r₁ - r₂) * (r₁ - r₃) * (r₁ - r₄) * (r₂ - r₃) * (r₂ - r₄) * (r₃ - r₄)) ^ 2).re < 0) :
    ∃ (α β : ℝ) (ρ : ℂ), 0 < ρ.im ∧
      (X - C (α : ℂ)) * (X - C (β : ℂ)) * (X - C ρ) * (X - C (starRingEnd ℂ ρ)) =
        X ^ 4 + C (c₂ : ℂ) * X ^ 2 + C (c₁ : ℂ) * X + C (c₀ : ℂ) := by
  let P : ℂ[X] := X ^ 4 + C (c₂ : ℂ) * X ^ 2 + C (c₁ : ℂ) * X + C (c₀ : ℂ)
  have hdeg : P.natDegree = 4 := by dsimp only [P]; compute_degree!
  have hmon : P.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg]
    dsimp only [P]
    simp [Polynomial.coeff_X_pow, Polynomial.coeff_C_mul]
  have hsplit : P.Splits := IsAlgClosed.splits P
  have hcard : P.roots.card = 4 := by
    rw [← Polynomial.Splits.natDegree_eq_card_roots hsplit, hdeg]
  have hprod : (P.roots.map fun r => X - C r).prod = P := by
    have := Polynomial.Splits.eq_prod_roots hsplit
    rw [hmon.leadingCoeff, map_one, one_mul] at this
    exact this.symm
  have hconjP : P.map (starRingEnd ℂ) = P := by
    dsimp only [P]
    simp [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C,
      Polynomial.map_X, Complex.conj_ofReal]
  have hconj_roots : P.roots.map (starRingEnd ℂ) = P.roots := by
    have h1 := Polynomial.roots_map_of_injective_of_card_eq_natDegree (starRingEnd ℂ).injective
      (show P.roots.card = P.natDegree by rw [hcard, hdeg])
    rw [hconjP] at h1
    exact h1
  have hex_nonreal : ∃ ρ ∈ P.roots, ρ.im ≠ 0 := by
    by_contra hall
    push Not at hall
    obtain ⟨r₁, r₂, r₃, r₄, hlist⟩ : ∃ r₁ r₂ r₃ r₄, P.roots = {r₁, r₂, r₃, r₄} := by
      rcases Multiset.card_eq_four.mp hcard with ⟨a, b, c, d, h⟩
      exact ⟨a, b, c, d, h⟩
    have hfac : (X - C r₁) * (X - C r₂) * (X - C r₃) * (X - C r₄) = P := by
      rw [← hprod, hlist]; simp [mul_assoc]
    have hneg := hdisc r₁ r₂ r₃ r₄ hfac
    have hi1 : r₁.im = 0 := hall r₁ (by rw [hlist]; simp)
    have hi2 : r₂.im = 0 := hall r₂ (by rw [hlist]; simp)
    have hi3 : r₃.im = 0 := hall r₃ (by rw [hlist]; simp)
    have hi4 : r₄.im = 0 := hall r₄ (by rw [hlist]; simp)
    have hr1 : r₁ = (r₁.re : ℂ) := Complex.ext rfl (by simp [hi1])
    have hr2 : r₂ = (r₂.re : ℂ) := Complex.ext rfl (by simp [hi2])
    have hr3 : r₃ = (r₃.re : ℂ) := Complex.ext rfl (by simp [hi3])
    have hr4 : r₄ = (r₄.re : ℂ) := Complex.ext rfl (by simp [hi4])
    rw [hr1, hr2, hr3, hr4] at hneg
    have hreal : ((((r₁.re : ℂ) - r₂.re) * ((r₁.re : ℂ) - r₃.re) * ((r₁.re : ℂ) - r₄.re) *
        ((r₂.re : ℂ) - r₃.re) * ((r₂.re : ℂ) - r₄.re) * ((r₃.re : ℂ) - r₄.re)) ^ 2).re =
        ((r₁.re - r₂.re) * (r₁.re - r₃.re) * (r₁.re - r₄.re) *
          (r₂.re - r₃.re) * (r₂.re - r₄.re) * (r₃.re - r₄.re)) ^ 2 := by
      norm_cast
    rw [hreal] at hneg
    linarith [sq_nonneg ((r₁.re - r₂.re) * (r₁.re - r₃.re) * (r₁.re - r₄.re) *
      (r₂.re - r₃.re) * (r₂.re - r₄.re) * (r₃.re - r₄.re))]
  obtain ⟨ρ₀, hρ₀_mem, hρ₀_im⟩ := hex_nonreal
  have hρ₀_conj_mem : starRingEnd ℂ ρ₀ ∈ P.roots := by
    rw [← hconj_roots]; exact Multiset.mem_map_of_mem _ hρ₀_mem
  obtain ⟨ρ, hρ_mem, hρ_conj_mem, hρ_pos⟩ :
      ∃ ρ, ρ ∈ P.roots ∧ starRingEnd ℂ ρ ∈ P.roots ∧ 0 < ρ.im := by
    rcases lt_or_gt_of_ne hρ₀_im with hlt | hgt
    · exact ⟨starRingEnd ℂ ρ₀, hρ₀_conj_mem, by simpa using hρ₀_mem, by simp; linarith⟩
    · exact ⟨ρ₀, hρ₀_mem, hρ₀_conj_mem, hgt⟩
  have hρ_ne : ρ ≠ starRingEnd ℂ ρ := by
    intro heq
    have : ρ.im = (starRingEnd ℂ ρ).im := congrArg Complex.im heq
    simp at this
    linarith
  have hsub : ({ρ, starRingEnd ℂ ρ} : Multiset ℂ) ≤ P.roots := by
    rw [Multiset.le_iff_count]
    intro z
    change Multiset.count z (ρ ::ₘ (starRingEnd ℂ ρ ::ₘ 0)) ≤ Multiset.count z P.roots
    by_cases hz1 : z = ρ
    · rw [hz1, Multiset.count_cons_self, Multiset.count_cons_of_ne hρ_ne, Multiset.count_zero]
      exact Multiset.one_le_count_iff_mem.mpr hρ_mem
    · by_cases hz2 : z = starRingEnd ℂ ρ
      · rw [hz2, Multiset.count_cons_of_ne hρ_ne.symm, Multiset.count_cons_self, Multiset.count_zero]
        exact Multiset.one_le_count_iff_mem.mpr hρ_conj_mem
      · rw [Multiset.count_cons_of_ne hz1, Multiset.count_cons_of_ne hz2, Multiset.count_zero]
        exact Nat.zero_le _
  set Q := P.roots - {ρ, starRingEnd ℂ ρ}
  have hPQ : P.roots = Q + {ρ, starRingEnd ℂ ρ} := (Multiset.sub_add_cancel hsub).symm
  have hQcard : Q.card = 2 := by
    have := congrArg Multiset.card hPQ
    simp [hcard] at this
    omega
  rcases Multiset.card_eq_two.mp hQcard with ⟨z₁, z₂, hQ⟩
  have hQconj : Q.map (starRingEnd ℂ) = Q := by
    have h1 : (Q + {ρ, starRingEnd ℂ ρ}).map (starRingEnd ℂ) = Q + {ρ, starRingEnd ℂ ρ} := by
      rw [← hPQ, hconj_roots]
    rw [Multiset.map_add] at h1
    have hpair : ({ρ, starRingEnd ℂ ρ} : Multiset ℂ).map (starRingEnd ℂ) = {ρ, starRingEnd ℂ ρ} := by
      change Multiset.map (starRingEnd ℂ) (ρ ::ₘ (starRingEnd ℂ ρ ::ₘ 0)) =
        ρ ::ₘ (starRingEnd ℂ ρ ::ₘ 0)
      rw [Multiset.map_cons, Multiset.map_cons, Multiset.map_zero, starRingEnd_self_apply]
      exact Multiset.pair_comm (starRingEnd ℂ ρ) ρ
    rw [hpair] at h1
    exact add_right_cancel h1
  have hz1_real : z₁.im = 0 := by
    by_contra hz1_im
    have hz1_conj_mem : starRingEnd ℂ z₁ ∈ Q := by
      rw [← hQconj]; exact Multiset.mem_map_of_mem _ (by rw [hQ]; simp)
    have hz1_ne : starRingEnd ℂ z₁ ≠ z₁ := by
      intro heq
      have := congrArg Complex.im heq
      simp at this
      exact hz1_im (by linarith)
    have hz2_eq : z₂ = starRingEnd ℂ z₁ := by
      rw [hQ] at hz1_conj_mem
      rcases Multiset.mem_cons.mp hz1_conj_mem with h | h
      · exact absurd h hz1_ne
      · exact (Multiset.mem_singleton.mp h).symm
    have hfac : (X - C z₁) * (X - C (starRingEnd ℂ z₁)) * (X - C ρ) * (X - C (starRingEnd ℂ ρ)) = P := by
      rw [← hprod, hPQ, hQ, hz2_eq]
      simp [mul_comm, mul_left_comm]
    have hneg := hdisc z₁ (starRingEnd ℂ z₁) ρ (starRingEnd ℂ ρ) hfac
    have hval : (((z₁ - starRingEnd ℂ z₁) * (z₁ - ρ) * (z₁ - starRingEnd ℂ ρ) *
        (starRingEnd ℂ z₁ - ρ) * (starRingEnd ℂ z₁ - starRingEnd ℂ ρ) *
        (ρ - starRingEnd ℂ ρ)) ^ 2).re =
        ((-4 * z₁.im * ρ.im) * ((z₁.re - ρ.re) ^ 2 + (z₁.im - ρ.im) ^ 2) *
          ((z₁.re - ρ.re) ^ 2 + (z₁.im + ρ.im) ^ 2)) ^ 2 := by
      simp [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
        Complex.conj_re, Complex.conj_im, sq]
      ring
    rw [hval] at hneg
    linarith [sq_nonneg ((-4 * z₁.im * ρ.im) * ((z₁.re - ρ.re) ^ 2 + (z₁.im - ρ.im) ^ 2) *
      ((z₁.re - ρ.re) ^ 2 + (z₁.im + ρ.im) ^ 2))]
  have hz2_real : z₂.im = 0 := by
    have hsum : (Q.map (starRingEnd ℂ)).sum = Q.sum := congrArg Multiset.sum hQconj
    rw [hQ] at hsum
    have hsum' : starRingEnd ℂ z₁ + starRingEnd ℂ z₂ = z₁ + z₂ := by
      simpa [Multiset.map_cons, Multiset.sum_cons] using hsum
    have := congrArg Complex.im hsum'
    simp only [Complex.add_im, Complex.conj_im, hz1_real, neg_zero, zero_add] at this
    linarith
  refine ⟨z₁.re, z₂.re, ρ, hρ_pos, ?_⟩
  have hz1_eq : (z₁.re : ℂ) = z₁ := Complex.ext rfl (by simp [hz1_real])
  have hz2_eq : (z₂.re : ℂ) = z₂ := Complex.ext rfl (by simp [hz2_real])
  change (X - C (z₁.re : ℂ)) * (X - C (z₂.re : ℂ)) * (X - C ρ) * (X - C (starRingEnd ℂ ρ)) = P
  rw [hz1_eq, hz2_eq, ← hprod, hPQ, hQ]
  simp [mul_assoc, mul_comm]

/-- Modular fundamental domain: for any `ρ : ℂ` with `0 < ρ.im`, there is `M ∈ SL_2(ℤ)`
such that `ρ' = (s * ρ - r) / (-q * ρ + p)` has `|ρ'.re| ≤ 1/2` and `3/4 ≤ ρ'.im^2`. -/
lemma modular_fund_domain (ρ : ℂ) (hρ : 0 < ρ.im) :
    ∃ p r q s : ℤ, p * s - q * r = 1 ∧
      let denom := (-(q : ℂ) * ρ + (p : ℂ))
      denom ≠ 0 ∧
      let ρ' := ((s : ℂ) * ρ - (r : ℂ)) / denom
      |ρ'.re| ≤ 1 / 2 ∧ (3 : ℝ) / 4 ≤ ρ'.im ^ 2 ∧ 0 < ρ'.im := by
  let N : ℤ × ℤ → ℝ := fun pq => (-(pq.2 : ℝ) * ρ.re + (pq.1 : ℝ)) ^ 2 + ((pq.2 : ℝ) * ρ.im) ^ 2
  let Bq : ℕ := Nat.ceil (1 / ρ.im) + 1
  let Bp : ℕ := Nat.ceil ((Bq : ℝ) * |ρ.re| + 2) + 1
  let box : Finset (ℤ × ℤ) :=
    ((Finset.Icc (-(Bp : ℤ)) (Bp : ℤ)) ×ˢ (Finset.Icc (-(Bq : ℤ)) (Bq : ℤ))).filter
      (fun pq => pq ≠ (0, 0))
  have h10 : ((1 : ℤ), (0 : ℤ)) ∈ box := by
    simp only [box, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, ne_eq, Prod.mk.injEq,
      one_ne_zero, and_true, not_false_eq_true, and_true]
    omega
  obtain ⟨⟨p₀, q₀⟩, hmem, hmin⟩ := Finset.exists_min_image box N ⟨(1, 0), h10⟩
  have hne0 : (p₀, q₀) ≠ (0, 0) := (Finset.mem_filter.mp hmem).2
  have hN1 : N (p₀, q₀) ≤ 1 := by simpa [N] using hmin (1, 0) h10
  have hmin_all : ∀ p q : ℤ, (p, q) ≠ (0, 0) → N (p₀, q₀) ≤ N (p, q) := by
    intro p q hpq
    by_cases hin : (p, q) ∈ box
    · exact hmin (p, q) hin
    · suffices hge : 1 ≤ N (p, q) by linarith
      simp only [box, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, ne_eq, hpq,
        not_false_eq_true, and_true, not_and_or, not_le] at hin
      rcases hin with hp | hq
      · by_cases hq' : (q.natAbs : ℝ) ≤ (Bq : ℝ)
        · have h1 : (Bp : ℝ) < |(p : ℝ)| := by
            rcases hp with h | h
            · rw [abs_of_neg (by exact_mod_cast (show p < 0 by omega))]; exact_mod_cast (show (Bp : ℤ) < -p by omega)
            · rw [abs_of_pos (by exact_mod_cast (show 0 < p by omega))]; exact_mod_cast h
          have h2 : |(q : ℝ) * ρ.re| ≤ (Bq : ℝ) * |ρ.re| := by
            rw [abs_mul]
            have : |(q : ℝ)| = (q.natAbs : ℝ) := by
              rw [← Int.cast_abs, Int.abs_eq_natAbs]; simp
            rw [this]
            exact mul_le_mul_of_nonneg_right hq' (abs_nonneg _)
          have h3 : (Bq : ℝ) * |ρ.re| + 2 ≤ (Bp : ℝ) := by
            have := Nat.le_ceil ((Bq : ℝ) * |ρ.re| + 2); push_cast [Bp]; linarith
          have h4 : 1 ≤ |-(q : ℝ) * ρ.re + (p : ℝ)| := by
            have htri := abs_sub_abs_le_abs_sub (p : ℝ) ((q : ℝ) * ρ.re)
            have heq : -(q : ℝ) * ρ.re + (p : ℝ) = (p : ℝ) - (q : ℝ) * ρ.re := by ring
            rw [heq]; linarith
          have h5 : 1 ≤ (-(q : ℝ) * ρ.re + (p : ℝ)) ^ 2 := by nlinarith [sq_abs (-(q : ℝ) * ρ.re + (p : ℝ))]
          dsimp only [N]; nlinarith [sq_nonneg ((q : ℝ) * ρ.im)]
        · push Not at hq'
          have h1 : 1 / ρ.im ≤ (Bq : ℝ) := by
            have := Nat.le_ceil (1 / ρ.im); push_cast [Bq]; linarith
          have h2 : 1 ≤ |(q : ℝ)| * ρ.im := by
            have hqabs : |(q : ℝ)| = (q.natAbs : ℝ) := by
              rw [← Int.cast_abs, Int.abs_eq_natAbs]; simp
            rw [hqabs]
            have := (div_le_iff₀ hρ).mp h1
            nlinarith
          have h3 : 1 ≤ ((q : ℝ) * ρ.im) ^ 2 := by
            have : ((q : ℝ) * ρ.im) ^ 2 = (|(q : ℝ)| * ρ.im) ^ 2 := by rw [mul_pow, mul_pow, sq_abs]
            rw [this]; nlinarith
          dsimp only [N]; nlinarith [sq_nonneg (-(q : ℝ) * ρ.re + (p : ℝ))]
      · have h1 : (Bq : ℝ) < |(q : ℝ)| := by
          rcases hq with h | h
          · rw [abs_of_neg (by exact_mod_cast (show q < 0 by omega))]; exact_mod_cast (show (Bq : ℤ) < -q by omega)
          · rw [abs_of_pos (by exact_mod_cast (show 0 < q by omega))]; exact_mod_cast h
        have h2 : 1 / ρ.im ≤ (Bq : ℝ) := by
          have := Nat.le_ceil (1 / ρ.im); push_cast [Bq]; linarith
        have h3 : 1 ≤ |(q : ℝ)| * ρ.im := by
          have := (div_le_iff₀ hρ).mp h2; nlinarith
        have h4 : 1 ≤ ((q : ℝ) * ρ.im) ^ 2 := by
          have : ((q : ℝ) * ρ.im) ^ 2 = (|(q : ℝ)| * ρ.im) ^ 2 := by rw [mul_pow, mul_pow, sq_abs]
          rw [this]; nlinarith
        dsimp only [N]; nlinarith [sq_nonneg (-(q : ℝ) * ρ.re + (p : ℝ))]
  have hNpos : 0 < N (p₀, q₀) := by
    dsimp only [N]
    by_cases hq0 : q₀ = 0
    · have hp0 : p₀ ≠ 0 := by intro hp; exact hne0 (Prod.ext hp hq0)
      have hp' : (p₀ : ℝ) ≠ 0 := by exact_mod_cast hp0
      subst hq0; simp; positivity
    · have hq' : (q₀ : ℝ) ≠ 0 := by exact_mod_cast hq0
      have : 0 < ((q₀ : ℝ) * ρ.im) ^ 2 := by positivity
      linarith [sq_nonneg (-(q₀ : ℝ) * ρ.re + (p₀ : ℝ))]
  have hgcd : Int.gcd p₀ q₀ = 1 := by
    set g : ℕ := Int.gcd p₀ q₀
    have hgpos : 0 < g := by
      by_contra hg0
      have hg0' : g = 0 := by omega
      have ⟨hp0, hq0⟩ := Int.gcd_eq_zero_iff.mp hg0'
      exact hne0 (Prod.ext hp0 hq0)
    by_contra hne1
    have hge2 : 2 ≤ g := by omega
    obtain ⟨p₁, hp₁⟩ : (g : ℤ) ∣ p₀ := Int.gcd_dvd_left p₀ q₀
    obtain ⟨q₁, hq₁⟩ : (g : ℤ) ∣ q₀ := Int.gcd_dvd_right p₀ q₀
    have hne1' : (p₁, q₁) ≠ (0, 0) := by
      intro h; rcases Prod.mk.inj h with ⟨rfl, rfl⟩
      simp at hp₁ hq₁; exact hne0 (Prod.ext hp₁ hq₁)
    have hscale : N (p₀, q₀) = ((g : ℝ) ^ 2) * N (p₁, q₁) := by
      dsimp only [N]; rw [hp₁, hq₁]; push_cast; ring
    have hle := hmin_all p₁ q₁ hne1'
    have hg2 : (4 : ℝ) ≤ (g : ℝ) ^ 2 := by
      have : (2 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hge2
      nlinarith
    nlinarith
  have hbez := Int.gcd_eq_gcd_ab p₀ q₀
  rw [hgcd] at hbez
  set s₀ : ℤ := Int.gcdA p₀ q₀
  set r₀ : ℤ := -(Int.gcdB p₀ q₀)
  have hdet0 : p₀ * s₀ - q₀ * r₀ = 1 := by
    dsimp only [s₀, r₀]; norm_cast at hbez; linarith
  have hdenom_ne : (-(q₀ : ℂ) * ρ + (p₀ : ℂ)) ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    have him := congrArg Complex.im h0
    simp at hre him
    have hq0 : q₀ = 0 := by
      rcases him with h | h
      · exact h
      · linarith
    have hp0 : p₀ = 0 := by simp [hq0] at hre; exact hre
    have : N (p₀, q₀) = 0 := by dsimp only [N]; simp [hq0, hp0]
    linarith
  let z₀ : ℂ := ((s₀ : ℂ) * ρ - (r₀ : ℂ)) / (-(q₀ : ℂ) * ρ + (p₀ : ℂ))
  let k : ℤ := ⌊z₀.re + 1 / 2⌋
  let s : ℤ := s₀ + k * q₀
  let r : ℤ := r₀ + k * p₀
  refine ⟨p₀, r, q₀, s, ?_, hdenom_ne, ?_, ?_, ?_⟩
  · dsimp only [s, r]; linear_combination hdet0
  · have hshift : ((s : ℂ) * ρ - (r : ℂ)) / (-(q₀ : ℂ) * ρ + (p₀ : ℂ)) = z₀ - (k : ℂ) := by
      dsimp only [z₀, s, r]; rw [div_sub' hdenom_ne]; congr 1; push_cast; ring
    rw [hshift]
    have hre : (z₀ - (k : ℂ)).re = z₀.re - (k : ℝ) := by simp
    rw [hre, abs_le]
    have h1 := Int.floor_le (z₀.re + 1 / 2)
    have h2 := Int.lt_floor_add_one (z₀.re + 1 / 2)
    constructor <;> linarith
  · have hshift : ((s : ℂ) * ρ - (r : ℂ)) / (-(q₀ : ℂ) * ρ + (p₀ : ℂ)) = z₀ - (k : ℂ) := by
      dsimp only [z₀, s, r]; rw [div_sub' hdenom_ne]; congr 1; push_cast; ring
    have hre_le : |(((s : ℂ) * ρ - (r : ℂ)) / (-(q₀ : ℂ) * ρ + (p₀ : ℂ))).re| ≤ 1 / 2 := by
      rw [hshift]
      have hre : (z₀ - (k : ℂ)).re = z₀.re - (k : ℝ) := by simp
      rw [hre, abs_le]
      have h1 := Int.floor_le (z₀.re + 1 / 2)
      have h2 := Int.lt_floor_add_one (z₀.re + 1 / 2)
      constructor <;> linarith
    have hrs_ne : (-r, -s) ≠ (0, 0) := by
      intro h; rcases Prod.mk.inj h with ⟨hr0, hs0⟩
      have : p₀ * s - q₀ * r = 1 := by dsimp only [s, r]; linear_combination hdet0
      have hr' : r = 0 := by omega
      have hs' : s = 0 := by omega
      rw [hr', hs'] at this; omega
    have hNrs : N (p₀, q₀) ≤ N (-r, -s) := hmin_all (-r) (-s) hrs_ne
    have hns_num : Complex.normSq ((s : ℂ) * ρ - (r : ℂ)) = N (-r, -s) := by
      simp [Complex.normSq_apply, N]; ring
    have hns_den : Complex.normSq (-(q₀ : ℂ) * ρ + (p₀ : ℂ)) = N (p₀, q₀) := by
      simp [Complex.normSq_apply, N]; ring
    have hns_ge : 1 ≤ Complex.normSq (((s : ℂ) * ρ - (r : ℂ)) / (-(q₀ : ℂ) * ρ + (p₀ : ℂ))) := by
      rw [map_div₀, hns_num, hns_den, one_le_div hNpos]
      exact hNrs
    rw [Complex.normSq_apply] at hns_ge
    set xre := (((s : ℂ) * ρ - (r : ℂ)) / (-(q₀ : ℂ) * ρ + (p₀ : ℂ))).re
    have hre2 : xre ^ 2 ≤ 1 / 4 := by
      rw [← sq_abs xre]
      nlinarith [abs_nonneg xre]
    nlinarith
  · have him : (((s : ℂ) * ρ - (r : ℂ)) / (-(q₀ : ℂ) * ρ + (p₀ : ℂ))).im =
        ρ.im / N (p₀, q₀) := by
      rw [Complex.div_im]
      have hns_den : Complex.normSq (-(q₀ : ℂ) * ρ + (p₀ : ℂ)) = N (p₀, q₀) := by
        simp [Complex.normSq_apply, N]; ring
      rw [hns_den]
      have hdet' : (p₀ : ℝ) * (s : ℝ) - (q₀ : ℝ) * (r : ℝ) = 1 := by
        have : p₀ * s - q₀ * r = 1 := by dsimp only [s, r]; linear_combination hdet0
        exact_mod_cast this
      simp only [Complex.sub_im, Complex.sub_re, Complex.mul_im, Complex.mul_re,
        Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im,
        Complex.intCast_re, Complex.intCast_im, zero_mul, sub_zero, add_zero]
      rw [← sub_div]
      congr 1
      linear_combination ρ.im * hdet'
    rw [him]
    exact div_pos hρ hNpos

/-- Cubic resolvent & coefficient bounds: if a quartic `(a, b, c, d, e)` with `I = 448, J = -37888`
has roots `α, β ∈ ℝ` and `s ± t*i` with `t^2 ≥ 3/4`, then `|a| ≤ 32` and `|8ac - 3b^2| ≤ 400|a| + 9408`. -/
lemma resolvent_bounds (a b c d e : ℤ) (α β s t : ℝ)
    (ha : a ≠ 0) (ht : (3 : ℝ) / 4 ≤ t ^ 2)
    (hI : 12 * a * e - 3 * b * d + c ^ 2 = 448)
    (hJ : 72 * a * c * e + 9 * b * c * d - 27 * a * d ^ 2 - 27 * b ^ 2 * e - 2 * c ^ 3 = -37888)
    (hvb : (b : ℝ) = -(a : ℝ) * (α + β + 2 * s))
    (hvc : (c : ℝ) = (a : ℝ) * (α * β + 2 * s * (α + β) + s ^ 2 + t ^ 2))
    (hvd : (d : ℝ) = -(a : ℝ) * ((α + β) * (s ^ 2 + t ^ 2) + 2 * s * α * β))
    (hve : (e : ℝ) = (a : ℝ) * (α * β * (s ^ 2 + t ^ 2))) :
    a.natAbs ≤ 32 ∧ |8 * a * c - 3 * b ^ 2| ≤ 400 * |a| + 9408 := by
  set A : ℝ := α - s
  set B : ℝ := β - s
  set φ : ℝ := 3 * (a : ℝ) * (α * β + s ^ 2 + t ^ 2) - (c : ℝ)
  have hI' : 12 * (a : ℝ) * (e : ℝ) - 3 * (b : ℝ) * (d : ℝ) + (c : ℝ) ^ 2 = 448 := by exact_mod_cast hI
  have hJ' : 72 * (a : ℝ) * (c : ℝ) * (e : ℝ) + 9 * (b : ℝ) * (c : ℝ) * (d : ℝ) -
      27 * (a : ℝ) * (d : ℝ) ^ 2 - 27 * (b : ℝ) ^ 2 * (e : ℝ) - 2 * (c : ℝ) ^ 3 = -37888 := by
    exact_mod_cast hJ
  have hφ_cub : φ ^ 3 - 1344 * φ - 37888 = 0 := by
    set u : ℝ := α + β
    set v : ℝ := α * β
    set w : ℝ := s ^ 2 + t ^ 2
    have hvb' : (b : ℝ) = -(a : ℝ) * (u + 2 * s) := hvb
    have hvc' : (c : ℝ) = (a : ℝ) * (v + 2 * s * u + w) := by
      rw [hvc]; dsimp only [u, v, w]; ring
    have hvd' : (d : ℝ) = -(a : ℝ) * (u * w + 2 * s * v) := by
      rw [hvd]; dsimp only [u, v, w]; ring
    have hve' : (e : ℝ) = (a : ℝ) * (v * w) := hve
    have hφ' : φ = 3 * (a : ℝ) * (v + w) - (c : ℝ) := by
      dsimp only [φ, v, w]; ring
    have hid : φ ^ 3 - 3 * (12 * (a : ℝ) * e - 3 * b * d + c ^ 2) * φ +
        (72 * (a : ℝ) * c * e + 9 * b * c * d - 27 * a * d ^ 2 - 27 * b ^ 2 * e - 2 * c ^ 3) = 0 := by
      rw [hφ', hvb', hvc', hvd', hve']
      ring
    rw [hI', hJ'] at hid
    linarith
  have hφ_lt : φ < 47 := by
    by_contra hge
    push Not at hge
    have : φ ^ 3 - 1344 * φ - 37888 = (φ - 47) * ((φ + 47 / 2) ^ 2 + 1251 / 4) + 2767 := by ring
    nlinarith only [hφ_cub, hge, this, sq_nonneg (φ + 47 / 2)]
  have hφ_gt : 46 < φ := by
    by_contra hle
    push Not at hle
    have : φ ^ 3 - 1344 * φ - 37888 = (φ - 46) * ((φ + 23) ^ 2 + 243) - 2376 := by ring
    nlinarith only [hφ_cub, hle, this, sq_nonneg (φ + 23)]
  -- Key identity: 9 * a^2 * (A^2 + t^2) * (B^2 + t^2) = 3 * φ^2 - 1344!
  have hmain : 9 * (a : ℝ) ^ 2 * (A ^ 2 + t ^ 2) * (B ^ 2 + t ^ 2) = 3 * φ ^ 2 - 1344 := by
    set u : ℝ := α + β
    set v : ℝ := α * β
    set w : ℝ := s ^ 2 + t ^ 2
    have hAB : (A ^ 2 + t ^ 2) * (B ^ 2 + t ^ 2) =
        v ^ 2 - 2 * s * u * v + 4 * s ^ 2 * v + w * (u ^ 2 - 2 * v) - 2 * s * u * w + w ^ 2 := by
      dsimp only [A, B, u, v, w]; ring
    have hvb' : (b : ℝ) = -(a : ℝ) * (u + 2 * s) := hvb
    have hvc' : (c : ℝ) = (a : ℝ) * (v + 2 * s * u + w) := by
      rw [hvc]; dsimp only [u, v, w]; ring
    have hvd' : (d : ℝ) = -(a : ℝ) * (u * w + 2 * s * v) := by
      rw [hvd]; dsimp only [u, v, w]; ring
    have hve' : (e : ℝ) = (a : ℝ) * (v * w) := hve
    have hφ' : φ = 3 * (a : ℝ) * (v + w) - (c : ℝ) := by
      dsimp only [φ, v, w]; ring
    have hid : 9 * (a : ℝ) ^ 2 * (A ^ 2 + t ^ 2) * (B ^ 2 + t ^ 2) -
        (3 * φ ^ 2 - 3 * (12 * (a : ℝ) * e - 3 * b * d + c ^ 2)) = 0 := by
      rw [mul_assoc (9 * (a : ℝ) ^ 2), hAB, hφ', hvb', hvc', hvd', hve']
      ring
    rw [hI'] at hid
    linarith
  have hprod_lt : (a : ℝ) ^ 2 * (A ^ 2 + t ^ 2) * (B ^ 2 + t ^ 2) < 588 := by
    nlinarith only [hmain, hφ_lt, hφ_gt]
  have hprod_ge_t4 : (a : ℝ) ^ 2 * t ^ 4 ≤ (a : ℝ) ^ 2 * (A ^ 2 + t ^ 2) * (B ^ 2 + t ^ 2) := by
    have : (a : ℝ) ^ 2 * (A ^ 2 + t ^ 2) * (B ^ 2 + t ^ 2) - (a : ℝ) ^ 2 * t ^ 4 =
        (a : ℝ) ^ 2 * (A ^ 2 * B ^ 2 + A ^ 2 * t ^ 2 + B ^ 2 * t ^ 2) := by ring
    linarith [show 0 ≤ (a : ℝ) ^ 2 * (A ^ 2 * B ^ 2 + A ^ 2 * t ^ 2 + B ^ 2 * t ^ 2) by positivity]
  have ha_sq : (a : ℝ) ^ 2 < 1046 := by
    have h2 : (9 : ℝ) / 16 ≤ t ^ 4 := by nlinarith only [ht]
    nlinarith only [hprod_ge_t4, hprod_lt, h2, sq_nonneg (a : ℝ)]
  have ha_le : a.natAbs ≤ 32 := by
    by_contra hgt
    have h33 : (33 : ℝ) ≤ (a.natAbs : ℝ) := by exact_mod_cast (show 33 ≤ a.natAbs by omega)
    have ha2 : (a : ℝ) ^ 2 = (a.natAbs : ℝ) ^ 2 := by
      have h1 : (a : ℤ) ^ 2 = ((a.natAbs ^ 2 : ℕ) : ℤ) := (Int.natAbs_sq a).symm
      have h2 := congrArg (Int.cast (R := ℝ)) h1
      simpa using h2
    nlinarith only [ha_sq, h33, ha2]
  -- Centered coefficients: b* = -a*(A+B), c* = a*(A*B + t^2), and 8ac - 3b^2 = 8ac* - 3b*^2!
  have hH_eq : (8 * (a : ℝ) * c - 3 * b ^ 2) =
      8 * (a : ℝ) * ((a : ℝ) * (A * B + t ^ 2)) - 3 * (-(a : ℝ) * (A + B)) ^ 2 := by
    dsimp only [A, B]; rw [hvb, hvc]; ring
  have haA : ((a : ℝ) * A) ^ 2 < 784 := by
    have h1 : (a : ℝ) ^ 2 * A ^ 2 * t ^ 2 ≤ (a : ℝ) ^ 2 * (A ^ 2 + t ^ 2) * (B ^ 2 + t ^ 2) := by
      have : (a : ℝ) ^ 2 * (A ^ 2 + t ^ 2) * (B ^ 2 + t ^ 2) - (a : ℝ) ^ 2 * A ^ 2 * t ^ 2 =
          (a : ℝ) ^ 2 * (A ^ 2 * B ^ 2 + B ^ 2 * t ^ 2 + t ^ 4) := by ring
      linarith [show 0 ≤ (a : ℝ) ^ 2 * (A ^ 2 * B ^ 2 + B ^ 2 * t ^ 2 + t ^ 4) by positivity]
    have : ((a : ℝ) * A) ^ 2 * t ^ 2 < 588 := by linarith [show ((a : ℝ) * A) ^ 2 * t ^ 2 = (a : ℝ) ^ 2 * A ^ 2 * t ^ 2 by ring]
    nlinarith only [this, ht, sq_nonneg ((a : ℝ) * A)]
  have haB : ((a : ℝ) * B) ^ 2 < 784 := by
    have h1 : (a : ℝ) ^ 2 * B ^ 2 * t ^ 2 ≤ (a : ℝ) ^ 2 * (A ^ 2 + t ^ 2) * (B ^ 2 + t ^ 2) := by
      have : (a : ℝ) ^ 2 * (A ^ 2 + t ^ 2) * (B ^ 2 + t ^ 2) - (a : ℝ) ^ 2 * B ^ 2 * t ^ 2 =
          (a : ℝ) ^ 2 * (A ^ 2 * B ^ 2 + A ^ 2 * t ^ 2 + t ^ 4) := by ring
      linarith [show 0 ≤ (a : ℝ) ^ 2 * (A ^ 2 * B ^ 2 + A ^ 2 * t ^ 2 + t ^ 4) by positivity]
    have : ((a : ℝ) * B) ^ 2 * t ^ 2 < 588 := by linarith [show ((a : ℝ) * B) ^ 2 * t ^ 2 = (a : ℝ) ^ 2 * B ^ 2 * t ^ 2 by ring]
    nlinarith only [this, ht, sq_nonneg ((a : ℝ) * B)]
  have haAB : ((a : ℝ) * A * B) ^ 2 < 625 := by
    have h1 : (a : ℝ) ^ 2 * A ^ 2 * B ^ 2 ≤ (a : ℝ) ^ 2 * (A ^ 2 + t ^ 2) * (B ^ 2 + t ^ 2) := by
      have : (a : ℝ) ^ 2 * (A ^ 2 + t ^ 2) * (B ^ 2 + t ^ 2) - (a : ℝ) ^ 2 * A ^ 2 * B ^ 2 =
          (a : ℝ) ^ 2 * (A ^ 2 * t ^ 2 + B ^ 2 * t ^ 2 + t ^ 4) := by ring
      linarith [show 0 ≤ (a : ℝ) ^ 2 * (A ^ 2 * t ^ 2 + B ^ 2 * t ^ 2 + t ^ 4) by positivity]
    have : ((a : ℝ) * A * B) ^ 2 = (a : ℝ) ^ 2 * A ^ 2 * B ^ 2 := by ring
    linarith
  have hat2 : ((a : ℝ) * t ^ 2) ^ 2 < 625 := by
    have : ((a : ℝ) * t ^ 2) ^ 2 = (a : ℝ) ^ 2 * t ^ 4 := by ring
    linarith
  have h1 : |(a : ℝ) * A| < 28 := by nlinarith only [haA, sq_abs ((a : ℝ) * A), abs_nonneg ((a : ℝ) * A)]
  have h2 : |(a : ℝ) * B| < 28 := by nlinarith only [haB, sq_abs ((a : ℝ) * B), abs_nonneg ((a : ℝ) * B)]
  have h3 : |(a : ℝ) * A * B| < 25 := by nlinarith only [haAB, sq_abs ((a : ℝ) * A * B), abs_nonneg ((a : ℝ) * A * B)]
  have h4 : |(a : ℝ) * t ^ 2| < 25 := by nlinarith only [hat2, sq_abs ((a : ℝ) * t ^ 2), abs_nonneg ((a : ℝ) * t ^ 2)]
  have hb_star : (-(a : ℝ) * (A + B)) ^ 2 < 3136 := by
    have hlt56 : |-(a : ℝ) * (A + B)| < 56 := by
      have heq : -(a : ℝ) * (A + B) = -((a : ℝ) * A + (a : ℝ) * B) := by ring
      rw [heq, abs_neg]
      linarith [abs_add_le ((a : ℝ) * A) ((a : ℝ) * B)]
    nlinarith only [hlt56, sq_abs (-(a : ℝ) * (A + B)), abs_nonneg (-(a : ℝ) * (A + B))]
  have hc_star : |(a : ℝ) * (A * B + t ^ 2)| < 50 := by
    have heq : (a : ℝ) * (A * B + t ^ 2) = (a : ℝ) * A * B + (a : ℝ) * t ^ 2 := by ring
    rw [heq]
    linarith [abs_add_le ((a : ℝ) * A * B) ((a : ℝ) * t ^ 2)]
  have hH_real : |(8 * (a : ℝ) * c - 3 * b ^ 2)| ≤ 400 * |(a : ℝ)| + 9408 := by
    rw [hH_eq]
    have htri := abs_sub (8 * (a : ℝ) * ((a : ℝ) * (A * B + t ^ 2))) (3 * (-(a : ℝ) * (A + B)) ^ 2)
    have hterm1 : |8 * (a : ℝ) * ((a : ℝ) * (A * B + t ^ 2))| ≤ 400 * |(a : ℝ)| := by
      rw [abs_mul, abs_mul, show |(8 : ℝ)| = 8 by norm_num]
      nlinarith only [hc_star, abs_nonneg (a : ℝ)]
    have hterm2 : |3 * (-(a : ℝ) * (A + B)) ^ 2| ≤ 9408 := by
      rw [abs_of_nonneg (by positivity)]
      linarith only [hb_star]
    linarith only [htri, hterm1, hterm2]
  refine ⟨ha_le, ?_⟩
  exact_mod_cast hH_real



/-- Discriminant of a depressed quartic `X^4 + c₂ X^2 + c₁ X + c₀` in terms of its 4 roots
equals `(4 * I^3 - J^2) / 27`. -/
lemma depressed_quartic_disc_eq (c₂ c₁ c₀ : ℝ) (r₁ r₂ r₃ r₄ : ℂ)
    (hfac : (X - C r₁) * (X - C r₂) * (X - C r₃) * (X - C r₄) =
      X ^ 4 + C (c₂ : ℂ) * X ^ 2 + C (c₁ : ℂ) * X + C (c₀ : ℂ)) :
    27 * ((r₁ - r₂) * (r₁ - r₃) * (r₁ - r₄) * (r₂ - r₃) * (r₂ - r₄) * (r₃ - r₄)) ^ 2 =
      4 * (12 * (c₀ : ℂ) + (c₂ : ℂ) ^ 2) ^ 3 -
      (72 * (c₂ : ℂ) * (c₀ : ℂ) - 27 * (c₁ : ℂ) ^ 2 - 2 * (c₂ : ℂ) ^ 3) ^ 2 := by
  have hexp : (X - C r₁) * (X - C r₂) * (X - C r₃) * (X - C r₄) =
      X ^ 4 + C (-(r₁ + r₂ + r₃ + r₄)) * X ^ 3 +
      C (r₁ * r₂ + r₁ * r₃ + r₁ * r₄ + r₂ * r₃ + r₂ * r₄ + r₃ * r₄) * X ^ 2 +
      C (-(r₁ * r₂ * r₃ + r₁ * r₂ * r₄ + r₁ * r₃ * r₄ + r₂ * r₃ * r₄)) * X +
      C (r₁ * r₂ * r₃ * r₄) := by
    simp only [map_neg, map_add, map_mul]; ring
  rw [hexp] at hfac
  have he1 : r₁ + r₂ + r₃ + r₄ = 0 := by
    have := congrArg (fun p : ℂ[X] => p.coeff 3) hfac
    simp [Polynomial.coeff_X_pow, -map_neg, -map_add, -map_mul] at this
    linear_combination -this
  have he2 : r₁ * r₂ + r₁ * r₃ + r₁ * r₄ + r₂ * r₃ + r₂ * r₄ + r₃ * r₄ = (c₂ : ℂ) := by
    have := congrArg (fun p : ℂ[X] => p.coeff 2) hfac
    simp [Polynomial.coeff_X_pow, -map_neg, -map_add, -map_mul] at this
    exact this
  have he3 : -(r₁ * r₂ * r₃ + r₁ * r₂ * r₄ + r₁ * r₃ * r₄ + r₂ * r₃ * r₄) = (c₁ : ℂ) := by
    have := congrArg (fun p : ℂ[X] => p.coeff 1) hfac
    simp [Polynomial.coeff_X_pow, -map_neg, -map_add, -map_mul] at this
    linear_combination this
  have he4 : r₁ * r₂ * r₃ * r₄ = (c₀ : ℂ) := by
    have := congrArg (fun p : ℂ[X] => p.coeff 0) hfac
    simp [Polynomial.coeff_X_pow, -map_neg, -map_add, -map_mul] at this
    exact this
  rw [← he2, ← he3, ← he4]
  have hr4 : r₄ = -(r₁ + r₂ + r₃) := by linear_combination he1
  rw [hr4]
  ring

/-- Mobius transfer of Vieta coefficients: if `X^4 + c₂ X^2 + c₁ X + c₀ = (X - α)(X - β)(X - ρ)(X - star ρ)`
and `(p, r, q, s)` has `p*s - q*r = 1` with `a = evalQ p q ≠ 0`, then `substQ` has Vieta roots
`α' = (s α - r)/(-q α + p)`, `β' = (s β - r)/(-q β + p)`, `ρ' = (s ρ - r)/(-q ρ + p)`. -/
lemma mobius_vieta (c₂ c₁ c₀ : ℤ) (p r q s : ℤ) (α β : ℝ) (ρ : ℂ)
    (hfac : (X - C (α : ℂ)) * (X - C (β : ℂ)) * (X - C ρ) * (X - C (starRingEnd ℂ ρ)) =
      X ^ 4 + C (c₂ : ℂ) * X ^ 2 + C (c₁ : ℂ) * X + C (c₀ : ℂ))
    (ha_ne : p ^ 4 + c₂ * p ^ 2 * q ^ 2 + c₁ * p * q ^ 3 + c₀ * q ^ 4 ≠ 0) :
    let dα : ℝ := -(q : ℝ) * α + (p : ℝ)
    let dβ : ℝ := -(q : ℝ) * β + (p : ℝ)
    let dρ : ℂ := -(q : ℂ) * ρ + (p : ℂ)
    dα ≠ 0 ∧ dβ ≠ 0 ∧ dρ ≠ 0 ∧
    let α' : ℝ := ((s : ℝ) * α - (r : ℝ)) / dα
    let β' : ℝ := ((s : ℝ) * β - (r : ℝ)) / dβ
    let ρ' : ℂ := ((s : ℂ) * ρ - (r : ℂ)) / dρ
    let a : ℤ := p ^ 4 + c₂ * p ^ 2 * q ^ 2 + c₁ * p * q ^ 3 + c₀ * q ^ 4
    let b : ℤ := 4 * p ^ 3 * r + 2 * c₂ * p * q * (r * q + p * s) +
        c₁ * q ^ 2 * (r * q + 3 * p * s) + 4 * c₀ * q ^ 3 * s
    let c : ℤ := 6 * p ^ 2 * r ^ 2 + c₂ * (r ^ 2 * q ^ 2 + 4 * p * r * q * s + p ^ 2 * s ^ 2) +
        3 * c₁ * q * s * (r * q + p * s) + 6 * c₀ * q ^ 2 * s ^ 2
    let d : ℤ := 4 * p * r ^ 3 + 2 * c₂ * r * s * (r * q + p * s) +
        c₁ * s ^ 2 * (3 * r * q + p * s) + 4 * c₀ * q * s ^ 3
    let e : ℤ := r ^ 4 + c₂ * r ^ 2 * s ^ 2 + c₁ * r * s ^ 3 + c₀ * s ^ 4
    (b : ℝ) = -(a : ℝ) * (α' + β' + 2 * ρ'.re) ∧
    (c : ℝ) = (a : ℝ) * (α' * β' + 2 * ρ'.re * (α' + β') + ρ'.re ^ 2 + ρ'.im ^ 2) ∧
    (d : ℝ) = -(a : ℝ) * ((α' + β') * (ρ'.re ^ 2 + ρ'.im ^ 2) + 2 * ρ'.re * α' * β') ∧
    (e : ℝ) = (a : ℝ) * (α' * β' * (ρ'.re ^ 2 + ρ'.im ^ 2)) := by
  have heval : ∀ u v : ℂ,
      (u - (α : ℂ) * v) * (u - (β : ℂ) * v) * (u - ρ * v) * (u - starRingEnd ℂ ρ * v) =
        u ^ 4 + (c₂ : ℂ) * u ^ 2 * v ^ 2 + (c₁ : ℂ) * u * v ^ 3 + (c₀ : ℂ) * v ^ 4 := by
    intro u v
    by_cases hv : v = 0
    · subst hv; ring
    · have := congrArg (Polynomial.eval (u / v)) hfac
      simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_add,
        Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_pow] at this
      have hv4 : v ^ 4 ≠ 0 := pow_ne_zero 4 hv
      have hmul := congrArg (· * v ^ 4) this
      field_simp at hmul
      linear_combination hmul
  have ha_c : ((p ^ 4 + c₂ * p ^ 2 * q ^ 2 + c₁ * p * q ^ 3 + c₀ * q ^ 4 : ℤ) : ℂ) ≠ 0 := by
    exact_mod_cast ha_ne
  have hprod_ne : ((p : ℂ) - (α : ℂ) * (q : ℂ)) * ((p : ℂ) - (β : ℂ) * (q : ℂ)) *
      ((p : ℂ) - ρ * (q : ℂ)) * ((p : ℂ) - starRingEnd ℂ ρ * (q : ℂ)) ≠ 0 := by
    rw [heval (p : ℂ) (q : ℂ)]
    simpa using ha_c
  have hdα_c : (-(q : ℂ) * (α : ℂ) + (p : ℂ)) ≠ 0 := by
    intro h0; apply hprod_ne
    have : (p : ℂ) - (α : ℂ) * (q : ℂ) = 0 := by linear_combination h0
    rw [this]; ring
  have hdβ_c : (-(q : ℂ) * (β : ℂ) + (p : ℂ)) ≠ 0 := by
    intro h0; apply hprod_ne
    have : (p : ℂ) - (β : ℂ) * (q : ℂ) = 0 := by linear_combination h0
    rw [this]; ring
  have hdρ : (-(q : ℂ) * ρ + (p : ℂ)) ≠ 0 := by
    intro h0; apply hprod_ne
    have : (p : ℂ) - ρ * (q : ℂ) = 0 := by linear_combination h0
    rw [this]; ring
  have hdα : (-(q : ℝ) * α + (p : ℝ)) ≠ 0 := by
    intro h0; apply hdα_c; exact_mod_cast h0
  have hdβ : (-(q : ℝ) * β + (p : ℝ)) ≠ 0 := by
    intro h0; apply hdβ_c; exact_mod_cast h0
  refine ⟨hdα, hdβ, hdρ, ?_⟩
  set dα : ℝ := -(q : ℝ) * α + (p : ℝ)
  set dβ : ℝ := -(q : ℝ) * β + (p : ℝ)
  set dρ : ℂ := -(q : ℂ) * ρ + (p : ℂ)
  set α' : ℝ := ((s : ℝ) * α - (r : ℝ)) / dα
  set β' : ℝ := ((s : ℝ) * β - (r : ℝ)) / dβ
  set ρ' : ℂ := ((s : ℂ) * ρ - (r : ℂ)) / dρ
  have hstar_dρ : starRingEnd ℂ dρ = -(q : ℂ) * starRingEnd ℂ ρ + (p : ℂ) := by
    simp [dρ]
  have hstar_dρ_ne : starRingEnd ℂ dρ ≠ 0 := by
    intro h; apply hdρ; exact (map_eq_zero (starRingEnd ℂ)).mp h
  have hstar_ρ' : starRingEnd ℂ ρ' = ((s : ℂ) * starRingEnd ℂ ρ - (r : ℂ)) / starRingEnd ℂ dρ := by
    simp [ρ', dρ]
  -- Polynomial identity in `z : ℂ`
  have hpoly : ∀ z : ℂ,
      let a : ℂ := (p : ℂ) ^ 4 + (c₂ : ℂ) * (p : ℂ) ^ 2 * (q : ℂ) ^ 2 +
          (c₁ : ℂ) * (p : ℂ) * (q : ℂ) ^ 3 + (c₀ : ℂ) * (q : ℂ) ^ 4
      ((p : ℂ) * z + (r : ℂ)) ^ 4 + (c₂ : ℂ) * ((p : ℂ) * z + (r : ℂ)) ^ 2 * ((q : ℂ) * z + (s : ℂ)) ^ 2 +
        (c₁ : ℂ) * ((p : ℂ) * z + (r : ℂ)) * ((q : ℂ) * z + (s : ℂ)) ^ 3 +
        (c₀ : ℂ) * ((q : ℂ) * z + (s : ℂ)) ^ 4 =
      a * (z - (α' : ℂ)) * (z - (β' : ℂ)) * (z - ρ') * (z - starRingEnd ℂ ρ') := by
    intro z
    rw [← heval ((p : ℂ) * z + (r : ℂ)) ((q : ℂ) * z + (s : ℂ))]
    have ha_fac : ((p : ℂ) ^ 4 + (c₂ : ℂ) * (p : ℂ) ^ 2 * (q : ℂ) ^ 2 +
        (c₁ : ℂ) * (p : ℂ) * (q : ℂ) ^ 3 + (c₀ : ℂ) * (q : ℂ) ^ 4) =
        (dα : ℂ) * (dβ : ℂ) * dρ * starRingEnd ℂ dρ := by
      rw [← heval (p : ℂ) (q : ℂ), hstar_dρ]
      simp only [dα, dβ, dρ, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_neg,
        Complex.ofReal_intCast]
      ring
    rw [ha_fac]
    have hdα_c' : (dα : ℂ) ≠ 0 := by exact_mod_cast hdα
    have hdβ_c' : (dβ : ℂ) ≠ 0 := by exact_mod_cast hdβ
    have h1 : (p : ℂ) * z + (r : ℂ) - (α : ℂ) * ((q : ℂ) * z + (s : ℂ)) = (dα : ℂ) * (z - (α' : ℂ)) := by
      have : (α' : ℂ) = ((s : ℂ) * (α : ℂ) - (r : ℂ)) / (dα : ℂ) := by
        simp [α', dα]
      rw [this]; field_simp [hdα_c']; simp [dα]; ring
    have h2 : (p : ℂ) * z + (r : ℂ) - (β : ℂ) * ((q : ℂ) * z + (s : ℂ)) = (dβ : ℂ) * (z - (β' : ℂ)) := by
      have : (β' : ℂ) = ((s : ℂ) * (β : ℂ) - (r : ℂ)) / (dβ : ℂ) := by
        simp [β', dβ]
      rw [this]; field_simp [hdβ_c']; simp [dβ]; ring
    have h3 : (p : ℂ) * z + (r : ℂ) - ρ * ((q : ℂ) * z + (s : ℂ)) = dρ * (z - ρ') := by
      dsimp only [ρ']; field_simp [hdρ]; dsimp only [dρ]; ring
    have h4 : (p : ℂ) * z + (r : ℂ) - starRingEnd ℂ ρ * ((q : ℂ) * z + (s : ℂ)) =
        starRingEnd ℂ dρ * (z - starRingEnd ℂ ρ') := by
      rw [hstar_ρ']; field_simp [hstar_dρ_ne]; rw [hstar_dρ]; ring
    rw [h1, h2, h3, h4]; ring
  -- Evaluate at z = 0, 1, -1, 2 to extract coefficients!
  have hsum : ρ' + starRingEnd ℂ ρ' = ((2 * ρ'.re : ℝ) : ℂ) := by
    rw [Complex.add_conj]
  have hmul : ρ' * starRingEnd ℂ ρ' = ((ρ'.re ^ 2 + ρ'.im ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_apply]; push_cast; ring
  set A : ℂ := ((p ^ 4 + c₂ * p ^ 2 * q ^ 2 + c₁ * p * q ^ 3 + c₀ * q ^ 4 : ℤ) : ℂ)
  set B : ℂ := ((4 * p ^ 3 * r + 2 * c₂ * p * q * (r * q + p * s) +
      c₁ * q ^ 2 * (r * q + 3 * p * s) + 4 * c₀ * q ^ 3 * s : ℤ) : ℂ)
  set C : ℂ := ((6 * p ^ 2 * r ^ 2 + c₂ * (r ^ 2 * q ^ 2 + 4 * p * r * q * s + p ^ 2 * s ^ 2) +
      3 * c₁ * q * s * (r * q + p * s) + 6 * c₀ * q ^ 2 * s ^ 2 : ℤ) : ℂ)
  set D : ℂ := ((4 * p * r ^ 3 + 2 * c₂ * r * s * (r * q + p * s) +
      c₁ * s ^ 2 * (3 * r * q + p * s) + 4 * c₀ * q * s ^ 3 : ℤ) : ℂ)
  set E : ℂ := ((r ^ 4 + c₂ * r ^ 2 * s ^ 2 + c₁ * r * s ^ 3 + c₀ * s ^ 4 : ℤ) : ℂ)
  set B' : ℂ := -A * ((α' : ℂ) + (β' : ℂ) + ((2 * ρ'.re : ℝ) : ℂ))
  set C' : ℂ := A * ((α' : ℂ) * (β' : ℂ) + ((2 * ρ'.re : ℝ) : ℂ) * ((α' : ℂ) + (β' : ℂ)) +
      ((ρ'.re ^ 2 + ρ'.im ^ 2 : ℝ) : ℂ))
  set D' : ℂ := -A * (((α' : ℂ) + (β' : ℂ)) * ((ρ'.re ^ 2 + ρ'.im ^ 2 : ℝ) : ℂ) +
      ((2 * ρ'.re : ℝ) : ℂ) * (α' : ℂ) * (β' : ℂ))
  set E' : ℂ := A * ((α' : ℂ) * (β' : ℂ) * ((ρ'.re ^ 2 + ρ'.im ^ 2 : ℝ) : ℂ))
  have hval : ∀ z : ℂ, B * z ^ 3 + C * z ^ 2 + D * z + E = B' * z ^ 3 + C' * z ^ 2 + D' * z + E' := by
    intro z
    have hz := hpoly z
    have hL : ((p : ℂ) * z + (r : ℂ)) ^ 4 + (c₂ : ℂ) * ((p : ℂ) * z + (r : ℂ)) ^ 2 * ((q : ℂ) * z + (s : ℂ)) ^ 2 +
        (c₁ : ℂ) * ((p : ℂ) * z + (r : ℂ)) * ((q : ℂ) * z + (s : ℂ)) ^ 3 +
        (c₀ : ℂ) * ((q : ℂ) * z + (s : ℂ)) ^ 4 = A * z ^ 4 + B * z ^ 3 + C * z ^ 2 + D * z + E := by
      dsimp only [A, B, C, D, E]; push_cast; ring
    have hR : ((p : ℂ) ^ 4 + (c₂ : ℂ) * (p : ℂ) ^ 2 * (q : ℂ) ^ 2 +
        (c₁ : ℂ) * (p : ℂ) * (q : ℂ) ^ 3 + (c₀ : ℂ) * (q : ℂ) ^ 4) *
        (z - (α' : ℂ)) * (z - (β' : ℂ)) * (z - ρ') * (z - starRingEnd ℂ ρ') =
        A * z ^ 4 + B' * z ^ 3 + C' * z ^ 2 + D' * z + E' := by
      have hA : ((p : ℂ) ^ 4 + (c₂ : ℂ) * (p : ℂ) ^ 2 * (q : ℂ) ^ 2 +
          (c₁ : ℂ) * (p : ℂ) * (q : ℂ) ^ 3 + (c₀ : ℂ) * (q : ℂ) ^ 4) = A := by
        dsimp only [A]; push_cast; rfl
      rw [hA]
      have hpair : (z - ρ') * (z - starRingEnd ℂ ρ') =
          z ^ 2 - (ρ' + starRingEnd ℂ ρ') * z + ρ' * starRingEnd ℂ ρ' := by ring
      calc A * (z - (α' : ℂ)) * (z - (β' : ℂ)) * (z - ρ') * (z - starRingEnd ℂ ρ')
          = A * (z - (α' : ℂ)) * (z - (β' : ℂ)) * ((z - ρ') * (z - starRingEnd ℂ ρ')) := by ring
        _ = A * (z - (α' : ℂ)) * (z - (β' : ℂ)) *
              (z ^ 2 - ((2 * ρ'.re : ℝ) : ℂ) * z + ((ρ'.re ^ 2 + ρ'.im ^ 2 : ℝ) : ℂ)) := by
            rw [hpair, hsum, hmul]
        _ = A * z ^ 4 + B' * z ^ 3 + C' * z ^ 2 + D' * z + E' := by
            dsimp only [B', C', D', E']; ring
    dsimp only at hz
    rw [hL, hR] at hz
    linear_combination hz
  have h0 := hval 0
  have h1 := hval 1
  have hm1 := hval (-1)
  have h2 := hval 2
  have hE : E = E' := by linear_combination h0
  have hC : C = C' := by linear_combination (h1 + hm1 - 2 * h0) / 2
  have hB : B = B' := by linear_combination (h2 - 2 * h1 - 2 * hC + h0) / 6
  have hD : D = D' := by linear_combination h1 - hB - hC - hE
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply Complex.ofReal_injective; dsimp only [A, B, B'] at hB; simpa using hB
  · apply Complex.ofReal_injective; dsimp only [A, C, C'] at hC; push_cast at hC ⊢; linear_combination hC
  · apply Complex.ofReal_injective; dsimp only [A, D, D'] at hD; simpa using hD
  · apply Complex.ofReal_injective; dsimp only [A, E, E'] at hE; simpa using hE


lemma substQ_inv (F : QForm) (p r q s : ℤ) (hdet : (p * s - q * r) ^ 2 = 1) :
    let δ := p * s - q * r
    substQ (substQ F p r q s) (δ * s) (-δ * r) (-δ * q) (δ * p) = F := by
  intro δ
  rw [substQ_comp]
  have h1 : p * (δ * s) + r * (-δ * q) = 1 := by dsimp only [δ]; nlinarith
  have h2 : p * (-δ * r) + r * (δ * p) = 0 := by ring
  have h3 : q * (δ * s) + s * (-δ * q) = 0 := by ring
  have h4 : q * (-δ * r) + s * (δ * p) = 1 := by dsimp only [δ]; nlinarith
  rw [h1, h2, h3, h4]
  cases F; unfold substQ; congr 1 <;> ring

lemma shear_normalize (F : QForm) (ha : F.a ≠ 0) :
    ∃ (p r q s : ℤ), (p * s - q * r) ^ 2 = 1 ∧
      let G := substQ F p r q s
      G.a = F.a ∧
      8 * G.a * G.c - 3 * G.b ^ 2 = 8 * F.a * F.c - 3 * F.b ^ 2 ∧
      0 ≤ G.b ∧ G.b ≤ 2 * |F.a| ∧ (G.b = 0 → 0 ≤ G.d) := by
  -- Shift b by 4*a*k so |b'| ≤ 2*|a|
  set m : ℤ := 4 * |F.a|
  have hm : 0 < m := by
    have : 0 < |F.a| := abs_pos.mpr ha
    linarith
  -- Choose k' : ℤ such that F.b + m * k' ∈ (-2*|F.a|, 2*|F.a|]
  set r0 : ℤ := (F.b + 2 * |F.a| - 1) % m
  have hr0_lo : 0 ≤ r0 := Int.emod_nonneg _ (ne_of_gt hm)
  have hr0_hi : r0 < m := Int.emod_lt_of_pos _ hm
  set q0 : ℤ := (F.b + 2 * |F.a| - 1) / m
  have hdiv : m * q0 + r0 = F.b + 2 * |F.a| - 1 := Int.mul_ediv_add_emod _ _
  set k : ℤ := if 0 < F.a then -q0 else q0
  have hmk : 4 * F.a * k = -(m * q0) := by
    by_cases hpos : 0 < F.a
    · simp only [k, hpos, ↓reduceIte, m, abs_of_pos hpos]; ring
    · have hneg : F.a < 0 := lt_of_le_of_ne (le_of_not_gt hpos) ha
      simp only [k, hpos, ↓reduceIte, m, abs_of_neg hneg]; ring
  set G1 := substQ F 1 k 0 1
  have hG1a : G1.a = F.a := by dsimp only [G1, substQ]; ring
  have hG1b : G1.b = F.b + 4 * F.a * k := by dsimp only [G1, substQ]; ring
  have hG1H : 8 * G1.a * G1.c - 3 * G1.b ^ 2 = 8 * F.a * F.c - 3 * F.b ^ 2 := by
    dsimp only [G1, substQ]; ring
  have hG1b_bd : |G1.b| ≤ 2 * |F.a| := by
    rw [hG1b, hmk, abs_le]
    constructor <;> linarith
  by_cases hflip : G1.b < 0 ∨ (G1.b = 0 ∧ G1.d < 0)
  · refine ⟨-1, k, 0, 1, by norm_num, ?_⟩
    have hG2 : substQ F (-1) k 0 1 = substQ G1 (-1) 0 0 1 := by
      dsimp only [G1]; rw [substQ_comp]; congr 1 <;> ring
    have ha2 : (substQ F (-1) k 0 1).a = G1.a := by rw [hG2]; dsimp only [substQ]; ring
    have hb2 : (substQ F (-1) k 0 1).b = -G1.b := by rw [hG2]; dsimp only [substQ]; ring
    have hc2 : (substQ F (-1) k 0 1).c = G1.c := by rw [hG2]; dsimp only [substQ]; ring
    have hd2 : (substQ F (-1) k 0 1).d = -G1.d := by rw [hG2]; dsimp only [substQ]; ring
    refine ⟨by rw [ha2, hG1a], ?_, ?_, ?_, ?_⟩
    · rw [ha2, hb2, hc2]; linarith [hG1H]
    · rw [hb2]; rcases hflip with h | ⟨h, _⟩ <;> linarith
    · rw [hb2]; rw [abs_le] at hG1b_bd; linarith
    · intro hb0; rw [hb2] at hb0; rw [hd2]; rcases hflip with h | ⟨_, h⟩ <;> linarith
  · refine ⟨1, k, 0, 1, by norm_num, hG1a, hG1H, ?_, ?_, ?_⟩
    · push Not at hflip; exact hflip.1
    · rw [abs_le] at hG1b_bd; exact hG1b_bd.2
    · intro hb0; push Not at hflip; exact hflip.2 hb0

/-- Syzygy reduction: from `4 ∣ b`, `2 ∣ c`, `4 ∣ d`, `invI = 448`, `invJ = -37888`,
deduce `u, r₀` with `8ac - 3b² = 16(a - 3u)`, `b³ + 8a²d - 4abc = 64 r₀`,
and `r₀² = u³ - a u² - 9 a² u + 25 a³`. -/
lemma syzygy_from_mod16 (F : QForm) (hb : 4 ∣ F.b) (hc : 2 ∣ F.c) (_hd : 4 ∣ F.d)
    (hI : invI F = 448) (hJ : invJ F = -37888) :
    ∃ u r₀ : ℤ,
      8 * F.a * F.c - 3 * F.b ^ 2 = 16 * (F.a - 3 * u) ∧
      F.b ^ 3 + 8 * F.a ^ 2 * F.d - 4 * F.a * F.b * F.c = 64 * r₀ ∧
      r₀ ^ 2 = u ^ 3 - F.a * u ^ 2 - 9 * F.a ^ 2 * u + 25 * F.a ^ 3 := by
  rcases hb with ⟨b₁, hb₁⟩
  rcases hc with ⟨c₁, hc₁⟩
  set H : ℤ := 8 * F.a * F.c - 3 * F.b ^ 2
  set R : ℤ := F.b ^ 3 + 8 * F.a ^ 2 * F.d - 4 * F.a * F.b * F.c
  have hH16 : H = 16 * (F.a * c₁ - 3 * b₁ ^ 2) := by
    dsimp only [H]; rw [hb₁, hc₁]; ring
  set h : ℤ := F.a * c₁ - 3 * b₁ ^ 2
  have hsem : 27 * R ^ 2 = -(H ^ 3 - 48 * F.a ^ 2 * 448 * H + 64 * F.a ^ 3 * (-37888)) := by
    rw [← hI, ← hJ]; dsimp only [H, R, invI, invJ]; ring
  have hsem2 : 27 * R ^ 2 = 4096 * (592 * F.a ^ 3 + 84 * F.a ^ 2 * h - h ^ 3) := by
    rw [hH16] at hsem; linarith
  have hR64 : 64 ∣ R := by
    have hd1 : 4096 ∣ 27 * R.natAbs ^ 2 := by
      have h1 : (4096 : ℤ) ∣ 27 * R ^ 2 := ⟨592 * F.a ^ 3 + 84 * F.a ^ 2 * h - h ^ 3, hsem2⟩
      have h2 : (27 : ℤ) * R ^ 2 = ((27 * R.natAbs ^ 2 : ℕ) : ℤ) := by
        push_cast; rw [sq_abs]
      rw [h2] at h1
      exact_mod_cast h1
    have hd2 : 4096 ∣ R.natAbs ^ 2 := (by decide : Nat.Coprime 4096 27).dvd_of_dvd_mul_left hd1
    have hd3 : 64 ^ 2 ∣ R.natAbs ^ 2 := by simpa using hd2
    have hd4 : 64 ∣ R.natAbs := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp hd3
    exact Int.ofNat_dvd_left.mpr hd4
  have h3ah : 3 ∣ F.a - h := by
    have h27 : (3 : ℤ) ∣ 4096 * (592 * F.a ^ 3 + 84 * F.a ^ 2 * h - h ^ 3) := by
      rw [← hsem2]; exact ⟨9 * R ^ 2, by ring⟩
    have hrem : (3 : ℤ) ∣ F.a ^ 3 - h ^ 3 := by
      rcases h27 with ⟨k, hk⟩
      refine ⟨k - (808277 * F.a ^ 3 + 114688 * F.a ^ 2 * h - 1365 * h ^ 3), ?_⟩
      linarith
    have hfermat : ∀ z : ℤ, (3 : ℤ) ∣ z ^ 3 - z := by
      intro z
      have hz : z % 3 = 0 ∨ z % 3 = 1 ∨ z % 3 = 2 := by omega
      set qz : ℤ := z / 3
      have hq : z = 3 * qz + z % 3 := (Int.mul_ediv_add_emod z 3).symm
      rcases hz with h0 | h1 | h2
      · refine ⟨9 * qz ^ 3 - qz, ?_⟩; rw [hq, h0]; ring
      · refine ⟨9 * qz ^ 3 + 9 * qz ^ 2 + 2 * qz, ?_⟩; rw [hq, h1]; ring
      · refine ⟨9 * qz ^ 3 + 18 * qz ^ 2 + 11 * qz + 2, ?_⟩; rw [hq, h2]; ring
    rcases hrem with ⟨k1, hk1⟩
    rcases hfermat F.a with ⟨k2, hk2⟩
    rcases hfermat h with ⟨k3, hk3⟩
    exact ⟨k1 - k2 + k3, by linarith⟩
  rcases hR64 with ⟨r₀, hr₀⟩
  rcases h3ah with ⟨u, hu⟩
  refine ⟨u, r₀, ?_, hr₀, ?_⟩
  · rw [hH16]; linarith
  · have hh_eq : h = F.a - 3 * u := by linarith
    have hkey : 27 * (64 * r₀) ^ 2 =
        4096 * (592 * F.a ^ 3 + 84 * F.a ^ 2 * (F.a - 3 * u) - (F.a - 3 * u) ^ 3) := by
      rw [← hr₀, ← hh_eq]; exact hsem2
    linarith



lemma u_lower_bound {a u r₀ : ℤ} (ha0 : a ≠ 0)
    (hr : r₀ ^ 2 = u ^ 3 - a * u ^ 2 - 9 * a ^ 2 * u + 25 * a ^ 3) :
    -(4 * (a.natAbs : ℤ) + 4) ≤ u := by
  by_contra hlt
  push Not at hlt
  have hnn : 0 ≤ u ^ 3 - a * u ^ 2 - 9 * a ^ 2 * u + 25 * a ^ 3 := by
    rw [← hr]; exact sq_nonneg r₀
  by_cases hap : 0 < a
  · have habs : (a.natAbs : ℤ) = a := Int.natAbs_of_nonneg (le_of_lt hap)
    rw [habs] at hlt
    set w : ℤ := -u - 4 * a
    have hw : 0 ≤ w := by linarith
    have hid : u ^ 3 - a * u ^ 2 - 9 * a ^ 2 * u + 25 * a ^ 3 =
        -(w ^ 3 + 13 * a * w ^ 2 + 47 * a ^ 2 * w + 19 * a ^ 3) := by
      dsimp only [w]; ring
    have hpos : 0 < w ^ 3 + 13 * a * w ^ 2 + 47 * a ^ 2 * w + 19 * a ^ 3 := by positivity
    linarith
  · have han : a < 0 := lt_of_le_of_ne (le_of_not_gt hap) ha0
    set m : ℤ := -a
    have hm : 0 < m := by linarith
    have habs : (a.natAbs : ℤ) = m := by
      have : (a.natAbs : ℤ) = -a := Int.ofNat_natAbs_of_nonpos (le_of_lt han)
      exact this
    rw [habs] at hlt
    set v : ℤ := -u
    have hv : 0 ≤ v := by linarith
    have hid : u ^ 3 - a * u ^ 2 - 9 * a ^ 2 * u + 25 * a ^ 3 =
        -(v * (v - 3 * m) ^ 2 + 5 * m * (v - 2 * m) ^ 2 + 2 * m ^ 2 * v + 5 * m ^ 3) := by
      dsimp only [m, v]; ring
    have hpos : 0 < v * (v - 3 * m) ^ 2 + 5 * m * (v - 2 * m) ^ 2 + 2 * m ^ 2 * v + 5 * m ^ 3 := by
      positivity
    linarith

lemma not_sq_26429841 (r : ℤ) : r ^ 2 ≠ 26429841 := by
  intro h
  have h1 : (r.natAbs : ℤ) ^ 2 = 26429841 := by
    have := Int.natAbs_sq r; linarith
  have h2 : r.natAbs ≤ 5140 ∨ 5141 ≤ r.natAbs := by omega
  rcases h2 with hle | hge
  · have : (r.natAbs : ℤ) ≤ 5140 := by exact_mod_cast hle
    nlinarith
  · have : (5141 : ℤ) ≤ r.natAbs := by exact_mod_cast hge
    nlinarith

lemma not_sq_6264729 (r : ℤ) : r ^ 2 ≠ 6264729 := by
  intro h
  have h1 : (r.natAbs : ℤ) ^ 2 = 6264729 := by
    have := Int.natAbs_sq r; linarith
  have h2 : r.natAbs ≤ 2502 ∨ 2503 ≤ r.natAbs := by omega
  rcases h2 with hle | hge
  · have : (r.natAbs : ℤ) ≤ 2502 := by exact_mod_cast hle
    nlinarith
  · have : (2503 : ℤ) ≤ r.natAbs := by exact_mod_cast hge
    nlinarith

lemma not_sq_2046496 (r : ℤ) : r ^ 2 ≠ 2046496 := by
  intro h
  have h1 : (r.natAbs : ℤ) ^ 2 = 2046496 := by
    have := Int.natAbs_sq r; linarith
  have h2 : r.natAbs ≤ 1430 ∨ 1431 ≤ r.natAbs := by omega
  rcases h2 with hle | hge
  · have : (r.natAbs : ℤ) ≤ 1430 := by exact_mod_cast hle
    nlinarith
  · have : (1431 : ℤ) ≤ r.natAbs := by exact_mod_cast hge
    nlinarith

lemma evalQ_mod16_congr (a b c d e u v : ℤ) (hb : 4 ∣ b) (hc : 2 ∣ c) (hd : 4 ∣ d) :
    (a * u ^ 4 + b * u ^ 3 * v + c * u ^ 2 * v ^ 2 + d * u * v ^ 3 + e * v ^ 4) % 16 =
    (a * (u % 4) ^ 4 + b * (u % 4) ^ 3 * (v % 4) + c * (u % 4) ^ 2 * (v % 4) ^ 2 +
     d * (u % 4) * (v % 4) ^ 3 + e * (v % 4) ^ 4) % 16 := by
  rcases hb with ⟨b₁, rfl⟩
  rcases hc with ⟨c₁, rfl⟩
  rcases hd with ⟨d₁, rfl⟩
  have hu : u = 4 * (u / 4) + u % 4 := (Int.mul_ediv_add_emod u 4).symm
  have hv : v = 4 * (v / 4) + v % 4 := (Int.mul_ediv_add_emod v 4).symm
  set u₀ := u % 4
  set v₀ := v % 4
  set qu := u / 4
  set qv := v / 4
  have hdiff : (a * u ^ 4 + 4 * b₁ * u ^ 3 * v + 2 * c₁ * u ^ 2 * v ^ 2 +
      4 * d₁ * u * v ^ 3 + e * v ^ 4) -
      (a * u₀ ^ 4 + 4 * b₁ * u₀ ^ 3 * v₀ + 2 * c₁ * u₀ ^ 2 * v₀ ^ 2 +
      4 * d₁ * u₀ * v₀ ^ 3 + e * v₀ ^ 4) =
      16 * (a * (16 * qu ^ 4 + 16 * qu ^ 3 * u₀ + 6 * qu ^ 2 * u₀ ^ 2 + qu * u₀ ^ 3) +
        b₁ * (64 * qu ^ 3 * qv + 16 * qu ^ 3 * v₀ + 48 * qu ^ 2 * qv * u₀ +
          12 * qu ^ 2 * u₀ * v₀ + 12 * qu * qv * u₀ ^ 2 + 3 * qu * u₀ ^ 2 * v₀ + qv * u₀ ^ 3) +
        c₁ * (32 * qu ^ 2 * qv ^ 2 + 16 * qu ^ 2 * qv * v₀ + 2 * qu ^ 2 * v₀ ^ 2 +
          16 * qu * qv ^ 2 * u₀ + 8 * qu * qv * u₀ * v₀ + qu * u₀ * v₀ ^ 2 +
          2 * qv ^ 2 * u₀ ^ 2 + qv * u₀ ^ 2 * v₀) +
        d₁ * (64 * qu * qv ^ 3 + 48 * qu * qv ^ 2 * v₀ + 12 * qu * qv * v₀ ^ 2 +
          qu * v₀ ^ 3 + 16 * qv ^ 3 * u₀ + 12 * qv ^ 2 * u₀ * v₀ + 3 * qv * u₀ * v₀ ^ 2) +
        e * (16 * qv ^ 4 + 16 * qv ^ 3 * v₀ + 6 * qv ^ 2 * v₀ ^ 2 + qv * v₀ ^ 3)) := by
    conv_lhs => rw [hu, hv]
    ring
  omega



def allRange (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | n + 1 => f n && allRange f n

def qr16 (n : Nat) : Bool := let r := n % 16; r == 0 || r == 1 || r == 4 || r == 9
def qr9 (n : Nat) : Bool := let r := n % 9; r == 0 || r == 1 || r == 4 || r == 7
def qr5 (n : Nat) : Bool := let r := n % 5; r == 0 || r == 1 || r == 4
def qr7 (n : Nat) : Bool := let r := n % 7; r == 0 || r == 1 || r == 2 || r == 4
def qr11 (n : Nat) : Bool := let r := n % 11; r == 0 || r == 1 || r == 3 || r == 4 || r == 5 || r == 9
def qr13 (n : Nat) : Bool := let r := n % 13; r == 0 || r == 1 || r == 3 || r == 4 || r == 9 || r == 10 || r == 12
def qr17 (n : Nat) : Bool := let r := n % 17; r == 0 || r == 1 || r == 2 || r == 4 || r == 8 || r == 9 || r == 13 || r == 15 || r == 16
def qr19 (n : Nat) : Bool := let r := n % 19; r == 0 || r == 1 || r == 4 || r == 5 || r == 6 || r == 7 || r == 9 || r == 11 || r == 16 || r == 17
def qr23 (n : Nat) : Bool := let r := n % 23; r == 0 || r == 1 || r == 2 || r == 3 || r == 4 || r == 6 || r == 8 || r == 9 || r == 12 || r == 13 || r == 16 || r == 18
def qr29 (n : Nat) : Bool := let r := n % 29; r == 0 || r == 1 || r == 4 || r == 5 || r == 6 || r == 7 || r == 9 || r == 13 || r == 16 || r == 20 || r == 22 || r == 23 || r == 24 || r == 25 || r == 28
def qr31 (n : Nat) : Bool := let r := n % 31; r == 0 || r == 1 || r == 2 || r == 4 || r == 5 || r == 7 || r == 8 || r == 9 || r == 10 || r == 14 || r == 16 || r == 18 || r == 19 || r == 20 || r == 25 || r == 28
def qr37 (n : Nat) : Bool := let r := n % 37; r == 0 || r == 1 || r == 3 || r == 4 || r == 7 || r == 9 || r == 10 || r == 11 || r == 12 || r == 16 || r == 21 || r == 25 || r == 26 || r == 27 || r == 28 || r == 30 || r == 33 || r == 34 || r == 36

def qrCheck (val : Int) : Bool :=
  if val < 0 then false
  else
    let n := val.toNat
    qr16 n && qr9 n && qr5 n && qr7 n && qr11 n && qr13 n && qr17 n && qr19 n &&
    qr23 n && qr29 n && qr31 n && qr37 n

def hitsForA (a : Int) : List Int :=
  match a with
  | -31 => [163]
  | -28 => [100, 148]
  | -24 => [88, 297]
  | -20 => [100, 141]
  | -19 => [76, 133]
  | -15 => [289]
  | -11 => [99]
  | -10 => [250]
  | -7 => [25, 37, 127]
  | -6 => [22, 183]
  | -5 => [25]
  | 1 => [-3, 0, 1, 3, 7, 13, 16, 81]
  | 2 => [-2]
  | 4 => [-12, -11, 0, 4, 12, 28, 52, 64]
  | 5 => [4, 25]
  | 8 => [-8, 25]
  | 9 => [-27, -17, 0, 9, 25, 27, 37, 63, 117, 144]
  | 11 => [22, 133]
  | 15 => [25]
  | 16 => [-48, -44, 0, 16, 48, 112, 208, 256]
  | 18 => [-18]
  | 20 => [16, 100]
  | 22 => [-77]
  | 25 => [-75, -39, 0, 25, 75, 175, 201, 325, 400]
  | 31 => [-62]
  | 32 => [-32, 100]
  | _ => []

def checkAU (a : Int) : Bool :=
  let hmax : Nat := 25 * a.natAbs + 588
  let umin : Int := -(4 * a.natAbs + 4)
  let umax : Int := (hmax / 3 + a.natAbs + 2 : Nat)
  let len : Nat := (umax - umin + 1).toNat
  let hits := hitsForA a
  allRange (fun i =>
    let u : Int := umin + i
    let val := u * u * u - a * u * u - 9 * a * a * u + 25 * a * a * a
    !qrCheck val || hits.contains u) len

def checkAllA : Bool :=
  allRange (fun k =>
    let a : Int := (k : Int) - 32
    a == 0 || checkAU a) 65

def checkRangeA (start : Int) (count : Nat) : Bool :=
  allRange (fun k =>
    let a : Int := start + k
    a == 0 || checkAU a) count

set_option maxRecDepth 100000 in
theorem au_chunk1 : checkRangeA (-32) 16 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem au_chunk2 : checkRangeA (-16) 16 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem au_chunk3 : checkRangeA 1 16 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem au_chunk4 : checkRangeA 17 16 = true := by decide +kernel


lemma qrCheck_of_sq (r : ℤ) : qrCheck (r ^ 2) = true := by
  have hnn : ¬ (r ^ 2 < 0) := by nlinarith [sq_nonneg r]
  unfold qrCheck
  simp only [hnn, ↓reduceIte]
  have hm : (r ^ 2).toNat = r.natAbs * r.natAbs := by
    have : ((r ^ 2).toNat : ℤ) = ((r.natAbs * r.natAbs : ℕ) : ℤ) := by
      push_cast; rw [Int.toNat_of_nonneg (sq_nonneg r), sq, ← Int.natAbs_mul_self]; simp
    exact_mod_cast this
  rw [hm]
  have h16 : qr16 (r.natAbs * r.natAbs) = true := by
    rw [show qr16 (r.natAbs * r.natAbs) = qr16 ((r.natAbs % 16) * (r.natAbs % 16) % 16) by
      simp [qr16, Nat.mul_mod]]
    exact (by decide : ∀ k : Fin 16, qr16 (k.val * k.val % 16) = true) ⟨r.natAbs % 16, Nat.mod_lt _ (by decide)⟩
  have h9 : qr9 (r.natAbs * r.natAbs) = true := by
    rw [show qr9 (r.natAbs * r.natAbs) = qr9 ((r.natAbs % 9) * (r.natAbs % 9) % 9) by
      simp [qr9, Nat.mul_mod]]
    exact (by decide : ∀ k : Fin 9, qr9 (k.val * k.val % 9) = true) ⟨r.natAbs % 9, Nat.mod_lt _ (by decide)⟩
  have h5 : qr5 (r.natAbs * r.natAbs) = true := by
    rw [show qr5 (r.natAbs * r.natAbs) = qr5 ((r.natAbs % 5) * (r.natAbs % 5) % 5) by
      simp [qr5, Nat.mul_mod]]
    exact (by decide : ∀ k : Fin 5, qr5 (k.val * k.val % 5) = true) ⟨r.natAbs % 5, Nat.mod_lt _ (by decide)⟩
  have h7 : qr7 (r.natAbs * r.natAbs) = true := by
    rw [show qr7 (r.natAbs * r.natAbs) = qr7 ((r.natAbs % 7) * (r.natAbs % 7) % 7) by
      simp [qr7, Nat.mul_mod]]
    exact (by decide : ∀ k : Fin 7, qr7 (k.val * k.val % 7) = true) ⟨r.natAbs % 7, Nat.mod_lt _ (by decide)⟩
  have h11 : qr11 (r.natAbs * r.natAbs) = true := by
    rw [show qr11 (r.natAbs * r.natAbs) = qr11 ((r.natAbs % 11) * (r.natAbs % 11) % 11) by
      simp [qr11, Nat.mul_mod]]
    exact (by decide : ∀ k : Fin 11, qr11 (k.val * k.val % 11) = true) ⟨r.natAbs % 11, Nat.mod_lt _ (by decide)⟩
  have h13 : qr13 (r.natAbs * r.natAbs) = true := by
    rw [show qr13 (r.natAbs * r.natAbs) = qr13 ((r.natAbs % 13) * (r.natAbs % 13) % 13) by
      simp [qr13, Nat.mul_mod]]
    exact (by decide : ∀ k : Fin 13, qr13 (k.val * k.val % 13) = true) ⟨r.natAbs % 13, Nat.mod_lt _ (by decide)⟩
  have h17 : qr17 (r.natAbs * r.natAbs) = true := by
    rw [show qr17 (r.natAbs * r.natAbs) = qr17 ((r.natAbs % 17) * (r.natAbs % 17) % 17) by
      simp [qr17, Nat.mul_mod]]
    exact (by decide : ∀ k : Fin 17, qr17 (k.val * k.val % 17) = true) ⟨r.natAbs % 17, Nat.mod_lt _ (by decide)⟩
  have h19 : qr19 (r.natAbs * r.natAbs) = true := by
    rw [show qr19 (r.natAbs * r.natAbs) = qr19 ((r.natAbs % 19) * (r.natAbs % 19) % 19) by
      simp [qr19, Nat.mul_mod]]
    exact (by decide : ∀ k : Fin 19, qr19 (k.val * k.val % 19) = true) ⟨r.natAbs % 19, Nat.mod_lt _ (by decide)⟩
  have h23 : qr23 (r.natAbs * r.natAbs) = true := by
    rw [show qr23 (r.natAbs * r.natAbs) = qr23 ((r.natAbs % 23) * (r.natAbs % 23) % 23) by
      simp [qr23, Nat.mul_mod]]
    exact (by decide : ∀ k : Fin 23, qr23 (k.val * k.val % 23) = true) ⟨r.natAbs % 23, Nat.mod_lt _ (by decide)⟩
  have h29 : qr29 (r.natAbs * r.natAbs) = true := by
    rw [show qr29 (r.natAbs * r.natAbs) = qr29 ((r.natAbs % 29) * (r.natAbs % 29) % 29) by
      simp [qr29, Nat.mul_mod]]
    exact (by decide : ∀ k : Fin 29, qr29 (k.val * k.val % 29) = true) ⟨r.natAbs % 29, Nat.mod_lt _ (by decide)⟩
  have h31 : qr31 (r.natAbs * r.natAbs) = true := by
    rw [show qr31 (r.natAbs * r.natAbs) = qr31 ((r.natAbs % 31) * (r.natAbs % 31) % 31) by
      simp [qr31, Nat.mul_mod]]
    exact (by decide : ∀ k : Fin 31, qr31 (k.val * k.val % 31) = true) ⟨r.natAbs % 31, Nat.mod_lt _ (by decide)⟩
  have h37 : qr37 (r.natAbs * r.natAbs) = true := by
    rw [show qr37 (r.natAbs * r.natAbs) = qr37 ((r.natAbs % 37) * (r.natAbs % 37) % 37) by
      simp [qr37, Nat.mul_mod]]
    exact (by decide : ∀ k : Fin 37, qr37 (k.val * k.val % 37) = true) ⟨r.natAbs % 37, Nat.mod_lt _ (by decide)⟩
  simp [h16, h9, h5, h7, h11, h13, h17, h19, h23, h29, h31, h37]

/-- The 28 valid mod-16 quartics (`|a| ≤ 32`) with their explicit `GL_2(ℤ)` equivalence witnesses
`(x₀, y₀, p, r, q, s)` such that `substQ F p r q s = modelQ x₀ y₀` and `(p*s - q*r)^2 = 1`. -/
def witness28 : List (QForm × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) :=
  [ (⟨-31, 60, -10, -4, 1⟩, (3, 4, 0, 1, 1, 1)),
    (⟨-28, 16, 20, -8, 1⟩, (1, 4, 0, 1, 1, 2)),
    (⟨-28, 32, 20, -32, 9⟩, (13, 44, 1, -3, 1, -2)),
    (⟨-19, 0, 26, 8, 1⟩, (0, 5, 0, -1, 1, 2)),
    (⟨-15, 8, 116, -208, 100⟩, (1, 4, 1, 4, 1, 3)),
    (⟨-7, 12, 26, 4, 1⟩, (-3, 4, 0, -1, 1, 1)),
    (⟨-7, 4, 110, -268, 177⟩, (7, 16, 2, -3, 1, -1)),
    (⟨1, 0, 20, 32, 4⟩, (-3, 4, -1, 0, 0, -1)),
    (⟨1, 0, 2, 40, 37⟩, (0, 5, -1, 0, 0, -1)),
    (⟨1, 0, -4, 32, 36⟩, (1, 4, -1, 0, 0, -1)),
    (⟨1, 0, -16, 32, 16⟩, (3, 4, -1, 0, 0, -1)),
    (⟨1, 0, -40, 128, -96⟩, (7, 16, -1, 0, 0, -1)),
    (⟨1, 0, -76, 352, -444⟩, (13, 44, -1, 0, 0, -1)),
    (⟨1, 0, -94, 488, -699⟩, (16, 61, -1, 0, 0, -1)),
    (⟨1, 0, -484, 5792, -19484⟩, (1, 4, 9, 10, 1, 1)),
    (⟨4, 0, 20, 16, 1⟩, (13, 44, 0, 1, 1, -4)),
    (⟨4, 0, -76, 176, -111⟩, (-3, 4, 2, 1, 1, 0)),
    (⟨5, 8, 2, -16, 1⟩, (16, 61, 0, -1, 1, -4)),
    (⟨9, 4, 14, -12, 1⟩, (7, 16, 0, -1, 1, -3)),
    (⟨9, 4, -22, 12, 1⟩, (13, 44, 0, 1, 1, -3)),
    (⟨16, 16, 8, 12, 5⟩, (16, 61, -1, 4, 1, -5)),
    (⟨16, 0, -16, 8, 1⟩, (7, 16, 0, 1, 1, -2)),
    (⟨16, 32, -16, -64, -31⟩, (3, 4, -1, -1, 1, 0)),
    (⟨16, 32, -16, 0, 1⟩, (3, 4, 0, 1, 1, 0)),
    (⟨16, 16, -88, 76, -19⟩, (0, 5, 1, 2, 1, 3)),
    (⟨32, 0, 8, 8, 1⟩, (3, 4, 0, 1, 1, -2)),
    (⟨32, 64, 56, 16, 1⟩, (7, 16, 0, 1, 1, -4)),
    (⟨32, 64, 56, 32, 9⟩, (7, 16, -1, 3, 1, -4)) ]

lemma witness28_ok :
    witness28.all (fun w =>
      let F := w.1
      let (x₀, y₀, p, r, q, s) := w.2
      (p * s - q * r) ^ 2 == 1 && substQ F p r q s == modelQ x₀ y₀ &&
      ((x₀ == -3 && y₀ == 4) || (x₀ == 0 && y₀ == 5) || (x₀ == 1 && y₀ == 4) ||
       (x₀ == 3 && y₀ == 4) || (x₀ == 7 && y₀ == 16) || (x₀ == 13 && y₀ == 44) ||
       (x₀ == 16 && y₀ == 61))) = true := by
  decide +kernel

def validAUR : List (ℤ × ℤ × ℤ) :=
  [ (-31, 163, 1732), (-28, 100, 160), (-28, 148, 1504), (-24, 88, 256), (-20, 100, 800),
    (-20, 141, 1579), (-19, 76, 361), (-19, 133, 1444), (-15, 289, 4972), (-11, 99, 968),
    (-10, 250, 4000), (-7, 25, 20), (-7, 37, 188), (-7, 127, 1448), (-6, 22, 32), (-5, 25, 100),
    (1, -3, 4), (1, 0, 5), (1, 1, 4), (1, 3, 4), (1, 7, 16), (1, 13, 44), (1, 16, 61), (1, 81, 724),
    (2, -2, 16), (4, -12, 32), (4, -11, 37), (4, 0, 40), (4, 4, 32), (4, 12, 32), (4, 28, 128),
    (4, 52, 352), (4, 64, 488), (5, 4, 47), (5, 25, 100), (8, -8, 128), (8, 25, 95),
    (9, -27, 108), (9, -17, 152), (9, 0, 135), (9, 9, 108), (9, 25, 100), (9, 27, 108),
    (9, 37, 172), (9, 63, 432), (9, 117, 1188), (9, 144, 1647), (11, 22, 121), (15, 25, 200),
    (16, -48, 256), (16, -44, 296), (16, 0, 320), (16, 16, 256), (16, 48, 256), (16, 112, 1024),
    (16, 208, 2816), (16, 256, 3904), (18, -18, 432), (20, 16, 376), (20, 100, 800), (22, -77, 121),
    (25, -75, 500), (25, -39, 716), (25, 0, 625), (25, 25, 500), (25, 75, 500), (25, 175, 2000),
    (25, 201, 2524), (25, 325, 5500), (25, 400, 7625), (31, -62, 961), (32, -32, 1024),
    (32, 100, 760) ]

def witnessForms : List QForm := witness28.map Prod.fst

def rep16 (F : QForm) : Bool :=
  (List.range 4).any fun u =>
    (List.range 4).any fun v =>
      evalQ F u v % 16 == 1

def checkOneAUR (a u r₀ : ℤ) : Bool :=
  let H := 16 * (a - 3 * u)
  let maxk : ℕ := a.natAbs / 2 + 1
  (List.range maxk).all fun k =>
    let b : ℤ := 4 * (k : ℤ)
    let numC := H + 3 * b * b
    if numC % (8 * a) != 0 then true
    else
      let c := numC / (8 * a)
      if c % 2 != 0 then true
      else
        ([1, -1] : List ℤ).all fun sgn =>
          let R := sgn * 64 * r₀
          let numD := R - b * b * b + 4 * a * b * c
          if numD % (8 * a * a) != 0 then true
          else
            let d := numD / (8 * a * a)
            if d % 4 != 0 || (b == 0 && d < 0) then true
            else
              let numE := 448 + 3 * b * d - c * c
              if numE % (12 * a) != 0 then true
              else
                let e := numE / (12 * a)
                let F : QForm := ⟨a, b, c, d, e⟩
                invJ F != -37888 || !rep16 F || witnessForms.contains F

lemma validAUR_sq_ok :
    validAUR.all (fun t =>
      t.2.2 ^ 2 == t.2.1 ^ 3 - t.1 * t.2.1 ^ 2 - 9 * t.1 ^ 2 * t.2.1 + 25 * t.1 ^ 3) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
lemma validAUR_forms_ok :
    validAUR.all (fun t => checkOneAUR t.1 t.2.1 t.2.2) = true := by
  decide +kernel



/-! ## Section 3 final assembly: `reduce_to_five_models` -/

lemma no_rat_root_of_ne_zero_sixteen (x y p q : ℤ) (hy : y ^ 2 = rhs x)
    (hx0 : x ≠ 0) (hx16 : x ≠ 16) (hpq : p ≠ 0 ∨ q ≠ 0) :
    evalQ (modelQ x y) p q ≠ 0 := by
  intro hev
  by_cases hq : q = 0
  · subst hq
    have hp : p ≠ 0 := hpq.resolve_right (not_not.mpr rfl)
    have h1 : p ^ 4 = 0 := by simpa [evalQ, modelQ] using hev
    have hp2 : p ^ 2 = 0 := by nlinarith [show p ^ 4 = (p ^ 2) ^ 2 by ring, sq_nonneg (p ^ 2)]
    exact hp (by nlinarith)
  · set g : ℤ := (Int.gcd p q : ℤ)
    have hg_pos : 0 < g := by
      dsimp only [g]
      exact_mod_cast (Int.gcd_pos_of_ne_zero_right p hq)
    have hg_ne : g ≠ 0 := ne_of_gt hg_pos
    have hgp : g ∣ p := Int.gcd_dvd_left p q
    have hgq : g ∣ q := Int.gcd_dvd_right p q
    rcases hgp with ⟨p', hp'⟩
    rcases hgq with ⟨q', hq'⟩
    have hq'_ne : q' ≠ 0 := fun h => hq (by rw [hq', h, mul_zero])
    have hev' : evalQ (modelQ x y) p' q' = 0 := by
      have hscale : evalQ (modelQ x y) (g * p') (g * q') = g ^ 4 * evalQ (modelQ x y) p' q' := by
        unfold evalQ modelQ; ring
      rw [hp', hq', hscale] at hev
      exact (mul_eq_zero.mp hev).resolve_left (pow_ne_zero 4 hg_ne)
    have hcop : IsCoprime q' p' := by
      have hgcd1 : Int.gcd p' q' = 1 := by
        have hmul : Int.gcd (g * p') (g * q') = g.natAbs * Int.gcd p' q' := by
          have h1 : (g * p').natAbs = g.natAbs * p'.natAbs := Int.natAbs_mul g p'
          have h2 : (g * q').natAbs = g.natAbs * q'.natAbs := Int.natAbs_mul g q'
          dsimp [Int.gcd]
          rw [h1, h2, Nat.gcd_mul_left]
        have hg_abs : g.natAbs = Int.gcd p q := Int.natAbs_natCast _
        rw [← hp', ← hq', hg_abs] at hmul
        have hpos : 0 < Int.gcd p q := Int.gcd_pos_of_ne_zero_right p hq
        nlinarith
      exact (Int.isCoprime_iff_gcd_eq_one.mpr hgcd1).symm
    have hq_dvd_p4 : q' ∣ p' ^ 4 := by
      refine ⟨-((2 - 6 * x) * p' ^ 2 * q' + 8 * y * p' * q' ^ 2 + (37 + 2 * x - 3 * x ^ 2) * q' ^ 3), ?_⟩
      unfold evalQ modelQ at hev'
      linarith
    have hq_unit : IsUnit q' := by
      have hcop4 : IsCoprime q' (p' ^ 4) := hcop.pow_right
      exact isUnit_of_dvd_one (hcop4.dvd_of_dvd_mul_right (by simpa using hq_dvd_p4))
    have hq_pm : q' = 1 ∨ q' = -1 := Int.isUnit_iff.mp hq_unit
    have hroot : evalQ (modelQ x y) (-(-p' * q')) 1 = 0 := by
      rcases hq_pm with rfl | rfl
      · simpa using hev'
      · have : evalQ (modelQ x y) (-p') 1 = evalQ (modelQ x y) p' (-1) := by
          unfold evalQ modelQ; ring
        simpa [this] using hev'
    rcases rational_root_cases x y (-p' * q') hy hroot with h0 | h16
    · exact hx0 h0
    · exact hx16 h16

lemma allRange_iff (f : ℕ → Bool) (n : ℕ) :
    allRange f n = true ↔ ∀ i < n, f i = true := by
  induction n with
  | zero => simp [allRange]
  | succ k ih =>
    simp only [allRange, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨hk, hlt⟩ i hi
      by_cases heq : i = k
      · subst heq; exact hk
      · exact hlt i (by omega)
    · intro h
      exact ⟨h k (by omega), fun i hi => h i (by omega)⟩

def checkHitsInValidAUR : Bool :=
  (List.range 65).all fun k =>
    let a : ℤ := (k : ℤ) - 32
    a == 0 || (hitsForA a).all fun u =>
      (a == -24 && u == 297) || (a == -6 && u == 183) || (a == 11 && u == 133) ||
      validAUR.any (fun t => t.1 == a && t.2.1 == u)

set_option maxRecDepth 100000 in
lemma hits_in_validAUR_ok : checkHitsInValidAUR = true := by decide +kernel

lemma au_in_validAUR {a u r₀ : ℤ} (ha0 : a ≠ 0) (ha32 : a.natAbs ≤ 32)
    (hu_hi : 3 * u ≤ a + 25 * |a| + 588)
    (hr : r₀ ^ 2 = u ^ 3 - a * u ^ 2 - 9 * a ^ 2 * u + 25 * a ^ 3) :
    (a, u, (r₀.natAbs : ℤ)) ∈ validAUR := by
  have hcheckAU : checkAU a = true := by
    have ha_bd : -32 ≤ a ∧ a ≤ 32 := by
      have : |a| ≤ 32 := by rw [Int.abs_eq_natAbs]; exact_mod_cast ha32
      exact abs_le.mp this
    by_cases h1 : a ≤ -17
    · have hk : (a + 32).toNat < 16 := by omega
      have h := (allRange_iff _ 16).mp au_chunk1 (a + 32).toNat hk
      have ha_eq : (-32 : ℤ) + ((a + 32).toNat : ℤ) = a := by omega
      simp only [ha_eq, Bool.or_eq_true, beq_iff_eq] at h
      exact h.resolve_left ha0
    · by_cases h2 : a ≤ -1
      · have hk : (a + 16).toNat < 16 := by omega
        have h := (allRange_iff _ 16).mp au_chunk2 (a + 16).toNat hk
        have ha_eq : (-16 : ℤ) + ((a + 16).toNat : ℤ) = a := by omega
        simp only [ha_eq, Bool.or_eq_true, beq_iff_eq] at h
        exact h.resolve_left ha0
      · by_cases h3 : a ≤ 16
        · have hk : (a - 1).toNat < 16 := by omega
          have h := (allRange_iff _ 16).mp au_chunk3 (a - 1).toNat hk
          have ha_eq : (1 : ℤ) + ((a - 1).toNat : ℤ) = a := by omega
          simp only [ha_eq, Bool.or_eq_true, beq_iff_eq] at h
          exact h.resolve_left ha0
        · have hk : (a - 17).toNat < 16 := by omega
          have h := (allRange_iff _ 16).mp au_chunk4 (a - 17).toNat hk
          have ha_eq : (17 : ℤ) + ((a - 17).toNat : ℤ) = a := by omega
          simp only [ha_eq, Bool.or_eq_true, beq_iff_eq] at h
          exact h.resolve_left ha0
  have hu_lo : -(4 * (a.natAbs : ℤ) + 4) ≤ u := u_lower_bound ha0 hr
  have hu_in_hits : u ∈ hitsForA a := by
    unfold checkAU at hcheckAU
    dsimp only at hcheckAU
    set umin : ℤ := -(4 * (a.natAbs : ℤ) + 4)
    set hmax : ℕ := 25 * a.natAbs + 588
    set umax : ℤ := ((hmax / 3 + a.natAbs + 2 : ℕ) : ℤ)
    have habs_eq : |a| = (a.natAbs : ℤ) := Int.abs_eq_natAbs a
    have hu_le_umax : u ≤ umax := by
      dsimp only [umax, hmax]
      rw [habs_eq] at hu_hi
      have ha_le_abs : a ≤ (a.natAbs : ℤ) := by
        rw [← habs_eq]; exact le_abs_self a
      omega
    have hi_lt : (u - umin).toNat < (umax - umin + 1).toNat := by omega
    have hstep := (allRange_iff _ _).mp hcheckAU (u - umin).toNat hi_lt
    have hu_eq : umin + ((u - umin).toNat : ℤ) = u := by omega
    rw [hu_eq] at hstep
    have hval : u * u * u - a * u * u - 9 * a * a * u + 25 * a * a * a = r₀ ^ 2 := by
      rw [hr]; ring
    rw [hval, qrCheck_of_sq r₀] at hstep
    simpa [List.contains_iff_mem] using hstep
  have hk_lt : (a + 32).toNat < 65 := by
    have : |a| ≤ 32 := by rw [Int.abs_eq_natAbs]; exact_mod_cast ha32
    have := abs_le.mp this
    omega
  have hvalid := hits_in_validAUR_ok
  unfold checkHitsInValidAUR at hvalid
  rw [List.all_eq_true] at hvalid
  have hspec := hvalid (a + 32).toNat (List.mem_range.mpr hk_lt)
  have ha_eq : ((a + 32).toNat : ℤ) - 32 = a := by
    have : |a| ≤ 32 := by rw [Int.abs_eq_natAbs]; exact_mod_cast ha32
    have := abs_le.mp this
    omega
  simp only [ha_eq, Bool.or_eq_true, beq_iff_eq] at hspec
  have hspec2 := hspec.resolve_left ha0
  rw [List.all_eq_true] at hspec2
  have hu_spec := hspec2 u hu_in_hits
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, List.any_eq_true] at hu_spec
  rcases hu_spec with (((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) | ⟨t, ht_mem, hta, htu⟩)
  · exact absurd (by norm_num at hr; exact hr) (not_sq_26429841 r₀)
  · exact absurd (by norm_num at hr; exact hr) (not_sq_6264729 r₀)
  · exact absurd (by norm_num at hr; exact hr) (not_sq_2046496 r₀)
  · have hsq := validAUR_sq_ok
    rw [List.all_eq_true] at hsq
    have htsq := hsq t ht_mem
    simp only [beq_iff_eq] at htsq
    have hreq : t.2.2 ^ 2 = (r₀.natAbs : ℤ) ^ 2 := by
      rw [htsq, hta, htu, ← hr, Int.natAbs_sq]
    have ht_nonneg : 0 ≤ t.2.2 := by
      have hpos_all : validAUR.all (fun x => 0 ≤ x.2.2) = true := by decide +kernel
      rw [List.all_eq_true] at hpos_all
      simpa using hpos_all t ht_mem
    have hr_eq : t.2.2 = (r₀.natAbs : ℤ) := by nlinarith [Nat.cast_nonneg (α := ℤ) r₀.natAbs]
    have hteq : t = (a, u, (r₀.natAbs : ℤ)) := by
      rcases t with ⟨t1, t2, t3⟩
      simp only at hta htu hr_eq
      subst hta htu hr_eq; rfl
    rwa [← hteq]

lemma rep16_of_evalQ_one (F : QForm) (hb : 4 ∣ F.b) (hc : 2 ∣ F.c) (hd : 4 ∣ F.d)
    (u v : ℤ) (h : evalQ F u v = 1) : rep16 F = true := by
  unfold rep16
  rw [List.any_eq_true]
  refine ⟨(u % 4).toNat, List.mem_range.mpr (by omega), ?_⟩
  rw [List.any_eq_true]
  refine ⟨(v % 4).toNat, List.mem_range.mpr (by omega), ?_⟩
  have hu : ((u % 4).toNat : ℤ) = u % 4 := Int.toNat_of_nonneg (Int.emod_nonneg u (by decide))
  have hv : ((v % 4).toNat : ℤ) = v % 4 := Int.toNat_of_nonneg (Int.emod_nonneg v (by decide))
  simp only [beq_iff_eq, hu, hv]
  have hcongr := evalQ_mod16_congr F.a F.b F.c F.d F.e u v hb hc hd
  unfold evalQ at h ⊢
  omega

lemma normalized_mod16_in_witness28 (F : QForm)
    (ha0 : F.a ≠ 0) (ha32 : F.a.natAbs ≤ 32)
    (hb4 : 4 ∣ F.b) (hc2 : 2 ∣ F.c) (hd4 : 4 ∣ F.d)
    (hb_lo : 0 ≤ F.b) (hb_hi : F.b ≤ 2 * |F.a|) (hbd : F.b = 0 → 0 ≤ F.d)
    (hI : invI F = 448) (hJ : invJ F = -37888)
    (hH_bd : |8 * F.a * F.c - 3 * F.b ^ 2| ≤ 400 * |F.a| + 9408)
    (hrep : rep16 F = true) :
    F ∈ witnessForms := by
  obtain ⟨u, r₀, hH, hR, hsq⟩ := syzygy_from_mod16 F hb4 hc2 hd4 hI hJ
  have hu_hi : 3 * u ≤ F.a + 25 * |F.a| + 588 := by
    have h1 := (abs_le.mp hH_bd).1
    linarith
  have hmem := au_in_validAUR ha0 ha32 hu_hi hsq
  have hchk := validAUR_forms_ok
  rw [List.all_eq_true] at hchk
  have h1 := hchk (F.a, u, (r₀.natAbs : ℤ)) hmem
  unfold checkOneAUR at h1
  dsimp only at h1
  rw [List.all_eq_true] at h1
  rcases hb4 with ⟨kb, hkb⟩
  have hkb_nn : 0 ≤ kb := by omega
  have hkb_lt : kb.toNat < F.a.natAbs / 2 + 1 := by
    have habs : |F.a| = (F.a.natAbs : ℤ) := Int.abs_eq_natAbs F.a
    omega
  have h2 := h1 kb.toNat (List.mem_range.mpr hkb_lt)
  have hkb_eq : 4 * (kb.toNat : ℤ) = F.b := by omega
  rw [hkb_eq] at h2
  have hnumC : 16 * (F.a - 3 * u) + 3 * F.b * F.b = (8 * F.a) * F.c := by
    linarith [hH]
  have hmodC : (16 * (F.a - 3 * u) + 3 * F.b * F.b) % (8 * F.a) = 0 := by
    rw [hnumC]; exact Int.mul_emod_right _ _
  have hdivC : (16 * (F.a - 3 * u) + 3 * F.b * F.b) / (8 * F.a) = F.c := by
    rw [hnumC]; exact Int.mul_ediv_cancel_left F.c (by omega)
  simp only [hmodC, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hdivC] at h2
  have hmodc2 : F.c % 2 = 0 := Int.emod_eq_zero_of_dvd hc2
  simp only [hmodc2, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h2
  rw [List.all_eq_true] at h2
  set sgn : ℤ := if 0 ≤ r₀ then 1 else -1
  have hsgn_mem : sgn ∈ ([1, -1] : List ℤ) := by
    dsimp only [sgn]; split_ifs <;> simp
  have hsgn_r0 : sgn * (r₀.natAbs : ℤ) = r₀ := by
    dsimp only [sgn]
    split_ifs with hr0
    · rw [one_mul, Int.natAbs_of_nonneg hr0]
    · have : (r₀.natAbs : ℤ) = -r₀ := Int.ofNat_natAbs_of_nonpos (by omega)
      rw [this]; ring
  have h3 := h2 sgn hsgn_mem
  have hR' : sgn * 64 * (r₀.natAbs : ℤ) = 64 * r₀ := by
    linear_combination 64 * hsgn_r0
  have hnumD : sgn * 64 * (r₀.natAbs : ℤ) - F.b * F.b * F.b + 4 * F.a * F.b * F.c =
      (8 * F.a * F.a) * F.d := by
    rw [hR']; linarith [hR]
  have h8a2_ne : 8 * F.a * F.a ≠ 0 := by
    intro h0; exact ha0 (by nlinarith)
  have hmodD : (sgn * 64 * (r₀.natAbs : ℤ) - F.b * F.b * F.b + 4 * F.a * F.b * F.c) % (8 * F.a * F.a) = 0 := by
    rw [hnumD]; exact Int.mul_emod_right _ _
  have hdivD : (sgn * 64 * (r₀.natAbs : ℤ) - F.b * F.b * F.b + 4 * F.a * F.b * F.c) / (8 * F.a * F.a) = F.d := by
    rw [hnumD]; exact Int.mul_ediv_cancel_left F.d h8a2_ne
  simp only [hmodD, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hdivD] at h3
  have hmodd4 : F.d % 4 = 0 := Int.emod_eq_zero_of_dvd hd4
  have hbd_bool : (F.b == 0 && decide (F.d < 0)) = false := by
    by_cases hb0 : F.b = 0
    · have := hbd hb0; simp [hb0]; omega
    · simp [hb0]
  simp only [hmodd4, bne_self_eq_false, Bool.false_or, hbd_bool, Bool.false_eq_true, ↓reduceIte] at h3
  have hnumE : 448 + 3 * F.b * F.d - F.c * F.c = (12 * F.a) * F.e := by
    unfold invI at hI; linarith
  have hmodE : (448 + 3 * F.b * F.d - F.c * F.c) % (12 * F.a) = 0 := by
    rw [hnumE]; exact Int.mul_emod_right _ _
  have hdivE : (448 + 3 * F.b * F.d - F.c * F.c) / (12 * F.a) = F.e := by
    rw [hnumE]; exact Int.mul_ediv_cancel_left F.e (by omega)
  simp only [hmodE, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hdivE] at h3
  have hFeq : (⟨F.a, F.b, F.c, F.d, F.e⟩ : QForm) = F := by cases F; rfl
  rw [hFeq, hJ, hrep] at h3
  simpa [List.contains_iff_mem] using h3

theorem reduce_to_five_models (x y : ℤ) (hy : y ^ 2 = rhs x) :
    x = 0 ∨ x = 16 ∨
    ∃ (x₀ y₀ p r q s : ℤ),
      ((x₀ = -3 ∧ y₀ = 4) ∨ (x₀ = 1 ∧ y₀ = 4) ∨ (x₀ = 3 ∧ y₀ = 4) ∨
       (x₀ = 7 ∧ y₀ = 16) ∨ (x₀ = 13 ∧ y₀ = 44)) ∧
      (p * s - q * r) ^ 2 = 1 ∧
      substQ (modelQ x₀ y₀) p r q s = modelQ x y := by
  by_cases hx0 : x = 0
  · exact Or.inl hx0
  by_cases hx16 : x = 16
  · exact Or.inr (Or.inl hx16)
  right; right
  have hinv := model_invariants x y hy
  set c₂ : ℤ := 2 - 6 * x
  set c₁ : ℤ := 8 * y
  set c₀ : ℤ := 37 + 2 * x - 3 * x ^ 2
  have hI0 : 12 * (c₀ : ℝ) + (c₂ : ℝ) ^ 2 = 448 := by
    have h1 : 12 * c₀ + c₂ ^ 2 = 448 := by
      have := hinv.1; unfold invI modelQ at this; linarith
    exact_mod_cast h1
  have hJ0 : 72 * (c₂ : ℝ) * (c₀ : ℝ) - 27 * (c₁ : ℝ) ^ 2 - 2 * (c₂ : ℝ) ^ 3 = -37888 := by
    have h1 : 72 * c₂ * c₀ - 27 * c₁ ^ 2 - 2 * c₂ ^ 3 = -37888 := by
      have := hinv.2; unfold invJ modelQ at this; linarith
    exact_mod_cast h1
  obtain ⟨α, β, ρ, hρ_im, hfac⟩ := quartic_roots_of_neg_disc (c₂ : ℝ) (c₁ : ℝ) (c₀ : ℝ) (by
    intro r₁ r₂ r₃ r₄ hf
    have hdisc := depressed_quartic_disc_eq (c₂ : ℝ) (c₁ : ℝ) (c₀ : ℝ) r₁ r₂ r₃ r₄ hf
    have hI_c : 12 * ((c₀ : ℝ) : ℂ) + ((c₂ : ℝ) : ℂ) ^ 2 = 448 := by exact_mod_cast hI0
    have hJ_c : 72 * ((c₂ : ℝ) : ℂ) * ((c₀ : ℝ) : ℂ) - 27 * ((c₁ : ℝ) : ℂ) ^ 2 -
        2 * ((c₂ : ℝ) : ℂ) ^ 3 = -37888 := by exact_mod_cast hJ0
    rw [hI_c, hJ_c] at hdisc
    have hre := congrArg Complex.re hdisc
    norm_num at hre
    linarith)
  obtain ⟨p₁, r₁, q₁, s₁, hdet₁, _, _, ht₁, _⟩ := modular_fund_domain ρ hρ_im
  set Q₁ := substQ (modelQ x y) p₁ r₁ q₁ s₁
  have hpq₁ : p₁ ≠ 0 ∨ q₁ ≠ 0 := by
    by_contra h; push Not at h; rcases h with ⟨rfl, rfl⟩; omega
  have hQ₁a_ne : Q₁.a ≠ 0 := by
    have h1 : Q₁.a = evalQ (modelQ x y) p₁ q₁ := rfl
    rw [h1]; exact no_rat_root_of_ne_zero_sixteen x y p₁ q₁ hy hx0 hx16 hpq₁
  have hfac' : (X - C (α : ℂ)) * (X - C (β : ℂ)) * (X - C ρ) * (X - C (starRingEnd ℂ ρ)) =
      X ^ 4 + C (c₂ : ℂ) * X ^ 2 + C (c₁ : ℂ) * X + C (c₀ : ℂ) := by
    simpa using hfac
  have ha_ne' : p₁ ^ 4 + c₂ * p₁ ^ 2 * q₁ ^ 2 + c₁ * p₁ * q₁ ^ 3 + c₀ * q₁ ^ 4 ≠ 0 := by
    simpa [Q₁, substQ, modelQ, c₂, c₁, c₀] using hQ₁a_ne
  obtain ⟨_, _, _, hvb, hvc, hvd, hve⟩ := mobius_vieta c₂ c₁ c₀ p₁ r₁ q₁ s₁ α β ρ hfac' ha_ne'
  have hQ₁_I : invI Q₁ = 448 := by
    rw [invI_substQ, hinv.1, hdet₁]; norm_num
  have hQ₁_J : invJ Q₁ = -37888 := by
    rw [invJ_substQ, hinv.2, hdet₁]; norm_num
  have hQ₁_eq : Q₁.a = p₁ ^ 4 + c₂ * p₁ ^ 2 * q₁ ^ 2 + c₁ * p₁ * q₁ ^ 3 + c₀ * q₁ ^ 4 ∧
      Q₁.b = 4 * p₁ ^ 3 * r₁ + 2 * c₂ * p₁ * q₁ * (r₁ * q₁ + p₁ * s₁) +
        c₁ * q₁ ^ 2 * (r₁ * q₁ + 3 * p₁ * s₁) + 4 * c₀ * q₁ ^ 3 * s₁ ∧
      Q₁.c = 6 * p₁ ^ 2 * r₁ ^ 2 + c₂ * (r₁ ^ 2 * q₁ ^ 2 + 4 * p₁ * r₁ * q₁ * s₁ + p₁ ^ 2 * s₁ ^ 2) +
        3 * c₁ * q₁ * s₁ * (r₁ * q₁ + p₁ * s₁) + 6 * c₀ * q₁ ^ 2 * s₁ ^ 2 ∧
      Q₁.d = 4 * p₁ * r₁ ^ 3 + 2 * c₂ * r₁ * s₁ * (r₁ * q₁ + p₁ * s₁) +
        c₁ * s₁ ^ 2 * (3 * r₁ * q₁ + p₁ * s₁) + 4 * c₀ * q₁ * s₁ ^ 3 ∧
      Q₁.e = r₁ ^ 4 + c₂ * r₁ ^ 2 * s₁ ^ 2 + c₁ * r₁ * s₁ ^ 3 + c₀ * s₁ ^ 4 := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (dsimp only [Q₁, substQ, modelQ, c₂, c₁, c₀]; ring)
  obtain ⟨hQ₁a32, hQ₁H_bd⟩ := resolvent_bounds Q₁.a Q₁.b Q₁.c Q₁.d Q₁.e
    (((s₁ : ℝ) * α - (r₁ : ℝ)) / (-(q₁ : ℝ) * α + (p₁ : ℝ)))
    (((s₁ : ℝ) * β - (r₁ : ℝ)) / (-(q₁ : ℝ) * β + (p₁ : ℝ)))
    ((((s₁ : ℂ) * ρ - (r₁ : ℂ)) / (-(q₁ : ℂ) * ρ + (p₁ : ℂ))).re)
    ((((s₁ : ℂ) * ρ - (r₁ : ℂ)) / (-(q₁ : ℂ) * ρ + (p₁ : ℂ))).im)
    hQ₁a_ne ht₁ hQ₁_I hQ₁_J
    (by rw [hQ₁_eq.1, hQ₁_eq.2.1]; exact hvb)
    (by rw [hQ₁_eq.1, hQ₁_eq.2.2.1]; exact hvc)
    (by rw [hQ₁_eq.1, hQ₁_eq.2.2.2.1]; exact hvd)
    (by rw [hQ₁_eq.1, hQ₁_eq.2.2.2.2]; exact hve)
  obtain ⟨p₂, r₂, q₂, s₂, hdet₂, hQ₂a, hQ₂H, hQ₂b_lo, hQ₂b_hi, hQ₂bd⟩ := shear_normalize Q₁ hQ₁a_ne
  set p₃ := p₁ * p₂ + r₁ * q₂
  set r₃ := p₁ * r₂ + r₁ * s₂
  set q₃ := q₁ * p₂ + s₁ * q₂
  set s₃ := q₁ * r₂ + s₁ * s₂
  have hdet₃ : (p₃ * s₃ - q₃ * r₃) ^ 2 = 1 := by
    have hmul : p₃ * s₃ - q₃ * r₃ = (p₁ * s₁ - q₁ * r₁) * (p₂ * s₂ - q₂ * r₂) := by
      dsimp only [p₃, r₃, q₃, s₃]; ring
    rw [hmul, hdet₁, one_mul]; exact hdet₂
  set Q₃ := substQ Q₁ p₂ r₂ q₂ s₂
  have hQ₃_eq : Q₃ = substQ (modelQ x y) p₃ r₃ q₃ s₃ := by
    dsimp only [Q₃, Q₁, p₃, r₃, q₃, s₃]; exact substQ_comp _ _ _ _ _ _ _ _ _
  have hQ₃_div : 4 ∣ Q₃.b ∧ 2 ∣ Q₃.c ∧ 4 ∣ Q₃.d := by
    rw [hQ₃_eq]
    exact div_substQ (F := modelQ x y) (by simp [modelQ])
      ⟨1 - 3 * x, by dsimp [modelQ]; ring⟩ ⟨2 * y, by dsimp [modelQ]; ring⟩ p₃ r₃ q₃ s₃
  have hQ₃_I : invI Q₃ = 448 := by
    rw [hQ₃_eq, invI_substQ, hinv.1]
    have h4 : (p₃ * s₃ - q₃ * r₃) ^ 4 = ((p₃ * s₃ - q₃ * r₃) ^ 2) ^ 2 := by ring
    rw [h4, hdet₃]; norm_num
  have hQ₃_J : invJ Q₃ = -37888 := by
    rw [hQ₃_eq, invJ_substQ, hinv.2]
    have h6 : (p₃ * s₃ - q₃ * r₃) ^ 6 = ((p₃ * s₃ - q₃ * r₃) ^ 2) ^ 3 := by ring
    rw [h6, hdet₃]; norm_num
  have hQ₃_rep : rep16 Q₃ = true := by
    apply rep16_of_evalQ_one Q₃ hQ₃_div.1 hQ₃_div.2.1 hQ₃_div.2.2 s₃ (-q₃)
    rw [hQ₃_eq, evalQ_substQ]
    have h1 : p₃ * s₃ + r₃ * (-q₃) = p₃ * s₃ - q₃ * r₃ := by ring
    have h2 : q₃ * s₃ + s₃ * (-q₃) = 0 := by ring
    rw [h1, h2]
    unfold evalQ modelQ
    have h4 : (p₃ * s₃ - q₃ * r₃) ^ 4 = ((p₃ * s₃ - q₃ * r₃) ^ 2) ^ 2 := by ring
    linear_combination h4 + ((p₃ * s₃ - q₃ * r₃) ^ 2 + 1) * hdet₃
  have hQ₃_mem : Q₃ ∈ witnessForms :=
    normalized_mod16_in_witness28 Q₃ (by rw [hQ₂a]; exact hQ₁a_ne) (by rw [hQ₂a]; exact hQ₁a32)
      hQ₃_div.1 hQ₃_div.2.1 hQ₃_div.2.2 hQ₂b_lo (by rw [hQ₂a]; exact hQ₂b_hi) hQ₂bd
      hQ₃_I hQ₃_J (by rw [hQ₂H, hQ₂a]; exact hQ₁H_bd) hQ₃_rep
  unfold witnessForms at hQ₃_mem
  rw [List.mem_map] at hQ₃_mem
  obtain ⟨w, hw_mem, hw_eq⟩ := hQ₃_mem
  have hw_ok := witness28_ok
  rw [List.all_eq_true] at hw_ok
  have hw_spec := hw_ok w hw_mem
  rcases w with ⟨F, x₀, y₀, p₄, r₄, q₄, s₄⟩
  simp only at hw_eq hw_spec
  subst hw_eq
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hw_spec
  rcases hw_spec with ⟨⟨hdet₄, hsub₄⟩, hxy₀⟩
  set P := p₃ * p₄ + r₃ * q₄
  set R := p₃ * r₄ + r₃ * s₄
  set Q := q₃ * p₄ + s₃ * q₄
  set S := q₃ * r₄ + s₃ * s₄
  have hdetP : (P * S - Q * R) ^ 2 = 1 := by
    have hmul : P * S - Q * R = (p₃ * s₃ - q₃ * r₃) * (p₄ * s₄ - q₄ * r₄) := by
      dsimp only [P, R, Q, S]; ring
    rw [hmul, mul_pow, hdet₃, hdet₄, one_mul]
  have hsubP : substQ (modelQ x y) P R Q S = modelQ x₀ y₀ := by
    rw [← hsub₄, hQ₃_eq, substQ_comp]
  have hnot0 : ¬ (x₀ = 0 ∧ y₀ = 5) := by
    rintro ⟨rfl, rfl⟩
    have hroot : evalQ (modelQ 0 5) (-1) 1 = 0 := by unfold evalQ modelQ; norm_num
    rw [← hsubP, evalQ_substQ] at hroot
    have hne : P * (-1) + R * 1 ≠ 0 ∨ Q * (-1) + S * 1 ≠ 0 := by
      by_contra h; push Not at h
      have h0 : P * S - Q * R = 0 := by linear_combination P * h.2 - Q * h.1
      rw [h0] at hdetP; norm_num at hdetP
    exact no_rat_root_of_ne_zero_sixteen x y _ _ hy hx0 hx16 hne hroot
  have hnot16 : ¬ (x₀ = 16 ∧ y₀ = 61) := by
    rintro ⟨rfl, rfl⟩
    have hroot : evalQ (modelQ 16 61) 3 1 = 0 := by unfold evalQ modelQ; norm_num
    rw [← hsubP, evalQ_substQ] at hroot
    have hne : P * 3 + R * 1 ≠ 0 ∨ Q * 3 + S * 1 ≠ 0 := by
      by_contra h; push Not at h
      have h0 : P * S - Q * R = 0 := by linear_combination P * h.2 - Q * h.1
      rw [h0] at hdetP; norm_num at hdetP
    exact no_rat_root_of_ne_zero_sixteen x y _ _ hy hx0 hx16 hne hroot
  have hfive : (x₀ = -3 ∧ y₀ = 4) ∨ (x₀ = 1 ∧ y₀ = 4) ∨ (x₀ = 3 ∧ y₀ = 4) ∨
      (x₀ = 7 ∧ y₀ = 16) ∨ (x₀ = 13 ∧ y₀ = 44) := by
    rcases hxy₀ with ((((((h | h) | h) | h) | h) | h) | h)
    · exact Or.inl h
    · exact absurd h hnot0
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
    · exact absurd h hnot16
  set δ := P * S - Q * R
  refine ⟨x₀, y₀, δ * S, -δ * R, -δ * Q, δ * P, hfive, ?_, ?_⟩
  · have h1 : (δ * S) * (δ * P) - (-δ * Q) * (-δ * R) = δ ^ 2 * δ := by dsimp only [δ]; ring
    rw [h1, hdetP, one_mul]; exact hdetP
  · rw [← hsubP]
    exact substQ_inv (modelQ x y) P R Q S hdetP



structure Quartic where
  q₂ : ℤ
  q₁ : ℤ
  q₀ : ℤ

/-- Elements of `R[z] / (z^4 + q₂ z^2 + q₁ z + q₀)` represented as 4-tuples `(a, b, c, d)`. -/
structure A4 (q : Quartic) (R : Type*) where
  a : R
  b : R
  c : R
  d : R
deriving DecidableEq

lemma A4.mk_eq {q : Quartic} {R : Type*} {x y : A4 q R}
    (ha : x.a = y.a) (hb : x.b = y.b) (hc : x.c = y.c) (hd : x.d = y.d) : x = y := by
  cases x; cases y; simp only at ha hb hc hd; subst ha hb hc hd; rfl

section CommRingInst

variable {q : Quartic} {R : Type*} [CommRing R]

def A4.timesZ (x : A4 q R) : A4 q R :=
  ⟨-(q.q₀ : R) * x.d, x.a - (q.q₁ : R) * x.d, x.b - (q.q₂ : R) * x.d, x.c⟩

def A4.add' (x y : A4 q R) : A4 q R := ⟨x.a + y.a, x.b + y.b, x.c + y.c, x.d + y.d⟩
def A4.neg' (x : A4 q R) : A4 q R := ⟨-x.a, -x.b, -x.c, -x.d⟩
def A4.smul' (r : R) (x : A4 q R) : A4 q R := ⟨r * x.a, r * x.b, r * x.c, r * x.d⟩
def A4.mul' (x y : A4 q R) : A4 q R :=
  let z := A4.timesZ x
  let zz := A4.timesZ z
  let zzz := A4.timesZ zz
  A4.add' (A4.add' (A4.smul' y.a x) (A4.smul' y.b z))
          (A4.add' (A4.smul' y.c zz) (A4.smul' y.d zzz))

instance : Zero (A4 q R) := ⟨⟨0, 0, 0, 0⟩⟩
instance : One (A4 q R) := ⟨⟨1, 0, 0, 0⟩⟩
instance : Add (A4 q R) := ⟨A4.add'⟩
instance : Neg (A4 q R) := ⟨A4.neg'⟩
instance : Sub (A4 q R) := ⟨fun x y => A4.add' x (A4.neg' y)⟩
instance : Mul (A4 q R) := ⟨A4.mul'⟩

@[simp] lemma A4.zero_a : (0 : A4 q R).a = 0 := rfl
@[simp] lemma A4.zero_b : (0 : A4 q R).b = 0 := rfl
@[simp] lemma A4.zero_c : (0 : A4 q R).c = 0 := rfl
@[simp] lemma A4.zero_d : (0 : A4 q R).d = 0 := rfl
@[simp] lemma A4.one_a : (1 : A4 q R).a = 1 := rfl
@[simp] lemma A4.one_b : (1 : A4 q R).b = 0 := rfl
@[simp] lemma A4.one_c : (1 : A4 q R).c = 0 := rfl
@[simp] lemma A4.one_d : (1 : A4 q R).d = 0 := rfl
@[simp] lemma A4.add_a (x y : A4 q R) : (x + y).a = x.a + y.a := rfl
@[simp] lemma A4.add_b (x y : A4 q R) : (x + y).b = x.b + y.b := rfl
@[simp] lemma A4.add_c (x y : A4 q R) : (x + y).c = x.c + y.c := rfl
@[simp] lemma A4.add_d (x y : A4 q R) : (x + y).d = x.d + y.d := rfl
@[simp] lemma A4.neg_a (x : A4 q R) : (-x).a = -x.a := rfl
@[simp] lemma A4.neg_b (x : A4 q R) : (-x).b = -x.b := rfl
@[simp] lemma A4.neg_c (x : A4 q R) : (-x).c = -x.c := rfl
@[simp] lemma A4.neg_d (x : A4 q R) : (-x).d = -x.d := rfl
@[simp] lemma A4.mul_a (x y : A4 q R) : (x * y).a = (A4.mul' x y).a := rfl
@[simp] lemma A4.mul_b (x y : A4 q R) : (x * y).b = (A4.mul' x y).b := rfl
@[simp] lemma A4.mul_c (x y : A4 q R) : (x * y).c = (A4.mul' x y).c := rfl
@[simp] lemma A4.mul_d (x y : A4 q R) : (x * y).d = (A4.mul' x y).d := rfl

instance : CommRing (A4 q R) where
  add_assoc x y z := by apply A4.mk_eq <;> simp <;> ring
  zero_add x := by apply A4.mk_eq <;> simp
  add_zero x := by apply A4.mk_eq <;> simp
  add_comm x y := by apply A4.mk_eq <;> simp <;> ring
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel x := by apply A4.mk_eq <;> simp
  sub_eq_add_neg _ _ := rfl
  mul_assoc x y z := by apply A4.mk_eq <;> simp [A4.mul', A4.add', A4.smul', A4.timesZ] <;> ring
  one_mul x := by apply A4.mk_eq <;> simp [A4.mul', A4.add', A4.smul', A4.timesZ]
  mul_one x := by apply A4.mk_eq <;> simp [A4.mul', A4.add', A4.smul', A4.timesZ]
  left_distrib x y z := by apply A4.mk_eq <;> simp [A4.mul', A4.add', A4.smul', A4.timesZ] <;> ring
  right_distrib x y z := by apply A4.mk_eq <;> simp [A4.mul', A4.add', A4.smul', A4.timesZ] <;> ring
  zero_mul x := by apply A4.mk_eq <;> simp [A4.mul', A4.add', A4.smul', A4.timesZ]
  mul_zero x := by apply A4.mk_eq <;> simp [A4.mul', A4.add', A4.smul', A4.timesZ]
  mul_comm x y := by apply A4.mk_eq <;> simp [A4.mul', A4.add', A4.smul', A4.timesZ] <;> ring

def A4.map {S : Type*} [CommRing S] (f : R →+* S) : A4 q R →+* A4 q S where
  toFun x := ⟨f x.a, f x.b, f x.c, f x.d⟩
  map_one' := by apply A4.mk_eq <;> simp
  map_mul' x y := by
    apply A4.mk_eq <;> simp [A4.mul', A4.add', A4.smul', A4.timesZ]
  map_zero' := by apply A4.mk_eq <;> simp
  map_add' x y := by apply A4.mk_eq <;> simp

def A4.scalar (r : R) : A4 q R := ⟨r, 0, 0, 0⟩

lemma A4.scalar_mul (r : R) (x : A4 q R) : A4.scalar r * x = A4.smul' r x := by
  apply A4.mk_eq <;> simp [A4.mul', A4.add', A4.smul', A4.timesZ, A4.scalar] <;> ring

lemma A4.natCast_eq_scalar (n : ℕ) : (n : A4 q R) = A4.scalar (n : R) := by
  induction n with
  | zero => apply A4.mk_eq <;> simp [A4.scalar]
  | succ k ih =>
    rw [Nat.cast_succ, ih, Nat.cast_succ]
    apply A4.mk_eq <;> simp [A4.scalar]

end CommRingInst

/- ### Key `p`-adic binomial valuation lemma (for odd prime `p`) -/

lemma padic_binom_dvd {p : ℕ} (hp : p.Prime) (hodd : 2 < p)
    {e j d i : ℕ} (hd : 1 ≤ d) (hi : 2 ≤ i) :
    p ^ (j + 2 * d) ∣ Nat.choose (e * p ^ j) i * p ^ (i * d) := by
  have hv_le : i.factorization p ≤ (i - 2) * d := by
    have h1 : i.factorization p ≤ i - 2 := by
      have hp3 : 3 ≤ p := hodd
      have hpow : p ^ (i.factorization p) ≤ i :=
        Nat.le_of_dvd (by omega) (Nat.ordProj_dvd i p)
      have h3pow : 3 ^ (i.factorization p) ≤ p ^ (i.factorization p) :=
        Nat.pow_le_pow_left hp3 _
      rcases Nat.eq_zero_or_pos (i.factorization p) with h0 | hpos
      · omega
      · have hgrow : ∀ k : ℕ, 1 ≤ k → k + 2 ≤ 3 ^ k := by
          intro k hk
          induction k with
          | zero => omega
          | succ m ih =>
            rcases Nat.eq_zero_or_pos m with rfl | hm
            · norm_num
            · have := ih hm
              have : 3 ^ (m + 1) = 3 * 3 ^ m := by ring
              omega
        have := hgrow (i.factorization p) hpos
        omega
    have h2 : i - 2 ≤ (i - 2) * d := Nat.le_mul_of_pos_right _ (by omega)
    omega
  rcases Nat.eq_zero_or_pos (e * p ^ j) with h0 | hpos
  · have : Nat.choose 0 i = 0 := Nat.choose_eq_zero_of_lt (by omega)
    rw [h0, this, zero_mul]
    exact dvd_zero _
  · have hmul : i * Nat.choose (e * p ^ j) i = (e * p ^ j) * Nat.choose (e * p ^ j - 1) (i - 1) := by
      have h := Nat.add_one_mul_choose_eq (e * p ^ j - 1) (i - 1)
      rw [Nat.sub_add_cancel hpos, Nat.sub_add_cancel (by omega : 1 ≤ i)] at h
      linarith
    set v := i.factorization p
    have hpv_dvd : p ^ v ∣ i := Nat.ordProj_dvd i p
    rcases hpv_dvd with ⟨m, hm⟩
    have hm_cop : Nat.Coprime p m := by
      rw [hp.coprime_iff_not_dvd]
      intro hpm
      have h1 : p ^ (v + 1) ∣ i := by
        rcases hpm with ⟨k, rfl⟩
        exact ⟨k, by rw [hm, pow_succ]; ring⟩
      have h2 := (hp.pow_dvd_iff_le_factorization (by omega : i ≠ 0)).mp h1
      omega
    have hm_cop_pow : Nat.Coprime (p ^ (j + 2 * d)) m := hm_cop.pow_left _
    have hdvd_m : p ^ (j + 2 * d) ∣ m * (Nat.choose (e * p ^ j) i * p ^ (i * d)) := by
      have hstep : p ^ v * (m * (Nat.choose (e * p ^ j) i * p ^ (i * d))) =
          p ^ (j + i * d) * (e * Nat.choose (e * p ^ j - 1) (i - 1)) := by
        calc p ^ v * (m * (Nat.choose (e * p ^ j) i * p ^ (i * d)))
            = (p ^ v * m) * Nat.choose (e * p ^ j) i * p ^ (i * d) := by ring
          _ = (i * Nat.choose (e * p ^ j) i) * p ^ (i * d) := by rw [← hm]
          _ = ((e * p ^ j) * Nat.choose (e * p ^ j - 1) (i - 1)) * p ^ (i * d) := by rw [hmul]
          _ = p ^ (j + i * d) * (e * Nat.choose (e * p ^ j - 1) (i - 1)) := by rw [pow_add]; ring
      have hexp : v + (j + 2 * d) ≤ j + i * d := by
        have : 2 * d + (i - 2) * d = i * d := by
          rw [← add_mul, Nat.add_sub_of_le hi]
        omega
      have hpow_dvd : p ^ (v + (j + 2 * d)) ∣ p ^ (j + i * d) := Nat.pow_dvd_pow p hexp
      have htot : p ^ v * p ^ (j + 2 * d) ∣ p ^ v * (m * (Nat.choose (e * p ^ j) i * p ^ (i * d))) := by
        rw [← pow_add, hstep]
        exact dvd_mul_of_dvd_left hpow_dvd _
      exact (Nat.mul_dvd_mul_iff_left (pow_pos hp.pos v)).mp htot
    exact hm_cop_pow.dvd_of_dvd_mul_left hdvd_m

lemma binomial_lift_mod {q : Quartic} {p e d s : ℕ} (hp : p.Prime) (hodd : 2 < p)
    (hs : s ≤ 1) (hd : s + 1 ≤ d) (B : A4 q ℤ) :
    let j := d + s
    let M : ℤ := (p ^ (2 * j + 1) : ℕ)
    let lhs := (1 + A4.scalar ((p ^ d : ℕ) : ℤ) * B) ^ (e * p ^ j)
    let rhs := 1 + A4.scalar ((e * p ^ (j + d) : ℕ) : ℤ) * B
    M ∣ (lhs - rhs).a ∧ M ∣ (lhs - rhs).b ∧ M ∣ (lhs - rhs).c ∧ M ∣ (lhs - rhs).d := by
  intro j M lhs rhs
  have h1 : lhs - rhs = ∑ i ∈ Finset.Icc 2 (e * p ^ j),
      ((Nat.choose (e * p ^ j) i * p ^ (i * d) : ℕ) : A4 q ℤ) * B ^ i := by
    have hpow : (1 + A4.scalar ((p ^ d : ℕ) : ℤ) * B) ^ (e * p ^ j) =
        ∑ m ∈ Finset.range (e * p ^ j + 1),
          (A4.scalar ((p ^ d : ℕ) : ℤ) * B) ^ m * (1 : A4 q ℤ) ^ (e * p ^ j - m) *
            ((Nat.choose (e * p ^ j) m : ℕ) : A4 q ℤ) := by
      rw [add_comm (1 : A4 q ℤ), add_pow]
    dsimp only [lhs, rhs]
    rw [hpow]
    rcases Nat.eq_zero_or_pos (e * p ^ j) with h0 | hpos
    · have he0 : e = 0 := by
        have := mul_eq_zero.mp h0
        rcases this with h | h
        · exact h
        · exact absurd h (pow_ne_zero _ hp.ne_zero)
      subst he0
      simp only [zero_mul, Nat.reduceAdd, Finset.range_one, Finset.sum_singleton, tsub_self,
        pow_zero, mul_one, Nat.choose_self, Nat.cast_one, Nat.cast_zero, A4.scalar_mul,
        show Finset.Icc 2 0 = ∅ by decide, Finset.sum_empty]
      apply A4.mk_eq <;> simp [A4.smul', sub_eq_add_neg]
    · have hrange : Finset.range (e * p ^ j + 1) =
          insert 0 (insert 1 (Finset.Icc 2 (e * p ^ j))) := by
        ext k
        simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
        omega
      rw [hrange, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
      have ht0 : (A4.scalar ((p ^ d : ℕ) : ℤ) * B) ^ 0 * (1 : A4 q ℤ) ^ (e * p ^ j - 0) *
          ((Nat.choose (e * p ^ j) 0 : ℕ) : A4 q ℤ) = 1 := by simp
      have ht1 : (A4.scalar ((p ^ d : ℕ) : ℤ) * B) ^ 1 * (1 : A4 q ℤ) ^ (e * p ^ j - 1) *
          ((Nat.choose (e * p ^ j) 1 : ℕ) : A4 q ℤ) =
          A4.scalar ((e * p ^ (j + d) : ℕ) : ℤ) * B := by
        simp only [one_pow, mul_one, pow_one, Nat.choose_one_right, A4.natCast_eq_scalar,
          A4.scalar_mul]
        apply A4.mk_eq <;> simp [A4.mul', A4.add', A4.smul', A4.timesZ, A4.scalar, pow_add] <;> ring
      rw [ht0, ht1]
      have hsum : ∑ i ∈ Finset.Icc 2 (e * p ^ j),
          (A4.scalar ((p ^ d : ℕ) : ℤ) * B) ^ i * (1 : A4 q ℤ) ^ (e * p ^ j - i) *
            ((Nat.choose (e * p ^ j) i : ℕ) : A4 q ℤ) =
          ∑ i ∈ Finset.Icc 2 (e * p ^ j),
            ((Nat.choose (e * p ^ j) i * p ^ (i * d) : ℕ) : A4 q ℤ) * B ^ i := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [one_pow, mul_one, mul_pow]
        have hsc : (A4.scalar ((p ^ d : ℕ) : ℤ) : A4 q ℤ) ^ i = ((p ^ (i * d) : ℕ) : A4 q ℤ) := by
          rw [← A4.natCast_eq_scalar (p ^ d), ← Nat.cast_pow, ← pow_mul, mul_comm d i]
        rw [hsc, Nat.cast_mul]
        ring
      rw [hsum]
      abel
  have hexp : 2 * j + 1 ≤ j + 2 * d := by dsimp only [j]; omega
  have hterm : ∀ i ∈ Finset.Icc 2 (e * p ^ j),
      let T := ((Nat.choose (e * p ^ j) i * p ^ (i * d) : ℕ) : A4 q ℤ) * B ^ i
      M ∣ T.a ∧ M ∣ T.b ∧ M ∣ T.c ∧ M ∣ T.d := by
    intro i hi
    have hi2 : 2 ≤ i := (Finset.mem_Icc.mp hi).1
    have hdvd_nat : p ^ (2 * j + 1) ∣ Nat.choose (e * p ^ j) i * p ^ (i * d) :=
      dvd_trans (Nat.pow_dvd_pow p hexp) (padic_binom_dvd hp hodd (by omega) hi2)
    have hdvd_int : M ∣ ((Nat.choose (e * p ^ j) i * p ^ (i * d) : ℕ) : ℤ) := by
      dsimp only [M]; exact_mod_cast hdvd_nat
    dsimp only
    rw [A4.natCast_eq_scalar, A4.scalar_mul]
    dsimp only [A4.smul']
    exact ⟨dvd_mul_of_dvd_left hdvd_int _, dvd_mul_of_dvd_left hdvd_int _,
           dvd_mul_of_dvd_left hdvd_int _, dvd_mul_of_dvd_left hdvd_int _⟩
  rw [h1]
  have hsum_dvd : ∀ (S : Finset ℕ) (f : ℕ → A4 q ℤ),
      (∀ i ∈ S, M ∣ (f i).a ∧ M ∣ (f i).b ∧ M ∣ (f i).c ∧ M ∣ (f i).d) →
      M ∣ (∑ i ∈ S, f i).a ∧ M ∣ (∑ i ∈ S, f i).b ∧ M ∣ (∑ i ∈ S, f i).c ∧ M ∣ (∑ i ∈ S, f i).d := by
    intro S f hf
    classical
    induction S using Finset.induction with
    | empty => simp
    | @insert a S ha ih =>
      rw [Finset.sum_insert ha]
      have h1 := hf a (Finset.mem_insert_self a S)
      have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      exact ⟨dvd_add h1.1 h2.1, dvd_add h1.2.1 h2.2.1,
             dvd_add h1.2.2.1 h2.2.2.1, dvd_add h1.2.2.2 h2.2.2.2⟩
  exact hsum_dvd _ _ hterm

lemma cross_annihilate {p j : ℕ} (hp : p.Prime) (hodd : 2 < p) (hj : 1 ≤ j)
    (a b c : ℤ) (hgcd : Int.gcd a (Int.gcd b c) = 1)
    (u₁ u₂ u₃ v₁ v₂ v₃ w₁ w₂ w₃ : ZMod (p ^ j))
    (hrel1 : (2 : ZMod (p ^ j)) * ((a : ZMod (p ^ j)) * u₁ + (b : ZMod (p ^ j)) * v₁ + (c : ZMod (p ^ j)) * w₁) = 0)
    (hrel2 : (2 : ZMod (p ^ j)) * ((a : ZMod (p ^ j)) * u₂ + (b : ZMod (p ^ j)) * v₂ + (c : ZMod (p ^ j)) * w₂) = 0)
    (hrel3 : (2 : ZMod (p ^ j)) * ((a : ZMod (p ^ j)) * u₃ + (b : ZMod (p ^ j)) * v₃ + (c : ZMod (p ^ j)) * w₃) = 0)
    (hL_ne : ¬ ((ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p) (u₂ * v₃ - u₃ * v₂) = 0) ∧
                (ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p) (u₃ * v₁ - u₁ * v₃) = 0) ∧
                (ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p) (u₁ * v₂ - u₂ * v₁) = 0))) :
    (u₂ * v₃ - u₃ * v₂) * w₁ + (u₃ * v₁ - u₁ * v₃) * w₂ + (u₁ * v₂ - u₂ * v₁) * w₃ = 0 := by
  have h2u : IsUnit (2 : ZMod (p ^ j)) := by
    have hcop : Nat.Coprime 2 (p ^ j) :=
      ((hp.coprime_iff_not_dvd.mpr (by intro h; have := Nat.le_of_dvd (by decide) h; omega)).symm).pow_right j
    exact (ZMod.isUnit_iff_coprime 2 (p ^ j)).mpr hcop
  have hr1 : (a : ZMod (p ^ j)) * u₁ + (b : ZMod (p ^ j)) * v₁ + (c : ZMod (p ^ j)) * w₁ = 0 :=
    h2u.mul_right_eq_zero.mp hrel1
  have hr2 : (a : ZMod (p ^ j)) * u₂ + (b : ZMod (p ^ j)) * v₂ + (c : ZMod (p ^ j)) * w₂ = 0 :=
    h2u.mul_right_eq_zero.mp hrel2
  have hr3 : (a : ZMod (p ^ j)) * u₃ + (b : ZMod (p ^ j)) * v₃ + (c : ZMod (p ^ j)) * w₃ = 0 :=
    h2u.mul_right_eq_zero.mp hrel3
  have hcdot : (c : ZMod (p ^ j)) * ((u₂ * v₃ - u₃ * v₂) * w₁ + (u₃ * v₁ - u₁ * v₃) * w₂ +
      (u₁ * v₂ - u₂ * v₁) * w₃) = 0 := by
    linear_combination (u₂ * v₃ - u₃ * v₂) * hr1 + (u₃ * v₁ - u₁ * v₃) * hr2 + (u₁ * v₂ - u₂ * v₁) * hr3
  have hpc : ¬ ((p : ℤ) ∣ c) := by
    intro hpc
    set f := ZMod.castHom (dvd_pow_self p (by omega : j ≠ 0)) (ZMod p)
    have hfc : f (c : ZMod (p ^ j)) = 0 := by
      rw [map_intCast]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd c p).mpr hpc
    have hf1 : (a : ZMod p) * f u₁ + (b : ZMod p) * f v₁ = 0 := by
      have := congrArg f hr1
      simp only [map_add, map_mul, map_intCast, map_zero, hfc, zero_mul, add_zero] at this
      exact this
    have hf2 : (a : ZMod p) * f u₂ + (b : ZMod p) * f v₂ = 0 := by
      have := congrArg f hr2
      simp only [map_add, map_mul, map_intCast, map_zero, hfc, zero_mul, add_zero] at this
      exact this
    have hf3 : (a : ZMod p) * f u₃ + (b : ZMod p) * f v₃ = 0 := by
      have := congrArg f hr3
      simp only [map_add, map_mul, map_intCast, map_zero, hfc, zero_mul, add_zero] at this
      exact this
    have : Fact p.Prime := ⟨hp⟩
    have hpa : (p : ℤ) ∣ a := by
      by_contra hpa
      have ha_ne : (a : ZMod p) ≠ 0 := by
        intro h0; exact hpa ((ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp h0)
      apply hL_ne
      refine ⟨?_, ?_, ?_⟩
      · have hmul : (a : ZMod p) * f (u₂ * v₃ - u₃ * v₂) = 0 := by
          simp only [map_sub, map_mul]
          linear_combination f v₃ * hf2 - f v₂ * hf3
        exact (mul_eq_zero.mp hmul).resolve_left ha_ne
      · have hmul : (a : ZMod p) * f (u₃ * v₁ - u₁ * v₃) = 0 := by
          simp only [map_sub, map_mul]
          linear_combination f v₁ * hf3 - f v₃ * hf1
        exact (mul_eq_zero.mp hmul).resolve_left ha_ne
      · have hmul : (a : ZMod p) * f (u₁ * v₂ - u₂ * v₁) = 0 := by
          simp only [map_sub, map_mul]
          linear_combination f v₂ * hf1 - f v₁ * hf2
        exact (mul_eq_zero.mp hmul).resolve_left ha_ne
    have hpb : (p : ℤ) ∣ b := by
      by_contra hpb
      have hb_ne : (b : ZMod p) ≠ 0 := by
        intro h0; exact hpb ((ZMod.intCast_zmod_eq_zero_iff_dvd b p).mp h0)
      apply hL_ne
      refine ⟨?_, ?_, ?_⟩
      · have hmul : (b : ZMod p) * f (u₂ * v₃ - u₃ * v₂) = 0 := by
          simp only [map_sub, map_mul]
          linear_combination f u₂ * hf3 - f u₃ * hf2
        exact (mul_eq_zero.mp hmul).resolve_left hb_ne
      · have hmul : (b : ZMod p) * f (u₃ * v₁ - u₁ * v₃) = 0 := by
          simp only [map_sub, map_mul]
          linear_combination f u₃ * hf1 - f u₁ * hf3
        exact (mul_eq_zero.mp hmul).resolve_left hb_ne
      · have hmul : (b : ZMod p) * f (u₁ * v₂ - u₂ * v₁) = 0 := by
          simp only [map_sub, map_mul]
          linear_combination f u₁ * hf2 - f u₂ * hf1
        exact (mul_eq_zero.mp hmul).resolve_left hb_ne
    have h1 : p ∣ Int.gcd b c := Nat.dvd_gcd (Int.natCast_dvd.mp hpb) (Int.natCast_dvd.mp hpc)
    have h2 : p ∣ Int.gcd a (Int.gcd b c) := Nat.dvd_gcd (Int.natCast_dvd.mp hpa) h1
    rw [hgcd] at h2
    exact hp.not_dvd_one h2
  have hcu : IsUnit (c : ZMod (p ^ j)) := by
    have hcop : Nat.Coprime c.natAbs (p ^ j) := by
      have : ¬ (p ∣ c.natAbs) := fun h => hpc (Int.natCast_dvd.mpr h)
      exact ((hp.coprime_iff_not_dvd.mpr this).symm).pow_right j
    have hu : IsUnit (c.natAbs : ZMod (p ^ j)) := (ZMod.isUnit_iff_coprime _ _).mpr hcop
    rcases Int.natAbs_eq c with h | h
    · have hc : (c : ZMod (p ^ j)) = (c.natAbs : ZMod (p ^ j)) := by
        conv_lhs => rw [h]
        simp
      rw [hc]; exact hu
    · have hc : (c : ZMod (p ^ j)) = -(c.natAbs : ZMod (p ^ j)) := by
        have h' : c = -(c.natAbs : ℤ) := by omega
        conv_lhs => rw [h']
        simp
      rw [hc]; exact hu.neg
  exact hcu.mul_right_eq_zero.mp hcdot



section SubSimp
variable {q : Quartic} {R : Type*} [CommRing R]
@[simp] lemma A4.sub_a (x y : A4 q R) : (x - y).a = x.a - y.a := by
  change x.a + -y.a = x.a - y.a; ring
@[simp] lemma A4.sub_b (x y : A4 q R) : (x - y).b = x.b - y.b := by
  change x.b + -y.b = x.b - y.b; ring
@[simp] lemma A4.sub_c (x y : A4 q R) : (x - y).c = x.c - y.c := by
  change x.c + -y.c = x.c - y.c; ring
@[simp] lemma A4.sub_d (x y : A4 q R) : (x - y).d = x.d - y.d := by
  change x.d + -y.d = x.d - y.d; ring
end SubSimp


/-- Abstract unit-rank `≤ 2` lemma:
Given a commutative group `G` (the units of our quartic ring), an injective homomorphism `φ₁ : G →* ℝˣ`
(or `G →* ℝ`), a homomorphism `φ₂ : G →* ℝ`, and a finite set `S : Finset G` containing every
`h ∈ G` with `|log |φ₁ h|| ≤ 1` and `|log |φ₂ h|| ≤ 1`, any three elements `U, V, W ∈ G` satisfy
a primitive squared relation `U^(2a) * V^(2b) * W^(2c) = 1` with `gcd(a, gcd(b, c)) = 1`! -/
lemma unit_rank_le_two {G : Type*} [CommGroup G] [DecidableEq G]
    (φ₁ φ₂ : G →* ℝ)
    (hφ₁_inj : Function.Injective φ₁)
    (hφ₁_ne : ∀ g : G, φ₁ g ≠ 0)
    (hφ₂_ne : ∀ g : G, φ₂ g ≠ 0)
    (S : Finset G)
    (hS : ∀ h : G, |Real.log (|φ₁ h|)| ≤ 1 → |Real.log (|φ₂ h|)| ≤ 1 → h ∈ S)
    (U V W : G) :
    ∃ a b c : ℤ, Int.gcd a (Int.gcd b c) = 1 ∧ U ^ (2 * a) * V ^ (2 * b) * W ^ (2 * c) = 1 := by
  -- Step 1: find a nontrivial relation U^a₀ * V^b₀ * W^c₀ = 1 with (a₀, b₀, c₀) ≠ (0, 0, 0)
  have hex_rel : ∃ a₀ b₀ c₀ : ℤ, (a₀ ≠ 0 ∨ b₀ ≠ 0 ∨ c₀ ≠ 0) ∧
      U ^ a₀ * V ^ b₀ * W ^ c₀ = 1 := by
    let l₁ (g : G) : ℝ := Real.log |φ₁ g|
    let l₂ (g : G) : ℝ := Real.log |φ₂ g|
    have hl₁_mul : ∀ x y : G, l₁ (x * y) = l₁ x + l₁ y := by
      intro x y
      dsimp only [l₁]
      rw [map_mul, abs_mul, Real.log_mul (abs_ne_zero.mpr (hφ₁_ne x)) (abs_ne_zero.mpr (hφ₁_ne y))]
    have hl₂_mul : ∀ x y : G, l₂ (x * y) = l₂ x + l₂ y := by
      intro x y
      dsimp only [l₂]
      rw [map_mul, abs_mul, Real.log_mul (abs_ne_zero.mpr (hφ₂_ne x)) (abs_ne_zero.mpr (hφ₂_ne y))]
    have hl₁_inv : ∀ x : G, l₁ x⁻¹ = -l₁ x := by
      intro x
      have h1 : l₁ (x * x⁻¹) = l₁ 1 := by rw [mul_inv_cancel]
      rw [hl₁_mul] at h1
      have h0 : l₁ 1 = 0 := by simp [l₁]
      linarith
    have hl₂_inv : ∀ x : G, l₂ x⁻¹ = -l₂ x := by
      intro x
      have h1 : l₂ (x * x⁻¹) = l₂ 1 := by rw [mul_inv_cancel]
      rw [hl₂_mul] at h1
      have h0 : l₂ 1 = 0 := by simp [l₂]
      linarith
    have hl₁_pow : ∀ (x : G) (n : ℕ), l₁ (x ^ n) = (n : ℝ) * l₁ x := by
      intro x n
      induction n with
      | zero => simp [l₁]
      | succ k ih => rw [pow_succ, hl₁_mul, ih, Nat.cast_succ]; ring
    have hl₂_pow : ∀ (x : G) (n : ℕ), l₂ (x ^ n) = (n : ℝ) * l₂ x := by
      intro x n
      induction n with
      | zero => simp [l₂]
      | succ k ih => rw [pow_succ, hl₂_mul, ih, Nat.cast_succ]; ring
    set M : ℕ := Nat.ceil (|l₁ U| + |l₁ V| + |l₁ W| + |l₂ U| + |l₂ V| + |l₂ W|) + 1
    set F : ℕ := S.card + 1
    set N : ℕ := (2 * M + 4) ^ 2 * F + 2
    -- Map (i, j, k) : Fin (N+1) × Fin (N+1) × Fin (N+1) to its unit square (⌊l₁ g⌋, ⌊l₂ g⌋)
    let gOf (t : Fin (N + 1) × Fin (N + 1) × Fin (N + 1)) : G :=
      U ^ t.1.val * V ^ t.2.1.val * W ^ t.2.2.val
    let sqOf (t : Fin (N + 1) × Fin (N + 1) × Fin (N + 1)) : ℤ × ℤ :=
      (⌊l₁ (gOf t)⌋, ⌊l₂ (gOf t)⌋)
    let B : ℤ := (M * N + 1 : ℕ)
    let squares : Finset (ℤ × ℤ) := Finset.Icc (-B) B ×ˢ Finset.Icc (-B) B
    have hsq_mem : ∀ t, sqOf t ∈ squares := by
      intro ⟨i, j, k⟩
      simp only [squares, Finset.mem_product, Finset.mem_Icc, sqOf]
      have hM : |l₁ U| + |l₁ V| + |l₁ W| + |l₂ U| + |l₂ V| + |l₂ W| ≤ (M : ℝ) := by
        have := Nat.le_ceil (|l₁ U| + |l₁ V| + |l₁ W| + |l₂ U| + |l₂ V| + |l₂ W|)
        push_cast [M]; linarith
      have hi : (i.val : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.le_of_lt_succ i.isLt
      have hj : (j.val : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.le_of_lt_succ j.isLt
      have hk : (k.val : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.le_of_lt_succ k.isLt
      have h1 : |l₁ (gOf (i, j, k))| ≤ (M : ℝ) * (N : ℝ) := by
        dsimp only [gOf]
        rw [hl₁_mul, hl₁_mul, hl₁_pow, hl₁_pow, hl₁_pow]
        have htri1 := abs_add_le ((i.val : ℝ) * l₁ U + (j.val : ℝ) * l₁ V) ((k.val : ℝ) * l₁ W)
        have htri2 := abs_add_le ((i.val : ℝ) * l₁ U) ((j.val : ℝ) * l₁ V)
        simp only [abs_mul, Nat.abs_cast] at htri1 htri2
        nlinarith [abs_nonneg (l₁ U), abs_nonneg (l₁ V), abs_nonneg (l₁ W),
          abs_nonneg (l₂ U), abs_nonneg (l₂ V), abs_nonneg (l₂ W)]
      have h2 : |l₂ (gOf (i, j, k))| ≤ (M : ℝ) * (N : ℝ) := by
        dsimp only [gOf]
        rw [hl₂_mul, hl₂_mul, hl₂_pow, hl₂_pow, hl₂_pow]
        have htri1 := abs_add_le ((i.val : ℝ) * l₂ U + (j.val : ℝ) * l₂ V) ((k.val : ℝ) * l₂ W)
        have htri2 := abs_add_le ((i.val : ℝ) * l₂ U) ((j.val : ℝ) * l₂ V)
        simp only [abs_mul, Nat.abs_cast] at htri1 htri2
        nlinarith [abs_nonneg (l₁ U), abs_nonneg (l₁ V), abs_nonneg (l₁ W),
          abs_nonneg (l₂ U), abs_nonneg (l₂ V), abs_nonneg (l₂ W)]
      have h1' := abs_le.mp h1
      have h2' := abs_le.mp h2
      have hB : (B : ℝ) = (M : ℝ) * (N : ℝ) + 1 := by dsimp only [B]; push_cast; ring
      have hnegB : ((-B : ℤ) : ℝ) = -((M : ℝ) * (N : ℝ) + 1) := by push_cast [hB]; ring
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · exact Int.le_floor.mpr (by linarith)
      · exact_mod_cast ((Int.floor_le (l₁ (gOf (i, j, k)))).trans (by linarith : l₁ (gOf (i, j, k)) ≤ (B : ℝ)))
      · exact Int.le_floor.mpr (by linarith)
      · exact_mod_cast ((Int.floor_le (l₂ (gOf (i, j, k)))).trans (by linarith : l₂ (gOf (i, j, k)) ≤ (B : ℝ)))
    -- Cardinality bound: (N+1)^3 > squares.card * S.card!
    -- Therefore some fiber of sqOf has > S.card elements!
    have hcard_sq : squares.card ≤ (2 * M * N + 3) ^ 2 := by
      have hIcc : (Finset.Icc (-B) B).card = 2 * (M * N + 1) + 1 := by
        rw [Int.card_Icc]
        dsimp only [B]; omega
      rw [Finset.card_product, hIcc]
      nlinarith
    have hcard_lt : squares.card * S.card < Fintype.card (Fin (N + 1) × Fin (N + 1) × Fin (N + 1)) := by
      simp only [Fintype.card_prod, Fintype.card_fin]
      have h2M : 2 * M * N + 3 ≤ (2 * M + 4) * N := by
        have hN2 : 2 ≤ N := by dsimp only [N]; omega
        nlinarith
      have hsq2 : squares.card ≤ (2 * M + 4) ^ 2 * N ^ 2 := by
        have : (2 * M * N + 3) ^ 2 ≤ ((2 * M + 4) * N) ^ 2 := Nat.pow_le_pow_left h2M 2
        calc squares.card ≤ (2 * M * N + 3) ^ 2 := hcard_sq
          _ ≤ ((2 * M + 4) * N) ^ 2 := this
          _ = (2 * M + 4) ^ 2 * N ^ 2 := by ring
      have hSF : S.card < F := Nat.lt_succ_self _
      have hNge : (2 * M + 4) ^ 2 * F ≤ N := by dsimp only [N]; omega
      calc squares.card * S.card
          ≤ ((2 * M + 4) ^ 2 * N ^ 2) * S.card := Nat.mul_le_mul_right _ hsq2
        _ ≤ ((2 * M + 4) ^ 2 * F) * N ^ 2 := by nlinarith
        _ ≤ N * N ^ 2 := Nat.mul_le_mul_right _ hNge
        _ < (N + 1) * ((N + 1) * (N + 1)) := by nlinarith
    -- By pigeonhole over fibers, some square q ∈ squares has > S.card triples in its fiber
    have hex_fiber : ∃ q ∈ squares, S.card < (Finset.univ.filter (fun t => sqOf t = q)).card := by
      by_contra hall
      push Not at hall
      have hsum : Fintype.card (Fin (N + 1) × Fin (N + 1) × Fin (N + 1)) =
          ∑ q ∈ squares, (Finset.univ.filter (fun t => sqOf t = q)).card := by
        rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (fun t _ => hsq_mem t)]
      have hle : ∑ q ∈ squares, (Finset.univ.filter (fun t => sqOf t = q)).card ≤
          squares.card * S.card := by
        calc ∑ q ∈ squares, (Finset.univ.filter (fun t => sqOf t = q)).card
            ≤ ∑ _q ∈ squares, S.card := Finset.sum_le_sum hall
          _ = squares.card * S.card := by simp
      omega
    obtain ⟨q, _, hfib_gt⟩ := hex_fiber
    set fib := Finset.univ.filter (fun t => sqOf t = q)
    have hfib_ne : fib.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨t₀, ht₀⟩ := hfib_ne
    -- Map t ∈ fib to gOf t * (gOf t₀)⁻¹ ∈ S
    have hmaps : ∀ t ∈ fib, gOf t * (gOf t₀)⁻¹ ∈ S := by
      intro t ht
      have hq1 : sqOf t = q := (Finset.mem_filter.mp ht).2
      have hq0 : sqOf t₀ = q := (Finset.mem_filter.mp ht₀).2
      have hfl1 : ⌊l₁ (gOf t)⌋ = ⌊l₁ (gOf t₀)⌋ := congrArg Prod.fst (hq1.trans hq0.symm)
      have hfl2 : ⌊l₂ (gOf t)⌋ = ⌊l₂ (gOf t₀)⌋ := congrArg Prod.snd (hq1.trans hq0.symm)
      apply hS
      · change |l₁ (gOf t * (gOf t₀)⁻¹)| ≤ 1
        rw [hl₁_mul, hl₁_inv, abs_le]
        have a1 := Int.floor_le (l₁ (gOf t))
        have a2 := Int.lt_floor_add_one (l₁ (gOf t))
        have b1 := Int.floor_le (l₁ (gOf t₀))
        have b2 := Int.lt_floor_add_one (l₁ (gOf t₀))
        rw [hfl1] at a1 a2
        constructor <;> linarith
      · change |l₂ (gOf t * (gOf t₀)⁻¹)| ≤ 1
        rw [hl₂_mul, hl₂_inv, abs_le]
        have a1 := Int.floor_le (l₂ (gOf t))
        have a2 := Int.lt_floor_add_one (l₂ (gOf t))
        have b1 := Int.floor_le (l₂ (gOf t₀))
        have b2 := Int.lt_floor_add_one (l₂ (gOf t₀))
        rw [hfl2] at a1 a2
        constructor <;> linarith
    obtain ⟨t₁, ht₁, t₂, ht₂, hne, heq⟩ :=
      Finset.exists_ne_map_eq_of_card_lt_of_maps_to hfib_gt hmaps
    have hg_eq : gOf t₁ = gOf t₂ := mul_right_cancel heq
    refine ⟨(t₁.1.val : ℤ) - (t₂.1.val : ℤ), (t₁.2.1.val : ℤ) - (t₂.2.1.val : ℤ),
            (t₁.2.2.val : ℤ) - (t₂.2.2.val : ℤ), ?_, ?_⟩
    · by_contra hall0
      push Not at hall0
      apply hne
      rcases t₁ with ⟨i₁, j₁, k₁⟩
      rcases t₂ with ⟨i₂, j₂, k₂⟩
      simp only at hall0
      have hi : i₁ = i₂ := Fin.ext (by omega)
      have hj : j₁ = j₂ := Fin.ext (by omega)
      have hk : k₁ = k₂ := Fin.ext (by omega)
      rw [hi, hj, hk]
    · rw [zpow_sub, zpow_sub, zpow_sub, zpow_natCast, zpow_natCast, zpow_natCast,
          zpow_natCast, zpow_natCast, zpow_natCast]
      have : (U ^ t₁.1.val * (U ^ t₂.1.val)⁻¹) * (V ^ t₁.2.1.val * (V ^ t₂.2.1.val)⁻¹) *
          (W ^ t₁.2.2.val * (W ^ t₂.2.2.val)⁻¹) = gOf t₁ * (gOf t₂)⁻¹ := by
        dsimp only [gOf]
        simp only [mul_inv_rev, mul_assoc, mul_left_comm, mul_comm]
      rw [this, hg_eq, mul_inv_cancel]
  -- Step 2: divide (a₀, b₀, c₀) by d = gcd(a₀, gcd(b₀, c₀)) and use φ₁ injective!
  obtain ⟨a₀, b₀, c₀, hne, hrel⟩ := hex_rel
  set d : ℕ := Int.gcd a₀ (Int.gcd b₀ c₀)
  have hd_pos : 0 < d := by
    by_contra hd0
    have hd0' : d = 0 := by omega
    have ⟨ha0, hbc0⟩ := Int.gcd_eq_zero_iff.mp hd0'
    have hbc0' : Int.gcd b₀ c₀ = 0 := by exact_mod_cast hbc0
    have ⟨hb0, hc0⟩ := Int.gcd_eq_zero_iff.mp hbc0'
    rcases hne with h | h | h
    · exact h ha0
    · exact h hb0
    · exact h hc0
  have hda : (d : ℤ) ∣ a₀ := Int.gcd_dvd_left a₀ (Int.gcd b₀ c₀)
  have hdbc : d ∣ Int.gcd b₀ c₀ := by
    have : (d : ℤ) ∣ (Int.gcd b₀ c₀ : ℤ) := Int.gcd_dvd_right a₀ (Int.gcd b₀ c₀)
    exact_mod_cast this
  have hdb : (d : ℤ) ∣ b₀ := dvd_trans (Int.natCast_dvd_natCast.mpr hdbc) (Int.gcd_dvd_left b₀ c₀)
  have hdc : (d : ℤ) ∣ c₀ := dvd_trans (Int.natCast_dvd_natCast.mpr hdbc) (Int.gcd_dvd_right b₀ c₀)
  rcases hda with ⟨a, ha⟩
  rcases hdb with ⟨b, hb⟩
  rcases hdc with ⟨c, hc⟩
  have hgcd1 : Int.gcd a (Int.gcd b c) = 1 := by
    set g := Int.gcd a (Int.gcd b c)
    have hga : (g : ℤ) ∣ a := Int.gcd_dvd_left a (Int.gcd b c)
    have hgbc : g ∣ Int.gcd b c := by
      have : (g : ℤ) ∣ (Int.gcd b c : ℤ) := Int.gcd_dvd_right a (Int.gcd b c)
      exact_mod_cast this
    have hgb : (g : ℤ) ∣ b := dvd_trans (Int.natCast_dvd_natCast.mpr hgbc) (Int.gcd_dvd_left b c)
    have hgc : (g : ℤ) ∣ c := dvd_trans (Int.natCast_dvd_natCast.mpr hgbc) (Int.gcd_dvd_right b c)
    have hdga : ((d * g : ℕ) : ℤ) ∣ a₀ := by
      rw [ha, Nat.cast_mul]; exact mul_dvd_mul_left (d : ℤ) hga
    have hdgb : ((d * g : ℕ) : ℤ) ∣ b₀ := by
      rw [hb, Nat.cast_mul]; exact mul_dvd_mul_left (d : ℤ) hgb
    have hdgc : ((d * g : ℕ) : ℤ) ∣ c₀ := by
      rw [hc, Nat.cast_mul]; exact mul_dvd_mul_left (d : ℤ) hgc
    have hdg_bc : d * g ∣ Int.gcd b₀ c₀ :=
      Nat.dvd_gcd (Int.natCast_dvd.mp hdgb) (Int.natCast_dvd.mp hdgc)
    have hdg_d : d * g ∣ d :=
      Nat.dvd_gcd (Int.natCast_dvd.mp hdga) hdg_bc
    have hle : d * g ≤ d := Nat.le_of_dvd hd_pos hdg_d
    have hg_pos : 0 < g := by
      by_contra hg0
      have hg0' : g = 0 := by omega
      have ⟨ha', hbc'⟩ := Int.gcd_eq_zero_iff.mp hg0'
      have hbc'' : Int.gcd b c = 0 := by exact_mod_cast hbc'
      have ⟨hb', hc'⟩ := Int.gcd_eq_zero_iff.mp hbc''
      rw [ha', mul_zero] at ha; rw [hb', mul_zero] at hb; rw [hc', mul_zero] at hc
      rcases hne with h | h | h
      · exact h ha
      · exact h hb
      · exact h hc
    nlinarith
  refine ⟨a, b, c, hgcd1, ?_⟩
  set Xu : G := U ^ a * V ^ b * W ^ c
  have hXud : Xu ^ d = 1 := by
    dsimp only [Xu]
    rw [mul_pow, mul_pow, ← zpow_natCast, ← zpow_natCast, ← zpow_natCast,
        ← zpow_mul, ← zpow_mul, ← zpow_mul]
    rw [mul_comm a d, ← ha, mul_comm b d, ← hb, mul_comm c d, ← hc]
    exact hrel
  have hφXud : (φ₁ Xu) ^ d = 1 := by
    rw [← map_pow, hXud, map_one]
  have hφXu2 : (φ₁ Xu) ^ 2 = 1 := by
    have habs : |φ₁ Xu| ^ d = 1 := by rw [← abs_pow, hφXud, abs_one]
    have habs1 : |φ₁ Xu| = 1 := by
      by_contra hne1
      rcases lt_or_gt_of_ne hne1 with hlt | hgt
      · have : |φ₁ Xu| ^ d < 1 ^ d := pow_lt_pow_left₀ hlt (abs_nonneg _) (by omega)
        simp at this; linarith
      · have : 1 ^ d < |φ₁ Xu| ^ d := pow_lt_pow_left₀ hgt (by norm_num) (by omega)
        simp at this; linarith
    rw [← sq_abs, habs1]; norm_num
  have hXu2 : Xu ^ 2 = 1 := by
    apply hφ₁_inj
    rw [map_pow, hφXu2, map_one]
  have hpow2 : Xu ^ 2 = U ^ (2 * a) * V ^ (2 * b) * W ^ (2 * c) := by
    dsimp only [Xu]
    rw [mul_pow, mul_pow, ← zpow_natCast, ← zpow_natCast, ← zpow_natCast,
        ← zpow_mul, ← zpow_mul, ← zpow_mul]
    have h2 : ((2 : ℕ) : ℤ) = 2 := rfl
    rw [h2, mul_comm a 2, mul_comm b 2, mul_comm c 2]
  rw [← hpow2, hXu2]



section RingOps45
variable {q : Quartic} {R : Type*} [CommRing R]
def A4.vec (x : A4 q R) : Fin 4 → R := ![x.a, x.b, x.c, x.d]

/-- 4×4 multiplication matrix of `x : A4 q R` in the basis `(1, z, z^2, z^3)`. -/
def A4.mulMat (x : A4 q R) : Matrix (Fin 4) (Fin 4) R :=
  let z := A4.timesZ x
  let zz := A4.timesZ z
  let zzz := A4.timesZ zz
  Matrix.of fun i j =>
    match j with
    | 0 => x.vec i
    | 1 => z.vec i
    | 2 => zz.vec i
    | 3 => zzz.vec i

def A4.norm (x : A4 q R) : R := x.mulMat.det

lemma A4.mulMat_mulVec (x y : A4 q R) : x.mulMat.mulVec y.vec = (x * y).vec := by
  ext i
  fin_cases i <;>
    simp [A4.mulMat, A4.vec, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
          A4.mul', A4.add', A4.smul', A4.timesZ] <;> ring

lemma A4.mulMat_mul (x y : A4 q R) : (x * y).mulMat = x.mulMat * y.mulMat := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [A4.mulMat, A4.vec, Matrix.mul_apply, Fin.sum_univ_four,
          A4.mul', A4.add', A4.smul', A4.timesZ] <;> ring

lemma A4.norm_mul (x y : A4 q R) : (x * y).norm = x.norm * y.norm := by
  rw [A4.norm, A4.mulMat_mul, Matrix.det_mul, ← A4.norm, ← A4.norm]

/-- Ring homomorphism `A4 q R →+* S` given a root `r : S` of `r^4 + q₂ r^2 + q₁ r + q₀ = 0`. -/
def A4.embed {S : Type*} [CommRing S] (f : R →+* S) (r : S)
    (hr : r ^ 4 + (q.q₂ : S) * r ^ 2 + (q.q₁ : S) * r + (q.q₀ : S) = 0) : A4 q R →+* S where
  toFun x := f x.a + f x.b * r + f x.c * r ^ 2 + f x.d * r ^ 3
  map_one' := by simp
  map_zero' := by simp
  map_add' x y := by simp [map_add]; ring
  map_mul' x y := by
    simp only [A4.mul_a, A4.mul_b, A4.mul_c, A4.mul_d, A4.mul', A4.add', A4.smul', A4.timesZ,
      map_add, map_mul, map_sub, map_neg, map_intCast]
    linear_combination
      -(f x.b * f y.d + f x.c * f y.c + f x.d * f y.b +
        (f x.c * f y.d + f x.d * f y.c) * r +
        f x.d * f y.d * (r ^ 2 - (q.q₂ : S))) * hr

/-- Vandermonde matrix for 4 complex roots `(r₀, r₁, r₂, r₃)` has `V * mulMat x = diag(φ_i x) * V`,
so if the 4 roots are distinct, `norm x = ∏ φ_i x`! -/
lemma A4.norm_eq_prod_roots {q : Quartic} (r : Fin 4 → ℂ)
    (hroot : ∀ i, r i ^ 4 + (q.q₂ : ℂ) * r i ^ 2 + (q.q₁ : ℂ) * r i + (q.q₀ : ℂ) = 0)
    (hinj : Function.Injective r) (x : A4 q ℚ) :
    ((x.norm : ℚ) : ℂ) = ∏ i : Fin 4, A4.embed (Rat.castHom ℂ) (r i) (hroot i) x := by
  let V : Matrix (Fin 4) (Fin 4) ℂ := Matrix.vandermonde r
  let D : Matrix (Fin 4) (Fin 4) ℂ := Matrix.diagonal fun i => A4.embed (Rat.castHom ℂ) (r i) (hroot i) x
  let M : Matrix (Fin 4) (Fin 4) ℂ := x.mulMat.map (Rat.castHom ℂ)
  have hVM : V * M = D * V := by
    ext i j
    rw [Matrix.diagonal_mul]
    have hr := hroot i
    fin_cases j
    · simp [V, M, A4.mulMat, A4.vec, A4.embed, A4.timesZ, Matrix.mul_apply,
            Matrix.vandermonde_apply, Fin.sum_univ_four]; ring
    · simp [V, M, A4.mulMat, A4.vec, A4.embed, A4.timesZ, Matrix.mul_apply,
            Matrix.vandermonde_apply, Fin.sum_univ_four]
      linear_combination -(x.d : ℂ) * hr
    · simp [V, M, A4.mulMat, A4.vec, A4.embed, A4.timesZ, Matrix.mul_apply,
            Matrix.vandermonde_apply, Fin.sum_univ_four]
      linear_combination -((x.c : ℂ) + (x.d : ℂ) * r i) * hr
    · simp [V, M, A4.mulMat, A4.vec, A4.embed, A4.timesZ, Matrix.mul_apply,
            Matrix.vandermonde_apply, Fin.sum_univ_four]
      linear_combination -((x.b : ℂ) + (x.c : ℂ) * r i + (x.d : ℂ) * (r i ^ 2 - (q.q₂ : ℂ))) * hr
  have hdetV_ne : V.det ≠ 0 := by
    rw [show V = Matrix.vandermonde r from rfl, Matrix.det_vandermonde]
    exact Finset.prod_ne_zero_iff.mpr fun i _ =>
      Finset.prod_ne_zero_iff.mpr fun j hj =>
        sub_ne_zero.mpr (fun h => ne_of_gt (Finset.mem_Ioi.mp hj) (hinj h))
  have hdet : V.det * M.det = D.det * V.det := by
    rw [← Matrix.det_mul, ← Matrix.det_mul, hVM]
  have hM : M.det = ((x.norm : ℚ) : ℂ) := by
    dsimp only [M, A4.norm]
    exact (RingHom.map_det (Rat.castHom ℂ) x.mulMat).symm
  rw [hM, Matrix.det_diagonal] at hdet
  exact mul_right_cancel₀ hdetV_ne (by rw [mul_comm, hdet])

/-- Vandermonde finite box: in `(1/4)ℤ⁴`, only finitely many `x` have all 4 complex embeddings bounded by `B`. -/
lemma bounded_lat4_finite {q : Quartic} (r : Fin 4 → ℂ)
    (hroot : ∀ i, r i ^ 4 + (q.q₂ : ℂ) * r i ^ 2 + (q.q₁ : ℂ) * r i + (q.q₀ : ℂ) = 0)
    (hinj : Function.Injective r) (B : ℝ) :
    ∃ S : Finset (A4 q ℚ), ∀ x : A4 q ℚ,
      (∃ a b c d : ℤ, x = ⟨(a : ℚ) / 4, (b : ℚ) / 4, (c : ℚ) / 4, (d : ℚ) / 4⟩) →
      (∀ i : Fin 4, Complex.normSq (A4.embed (Rat.castHom ℂ) (r i) (hroot i) x) ≤ B ^ 2) →
      x ∈ S := by
  let V : Matrix (Fin 4) (Fin 4) ℂ := Matrix.vandermonde r
  have hdetV_ne : V.det ≠ 0 := by
    rw [show V = Matrix.vandermonde r from rfl, Matrix.det_vandermonde]
    exact Finset.prod_ne_zero_iff.mpr fun i _ =>
      Finset.prod_ne_zero_iff.mpr fun j hj =>
        sub_ne_zero.mpr (fun h => ne_of_gt (Finset.mem_Ioi.mp hj) (hinj h))
  let W : Matrix (Fin 4) (Fin 4) ℂ := V⁻¹
  have hWV : W * V = 1 := Matrix.nonsing_inv_mul V (isUnit_iff_ne_zero.mpr hdetV_ne)
  let C : ℝ := 4 * (∑ j : Fin 4, ∑ k : Fin 4, Real.sqrt (Complex.normSq (W j k))) * |B| + 1
  let K : ℤ := Nat.ceil C + 1
  let I := Finset.Icc (-K) K
  let box : Finset (A4 q ℚ) :=
    (I ×ˢ I ×ˢ I ×ˢ I).image fun t =>
      ⟨(t.1 : ℚ) / 4, (t.2.1 : ℚ) / 4, (t.2.2.1 : ℚ) / 4, (t.2.2.2 : ℚ) / 4⟩
  refine ⟨box, fun x ⟨a, b, c, d, hx⟩ hbd => ?_⟩
  rw [Finset.mem_image]
  refine ⟨(a, b, c, d), ?_, hx.symm⟩
  let v : Fin 4 → ℂ := fun j => (x.vec j : ℂ)
  let e : Fin 4 → ℂ := fun i => A4.embed (Rat.castHom ℂ) (r i) (hroot i) x
  have hVv : V.mulVec v = e := by
    ext i
    simp [V, v, e, A4.vec, A4.embed, Matrix.mulVec, dotProduct, Matrix.vandermonde_apply,
          Fin.sum_univ_four]
    ring
  have hvWe : v = W.mulVec e := by
    rw [← hVv, Matrix.mulVec_mulVec, hWV, Matrix.one_mulVec]
  have hcoord : ∀ j : Fin 4, |(x.vec j : ℝ)| ≤ (∑ k : Fin 4, Real.sqrt (Complex.normSq (W j k))) * |B| := by
    intro j
    have hvj : ((x.vec j : ℝ) : ℂ) = ∑ k : Fin 4, W j k * e k := by
      have := congrFun hvWe j
      simpa [v, Matrix.mulVec, dotProduct] using this
    have hnorm : |(x.vec j : ℝ)| = ‖((x.vec j : ℝ) : ℂ)‖ := by rw [Complex.norm_real]; rfl
    rw [hnorm, hvj]
    calc ‖∑ k : Fin 4, W j k * e k‖
        ≤ ∑ k : Fin 4, ‖W j k * e k‖ := norm_sum_le _ _
      _ = ∑ k : Fin 4, ‖W j k‖ * ‖e k‖ := by simp
      _ ≤ ∑ k : Fin 4, ‖W j k‖ * |B| := by
          refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          have h1 : ‖e k‖ ^ 2 = Complex.normSq (e k) := Complex.sq_norm (e k)
          have h2 : ‖e k‖ ^ 2 ≤ |B| ^ 2 := by rw [h1, sq_abs]; exact hbd k
          nlinarith [norm_nonneg (e k), abs_nonneg B]
      _ = (∑ k : Fin 4, Real.sqrt (Complex.normSq (W j k))) * |B| := by
          rw [← Finset.sum_mul]; rfl
  have hsum_le : ∀ j : Fin 4,
      ∑ k : Fin 4, Real.sqrt (Complex.normSq (W j k)) ≤
        ∑ j' : Fin 4, ∑ k : Fin 4, Real.sqrt (Complex.normSq (W j' k)) := fun j =>
    Finset.single_le_sum (f := fun j' => ∑ k : Fin 4, Real.sqrt (Complex.normSq (W j' k)))
      (fun j' _ => Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _) (Finset.mem_univ j)
  have hbd_int : ∀ j : Fin 4, ∀ z : ℤ, x.vec j = (z : ℚ) / 4 → z ∈ I := by
    intro j z hz
    have h1 := hcoord j
    have h2 : |(x.vec j : ℝ)| = |(z : ℝ)| / 4 := by
      rw [hz]; push_cast; rw [abs_div, show |(4 : ℝ)| = 4 by norm_num]
    have h3 : |(z : ℝ)| ≤ C := by
      have hle := mul_le_mul_of_nonneg_right (hsum_le j) (abs_nonneg B)
      dsimp only [C]; linarith
    have h4 : C ≤ (K : ℝ) := by
      have := Nat.le_ceil C; dsimp only [K]; push_cast; linarith
    have h5 : |(z : ℝ)| ≤ (K : ℝ) := h3.trans h4
    have h6 : |z| ≤ K := by exact_mod_cast h5
    simp only [I, Finset.mem_Icc]
    exact abs_le.mp h6
  simp only [Finset.mem_product]
  exact ⟨hbd_int 0 a (by simp [A4.vec, hx]), hbd_int 1 b (by simp [A4.vec, hx]),
         hbd_int 2 c (by simp [A4.vec, hx]), hbd_int 3 d (by simp [A4.vec, hx])⟩


end RingOps45

def A4.DvdInt {q : Quartic} (M : ℤ) (x : A4 q ℤ) : Prop :=
  M ∣ x.a ∧ M ∣ x.b ∧ M ∣ x.c ∧ M ∣ x.d

lemma A4.dvdInt_zero {q : Quartic} (M : ℤ) : A4.DvdInt M (0 : A4 q ℤ) :=
  ⟨dvd_zero M, dvd_zero M, dvd_zero M, dvd_zero M⟩

lemma A4.dvdInt_add {q : Quartic} {M : ℤ} {x y : A4 q ℤ}
    (hx : A4.DvdInt M x) (hy : A4.DvdInt M y) : A4.DvdInt M (x + y) :=
  ⟨dvd_add hx.1 hy.1, dvd_add hx.2.1 hy.2.1, dvd_add hx.2.2.1 hy.2.2.1, dvd_add hx.2.2.2 hy.2.2.2⟩

lemma A4.dvdInt_sub {q : Quartic} {M : ℤ} {x y : A4 q ℤ}
    (hx : A4.DvdInt M x) (hy : A4.DvdInt M y) : A4.DvdInt M (x - y) :=
  ⟨dvd_sub hx.1 hy.1, dvd_sub hx.2.1 hy.2.1, dvd_sub hx.2.2.1 hy.2.2.1, dvd_sub hx.2.2.2 hy.2.2.2⟩

lemma A4.dvdInt_of_scalar_mul {q : Quartic} {M c : ℤ} (h : M ∣ c) (x : A4 q ℤ) :
    A4.DvdInt M (A4.scalar c * x) := by
  rw [A4.scalar_mul]
  exact ⟨dvd_mul_of_dvd_left h _, dvd_mul_of_dvd_left h _,
         dvd_mul_of_dvd_left h _, dvd_mul_of_dvd_left h _⟩

lemma A4.dvdInt_iff_exists {q : Quartic} {M : ℤ} {x : A4 q ℤ} :
    A4.DvdInt M x ↔ ∃ y : A4 q ℤ, x = A4.scalar M * y := by
  constructor
  · rintro ⟨⟨a', ha⟩, ⟨b', hb⟩, ⟨c', hc⟩, ⟨d', hd⟩⟩
    refine ⟨⟨a', b', c', d'⟩, ?_⟩
    rw [A4.scalar_mul]
    apply A4.mk_eq <;> simp [A4.smul', ha, hb, hc, hd]
  · rintro ⟨y, rfl⟩
    exact A4.dvdInt_of_scalar_mul dvd_rfl y

lemma A4.dvdInt_sum {q : Quartic} {M : ℤ} (S : Finset ℕ) (f : ℕ → A4 q ℤ)
    (hf : ∀ i ∈ S, A4.DvdInt M (f i)) : A4.DvdInt M (∑ i ∈ S, f i) := by
  classical
  induction S using Finset.induction with
  | empty => simpa using A4.dvdInt_zero M
  | @insert a S ha ih =>
    rw [Finset.sum_insert ha]
    exact A4.dvdInt_add (hf a (Finset.mem_insert_self a S))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- For odd prime `p` and `k ≥ 1`, `(1 + p^k * u)^p ≡ 1 + p^(k+1) * u  (mod p^(2*k+1))`! -/
lemma pow_p_step {q : Quartic} {p k : ℕ} (hp : p.Prime) (hodd : 2 < p) (hk : 1 ≤ k)
    (u : A4 q ℤ) :
    A4.DvdInt ((p ^ (2 * k + 1) : ℕ) : ℤ)
      ((1 + A4.scalar ((p ^ k : ℕ) : ℤ) * u) ^ p -
        (1 + A4.scalar ((p ^ (k + 1) : ℕ) : ℤ) * u)) := by
  have hpow : (1 + A4.scalar ((p ^ k : ℕ) : ℤ) * u) ^ p =
      ∑ i ∈ Finset.range (p + 1),
        (A4.scalar ((p ^ k : ℕ) : ℤ) * u) ^ i * (1 : A4 q ℤ) ^ (p - i) *
          ((Nat.choose p i : ℕ) : A4 q ℤ) := by
    rw [add_comm (1 : A4 q ℤ), add_pow]
  have hrange : Finset.range (p + 1) = insert 0 (insert 1 (Finset.Icc 2 p)) := by
    ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  have hdiff : (1 + A4.scalar ((p ^ k : ℕ) : ℤ) * u) ^ p -
      (1 + A4.scalar ((p ^ (k + 1) : ℕ) : ℤ) * u) =
      ∑ i ∈ Finset.Icc 2 p,
        A4.scalar (((Nat.choose p i * p ^ (i * k) : ℕ) : ℤ)) * u ^ i := by
    rw [hpow, hrange, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    have ht0 : (A4.scalar ((p ^ k : ℕ) : ℤ) * u) ^ 0 * (1 : A4 q ℤ) ^ (p - 0) *
        ((Nat.choose p 0 : ℕ) : A4 q ℤ) = 1 := by simp
    have ht1 : (A4.scalar ((p ^ k : ℕ) : ℤ) * u) ^ 1 * (1 : A4 q ℤ) ^ (p - 1) *
        ((Nat.choose p 1 : ℕ) : A4 q ℤ) = A4.scalar ((p ^ (k + 1) : ℕ) : ℤ) * u := by
      simp only [pow_one, one_pow, mul_one, Nat.choose_one_right, A4.natCast_eq_scalar]
      apply A4.mk_eq <;> simp [A4.mul', A4.add', A4.smul', A4.timesZ, A4.scalar, pow_succ] <;> ring
    rw [ht0, ht1]
    have hsum : ∑ i ∈ Finset.Icc 2 p,
        (A4.scalar ((p ^ k : ℕ) : ℤ) * u) ^ i * (1 : A4 q ℤ) ^ (p - i) *
          ((Nat.choose p i : ℕ) : A4 q ℤ) =
        ∑ i ∈ Finset.Icc 2 p,
          A4.scalar (((Nat.choose p i * p ^ (i * k) : ℕ) : ℤ)) * u ^ i := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [one_pow, mul_one, mul_pow, ← A4.natCast_eq_scalar (p ^ k), ← Nat.cast_pow,
          ← pow_mul, mul_comm k i, ← A4.natCast_eq_scalar, Nat.cast_mul]
      ring
    rw [hsum]; abel
  rw [hdiff]
  apply A4.dvdInt_sum
  intro i hi
  have hi2 : 2 ≤ i := (Finset.mem_Icc.mp hi).1
  have hip : i ≤ p := (Finset.mem_Icc.mp hi).2
  apply A4.dvdInt_of_scalar_mul
  have hdvd : p ^ (2 * k + 1) ∣ Nat.choose p i * p ^ (i * k) := by
    by_cases hlt : i < p
    · have hpc : p ∣ Nat.choose p i := Nat.Prime.dvd_choose_self hp (by omega) hlt
      have hpow : p ^ (2 * k) ∣ p ^ (i * k) := Nat.pow_dvd_pow p (Nat.mul_le_mul_right k hi2)
      have := mul_dvd_mul hpc hpow
      rwa [show p * p ^ (2 * k) = p ^ (2 * k + 1) by rw [pow_succ']] at this
    · have heq : i = p := by omega
      rw [heq]
      have hexp : 2 * k + 1 ≤ p * k := by nlinarith
      exact dvd_mul_of_dvd_right (Nat.pow_dvd_pow p hexp) _
  exact_mod_cast hdvd

/-- Induction: if `p ∣ (x - 1)`, then `p^(j+1) ∣ (x^(p^j) - 1)` for all `j : ℕ`. -/
lemma pow_pj_dvd {q : Quartic} {p : ℕ} (hp : p.Prime) (hodd : 2 < p)
    {x : A4 q ℤ} (hx : A4.DvdInt (p : ℤ) (x - 1)) :
    ∀ j : ℕ, A4.DvdInt ((p ^ (j + 1) : ℕ) : ℤ) (x ^ (p ^ j) - 1) := by
  intro j
  induction j with
  | zero => simpa using hx
  | succ k ih =>
    obtain ⟨u, hu⟩ := A4.dvdInt_iff_exists.mp ih
    have hxk : x ^ (p ^ k) = 1 + A4.scalar ((p ^ (k + 1) : ℕ) : ℤ) * u := by
      have : x ^ (p ^ k) = 1 + (x ^ (p ^ k) - 1) := by abel
      rw [this, hu]
    have hstep := pow_p_step hp hodd (by omega : 1 ≤ k + 1) u
    have hpow : x ^ (p ^ (k + 1)) = (x ^ (p ^ k)) ^ p := by rw [pow_succ, pow_mul]
    rw [hpow, hxk]
    have h1 : A4.DvdInt ((p ^ (k + 2) : ℕ) : ℤ)
        ((1 + A4.scalar ((p ^ (k + 1) : ℕ) : ℤ) * u) ^ p -
          (1 + A4.scalar ((p ^ (k + 2) : ℕ) : ℤ) * u)) := by
      have hexp : k + 2 ≤ 2 * (k + 1) + 1 := by omega
      have hdvd : ((p ^ (k + 2) : ℕ) : ℤ) ∣ ((p ^ (2 * (k + 1) + 1) : ℕ) : ℤ) := by
        exact_mod_cast Nat.pow_dvd_pow p hexp
      exact ⟨dvd_trans hdvd hstep.1, dvd_trans hdvd hstep.2.1,
             dvd_trans hdvd hstep.2.2.1, dvd_trans hdvd hstep.2.2.2⟩
    have h2 : A4.DvdInt ((p ^ (k + 2) : ℕ) : ℤ)
        (A4.scalar ((p ^ (k + 2) : ℕ) : ℤ) * u) :=
      A4.dvdInt_of_scalar_mul dvd_rfl u
    have heq : (1 + A4.scalar ((p ^ (k + 1) : ℕ) : ℤ) * u) ^ p - 1 =
        ((1 + A4.scalar ((p ^ (k + 1) : ℕ) : ℤ) * u) ^ p -
          (1 + A4.scalar ((p ^ (k + 2) : ℕ) : ℤ) * u)) +
        A4.scalar ((p ^ (k + 2) : ℕ) : ℤ) * u := by abel
    rw [heq]
    exact A4.dvdInt_add h1 h2

/-- Algebraic `p`-adic digit map `D_j : A4 q ℤ → A4 q (ZMod (p^j))`. -/
def digitJ {q : Quartic} (p e j : ℕ) (x : A4 q ℤ) : A4 q (ZMod (p ^ j)) :=
  let y := x ^ (e * p ^ j)
  let div : ℤ := (p ^ (j + 1) : ℕ)
  ⟨(((y.a - 1) / div : ℤ) : ZMod (p ^ j)),
   ((y.b / div : ℤ) : ZMod (p ^ j)),
   ((y.c / div : ℤ) : ZMod (p ^ j)),
   ((y.d / div : ℤ) : ZMod (p ^ j))⟩

/-- Additivity of `digitJ`: `D_j(x * y) = D_j(x) + D_j(y)` whenever `p ∣ (x^e - 1)` and `p ∣ (y^e - 1)`. -/
lemma digitJ_mul {q : Quartic} {p e j : ℕ} (hp : p.Prime) (hodd : 2 < p)
    {x y : A4 q ℤ} (hx : A4.DvdInt (p : ℤ) (x ^ e - 1)) (hy : A4.DvdInt (p : ℤ) (y ^ e - 1)) :
    digitJ p e j (x * y) = digitJ p e j x + digitJ p e j y := by
  have hx' := pow_pj_dvd hp hodd hx j
  have hy' := pow_pj_dvd hp hodd hy j
  obtain ⟨u, hu⟩ := A4.dvdInt_iff_exists.mp hx'
  obtain ⟨v, hv⟩ := A4.dvdInt_iff_exists.mp hy'
  set D : ℤ := ((p ^ (j + 1) : ℕ) : ℤ)
  have hDne : D ≠ 0 := by positivity
  have hxe : x ^ (e * p ^ j) = 1 + A4.scalar D * u := by
    rw [pow_mul]; have : (x ^ e) ^ (p ^ j) = 1 + ((x ^ e) ^ (p ^ j) - 1) := by abel
    rw [this, hu]
  have hye : y ^ (e * p ^ j) = 1 + A4.scalar D * v := by
    rw [pow_mul]; have : (y ^ e) ^ (p ^ j) = 1 + ((y ^ e) ^ (p ^ j) - 1) := by abel
    rw [this, hv]
  have hxye : (x * y) ^ (e * p ^ j) = 1 + A4.scalar D * (u + v + A4.scalar D * (u * v)) := by
    rw [mul_pow, hxe, hye]; ring
  have hmod : ∀ z : ℤ, ((z + D * (u * v).a : ℤ) : ZMod (p ^ j)) = (z : ZMod (p ^ j)) := by
    intro z
    have hD0 : (D : ZMod (p ^ j)) = 0 := by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
      dsimp only [D]; exact_mod_cast Nat.pow_dvd_pow p (by omega : j ≤ j + 1)
    simp [hD0]
  have hD0 : (D : ZMod (p ^ j)) = 0 := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    dsimp only [D]; exact_mod_cast Nat.pow_dvd_pow p (by omega : j ≤ j + 1)
  have hDcast : ((p ^ (j + 1) : ℕ) : ℤ) = D := rfl
  unfold digitJ
  dsimp only
  apply A4.mk_eq
  · simp only [A4.add_a, hxye, hxe, hye, A4.scalar_mul, A4.smul', A4.add_a, A4.one_a,
      add_sub_cancel_left, hDcast, Int.mul_ediv_cancel_left _ hDne]
    push_cast; simp [hD0]
  · simp only [A4.add_b, hxye, hxe, hye, A4.scalar_mul, A4.smul', A4.add_b, A4.one_b,
      zero_add, hDcast, Int.mul_ediv_cancel_left _ hDne]
    push_cast; simp [hD0]
  · simp only [A4.add_c, hxye, hxe, hye, A4.scalar_mul, A4.smul', A4.add_c, A4.one_c,
      zero_add, hDcast, Int.mul_ediv_cancel_left _ hDne]
    push_cast; simp [hD0]
  · simp only [A4.add_d, hxye, hxe, hye, A4.scalar_mul, A4.smul', A4.add_d, A4.one_d,
      zero_add, hDcast, Int.mul_ediv_cancel_left _ hDne]
    push_cast; simp [hD0]

/-- Compatibility `D_{k+1} x mod p^k = D_k x`! -/
lemma digitJ_reduce_step {q : Quartic} {p e k : ℕ} (hp : p.Prime) (hodd : 2 < p)
    {x : A4 q ℤ} (hx : A4.DvdInt (p : ℤ) (x ^ e - 1)) :
    let f := ZMod.castHom (Nat.pow_dvd_pow p (Nat.le_succ k)) (ZMod (p ^ k))
    f (digitJ p e (k + 1) x).b = (digitJ p e k x).b ∧
    f (digitJ p e (k + 1) x).c = (digitJ p e k x).c ∧
    f (digitJ p e (k + 1) x).d = (digitJ p e k x).d := by
  intro f
  have hxk := pow_pj_dvd hp hodd hx k
  obtain ⟨u, hu⟩ := A4.dvdInt_iff_exists.mp hxk
  set D1 : ℤ := ((p ^ (k + 1) : ℕ) : ℤ)
  set D2 : ℤ := ((p ^ (k + 2) : ℕ) : ℤ)
  have hD1ne : D1 ≠ 0 := by positivity
  have hD2ne : D2 ≠ 0 := by positivity
  have h1 : x ^ (e * p ^ k) = 1 + A4.scalar D1 * u := by
    rw [pow_mul]; have : (x ^ e) ^ (p ^ k) = 1 + ((x ^ e) ^ (p ^ k) - 1) := by abel
    rw [this, hu]
  have hstep := pow_p_step hp hodd (by omega : 1 ≤ k + 1) u
  have h2 : x ^ (e * p ^ (k + 1)) = (1 + A4.scalar D1 * u) ^ p := by
    rw [pow_succ, ← mul_assoc, pow_mul, h1]
  obtain ⟨w, hw⟩ := A4.dvdInt_iff_exists.mp hstep
  have h2' : x ^ (e * p ^ (k + 1)) =
      1 + A4.scalar D2 * (u + A4.scalar ((p ^ (k + 1) : ℕ) : ℤ) * w) := by
    have hD : ((p ^ (2 * (k + 1) + 1) : ℕ) : ℤ) = D2 * ((p ^ (k + 1) : ℕ) : ℤ) := by
      dsimp only [D2]; rw [← Nat.cast_mul, ← pow_add]; congr 2; omega
    have : (1 + A4.scalar D1 * u) ^ p =
        (1 + A4.scalar D2 * u) + A4.scalar ((p ^ (2 * (k + 1) + 1) : ℕ) : ℤ) * w := by
      have := sub_add_cancel ((1 + A4.scalar D1 * u) ^ p) (1 + A4.scalar D2 * u)
      rw [hw] at this; rw [← this]; ring
    rw [h2, this, hD]
    have hsc : (A4.scalar (D2 * ((p ^ (k + 1) : ℕ) : ℤ)) : A4 q ℤ) =
        A4.scalar D2 * A4.scalar ((p ^ (k + 1) : ℕ) : ℤ) := by
      apply A4.mk_eq <;> (simp [A4.mul', A4.add', A4.smul', A4.timesZ, A4.scalar]; try ring)
    rw [hsc]; ring
  have hpk : (D1 : ZMod (p ^ k)) = 0 := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    dsimp only [D1]; exact_mod_cast Nat.pow_dvd_pow p (Nat.le_succ k)
  have hD1cast : ((p ^ (k + 1) : ℕ) : ℤ) = D1 := rfl
  have hD2cast : ((p ^ (k + 1 + 1) : ℕ) : ℤ) = D2 := rfl
  unfold digitJ
  dsimp only
  refine ⟨?_, ?_, ?_⟩ <;>
    · simp only [h2', h1, A4.scalar_mul, A4.smul', A4.add_b, A4.add_c, A4.add_d,
        A4.one_b, A4.one_c, A4.one_d, zero_add, hD1cast, hD2cast,
        Int.mul_ediv_cancel_left _ hD1ne, Int.mul_ediv_cancel_left _ hD2ne, map_intCast]
      push_cast; simp [hpk]



section RingOpsCore
variable {q : Quartic} {R : Type*} [CommRing R]
lemma A4.scalar_pow (r : R) (n : ℕ) : (A4.scalar r : A4 q R) ^ n = A4.scalar (r ^ n) := by
  induction n with
  | zero => apply A4.mk_eq <;> simp [A4.scalar]
  | succ k ih =>
    rw [pow_succ, pow_succ, ih, A4.scalar_mul]
    apply A4.mk_eq <;> simp [A4.smul', A4.scalar]

def A4.modZMod {m : ℕ} (x : A4 q ℤ) : A4 q (ZMod m) :=
  ⟨(x.a : ZMod m), (x.b : ZMod m), (x.c : ZMod m), (x.d : ZMod m)⟩

def A4.modZModHom (q : Quartic) (m : ℕ) : A4 q ℤ →+* A4 q (ZMod m) where
  toFun := A4.modZMod
  map_one' := by apply A4.mk_eq <;> simp [A4.modZMod]
  map_mul' x y := by
    apply A4.mk_eq <;> simp [A4.modZMod, A4.mul', A4.add', A4.smul', A4.timesZ]
  map_zero' := by apply A4.mk_eq <;> simp [A4.modZMod]
  map_add' x y := by apply A4.mk_eq <;> simp [A4.modZMod]


end RingOpsCore

lemma digitJ_scalar {q : Quartic} (p e j : ℕ) (r : ℤ) :
    (digitJ p e j (A4.scalar r : A4 q ℤ)).b = 0 ∧
    (digitJ p e j (A4.scalar r : A4 q ℤ)).c = 0 ∧
    (digitJ p e j (A4.scalar r : A4 q ℤ)).d = 0 := by
  unfold digitJ
  rw [A4.scalar_pow]
  simp [A4.scalar]

/-- Congruence of `digitJ`: if `p^(2j+1) ∣ (x - y)`, then `digitJ p e j x = digitJ p e j y`. -/
lemma digitJ_congr {q : Quartic} {p e j : ℕ} {x y : A4 q ℤ}
    (hxy : A4.DvdInt ((p ^ (2 * j + 1) : ℕ) : ℤ) (x - y)) :
    digitJ p e j x = digitJ p e j y := by
  set M : ℕ := p ^ (2 * j + 1)
  have hmod : A4.modZModHom q M x = A4.modZModHom q M y := by
    apply A4.mk_eq <;>
      (dsimp [A4.modZModHom, A4.modZMod];
       rw [← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd])
    · exact hxy.1
    · exact hxy.2.1
    · exact hxy.2.2.1
    · exact hxy.2.2.2
  have hpow : A4.modZModHom q M (x ^ (e * p ^ j)) = A4.modZModHom q M (y ^ (e * p ^ j)) := by
    rw [map_pow, map_pow, hmod]
  have hdiv : ∀ u v : ℤ, ((M : ℤ) ∣ u - v) →
      ((u / ((p ^ (j + 1) : ℕ) : ℤ) : ℤ) : ZMod (p ^ j)) =
      ((v / ((p ^ (j + 1) : ℕ) : ℤ) : ℤ) : ZMod (p ^ j)) := by
    intro u v huv
    rcases huv with ⟨k, hk⟩
    have hu : u = v + ((p ^ (j + 1) : ℕ) : ℤ) * (((p ^ j : ℕ) : ℤ) * k) := by
      have hM : (M : ℤ) = ((p ^ (j + 1) : ℕ) : ℤ) * ((p ^ j : ℕ) : ℤ) := by
        dsimp only [M]; rw [← Nat.cast_mul, ← pow_add]; congr 2; omega
      rw [hM] at hk; linarith
    by_cases hp0 : p = 0
    · subst hp0
      rcases j with _ | j <;> simp at hu ⊢
    · have hDne : ((p ^ (j + 1) : ℕ) : ℤ) ≠ 0 := by positivity
      rw [hu, Int.add_mul_ediv_left _ _ hDne]
      push_cast
      have hpj0 : ((p : ZMod (p ^ j)) ^ j) = 0 := by
        rw [← Nat.cast_pow, ZMod.natCast_self]
      simp [hpj0]
  have ha : (M : ℤ) ∣ ((x ^ (e * p ^ j)).a - 1) - ((y ^ (e * p ^ j)).a - 1) := by
    have := congrArg A4.a hpow
    dsimp [A4.modZModHom, A4.modZMod] at this
    rw [← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd] at this
    simpa [sub_sub_sub_cancel_right] using this
  have hb : (M : ℤ) ∣ (x ^ (e * p ^ j)).b - (y ^ (e * p ^ j)).b := by
    have := congrArg A4.b hpow
    dsimp [A4.modZModHom, A4.modZMod] at this
    rwa [← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd] at this
  have hc : (M : ℤ) ∣ (x ^ (e * p ^ j)).c - (y ^ (e * p ^ j)).c := by
    have := congrArg A4.c hpow
    dsimp [A4.modZModHom, A4.modZMod] at this
    rwa [← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd] at this
  have hd : (M : ℤ) ∣ (x ^ (e * p ^ j)).d - (y ^ (e * p ^ j)).d := by
    have := congrArg A4.d hpow
    dsimp [A4.modZModHom, A4.modZMod] at this
    rwa [← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd] at this
  unfold digitJ
  exact A4.mk_eq (hdiv _ _ ha) (hdiv _ _ hb) (hdiv _ _ hc) (hdiv _ _ hd)

/-- Linear independence over `ZMod p`: if the cross product of `u, v ∈ (ZMod p)³` is nonzero,
then `a • u + b • v = 0` forces `a = 0` and `b = 0`. -/
lemma lin_indep_of_cross_ne_zero {p : ℕ} [Fact p.Prime]
    (ub uc ud vb vc vd a b : ZMod p)
    (hcross : uc * vd - ud * vc ≠ 0 ∨ ud * vb - ub * vd ≠ 0 ∨ ub * vc - uc * vb ≠ 0)
    (h1 : a * ub + b * vb = 0) (h2 : a * uc + b * vc = 0) (h3 : a * ud + b * vd = 0) :
    a = 0 ∧ b = 0 := by
  rcases hcross with h | h | h
  · have ha : a * (uc * vd - ud * vc) = 0 := by linear_combination vd * h2 - vc * h3
    have hb : b * (uc * vd - ud * vc) = 0 := by linear_combination uc * h3 - ud * h2
    exact ⟨(mul_eq_zero.mp ha).resolve_right h, (mul_eq_zero.mp hb).resolve_right h⟩
  · have ha : a * (ud * vb - ub * vd) = 0 := by linear_combination vb * h3 - vd * h1
    have hb : b * (ud * vb - ub * vd) = 0 := by linear_combination ud * h1 - ub * h3
    exact ⟨(mul_eq_zero.mp ha).resolve_right h, (mul_eq_zero.mp hb).resolve_right h⟩
  · have ha : a * (ub * vc - uc * vb) = 0 := by linear_combination vc * h1 - vb * h2
    have hb : b * (ub * vc - uc * vb) = 0 := by linear_combination ub * h2 - uc * h1
    exact ⟨(mul_eq_zero.mp ha).resolve_right h, (mul_eq_zero.mp hb).resolve_right h⟩



/-- If `p^j ∣ p^(k - 1) * X` with `j = k + d - 1` and `1 ≤ d ≤ k`, then `p^d ∣ X`. -/
lemma cancel_pow_dvd {p k d : ℕ} (hp : p.Prime) (hd : 1 ≤ d) (hdk : d ≤ k) (X : ℤ)
    (h : ((p ^ (k + d - 1) : ℕ) : ℤ) ∣ ((p ^ (k - 1) : ℕ) : ℤ) * X) :
    ((p ^ d : ℕ) : ℤ) ∣ X := by
  have hexp : k + d - 1 = (k - 1) + d := by omega
  rw [hexp, pow_add, Nat.cast_mul] at h
  have hne : ((p ^ (k - 1) : ℕ) : ℤ) ≠ 0 := by
    have := hp.ne_zero; positivity
  exact (mul_dvd_mul_iff_left hne).mp h

/-- If `p^d ∣ c * X` and `¬ (p ∣ c)`, then `p^d ∣ X`. -/
lemma dvd_of_not_dvd_mul {p d : ℕ} (hp : p.Prime) {c X : ℤ}
    (hc : ¬ ((p : ℤ) ∣ c)) (h : ((p ^ d : ℕ) : ℤ) ∣ c * X) :
    ((p ^ d : ℕ) : ℤ) ∣ X := by
  have hcop : IsCoprime ((p ^ d : ℕ) : ℤ) c := by
    have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    have h1 : IsCoprime (p : ℤ) c := (hp_int.coprime_iff_not_dvd).mpr hc
    simpa [Nat.cast_pow] using h1.pow_left (m := d)
  exact hcop.dvd_of_dvd_mul_left h

/-- Extract exact `p`-adic valuation `k ≥ d` from nonzero `Δ : ℤ` divisible by `p^d`. -/
lemma padic_extract {p d : ℕ} (hp : p.Prime) {Δ : ℤ} (hΔ : Δ ≠ 0)
    (hdvd : ((p ^ d : ℕ) : ℤ) ∣ Δ) :
    ∃ (k : ℕ) (m : ℤ), d ≤ k ∧ Δ = ((p ^ k : ℕ) : ℤ) * m ∧ ¬ ((p : ℤ) ∣ m) := by
  have hnat_ne : Δ.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hΔ
  set k : ℕ := Δ.natAbs.factorization p
  have hpk_dvd : p ^ k ∣ Δ.natAbs := Nat.ordProj_dvd Δ.natAbs p
  have hdk : d ≤ k := by
    have hd_nat : p ^ d ∣ Δ.natAbs := Int.ofNat_dvd_left.mp hdvd
    exact (hp.pow_dvd_iff_le_factorization hnat_ne).mp hd_nat
  have hpk_int : ((p ^ k : ℕ) : ℤ) ∣ Δ := Int.ofNat_dvd_left.mpr hpk_dvd
  rcases hpk_int with ⟨m, hm⟩
  refine ⟨k, m, hdk, hm, ?_⟩
  intro hpm
  rcases hpm with ⟨m', hm'⟩
  have hsucc : ((p ^ (k + 1) : ℕ) : ℤ) ∣ Δ := by
    refine ⟨m', ?_⟩
    rw [hm, hm', pow_succ, Nat.cast_mul]; ring
  have hsucc_nat : p ^ (k + 1) ∣ Δ.natAbs := Int.ofNat_dvd_left.mp hsucc
  have hle : k + 1 ≤ k := (hp.pow_dvd_iff_le_factorization hnat_ne).mp hsucc_nat
  omega


def A4.reduce {q : Quartic} (m : ℤ) (x : A4 q ℤ) : A4 q ℤ :=
  ⟨x.a % m, x.b % m, x.c % m, x.d % m⟩

def A4.mulMod {q : Quartic} (m : ℤ) (x y : A4 q ℤ) : A4 q ℤ :=
  A4.reduce m (x * y)

def A4.powLoop {q : Quartic} (m : ℤ) (x : A4 q ℤ) : ℕ → ℕ → A4 q ℤ
  | 0, _ => 1
  | fuel + 1, n =>
    if n = 0 then 1
    else
      let h := A4.powLoop m x fuel (n / 2)
      let s := A4.mulMod m h h
      if n % 2 = 0 then s else A4.mulMod m s x

def A4.powMod {q : Quartic} (m : ℕ) (x : A4 q ℤ) (n : ℕ) : A4 q ℤ :=
  A4.powLoop (m : ℤ) x (n.log2 + 1) n

lemma A4.modZModHom_reduce {q : Quartic} (m : ℕ) (x : A4 q ℤ) :
    A4.modZModHom q m (A4.reduce (m : ℤ) x) = A4.modZModHom q m x := by
  apply A4.mk_eq <;> simp [A4.modZModHom, A4.modZMod, A4.reduce, ZMod.intCast_mod]

lemma A4.modZModHom_mulMod {q : Quartic} (m : ℕ) (x y : A4 q ℤ) :
    A4.modZModHom q m (A4.mulMod (m : ℤ) x y) =
      A4.modZModHom q m x * A4.modZModHom q m y := by
  rw [A4.mulMod, A4.modZModHom_reduce, map_mul]

lemma A4.modZModHom_powLoop {q : Quartic} (m : ℕ) (x : A4 q ℤ) :
    ∀ fuel n : ℕ, n < 2 ^ fuel →
      A4.modZModHom q m (A4.powLoop (m : ℤ) x fuel n) = (A4.modZModHom q m x) ^ n := by
  intro fuel
  induction fuel with
  | zero =>
    intro n hn
    have hn0 : n = 0 := by omega
    subst hn0; simp [A4.powLoop]
  | succ k ih =>
    intro n hn
    unfold A4.powLoop
    split_ifs with h0 heven
    · subst h0; simp
    · have hhalf : n / 2 < 2 ^ k := by omega
      rw [A4.modZModHom_mulMod, ih (n / 2) hhalf, ← pow_add]
      congr 1; omega
    · have hhalf : n / 2 < 2 ^ k := by omega
      rw [A4.modZModHom_mulMod, A4.modZModHom_mulMod, ih (n / 2) hhalf, ← pow_add, ← pow_succ]
      congr 1; omega

lemma A4.modZModHom_powMod {q : Quartic} (m : ℕ) (x : A4 q ℤ) (n : ℕ) :
    A4.modZModHom q m (A4.powMod m x n) = (A4.modZModHom q m x) ^ n := by
  apply A4.modZModHom_powLoop
  by_cases hn : n = 0
  · subst hn; norm_num
  · rw [Nat.log2_eq_log_two]
    exact Nat.lt_pow_succ_log_self (by decide : 1 < 2) n




/-- Check that a monic degree-4 polynomial `X^4 + q₂ X^2 + q₁ X + q₀` has no root and no monic
quadratic factor over `ZMod p`. -/
def polyEvalMod (q₂ q₁ q₀ : Int) (p : Nat) (x : Nat) : Nat :=
  let xi : Int := x
  ((xi * xi * xi * xi + q₂ * xi * xi + q₁ * xi + q₀) % (p : Int) + p) % p |>.toNat

def noRootMod (q₂ q₁ q₀ : Int) (p : Nat) : Bool :=
  (List.range p).all fun x => polyEvalMod q₂ q₁ q₀ p x != 0

/-- Remainder of `X^4 + q₂ X^2 + q₁ X + q₀` divided by `X^2 + a X + b` over `ZMod p` is nonzero. -/
def noQuadMod (q₂ q₁ q₀ : Int) (p : Nat) : Bool :=
  (List.range p).all fun a =>
    (List.range p).all fun b =>
      let ai : Int := a
      let bi : Int := b
      -- X^4 + q2 X^2 + q1 X + q0 = (X^2 + aX + b)(X^2 - aX + (a^2 - b + q2)) + r1 X + r0
      let c := ai * ai - bi + q₂
      let r1 := q₁ + ai * bi - ai * c
      let r0 := q₀ - bi * c
      r1 % (p : Int) != 0 || r0 % (p : Int) != 0

lemma irred_A_mod11 : noRootMod (-4) 32 36 11 = true ∧ noQuadMod (-4) 32 36 11 = true := by
  decide +kernel

lemma irred_B_mod5 : noRootMod (-4) (-8) (-2) 5 = true ∧ noQuadMod (-4) (-8) (-2) 5 = true := by
  decide +kernel

lemma irred_C_mod5 : noRootMod (-4) (-4) 1 5 = true ∧ noQuadMod (-4) (-4) 1 5 = true := by
  decide +kernel

/-- Over a field `F`, a monic degree-4 polynomial with no root and no monic degree-2 divisor is irreducible. -/
lemma irred_deg4_of_no_deg1_deg2 {F : Type*} [Field F] {f : F[X]} (hmon : f.Monic)
    (hdeg : f.natDegree = 4)
    (hno1 : ∀ x : F, f.eval x ≠ 0)
    (hno2 : ∀ g : F[X], g.Monic → g.natDegree = 2 → ¬ (g ∣ f)) :
    Irreducible f := by
  rw [irreducible_iff]
  refine ⟨fun hu => by have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega, ?_⟩
  intro a b hab
  have ha0 : a ≠ 0 := fun h => by rw [h, zero_mul] at hab; exact hmon.ne_zero hab
  have hb0 : b ≠ 0 := fun h => by rw [h, mul_zero] at hab; exact hmon.ne_zero hab
  have hsum : a.natDegree + b.natDegree = 4 := by
    rw [← Polynomial.natDegree_mul ha0 hb0, ← hab, hdeg]
  by_cases ha : a.natDegree = 0
  · left; exact Polynomial.isUnit_iff_degree_eq_zero.mpr (Polynomial.degree_eq_natDegree ha0 ▸ by simp [ha])
  · by_cases hb : b.natDegree = 0
    · right; exact Polynomial.isUnit_iff_degree_eq_zero.mpr (Polynomial.degree_eq_natDegree hb0 ▸ by simp [hb])
    · have hcases : a.natDegree = 1 ∨ a.natDegree = 2 ∨ b.natDegree = 1 := by omega
      rcases hcases with h1 | h2 | h1
      · -- a has degree 1 => root of a is root of f
        have hlc : a.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr ha0
        set r : F := -a.coeff 0 / a.leadingCoeff
        have har : a.eval r = 0 := by
          have ha_eq : a = C a.leadingCoeff * X + C (a.coeff 0) := by
            ext n
            rcases n with _ | _ | n
            · simp
            · simp [Polynomial.leadingCoeff, h1]
            · simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : a.natDegree < n + 2)]
          rw [ha_eq]
          simp [r, mul_div_cancel₀ _ hlc]
        exact absurd (by rw [hab, Polynomial.eval_mul, har, zero_mul]) (hno1 r)
      · -- a has degree 2 => normalize a to monic degree 2 dividing f
        set g : F[X] := C a.leadingCoeff⁻¹ * a
        have hg_mon : g.Monic := by
          rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
              inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr ha0)]
        have hg_deg : g.natDegree = 2 := by
          rw [Polynomial.natDegree_C_mul (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr ha0)), h2]
        have hg_dvd : g ∣ f := ⟨C a.leadingCoeff * b, by
          rw [hab]; dsimp only [g]
          have hc : C a.leadingCoeff⁻¹ * C a.leadingCoeff = 1 := by
            rw [← C_mul, inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr ha0), map_one]
          calc a * b = 1 * a * b := by ring
            _ = (C a.leadingCoeff⁻¹ * C a.leadingCoeff) * a * b := by rw [hc]
            _ = C a.leadingCoeff⁻¹ * a * (C a.leadingCoeff * b) := by ring⟩
        exact absurd hg_dvd (hno2 g hg_mon hg_deg)
      · -- b has degree 1 => root of b is root of f
        have hlc : b.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hb0
        set r : F := -b.coeff 0 / b.leadingCoeff
        have hbr : b.eval r = 0 := by
          have hb_eq : b = C b.leadingCoeff * X + C (b.coeff 0) := by
            ext n
            rcases n with _ | _ | n
            · simp
            · simp [Polynomial.leadingCoeff, h1]
            · simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : b.natDegree < n + 2)]
          rw [hb_eq]
          simp [r, mul_div_cancel₀ _ hlc]
        exact absurd (by rw [hab, Polynomial.eval_mul, hbr, mul_zero]) (hno1 r)

/-- Any irreducible cubic `X^3 + c₂ X^2 + c₁ X + c₀` over `ZMod 13` (no root in `ZMod 13`)
makes `ZMod 13[X] ⧸ (g)` a finite field of order `13^3`. Check `X^3 + X^2 + 10 X + 2` mod 13! -/
lemma cubic_B_mod13_no_root :
    (List.range 13).all (fun x => (x * x * x + x * x + 10 * x + 2) % 13 != 0) = true := by
  decide +kernel



/-- If `f ∈ ℚ[X]` is irreducible of degree 4 and `α : ℝ` is a root of `f`, then
`a + b α + c α^2 + d α^3 = 0` for `a, b, c, d : ℚ` implies `a = b = c = d = 0`. -/
lemma embedR_eq_zero_iff (q₂ q₁ q₀ : ℤ) (α : ℝ)
    (hirred : Irreducible (X ^ 4 + C (q₂ : ℚ) * X ^ 2 + C (q₁ : ℚ) * X + C (q₀ : ℚ) : ℚ[X]))
    (hα : α ^ 4 + (q₂ : ℝ) * α ^ 2 + (q₁ : ℝ) * α + (q₀ : ℝ) = 0)
    (a b c d : ℚ)
    (h0 : (a : ℝ) + (b : ℝ) * α + (c : ℝ) * α ^ 2 + (d : ℝ) * α ^ 3 = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  set f : ℚ[X] := X ^ 4 + C (q₂ : ℚ) * X ^ 2 + C (q₁ : ℚ) * X + C (q₀ : ℚ)
  set g : ℚ[X] := C a + C b * X + C c * X ^ 2 + C d * X ^ 3
  have hf_deg : f.natDegree = 4 := by
    dsimp only [f]; compute_degree!
  have hg_deg : g.natDegree ≤ 3 := by
    dsimp only [g]; compute_degree!
  have hg0 : g = 0 := by
    by_contra hgne
    have hnotdvd : ¬ (f ∣ g) := by
      intro hdvd
      have hle : f.natDegree ≤ g.natDegree := Polynomial.natDegree_le_of_dvd hdvd hgne
      omega
    have hcop : IsCoprime f g := hirred.coprime_iff_not_dvd.mpr hnotdvd
    obtain ⟨u, v, huv⟩ := hcop
    have heval := congrArg (Polynomial.eval₂ (Rat.castHom ℝ) α) huv
    have hfa : Polynomial.eval₂ (Rat.castHom ℝ) α f = 0 := by
      dsimp only [f]
      simp [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_pow,
            Polynomial.eval₂_C, Polynomial.eval₂_X, hα, -map_intCast]
    have hga : Polynomial.eval₂ (Rat.castHom ℝ) α g = 0 := by
      dsimp only [g]
      simp [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_pow,
            Polynomial.eval₂_C, Polynomial.eval₂_X, h0]
    rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_mul,
        hfa, hga, mul_zero, mul_zero, add_zero, Polynomial.eval₂_one] at heval
    exact zero_ne_one heval
  have ha : a = 0 := by
    have := congrArg (fun p : ℚ[X] => p.coeff 0) hg0
    simpa [g] using this
  have hb : b = 0 := by
    have := congrArg (fun p : ℚ[X] => p.coeff 1) hg0
    simpa [g] using this
  have hc : c = 0 := by
    have := congrArg (fun p : ℚ[X] => p.coeff 2) hg0
    simpa [g] using this
  have hd : d = 0 := by
    have := congrArg (fun p : ℚ[X] => p.coeff 3) hg0
    simpa [g] using this
  exact ⟨ha, hb, hc, hd⟩

/-- Lift irreducibility of a monic degree-4 polynomial from `ZMod p` to `ℚ`. -/
lemma irred_rat_of_irred_zmod (p : ℕ) [Fact p.Prime] (q₂ q₁ q₀ : ℤ)
    (hirred_mod : Irreducible (X ^ 4 + C (q₂ : ZMod p) * X ^ 2 + C (q₁ : ZMod p) * X + C (q₀ : ZMod p) : (ZMod p)[X])) :
    Irreducible (X ^ 4 + C (q₂ : ℚ) * X ^ 2 + C (q₁ : ℚ) * X + C (q₀ : ℚ) : ℚ[X]) := by
  set fZ : ℤ[X] := X ^ 4 + C q₂ * X ^ 2 + C q₁ * X + C q₀
  have hfZ_mon : fZ.Monic := by
    dsimp only [fZ]; monicity!
  have hfZ_map : fZ.map (Int.castRingHom (ZMod p)) =
      X ^ 4 + C (q₂ : ZMod p) * X ^ 2 + C (q₁ : ZMod p) * X + C (q₀ : ZMod p) := by
    dsimp only [fZ]; simp [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow]
  have hfZ_irred : Irreducible fZ := by
    have hnotu : ¬ IsUnit fZ := fun hu => by
      have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
      have h4 : fZ.natDegree = 4 := by dsimp only [fZ]; compute_degree!
      omega
    refine ⟨hnotu, fun a b hab => ?_⟩
    have hlc : a.leadingCoeff * b.leadingCoeff = 1 := by
      have := congrArg Polynomial.leadingCoeff hab
      rw [Polynomial.leadingCoeff_mul, hfZ_mon.leadingCoeff] at this
      exact this.symm
    have ha_u : IsUnit a.leadingCoeff := isUnit_iff_exists_inv.mpr ⟨b.leadingCoeff, hlc⟩
    have hb_u : IsUnit b.leadingCoeff := isUnit_iff_exists_inv.mpr ⟨a.leadingCoeff, by linarith⟩
    have ha_ne : (Int.castRingHom (ZMod p)) a.leadingCoeff ≠ 0 := by
      intro h0
      have := (ha_u.map (Int.castRingHom (ZMod p))).ne_zero
      exact this h0
    have hb_ne : (Int.castRingHom (ZMod p)) b.leadingCoeff ≠ 0 := by
      intro h0
      have := (hb_u.map (Int.castRingHom (ZMod p))).ne_zero
      exact this h0
    have hmap : fZ.map (Int.castRingHom (ZMod p)) =
        a.map (Int.castRingHom (ZMod p)) * b.map (Int.castRingHom (ZMod p)) := by
      rw [hab, Polynomial.map_mul]
    rw [hfZ_map] at hmap
    rcases hirred_mod.isUnit_or_isUnit hmap with hua | hub
    · left
      have hda : a.natDegree = 0 := by
        rw [← Polynomial.natDegree_map_eq_iff.mpr (Or.inl ha_ne)]
        exact Polynomial.natDegree_eq_zero_of_isUnit hua
      rw [Polynomial.eq_C_of_natDegree_eq_zero hda]
      have hca : a.coeff 0 = a.leadingCoeff := by rw [Polynomial.leadingCoeff, hda]
      rw [hca]
      exact ha_u.map Polynomial.C
    · right
      have hdb : b.natDegree = 0 := by
        rw [← Polynomial.natDegree_map_eq_iff.mpr (Or.inl hb_ne)]
        exact Polynomial.natDegree_eq_zero_of_isUnit hub
      rw [Polynomial.eq_C_of_natDegree_eq_zero hdb]
      have hcb : b.coeff 0 = b.leadingCoeff := by rw [Polynomial.leadingCoeff, hdb]
      rw [hcb]
      exact hb_u.map Polynomial.C
  have hfQ : fZ.map (Int.castRingHom ℚ) =
      X ^ 4 + C (q₂ : ℚ) * X ^ 2 + C (q₁ : ℚ) * X + C (q₀ : ℚ) := by
    dsimp only [fZ]; simp [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow]
  rw [← hfQ]
  exact (Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map hfZ_mon.isPrimitive).mp hfZ_irred



/-- For an irreducible monic cubic `g` over `ZMod 13`, `(ZMod 13)[X] ⧸ Ideal.span {g}` is a field
of cardinality `13^3`, so every nonzero element `y` satisfies `y ^ (13^3 - 1) = 1`. -/
lemma zmod13_cubic_pow (g : (ZMod 13)[X]) (hg_mon : g.Monic) (hg_deg : g.natDegree = 3)
    (hg_irred : Irreducible g) :
    ∀ y : (ZMod 13)[X] ⧸ Ideal.span ({g} : Set (ZMod 13)[X]), y ≠ 0 → y ^ (13 ^ 3 - 1) = 1 := by
  have : Fact (Nat.Prime 13) := ⟨by decide⟩
  have hmax : (Ideal.span ({g} : Set (ZMod 13)[X])).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible hg_irred
  letI : Field ((ZMod 13)[X] ⧸ Ideal.span ({g} : Set (ZMod 13)[X])) :=
    Ideal.Quotient.field (Ideal.span {g})
  let mk := Ideal.Quotient.mk (Ideal.span ({g} : Set (ZMod 13)[X]))
  let ofVec : (Fin 3 → ZMod 13) → ((ZMod 13)[X] ⧸ Ideal.span ({g} : Set (ZMod 13)[X])) :=
    fun v => mk (C (v 0) + C (v 1) * X + C (v 2) * X ^ 2)
  have hbij : Function.Bijective ofVec := by
    constructor
    · intro v w hvw
      have hdvd : g ∣ (C (v 0 - w 0) + C (v 1 - w 1) * X + C (v 2 - w 2) * X ^ 2) := by
        have hsub : mk ((C (v 0) + C (v 1) * X + C (v 2) * X ^ 2) -
            (C (w 0) + C (w 1) * X + C (w 2) * X ^ 2)) = 0 := by
          rw [map_sub, sub_eq_zero]; exact hvw
        have hmem := Ideal.Quotient.eq_zero_iff_mem.mp hsub
        rw [Ideal.mem_span_singleton] at hmem
        convert hmem using 1
        simp [map_sub]; ring
      set d : (ZMod 13)[X] := C (v 0 - w 0) + C (v 1 - w 1) * X + C (v 2 - w 2) * X ^ 2
      have hd0 : d = 0 := by
        by_contra hne
        have hle : g.natDegree ≤ d.natDegree := Polynomial.natDegree_le_of_dvd hdvd hne
        have hd_le : d.natDegree ≤ 2 := by dsimp only [d]; compute_degree!
        omega
      ext i
      fin_cases i
      · have := congrArg (fun p : (ZMod 13)[X] => p.coeff 0) hd0
        simp [d] at this; exact sub_eq_zero.mp this
      · have := congrArg (fun p : (ZMod 13)[X] => p.coeff 1) hd0
        simp [d, -map_sub] at this; exact sub_eq_zero.mp this
      · have := congrArg (fun p : (ZMod 13)[X] => p.coeff 2) hd0
        simp [d, -map_sub] at this; exact sub_eq_zero.mp this
    · intro q
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q
      set r := p %ₘ g
      refine ⟨fun i => r.coeff i.val, ?_⟩
      have hr_deg : r.natDegree < 3 := by
        have hlt := Polynomial.degree_modByMonic_lt p hg_mon
        rw [Polynomial.degree_eq_natDegree hg_mon.ne_zero, hg_deg] at hlt
        by_cases hr0 : r = 0
        · simp [hr0]
        · rw [Polynomial.degree_eq_natDegree hr0] at hlt
          exact_mod_cast hlt
      have hr_eq : C (r.coeff 0) + C (r.coeff 1) * X + C (r.coeff 2) * X ^ 2 = r := by
        ext n
        rcases n with _ | _ | _ | n
        · simp
        · simp
        · simp
        · simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : r.natDegree < n + 3)]
      dsimp only [ofVec, Fin.val_zero, Fin.val_one, Fin.val_two]
      rw [hr_eq]
      symm
      rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
      exact ⟨p /ₘ g, by
        have := Polynomial.modByMonic_add_div p g
        linear_combination this.symm⟩
  let e := Equiv.ofBijective ofVec hbij
  letI : Fintype ((ZMod 13)[X] ⧸ Ideal.span ({g} : Set (ZMod 13)[X])) := Fintype.ofEquiv _ e
  have hcard : Fintype.card ((ZMod 13)[X] ⧸ Ideal.span ({g} : Set (ZMod 13)[X])) = 13 ^ 3 := by
    rw [Fintype.card_congr e.symm]
    simp [ZMod.card]
  intro y hy
  have := FiniteField.pow_card_sub_one_eq_one y hy
  rwa [hcard] at this



private lemma cubic13_nonzero : ∀ r : Fin 13,
    ((r.val ^ 3 + r.val ^ 2 + 10 * r.val + 2 : ℕ) : ZMod 13) ≠ 0 := by decide

lemma cubic_irred_mod13 :
    Irreducible (X ^ 3 + X ^ 2 + C (10 : ZMod 13) * X + C (2 : ZMod 13) : (ZMod 13)[X]) := by
  have : Fact (Nat.Prime 13) := ⟨by decide⟩
  set g : (ZMod 13)[X] := X ^ 3 + X ^ 2 + C (10 : ZMod 13) * X + C (2 : ZMod 13)
  have hdeg : g.natDegree = 3 := by dsimp only [g]; compute_degree!
  have hmon : g.Monic := by dsimp only [g]; monicity!
  have hnoroot : ∀ r : ZMod 13, g.eval r ≠ 0 := by
    intro r
    have := cubic13_nonzero ⟨r.val, r.val_lt⟩
    simpa [g] using this
  refine ⟨fun hu => by have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega, ?_⟩
  intro a b hab
  have ha0 : a ≠ 0 := fun h => by rw [h, zero_mul] at hab; exact hmon.ne_zero hab
  have hb0 : b ≠ 0 := fun h => by rw [h, mul_zero] at hab; exact hmon.ne_zero hab
  have hsum : a.natDegree + b.natDegree = 3 := by
    rw [← Polynomial.natDegree_mul ha0 hb0, ← hab, hdeg]
  by_cases ha : a.natDegree = 0
  · left; exact Polynomial.isUnit_iff_degree_eq_zero.mpr (Polynomial.degree_eq_natDegree ha0 ▸ by simp [ha])
  · by_cases hb : b.natDegree = 0
    · right; exact Polynomial.isUnit_iff_degree_eq_zero.mpr (Polynomial.degree_eq_natDegree hb0 ▸ by simp [hb])
    · have h1 : a.natDegree = 1 ∨ b.natDegree = 1 := by omega
      rcases h1 with h1 | h1
      · have hlc : a.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr ha0
        set r : ZMod 13 := -a.coeff 0 / a.leadingCoeff
        have har : a.eval r = 0 := by
          have ha_eq : a = C a.leadingCoeff * X + C (a.coeff 0) := by
            ext n; rcases n with _ | _ | n
            · simp
            · simp [Polynomial.leadingCoeff, h1]
            · simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : a.natDegree < n + 2)]
          rw [ha_eq]; simp [r, mul_div_cancel₀ _ hlc]
        exact absurd (by rw [hab, Polynomial.eval_mul, har, zero_mul]) (hnoroot r)
      · have hlc : b.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hb0
        set r : ZMod 13 := -b.coeff 0 / b.leadingCoeff
        have hbr : b.eval r = 0 := by
          have hb_eq : b = C b.leadingCoeff * X + C (b.coeff 0) := by
            ext n; rcases n with _ | _ | n
            · simp
            · simp [Polynomial.leadingCoeff, h1]
            · simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : b.natDegree < n + 2)]
          rw [hb_eq]; simp [r, mul_div_cancel₀ _ hlc]
        exact absurd (by rw [hab, Polynomial.eval_mul, hbr, mul_zero]) (hnoroot r)


def qA : Quartic := ⟨-4, 32, 36⟩
def qB : Quartic := ⟨-4, -8, -2⟩
def qC : Quartic := ⟨-4, -4, 1⟩

def mulModF4 (q : Quartic) (m : ℤ) (x y : A4 q ℤ) : A4 q ℤ :=
  let tz (v : A4 q ℤ) : A4 q ℤ := ⟨-q.q₀ * v.d, v.a - q.q₁ * v.d, v.b - q.q₂ * v.d, v.c⟩
  let z := tz x
  let zz := tz z
  let zzz := tz zz
  ⟨(y.a * x.a + y.b * z.a + y.c * zz.a + y.d * zzz.a) % m,
   (y.a * x.b + y.b * z.b + y.c * zz.b + y.d * zzz.b) % m,
   (y.a * x.c + y.b * z.c + y.c * zz.c + y.d * zzz.c) % m,
   (y.a * x.d + y.b * z.d + y.c * zz.d + y.d * zzz.d) % m⟩

def powLoopF4 (q : Quartic) (m : ℤ) (x : A4 q ℤ) : ℕ → ℕ → A4 q ℤ
  | 0, _ => ⟨1, 0, 0, 0⟩
  | fuel + 1, n =>
    if n = 0 then ⟨1, 0, 0, 0⟩
    else
      let h := powLoopF4 q m x fuel (n / 2)
      let s := mulModF4 q m h h
      if n % 2 = 0 then s else mulModF4 q m s x

def checkFermatAll (q : Quartic) (p exp : ℕ) : Bool :=
  (List.range p).all fun a =>
    (List.range p).all fun b =>
      (List.range p).all fun c =>
        (List.range p).all fun d =>
          let x : A4 q ℤ := ⟨a, b, c, d⟩
          powLoopF4 q p x (exp.log2 + 1) exp == x

lemma fermat_A_3_check : checkFermatAll qA 3 27 = true := by decide +kernel
lemma fermat_C_3_check : checkFermatAll qC 3 27 = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma fermat_B_5_check : checkFermatAll qB 5 625 = true := by decide +kernel



lemma box_bounds_of_log_le_one {x₁ x₂ N : ℝ}
    (hx₁ : x₁ ≠ 0) (hx₂ : x₂ ≠ 0) (hN : 0 ≤ N)
    (hprod : |x₁| * |x₂| * N = 1)
    (h1 : |Real.log (|x₁|)| ≤ 1) (h2 : |Real.log (|x₂|)| ≤ 1) :
    x₁ ^ 2 ≤ (Real.exp 1) ^ 2 ∧ x₂ ^ 2 ≤ (Real.exp 1) ^ 2 ∧ N ≤ (Real.exp 1) ^ 2 := by
  have hepos : 0 < Real.exp 1 := Real.exp_pos 1
  have habs1_pos : 0 < |x₁| := abs_pos.mpr hx₁
  have habs2_pos : 0 < |x₂| := abs_pos.mpr hx₂
  have h1_hi : |x₁| ≤ Real.exp 1 := by
    rw [← Real.exp_log habs1_pos]
    exact Real.exp_le_exp.mpr (le_of_abs_le h1)
  have h2_hi : |x₂| ≤ Real.exp 1 := by
    rw [← Real.exp_log habs2_pos]
    exact Real.exp_le_exp.mpr (le_of_abs_le h2)
  have h1_lo : Real.exp (-1) ≤ |x₁| := by
    rw [← Real.exp_log habs1_pos]
    exact Real.exp_le_exp.mpr (neg_le_of_abs_le h1)
  have h2_lo : Real.exp (-1) ≤ |x₂| := by
    rw [← Real.exp_log habs2_pos]
    exact Real.exp_le_exp.mpr (neg_le_of_abs_le h2)
  have h1_sq : x₁ ^ 2 ≤ (Real.exp 1) ^ 2 := by
    nlinarith [sq_abs x₁, abs_nonneg x₁]
  have h2_sq : x₂ ^ 2 ≤ (Real.exp 1) ^ 2 := by
    nlinarith [sq_abs x₂, abs_nonneg x₂]
  have hN_le : N ≤ (Real.exp 1) ^ 2 := by
    have hmul : Real.exp (-1) * Real.exp (-1) ≤ |x₁| * |x₂| :=
      mul_le_mul h1_lo h2_lo (Real.exp_pos _).le habs1_pos.le
    have hexp_inv : Real.exp (-1) * Real.exp (-1) * (Real.exp 1) ^ 2 = 1 := by
      rw [Real.exp_neg]; field_simp
    have hmul2 : N * (Real.exp (-1) * Real.exp (-1)) ≤ 1 := by
      nlinarith
    have hmul3 : N * (Real.exp (-1) * Real.exp (-1)) * (Real.exp 1) ^ 2 ≤ 1 * (Real.exp 1) ^ 2 :=
      mul_le_mul_of_nonneg_right hmul2 (by positivity)
    calc N = N * (Real.exp (-1) * Real.exp (-1) * (Real.exp 1) ^ 2) := by rw [hexp_inv, mul_one]
      _ = N * (Real.exp (-1) * Real.exp (-1)) * (Real.exp 1) ^ 2 := by ring
      _ ≤ 1 * (Real.exp 1) ^ 2 := hmul3
      _ = (Real.exp 1) ^ 2 := one_mul _
  exact ⟨h1_sq, h2_sq, hN_le⟩


/-! ## Section 5 Final Glue: Fermat, Unit Relations, Annihilation, Isolation, and 5 Thue Equations -/

lemma A4.vec_injective {q : Quartic} {R : Type*} : Function.Injective (A4.vec (q := q) (R := R)) := by
  intro x y h
  apply A4.mk_eq
  · exact congrFun h 0
  · exact congrFun h 1
  · exact congrFun h 2
  · exact congrFun h 3

lemma A4.isUnit_of_norm_unit {q : Quartic} {R : Type*} [CommRing R] (x : A4 q R)
    (hu : IsUnit x.norm) : IsUnit x := by
  rcases hu with ⟨u, hu⟩
  let M := x.mulMat
  have hdet : M.det = (u : R) := hu.symm
  let invM : Matrix (Fin 4) (Fin 4) R := (↑u⁻¹ : R) • M.adjugate
  have hMinv : M * invM = 1 := by
    dsimp only [invM]
    rw [Matrix.mul_smul, Matrix.mul_adjugate, hdet, smul_smul, Units.inv_mul, one_smul]
  let v : Fin 4 → R := invM.mulVec (1 : A4 q R).vec
  let y : A4 q R := ⟨v 0, v 1, v 2, v 3⟩
  have hyvec : y.vec = v := by
    ext i; fin_cases i <;> rfl
  have hxy : x * y = 1 := by
    apply A4.vec_injective
    rw [← A4.mulMat_mulVec, hyvec, Matrix.mulVec_mulVec, hMinv, Matrix.one_mulVec]
  exact isUnit_iff_exists_inv.mpr ⟨y, hxy⟩

lemma A4.norm_map {q : Quartic} {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (x : A4 q R) :
    (A4.map f x).norm = f x.norm := by
  unfold A4.norm
  have hmat : (A4.map f x).mulMat = f.mapMatrix x.mulMat := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A4.mulMat, A4.map, A4.timesZ, A4.vec]
  rw [hmat, RingHom.map_det]

lemma A4.modZModHom_eq_map (q : Quartic) (m : ℕ) :
    A4.modZModHom q m = A4.map (Int.castRingHom (ZMod m)) := by
  ext x <;> rfl

lemma A4.isUnit_modZMod_of_not_dvd {q : Quartic} {p : ℕ} [Fact p.Prime] {x : A4 q ℤ}
    (hnd : ¬ ((p : ℤ) ∣ x.norm)) : IsUnit (A4.modZModHom q p x) := by
  apply A4.isUnit_of_norm_unit
  rw [A4.modZModHom_eq_map, A4.norm_map]
  exact isUnit_iff_ne_zero.mpr (fun h0 => hnd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0))

lemma A4.modZModHom_mulModF4 {q : Quartic} (m : ℕ) (x y : A4 q ℤ) :
    A4.modZModHom q m (mulModF4 q (m : ℤ) x y) = A4.modZModHom q m x * A4.modZModHom q m y := by
  apply A4.mk_eq <;>
    simp [A4.modZModHom, A4.modZMod, mulModF4, A4.mul', A4.add', A4.smul', A4.timesZ,
          ZMod.intCast_mod] <;> ring

lemma A4.modZModHom_powLoopF4 {q : Quartic} (m : ℕ) (x : A4 q ℤ) :
    ∀ fuel n : ℕ, n < 2 ^ fuel →
      A4.modZModHom q m (powLoopF4 q (m : ℤ) x fuel n) = (A4.modZModHom q m x) ^ n := by
  intro fuel
  induction fuel with
  | zero =>
    intro n hn; have hn0 : n = 0 := by omega
    subst hn0; exact map_one (A4.modZModHom q m)
  | succ k ih =>
    intro n hn
    unfold powLoopF4
    split_ifs with h0 heven
    · subst h0; exact map_one (A4.modZModHom q m)
    · have hhalf : n / 2 < 2 ^ k := by omega
      rw [A4.modZModHom_mulModF4, ih (n / 2) hhalf, ← pow_add]
      congr 1; omega
    · have hhalf : n / 2 < 2 ^ k := by omega
      rw [A4.modZModHom_mulModF4, A4.modZModHom_mulModF4, ih (n / 2) hhalf, ← pow_add, ← pow_succ]
      congr 1; omega

lemma fermat_of_checkFermatAll {q : Quartic} {p exp : ℕ} [Fact p.Prime]
    (hchk : checkFermatAll q p exp = true) (hexp : 1 ≤ exp) (hdvd : exp - 1 ∣ p ^ 12 - 1)
    {x : A4 q ℤ} (hnd : ¬ ((p : ℤ) ∣ x.norm)) :
    A4.DvdInt (p : ℤ) (x ^ (p ^ 12 - 1) - 1) := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hu : IsUnit (A4.modZModHom q p x) := A4.isUnit_modZMod_of_not_dvd hnd
  rcases hu with ⟨u, hu⟩
  -- Reduce `x` to canonical representative `x₀ ∈ [0..p-1]^4`
  let a₀ : ℕ := (x.a % (p : ℤ)).toNat
  let b₀ : ℕ := (x.b % (p : ℤ)).toNat
  let c₀ : ℕ := (x.c % (p : ℤ)).toNat
  let d₀ : ℕ := (x.d % (p : ℤ)).toNat
  have ha_lt : a₀ < p := by
    have h1 := Int.emod_nonneg x.a (by omega : (p : ℤ) ≠ 0)
    have h2 := Int.emod_lt_of_pos x.a (by omega : (0 : ℤ) < p)
    omega
  have hb_lt : b₀ < p := by
    have h1 := Int.emod_nonneg x.b (by omega : (p : ℤ) ≠ 0)
    have h2 := Int.emod_lt_of_pos x.b (by omega : (0 : ℤ) < p)
    omega
  have hc_lt : c₀ < p := by
    have h1 := Int.emod_nonneg x.c (by omega : (p : ℤ) ≠ 0)
    have h2 := Int.emod_lt_of_pos x.c (by omega : (0 : ℤ) < p)
    omega
  have hd_lt : d₀ < p := by
    have h1 := Int.emod_nonneg x.d (by omega : (p : ℤ) ≠ 0)
    have h2 := Int.emod_lt_of_pos x.d (by omega : (0 : ℤ) < p)
    omega
  let x₀ : A4 q ℤ := ⟨a₀, b₀, c₀, d₀⟩
  have hx0_mod : A4.modZModHom q p x₀ = A4.modZModHom q p x := by
    apply A4.mk_eq <;>
      (dsimp [A4.modZModHom, A4.modZMod, x₀, a₀, b₀, c₀, d₀];
       rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega)), ZMod.intCast_mod])
  unfold checkFermatAll at hchk
  rw [List.all_eq_true] at hchk
  have h1 := hchk a₀ (List.mem_range.mpr ha_lt)
  rw [List.all_eq_true] at h1
  have h2 := h1 b₀ (List.mem_range.mpr hb_lt)
  rw [List.all_eq_true] at h2
  have h3 := h2 c₀ (List.mem_range.mpr hc_lt)
  rw [List.all_eq_true] at h3
  have h4 := h3 d₀ (List.mem_range.mpr hd_lt)
  simp only [beq_iff_eq] at h4
  have hpow_eq : (A4.modZModHom q p x) ^ exp = A4.modZModHom q p x := by
    rw [← hx0_mod]
    have hlt : exp < 2 ^ (exp.log2 + 1) := by
      rw [Nat.log2_eq_log_two]; exact Nat.lt_pow_succ_log_self (by decide : 1 < 2) exp
    rw [← A4.modZModHom_powLoopF4 p x₀ (exp.log2 + 1) exp hlt, h4]
  have hpow1 : (A4.modZModHom q p x) ^ (exp - 1) = 1 := by
    rw [← hu] at hpow_eq ⊢
    have h1 : (u : A4 q (ZMod p)) ^ exp = (u : A4 q (ZMod p)) ^ (exp - 1) * (u : A4 q (ZMod p)) := by
      rw [← pow_succ]; congr 1; omega
    rw [h1] at hpow_eq
    have := congrArg (· * (↑u⁻¹ : A4 q (ZMod p))) hpow_eq
    simpa [mul_assoc] using this
  rcases hdvd with ⟨q', hq'⟩
  have hpow12 : A4.modZModHom q p (x ^ (p ^ 12 - 1) - 1) = 0 := by
    rw [map_sub, map_pow, map_one, hq', pow_mul, hpow1, one_pow, sub_self]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (congrArg A4.a hpow12)
  · exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (congrArg A4.b hpow12)
  · exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (congrArg A4.c hpow12)
  · exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (congrArg A4.d hpow12)

lemma fermat_A_3 {x : A4 qA ℤ} (hnd : ¬ ((3 : ℤ) ∣ x.norm)) :
    A4.DvdInt 3 (x ^ (3 ^ 12 - 1) - 1) := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  exact fermat_of_checkFermatAll fermat_A_3_check (by decide) (by decide) hnd

lemma fermat_C_3 {x : A4 qC ℤ} (hnd : ¬ ((3 : ℤ) ∣ x.norm)) :
    A4.DvdInt 3 (x ^ (3 ^ 12 - 1) - 1) := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  exact fermat_of_checkFermatAll fermat_C_3_check (by decide) (by decide) hnd

lemma fermat_B_5 {x : A4 qB ℤ} (hnd : ¬ ((5 : ℤ) ∣ x.norm)) :
    A4.DvdInt 5 (x ^ (5 ^ 12 - 1) - 1) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact fermat_of_checkFermatAll fermat_B_5_check (by decide) (by decide) hnd

lemma fermat_B_13 {x : A4 qB ℤ} (hnd : ¬ ((13 : ℤ) ∣ x.norm)) :
    A4.DvdInt 13 (x ^ (13 ^ 12 - 1) - 1) := by
  have : Fact (Nat.Prime 13) := ⟨by decide⟩
  set g : (ZMod 13)[X] := X ^ 3 + X ^ 2 + C (10 : ZMod 13) * X + C (2 : ZMod 13)
  have hg_mon : g.Monic := by dsimp only [g]; monicity!
  have hg_deg : g.natDegree = 3 := by dsimp only [g]; compute_degree!
  have hg_irred : Irreducible g := cubic_irred_mod13
  let mk := Ideal.Quotient.mk (Ideal.span ({g} : Set (ZMod 13)[X]))
  -- Ring hom `A4 qB (ZMod 13) →+* ZMod 13` via `z ↦ 1`
  have h1 : (1 : ZMod 13) ^ 4 + ((-4 : ℤ) : ZMod 13) * 1 ^ 2 +
      ((-8 : ℤ) : ZMod 13) * 1 + ((-2 : ℤ) : ZMod 13) = 0 := by
    have : ((-13 : ℤ) : ZMod 13) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd (-13) 13).mpr (by decide)
    have heq : (1 : ZMod 13) ^ 4 + ((-4 : ℤ) : ZMod 13) * 1 ^ 2 +
        ((-8 : ℤ) : ZMod 13) * 1 + ((-2 : ℤ) : ZMod 13) = ((-13 : ℤ) : ZMod 13) := by
      push_cast; ring
    rw [heq, this]
  let φ₁ : A4 qB (ZMod 13) →+* ZMod 13 := A4.embed (RingHom.id (ZMod 13)) 1 h1
  -- Ring hom `A4 qB (ZMod 13) →+* (ZMod 13)[X] ⧸ Ideal.span {g}` via `z ↦ mk X`
  have hX : (mk X) ^ 4 + (mk.comp Polynomial.C) ((-4 : ℤ) : ZMod 13) * (mk X) ^ 2 +
      (mk.comp Polynomial.C) ((-8 : ℤ) : ZMod 13) * (mk X) +
      (mk.comp Polynomial.C) ((-2 : ℤ) : ZMod 13) = 0 := by
    have hpoly : (X ^ 4 + C ((-4 : ℤ) : ZMod 13) * X ^ 2 + C ((-8 : ℤ) : ZMod 13) * X +
        C ((-2 : ℤ) : ZMod 13) : (ZMod 13)[X]) = (X - 1) * g := by
      have hc1 : C (10 : ZMod 13) - (1 : (ZMod 13)[X]) = C ((-4 : ℤ) : ZMod 13) := by
        rw [← C_1, ← map_sub]; congr 1
      have hc2 : C (2 : ZMod 13) - C (10 : ZMod 13) = C ((-8 : ℤ) : ZMod 13) := by
        rw [← map_sub]; congr 1
      have hc3 : -(C (2 : ZMod 13)) = C ((-2 : ℤ) : ZMod 13) := by
        rw [← map_neg]; congr 1
      dsimp only [g]
      calc X ^ 4 + C ((-4 : ℤ) : ZMod 13) * X ^ 2 + C ((-8 : ℤ) : ZMod 13) * X + C ((-2 : ℤ) : ZMod 13)
          = X ^ 4 + (C 10 - 1) * X ^ 2 + (C 2 - C 10) * X + (-C 2) := by rw [hc1, hc2, hc3]
        _ = (X - 1) * (X ^ 3 + X ^ 2 + C 10 * X + C 2) := by ring
    have h0 : mk (X ^ 4 + C ((-4 : ℤ) : ZMod 13) * X ^ 2 + C ((-8 : ℤ) : ZMod 13) * X +
        C ((-2 : ℤ) : ZMod 13)) = 0 := by
      rw [hpoly, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
      exact ⟨X - 1, by ring⟩
    simp only [map_add, map_mul, map_pow] at h0
    simpa [RingHom.comp_apply] using h0
  let φ₂ : A4 qB (ZMod 13) →+* ((ZMod 13)[X] ⧸ Ideal.span ({g} : Set (ZMod 13)[X])) :=
    A4.embed (mk.comp Polynomial.C) (mk X) hX
  -- Check `(φ₁, φ₂)` is injective
  have hinj : ∀ y : A4 qB (ZMod 13), φ₁ y = 0 → φ₂ y = 0 → y = 0 := by
    intro y h1y h2y
    set P : (ZMod 13)[X] := C y.a + C y.b * X + C y.c * X ^ 2 + C y.d * X ^ 3
    have hP_deg : P.natDegree ≤ 3 := by dsimp only [P]; compute_degree!
    have hP1 : P.eval 1 = 0 := by
      simpa [P, φ₁, A4.embed] using h1y
    have hPg : g ∣ P := by
      have : mk P = 0 := by simpa [P, φ₂, A4.embed, map_add, map_mul, map_pow] using h2y
      exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp this)
    rcases hPg with ⟨Q, hQ⟩
    have hQ1 : Q.eval 1 = 0 := by
      have h1' := congrArg (Polynomial.eval (1 : ZMod 13)) hQ
      rw [hP1, Polynomial.eval_mul] at h1'
      have hg1 : g.eval (1 : ZMod 13) ≠ 0 := by
        have h13 : ((13 : ℤ) : ZMod 13) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd 13 13).mpr (by decide)
        have h14 : (1 : ZMod 13) ^ 3 + (1 : ZMod 13) ^ 2 + 10 * (1 : ZMod 13) + 2 = 1 := by
          have : (1 : ZMod 13) ^ 3 + (1 : ZMod 13) ^ 2 + 10 * (1 : ZMod 13) + 2 = ((13 : ℤ) : ZMod 13) + 1 := by
            push_cast; ring
          rw [this, h13, zero_add]
        have : g.eval (1 : ZMod 13) = 1 := by
          dsimp only [g]
          simpa [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
            Polynomial.eval_X, Polynomial.eval_C] using h14
        rw [this]; exact one_ne_zero
      exact (mul_eq_zero.mp h1'.symm).resolve_left hg1
    have hQ0 : Q = 0 := by
      by_contra hQne
      have hQdeg : Q.natDegree = 0 := by
        have hsum : g.natDegree + Q.natDegree = P.natDegree := by
          rw [← Polynomial.natDegree_mul hg_mon.ne_zero hQne, ← hQ]
        omega
      rw [Polynomial.eq_C_of_natDegree_eq_zero hQdeg] at hQ1 hQne
      simp at hQ1
      exact hQne (by rw [hQ1, map_zero])
    have hP0 : P = 0 := by rw [hQ, hQ0, mul_zero]
    apply A4.mk_eq
    · have := congrArg (fun p : (ZMod 13)[X] => p.coeff 0) hP0; simpa [P] using this
    · have := congrArg (fun p : (ZMod 13)[X] => p.coeff 1) hP0; simpa [P] using this
    · have := congrArg (fun p : (ZMod 13)[X] => p.coeff 2) hP0; simpa [P] using this
    · have := congrArg (fun p : (ZMod 13)[X] => p.coeff 3) hP0; simpa [P] using this
  have hu : IsUnit (A4.modZModHom qB 13 x) := A4.isUnit_modZMod_of_not_dvd hnd
  have hφ1_ne : φ₁ (A4.modZModHom qB 13 x) ≠ 0 := (hu.map φ₁).ne_zero
  have hφ2_ne : φ₂ (A4.modZModHom qB 13 x) ≠ 0 := by
    have hmax : (Ideal.span ({g} : Set (ZMod 13)[X])).IsMaximal :=
      PrincipalIdealRing.isMaximal_of_irreducible hg_irred
    letI : Field ((ZMod 13)[X] ⧸ Ideal.span ({g} : Set (ZMod 13)[X])) :=
      Ideal.Quotient.field (Ideal.span {g})
    exact (hu.map φ₂).ne_zero
  have h1_pow : (φ₁ (A4.modZModHom qB 13 x)) ^ (13 ^ 3 - 1) = 1 := by
    have h12 : (φ₁ (A4.modZModHom qB 13 x)) ^ 12 = 1 := ZMod.pow_card_sub_one_eq_one hφ1_ne
    rw [show (13 ^ 3 - 1 : ℕ) = 12 * 183 by decide, pow_mul, h12, one_pow]
  have h2_pow : (φ₂ (A4.modZModHom qB 13 x)) ^ (13 ^ 3 - 1) = 1 :=
    zmod13_cubic_pow g hg_mon hg_deg hg_irred _ hφ2_ne
  have hpow2196 : (A4.modZModHom qB 13 x) ^ (13 ^ 3 - 1) = 1 := by
    have hsub := hinj ((A4.modZModHom qB 13 x) ^ (13 ^ 3 - 1) - 1)
      (by rw [map_sub, map_pow, map_one, h1_pow, sub_self])
      (by rw [map_sub, map_pow, map_one, h2_pow, sub_self])
    exact sub_eq_zero.mp hsub
  have hpow12 : A4.modZModHom qB 13 (x ^ (13 ^ 12 - 1) - 1) = 0 := by
    rw [map_sub, map_pow, map_one,
        show (13 ^ 12 - 1 : ℕ) = (13 ^ 3 - 1) * 10609328380 by decide,
        pow_mul, hpow2196, one_pow, sub_self]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (congrArg A4.a hpow12)
  · exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (congrArg A4.b hpow12)
  · exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (congrArg A4.c hpow12)
  · exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (congrArg A4.d hpow12)




/-! ## Unified Unit-Rank Lemma for Fields A, B, C -/

structure OrderUnit (q : Quartic) (InO : A4 q ℚ → Prop) where
  u : (A4 q ℚ)ˣ
  hmem : InO u.val
  hinv : InO u⁻¹.val
  hnorm : |u.val.norm| = 1

lemma OrderUnit.ext_val {q : Quartic} {InO : A4 q ℚ → Prop} {x y : OrderUnit q InO}
    (h : x.u = y.u) : x = y := by
  cases x; cases y; simp only at h; subst h; rfl

def orderUnitCommGroup (q : Quartic) (InO : A4 q ℚ → Prop)
    (hO1 : InO 1) (hOmul : ∀ x y, InO x → InO y → InO (x * y)) :
    CommGroup (OrderUnit q InO) where
  one := ⟨1, hO1, hO1, by
    have h1 : (1 : A4 q ℚ).norm = 1 := by
      unfold A4.norm; convert Matrix.det_one (n := Fin 4) (R := ℚ)
      ext i j; fin_cases i <;> fin_cases j <;> simp [A4.mulMat, A4.timesZ, A4.vec]
    rw [Units.val_one, h1]; norm_num⟩
  mul x y := ⟨x.u * y.u, hOmul _ _ x.hmem y.hmem,
    by rw [mul_inv_rev]; exact hOmul _ _ y.hinv x.hinv,
    by change |(x.u.val * y.u.val).norm| = 1
       rw [A4.norm_mul, abs_mul, x.hnorm, y.hnorm, mul_one]⟩
  inv x := ⟨x.u⁻¹, x.hinv, by simpa using x.hmem, by
    have h1 : (x.u.val * x.u⁻¹.val).norm = 1 := by
      have : x.u.val * x.u⁻¹.val = 1 := Units.mul_inv x.u
      rw [this]; unfold A4.norm; convert Matrix.det_one (n := Fin 4) (R := ℚ)
      ext i j; fin_cases i <;> fin_cases j <;> simp [A4.mulMat, A4.timesZ, A4.vec]
    rw [A4.norm_mul] at h1
    have h2 : |x.u.val.norm| * |x.u⁻¹.val.norm| = 1 := by
      rw [← abs_mul, h1]; norm_num
    rw [x.hnorm, one_mul] at h2
    exact h2⟩
  mul_assoc x y z := OrderUnit.ext_val (mul_assoc _ _ _)
  one_mul x := OrderUnit.ext_val (one_mul _)
  mul_one x := OrderUnit.ext_val (mul_one _)
  inv_mul_cancel x := OrderUnit.ext_val (inv_mul_cancel _)
  mul_comm x y := OrderUnit.ext_val (mul_comm _ _)

lemma unit_relation_of_order {q : Quartic} (InO : A4 q ℚ → Prop)
    (hO1 : InO 1) (hOmul : ∀ x y, InO x → InO y → InO (x * y))
    (hOlat : ∀ x, InO x → ∃ a b c d : ℤ, x = ⟨(a : ℚ) / 4, (b : ℚ) / 4, (c : ℚ) / 4, (d : ℚ) / 4⟩)
    (hirred : Irreducible (X ^ 4 + C (q.q₂ : ℚ) * X ^ 2 + C (q.q₁ : ℚ) * X + C (q.q₀ : ℚ) : ℚ[X]))
    (hdisc : 4 * (12 * (q.q₀ : ℝ) + (q.q₂ : ℝ) ^ 2) ^ 3 -
      (72 * (q.q₂ : ℝ) * (q.q₀ : ℝ) - 27 * (q.q₁ : ℝ) ^ 2 - 2 * (q.q₂ : ℝ) ^ 3) ^ 2 < 0)
    (U V W : OrderUnit q InO) :
    ∃ a b c : ℤ, Int.gcd a (Int.gcd b c) = 1 ∧
      U.u ^ (2 * a) * V.u ^ (2 * b) * W.u ^ (2 * c) = 1 := by
  letI : CommGroup (OrderUnit q InO) := orderUnitCommGroup q InO hO1 hOmul
  classical
  obtain ⟨α, β, ρ, hρ_im, hfac⟩ := quartic_roots_of_neg_disc (q.q₂ : ℝ) (q.q₁ : ℝ) (q.q₀ : ℝ) (by
    intro r₁ r₂ r₃ r₄ hf
    have hd := depressed_quartic_disc_eq (q.q₂ : ℝ) (q.q₁ : ℝ) (q.q₀ : ℝ) r₁ r₂ r₃ r₄ hf
    have hre := congrArg Complex.re hd
    have hre_rhs : (4 * (12 * ((q.q₀ : ℝ) : ℂ) + ((q.q₂ : ℝ) : ℂ) ^ 2) ^ 3 -
        (72 * ((q.q₂ : ℝ) : ℂ) * ((q.q₀ : ℝ) : ℂ) - 27 * ((q.q₁ : ℝ) : ℂ) ^ 2 -
          2 * ((q.q₂ : ℝ) : ℂ) ^ 3) ^ 2).re =
        4 * (12 * (q.q₀ : ℝ) + (q.q₂ : ℝ) ^ 2) ^ 3 -
        (72 * (q.q₂ : ℝ) * (q.q₀ : ℝ) - 27 * (q.q₁ : ℝ) ^ 2 - 2 * (q.q₂ : ℝ) ^ 3) ^ 2 := by
      have : ((4 * (12 * (q.q₀ : ℝ) + (q.q₂ : ℝ) ^ 2) ^ 3 -
        (72 * (q.q₂ : ℝ) * (q.q₀ : ℝ) - 27 * (q.q₁ : ℝ) ^ 2 - 2 * (q.q₂ : ℝ) ^ 3) ^ 2 : ℝ) : ℂ) =
        4 * (12 * ((q.q₀ : ℝ) : ℂ) + ((q.q₂ : ℝ) : ℂ) ^ 2) ^ 3 -
        (72 * ((q.q₂ : ℝ) : ℂ) * ((q.q₀ : ℝ) : ℂ) - 27 * ((q.q₁ : ℝ) : ℂ) ^ 2 -
          2 * ((q.q₂ : ℝ) : ℂ) ^ 3) ^ 2 := by push_cast; rfl
      rw [← this, Complex.ofReal_re]
    rw [hre_rhs] at hre
    have h27 : (27 * ((r₁ - r₂) * (r₁ - r₃) * (r₁ - r₄) * (r₂ - r₃) * (r₂ - r₄) * (r₃ - r₄)) ^ 2).re =
        27 * (((r₁ - r₂) * (r₁ - r₃) * (r₁ - r₄) * (r₂ - r₃) * (r₂ - r₄) * (r₃ - r₄)) ^ 2).re := by
      simpa using Complex.re_ofReal_mul 27 _
    linarith)
  have hroot_eval : ∀ z : ℂ, (z = α ∨ z = β ∨ z = ρ ∨ z = starRingEnd ℂ ρ) →
      z ^ 4 + (q.q₂ : ℂ) * z ^ 2 + (q.q₁ : ℂ) * z + (q.q₀ : ℂ) = 0 := by
    intro z hz
    have h1 := congrArg (Polynomial.eval z) hfac
    have hL : Polynomial.eval z ((X - C (α : ℂ)) * (X - C (β : ℂ)) * (X - C ρ) * (X - C (starRingEnd ℂ ρ))) = 0 := by
      simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      rcases hz with rfl | rfl | rfl | rfl <;> ring
    rw [hL] at h1
    simpa [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
           Polynomial.eval_C] using h1.symm
  have hα_root : α ^ 4 + (q.q₂ : ℝ) * α ^ 2 + (q.q₁ : ℝ) * α + (q.q₀ : ℝ) = 0 := by
    apply Complex.ofReal_injective
    simpa using hroot_eval α (Or.inl rfl)
  have hβ_root : β ^ 4 + (q.q₂ : ℝ) * β ^ 2 + (q.q₁ : ℝ) * β + (q.q₀ : ℝ) = 0 := by
    apply Complex.ofReal_injective
    simpa using hroot_eval β (Or.inr (Or.inl rfl))
  let r : Fin 4 → ℂ := ![(α : ℂ), (β : ℂ), ρ, starRingEnd ℂ ρ]
  have hr_root : ∀ i, r i ^ 4 + (q.q₂ : ℂ) * r i ^ 2 + (q.q₁ : ℂ) * r i + (q.q₀ : ℂ) = 0 := by
    intro i; fin_cases i
    · exact hroot_eval _ (Or.inl rfl)
    · exact hroot_eval _ (Or.inr (Or.inl rfl))
    · exact hroot_eval _ (Or.inr (Or.inr (Or.inl rfl)))
    · exact hroot_eval _ (Or.inr (Or.inr (Or.inr rfl)))
  have hr_inj : Function.Injective r := by
    have hdisc_ne : ((α : ℂ) - β) * ((α : ℂ) - ρ) * ((α : ℂ) - starRingEnd ℂ ρ) *
        ((β : ℂ) - ρ) * ((β : ℂ) - starRingEnd ℂ ρ) * (ρ - starRingEnd ℂ ρ) ≠ 0 := by
      intro h0
      have hd := depressed_quartic_disc_eq (q.q₂ : ℝ) (q.q₁ : ℝ) (q.q₀ : ℝ) α β ρ (starRingEnd ℂ ρ) hfac
      rw [h0] at hd; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] at hd
      have hre := congrArg Complex.re hd
      have hre_rhs : (4 * (12 * ((q.q₀ : ℝ) : ℂ) + ((q.q₂ : ℝ) : ℂ) ^ 2) ^ 3 -
          (72 * ((q.q₂ : ℝ) : ℂ) * ((q.q₀ : ℝ) : ℂ) - 27 * ((q.q₁ : ℝ) : ℂ) ^ 2 -
            2 * ((q.q₂ : ℝ) : ℂ) ^ 3) ^ 2).re =
          4 * (12 * (q.q₀ : ℝ) + (q.q₂ : ℝ) ^ 2) ^ 3 -
          (72 * (q.q₂ : ℝ) * (q.q₀ : ℝ) - 27 * (q.q₁ : ℝ) ^ 2 - 2 * (q.q₂ : ℝ) ^ 3) ^ 2 := by
        have : ((4 * (12 * (q.q₀ : ℝ) + (q.q₂ : ℝ) ^ 2) ^ 3 -
          (72 * (q.q₂ : ℝ) * (q.q₀ : ℝ) - 27 * (q.q₁ : ℝ) ^ 2 - 2 * (q.q₂ : ℝ) ^ 3) ^ 2 : ℝ) : ℂ) =
          4 * (12 * ((q.q₀ : ℝ) : ℂ) + ((q.q₂ : ℝ) : ℂ) ^ 2) ^ 3 -
          (72 * ((q.q₂ : ℝ) : ℂ) * ((q.q₀ : ℝ) : ℂ) - 27 * ((q.q₁ : ℝ) : ℂ) ^ 2 -
            2 * ((q.q₂ : ℝ) : ℂ) ^ 3) ^ 2 := by push_cast; rfl
        rw [← this, Complex.ofReal_re]
      rw [hre_rhs] at hre; simp at hre; linarith
    intro i j hij
    have hne23 : ρ ≠ starRingEnd ℂ ρ := fun h => by
      have := congrArg Complex.im h; simp at this; linarith
    fin_cases i <;> fin_cases j <;> dsimp [r] at hij ⊢ <;>
      (try rfl) <;>
      (try exact absurd hij hne23) <;>
      (try exact absurd hij.symm hne23) <;>
      (exfalso; apply hdisc_ne; first | (rw [hij]; ring) | (rw [← hij]; ring))
  let emb1 : A4 q ℚ →+* ℝ := A4.embed (Rat.castHom ℝ) α hα_root
  let emb2 : A4 q ℚ →+* ℝ := A4.embed (Rat.castHom ℝ) β hβ_root
  let φ₁ : OrderUnit q InO →* ℝ :=
    { toFun := fun x => emb1 x.u.val
      map_one' := map_one emb1
      map_mul' := fun x y => map_mul emb1 x.u.val y.u.val }
  let φ₂ : OrderUnit q InO →* ℝ :=
    { toFun := fun x => emb2 x.u.val
      map_one' := map_one emb2
      map_mul' := fun x y => map_mul emb2 x.u.val y.u.val }
  have hφ₁_inj : Function.Injective φ₁ := by
    intro x y hxy
    apply OrderUnit.ext_val
    apply Units.ext
    have h0 : emb1 (x.u.val - y.u.val) = 0 := by rw [map_sub, sub_eq_zero]; exact hxy
    have hcoords := embedR_eq_zero_iff q.q₂ q.q₁ q.q₀ α hirred hα_root
      (x.u.val.a - y.u.val.a) (x.u.val.b - y.u.val.b) (x.u.val.c - y.u.val.c) (x.u.val.d - y.u.val.d)
      (by simpa [emb1, A4.embed] using h0)
    apply A4.mk_eq <;> exact sub_eq_zero.mp (by tauto)
  have hφ₁_ne : ∀ x : OrderUnit q InO, φ₁ x ≠ 0 := fun x => by
    have hu : IsUnit (emb1 x.u.val) := (Units.isUnit x.u).map emb1
    exact hu.ne_zero
  have hφ₂_ne : ∀ x : OrderUnit q InO, φ₂ x ≠ 0 := fun x => by
    have hu : IsUnit (emb2 x.u.val) := (Units.isUnit x.u).map emb2
    exact hu.ne_zero
  obtain ⟨S_A4, hS_A4⟩ := bounded_lat4_finite r hr_root hr_inj (Real.exp 1)
  let S : Finset (OrderUnit q InO) :=
    S_A4.attach.biUnion fun s =>
      if h : ∃ x : OrderUnit q InO, x.u.val = s.1 then {Classical.choose h} else ∅
  have hbox : ∀ x : OrderUnit q InO,
      |Real.log (|φ₁ x|)| ≤ 1 → |Real.log (|φ₂ x|)| ≤ 1 → x ∈ S := by
    intro x h1 h2
    have hnorm_eq := A4.norm_eq_prod_roots r hr_root hr_inj x.u.val
    have he0 : A4.embed (Rat.castHom ℂ) (r 0) (hr_root 0) x.u.val = ((φ₁ x : ℝ) : ℂ) := by
      simp [r, φ₁, emb1, A4.embed]
    have he1 : A4.embed (Rat.castHom ℂ) (r 1) (hr_root 1) x.u.val = ((φ₂ x : ℝ) : ℂ) := by
      simp [r, φ₂, emb2, A4.embed]
    have he3 : A4.embed (Rat.castHom ℂ) (r 3) (hr_root 3) x.u.val =
        starRingEnd ℂ (A4.embed (Rat.castHom ℂ) (r 2) (hr_root 2) x.u.val) := by
      simp [r, A4.embed]
    have hprod_c : ((x.u.val.norm : ℚ) : ℂ) =
        ((φ₁ x : ℝ) : ℂ) * ((φ₂ x : ℝ) : ℂ) *
        ((Complex.normSq (A4.embed (Rat.castHom ℂ) (r 2) (hr_root 2) x.u.val) : ℝ) : ℂ) := by
      rw [hnorm_eq, Fin.prod_univ_four, he0, he1, he3, mul_assoc, Complex.mul_conj]
    have hprod_r : |φ₁ x| * |φ₂ x| * Complex.normSq (A4.embed (Rat.castHom ℂ) (r 2) (hr_root 2) x.u.val) = 1 := by
      have hre : (x.u.val.norm : ℝ) =
          φ₁ x * φ₂ x * Complex.normSq (A4.embed (Rat.castHom ℂ) (r 2) (hr_root 2) x.u.val) := by
        apply Complex.ofReal_injective; simpa using hprod_c
      have habs : |(x.u.val.norm : ℝ)| = 1 := by exact_mod_cast x.hnorm
      rw [hre, abs_mul, abs_mul, abs_of_nonneg (Complex.normSq_nonneg _)] at habs
      exact habs
    have hbd := box_bounds_of_log_le_one (hφ₁_ne x) (hφ₂_ne x) (Complex.normSq_nonneg _) hprod_r h1 h2
    have hx_in_S4 : x.u.val ∈ S_A4 := by
      apply hS_A4 x.u.val (hOlat x.u.val x.hmem)
      intro i; fin_cases i
      · change Complex.normSq (A4.embed (Rat.castHom ℂ) (r 0) (hr_root 0) x.u.val) ≤ _
        rw [he0, Complex.normSq_ofReal]; simpa [sq] using hbd.1
      · change Complex.normSq (A4.embed (Rat.castHom ℂ) (r 1) (hr_root 1) x.u.val) ≤ _
        rw [he1, Complex.normSq_ofReal]; simpa [sq] using hbd.2.1
      · exact hbd.2.2
      · change Complex.normSq (A4.embed (Rat.castHom ℂ) (r 3) (hr_root 3) x.u.val) ≤ _
        rw [he3, Complex.normSq_conj]; exact hbd.2.2
    simp only [S, Finset.mem_biUnion, Finset.mem_attach, true_and]
    refine ⟨⟨x.u.val, hx_in_S4⟩, ?_⟩
    have hex : ∃ y : OrderUnit q InO, y.u.val = x.u.val := ⟨x, rfl⟩
    simp only [hex, ↓reduceDIte, Finset.mem_singleton]
    exact OrderUnit.ext_val (Units.ext (Classical.choose_spec hex).symm)
  obtain ⟨a, b, c, hgcd, hrel⟩ := unit_rank_le_two φ₁ φ₂ hφ₁_inj hφ₁_ne hφ₂_ne S hbox U V W
  refine ⟨a, b, c, hgcd, ?_⟩
  have hval := congrArg OrderUnit.u hrel
  have hmul_u : ∀ x y : OrderUnit q InO, (x * y).u = x.u * y.u := fun _ _ => rfl
  have hone_u : (1 : OrderUnit q InO).u = 1 := rfl
  have hpow_nat : ∀ (x : OrderUnit q InO) (k : ℕ), (x ^ k).u = x.u ^ k := by
    intro x k; induction k with
    | zero => exact hone_u
    | succ k ih => rw [pow_succ, pow_succ, hmul_u, ih]
  have hpow_u : ∀ (x : OrderUnit q InO) (n : ℤ), (x ^ n).u = x.u ^ n := by
    intro x n
    cases n with
    | ofNat k => exact hpow_nat x k
    | negSucc k =>
      simp only [zpow_negSucc]
      change ((x ^ (k + 1)).u)⁻¹ = (x.u ^ (k + 1))⁻¹
      rw [hpow_nat]
  simpa [hmul_u, hone_u, hpow_u] using hval


/-! ## Annihilation `L_j · D_j(W) = 0` and Unified Isolation Contradiction `Δ = 0` -/

lemma A4.modZModHom_eq_one_of_dvdInt {q : Quartic} {m : ℕ} {x : A4 q ℤ}
    (h : A4.DvdInt (m : ℤ) (x - 1)) : A4.modZModHom q m x = 1 := by
  apply A4.mk_eq
  · dsimp [A4.modZModHom, A4.modZMod]
    rw [← sub_eq_zero, ← Int.cast_one, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]; exact h.1
  · dsimp [A4.modZModHom, A4.modZMod]; exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (by simpa using h.2.1)
  · dsimp [A4.modZModHom, A4.modZMod]; exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (by simpa using h.2.2.1)
  · dsimp [A4.modZModHom, A4.modZMod]; exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (by simpa using h.2.2.2)

lemma digitJ_pow {q : Quartic} {p e j : ℕ} (hp : p.Prime) (hodd : 2 < p)
    {x : A4 q ℤ} (hx : A4.DvdInt (p : ℤ) (x ^ e - 1)) (n : ℕ) :
    (digitJ p e j (x ^ n)).b = (n : ZMod (p ^ j)) * (digitJ p e j x).b ∧
    (digitJ p e j (x ^ n)).c = (n : ZMod (p ^ j)) * (digitJ p e j x).c ∧
    (digitJ p e j (x ^ n)).d = (n : ZMod (p ^ j)) * (digitJ p e j x).d := by
  induction n with
  | zero =>
    unfold digitJ; simp
  | succ k ih =>
    have hxk : A4.DvdInt (p : ℤ) ((x ^ k) ^ e - 1) := by
      have h1 : (x ^ k) ^ e = (x ^ e) ^ k := by rw [← pow_mul, ← pow_mul, mul_comm]
      rw [h1]
      have hmod : A4.modZModHom q p (x ^ e) = 1 := A4.modZModHom_eq_one_of_dvdInt hx
      have hpow : A4.modZModHom q p ((x ^ e) ^ k - 1) = 0 := by
        rw [map_sub, map_pow, map_one, hmod, one_pow, sub_self]
      exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (congrArg A4.a hpow),
             (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (congrArg A4.b hpow),
             (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (congrArg A4.c hpow),
             (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (congrArg A4.d hpow)⟩
    rw [pow_succ, digitJ_mul hp hodd hxk hx]
    simp only [A4.add_b, A4.add_c, A4.add_d, Nat.cast_succ]
    rw [ih.1, ih.2.1, ih.2.2]
    refine ⟨by ring, by ring, by ring⟩

lemma digitJ_dvdInt_of_not_dvd_scalar {q : Quartic} {p : ℕ} [Fact p.Prime] {s : ℤ}
    (hs : ¬ ((p : ℤ) ∣ s)) :
    A4.DvdInt (p : ℤ) ((A4.scalar s : A4 q ℤ) ^ (p ^ 12 - 1) - 1) := by
  have hs_ne : (s : ZMod p) ≠ 0 := fun h0 => hs ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0)
  have hferm : (s : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hs_ne
  have hdvd : p - 1 ∣ p ^ 12 - 1 := by
    have h1 : p - 1 ∣ p ^ 12 - 1 ^ 12 := Nat.sub_dvd_pow_sub_pow p 1 12
    simpa using h1
  rcases hdvd with ⟨k, hk⟩
  have h12 : (s : ZMod p) ^ (p ^ 12 - 1) = 1 := by rw [hk, pow_mul, hferm, one_pow]
  have hd : (p : ℤ) ∣ s ^ (p ^ 12 - 1) - 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast; rw [h12, sub_self]
  rw [A4.scalar_pow]
  exact ⟨hd, by simp [A4.scalar], by simp [A4.scalar], by simp [A4.scalar]⟩

lemma digitJ_reduce_le {q : Quartic} {p e : ℕ} (hp : p.Prime) (hodd : 2 < p)
    {x : A4 q ℤ} (hx : A4.DvdInt (p : ℤ) (x ^ e - 1)) :
    ∀ {d j : ℕ} (hdj : d ≤ j),
      let f := ZMod.castHom (Nat.pow_dvd_pow p hdj) (ZMod (p ^ d))
      f (digitJ p e j x).b = (digitJ p e d x).b ∧
      f (digitJ p e j x).c = (digitJ p e d x).c ∧
      f (digitJ p e j x).d = (digitJ p e d x).d := by
  intro d j hdj
  induction hdj with
  | refl =>
    intro f; refine ⟨by simp [f], by simp [f], by simp [f]⟩
  | @step m hdm ih =>
    intro f
    have hstep := digitJ_reduce_step hp hodd (k := m) hx
    have hcomp : ZMod.castHom (Nat.pow_dvd_pow p (Nat.le_succ_of_le hdm)) (ZMod (p ^ d)) =
        (ZMod.castHom (Nat.pow_dvd_pow p hdm) (ZMod (p ^ d))).comp
          (ZMod.castHom (Nat.pow_dvd_pow p (Nat.le_succ m)) (ZMod (p ^ m))) := by
      ext; simp
    dsimp only [f]
    rw [hcomp]
    simp only [RingHom.comp_apply, hstep.1, hstep.2.1, hstep.2.2]
    exact ih

/-- Normal vector `L_j = D_j(U) × D_j(V)` annihilates `D_j(W)` in `ZMod (p^j)` for all `j ≥ 1`. -/
lemma normal_annihilates_W {q : Quartic} {p : ℕ} [Fact p.Prime] (hodd : 2 < p)
    {U V W : A4 q ℤ} {s : ℤ} (hs : ¬ ((p : ℤ) ∣ s)) (hs_ne : s ≠ 0)
    (hU : A4.DvdInt (p : ℤ) (U ^ (p ^ 12 - 1) - 1))
    (hV : A4.DvdInt (p : ℤ) (V ^ (p ^ 12 - 1) - 1))
    (hW : A4.DvdInt (p : ℤ) (W ^ (p ^ 12 - 1) - 1))
    (hL1_ne :
      let u1 := digitJ p (p ^ 12 - 1) 1 U
      let v1 := digitJ p (p ^ 12 - 1) 1 V
      u1.c * v1.d - u1.d * v1.c ≠ 0 ∨ u1.d * v1.b - u1.b * v1.d ≠ 0 ∨
      u1.b * v1.c - u1.c * v1.b ≠ 0)
    (a b c : ℤ) (hgcd : Int.gcd a (Int.gcd b c) = 1)
    (hrel_pos : ∃ (a1 a2 b1 b2 c1 c2 m1 m2 : ℕ),
      (a1 : ℤ) - (a2 : ℤ) = 2 * a ∧ (b1 : ℤ) - (b2 : ℤ) = 2 * b ∧ (c1 : ℤ) - (c2 : ℤ) = 2 * c ∧
      (A4.scalar s : A4 q ℤ) ^ m1 * U ^ a1 * V ^ b1 * W ^ c1 =
      (A4.scalar s : A4 q ℤ) ^ m2 * U ^ a2 * V ^ b2 * W ^ c2) :
    ∀ j : ℕ, 1 ≤ j →
      let u := digitJ p (p ^ 12 - 1) j U
      let v := digitJ p (p ^ 12 - 1) j V
      let w := digitJ p (p ^ 12 - 1) j W
      (u.c * v.d - u.d * v.c) * w.b + (u.d * v.b - u.b * v.d) * w.c +
        (u.b * v.c - u.c * v.b) * w.d = 0 := by
  have hp : p.Prime := Fact.out
  set e : ℕ := p ^ 12 - 1
  obtain ⟨a1, a2, b1, b2, c1, c2, m1, m2, ha_eq, hb_eq, hc_eq, hmul_eq⟩ := hrel_pos
  have hS : A4.DvdInt (p : ℤ) ((A4.scalar s : A4 q ℤ) ^ e - 1) :=
    digitJ_dvdInt_of_not_dvd_scalar hs
  have hpow_dvd : ∀ (x : A4 q ℤ) (n : ℕ), A4.DvdInt (p : ℤ) (x ^ e - 1) →
      A4.DvdInt (p : ℤ) ((x ^ n) ^ e - 1) := by
    intro x n hx
    have h1 : (x ^ n) ^ e = (x ^ e) ^ n := by rw [← pow_mul, ← pow_mul, mul_comm]
    rw [h1]
    have hmod : A4.modZModHom q p (x ^ e) = 1 := A4.modZModHom_eq_one_of_dvdInt hx
    have hpow : A4.modZModHom q p ((x ^ e) ^ n - 1) = 0 := by
      rw [map_sub, map_pow, map_one, hmod, one_pow, sub_self]
    exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (congrArg A4.a hpow),
           (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (congrArg A4.b hpow),
           (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (congrArg A4.c hpow),
           (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (congrArg A4.d hpow)⟩
  have hmul_dvd : ∀ (x y : A4 q ℤ), A4.DvdInt (p : ℤ) (x ^ e - 1) →
      A4.DvdInt (p : ℤ) (y ^ e - 1) → A4.DvdInt (p : ℤ) ((x * y) ^ e - 1) := by
    intro x y hx hy
    have hmx : A4.modZModHom q p (x ^ e) = 1 := A4.modZModHom_eq_one_of_dvdInt hx
    have hmy : A4.modZModHom q p (y ^ e) = 1 := A4.modZModHom_eq_one_of_dvdInt hy
    have hxy : A4.modZModHom q p ((x * y) ^ e - 1) = 0 := by
      rw [mul_pow, map_sub, map_mul, hmx, hmy, mul_one, map_one, sub_self]
    exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (congrArg A4.a hxy),
           (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (congrArg A4.b hxy),
           (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (congrArg A4.c hxy),
           (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (congrArg A4.d hxy)⟩
  have hlin : ∀ j : ℕ, 1 ≤ j →
      let u := digitJ p e j U
      let v := digitJ p e j V
      let w := digitJ p e j W
      (2 * a : ZMod (p ^ j)) * u.b + (2 * b : ZMod (p ^ j)) * v.b + (2 * c : ZMod (p ^ j)) * w.b = 0 ∧
      (2 * a : ZMod (p ^ j)) * u.c + (2 * b : ZMod (p ^ j)) * v.c + (2 * c : ZMod (p ^ j)) * w.c = 0 ∧
      (2 * a : ZMod (p ^ j)) * u.d + (2 * b : ZMod (p ^ j)) * v.d + (2 * c : ZMod (p ^ j)) * w.d = 0 := by
    intro j hj
    have hd := congrArg (digitJ p e j) hmul_eq
    have hL1 := hpow_dvd _ m1 hS; have hL2 := hpow_dvd _ a1 hU
    have hL3 := hpow_dvd _ b1 hV; have hL4 := hpow_dvd _ c1 hW
    have hR1 := hpow_dvd _ m2 hS; have hR2 := hpow_dvd _ a2 hU
    have hR3 := hpow_dvd _ b2 hV; have hR4 := hpow_dvd _ c2 hW
    rw [digitJ_mul hp hodd (hmul_dvd _ _ (hmul_dvd _ _ hL1 hL2) hL3) hL4,
        digitJ_mul hp hodd (hmul_dvd _ _ hL1 hL2) hL3,
        digitJ_mul hp hodd hL1 hL2,
        digitJ_mul hp hodd (hmul_dvd _ _ (hmul_dvd _ _ hR1 hR2) hR3) hR4,
        digitJ_mul hp hodd (hmul_dvd _ _ hR1 hR2) hR3,
        digitJ_mul hp hodd hR1 hR2] at hd
    have hSm1 : (digitJ p e j ((A4.scalar s : A4 q ℤ) ^ m1)).b = 0 ∧
        (digitJ p e j ((A4.scalar s : A4 q ℤ) ^ m1)).c = 0 ∧
        (digitJ p e j ((A4.scalar s : A4 q ℤ) ^ m1)).d = 0 := by
      rw [A4.scalar_pow]; exact digitJ_scalar p e j (s ^ m1)
    have hSm2 : (digitJ p e j ((A4.scalar s : A4 q ℤ) ^ m2)).b = 0 ∧
        (digitJ p e j ((A4.scalar s : A4 q ℤ) ^ m2)).c = 0 ∧
        (digitJ p e j ((A4.scalar s : A4 q ℤ) ^ m2)).d = 0 := by
      rw [A4.scalar_pow]; exact digitJ_scalar p e j (s ^ m2)
    have hUa1 := digitJ_pow hp hodd hU a1 (j := j); have hUa2 := digitJ_pow hp hodd hU a2 (j := j)
    have hVb1 := digitJ_pow hp hodd hV b1 (j := j); have hVb2 := digitJ_pow hp hodd hV b2 (j := j)
    have hWc1 := digitJ_pow hp hodd hW c1 (j := j); have hWc2 := digitJ_pow hp hodd hW c2 (j := j)
    have haZ : (a1 : ZMod (p ^ j)) - (a2 : ZMod (p ^ j)) = (2 * a : ZMod (p ^ j)) := by
      have := congrArg (Int.cast (R := ZMod (p ^ j))) ha_eq; simpa using this
    have hbZ : (b1 : ZMod (p ^ j)) - (b2 : ZMod (p ^ j)) = (2 * b : ZMod (p ^ j)) := by
      have := congrArg (Int.cast (R := ZMod (p ^ j))) hb_eq; simpa using this
    have hcZ : (c1 : ZMod (p ^ j)) - (c2 : ZMod (p ^ j)) = (2 * c : ZMod (p ^ j)) := by
      have := congrArg (Int.cast (R := ZMod (p ^ j))) hc_eq; simpa using this
    refine ⟨?_, ?_, ?_⟩
    · have h := congrArg A4.b hd
      simp only [A4.add_b, hSm1.1, hSm2.1, zero_add, hUa1.1, hUa2.1, hVb1.1, hVb2.1, hWc1.1, hWc2.1] at h
      rw [← haZ, ← hbZ, ← hcZ]; linear_combination h
    · have h := congrArg A4.c hd
      simp only [A4.add_c, hSm1.2.1, hSm2.2.1, zero_add, hUa1.2.1, hUa2.2.1, hVb1.2.1, hVb2.2.1, hWc1.2.1, hWc2.2.1] at h
      rw [← haZ, ← hbZ, ← hcZ]; linear_combination h
    · have h := congrArg A4.d hd
      simp only [A4.add_d, hSm1.2.2, hSm2.2.2, zero_add, hUa1.2.2, hUa2.2.2, hVb1.2.2, hVb2.2.2, hWc1.2.2, hWc2.2.2] at h
      rw [← haZ, ← hbZ, ← hcZ]; linear_combination h
  -- Prove `¬ ((p : ℤ) ∣ c)` using `j = 1` and `hL1_ne`!
  have hpc : ¬ ((p : ℤ) ∣ c) := by
    intro hpc_dvd
    have h1 := hlin 1 le_rfl
    let fp : ZMod (p ^ 1) →+* ZMod p := ZMod.castHom (by rw [pow_one]) (ZMod p)
    have h2c0 : (2 * c : ZMod p) = 0 := by
      rw [← Int.cast_ofNat 2, ← Int.cast_mul, ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact dvd_mul_of_dvd_right hpc_dvd 2
    have h1b : (2 * a : ZMod p) * fp (digitJ p e 1 U).b + (2 * b : ZMod p) * fp (digitJ p e 1 V).b = 0 := by
      have := congrArg fp h1.1
      simp only [map_add, map_mul, map_zero, map_intCast, map_ofNat] at this
      rw [h2c0, zero_mul, add_zero] at this; exact this
    have h1c : (2 * a : ZMod p) * fp (digitJ p e 1 U).c + (2 * b : ZMod p) * fp (digitJ p e 1 V).c = 0 := by
      have := congrArg fp h1.2.1
      simp only [map_add, map_mul, map_zero, map_intCast, map_ofNat] at this
      rw [h2c0, zero_mul, add_zero] at this; exact this
    have h1d : (2 * a : ZMod p) * fp (digitJ p e 1 U).d + (2 * b : ZMod p) * fp (digitJ p e 1 V).d = 0 := by
      have := congrArg fp h1.2.2
      simp only [map_add, map_mul, map_zero, map_intCast, map_ofNat] at this
      rw [h2c0, zero_mul, add_zero] at this; exact this
    have hfp_inj : Function.Injective fp := by
      intro x y hxy
      have h1' : (x.val : ZMod p) = (y.val : ZMod p) := by simpa [fp] using hxy
      have h2' : x.val = y.val := by
        have hxlt : x.val < p := by simpa [pow_one] using x.val_lt
        have hylt : y.val < p := by simpa [pow_one] using y.val_lt
        have := congrArg ZMod.val h1'
        rwa [ZMod.val_natCast_of_lt hxlt, ZMod.val_natCast_of_lt hylt] at this
      exact ZMod.val_injective _ h2'
    have hL1' : fp (digitJ p e 1 U).c * fp (digitJ p e 1 V).d - fp (digitJ p e 1 U).d * fp (digitJ p e 1 V).c ≠ 0 ∨
        fp (digitJ p e 1 U).d * fp (digitJ p e 1 V).b - fp (digitJ p e 1 U).b * fp (digitJ p e 1 V).d ≠ 0 ∨
        fp (digitJ p e 1 U).b * fp (digitJ p e 1 V).c - fp (digitJ p e 1 U).c * fp (digitJ p e 1 V).b ≠ 0 := by
      rcases hL1_ne with h | h | h
      · left; intro h0; apply h; apply hfp_inj; simpa [map_sub, map_mul, map_zero] using h0
      · right; left; intro h0; apply h; apply hfp_inj; simpa [map_sub, map_mul, map_zero] using h0
      · right; right; intro h0; apply h; apply hfp_inj; simpa [map_sub, map_mul, map_zero] using h0
    have hab0 := lin_indep_of_cross_ne_zero _ _ _ _ _ _ _ _ hL1' h1b h1c h1d
    have h2ne : (2 : ZMod p) ≠ 0 := by
      intro h20
      have hdvd2 : (p : ℤ) ∣ 2 := (ZMod.intCast_zmod_eq_zero_iff_dvd 2 p).mp (by simpa using h20)
      have hle : p ≤ 2 := by
        have : p ∣ 2 := Int.ofNat_dvd.mp hdvd2
        exact Nat.le_of_dvd (by decide) this
      omega
    have ha0 : (a : ZMod p) = 0 := (mul_eq_zero.mp (by simpa using hab0.1)).resolve_left h2ne
    have hb0 : (b : ZMod p) = 0 := (mul_eq_zero.mp (by simpa using hab0.2)).resolve_left h2ne
    have hpa : (p : ℤ) ∣ a := (ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp ha0
    have hpb : (p : ℤ) ∣ b := (ZMod.intCast_zmod_eq_zero_iff_dvd b p).mp hb0
    have hp_gcd : p ∣ Int.gcd a (Int.gcd b c) := by
      have hbc : p ∣ Int.gcd b c := Nat.dvd_gcd (Int.ofNat_dvd_left.mp hpb) (Int.ofNat_dvd_left.mp hpc_dvd)
      exact Nat.dvd_gcd (Int.ofNat_dvd_left.mp hpa) hbc
    rw [hgcd] at hp_gcd
    exact hp.not_dvd_one hp_gcd
  intro j hj
  have hlj := hlin j hj
  have hrel1 : (2 : ZMod (p ^ j)) * ((a : ZMod (p ^ j)) * (digitJ p e j U).b +
      (b : ZMod (p ^ j)) * (digitJ p e j V).b + (c : ZMod (p ^ j)) * (digitJ p e j W).b) = 0 := by
    linear_combination hlj.1
  have hrel2 : (2 : ZMod (p ^ j)) * ((a : ZMod (p ^ j)) * (digitJ p e j U).c +
      (b : ZMod (p ^ j)) * (digitJ p e j V).c + (c : ZMod (p ^ j)) * (digitJ p e j W).c) = 0 := by
    linear_combination hlj.2.1
  have hrel3 : (2 : ZMod (p ^ j)) * ((a : ZMod (p ^ j)) * (digitJ p e j U).d +
      (b : ZMod (p ^ j)) * (digitJ p e j V).d + (c : ZMod (p ^ j)) * (digitJ p e j W).d) = 0 := by
    linear_combination hlj.2.2
  have hredU := digitJ_reduce_le hp hodd hU hj
  have hredV := digitJ_reduce_le hp hodd hV hj
  let fp : ZMod (p ^ 1) →+* ZMod p := ZMod.castHom (by rw [pow_one]) (ZMod p)
  have hfp_inj : Function.Injective fp := by
    intro x y hxy
    have h1' : (x.val : ZMod p) = (y.val : ZMod p) := by simpa [fp] using hxy
    have hxlt : x.val < p := by simpa [pow_one] using x.val_lt
    have hylt : y.val < p := by simpa [pow_one] using y.val_lt
    have h2' : x.val = y.val := by
      have := congrArg ZMod.val h1'
      rwa [ZMod.val_natCast_of_lt hxlt, ZMod.val_natCast_of_lt hylt] at this
    exact ZMod.val_injective _ h2'
  have hcomp : ZMod.castHom (dvd_pow_self p (by omega : j ≠ 0)) (ZMod p) =
      fp.comp (ZMod.castHom (Nat.pow_dvd_pow p hj) (ZMod (p ^ 1))) :=
    (ZMod.castHom_comp (by rw [pow_one]) (Nat.pow_dvd_pow p hj)).symm
  have hL_ne : ¬ ((ZMod.castHom (dvd_pow_self p (by omega : j ≠ 0)) (ZMod p)
      ((digitJ p e j U).c * (digitJ p e j V).d - (digitJ p e j U).d * (digitJ p e j V).c) = 0) ∧
      (ZMod.castHom (dvd_pow_self p (by omega : j ≠ 0)) (ZMod p)
      ((digitJ p e j U).d * (digitJ p e j V).b - (digitJ p e j U).b * (digitJ p e j V).d) = 0) ∧
      (ZMod.castHom (dvd_pow_self p (by omega : j ≠ 0)) (ZMod p)
      ((digitJ p e j U).b * (digitJ p e j V).c - (digitJ p e j U).c * (digitJ p e j V).b) = 0)) := by
    rintro ⟨h1, h2, h3⟩
    rw [hcomp] at h1 h2 h3
    simp only [RingHom.comp_apply, map_sub, map_mul, hredU.1, hredU.2.1, hredU.2.2,
      hredV.1, hredV.2.1, hredV.2.2] at h1 h2 h3
    rcases hL1_ne with h | h | h
    · exact h (hfp_inj (by simpa [map_sub, map_mul, map_zero] using h1))
    · exact h (hfp_inj (by simpa [map_sub, map_mul, map_zero] using h2))
    · exact h (hfp_inj (by simpa [map_sub, map_mul, map_zero] using h3))
  exact cross_annihilate hp hodd hj a b c hgcd
    (digitJ p e j U).b (digitJ p e j U).c (digitJ p e j U).d
    (digitJ p e j V).b (digitJ p e j V).c (digitJ p e j V).d
    (digitJ p e j W).b (digitJ p e j W).c (digitJ p e j W).d
    hrel1 hrel2 hrel3 hL_ne

/-- Unified isolation contradiction (`j = k + d - 1`, works for both `d = 1` and `d = 2`!). -/
lemma isolation_contradiction {q : Quartic} {p d : ℕ} [Fact p.Prime] (hodd : 2 < p)
    (hd1 : 1 ≤ d) (hd2 : d ≤ 2)
    {U V W W₀ dir : A4 q ℤ} {c₀ c₁ Δ : ℤ}
    (hU : A4.DvdInt (p : ℤ) (U ^ (p ^ 12 - 1) - 1))
    (hV : A4.DvdInt (p : ℤ) (V ^ (p ^ 12 - 1) - 1))
    (hW : A4.DvdInt (p : ℤ) (W ^ (p ^ 12 - 1) - 1))
    (hW₀ : A4.DvdInt (p : ℤ) (W₀ ^ (p ^ 12 - 1) - 1))
    (hc₀ : ¬ ((p : ℤ) ∣ c₀)) (hc₁ : ¬ ((p : ℤ) ∣ c₁))
    (hrel : A4.scalar c₀ * W = A4.scalar c₁ * W₀ + A4.scalar Δ * dir)
    (hLW : ∀ j : ℕ, 1 ≤ j →
      let u := digitJ p (p ^ 12 - 1) j U
      let v := digitJ p (p ^ 12 - 1) j V
      let w := digitJ p (p ^ 12 - 1) j W
      (u.c * v.d - u.d * v.c) * w.b + (u.d * v.b - u.b * v.d) * w.c +
        (u.b * v.c - u.c * v.b) * w.d = 0)
    (hLW₀ : ∀ j : ℕ, 1 ≤ j →
      let u := digitJ p (p ^ 12 - 1) j U
      let v := digitJ p (p ^ 12 - 1) j V
      let w := digitJ p (p ^ 12 - 1) j W₀
      (u.c * v.d - u.d * v.c) * w.b + (u.d * v.b - u.b * v.d) * w.c +
        (u.b * v.c - u.c * v.b) * w.d = 0)
    (hΔ_dvd : ((p ^ d : ℕ) : ℤ) ∣ Δ)
    (hderiv : ∀ inv : A4 q ℤ, A4.DvdInt ((p ^ d : ℕ) : ℤ) (W₀ * inv - 1) →
      let u := digitJ p (p ^ 12 - 1) d U
      let v := digitJ p (p ^ 12 - 1) d V
      let z := A4.modZModHom q (p ^ d) (inv * dir)
      (u.c * v.d - u.d * v.c) * z.b + (u.d * v.b - u.b * v.d) * z.c +
        (u.b * v.c - u.c * v.b) * z.d ≠ 0) :
    Δ = 0 := by
  have hp : p.Prime := Fact.out
  by_contra hΔ_ne
  obtain ⟨k, m, hdk, hΔ_eq, hpm⟩ := padic_extract hp hΔ_ne hΔ_dvd
  set e : ℕ := p ^ 12 - 1
  set j : ℕ := k + d - 1
  have hj1 : 1 ≤ j := by omega
  have hdj : d ≤ j := by omega
  have h2j_le : 2 * j + 1 ≤ j + 2 * k := by omega
  have he_pos : 1 ≤ e := by
    have : 2 < p := hodd
    have : 2 ^ 12 ≤ p ^ 12 := Nat.pow_le_pow_left (by omega) 12
    dsimp only [e]; omega
  have hpe_pos : 1 ≤ e * p ^ (2 * j) := Nat.mul_pos he_pos (Nat.pos_of_ne_zero (pow_ne_zero _ hp.ne_zero))
  set inv : A4 q ℤ := W₀ ^ (e * p ^ (2 * j) - 1)
  set c₁_inv : ℤ := c₁ ^ (e * p ^ (2 * j) - 1)
  have hW₀_inv_full : A4.DvdInt ((p ^ (2 * j + 1) : ℕ) : ℤ) (W₀ * inv - 1) := by
    have h1 : W₀ * inv = (W₀ ^ e) ^ (p ^ (2 * j)) := by
      rw [← pow_mul, ← pow_succ']
      congr 1; omega
    rw [h1]; exact pow_pj_dvd hp hodd hW₀ (2 * j)
  have hc₁_inv_full : ((p ^ (2 * j + 1) : ℕ) : ℤ) ∣ c₁ * c₁_inv - 1 := by
    have hS : A4.DvdInt (p : ℤ) ((A4.scalar c₁ : A4 q ℤ) ^ e - 1) :=
      digitJ_dvdInt_of_not_dvd_scalar hc₁
    have h2 := pow_pj_dvd hp hodd hS (2 * j)
    have h1 : ((A4.scalar c₁ : A4 q ℤ) ^ e) ^ (p ^ (2 * j)) = A4.scalar (c₁ * c₁_inv) := by
      rw [← pow_mul, A4.scalar_pow]
      congr 1; dsimp only [c₁_inv]; rw [← pow_succ']; congr 1; omega
    rw [h1] at h2
    exact h2.1
  set B : A4 q ℤ := A4.scalar (m * c₁_inv) * (inv * dir)
  set E1 : A4 q ℤ := 1 + A4.scalar ((p ^ k : ℕ) : ℤ) * B
  have hcongr : A4.DvdInt ((p ^ (2 * j + 1) : ℕ) : ℤ)
      (A4.scalar c₀ * W - A4.scalar c₁ * W₀ * E1) := by
    have hdiff : A4.scalar c₀ * W - A4.scalar c₁ * W₀ * E1 =
        (1 - A4.scalar (c₁ * c₁_inv) * (W₀ * inv)) * (A4.scalar Δ * dir) := by
      rw [hrel]; dsimp only [E1, B]
      have hsc1 : (A4.scalar c₁ : A4 q ℤ) * A4.scalar ((p ^ k : ℕ) : ℤ) * A4.scalar (m * c₁_inv) =
          A4.scalar (c₁ * c₁_inv) * A4.scalar Δ := by
        rw [hΔ_eq]; apply A4.mk_eq <;> simp [A4.mul', A4.add', A4.smul', A4.timesZ, A4.scalar] <;> ring
      calc A4.scalar c₁ * W₀ + A4.scalar Δ * dir -
              A4.scalar c₁ * W₀ * (1 + A4.scalar ↑(p ^ k) * (A4.scalar (m * c₁_inv) * (inv * dir)))
          = A4.scalar Δ * dir -
              (A4.scalar c₁ * A4.scalar ↑(p ^ k) * A4.scalar (m * c₁_inv)) * (W₀ * inv) * dir := by ring
        _ = A4.scalar Δ * dir - (A4.scalar (c₁ * c₁_inv) * A4.scalar Δ) * (W₀ * inv) * dir := by
              rw [hsc1]
        _ = (1 - A4.scalar (c₁ * c₁_inv) * (W₀ * inv)) * (A4.scalar Δ * dir) := by ring
    rw [hdiff]
    have h1_sub : A4.DvdInt ((p ^ (2 * j + 1) : ℕ) : ℤ) (1 - A4.scalar (c₁ * c₁_inv) * (W₀ * inv)) := by
      have hid : (1 : A4 q ℤ) - A4.scalar (c₁ * c₁_inv) * (W₀ * inv) =
          -(A4.scalar (c₁ * c₁_inv - 1) * (W₀ * inv) + (W₀ * inv - 1)) := by
        have hsc : (A4.scalar (c₁ * c₁_inv - 1) : A4 q ℤ) = A4.scalar (c₁ * c₁_inv) - 1 := by
          apply A4.mk_eq <;> simp [A4.scalar]
        rw [hsc]; ring
      rw [hid]
      have hpos := A4.dvdInt_add (A4.dvdInt_of_scalar_mul hc₁_inv_full (W₀ * inv)) hW₀_inv_full
      exact ⟨dvd_neg.mpr hpos.1, dvd_neg.mpr hpos.2.1, dvd_neg.mpr hpos.2.2.1, dvd_neg.mpr hpos.2.2.2⟩
    rcases A4.dvdInt_iff_exists.mp h1_sub with ⟨T, hT⟩
    rw [hT, mul_assoc]
    exact A4.dvdInt_of_scalar_mul dvd_rfl _
  have hdig_eq := digitJ_congr (e := e) hcongr
  have hE1_dvd : A4.DvdInt (p : ℤ) (E1 ^ e - 1) := by
    have hE1_mod : A4.modZModHom q p E1 = 1 := by
      have hpk0 : ((p : ZMod p) ^ k) = 0 := by
        rw [ZMod.natCast_self, zero_pow (by omega)]
      have hE1_smul : E1 = 1 + A4.smul' ((p ^ k : ℕ) : ℤ) B := by
        dsimp only [E1]; rw [A4.scalar_mul]
      rw [hE1_smul]
      have hk_ne : k ≠ 0 := by omega
      apply A4.mk_eq <;> (dsimp [A4.modZModHom, A4.modZMod, A4.smul']; push_cast; simp [hpk0, hk_ne])
    have hpow : A4.modZModHom q p (E1 ^ e - 1) = 0 := by
      rw [map_sub, map_pow, map_one, hE1_mod, one_pow, sub_self]
    exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (congrArg A4.a hpow),
           (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (congrArg A4.b hpow),
           (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (congrArg A4.c hpow),
           (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (congrArg A4.d hpow)⟩
  have hc₀_dvd := digitJ_dvdInt_of_not_dvd_scalar (q := q) hc₀
  have hc₁_dvd := digitJ_dvdInt_of_not_dvd_scalar (q := q) hc₁
  have hc₁W₀_dvd : A4.DvdInt (p : ℤ) ((A4.scalar c₁ * W₀) ^ e - 1) := by
    have hmx : A4.modZModHom q p ((A4.scalar c₁ : A4 q ℤ) ^ e) = 1 := A4.modZModHom_eq_one_of_dvdInt hc₁_dvd
    have hmy : A4.modZModHom q p (W₀ ^ e) = 1 := A4.modZModHom_eq_one_of_dvdInt hW₀
    have hxy : A4.modZModHom q p ((A4.scalar c₁ * W₀) ^ e - 1) = 0 := by
      rw [mul_pow, map_sub, map_mul, hmx, hmy, mul_one, map_one, sub_self]
    exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (congrArg A4.a hxy),
           (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (congrArg A4.b hxy),
           (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (congrArg A4.c hxy),
           (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (congrArg A4.d hxy)⟩
  rw [digitJ_mul hp hodd hc₀_dvd hW, digitJ_mul hp hodd hc₁W₀_dvd hE1_dvd,
      digitJ_mul hp hodd hc₁_dvd hW₀] at hdig_eq
  -- Compute `digitJ p e j E1` using `binomial_lift_mod` at `d := k, s := d - 1` (`j = k + (d - 1)`)!
  have hbl := binomial_lift_mod hp hodd (e := e) (d := k) (s := d - 1) (by omega) (by omega) B
  have hj_eq : k + (d - 1) = j := by dsimp only [j]; omega
  have hbl_2j : A4.DvdInt ((p ^ (2 * j + 1) : ℕ) : ℤ)
      (E1 ^ (e * p ^ j) - (1 + A4.scalar ((e : ℤ) * ((p ^ (j + k) : ℕ) : ℤ)) * B)) := by
    dsimp only at hbl
    rw [hj_eq] at hbl
    have hcast : (((e * p ^ (j + k) : ℕ) : ℤ)) = (e : ℤ) * ((p ^ (j + k) : ℕ) : ℤ) := by push_cast; rfl
    rw [hcast] at hbl
    exact hbl
  rcases A4.dvdInt_iff_exists.mp hbl_2j with ⟨T, hT⟩
  have hE1_pow : E1 ^ (e * p ^ j) =
      1 + A4.scalar ((p ^ (j + 1) : ℕ) : ℤ) *
        (A4.scalar ((e : ℤ) * ((p ^ (k - 1) : ℕ) : ℤ)) * B + A4.scalar ((p ^ j : ℕ) : ℤ) * T) := by
    have h1 : E1 ^ (e * p ^ j) =
        (1 + A4.scalar ((e : ℤ) * ((p ^ (j + k) : ℕ) : ℤ)) * B) +
        A4.scalar ((p ^ (2 * j + 1) : ℕ) : ℤ) * T := by
      have := sub_add_cancel (E1 ^ (e * p ^ j)) (1 + A4.scalar ((e : ℤ) * ((p ^ (j + k) : ℕ) : ℤ)) * B)
      rw [hT] at this; rw [← this]; ring
    have hjk : ((e : ℤ) * ((p ^ (j + k) : ℕ) : ℤ)) =
        ((p ^ (j + 1) : ℕ) : ℤ) * ((e : ℤ) * ((p ^ (k - 1) : ℕ) : ℤ)) := by
      have hexp : j + k = (j + 1) + (k - 1) := by omega
      rw [hexp, pow_add, Nat.cast_mul]; ring
    have h2j : ((p ^ (2 * j + 1) : ℕ) : ℤ) = ((p ^ (j + 1) : ℕ) : ℤ) * ((p ^ j : ℕ) : ℤ) := by
      have hexp : 2 * j + 1 = (j + 1) + j := by omega
      rw [hexp, pow_add, Nat.cast_mul]
    have hsc1 : (A4.scalar (((p ^ (j + 1) : ℕ) : ℤ) * ((e : ℤ) * ((p ^ (k - 1) : ℕ) : ℤ))) : A4 q ℤ) =
        A4.scalar ((p ^ (j + 1) : ℕ) : ℤ) * A4.scalar ((e : ℤ) * ((p ^ (k - 1) : ℕ) : ℤ)) := by
      apply A4.mk_eq <;> (simp [A4.mul', A4.add', A4.smul', A4.timesZ, A4.scalar]; try ring)
    have hsc2 : (A4.scalar (((p ^ (j + 1) : ℕ) : ℤ) * ((p ^ j : ℕ) : ℤ)) : A4 q ℤ) =
        A4.scalar ((p ^ (j + 1) : ℕ) : ℤ) * A4.scalar ((p ^ j : ℕ) : ℤ) := by
      apply A4.mk_eq <;> (simp [A4.mul', A4.add', A4.smul', A4.timesZ, A4.scalar]; try ring)
    rw [h1, hjk, h2j, hsc1, hsc2]; ring
  have hDne : ((p ^ (j + 1) : ℕ) : ℤ) ≠ 0 := by have := hp.ne_zero; positivity
  have hpj0 : ((p : ZMod (p ^ j)) ^ j) = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
  have hE1_dig : (digitJ p e j E1).b = (((e : ℤ) * ((p ^ (k - 1) : ℕ) : ℤ) : ℤ) : ZMod (p ^ j)) * (B.b : ZMod (p ^ j)) ∧
      (digitJ p e j E1).c = (((e : ℤ) * ((p ^ (k - 1) : ℕ) : ℤ) : ℤ) : ZMod (p ^ j)) * (B.c : ZMod (p ^ j)) ∧
      (digitJ p e j E1).d = (((e : ℤ) * ((p ^ (k - 1) : ℕ) : ℤ) : ℤ) : ZMod (p ^ j)) * (B.d : ZMod (p ^ j)) := by
    unfold digitJ; dsimp only
    have hDcast : ((p ^ (j + 1) : ℕ) : ℤ) = ((p ^ (j + 1) : ℕ) : ℤ) := rfl
    refine ⟨?_, ?_, ?_⟩ <;>
      (rw [hE1_pow];
       simp only [A4.add_b, A4.add_c, A4.add_d, A4.one_b, A4.one_c, A4.one_d, zero_add,
         A4.scalar_mul, A4.smul', Int.mul_ediv_cancel_left _ hDne];
       push_cast; simp [hpj0])
  have hsc0 := digitJ_scalar (q := q) p e j c₀
  have hsc1 := digitJ_scalar (q := q) p e j c₁
  have hWb : (digitJ p e j W).b = (digitJ p e j W₀).b + (digitJ p e j E1).b := by
    have := congrArg A4.b hdig_eq; simpa [e, hsc0.1, hsc1.1] using this
  have hWc : (digitJ p e j W).c = (digitJ p e j W₀).c + (digitJ p e j E1).c := by
    have := congrArg A4.c hdig_eq; simpa [e, hsc0.2.1, hsc1.2.1] using this
  have hWd : (digitJ p e j W).d = (digitJ p e j W₀).d + (digitJ p e j E1).d := by
    have := congrArg A4.d hdig_eq; simpa [e, hsc0.2.2, hsc1.2.2] using this
  -- Dot product with L_j gives `p^(k-1) * e * m * c₁_inv * dot(L_j, inv*dir) = 0` in `ZMod (p^j)`!
  set u := digitJ p e j U
  set v := digitJ p e j V
  set Lb : ZMod (p ^ j) := u.c * v.d - u.d * v.c
  set Lc : ZMod (p ^ j) := u.d * v.b - u.b * v.d
  set Ld : ZMod (p ^ j) := u.b * v.c - u.c * v.b
  have hdot0 : Lb * (digitJ p e j E1).b + Lc * (digitJ p e j E1).c + Ld * (digitJ p e j E1).d = 0 := by
    have h1 := hLW j hj1
    have h2 := hLW₀ j hj1
    dsimp only at h1 h2
    rw [hWb, hWc, hWd] at h1
    linear_combination h1 - h2
  -- Lift `Lb, Lc, Ld` to integers `LbZ, LcZ, LdZ` to cancel `p^(k-1)` cleanly in `ℤ`!
  set LbZ : ℤ := (Lb.val : ℤ)
  set LcZ : ℤ := (Lc.val : ℤ)
  set LdZ : ℤ := (Ld.val : ℤ)
  have hLb_cast : (LbZ : ZMod (p ^ j)) = Lb := by dsimp only [LbZ]; simp
  have hLc_cast : (LcZ : ZMod (p ^ j)) = Lc := by dsimp only [LcZ]; simp
  have hLd_cast : (LdZ : ZMod (p ^ j)) = Ld := by dsimp only [LdZ]; simp
  set Xval : ℤ := (e : ℤ) * (m * c₁_inv) * (LbZ * (inv * dir).b + LcZ * (inv * dir).c + LdZ * (inv * dir).d)
  have hdiv_pj : ((p ^ j : ℕ) : ℤ) ∣ ((p ^ (k - 1) : ℕ) : ℤ) * Xval := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hB_eq : B.b = (m * c₁_inv) * (inv * dir).b ∧ B.c = (m * c₁_inv) * (inv * dir).c ∧
        B.d = (m * c₁_inv) * (inv * dir).d := by
      dsimp only [B]; rw [A4.scalar_mul]; exact ⟨rfl, rfl, rfl⟩
    dsimp only [Xval]
    push_cast
    rw [hLb_cast, hLc_cast, hLd_cast]
    rw [hE1_dig.1, hE1_dig.2.1, hE1_dig.2.2, hB_eq.1, hB_eq.2.1, hB_eq.2.2] at hdot0
    push_cast at hdot0
    linear_combination hdot0
  have hdiv_pd : ((p ^ d : ℕ) : ℤ) ∣ Xval := cancel_pow_dvd hp hd1 hdk Xval hdiv_pj
  have hpe_nd : ¬ ((p : ℤ) ∣ (e : ℤ)) := by
    intro hpe
    have hnat : p ∣ p ^ 12 - 1 := Int.ofNat_dvd.mp hpe
    have h1 : p ∣ p ^ 12 := dvd_pow_self p (by decide)
    have h2 : p ∣ 1 := by
      have := (Nat.dvd_sub_iff_right (Nat.one_le_pow 12 p hp.pos) h1).mp hnat
      exact this
    exact hp.not_dvd_one h2
  have hc₁_inv_nd : ¬ ((p : ℤ) ∣ c₁_inv) := by
    intro hdiv
    have hd1 : (p : ℤ) ∣ c₁ * c₁_inv := dvd_mul_of_dvd_right hdiv c₁
    have hd2 : (p : ℤ) ∣ c₁ * c₁_inv - 1 :=
      dvd_trans (by have : p ∣ p ^ (2 * j + 1) := dvd_pow_self p (by omega); exact_mod_cast this) hc₁_inv_full
    have hd3 : (p : ℤ) ∣ 1 := by
      have := dvd_sub hd1 hd2; simpa using this
    exact hp.not_dvd_one (Int.ofNat_dvd.mp hd3)
  have hdiv1 : ((p ^ d : ℕ) : ℤ) ∣ (m * c₁_inv) * (LbZ * (inv * dir).b + LcZ * (inv * dir).c + LdZ * (inv * dir).d) := by
    have : Xval = (e : ℤ) * ((m * c₁_inv) * (LbZ * (inv * dir).b + LcZ * (inv * dir).c + LdZ * (inv * dir).d)) := by
      dsimp only [Xval]; ring
    rw [this] at hdiv_pd
    exact dvd_of_not_dvd_mul hp hpe_nd hdiv_pd
  have hdiv2 : ((p ^ d : ℕ) : ℤ) ∣ c₁_inv * (LbZ * (inv * dir).b + LcZ * (inv * dir).c + LdZ * (inv * dir).d) := by
    have : (m * c₁_inv) * (LbZ * (inv * dir).b + LcZ * (inv * dir).c + LdZ * (inv * dir).d) =
        m * (c₁_inv * (LbZ * (inv * dir).b + LcZ * (inv * dir).c + LdZ * (inv * dir).d)) := by ring
    rw [this] at hdiv1
    exact dvd_of_not_dvd_mul hp hpm hdiv1
  have hdiv3 : ((p ^ d : ℕ) : ℤ) ∣ (LbZ * (inv * dir).b + LcZ * (inv * dir).c + LdZ * (inv * dir).d) :=
    dvd_of_not_dvd_mul hp hc₁_inv_nd hdiv2
  -- Reduce `LbZ, LcZ, LdZ` to `ZMod (p^d)` using `digitJ_reduce_le`!
  have hcast0 : ((LbZ * (inv * dir).b + LcZ * (inv * dir).c + LdZ * (inv * dir).d : ℤ) : ZMod (p ^ d)) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdiv3
  have hredU := digitJ_reduce_le hp hodd hU hdj
  have hredV := digitJ_reduce_le hp hodd hV hdj
  let f := ZMod.castHom (Nat.pow_dvd_pow p hdj) (ZMod (p ^ d))
  have hLb_d : (LbZ : ZMod (p ^ d)) = (digitJ p e d U).c * (digitJ p e d V).d - (digitJ p e d U).d * (digitJ p e d V).c := by
    have : (LbZ : ZMod (p ^ d)) = f Lb := by
      rw [← hLb_cast]; simp [f]
    rw [this]; dsimp only [Lb, u, v]; rw [map_sub, map_mul, map_mul, hredU.2.1, hredU.2.2, hredV.2.1, hredV.2.2]
  have hLc_d : (LcZ : ZMod (p ^ d)) = (digitJ p e d U).d * (digitJ p e d V).b - (digitJ p e d U).b * (digitJ p e d V).d := by
    have : (LcZ : ZMod (p ^ d)) = f Lc := by
      rw [← hLc_cast]; simp [f]
    rw [this]; dsimp only [Lc, u, v]; rw [map_sub, map_mul, map_mul, hredU.1, hredU.2.2, hredV.1, hredV.2.2]
  have hLd_d : (LdZ : ZMod (p ^ d)) = (digitJ p e d U).b * (digitJ p e d V).c - (digitJ p e d U).c * (digitJ p e d V).b := by
    have : (LdZ : ZMod (p ^ d)) = f Ld := by
      rw [← hLd_cast]; simp [f]
    rw [this]; dsimp only [Ld, u, v]; rw [map_sub, map_mul, map_mul, hredU.1, hredU.2.1, hredV.1, hredV.2.1]
  have hW₀_inv_d : A4.DvdInt ((p ^ d : ℕ) : ℤ) (W₀ * inv - 1) := by
    have hd : ((p ^ d : ℕ) : ℤ) ∣ ((p ^ (2 * j + 1) : ℕ) : ℤ) := by
      exact_mod_cast Nat.pow_dvd_pow p (by omega : d ≤ 2 * j + 1)
    exact ⟨dvd_trans hd hW₀_inv_full.1, dvd_trans hd hW₀_inv_full.2.1,
           dvd_trans hd hW₀_inv_full.2.2.1, dvd_trans hd hW₀_inv_full.2.2.2⟩
  have hcontra := hderiv inv hW₀_inv_d
  dsimp only [A4.modZModHom, A4.modZMod] at hcontra
  push_cast at hcast0
  rw [hLb_d, hLc_d, hLd_d] at hcast0
  exact hcontra hcast0


/-! ## Section 5: Irreducibility of Fields A, B, C, Closed Order `O_A`, and the 5 Thue Equations -/

lemma irred_zmod_of_checks (q₂ q₁ q₀ : ℤ) (p : ℕ) [Fact p.Prime]
    (h1 : noRootMod q₂ q₁ q₀ p = true) (h2 : noQuadMod q₂ q₁ q₀ p = true) :
    Irreducible (X ^ 4 + C (q₂ : ZMod p) * X ^ 2 + C (q₁ : ZMod p) * X + C (q₀ : ZMod p) : (ZMod p)[X]) := by
  have hp : p.Prime := Fact.out
  set f : (ZMod p)[X] := X ^ 4 + C (q₂ : ZMod p) * X ^ 2 + C (q₁ : ZMod p) * X + C (q₀ : ZMod p)
  have hmon : f.Monic := by dsimp only [f]; monicity!
  have hdeg : f.natDegree = 4 := by dsimp only [f]; compute_degree!
  apply irred_deg4_of_no_deg1_deg2 hmon hdeg
  · intro r hr
    unfold noRootMod at h1
    rw [List.all_eq_true] at h1
    have hspec := h1 r.val (List.mem_range.mpr r.val_lt)
    simp only [bne_iff_ne, ne_eq] at hspec
    apply hspec
    have heval : ((polyEvalMod q₂ q₁ q₀ p r.val : ℕ) : ZMod p) = 0 := by
      unfold polyEvalMod
      dsimp only
      set xi : ℤ := (r.val : ℤ)
      set expr : ℤ := xi * xi * xi * xi + q₂ * xi * xi + q₁ * xi + q₀
      have hp_pos : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp.pos
      have hnn : 0 ≤ (expr % (p : ℤ) + (p : ℤ)) % (p : ℤ) := Int.emod_nonneg _ (ne_of_gt hp_pos)
      have hcast : (((((expr % (p : ℤ) + (p : ℤ)) % (p : ℤ)).toNat : ℕ) : ZMod p)) = (expr : ZMod p) := by
        rw [← Int.cast_natCast, Int.toNat_of_nonneg hnn, ZMod.intCast_mod, Int.cast_add,
            ZMod.intCast_mod, Int.cast_natCast, ZMod.natCast_self, add_zero]
      rw [hcast]
      have hexpr_eq : (expr : ZMod p) = f.eval r := by
        dsimp only [expr, xi, f]
        simp [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
              Polynomial.eval_C, ZMod.natCast_zmod_val]; ring
      rw [hexpr_eq, hr]
    have hlt : polyEvalMod q₂ q₁ q₀ p r.val < p := by
      unfold polyEvalMod; dsimp only
      have hp_pos : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp.pos
      have h1' := Int.emod_lt_of_pos (((r.val : ℤ) * (r.val : ℤ) * (r.val : ℤ) * (r.val : ℤ) +
        q₂ * (r.val : ℤ) * (r.val : ℤ) + q₁ * (r.val : ℤ) + q₀) % (p : ℤ) + (p : ℤ)) hp_pos
      omega
    have hdvd : p ∣ polyEvalMod q₂ q₁ q₀ p r.val := (ZMod.natCast_eq_zero_iff _ _).mp heval
    exact Nat.eq_zero_of_dvd_of_lt hdvd hlt
  · intro g hg_mon hg_deg hdvd
    rcases hdvd with ⟨h, hh⟩
    have hh_mon : h.Monic := by
      have hlc : g.leadingCoeff * h.leadingCoeff = 1 := by
        rw [← Polynomial.leadingCoeff_mul, ← hh, hmon.leadingCoeff]
      rw [hg_mon.leadingCoeff, one_mul] at hlc
      exact hlc
    have hh_deg : h.natDegree = 2 := by
      have hsum : g.natDegree + h.natDegree = 4 := by
        rw [← Polynomial.natDegree_mul hg_mon.ne_zero hh_mon.ne_zero, ← hh, hdeg]
      omega
    set a := g.coeff 1
    set b := g.coeff 0
    set c := h.coeff 1
    set d := h.coeff 0
    have hg_eq : g = X ^ 2 + C a * X + C b := by
      ext n; rcases n with _ | _ | _ | n
      · simp [b]
      · simp [a]
      · simp [show g.coeff 2 = 1 by rw [← hg_deg]; exact hg_mon.leadingCoeff]
      · simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : g.natDegree < n + 3)]
    have hh_eq : h = X ^ 2 + C c * X + C d := by
      ext n; rcases n with _ | _ | _ | n
      · simp [d]
      · simp [c]
      · simp [show h.coeff 2 = 1 by rw [← hh_deg]; exact hh_mon.leadingCoeff]
      · simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : h.natDegree < n + 3)]
    have hprod : g * h = X ^ 4 + C (a + c) * X ^ 3 + C (b + d + a * c) * X ^ 2 +
        C (a * d + b * c) * X + C (b * d) := by
      rw [hg_eq, hh_eq]; simp only [map_add, map_mul]; ring
    rw [hprod] at hh
    have hc3 : a + c = 0 := by
      have := congrArg (fun P : (ZMod p)[X] => P.coeff 3) hh
      simp [f, Polynomial.coeff_X_pow, -map_add, -map_mul, -map_intCast] at this; exact this.symm
    have hc2 : b + d + a * c = (q₂ : ZMod p) := by
      have := congrArg (fun P : (ZMod p)[X] => P.coeff 2) hh
      simp [f, Polynomial.coeff_X_pow, -map_add, -map_mul, -map_intCast] at this; exact this.symm
    have hc1 : a * d + b * c = (q₁ : ZMod p) := by
      have := congrArg (fun P : (ZMod p)[X] => P.coeff 1) hh
      simp [f, Polynomial.coeff_X_pow, -map_add, -map_mul, -map_intCast] at this; exact this.symm
    have hc0 : b * d = (q₀ : ZMod p) := by
      have := congrArg (fun P : (ZMod p)[X] => P.coeff 0) hh
      simp [f, Polynomial.coeff_X_pow, -map_add, -map_mul, -map_intCast] at this; exact this.symm
    unfold noQuadMod at h2
    rw [List.all_eq_true] at h2
    have h2a := h2 a.val (List.mem_range.mpr a.val_lt)
    rw [List.all_eq_true] at h2a
    have h2ab := h2a b.val (List.mem_range.mpr b.val_lt)
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq] at h2ab
    have hc_eq : c = -a := by linear_combination hc3
    have hd_eq : d = (q₂ : ZMod p) + a ^ 2 - b := by rw [hc_eq] at hc2; linear_combination hc2
    have h1_zero : (q₁ + (a.val : ℤ) * (b.val : ℤ) - (a.val : ℤ) * ((a.val : ℤ) * (a.val : ℤ) - (b.val : ℤ) + q₂)) % (p : ℤ) = 0 := by
      apply Int.emod_eq_zero_of_dvd
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      have : (((q₁ + (a.val : ℤ) * (b.val : ℤ) - (a.val : ℤ) * ((a.val : ℤ) * (a.val : ℤ) - (b.val : ℤ) + q₂) : ℤ) : ZMod p)) =
          (q₁ : ZMod p) + a * b - a * (a ^ 2 - b + (q₂ : ZMod p)) := by
        push_cast; simp only [ZMod.natCast_zmod_val]; ring
      rw [this]
      rw [hc_eq] at hc1
      linear_combination -hc1 + a * hd_eq
    have h0_zero : (q₀ - (b.val : ℤ) * ((a.val : ℤ) * (a.val : ℤ) - (b.val : ℤ) + q₂)) % (p : ℤ) = 0 := by
      apply Int.emod_eq_zero_of_dvd
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      have : (((q₀ - (b.val : ℤ) * ((a.val : ℤ) * (a.val : ℤ) - (b.val : ℤ) + q₂) : ℤ) : ZMod p)) =
          (q₀ : ZMod p) - b * (a ^ 2 - b + (q₂ : ZMod p)) := by
        push_cast; simp only [ZMod.natCast_zmod_val]; ring
      rw [this]
      linear_combination -hc0 + b * hd_eq
    rcases h2ab with hne1 | hne0
    · exact hne1 h1_zero
    · exact hne0 h0_zero

lemma qA_irred : Irreducible (X ^ 4 + C ((-4 : ℤ) : ℚ) * X ^ 2 + C ((32 : ℤ) : ℚ) * X + C ((36 : ℤ) : ℚ) : ℚ[X]) := by
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  exact irred_rat_of_irred_zmod 11 (-4) 32 36 (irred_zmod_of_checks (-4) 32 36 11 irred_A_mod11.1 irred_A_mod11.2)

lemma qB_irred : Irreducible (X ^ 4 + C ((-4 : ℤ) : ℚ) * X ^ 2 + C ((-8 : ℤ) : ℚ) * X + C ((-2 : ℤ) : ℚ) : ℚ[X]) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact irred_rat_of_irred_zmod 5 (-4) (-8) (-2) (irred_zmod_of_checks (-4) (-8) (-2) 5 irred_B_mod5.1 irred_B_mod5.2)

lemma qC_irred : Irreducible (X ^ 4 + C ((-4 : ℤ) : ℚ) * X ^ 2 + C ((-4 : ℤ) : ℚ) * X + C ((1 : ℤ) : ℚ) : ℚ[X]) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact irred_rat_of_irred_zmod 5 (-4) (-4) 1 (irred_zmod_of_checks (-4) (-4) 1 5 irred_C_mod5.1 irred_C_mod5.2)

def InZ (q : Quartic) (x : A4 q ℚ) : Prop :=
  ∃ y : A4 q ℤ, x = A4.map (Int.castRingHom ℚ) y

lemma InZ_one (q : Quartic) : InZ q 1 := ⟨1, (map_one _).symm⟩
lemma InZ_mul (q : Quartic) (x y : A4 q ℚ) (hx : InZ q x) (hy : InZ q y) : InZ q (x * y) := by
  rcases hx with ⟨x', rfl⟩; rcases hy with ⟨y', rfl⟩
  exact ⟨x' * y', (map_mul _ _ _).symm⟩
lemma InZ_lat4 (q : Quartic) (x : A4 q ℚ) (hx : InZ q x) :
    ∃ a b c d : ℤ, x = ⟨(a : ℚ) / 4, (b : ℚ) / 4, (c : ℚ) / 4, (d : ℚ) / 4⟩ := by
  rcases hx with ⟨y, rfl⟩
  refine ⟨4 * y.a, 4 * y.b, 4 * y.c, 4 * y.d, ?_⟩
  apply A4.mk_eq <;> simp [A4.map]

def InOA (x : A4 qA ℚ) : Prop :=
  ∃ k₀ k₁ k₂ k₃ : ℤ,
    x = ⟨(k₀ : ℚ) + (k₂ : ℚ) / 2, (k₁ : ℚ) + (k₂ : ℚ) + (k₃ : ℚ) / 2,
         (k₂ : ℚ) / 4 + (k₃ : ℚ), (k₃ : ℚ) / 4⟩

lemma InOA_one : InOA 1 := ⟨1, 0, 0, 0, by apply A4.mk_eq <;> simp⟩

lemma InOA_mul (x y : A4 qA ℚ) (hx : InOA x) (hy : InOA y) : InOA (x * y) := by
  rcases hx with ⟨k₀, k₁, k₂, k₃, rfl⟩
  rcases hy with ⟨m₀, m₁, m₂, m₃, rfl⟩
  refine ⟨k₀ * m₀ - 2 * k₁ * m₁ - 4 * (k₁ * m₃ + k₃ * m₁) - k₂ * m₂ - 8 * (k₂ * m₃ + k₃ * m₂) - 22 * k₃ * m₃,
          k₀ * m₁ + k₁ * m₀ - 4 * k₁ * m₁ - (k₂ * m₃ + k₃ * m₂) - 4 * k₃ * m₃,
          k₀ * m₂ + k₂ * m₀ + 4 * k₁ * m₁ - 10 * (k₁ * m₃ + k₃ * m₁) - 2 * k₂ * m₂ - 20 * (k₂ * m₃ + k₃ * m₂) - 64 * k₃ * m₃,
          k₀ * m₃ + k₃ * m₀ + k₁ * m₂ + k₂ * m₁ + 4 * (k₁ * m₃ + k₃ * m₁) + 2 * k₂ * m₂ + 6 * (k₂ * m₃ + k₃ * m₂) + 4 * k₃ * m₃, ?_⟩
  apply A4.mk_eq
  · rw [A4.mul_a]; dsimp only [A4.mul', A4.add', A4.smul', A4.timesZ, qA]; push_cast; ring
  · rw [A4.mul_b]; dsimp only [A4.mul', A4.add', A4.smul', A4.timesZ, qA]; push_cast; ring
  · rw [A4.mul_c]; dsimp only [A4.mul', A4.add', A4.smul', A4.timesZ, qA]; push_cast; ring
  · rw [A4.mul_d]; dsimp only [A4.mul', A4.add', A4.smul', A4.timesZ, qA]; push_cast; ring

lemma InOA_of_int (y : A4 qA ℤ) : InOA (A4.map (Int.castRingHom ℚ) y) := by
  refine ⟨y.a - 2 * y.c + 8 * y.d, y.b - 4 * y.c + 14 * y.d, 4 * y.c - 16 * y.d, 4 * y.d, ?_⟩
  apply A4.mk_eq <;> (simp [A4.map]; try ring)

lemma InOA_lat4 (x : A4 qA ℚ) (hx : InOA x) :
    ∃ a b c d : ℤ, x = ⟨(a : ℚ) / 4, (b : ℚ) / 4, (c : ℚ) / 4, (d : ℚ) / 4⟩ := by
  rcases hx with ⟨k₀, k₁, k₂, k₃, rfl⟩
  refine ⟨4 * k₀ + 2 * k₂, 4 * k₁ + 4 * k₂ + 2 * k₃, k₂ + 4 * k₃, k₃, ?_⟩
  apply A4.mk_eq <;> (push_cast; ring)


/-! ## Section 5 Final Assembly: Certificates and the 5 Thue Equations -/

def evalModel (x₀ y₀ u v : ℤ) : ℤ :=
  u ^ 4 + (2 - 6 * x₀) * u ^ 2 * v ^ 2 + 8 * y₀ * u * v ^ 3 + (37 + 2 * x₀ - 3 * x₀ ^ 2) * v ^ 4

def digit2 (q : Quartic) (p : ℕ) (x : A4 q ℤ) : A4 q ℤ :=
  let y := A4.powMod (p ^ 5) x ((p ^ 12 - 1) * p ^ 2)
  let div : ℤ := ((p ^ 3 : ℕ) : ℤ)
  ⟨0, y.b / div, y.c / div, y.d / div⟩

def normal2 (q : Quartic) (p : ℕ) (U V : A4 q ℤ) : A4 q ℤ :=
  let u := digit2 q p U
  let v := digit2 q p V
  let m : ℤ := ((p ^ 2 : ℕ) : ℤ)
  ⟨0, (u.c * v.d - u.d * v.c) % m, (u.d * v.b - u.b * v.d) % m, (u.b * v.c - u.c * v.b) % m⟩

def dotVec (x y : A4 q ℤ) : ℤ := x.b * y.b + x.c * y.c + x.d * y.d

def isFourthMod (p : ℕ) (val : ℤ) : Bool :=
  let r := (val % (p : ℤ)).toNat
  (List.range (p - 1)).any fun i => ((i + 1) ^ 4) % p == r

lemma digit2_eq_digitJ (q : Quartic) (p : ℕ) (hp : p.Prime) (x : A4 q ℤ) :
    ((digit2 q p x).b : ZMod (p ^ 2)) = (digitJ p (p ^ 12 - 1) 2 x).b ∧
    ((digit2 q p x).c : ZMod (p ^ 2)) = (digitJ p (p ^ 12 - 1) 2 x).c ∧
    ((digit2 q p x).d : ZMod (p ^ 2)) = (digitJ p (p ^ 12 - 1) 2 x).d := by
  have hmod := A4.modZModHom_powMod (q := q) (p ^ 5) x ((p ^ 12 - 1) * p ^ 2)
  rw [← map_pow] at hmod
  have hdiv : ∀ u v : ℤ, (((p ^ 5 : ℕ) : ℤ) ∣ u - v) →
      ((u / ((p ^ 3 : ℕ) : ℤ) : ℤ) : ZMod (p ^ 2)) = ((v / ((p ^ 3 : ℕ) : ℤ) : ℤ) : ZMod (p ^ 2)) := by
    intro u v huv
    rcases huv with ⟨k, hk⟩
    have hu : u = v + ((p ^ 3 : ℕ) : ℤ) * (((p ^ 2 : ℕ) : ℤ) * k) := by
      have h5 : ((p ^ 5 : ℕ) : ℤ) = ((p ^ 3 : ℕ) : ℤ) * ((p ^ 2 : ℕ) : ℤ) := by
        rw [← Nat.cast_mul, ← pow_add]
      rw [h5] at hk; linarith
    have hDne : ((p ^ 3 : ℕ) : ℤ) ≠ 0 := by have := hp.ne_zero; positivity
    rw [hu, Int.add_mul_ediv_left _ _ hDne]
    push_cast
    have hp2 : ((p : ZMod (p ^ 2)) ^ 2) = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
    simp [hp2]
  unfold digit2 digitJ
  dsimp only
  refine ⟨hdiv _ _ ?_, hdiv _ _ ?_, hdiv _ _ ?_⟩
  · have := congrArg A4.b hmod
    dsimp [A4.modZModHom, A4.modZMod] at this
    rwa [← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd] at this
  · have := congrArg A4.c hmod
    dsimp [A4.modZModHom, A4.modZMod] at this
    rwa [← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd] at this
  · have := congrArg A4.d hmod
    dsimp [A4.modZModHom, A4.modZMod] at this
    rwa [← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd] at this

lemma normal2_eq_cross (q : Quartic) (p : ℕ) (hp : p.Prime) (U V : A4 q ℤ) :
    let u := digitJ p (p ^ 12 - 1) 2 U
    let v := digitJ p (p ^ 12 - 1) 2 V
    let n := normal2 q p U V
    (n.b : ZMod (p ^ 2)) = u.c * v.d - u.d * v.c ∧
    (n.c : ZMod (p ^ 2)) = u.d * v.b - u.b * v.d ∧
    (n.d : ZMod (p ^ 2)) = u.b * v.c - u.c * v.b := by
  have hu := digit2_eq_digitJ q p hp U
  have hv := digit2_eq_digitJ q p hp V
  unfold normal2; dsimp only
  refine ⟨?_, ?_, ?_⟩
  · rw [ZMod.intCast_mod]; push_cast; rw [hu.2.1, hu.2.2, hv.2.1, hv.2.2]
  · rw [ZMod.intCast_mod]; push_cast; rw [hu.1, hu.2.2, hv.1, hv.2.2]
  · rw [ZMod.intCast_mod]; push_cast; rw [hu.1, hu.2.1, hv.1, hv.2.1]

/-- Depth-3 congruence for `p = 5`: if `5^3 ∣ (x - y)` and `5 ∣ (y^(5^12 - 1) - 1)`,
then `digitJ 5 (5^12 - 1) 2 x = digitJ 5 (5^12 - 1) 2 y`. -/
lemma digitJ_congr_depth3 {q : Quartic} {x y : A4 q ℤ}
    (hxy : A4.DvdInt ((5 ^ 3 : ℕ) : ℤ) (x - y))
    (hy : A4.DvdInt 5 (y ^ (5 ^ 12 - 1) - 1)) :
    digitJ 5 (5 ^ 12 - 1) 2 x = digitJ 5 (5 ^ 12 - 1) 2 y := by
  have hp5 : Nat.Prime 5 := by decide
  have hodd5 : 2 < 5 := by decide
  set e : ℕ := 5 ^ 12 - 1
  set yinv : A4 q ℤ := y ^ (e * 5 ^ 4 - 1)
  have hy_inv : A4.DvdInt ((5 ^ 5 : ℕ) : ℤ) (y * yinv - 1) := by
    have h1 : y * yinv = (y ^ e) ^ (5 ^ 4) := by
      have hexp : e * 5 ^ 4 - 1 + 1 = e * 5 ^ 4 := by
        have he : 1 ≤ e * 5 ^ 4 := by dsimp only [e]; norm_num
        omega
      dsimp only [yinv]
      rw [← pow_mul, ← pow_succ', hexp]
    rw [h1]; exact pow_pj_dvd hp5 hodd5 hy 4
  rcases A4.dvdInt_iff_exists.mp hxy with ⟨Z, hZ⟩
  set B : A4 q ℤ := yinv * Z
  set E1 : A4 q ℤ := 1 + A4.scalar ((5 ^ 3 : ℕ) : ℤ) * B
  have hcongr : A4.DvdInt ((5 ^ 5 : ℕ) : ℤ) (x - y * E1) := by
    have hdiff : x - y * E1 = (1 - y * yinv) * (A4.scalar ((5 ^ 3 : ℕ) : ℤ) * Z) := by
      have hx : x = y + A4.scalar ((5 ^ 3 : ℕ) : ℤ) * Z := by
        have := sub_add_cancel x y; rw [hZ] at this; rw [← this]; ring
      rw [hx]; dsimp only [E1, B]; ring
    rw [hdiff]
    rcases A4.dvdInt_iff_exists.mp hy_inv with ⟨T, hT⟩
    have h1 : (1 : A4 q ℤ) - y * yinv = A4.scalar ((5 ^ 5 : ℕ) : ℤ) * (-T) := by
      have : (1 : A4 q ℤ) - y * yinv = -(y * yinv - 1) := by abel
      rw [this, hT]; ring
    rw [h1, mul_assoc]
    exact A4.dvdInt_of_scalar_mul dvd_rfl _
  have hdig := digitJ_congr (p := 5) (e := e) (j := 2) hcongr
  have hE1_mod3 : A4.DvdInt ((5 ^ 3 : ℕ) : ℤ) (E1 ^ e - 1) := by
    have h1 : A4.modZModHom q (5 ^ 3) E1 = 1 := by
      have hE1_smul : E1 = 1 + A4.smul' ((5 ^ 3 : ℕ) : ℤ) B := by
        dsimp only [E1]; rw [A4.scalar_mul]
      have h125 : (125 : ZMod (5 ^ 3)) = 0 := by decide
      have h53 : ((5 ^ 3 : ℕ) : ℤ) = 125 := by norm_num
      rw [hE1_smul, h53]
      apply A4.mk_eq <;> (dsimp [A4.modZModHom, A4.modZMod, A4.smul']; push_cast; simp [h125])
    have h2 : A4.modZModHom q (5 ^ 3) (E1 ^ e - 1) = 0 := by
      rw [map_sub, map_pow, map_one, h1, one_pow, sub_self]
    exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (congrArg A4.a h2),
           (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (congrArg A4.b h2),
           (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (congrArg A4.c h2),
           (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (congrArg A4.d h2)⟩
  have hE1_dvd5 : A4.DvdInt 5 (E1 ^ e - 1) := by
    have hd : (5 : ℤ) ∣ ((5 ^ 3 : ℕ) : ℤ) := by decide
    exact ⟨dvd_trans hd hE1_mod3.1, dvd_trans hd hE1_mod3.2.1,
           dvd_trans hd hE1_mod3.2.2.1, dvd_trans hd hE1_mod3.2.2.2⟩
  rw [digitJ_mul hp5 hodd5 hy hE1_dvd5] at hdig
  -- Two applications of `pow_p_step` give `5^5 ∣ (E1^(e * 5^2) - 1)`, so `digitJ 5 e 2 E1 = 0`!
  rcases A4.dvdInt_iff_exists.mp hE1_mod3 with ⟨U3, hU3⟩
  have h3 : E1 ^ e = 1 + A4.scalar ((5 ^ 3 : ℕ) : ℤ) * U3 := by
    have := sub_add_cancel (E1 ^ e) 1; rw [hU3] at this; rw [← this]; ring
  have hstep1 := pow_p_step hp5 hodd5 (k := 3) (by decide) U3
  have h4_dvd : A4.DvdInt ((5 ^ 4 : ℕ) : ℤ) ((E1 ^ e) ^ 5 - 1) := by
    rw [h3]
    have hd : ((5 ^ 4 : ℕ) : ℤ) ∣ ((5 ^ (2 * 3 + 1) : ℕ) : ℤ) := by decide
    have h1' : A4.DvdInt ((5 ^ 4 : ℕ) : ℤ)
        ((1 + A4.scalar ((5 ^ 3 : ℕ) : ℤ) * U3) ^ 5 - (1 + A4.scalar ((5 ^ 4 : ℕ) : ℤ) * U3)) :=
      ⟨dvd_trans hd hstep1.1, dvd_trans hd hstep1.2.1, dvd_trans hd hstep1.2.2.1, dvd_trans hd hstep1.2.2.2⟩
    have h2' : A4.DvdInt ((5 ^ 4 : ℕ) : ℤ) (A4.scalar ((5 ^ 4 : ℕ) : ℤ) * U3) :=
      A4.dvdInt_of_scalar_mul dvd_rfl U3
    have heq : (1 + A4.scalar ((5 ^ 3 : ℕ) : ℤ) * U3) ^ 5 - 1 =
        ((1 + A4.scalar ((5 ^ 3 : ℕ) : ℤ) * U3) ^ 5 - (1 + A4.scalar ((5 ^ 4 : ℕ) : ℤ) * U3)) +
        A4.scalar ((5 ^ 4 : ℕ) : ℤ) * U3 := by abel
    rw [heq]; exact A4.dvdInt_add h1' h2'
  rcases A4.dvdInt_iff_exists.mp h4_dvd with ⟨U4, hU4⟩
  have h4 : (E1 ^ e) ^ 5 = 1 + A4.scalar ((5 ^ 4 : ℕ) : ℤ) * U4 := by
    have := sub_add_cancel ((E1 ^ e) ^ 5) 1; rw [hU4] at this; rw [← this]; ring
  have hstep2 := pow_p_step hp5 hodd5 (k := 4) (by decide) U4
  have h5_dvd : A4.DvdInt ((5 ^ 5 : ℕ) : ℤ) (E1 ^ (e * 5 ^ 2) - 1) := by
    have hpow : E1 ^ (e * 5 ^ 2) = ((E1 ^ e) ^ 5) ^ 5 := by rw [show (5 : ℕ) ^ 2 = 5 * 5 by rfl, ← pow_mul, ← pow_mul]
    rw [hpow, h4]
    have hd : ((5 ^ 5 : ℕ) : ℤ) ∣ ((5 ^ (2 * 4 + 1) : ℕ) : ℤ) := by decide
    have h1' : A4.DvdInt ((5 ^ 5 : ℕ) : ℤ)
        ((1 + A4.scalar ((5 ^ 4 : ℕ) : ℤ) * U4) ^ 5 - (1 + A4.scalar ((5 ^ 5 : ℕ) : ℤ) * U4)) :=
      ⟨dvd_trans hd hstep2.1, dvd_trans hd hstep2.2.1, dvd_trans hd hstep2.2.2.1, dvd_trans hd hstep2.2.2.2⟩
    have h2' : A4.DvdInt ((5 ^ 5 : ℕ) : ℤ) (A4.scalar ((5 ^ 5 : ℕ) : ℤ) * U4) :=
      A4.dvdInt_of_scalar_mul dvd_rfl U4
    have heq : (1 + A4.scalar ((5 ^ 4 : ℕ) : ℤ) * U4) ^ 5 - 1 =
        ((1 + A4.scalar ((5 ^ 4 : ℕ) : ℤ) * U4) ^ 5 - (1 + A4.scalar ((5 ^ 5 : ℕ) : ℤ) * U4)) +
        A4.scalar ((5 ^ 5 : ℕ) : ℤ) * U4 := by abel
    rw [heq]; exact A4.dvdInt_add h1' h2'
  have hE1_zero : digitJ 5 e 2 E1 = 0 := by
    rcases A4.dvdInt_iff_exists.mp h5_dvd with ⟨U5, hU5⟩
    have hpow : E1 ^ (e * 5 ^ 2) = 1 + A4.scalar ((5 ^ 5 : ℕ) : ℤ) * U5 := by
      have := sub_add_cancel (E1 ^ (e * 5 ^ 2)) 1; rw [hU5] at this; rw [← this]; ring
    unfold digitJ; dsimp only
    have hdiv5 : ∀ z : ℤ, ((((5 ^ 5 : ℕ) : ℤ) * z / ((5 ^ 3 : ℕ) : ℤ) : ℤ) : ZMod (5 ^ 2)) = 0 := by
      intro z
      have h1 : ((5 ^ 5 : ℕ) : ℤ) * z = ((5 ^ 3 : ℕ) : ℤ) * (((5 ^ 2 : ℕ) : ℤ) * z) := by ring
      rw [h1, Int.mul_ediv_cancel_left _ (by decide)]
      have h25 : ((5 ^ 2 : ℕ) : ZMod (5 ^ 2)) = 0 := ZMod.natCast_self (5 ^ 2)
      rw [Int.cast_mul, Int.cast_natCast, h25, zero_mul]
    apply A4.mk_eq
    · rw [hpow]; simp only [A4.add_a, A4.one_a, add_sub_cancel_left, A4.scalar_mul, A4.smul']; exact hdiv5 U5.a
    · rw [hpow]; simp only [A4.add_b, A4.one_b, zero_add, A4.scalar_mul, A4.smul']; exact hdiv5 U5.b
    · rw [hpow]; simp only [A4.add_c, A4.one_c, zero_add, A4.scalar_mul, A4.smul']; exact hdiv5 U5.c
    · rw [hpow]; simp only [A4.add_d, A4.one_d, zero_add, A4.scalar_mul, A4.smul']; exact hdiv5 U5.d
  rw [hE1_zero, add_zero] at hdig
  exact hdig


/-! ## Final 5 Thue Certificates and `solve_all_five_thue` -/

def thetaM3 : A4 qB ℤ := ⟨-2, -2, 1, 0⟩
def theta1  : A4 qA ℤ := ⟨0, 1, 0, 0⟩
def theta3  : A4 qC ℤ := ⟨0, -2, 0, 0⟩
def theta7  : A4 qC ℤ := ⟨-6, -8, 0, 2⟩
def theta13 : A4 qB ℤ := ⟨2, -2, -1, 0⟩

def uA : A4 qA ℤ := ⟨1, 1, 0, 0⟩
def vA : A4 qA ℤ := ⟨2, 4, 1, 0⟩
def uB : A4 qB ℤ := ⟨1, 4, 1, -1⟩
def vB : A4 qB ℤ := ⟨1, 4, 2, 0⟩
def uC : A4 qC ℤ := ⟨0, 1, 0, 0⟩
def vC : A4 qC ℤ := ⟨0, 4, 3, -2⟩

lemma det_fin4 {R : Type*} [CommRing R] (M : Matrix (Fin 4) (Fin 4) R) :
    M.det =
      M 0 0 * (M 1 1 * (M 2 2 * M 3 3 - M 2 3 * M 3 2) - M 1 2 * (M 2 1 * M 3 3 - M 2 3 * M 3 1) + M 1 3 * (M 2 1 * M 3 2 - M 2 2 * M 3 1)) -
      M 0 1 * (M 1 0 * (M 2 2 * M 3 3 - M 2 3 * M 3 2) - M 1 2 * (M 2 0 * M 3 3 - M 2 3 * M 3 0) + M 1 3 * (M 2 0 * M 3 2 - M 2 2 * M 3 0)) +
      M 0 2 * (M 1 0 * (M 2 1 * M 3 3 - M 2 3 * M 3 1) - M 1 1 * (M 2 0 * M 3 3 - M 2 3 * M 3 0) + M 1 3 * (M 2 0 * M 3 1 - M 2 1 * M 3 0)) -
      M 0 3 * (M 1 0 * (M 2 1 * M 3 2 - M 2 2 * M 3 1) - M 1 1 * (M 2 0 * M 3 2 - M 2 2 * M 3 0) + M 1 2 * (M 2 0 * M 3 1 - M 2 1 * M 3 0)) := by
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_four, Matrix.det_fin_three, Matrix.submatrix, Fin.succAbove]
  ring

lemma vec4_three {α : Type*} (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 3 = d := rfl

lemma A4.scalar_one {q : Quartic} {R : Type*} [CommRing R] : (A4.scalar 1 : A4 q R) = 1 := rfl
lemma A4.scalar_add {q : Quartic} {R : Type*} [CommRing R] (r s : R) :
    (A4.scalar (r + s) : A4 q R) = A4.scalar r + A4.scalar s := by
  apply A4.mk_eq <;> simp [A4.scalar]
lemma A4.scalar_sub {q : Quartic} {R : Type*} [CommRing R] (r s : R) :
    (A4.scalar (r - s) : A4 q R) = A4.scalar r - A4.scalar s := by
  apply A4.mk_eq <;> simp [A4.scalar]
lemma A4.scalar_neg {q : Quartic} {R : Type*} [CommRing R] (r : R) :
    (A4.scalar (-r) : A4 q R) = -A4.scalar r := by
  apply A4.mk_eq <;> simp [A4.scalar]
lemma A4.scalar_mul_scalar {q : Quartic} {R : Type*} [CommRing R] (r s : R) :
    (A4.scalar (r * s) : A4 q R) = A4.scalar r * A4.scalar s := by
  rw [A4.scalar_mul]; apply A4.mk_eq <;> simp [A4.smul', A4.scalar]

lemma norm_thetaM3 (u v : ℤ) :
    (A4.scalar u - A4.scalar v * thetaM3 : A4 qB ℤ).norm = evalModel (-3) 4 u v := by
  have hx : (A4.scalar u - A4.scalar v * thetaM3 : A4 qB ℤ) = ⟨u + 2 * v, 2 * v, -v, 0⟩ := by
    rw [A4.scalar_mul]; apply A4.mk_eq <;> (simp [A4.scalar, A4.smul', thetaM3]; try ring)
  rw [hx]; unfold A4.norm; rw [det_fin4]
  simp only [A4.mulMat, A4.timesZ, A4.vec, evalModel, qB, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, vec4_three, Matrix.head_cons, Matrix.tail_cons, Fin.isValue]
  ring

lemma norm_theta1 (u v : ℤ) :
    (A4.scalar u - A4.scalar v * theta1 : A4 qA ℤ).norm = evalModel 1 4 u v := by
  have hx : (A4.scalar u - A4.scalar v * theta1 : A4 qA ℤ) = ⟨u, -v, 0, 0⟩ := by
    rw [A4.scalar_mul]; apply A4.mk_eq <;> (simp [A4.scalar, A4.smul', theta1]; try ring)
  rw [hx]; unfold A4.norm; rw [det_fin4]
  simp only [A4.mulMat, A4.timesZ, A4.vec, evalModel, qA, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, vec4_three, Matrix.head_cons, Matrix.tail_cons, Fin.isValue]
  ring

lemma norm_theta3 (u v : ℤ) :
    (A4.scalar u - A4.scalar v * theta3 : A4 qC ℤ).norm = evalModel 3 4 u v := by
  have hx : (A4.scalar u - A4.scalar v * theta3 : A4 qC ℤ) = ⟨u, 2 * v, 0, 0⟩ := by
    rw [A4.scalar_mul]; apply A4.mk_eq <;> (simp [A4.scalar, A4.smul', theta3]; try ring)
  rw [hx]; unfold A4.norm; rw [det_fin4]
  simp only [A4.mulMat, A4.timesZ, A4.vec, evalModel, qC, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, vec4_three, Matrix.head_cons, Matrix.tail_cons, Fin.isValue]
  ring

lemma norm_theta7 (u v : ℤ) :
    (A4.scalar u - A4.scalar v * theta7 : A4 qC ℤ).norm = evalModel 7 16 u v := by
  have hx : (A4.scalar u - A4.scalar v * theta7 : A4 qC ℤ) = ⟨u + 6 * v, 8 * v, 0, -2 * v⟩ := by
    rw [A4.scalar_mul]; apply A4.mk_eq <;> (simp [A4.scalar, A4.smul', theta7]; try ring)
  rw [hx]; unfold A4.norm; rw [det_fin4]
  simp only [A4.mulMat, A4.timesZ, A4.vec, evalModel, qC, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, vec4_three, Matrix.head_cons, Matrix.tail_cons, Fin.isValue]
  ring

lemma norm_theta13 (u v : ℤ) :
    (A4.scalar u - A4.scalar v * theta13 : A4 qB ℤ).norm = evalModel 13 44 u v := by
  have hx : (A4.scalar u - A4.scalar v * theta13 : A4 qB ℤ) = ⟨u - 2 * v, 2 * v, v, 0⟩ := by
    rw [A4.scalar_mul]; apply A4.mk_eq <;> (simp [A4.scalar, A4.smul', theta13]; try ring)
  rw [hx]; unfold A4.norm; rw [det_fin4]
  simp only [A4.mulMat, A4.timesZ, A4.vec, evalModel, qB, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, vec4_three, Matrix.head_cons, Matrix.tail_cons, Fin.isValue]
  ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
lemma normal_certs_ok :
    normal2 qB 13 uB vB = ⟨0, 116, 44, 140⟩ ∧
    normal2 qA 3 uA vA = ⟨0, 4, 6, 1⟩ ∧
    normal2 qC 3 uC vC = ⟨0, 2, 8, 0⟩ ∧
    normal2 qB 5 uB vB = ⟨0, 22, 7, 18⟩ := by
  decide +kernel

set_option maxRecDepth 100000 in
lemma residues_four_ok :
    ((List.range 13).all fun t => !isFourthMod 13 (evalModel (-3) 4 1 t) || t == 0) = true ∧
    isFourthMod 13 (evalModel (-3) 4 0 1) = false ∧
    ((List.range 3).all fun t => !isFourthMod 3 (evalModel 1 4 1 t) || t == 0 || t == 2) = true ∧
    isFourthMod 3 (evalModel 1 4 0 1) = false ∧
    ((List.range 3).all fun t => !isFourthMod 3 (evalModel 3 4 1 t) || t == 0) = true ∧
    ((List.range 3).all fun t => !isFourthMod 3 (evalModel 7 16 1 t) || t == 0 || t == 2) = true ∧
    isFourthMod 3 (evalModel 7 16 0 1) = false := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
lemma residues_case13_ok :
    ((List.range 125).all fun t =>
      !isFourthMod 5 (evalModel 13 44 1 t) ||
      dotVec ⟨0, 22, 7, 18⟩ (digit2 qB 5 (1 - A4.scalar (t : ℤ) * theta13)) % 25 != 0 ||
      t % 5 == 0) = true ∧
    ((List.range 25).all fun k =>
      let t : ℤ := 5 * (k : ℤ)
      !isFourthMod 5 (evalModel 13 44 t 1) ||
      dotVec ⟨0, 22, 7, 18⟩ (digit2 qB 5 (A4.scalar t - theta13)) % 25 != 0 ||
      t % 25 == 15) = true := by
  decide +kernel

def centerDeriv (q : Quartic) (p : ℕ) (N W₀ dir : A4 q ℤ) : ℤ :=
  let m := p ^ 2
  let inv := A4.powMod m W₀ ((p ^ 12 - 1) * p - 1)
  dotVec N (A4.mulMod (m : ℤ) inv dir) % (m : ℤ)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
lemma deriv_certs_ok :
    centerDeriv qB 13 ⟨0, 116, 44, 140⟩ 1 thetaM3 % 13 ≠ 0 ∧
    centerDeriv qA 3 ⟨0, 4, 6, 1⟩ 1 theta1 % 3 ≠ 0 ∧
    centerDeriv qA 3 ⟨0, 4, 6, 1⟩ (A4.scalar (-1) - theta1) theta1 % 3 ≠ 0 ∧
    centerDeriv qC 3 ⟨0, 2, 8, 0⟩ 1 theta3 % 3 ≠ 0 ∧
    centerDeriv qC 3 ⟨0, 2, 8, 0⟩ (-theta3) 1 % 3 ≠ 0 ∧
    centerDeriv qC 3 ⟨0, 2, 8, 0⟩ 1 theta7 % 3 ≠ 0 ∧
    centerDeriv qC 3 ⟨0, 2, 8, 0⟩ (A4.scalar 2 - theta7) theta7 % 3 ≠ 0 ∧
    centerDeriv qB 5 ⟨0, 22, 7, 18⟩ 1 theta13 % 5 ≠ 0 ∧
    centerDeriv qB 5 ⟨0, 22, 7, 18⟩ (A4.scalar 5 - A4.scalar 2 * theta13) 1 % 25 ≠ 0 := by
  decide +kernel

lemma deriv_bridge {q : Quartic} {p d : ℕ} [Fact p.Prime] (hodd : 2 < p)
    (hd1 : 1 ≤ d) (hd2 : d ≤ 2)
    {U V W₀ dir N : A4 q ℤ}
    (hU : A4.DvdInt (p : ℤ) (U ^ (p ^ 12 - 1) - 1))
    (hV : A4.DvdInt (p : ℤ) (V ^ (p ^ 12 - 1) - 1))
    (hW₀ : A4.DvdInt (p : ℤ) (W₀ ^ (p ^ 12 - 1) - 1))
    (hN : normal2 q p U V = N)
    (hcert : centerDeriv q p N W₀ dir % ((p ^ d : ℕ) : ℤ) ≠ 0) :
    ∀ inv : A4 q ℤ, A4.DvdInt ((p ^ d : ℕ) : ℤ) (W₀ * inv - 1) →
      let u := digitJ p (p ^ 12 - 1) d U
      let v := digitJ p (p ^ 12 - 1) d V
      let z := A4.modZModHom q (p ^ d) (inv * dir)
      (u.c * v.d - u.d * v.c) * z.b + (u.d * v.b - u.b * v.d) * z.c +
        (u.b * v.c - u.c * v.b) * z.d ≠ 0 := by
  have hp : p.Prime := Fact.out
  intro inv hinv
  let inv0 := A4.powMod (p ^ 2) W₀ ((p ^ 12 - 1) * p - 1)
  have hinv0_mod : A4.modZModHom q (p ^ 2) (W₀ * inv0) = 1 := by
    rw [map_mul, A4.modZModHom_powMod, ← pow_succ']
    have hexp : (p ^ 12 - 1) * p - 1 + 1 = (p ^ 12 - 1) * p := by
      have h1 : 1 ≤ p ^ 12 - 1 := by
        have h2 : 2 ^ 12 ≤ p ^ 12 := Nat.pow_le_pow_left (by omega) 12
        omega
      have : 1 ≤ (p ^ 12 - 1) * p := Nat.mul_pos h1 hp.pos
      omega
    rw [hexp, ← map_pow]
    have hpow := pow_pj_dvd hp hodd hW₀ 1
    rw [pow_one, ← pow_mul] at hpow
    exact A4.modZModHom_eq_one_of_dvdInt hpow
  -- Project `inv0` and `inv` to `A4 q (ZMod (p ^ d))` — both are inverses of `W₀`, so equal!
  have hinv_eq : A4.modZModHom q (p ^ d) inv = A4.modZModHom q (p ^ d) inv0 := by
    have h1 : A4.modZModHom q (p ^ d) (W₀ * inv) = 1 := A4.modZModHom_eq_one_of_dvdInt hinv
    have h2 : A4.modZModHom q (p ^ d) (W₀ * inv0) = 1 := by
      let f := A4.map (q := q) (ZMod.castHom (Nat.pow_dvd_pow p hd2) (ZMod (p ^ d)))
      have hcomp : ∀ x : A4 q ℤ, f (A4.modZModHom q (p ^ 2) x) = A4.modZModHom q (p ^ d) x := by
        intro x; apply A4.mk_eq <;> simp [f, A4.map, A4.modZModHom, A4.modZMod, ZMod.cast_intCast (Nat.pow_dvd_pow p hd2)]
      rw [← hcomp, hinv0_mod, map_one]
    rw [map_mul] at h1 h2
    calc A4.modZModHom q (p ^ d) inv
        = 1 * A4.modZModHom q (p ^ d) inv := (one_mul _).symm
      _ = (A4.modZModHom q (p ^ d) W₀ * A4.modZModHom q (p ^ d) inv0) * A4.modZModHom q (p ^ d) inv := by rw [h2]
      _ = (A4.modZModHom q (p ^ d) W₀ * A4.modZModHom q (p ^ d) inv) * A4.modZModHom q (p ^ d) inv0 := by ring
      _ = 1 * A4.modZModHom q (p ^ d) inv0 := by rw [h1]
      _ = A4.modZModHom q (p ^ d) inv0 := one_mul _
  -- Reduce `normal2 q p U V = N` from `ZMod (p ^ 2)` to `ZMod (p ^ d)`
  have hcross2 := normal2_eq_cross q p hp U V
  rw [hN] at hcross2
  have hredU := digitJ_reduce_le hp hodd hU hd2
  have hredV := digitJ_reduce_le hp hodd hV hd2
  let f := ZMod.castHom (Nat.pow_dvd_pow p hd2) (ZMod (p ^ d))
  have hNb : (N.b : ZMod (p ^ d)) = (digitJ p (p ^ 12 - 1) d U).c * (digitJ p (p ^ 12 - 1) d V).d -
      (digitJ p (p ^ 12 - 1) d U).d * (digitJ p (p ^ 12 - 1) d V).c := by
    have := congrArg f hcross2.1
    rw [map_intCast, map_sub, map_mul, map_mul, hredU.2.1, hredU.2.2, hredV.2.1, hredV.2.2] at this
    exact this
  have hNc : (N.c : ZMod (p ^ d)) = (digitJ p (p ^ 12 - 1) d U).d * (digitJ p (p ^ 12 - 1) d V).b -
      (digitJ p (p ^ 12 - 1) d U).b * (digitJ p (p ^ 12 - 1) d V).d := by
    have := congrArg f hcross2.2.1
    rw [map_intCast, map_sub, map_mul, map_mul, hredU.1, hredU.2.2, hredV.1, hredV.2.2] at this
    exact this
  have hNd : (N.d : ZMod (p ^ d)) = (digitJ p (p ^ 12 - 1) d U).b * (digitJ p (p ^ 12 - 1) d V).c -
      (digitJ p (p ^ 12 - 1) d U).c * (digitJ p (p ^ 12 - 1) d V).b := by
    have := congrArg f hcross2.2.2
    rw [map_intCast, map_sub, map_mul, map_mul, hredU.1, hredU.2.1, hredV.1, hredV.2.1] at this
    exact this
  have hprod_eq : A4.modZModHom q (p ^ d) (inv * dir) =
      A4.modZModHom q (p ^ d) (A4.mulMod ((p ^ 2 : ℕ) : ℤ) inv0 dir) := by
    rw [map_mul, hinv_eq]
    have hmul2 := A4.modZModHom_mulMod (q := q) (p ^ 2) inv0 dir
    let fm := A4.map (q := q) (ZMod.castHom (Nat.pow_dvd_pow p hd2) (ZMod (p ^ d)))
    have hcomp : ∀ x : A4 q ℤ, fm (A4.modZModHom q (p ^ 2) x) = A4.modZModHom q (p ^ d) x := by
      intro x; apply A4.mk_eq <;> simp [fm, A4.map, A4.modZModHom, A4.modZMod, ZMod.cast_intCast (Nat.pow_dvd_pow p hd2)]
    have := congrArg fm hmul2
    rw [hcomp, map_mul, hcomp, hcomp] at this
    exact this.symm
  dsimp only
  rw [← hNb, ← hNc, ← hNd, hprod_eq]
  intro h0
  apply hcert
  have hdvd : ((p ^ d : ℕ) : ℤ) ∣ dotVec N (A4.mulMod ((p ^ 2 : ℕ) : ℤ) inv0 dir) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    unfold dotVec; push_cast
    simpa [A4.modZModHom, A4.modZMod] using h0
  unfold centerDeriv; dsimp only
  have hsub : ((p ^ d : ℕ) : ℤ) ∣ dotVec N (A4.mulMod ((p ^ 2 : ℕ) : ℤ) inv0 dir) % ((p ^ 2 : ℕ) : ℤ) := by
    have hd2_dvd : ((p ^ d : ℕ) : ℤ) ∣ ((p ^ 2 : ℕ) : ℤ) := by exact_mod_cast Nat.pow_dvd_pow p hd2
    have hrem := Int.mul_ediv_add_emod (dotVec N (A4.mulMod ((p ^ 2 : ℕ) : ℤ) inv0 dir)) ((p ^ 2 : ℕ) : ℤ)
    have hmul_dvd : ((p ^ d : ℕ) : ℤ) ∣ ((p ^ 2 : ℕ) : ℤ) * (dotVec N (A4.mulMod ((p ^ 2 : ℕ) : ℤ) inv0 dir) / ((p ^ 2 : ℕ) : ℤ)) :=
      dvd_mul_of_dvd_left hd2_dvd _
    have hdiff : dotVec N (A4.mulMod ((p ^ 2 : ℕ) : ℤ) inv0 dir) % ((p ^ 2 : ℕ) : ℤ) =
        dotVec N (A4.mulMod ((p ^ 2 : ℕ) : ℤ) inv0 dir) -
        ((p ^ 2 : ℕ) : ℤ) * (dotVec N (A4.mulMod ((p ^ 2 : ℕ) : ℤ) inv0 dir) / ((p ^ 2 : ℕ) : ℤ)) :=
      eq_sub_of_add_eq' hrem
    rw [hdiff]; exact dvd_sub hdvd hmul_dvd
  exact Int.emod_eq_zero_of_dvd hsub


/-! ## The 5 Thue Case Solvers -/

lemma rel_to_pos {q : Quartic} {U V W : A4 q ℤ} {s : ℤ} (hs : s ≠ 0)
    (U_u V_u W_u : (A4 q ℚ)ˣ)
    (hU : U_u.val = A4.map (Int.castRingHom ℚ) U)
    (hV : A4.scalar (s : ℚ) * V_u.val = A4.map (Int.castRingHom ℚ) V)
    (hW : W_u.val = A4.map (Int.castRingHom ℚ) W)
    {a b c : ℤ} (hrel : U_u ^ (2 * a) * V_u ^ (2 * b) * W_u ^ (2 * c) = 1) :
    ∃ (a1 a2 b1 b2 c1 c2 m1 m2 : ℕ),
      (a1 : ℤ) - (a2 : ℤ) = 2 * a ∧ (b1 : ℤ) - (b2 : ℤ) = 2 * b ∧ (c1 : ℤ) - (c2 : ℤ) = 2 * c ∧
      (A4.scalar s : A4 q ℤ) ^ m1 * U ^ a1 * V ^ b1 * W ^ c1 =
      (A4.scalar s : A4 q ℤ) ^ m2 * U ^ a2 * V ^ b2 * W ^ c2 := by
  let a1 : ℕ := (max (2 * a) 0).toNat
  let a2 : ℕ := (max (-(2 * a)) 0).toNat
  let b1 : ℕ := (max (2 * b) 0).toNat
  let b2 : ℕ := (max (-(2 * b)) 0).toNat
  let c1 : ℕ := (max (2 * c) 0).toNat
  let c2 : ℕ := (max (-(2 * c)) 0).toNat
  have ha : (a1 : ℤ) - (a2 : ℤ) = 2 * a := by omega
  have hb : (b1 : ℤ) - (b2 : ℤ) = 2 * b := by omega
  have hc : (c1 : ℤ) - (c2 : ℤ) = 2 * c := by omega
  refine ⟨a1, a2, b1, b2, c1, c2, b2, b1, ha, hb, hc, ?_⟩
  have hrel_u : U_u ^ a1 * V_u ^ b1 * W_u ^ c1 = U_u ^ a2 * V_u ^ b2 * W_u ^ c2 := by
    have h1 : (U_u ^ a1 * V_u ^ b1 * W_u ^ c1) * (U_u ^ a2 * V_u ^ b2 * W_u ^ c2)⁻¹ = 1 := by
      have h1' : (U_u ^ a1 * V_u ^ b1 * W_u ^ c1) * (U_u ^ a2 * V_u ^ b2 * W_u ^ c2)⁻¹ =
          U_u ^ ((a1 : ℤ) - (a2 : ℤ)) * V_u ^ ((b1 : ℤ) - (b2 : ℤ)) * W_u ^ ((c1 : ℤ) - (c2 : ℤ)) := by
        simp only [zpow_sub, zpow_natCast, mul_inv_rev]
        ac_rfl
      rw [h1', ha, hb, hc, hrel]
    exact mul_inv_eq_one.mp h1
  have hval : U_u.val ^ a1 * V_u.val ^ b1 * W_u.val ^ c1 =
      U_u.val ^ a2 * V_u.val ^ b2 * W_u.val ^ c2 := by
    have := congrArg Units.val hrel_u
    simpa [Units.val_mul, Units.val_pow_eq_pow_val] using this
  have hmul_s := congrArg (fun x => (A4.scalar (s : ℚ) : A4 q ℚ) ^ (b1 + b2) * x) hval
  have hL : (A4.scalar (s : ℚ) : A4 q ℚ) ^ (b1 + b2) * (U_u.val ^ a1 * V_u.val ^ b1 * W_u.val ^ c1) =
      A4.map (Int.castRingHom ℚ) ((A4.scalar s : A4 q ℤ) ^ b2 * U ^ a1 * V ^ b1 * W ^ c1) := by
    simp only [map_mul, map_pow, ← hU, ← hV, ← hW]
    have hsc : A4.map (Int.castRingHom ℚ) (A4.scalar s : A4 q ℤ) = A4.scalar (s : ℚ) := by
      apply A4.mk_eq <;> simp [A4.map, A4.scalar]
    rw [hsc, pow_add, mul_pow]; ring
  have hR : (A4.scalar (s : ℚ) : A4 q ℚ) ^ (b1 + b2) * (U_u.val ^ a2 * V_u.val ^ b2 * W_u.val ^ c2) =
      A4.map (Int.castRingHom ℚ) ((A4.scalar s : A4 q ℤ) ^ b1 * U ^ a2 * V ^ b2 * W ^ c2) := by
    simp only [map_mul, map_pow, ← hU, ← hV, ← hW]
    have hsc : A4.map (Int.castRingHom ℚ) (A4.scalar s : A4 q ℤ) = A4.scalar (s : ℚ) := by
      apply A4.mk_eq <;> simp [A4.map, A4.scalar]
    rw [hsc, pow_add, mul_pow]; ring
  rw [hL, hR] at hmul_s
  apply A4.mk_eq
  · exact Int.cast_injective (congrArg A4.a hmul_s)
  · exact Int.cast_injective (congrArg A4.b hmul_s)
  · exact Int.cast_injective (congrArg A4.c hmul_s)
  · exact Int.cast_injective (congrArg A4.d hmul_s)

lemma isFourthMod_of_eval_one {x₀ y₀ u v : ℤ} {p : ℕ} (hp : p.Prime)
    (heval : evalModel x₀ y₀ u v = 1) :
    (¬ ((p : ℤ) ∣ u) →
      ∃ t : ℕ, t < p ∧ ((p : ℤ) ∣ v - (t : ℤ) * u) ∧ isFourthMod p (evalModel x₀ y₀ 1 t) = true) ∧
    (((p : ℤ) ∣ u) → isFourthMod p (evalModel x₀ y₀ 0 1) = true) := by
  have : Fact p.Prime := ⟨hp⟩
  constructor
  · intro hpu
    have hu_ne : (u : ZMod p) ≠ 0 := fun h0 => hpu ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0)
    set tZ : ZMod p := (v : ZMod p) * (u : ZMod p)⁻¹
    refine ⟨tZ.val, tZ.val_lt, ?_, ?_⟩
    · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast; simp only [ZMod.natCast_zmod_val, tZ]
      rw [mul_assoc, inv_mul_cancel₀ hu_ne, mul_one, sub_self]
    · unfold isFourthMod
      rw [List.any_eq_true]
      set rZ : ZMod p := (u : ZMod p)⁻¹
      have hr_ne : rZ ≠ 0 := inv_ne_zero hu_ne
      have hr_pos : 0 < rZ.val := Nat.pos_of_ne_zero (fun h => hr_ne ((ZMod.val_eq_zero rZ).mp h))
      refine ⟨rZ.val - 1, List.mem_range.mpr (by have := rZ.val_lt; omega), ?_⟩
      simp only [beq_iff_eq]
      have hr1 : rZ.val - 1 + 1 = rZ.val := by omega
      rw [hr1]
      have hmod_eq : ((evalModel x₀ y₀ 1 (tZ.val : ℤ) : ℤ) : ZMod p) = rZ ^ 4 := by
        have hhom : (evalModel x₀ y₀ 1 (tZ.val : ℤ) : ZMod p) =
            (evalModel x₀ y₀ u v : ZMod p) * rZ ^ 4 := by
          unfold evalModel; push_cast; simp only [ZMod.natCast_zmod_val, tZ, rZ]
          have hmul : (u : ZMod p) * (u : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ hu_ne
          linear_combination (-(u : ZMod p) ^ 3 * (u : ZMod p)⁻¹ ^ 3 - (u : ZMod p) ^ 2 * (u : ZMod p)⁻¹ ^ 2 -
            (u : ZMod p) * (u : ZMod p)⁻¹ - 1 - (2 - 6 * (x₀ : ZMod p)) * (v : ZMod p) ^ 2 * (u : ZMod p)⁻¹ ^ 2 *
              ((u : ZMod p) * (u : ZMod p)⁻¹ + 1) -
            8 * (y₀ : ZMod p) * (v : ZMod p) ^ 3 * (u : ZMod p)⁻¹ ^ 3) * hmul
        rw [hhom, heval]; simp
      have hcast_lhs : ((((rZ.val ^ 4 % p : ℕ) : ℕ) : ZMod p)) = rZ ^ 4 := by
        rw [← Int.cast_natCast, Int.natCast_emod, ZMod.intCast_mod, Int.cast_natCast, Nat.cast_pow, ZMod.natCast_zmod_val]
      have hcast_rhs : ((((evalModel x₀ y₀ 1 (tZ.val : ℤ) % (p : ℤ)).toNat : ℕ) : ZMod p)) = rZ ^ 4 := by
        have hp_ne : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
        rw [← Int.cast_natCast, Int.toNat_of_nonneg (Int.emod_nonneg _ hp_ne),
            ZMod.intCast_mod, hmod_eq]
      have hlt1 : rZ.val ^ 4 % p < p := Nat.mod_lt _ hp.pos
      have hlt2 : (evalModel x₀ y₀ 1 (tZ.val : ℤ) % (p : ℤ)).toNat < p := by
        have hp_pos : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp.pos
        have := Int.emod_lt_of_pos (evalModel x₀ y₀ 1 (tZ.val : ℤ)) hp_pos
        omega
      have hEq : ((rZ.val ^ 4 % p : ℕ) : ZMod p) = ((evalModel x₀ y₀ 1 (tZ.val : ℤ) % (p : ℤ)).toNat : ZMod p) := by
        rw [hcast_lhs, hcast_rhs]
      have := congrArg ZMod.val hEq
      rwa [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at this
  · intro hpu
    have hpv : ¬ ((p : ℤ) ∣ v) := by
      intro hpv
      have hd : (p : ℤ) ∣ evalModel x₀ y₀ u v := by
        rcases hpu with ⟨u', rfl⟩; rcases hpv with ⟨v', rfl⟩
        unfold evalModel
        refine ⟨(p : ℤ) ^ 3 * (u' ^ 4 + (2 - 6 * x₀) * u' ^ 2 * v' ^ 2 +
          8 * y₀ * u' * v' ^ 3 + (37 + 2 * x₀ - 3 * x₀ ^ 2) * v' ^ 4), ?_⟩
        ring
      rw [heval] at hd
      exact hp.not_dvd_one (Int.ofNat_dvd.mp hd)
    have hv_ne : (v : ZMod p) ≠ 0 := fun h0 => hpv ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0)
    have hu0 : (u : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hpu
    unfold isFourthMod
    rw [List.any_eq_true]
    set rZ : ZMod p := (v : ZMod p)⁻¹
    have hr_ne : rZ ≠ 0 := inv_ne_zero hv_ne
    have hr_pos : 0 < rZ.val := Nat.pos_of_ne_zero (fun h => hr_ne ((ZMod.val_eq_zero rZ).mp h))
    refine ⟨rZ.val - 1, List.mem_range.mpr (by have := rZ.val_lt; omega), ?_⟩
    simp only [beq_iff_eq]
    have hr1 : rZ.val - 1 + 1 = rZ.val := by omega
    rw [hr1]
    have hmod_eq : ((evalModel x₀ y₀ 0 1 : ℤ) : ZMod p) = rZ ^ 4 := by
      have hhom : (evalModel x₀ y₀ 0 1 : ZMod p) = (evalModel x₀ y₀ u v : ZMod p) * rZ ^ 4 := by
        unfold evalModel; push_cast; rw [hu0]; simp only [rZ]
        have hmul : (v : ZMod p) * (v : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ hv_ne
        have h4 : (v : ZMod p) ^ 4 * (v : ZMod p)⁻¹ ^ 4 = 1 := by
          rw [← mul_pow, hmul, one_pow]
        linear_combination -(37 + 2 * (x₀ : ZMod p) - 3 * (x₀ : ZMod p) ^ 2) * h4
      rw [hhom, heval]; simp
    have hcast_lhs : ((((rZ.val ^ 4 % p : ℕ) : ℕ) : ZMod p)) = rZ ^ 4 := by
      rw [← Int.cast_natCast, Int.natCast_emod, ZMod.intCast_mod, Int.cast_natCast, Nat.cast_pow, ZMod.natCast_zmod_val]
    have hcast_rhs : ((((evalModel x₀ y₀ 0 1 % (p : ℤ)).toNat : ℕ) : ZMod p)) = rZ ^ 4 := by
      have hp_ne : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (Int.emod_nonneg _ hp_ne),
          ZMod.intCast_mod, hmod_eq]
    have hlt1 : rZ.val ^ 4 % p < p := Nat.mod_lt _ hp.pos
    have hlt2 : (evalModel x₀ y₀ 0 1 % (p : ℤ)).toNat < p := by
      have hp_pos : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp.pos
      have := Int.emod_lt_of_pos (evalModel x₀ y₀ 0 1) hp_pos
      omega
    have hEq : ((rZ.val ^ 4 % p : ℕ) : ZMod p) = ((evalModel x₀ y₀ 0 1 % (p : ℤ)).toNat : ZMod p) := by
      rw [hcast_lhs, hcast_rhs]
    have := congrArg ZMod.val hEq
    rwa [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at this


/-! ## Annihilation Instances for Fields A, B, C and `solve_all_five_thue` -/

lemma orderUnit_of_int_norm_one {q : Quartic} {InO : A4 q ℚ → Prop}
    (hZ : ∀ y : A4 q ℤ, InO (A4.map (Int.castRingHom ℚ) y))
    (x : A4 q ℤ) (hx : x.norm = 1 ∨ x.norm = -1) :
    ∃ ux : OrderUnit q InO, ux.u.val = A4.map (Int.castRingHom ℚ) x := by
  have hu_int : IsUnit x := A4.isUnit_of_norm_unit x (by rcases hx with h | h <;> simp [h])
  rcases isUnit_iff_exists_inv.mp hu_int with ⟨y, hxy⟩
  let uQ : (A4 q ℚ)ˣ :=
    ⟨A4.map (Int.castRingHom ℚ) x, A4.map (Int.castRingHom ℚ) y,
     by rw [← map_mul, hxy, map_one], by rw [← map_mul, mul_comm, hxy, map_one]⟩
  refine ⟨⟨uQ, hZ x, hZ y, ?_⟩, rfl⟩
  change |(A4.map (Int.castRingHom ℚ) x).norm| = 1
  rw [A4.norm_map]
  rcases hx with h | h <;> simp [h]

lemma L1_ne_of_normal2 {q : Quartic} {p : ℕ} [Fact p.Prime] (hodd : 2 < p)
    {U V N : A4 q ℤ}
    (hU : A4.DvdInt (p : ℤ) (U ^ (p ^ 12 - 1) - 1))
    (hV : A4.DvdInt (p : ℤ) (V ^ (p ^ 12 - 1) - 1))
    (hN : normal2 q p U V = N)
    (hnd : ¬ ((p : ℤ) ∣ N.b) ∨ ¬ ((p : ℤ) ∣ N.c) ∨ ¬ ((p : ℤ) ∣ N.d)) :
    let u1 := digitJ p (p ^ 12 - 1) 1 U
    let v1 := digitJ p (p ^ 12 - 1) 1 V
    u1.c * v1.d - u1.d * v1.c ≠ 0 ∨ u1.d * v1.b - u1.b * v1.d ≠ 0 ∨
    u1.b * v1.c - u1.c * v1.b ≠ 0 := by
  have hp : p.Prime := Fact.out
  have hcross2 := normal2_eq_cross q p hp U V
  rw [hN] at hcross2
  have hredU := digitJ_reduce_le hp hodd hU (by decide : 1 ≤ 2)
  have hredV := digitJ_reduce_le hp hodd hV (by decide : 1 ≤ 2)
  let f := ZMod.castHom (Nat.pow_dvd_pow p (by decide : 1 ≤ 2)) (ZMod (p ^ 1))
  have hNb : (N.b : ZMod (p ^ 1)) = (digitJ p (p ^ 12 - 1) 1 U).c * (digitJ p (p ^ 12 - 1) 1 V).d -
      (digitJ p (p ^ 12 - 1) 1 U).d * (digitJ p (p ^ 12 - 1) 1 V).c := by
    have := congrArg f hcross2.1
    rw [map_intCast, map_sub, map_mul, map_mul, hredU.2.1, hredU.2.2, hredV.2.1, hredV.2.2] at this
    exact this
  have hNc : (N.c : ZMod (p ^ 1)) = (digitJ p (p ^ 12 - 1) 1 U).d * (digitJ p (p ^ 12 - 1) 1 V).b -
      (digitJ p (p ^ 12 - 1) 1 U).b * (digitJ p (p ^ 12 - 1) 1 V).d := by
    have := congrArg f hcross2.2.1
    rw [map_intCast, map_sub, map_mul, map_mul, hredU.1, hredU.2.2, hredV.1, hredV.2.2] at this
    exact this
  have hNd : (N.d : ZMod (p ^ 1)) = (digitJ p (p ^ 12 - 1) 1 U).b * (digitJ p (p ^ 12 - 1) 1 V).c -
      (digitJ p (p ^ 12 - 1) 1 U).c * (digitJ p (p ^ 12 - 1) 1 V).b := by
    have := congrArg f hcross2.2.2
    rw [map_intCast, map_sub, map_mul, map_mul, hredU.1, hredU.2.1, hredV.1, hredV.2.1] at this
    exact this
  rcases hnd with h | h | h
  · left; rw [← hNb]; intro h0; apply h
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd N.b (p ^ 1)).mp h0
    simpa [pow_one] using this
  · right; left; rw [← hNc]; intro h0; apply h
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd N.c (p ^ 1)).mp h0
    simpa [pow_one] using this
  · right; right; rw [← hNd]; intro h0; apply h
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd N.d (p ^ 1)).mp h0
    simpa [pow_one] using this

lemma huA_norm_eq : uA.norm = 1 := by
  unfold A4.norm; rw [det_fin4]
  simp only [A4.mulMat, A4.timesZ, A4.vec, uA, qA, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, vec4_three, Matrix.head_cons, Fin.isValue]
  norm_num

lemma hvA_norm_eq : vA.norm = 256 := by
  unfold A4.norm; rw [det_fin4]
  simp only [A4.mulMat, A4.timesZ, A4.vec, vA, qA, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, vec4_three, Matrix.head_cons, Fin.isValue]
  norm_num

lemma huB_norm_eq : uB.norm = 1 := by
  unfold A4.norm; rw [det_fin4]
  simp only [A4.mulMat, A4.timesZ, A4.vec, uB, qB, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, vec4_three, Matrix.head_cons, Fin.isValue]
  norm_num

lemma hvB_norm_eq : vB.norm = 1 := by
  unfold A4.norm; rw [det_fin4]
  simp only [A4.mulMat, A4.timesZ, A4.vec, vB, qB, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, vec4_three, Matrix.head_cons, Fin.isValue]
  norm_num

lemma huC_norm_eq : uC.norm = 1 := by
  unfold A4.norm; rw [det_fin4]
  simp only [A4.mulMat, A4.timesZ, A4.vec, uC, qC, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, vec4_three, Matrix.head_cons, Fin.isValue]
  norm_num

lemma hvC_norm_eq : vC.norm = 1 := by
  unfold A4.norm; rw [det_fin4]
  simp only [A4.mulMat, A4.timesZ, A4.vec, vC, qC, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, vec4_three, Matrix.head_cons, Fin.isValue]
  norm_num

lemma annihilate_A (W : A4 qA ℤ) (hW : W.norm = 1) :
    ∀ j : ℕ, 1 ≤ j →
      let u := digitJ 3 (3 ^ 12 - 1) j uA
      let v := digitJ 3 (3 ^ 12 - 1) j vA
      let w := digitJ 3 (3 ^ 12 - 1) j W
      (u.c * v.d - u.d * v.c) * w.b + (u.d * v.b - u.b * v.d) * w.c +
        (u.b * v.c - u.c * v.b) * w.d = 0 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨U_ord, hU_ord⟩ := orderUnit_of_int_norm_one InOA_of_int uA (Or.inl huA_norm_eq)
  obtain ⟨W_ord, hW_ord⟩ := orderUnit_of_int_norm_one InOA_of_int W (Or.inl hW)
  let vAQ : A4 qA ℚ := ⟨1 / 2, 1, 1 / 4, 0⟩
  let vAQ_inv : A4 qA ℚ := ⟨-5 / 2, 1, -1 / 4, 0⟩
  have hvAQ_mul : vAQ * vAQ_inv = 1 := by
    apply A4.mk_eq
    · rw [A4.mul_a]; dsimp only [A4.mul', A4.add', A4.smul', A4.timesZ, vAQ, vAQ_inv, qA]; norm_num
    · rw [A4.mul_b]; dsimp only [A4.mul', A4.add', A4.smul', A4.timesZ, vAQ, vAQ_inv, qA]; norm_num
    · rw [A4.mul_c]; dsimp only [A4.mul', A4.add', A4.smul', A4.timesZ, vAQ, vAQ_inv, qA]; norm_num
    · rw [A4.mul_d]; dsimp only [A4.mul', A4.add', A4.smul', A4.timesZ, vAQ, vAQ_inv, qA]; norm_num
  let V_u : (A4 qA ℚ)ˣ := ⟨vAQ, vAQ_inv, hvAQ_mul, by rw [mul_comm, hvAQ_mul]⟩
  have hV_norm : |vAQ.norm| = 1 := by
    have : vAQ.norm = 1 := by
      unfold A4.norm; rw [det_fin4]
      simp only [A4.mulMat, A4.timesZ, A4.vec, vAQ, qA, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, vec4_three, Matrix.head_cons, Fin.isValue]
      norm_num
    rw [this]; norm_num
  let V_ord : OrderUnit qA InOA :=
    ⟨V_u, ⟨0, 0, 1, 0, by apply A4.mk_eq <;> norm_num [vAQ]⟩,
     ⟨-2, 2, -1, 0, by change vAQ_inv = _; apply A4.mk_eq <;> norm_num [vAQ_inv]⟩, hV_norm⟩
  have h4V : A4.scalar (4 : ℚ) * V_ord.u.val = A4.map (Int.castRingHom ℚ) vA := by
    rw [A4.scalar_mul]
    apply A4.mk_eq <;> (dsimp only [A4.smul', A4.map, V_ord, V_u, vAQ, vA]; norm_num)
  have hdiscA : 4 * (12 * (qA.q₀ : ℝ) + (qA.q₂ : ℝ) ^ 2) ^ 3 -
      (72 * (qA.q₂ : ℝ) * (qA.q₀ : ℝ) - 27 * (qA.q₁ : ℝ) ^ 2 - 2 * (qA.q₂ : ℝ) ^ 3) ^ 2 < 0 := by
    dsimp only [qA]; norm_num
  obtain ⟨a, b, c, hgcd, hrel⟩ := unit_relation_of_order InOA InOA_one InOA_mul InOA_lat4 qA_irred hdiscA U_ord V_ord W_ord
  have hpos := rel_to_pos (by decide : (4 : ℤ) ≠ 0) U_ord.u V_ord.u W_ord.u hU_ord h4V hW_ord hrel
  have hU3 := fermat_A_3 (x := uA) (by rw [huA_norm_eq]; decide)
  have hV3 := fermat_A_3 (x := vA) (by rw [hvA_norm_eq]; decide)
  have hW3 := fermat_A_3 (x := W) (by rw [hW]; decide)
  have hL1 := L1_ne_of_normal2 (by decide) hU3 hV3 normal_certs_ok.2.1 (Or.inr (Or.inr (by decide)))
  exact normal_annihilates_W (by decide) (by decide : ¬ ((3 : ℤ) ∣ 4)) (by decide) hU3 hV3 hW3 hL1 a b c hgcd hpos

lemma annihilate_B5 (W : A4 qB ℤ) (hW : W.norm = 1) :
    ∀ j : ℕ, 1 ≤ j →
      let u := digitJ 5 (5 ^ 12 - 1) j uB
      let v := digitJ 5 (5 ^ 12 - 1) j vB
      let w := digitJ 5 (5 ^ 12 - 1) j W
      (u.c * v.d - u.d * v.c) * w.b + (u.d * v.b - u.b * v.d) * w.c +
        (u.b * v.c - u.c * v.b) * w.d = 0 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨U_ord, hU_ord⟩ := orderUnit_of_int_norm_one (InO := InZ qB) (fun y => ⟨y, rfl⟩) uB (Or.inl huB_norm_eq)
  obtain ⟨V_ord, hV_ord⟩ := orderUnit_of_int_norm_one (InO := InZ qB) (fun y => ⟨y, rfl⟩) vB (Or.inl hvB_norm_eq)
  obtain ⟨W_ord, hW_ord⟩ := orderUnit_of_int_norm_one (InO := InZ qB) (fun y => ⟨y, rfl⟩) W (Or.inl hW)
  have hdiscB : 4 * (12 * (qB.q₀ : ℝ) + (qB.q₂ : ℝ) ^ 2) ^ 3 -
      (72 * (qB.q₂ : ℝ) * (qB.q₀ : ℝ) - 27 * (qB.q₁ : ℝ) ^ 2 - 2 * (qB.q₂ : ℝ) ^ 3) ^ 2 < 0 := by
    dsimp only [qB]; norm_num
  obtain ⟨a, b, c, hgcd, hrel⟩ := unit_relation_of_order (InZ qB) (InZ_one qB) (InZ_mul qB) (InZ_lat4 qB) qB_irred hdiscB U_ord V_ord W_ord
  have h1V : A4.scalar (1 : ℚ) * V_ord.u.val = A4.map (Int.castRingHom ℚ) vB := by
    rw [A4.scalar_one, one_mul, hV_ord]
  have hpos := rel_to_pos (by decide : (1 : ℤ) ≠ 0) U_ord.u V_ord.u W_ord.u hU_ord h1V hW_ord hrel
  have hU5 := fermat_B_5 (x := uB) (by rw [huB_norm_eq]; decide)
  have hV5 := fermat_B_5 (x := vB) (by rw [hvB_norm_eq]; decide)
  have hW5 := fermat_B_5 (x := W) (by rw [hW]; decide)
  have hL1 := L1_ne_of_normal2 (by decide) hU5 hV5 normal_certs_ok.2.2.2 (Or.inl (by decide))
  exact normal_annihilates_W (by decide) (by decide : ¬ ((5 : ℤ) ∣ 1)) (by decide) hU5 hV5 hW5 hL1 a b c hgcd hpos

lemma annihilate_B13 (W : A4 qB ℤ) (hW : W.norm = 1) :
    ∀ j : ℕ, 1 ≤ j →
      let u := digitJ 13 (13 ^ 12 - 1) j uB
      let v := digitJ 13 (13 ^ 12 - 1) j vB
      let w := digitJ 13 (13 ^ 12 - 1) j W
      (u.c * v.d - u.d * v.c) * w.b + (u.d * v.b - u.b * v.d) * w.c +
        (u.b * v.c - u.c * v.b) * w.d = 0 := by
  have : Fact (Nat.Prime 13) := ⟨by decide⟩
  obtain ⟨U_ord, hU_ord⟩ := orderUnit_of_int_norm_one (InO := InZ qB) (fun y => ⟨y, rfl⟩) uB (Or.inl huB_norm_eq)
  obtain ⟨V_ord, hV_ord⟩ := orderUnit_of_int_norm_one (InO := InZ qB) (fun y => ⟨y, rfl⟩) vB (Or.inl hvB_norm_eq)
  obtain ⟨W_ord, hW_ord⟩ := orderUnit_of_int_norm_one (InO := InZ qB) (fun y => ⟨y, rfl⟩) W (Or.inl hW)
  have hdiscB : 4 * (12 * (qB.q₀ : ℝ) + (qB.q₂ : ℝ) ^ 2) ^ 3 -
      (72 * (qB.q₂ : ℝ) * (qB.q₀ : ℝ) - 27 * (qB.q₁ : ℝ) ^ 2 - 2 * (qB.q₂ : ℝ) ^ 3) ^ 2 < 0 := by
    dsimp only [qB]; norm_num
  obtain ⟨a, b, c, hgcd, hrel⟩ := unit_relation_of_order (InZ qB) (InZ_one qB) (InZ_mul qB) (InZ_lat4 qB) qB_irred hdiscB U_ord V_ord W_ord
  have h1V : A4.scalar (1 : ℚ) * V_ord.u.val = A4.map (Int.castRingHom ℚ) vB := by
    rw [A4.scalar_one, one_mul, hV_ord]
  have hpos := rel_to_pos (by decide : (1 : ℤ) ≠ 0) U_ord.u V_ord.u W_ord.u hU_ord h1V hW_ord hrel
  have hU13 := fermat_B_13 (x := uB) (by rw [huB_norm_eq]; decide)
  have hV13 := fermat_B_13 (x := vB) (by rw [hvB_norm_eq]; decide)
  have hW13 := fermat_B_13 (x := W) (by rw [hW]; decide)
  have hL1 := L1_ne_of_normal2 (by decide) hU13 hV13 normal_certs_ok.1 (Or.inl (by decide))
  exact normal_annihilates_W (by decide) (by decide : ¬ ((13 : ℤ) ∣ 1)) (by decide) hU13 hV13 hW13 hL1 a b c hgcd hpos

lemma annihilate_C (W : A4 qC ℤ) (hW : W.norm = 1) :
    ∀ j : ℕ, 1 ≤ j →
      let u := digitJ 3 (3 ^ 12 - 1) j uC
      let v := digitJ 3 (3 ^ 12 - 1) j vC
      let w := digitJ 3 (3 ^ 12 - 1) j W
      (u.c * v.d - u.d * v.c) * w.b + (u.d * v.b - u.b * v.d) * w.c +
        (u.b * v.c - u.c * v.b) * w.d = 0 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨U_ord, hU_ord⟩ := orderUnit_of_int_norm_one (InO := InZ qC) (fun y => ⟨y, rfl⟩) uC (Or.inl huC_norm_eq)
  obtain ⟨V_ord, hV_ord⟩ := orderUnit_of_int_norm_one (InO := InZ qC) (fun y => ⟨y, rfl⟩) vC (Or.inl hvC_norm_eq)
  obtain ⟨W_ord, hW_ord⟩ := orderUnit_of_int_norm_one (InO := InZ qC) (fun y => ⟨y, rfl⟩) W (Or.inl hW)
  have hdiscC : 4 * (12 * (qC.q₀ : ℝ) + (qC.q₂ : ℝ) ^ 2) ^ 3 -
      (72 * (qC.q₂ : ℝ) * (qC.q₀ : ℝ) - 27 * (qC.q₁ : ℝ) ^ 2 - 2 * (qC.q₂ : ℝ) ^ 3) ^ 2 < 0 := by
    dsimp only [qC]; norm_num
  obtain ⟨a, b, c, hgcd, hrel⟩ := unit_relation_of_order (InZ qC) (InZ_one qC) (InZ_mul qC) (InZ_lat4 qC) qC_irred hdiscC U_ord V_ord W_ord
  have h1V : A4.scalar (1 : ℚ) * V_ord.u.val = A4.map (Int.castRingHom ℚ) vC := by
    rw [A4.scalar_one, one_mul, hV_ord]
  have hpos := rel_to_pos (by decide : (1 : ℤ) ≠ 0) U_ord.u V_ord.u W_ord.u hU_ord h1V hW_ord hrel
  have hU3 := fermat_C_3 (x := uC) (by rw [huC_norm_eq]; decide)
  have hV3 := fermat_C_3 (x := vC) (by rw [hvC_norm_eq]; decide)
  have hW3 := fermat_C_3 (x := W) (by rw [hW]; decide)
  have hL1 := L1_ne_of_normal2 (by decide) hU3 hV3 normal_certs_ok.2.2.1 (Or.inl (by decide))
  exact normal_annihilates_W (by decide) (by decide : ¬ ((3 : ℤ) ∣ 1)) (by decide) hU3 hV3 hW3 hL1 a b c hgcd hpos

lemma annihilate_one {q : Quartic} (p e : ℕ) (U V : A4 q ℤ) :
    ∀ j : ℕ, 1 ≤ j →
      let u := digitJ p e j U
      let v := digitJ p e j V
      let w := digitJ p e j (1 : A4 q ℤ)
      (u.c * v.d - u.d * v.c) * w.b + (u.d * v.b - u.b * v.d) * w.c +
        (u.b * v.c - u.c * v.b) * w.d = 0 := by
  intro j _; unfold digitJ; simp

lemma annihilate_scalar_mul {q : Quartic} {p : ℕ} [Fact p.Prime] (hodd : 2 < p)
    {U V W : A4 q ℤ} {s : ℤ} (hs : ¬ ((p : ℤ) ∣ s))
    (hW : A4.DvdInt (p : ℤ) (W ^ (p ^ 12 - 1) - 1))
    (hLW : ∀ j : ℕ, 1 ≤ j →
      let u := digitJ p (p ^ 12 - 1) j U
      let v := digitJ p (p ^ 12 - 1) j V
      let w := digitJ p (p ^ 12 - 1) j W
      (u.c * v.d - u.d * v.c) * w.b + (u.d * v.b - u.b * v.d) * w.c +
        (u.b * v.c - u.c * v.b) * w.d = 0) :
    ∀ j : ℕ, 1 ≤ j →
      let u := digitJ p (p ^ 12 - 1) j U
      let v := digitJ p (p ^ 12 - 1) j V
      let w := digitJ p (p ^ 12 - 1) j (A4.scalar s * W)
      (u.c * v.d - u.d * v.c) * w.b + (u.d * v.b - u.b * v.d) * w.c +
        (u.b * v.c - u.c * v.b) * w.d = 0 := by
  have hp : p.Prime := Fact.out
  intro j hj
  have hS := digitJ_dvdInt_of_not_dvd_scalar (q := q) hs
  have hsc := digitJ_scalar (q := q) p (p ^ 12 - 1) j s
  dsimp only
  rw [digitJ_mul hp hodd hS hW]
  simp only [A4.add_b, A4.add_c, A4.add_d, hsc.1, hsc.2.1, hsc.2.2, zero_add]
  exact hLW j hj

lemma solve_caseM3 (u v : ℤ) (h : evalModel (-3) 4 u v = 1) :
    (u = 1 ∧ v = 0) ∨ (u = -1 ∧ v = 0) := by
  have : Fact (Nat.Prime 13) := ⟨by decide⟩
  have h13 : Nat.Prime 13 := by decide
  have hres := isFourthMod_of_eval_one h13 h
  have hpu : ¬ ((13 : ℤ) ∣ u) := by
    intro hdiv
    have := hres.2 hdiv
    rw [residues_four_ok.2.1] at this; exact Bool.false_ne_true this
  obtain ⟨t, ht_lt, htv, h4⟩ := hres.1 hpu
  have hchk := residues_four_ok.1
  rw [List.all_eq_true] at hchk
  have ht0 : t = 0 := by
    have := hchk t (List.mem_range.mpr ht_lt)
    simp only [h4, Bool.not_true, Bool.false_or, beq_iff_eq] at this
    exact this
  subst ht0
  have hv13 : (13 : ℤ) ∣ v := by simpa using htv
  set W : A4 qB ℤ := A4.scalar u - A4.scalar v * thetaM3
  have hW_norm : W.norm = 1 := by rw [norm_thetaM3, h]
  have hU := fermat_B_13 (x := uB) (by rw [huB_norm_eq]; decide)
  have hV := fermat_B_13 (x := vB) (by rw [hvB_norm_eq]; decide)
  have hW := fermat_B_13 (x := W) (by rw [hW_norm]; decide)
  have hW0 : A4.DvdInt 13 ((1 : A4 qB ℤ) ^ (13 ^ 12 - 1) - 1) := by rw [one_pow, sub_self]; exact A4.dvdInt_zero 13
  have hrel : A4.scalar 1 * W = A4.scalar u * 1 + A4.scalar (-v) * thetaM3 := by
    dsimp only [W]; rw [A4.scalar_one, A4.scalar_neg]; ring
  have hΔ0 := isolation_contradiction (q := qB) (p := 13) (d := 1) (by decide) (by decide) (by decide)
    hU hV hW hW0 (by decide) hpu hrel (annihilate_B13 W hW_norm) (annihilate_one 13 _ uB vB)
    (by simpa [pow_one] using dvd_neg.mpr hv13)
    (deriv_bridge (by decide) (by decide) (by decide) hU hV hW0 normal_certs_ok.1 deriv_certs_ok.1)
  have hv0 : v = 0 := by omega
  subst hv0
  have hu4 : u ^ 4 = 1 := by simpa [evalModel] using h
  have hu2 : u ^ 2 = 1 := by nlinarith [show u ^ 4 = (u ^ 2) ^ 2 by ring, sq_nonneg (u ^ 2)]
  have : (u - 1) * (u + 1) = 0 := by linarith
  rcases mul_eq_zero.mp this with h1 | h1
  · left; exact ⟨by omega, rfl⟩
  · right; exact ⟨by omega, rfl⟩

lemma solve_case1 (u v : ℤ) (h : evalModel 1 4 u v = 1) :
    (u = 1 ∧ v = 0) ∨ (u = -1 ∧ v = 0) ∨ (u = -1 ∧ v = 1) ∨ (u = 1 ∧ v = -1) := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have h3 : Nat.Prime 3 := by decide
  have hres := isFourthMod_of_eval_one h3 h
  have hpu : ¬ ((3 : ℤ) ∣ u) := by
    intro hdiv; have := hres.2 hdiv; rw [residues_four_ok.2.2.2.1] at this; exact Bool.false_ne_true this
  obtain ⟨t, ht_lt, htv, h4⟩ := hres.1 hpu
  have hchk := residues_four_ok.2.2.1
  rw [List.all_eq_true] at hchk
  have ht_cases : t = 0 ∨ t = 2 := by
    have := hchk t (List.mem_range.mpr ht_lt)
    simp only [h4, Bool.not_true, Bool.false_or, Bool.or_eq_true, beq_iff_eq] at this
    exact this
  set W : A4 qA ℤ := A4.scalar u - A4.scalar v * theta1
  have hW_norm : W.norm = 1 := by rw [norm_theta1, h]
  have hU := fermat_A_3 (x := uA) (by rw [huA_norm_eq]; decide)
  have hV := fermat_A_3 (x := vA) (by rw [hvA_norm_eq]; decide)
  have hW := fermat_A_3 (x := W) (by rw [hW_norm]; decide)
  rcases ht_cases with rfl | rfl
  · have hv3 : (3 : ℤ) ∣ v := by simpa using htv
    have hW0 : A4.DvdInt 3 ((1 : A4 qA ℤ) ^ (3 ^ 12 - 1) - 1) := by rw [one_pow, sub_self]; exact A4.dvdInt_zero 3
    have hrel : A4.scalar 1 * W = A4.scalar u * 1 + A4.scalar (-v) * theta1 := by
      dsimp only [W]; rw [A4.scalar_one, A4.scalar_neg]; ring
    have hΔ0 := isolation_contradiction (q := qA) (p := 3) (d := 1) (by decide) (by decide) (by decide)
      hU hV hW hW0 (by decide) hpu hrel (annihilate_A W hW_norm) (annihilate_one 3 _ uA vA)
      (by simpa [pow_one] using dvd_neg.mpr hv3)
      (deriv_bridge (by decide) (by decide) (by decide) hU hV hW0 normal_certs_ok.2.1 deriv_certs_ok.2.1)
    have hv0 : v = 0 := by omega
    subst hv0
    have hu4 : u ^ 4 = 1 := by simpa [evalModel] using h
    have hu2 : u ^ 2 = 1 := by nlinarith [show u ^ 4 = (u ^ 2) ^ 2 by ring, sq_nonneg (u ^ 2)]
    have : (u - 1) * (u + 1) = 0 := by linarith
    rcases mul_eq_zero.mp this with h1 | h1
    · left; exact ⟨by omega, rfl⟩
    · right; left; exact ⟨by omega, rfl⟩
  · have hΔ3 : (3 : ℤ) ∣ (u + v) := by
      rcases htv with ⟨k, hk⟩
      push_cast at hk; exact ⟨k + u, by linarith⟩
    set W₀ : A4 qA ℤ := A4.scalar (-1) - theta1
    have hW₀_norm : W₀.norm = 1 := by
      have : W₀ = A4.scalar (-1) - A4.scalar 1 * theta1 := by
        dsimp only [W₀]; rw [A4.scalar_one, one_mul]
      rw [this, norm_theta1]; unfold evalModel; norm_num
    have hW₀ := fermat_A_3 (x := W₀) (by rw [hW₀_norm]; decide)
    have hrel : A4.scalar (-1) * W = A4.scalar u * W₀ + A4.scalar (u + v) * theta1 := by
      dsimp only [W, W₀]; rw [A4.scalar_neg, A4.scalar_one, A4.scalar_add]; ring
    have hΔ0 := isolation_contradiction (q := qA) (p := 3) (d := 1) (by decide) (by decide) (by decide)
      hU hV hW hW₀ (by decide) hpu hrel (annihilate_A W hW_norm) (annihilate_A W₀ hW₀_norm)
      (by simpa [pow_one] using hΔ3)
      (deriv_bridge (by decide) (by decide) (by decide) hU hV hW₀ normal_certs_ok.2.1 deriv_certs_ok.2.2.1)
    have hu_eq : u = -v := by omega
    subst hu_eq
    have hv4 : v ^ 4 = 1 := by unfold evalModel at h; ring_nf at h; linarith
    have hv2 : v ^ 2 = 1 := by nlinarith [show v ^ 4 = (v ^ 2) ^ 2 by ring, sq_nonneg (v ^ 2)]
    have : (v - 1) * (v + 1) = 0 := by linarith
    rcases mul_eq_zero.mp this with h1 | h1
    · right; right; left; exact ⟨by omega, by omega⟩
    · right; right; right; exact ⟨by omega, by omega⟩

lemma solve_case3 (u v : ℤ) (h : evalModel 3 4 u v = 1) :
    (u = 1 ∧ v = 0) ∨ (u = -1 ∧ v = 0) := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have h3 : Nat.Prime 3 := by decide
  set W : A4 qC ℤ := A4.scalar u - A4.scalar v * theta3
  have hW_norm : W.norm = 1 := by rw [norm_theta3, h]
  have hU := fermat_C_3 (x := uC) (by rw [huC_norm_eq]; decide)
  have hV := fermat_C_3 (x := vC) (by rw [hvC_norm_eq]; decide)
  have hW := fermat_C_3 (x := W) (by rw [hW_norm]; decide)
  by_cases hpu : (3 : ℤ) ∣ u
  · have hpv : ¬ ((3 : ℤ) ∣ v) := by
      intro hpv
      rcases hpu with ⟨u', rfl⟩; rcases hpv with ⟨v', rfl⟩
      have : (3 : ℤ) ∣ evalModel 3 4 (3 * u') (3 * v') := by
        unfold evalModel; refine ⟨27 * u' ^ 4 - 432 * u' ^ 2 * v' ^ 2 + 864 * u' * v' ^ 3 + 432 * v' ^ 4, ?_⟩; ring
      rw [h] at this; exact (by decide : ¬ ((3 : ℤ) ∣ 1)) this
    set W₀ : A4 qC ℤ := -theta3
    have hW₀_eq : W₀ = A4.scalar 2 * uC := by
      rw [A4.scalar_mul]; apply A4.mk_eq <;> (dsimp only [W₀, theta3, uC, A4.smul']; simp)
    have hW₀_norm : W₀.norm = 16 := by
      have hW0s : W₀ = A4.scalar 0 - A4.scalar 1 * theta3 := by
        rw [A4.scalar_one, one_mul]; apply A4.mk_eq <;> simp [W₀, A4.scalar]
      rw [hW0s, norm_theta3]; unfold evalModel; norm_num
    have hW₀ := fermat_C_3 (x := W₀) (by rw [hW₀_norm]; decide)
    have hLW₀ : ∀ j : ℕ, 1 ≤ j →
        let u := digitJ 3 (3 ^ 12 - 1) j uC
        let v := digitJ 3 (3 ^ 12 - 1) j vC
        let w := digitJ 3 (3 ^ 12 - 1) j W₀
        (u.c * v.d - u.d * v.c) * w.b + (u.d * v.b - u.b * v.d) * w.c +
          (u.b * v.c - u.c * v.b) * w.d = 0 := by
      rw [hW₀_eq]
      exact annihilate_scalar_mul (by decide) (by decide : ¬ ((3 : ℤ) ∣ 2)) hU (fun j _ => by dsimp only; ring)
    have hrel : A4.scalar 1 * W = A4.scalar v * W₀ + A4.scalar u * 1 := by
      dsimp only [W, W₀]; rw [A4.scalar_one]; ring
    have hu0 := isolation_contradiction (q := qC) (p := 3) (d := 1) (by decide) (by decide) (by decide)
      hU hV hW hW₀ (by decide) hpv hrel (annihilate_C W hW_norm) hLW₀
      (by simpa [pow_one] using hpu)
      (deriv_bridge (by decide) (by decide) (by decide) hU hV hW₀ normal_certs_ok.2.2.1 deriv_certs_ok.2.2.2.2.1)
    subst hu0
    unfold evalModel at h; omega
  · have hres := isFourthMod_of_eval_one h3 h
    obtain ⟨t, ht_lt, htv, h4⟩ := hres.1 hpu
    have hchk := residues_four_ok.2.2.2.2.1
    rw [List.all_eq_true] at hchk
    have ht0 : t = 0 := by
      have := hchk t (List.mem_range.mpr ht_lt)
      simp only [h4, Bool.not_true, Bool.false_or, beq_iff_eq] at this; exact this
    subst ht0
    have hv3 : (3 : ℤ) ∣ v := by simpa using htv
    have hW0 : A4.DvdInt 3 ((1 : A4 qC ℤ) ^ (3 ^ 12 - 1) - 1) := by rw [one_pow, sub_self]; exact A4.dvdInt_zero 3
    have hrel : A4.scalar 1 * W = A4.scalar u * 1 + A4.scalar (-v) * theta3 := by
      dsimp only [W]; rw [A4.scalar_one, A4.scalar_neg]; ring
    have hΔ0 := isolation_contradiction (q := qC) (p := 3) (d := 1) (by decide) (by decide) (by decide)
      hU hV hW hW0 (by decide) hpu hrel (annihilate_C W hW_norm) (annihilate_one 3 _ uC vC)
      (by simpa [pow_one] using dvd_neg.mpr hv3)
      (deriv_bridge (by decide) (by decide) (by decide) hU hV hW0 normal_certs_ok.2.2.1 deriv_certs_ok.2.2.2.1)
    have hv0 : v = 0 := by omega
    subst hv0
    have hu4 : u ^ 4 = 1 := by simpa [evalModel] using h
    have hu2 : u ^ 2 = 1 := by nlinarith [show u ^ 4 = (u ^ 2) ^ 2 by ring, sq_nonneg (u ^ 2)]
    have : (u - 1) * (u + 1) = 0 := by linarith
    rcases mul_eq_zero.mp this with h1 | h1
    · left; exact ⟨by omega, rfl⟩
    · right; exact ⟨by omega, rfl⟩

lemma solve_case7 (u v : ℤ) (h : evalModel 7 16 u v = 1) :
    (u = 1 ∧ v = 0) ∨ (u = -1 ∧ v = 0) := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have h3 : Nat.Prime 3 := by decide
  have hres := isFourthMod_of_eval_one h3 h
  have hpu : ¬ ((3 : ℤ) ∣ u) := by
    intro hdiv; have := hres.2 hdiv; rw [residues_four_ok.2.2.2.2.2.2] at this; exact Bool.false_ne_true this
  obtain ⟨t, ht_lt, htv, h4⟩ := hres.1 hpu
  have hchk := residues_four_ok.2.2.2.2.2.1
  rw [List.all_eq_true] at hchk
  have ht_cases : t = 0 ∨ t = 2 := by
    have := hchk t (List.mem_range.mpr ht_lt)
    simp only [h4, Bool.not_true, Bool.false_or, Bool.or_eq_true, beq_iff_eq] at this; exact this
  set W : A4 qC ℤ := A4.scalar u - A4.scalar v * theta7
  have hW_norm : W.norm = 1 := by rw [norm_theta7, h]
  have hU := fermat_C_3 (x := uC) (by rw [huC_norm_eq]; decide)
  have hV := fermat_C_3 (x := vC) (by rw [hvC_norm_eq]; decide)
  have hW := fermat_C_3 (x := W) (by rw [hW_norm]; decide)
  rcases ht_cases with rfl | rfl
  · have hv3 : (3 : ℤ) ∣ v := by simpa using htv
    have hW0 : A4.DvdInt 3 ((1 : A4 qC ℤ) ^ (3 ^ 12 - 1) - 1) := by rw [one_pow, sub_self]; exact A4.dvdInt_zero 3
    have hrel : A4.scalar 1 * W = A4.scalar u * 1 + A4.scalar (-v) * theta7 := by
      dsimp only [W]; rw [A4.scalar_one, A4.scalar_neg]; ring
    have hΔ0 := isolation_contradiction (q := qC) (p := 3) (d := 1) (by decide) (by decide) (by decide)
      hU hV hW hW0 (by decide) hpu hrel (annihilate_C W hW_norm) (annihilate_one 3 _ uC vC)
      (by simpa [pow_one] using dvd_neg.mpr hv3)
      (deriv_bridge (by decide) (by decide) (by decide) hU hV hW0 normal_certs_ok.2.2.1 deriv_certs_ok.2.2.2.2.2.1)
    have hv0 : v = 0 := by omega
    subst hv0
    have hu4 : u ^ 4 = 1 := by simpa [evalModel] using h
    have hu2 : u ^ 2 = 1 := by nlinarith [show u ^ 4 = (u ^ 2) ^ 2 by ring, sq_nonneg (u ^ 2)]
    have : (u - 1) * (u + 1) = 0 := by linarith
    rcases mul_eq_zero.mp this with h1 | h1
    · left; exact ⟨by omega, rfl⟩
    · right; exact ⟨by omega, rfl⟩
  · have hΔ3 : (3 : ℤ) ∣ (u - 2 * v) := by
      rcases htv with ⟨k, hk⟩
      push_cast at hk; exact ⟨-2 * k - u, by linarith⟩
    set W₀ : A4 qC ℤ := A4.scalar 2 - theta7
    set W₀' : A4 qC ℤ := ⟨4, 4, 0, -1⟩
    have hW₀_eq : W₀ = A4.scalar 2 * W₀' := by
      rw [A4.scalar_mul]; apply A4.mk_eq <;> (dsimp only [W₀, W₀', theta7, A4.smul', A4.scalar]; simp)
    have hW₀'_norm : W₀'.norm = 1 := by
      unfold A4.norm; rw [det_fin4]
      simp only [A4.mulMat, A4.timesZ, A4.vec, W₀', qC, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, vec4_three, Matrix.head_cons, Fin.isValue]
      norm_num
    have hW₀_norm : W₀.norm = 16 := by
      have hW0s : W₀ = A4.scalar 2 - A4.scalar 1 * theta7 := by
        rw [A4.scalar_one, one_mul]
      rw [hW0s, norm_theta7]; unfold evalModel; norm_num
    have hW₀ := fermat_C_3 (x := W₀) (by rw [hW₀_norm]; decide)
    have hW₀' := fermat_C_3 (x := W₀') (by rw [hW₀'_norm]; decide)
    have hLW₀ : ∀ j : ℕ, 1 ≤ j →
        let u := digitJ 3 (3 ^ 12 - 1) j uC
        let v := digitJ 3 (3 ^ 12 - 1) j vC
        let w := digitJ 3 (3 ^ 12 - 1) j W₀
        (u.c * v.d - u.d * v.c) * w.b + (u.d * v.b - u.b * v.d) * w.c +
          (u.b * v.c - u.c * v.b) * w.d = 0 := by
      rw [hW₀_eq]
      exact annihilate_scalar_mul (by decide) (by decide : ¬ ((3 : ℤ) ∣ 2)) hW₀' (annihilate_C W₀' hW₀'_norm)
    have hrel : A4.scalar 2 * W = A4.scalar u * W₀ + A4.scalar (u - 2 * v) * theta7 := by
      dsimp only [W, W₀]; rw [A4.scalar_sub, A4.scalar_mul_scalar]; ring
    have hΔ0 := isolation_contradiction (q := qC) (p := 3) (d := 1) (by decide) (by decide) (by decide)
      hU hV hW hW₀ (by decide) hpu hrel (annihilate_C W hW_norm) hLW₀
      (by simpa [pow_one] using hΔ3)
      (deriv_bridge (by decide) (by decide) (by decide) hU hV hW₀ normal_certs_ok.2.2.1 deriv_certs_ok.2.2.2.2.2.2.1)
    have hu_eq : u = 2 * v := by omega
    subst hu_eq
    unfold evalModel at h; ring_nf at h; omega

lemma solve_case13 (u v : ℤ) (h : evalModel 13 44 u v = 1) :
    (u = 1 ∧ v = 0) ∨ (u = -1 ∧ v = 0) ∨ (u = 5 ∧ v = 2) ∨ (u = -5 ∧ v = -2) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have h5 : Nat.Prime 5 := by decide
  have h5_int : Prime (5 : ℤ) := Nat.prime_iff_prime_int.mp h5
  set W : A4 qB ℤ := A4.scalar u - A4.scalar v * theta13
  have hW_norm : W.norm = 1 := by rw [norm_theta13, h]
  have hU := fermat_B_5 (x := uB) (by rw [huB_norm_eq]; decide)
  have hV := fermat_B_5 (x := vB) (by rw [hvB_norm_eq]; decide)
  have hW := fermat_B_5 (x := W) (by rw [hW_norm]; decide)
  have hLW := annihilate_B5 W hW_norm
  have hcross2 := normal2_eq_cross qB 5 h5 uB vB
  rw [normal_certs_ok.2.2.2] at hcross2
  by_cases hpu : (5 : ℤ) ∣ u
  · have hpv : ¬ ((5 : ℤ) ∣ v) := by
      intro hpv
      rcases hpu with ⟨u', rfl⟩; rcases hpv with ⟨v', rfl⟩
      have : (5 : ℤ) ∣ evalModel 13 44 (5 * u') (5 * v') := by
        unfold evalModel; refine ⟨125 * u' ^ 4 - 9500 * u' ^ 2 * v' ^ 2 + 44000 * u' * v' ^ 3 - 55500 * v' ^ 4, ?_⟩; ring
      rw [h] at this; exact (by decide : ¬ ((5 : ℤ) ∣ 1)) this
    have hv_unit : IsUnit (v : ZMod 125) := by
      have hcop : Nat.Coprime v.natAbs 125 := by
        have h1 : ¬ (5 ∣ v.natAbs) := fun hd => hpv (Int.ofNat_dvd_left.mpr hd)
        have h2 : Nat.Coprime 5 v.natAbs := h5.coprime_iff_not_dvd.mpr h1
        simpa [show (125 : ℕ) = 5 ^ 3 by decide] using (h2.pow_left 3).symm
      exact (ZMod.isUnit_iff_coprime v.natAbs 125).mpr hcop |> fun hu => by
        rcases Int.natAbs_eq v with hv_eq | hv_eq
        · rw [hv_eq, Int.cast_natCast]; exact hu
        · rw [hv_eq, Int.cast_neg, Int.cast_natCast]; exact hu.neg
    rcases hv_unit with ⟨vu, hvu⟩
    set tZ : ZMod 125 := (u : ZMod 125) * (↑vu⁻¹ : ZMod 125)
    have h125_uv : (125 : ℤ) ∣ u - (tZ.val : ℤ) * v := by
      change ((125 : ℕ) : ℤ) ∣ u - (tZ.val : ℤ) * v
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast; rw [ZMod.natCast_zmod_val]; dsimp only [tZ]
      rw [← hvu, mul_assoc, Units.inv_mul, mul_one, sub_self]
    have ht_dvd5 : 5 ∣ tZ.val := by
      have h5t : (5 : ℤ) ∣ (tZ.val : ℤ) := by
        have h5_uv : (5 : ℤ) ∣ u - (tZ.val : ℤ) * v := dvd_trans (by decide) h125_uv
        have h5_tv : (5 : ℤ) ∣ (tZ.val : ℤ) * v := by
          have : (tZ.val : ℤ) * v = u - (u - (tZ.val : ℤ) * v) := by ring
          rw [this]; exact dvd_sub hpu h5_uv
        exact (h5_int.dvd_or_dvd h5_tv).resolve_right hpv
      exact Int.ofNat_dvd.mp h5t
    rcases ht_dvd5 with ⟨k, hk⟩
    have hk_lt : k < 25 := by have := tZ.val_lt; omega
    have hW_congr : A4.DvdInt ((5 ^ 3 : ℕ) : ℤ) (W - A4.scalar v * (A4.scalar (tZ.val : ℤ) - theta13)) := by
      have hdiff : W - A4.scalar v * (A4.scalar (tZ.val : ℤ) - theta13) = A4.scalar (u - (tZ.val : ℤ) * v) * 1 := by
        dsimp only [W]; rw [A4.scalar_sub, A4.scalar_mul_scalar]; ring
      rw [hdiff]
      exact A4.dvdInt_of_scalar_mul (by simpa using h125_uv) 1
    have hWt_norm_nd : ¬ ((5 : ℤ) ∣ (A4.scalar (tZ.val : ℤ) - theta13 : A4 qB ℤ).norm) := by
      have h1 : (A4.scalar (tZ.val : ℤ) - theta13 : A4 qB ℤ) = A4.scalar (tZ.val : ℤ) - A4.scalar 1 * theta13 := by
        rw [A4.scalar_one, one_mul]
      rw [h1, norm_theta13]
      intro hdiv5
      have h5_eq : (5 : ℤ) ∣ evalModel 13 44 u v - v ^ 4 * evalModel 13 44 (tZ.val : ℤ) 1 := by
        have h5_uv : (5 : ℤ) ∣ u - (tZ.val : ℤ) * v := dvd_trans (by decide) h125_uv
        rcases h5_uv with ⟨q, hq⟩
        have hu_eq : u = (tZ.val : ℤ) * v + 5 * q := by linarith
        rw [hu_eq]; unfold evalModel
        refine ⟨q * (125 * q ^ 3 + 100 * q ^ 2 * (tZ.val : ℤ) * v + 30 * q * (tZ.val : ℤ) ^ 2 * v ^ 2 +
          4 * (tZ.val : ℤ) ^ 3 * v ^ 3 - 380 * q * v ^ 2 - 152 * (tZ.val : ℤ) * v ^ 3 + 352 * v ^ 3), ?_⟩; ring
      have h5_1 : (5 : ℤ) ∣ 1 := by
        rw [← h]; have : evalModel 13 44 u v = (evalModel 13 44 u v - v ^ 4 * evalModel 13 44 (tZ.val : ℤ) 1) +
            v ^ 4 * evalModel 13 44 (tZ.val : ℤ) 1 := by ring
        rw [this]; exact dvd_add h5_eq (dvd_mul_of_dvd_right hdiv5 _)
      exact (by decide : ¬ ((5 : ℤ) ∣ 1)) h5_1
    have hWt_ferm := fermat_B_5 hWt_norm_nd
    have hv_ferm := digitJ_dvdInt_of_not_dvd_scalar (q := qB) hpv
    have hvWt_ferm : A4.DvdInt 5 ((A4.scalar v * (A4.scalar (tZ.val : ℤ) - theta13)) ^ (5 ^ 12 - 1) - 1) := by
      have h1 := A4.modZModHom_eq_one_of_dvdInt hv_ferm
      have h2 := A4.modZModHom_eq_one_of_dvdInt hWt_ferm
      have h3 : A4.modZModHom qB 5 ((A4.scalar v * (A4.scalar (tZ.val : ℤ) - theta13)) ^ (5 ^ 12 - 1) - 1) = 0 := by
        rw [mul_pow, map_sub, map_mul, h1, h2, mul_one, map_one, sub_self]
      exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (congrArg A4.a h3),
             (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (congrArg A4.b h3),
             (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (congrArg A4.c h3),
             (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (congrArg A4.d h3)⟩
    have hdig_eq := digitJ_congr_depth3 hW_congr hvWt_ferm
    rw [digitJ_mul h5 (by decide) hv_ferm hWt_ferm] at hdig_eq
    have hscv := digitJ_scalar (q := qB) 5 (5 ^ 12 - 1) 2 v
    have hdot25 : dotVec ⟨0, 22, 7, 18⟩ (digit2 qB 5 (A4.scalar (5 * (k : ℤ)) - theta13)) % 25 = 0 := by
      have htk : (5 * (k : ℤ)) = (tZ.val : ℤ) := by exact_mod_cast hk.symm
      rw [htk]
      apply Int.emod_eq_zero_of_dvd
      change ((25 : ℕ) : ℤ) ∣ _
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      have hd2 := digit2_eq_digitJ qB 5 h5 (A4.scalar (tZ.val : ℤ) - theta13)
      unfold dotVec; push_cast
      have h25 : (25 : ℕ) = 5 ^ 2 := by decide
      rw [show (digit2 qB 5 (A4.scalar (tZ.val : ℤ) - theta13)).b = (digit2 qB 5 (A4.scalar (tZ.val : ℤ) - theta13)).b from rfl]
      have hWb : (digitJ 5 (5 ^ 12 - 1) 2 W).b = (digitJ 5 (5 ^ 12 - 1) 2 (A4.scalar (tZ.val : ℤ) - theta13)).b := by
        have h1 := congrArg A4.b hdig_eq; rw [A4.add_b, hscv.1, zero_add] at h1; exact h1
      have hWc : (digitJ 5 (5 ^ 12 - 1) 2 W).c = (digitJ 5 (5 ^ 12 - 1) 2 (A4.scalar (tZ.val : ℤ) - theta13)).c := by
        have h1 := congrArg A4.c hdig_eq; rw [A4.add_c, hscv.2.1, zero_add] at h1; exact h1
      have hWd : (digitJ 5 (5 ^ 12 - 1) 2 W).d = (digitJ 5 (5 ^ 12 - 1) 2 (A4.scalar (tZ.val : ℤ) - theta13)).d := by
        have h1 := congrArg A4.d hdig_eq; rw [A4.add_d, hscv.2.2, zero_add] at h1; exact h1
      have hgoal : ((22 : ℤ) : ZMod (5 ^ 2)) * ((digit2 qB 5 (A4.scalar (tZ.val : ℤ) - theta13)).b : ZMod (5 ^ 2)) +
          ((7 : ℤ) : ZMod (5 ^ 2)) * ((digit2 qB 5 (A4.scalar (tZ.val : ℤ) - theta13)).c : ZMod (5 ^ 2)) +
          ((18 : ℤ) : ZMod (5 ^ 2)) * ((digit2 qB 5 (A4.scalar (tZ.val : ℤ) - theta13)).d : ZMod (5 ^ 2)) = 0 := by
        rw [hd2.1, hd2.2.1, hd2.2.2, ← hWb, ← hWc, ← hWd, hcross2.1, hcross2.2.1, hcross2.2.2]
        exact hLW 2 (by decide)
      simpa using hgoal
    have h4th : isFourthMod 5 (evalModel 13 44 (5 * (k : ℤ)) 1) = true := by
      have hres := isFourthMod_of_eval_one h5 h
      have h01 := hres.2 hpu
      have hmod5 : evalModel 13 44 (5 * (k : ℤ)) 1 % 5 = evalModel 13 44 0 1 % 5 := by
        have hd : (5 : ℤ) ∣ evalModel 13 44 (5 * (k : ℤ)) 1 - evalModel 13 44 0 1 := by
          unfold evalModel; refine ⟨125 * (k : ℤ) ^ 4 - 380 * (k : ℤ) ^ 2 + 352 * (k : ℤ), ?_⟩; ring
        rcases hd with ⟨q, hq⟩; omega
      unfold isFourthMod at h01 ⊢; push_cast at h01 ⊢; rw [hmod5]; exact h01
    have hchk := residues_case13_ok.2
    rw [List.all_eq_true] at hchk
    have hspec := hchk k (List.mem_range.mpr hk_lt)
    simp only [h4th, hdot25, Bool.not_true, bne_self_eq_false, Bool.false_or, beq_iff_eq] at hspec
    have hΔ25 : ((5 ^ 2 : ℕ) : ℤ) ∣ (2 * u - 5 * v) := by
      have h25_uv : (25 : ℤ) ∣ u - (tZ.val : ℤ) * v := dvd_trans (by decide) h125_uv
      have htk : (5 * (k : ℤ)) = (tZ.val : ℤ) := by exact_mod_cast hk.symm
      have h25_t : (25 : ℤ) ∣ (tZ.val : ℤ) - 15 := by rw [← htk]; omega
      rcases h25_uv with ⟨q1, hq1⟩
      rcases h25_t with ⟨q2, hq2⟩
      refine ⟨2 * q1 + 2 * q2 * v + v, ?_⟩; push_cast; linear_combination 2 * hq1 + 2 * v * hq2
    set W₀ : A4 qB ℤ := A4.scalar 5 - A4.scalar 2 * theta13
    have hW₀_norm : W₀.norm = 1 := by rw [norm_theta13]; unfold evalModel; norm_num
    have hW₀ := fermat_B_5 (x := W₀) (by rw [hW₀_norm]; decide)
    have hrel : A4.scalar 2 * W = A4.scalar v * W₀ + A4.scalar (2 * u - 5 * v) * 1 := by
      dsimp only [W, W₀]; rw [A4.scalar_sub, A4.scalar_mul_scalar, A4.scalar_mul_scalar]; ring
    have hΔ0 := isolation_contradiction (q := qB) (p := 5) (d := 2) (by decide) (by decide) (by decide)
      hU hV hW hW₀ (by decide) hpv hrel hLW (annihilate_B5 W₀ hW₀_norm) hΔ25
      (deriv_bridge (by decide) (by decide) (by decide) hU hV hW₀ normal_certs_ok.2.2.2 deriv_certs_ok.2.2.2.2.2.2.2.2)
    have h2u : 2 * u = 5 * v := by omega
    have hv_even : 2 ∣ v := by omega
    rcases hv_even with ⟨m, rfl⟩
    have hu_eq : u = 5 * m := by omega
    subst hu_eq
    have hm4 : m ^ 4 = 1 := by unfold evalModel at h; ring_nf at h; linarith
    have hm2 : m ^ 2 = 1 := by nlinarith [show m ^ 4 = (m ^ 2) ^ 2 by ring, sq_nonneg (m ^ 2)]
    have : (m - 1) * (m + 1) = 0 := by linarith
    rcases mul_eq_zero.mp this with h1 | h1
    · right; right; left; exact ⟨by omega, by omega⟩
    · right; right; right; exact ⟨by omega, by omega⟩
  · have hu_unit : IsUnit (u : ZMod 125) := by
      have hcop : Nat.Coprime u.natAbs 125 := by
        have h1 : ¬ (5 ∣ u.natAbs) := fun hd => hpu (Int.ofNat_dvd_left.mpr hd)
        have h2 : Nat.Coprime 5 u.natAbs := h5.coprime_iff_not_dvd.mpr h1
        simpa [show (125 : ℕ) = 5 ^ 3 by decide] using (h2.pow_left 3).symm
      exact (ZMod.isUnit_iff_coprime u.natAbs 125).mpr hcop |> fun hu => by
        rcases Int.natAbs_eq u with hu_eq | hu_eq
        · rw [hu_eq, Int.cast_natCast]; exact hu
        · rw [hu_eq, Int.cast_neg, Int.cast_natCast]; exact hu.neg
    rcases hu_unit with ⟨uu, huu⟩
    set tZ : ZMod 125 := (v : ZMod 125) * (↑uu⁻¹ : ZMod 125)
    have h125_uv : (125 : ℤ) ∣ v - (tZ.val : ℤ) * u := by
      change ((125 : ℕ) : ℤ) ∣ v - (tZ.val : ℤ) * u
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast; rw [ZMod.natCast_zmod_val]; dsimp only [tZ]
      rw [← huu, mul_assoc, Units.inv_mul, mul_one, sub_self]
    have hW_congr : A4.DvdInt ((5 ^ 3 : ℕ) : ℤ) (W - A4.scalar u * (1 - A4.scalar (tZ.val : ℤ) * theta13)) := by
      have hdiff : W - A4.scalar u * (1 - A4.scalar (tZ.val : ℤ) * theta13) = A4.scalar (-(v - (tZ.val : ℤ) * u)) * theta13 := by
        dsimp only [W]; rw [A4.scalar_neg, A4.scalar_sub, A4.scalar_mul_scalar]; ring
      rw [hdiff]
      exact A4.dvdInt_of_scalar_mul (dvd_neg.mpr (by simpa using h125_uv)) theta13
    have hWt_norm_nd : ¬ ((5 : ℤ) ∣ (1 - A4.scalar (tZ.val : ℤ) * theta13 : A4 qB ℤ).norm) := by
      have h1 : (1 - A4.scalar (tZ.val : ℤ) * theta13 : A4 qB ℤ) = A4.scalar 1 - A4.scalar (tZ.val : ℤ) * theta13 := rfl
      rw [h1, norm_theta13]
      intro hdiv5
      have h5_eq : (5 : ℤ) ∣ evalModel 13 44 u v - u ^ 4 * evalModel 13 44 1 (tZ.val : ℤ) := by
        have h5_uv : (5 : ℤ) ∣ v - (tZ.val : ℤ) * u := dvd_trans (by decide) h125_uv
        rcases h5_uv with ⟨q, hq⟩
        have hv_eq : v = (tZ.val : ℤ) * u + 5 * q := by linarith
        rw [hv_eq]; unfold evalModel
        refine ⟨q * (-380 * q * u ^ 2 - 152 * (tZ.val : ℤ) * u ^ 3 + 8800 * q ^ 2 * u +
          5280 * q * (tZ.val : ℤ) * u ^ 2 + 1056 * (tZ.val : ℤ) ^ 2 * u ^ 3 -
          55500 * q ^ 3 - 44400 * q ^ 2 * (tZ.val : ℤ) * u - 13320 * q * (tZ.val : ℤ) ^ 2 * u ^ 2 -
          1776 * (tZ.val : ℤ) ^ 3 * u ^ 3), ?_⟩; ring
      have h5_1 : (5 : ℤ) ∣ 1 := by
        rw [← h]; have : evalModel 13 44 u v = (evalModel 13 44 u v - u ^ 4 * evalModel 13 44 1 (tZ.val : ℤ)) +
            u ^ 4 * evalModel 13 44 1 (tZ.val : ℤ) := by ring
        rw [this]; exact dvd_add h5_eq (dvd_mul_of_dvd_right hdiv5 _)
      exact (by decide : ¬ ((5 : ℤ) ∣ 1)) h5_1
    have hWt_ferm := fermat_B_5 hWt_norm_nd
    have hu_ferm := digitJ_dvdInt_of_not_dvd_scalar (q := qB) hpu
    have huWt_ferm : A4.DvdInt 5 ((A4.scalar u * (1 - A4.scalar (tZ.val : ℤ) * theta13)) ^ (5 ^ 12 - 1) - 1) := by
      have h1 := A4.modZModHom_eq_one_of_dvdInt hu_ferm
      have h2 := A4.modZModHom_eq_one_of_dvdInt hWt_ferm
      have h3 : A4.modZModHom qB 5 ((A4.scalar u * (1 - A4.scalar (tZ.val : ℤ) * theta13)) ^ (5 ^ 12 - 1) - 1) = 0 := by
        rw [mul_pow, map_sub, map_mul, h1, h2, mul_one, map_one, sub_self]
      exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (congrArg A4.a h3),
             (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (congrArg A4.b h3),
             (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (congrArg A4.c h3),
             (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (congrArg A4.d h3)⟩
    have hdig_eq := digitJ_congr_depth3 hW_congr huWt_ferm
    rw [digitJ_mul h5 (by decide) hu_ferm hWt_ferm] at hdig_eq
    have hscu := digitJ_scalar (q := qB) 5 (5 ^ 12 - 1) 2 u
    have hdot25 : dotVec ⟨0, 22, 7, 18⟩ (digit2 qB 5 (1 - A4.scalar (tZ.val : ℤ) * theta13)) % 25 = 0 := by
      apply Int.emod_eq_zero_of_dvd
      change ((25 : ℕ) : ℤ) ∣ _
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      have hd2 := digit2_eq_digitJ qB 5 h5 (1 - A4.scalar (tZ.val : ℤ) * theta13)
      unfold dotVec; push_cast
      have hWb : (digitJ 5 (5 ^ 12 - 1) 2 W).b = (digitJ 5 (5 ^ 12 - 1) 2 (1 - A4.scalar (tZ.val : ℤ) * theta13)).b := by
        have h1 := congrArg A4.b hdig_eq; rw [A4.add_b, hscu.1, zero_add] at h1; exact h1
      have hWc : (digitJ 5 (5 ^ 12 - 1) 2 W).c = (digitJ 5 (5 ^ 12 - 1) 2 (1 - A4.scalar (tZ.val : ℤ) * theta13)).c := by
        have h1 := congrArg A4.c hdig_eq; rw [A4.add_c, hscu.2.1, zero_add] at h1; exact h1
      have hWd : (digitJ 5 (5 ^ 12 - 1) 2 W).d = (digitJ 5 (5 ^ 12 - 1) 2 (1 - A4.scalar (tZ.val : ℤ) * theta13)).d := by
        have h1 := congrArg A4.d hdig_eq; rw [A4.add_d, hscu.2.2, zero_add] at h1; exact h1
      have hgoal : ((22 : ℤ) : ZMod (5 ^ 2)) * ((digit2 qB 5 (1 - A4.scalar (tZ.val : ℤ) * theta13)).b : ZMod (5 ^ 2)) +
          ((7 : ℤ) : ZMod (5 ^ 2)) * ((digit2 qB 5 (1 - A4.scalar (tZ.val : ℤ) * theta13)).c : ZMod (5 ^ 2)) +
          ((18 : ℤ) : ZMod (5 ^ 2)) * ((digit2 qB 5 (1 - A4.scalar (tZ.val : ℤ) * theta13)).d : ZMod (5 ^ 2)) = 0 := by
        rw [hd2.1, hd2.2.1, hd2.2.2, ← hWb, ← hWc, ← hWd, hcross2.1, hcross2.2.1, hcross2.2.2]
        exact hLW 2 (by decide)
      simpa using hgoal
    have h4th : isFourthMod 5 (evalModel 13 44 1 (tZ.val : ℤ)) = true := by
      have hres := isFourthMod_of_eval_one h5 h
      obtain ⟨t0, ht0_lt, ht0_dvd, ht0_4⟩ := hres.1 hpu
      have ht_eq5 : (5 : ℤ) ∣ (tZ.val : ℤ) - (t0 : ℤ) := by
        have h5_uv : (5 : ℤ) ∣ v - (tZ.val : ℤ) * u := dvd_trans (by decide) h125_uv
        have h5_diff : (5 : ℤ) ∣ ((tZ.val : ℤ) - (t0 : ℤ)) * u := by
          have : ((tZ.val : ℤ) - (t0 : ℤ)) * u = (v - (t0 : ℤ) * u) - (v - (tZ.val : ℤ) * u) := by ring
          rw [this]; exact dvd_sub ht0_dvd h5_uv
        exact (h5_int.dvd_or_dvd h5_diff).resolve_right hpu
      have hmod5 : evalModel 13 44 1 (tZ.val : ℤ) % 5 = evalModel 13 44 1 (t0 : ℤ) % 5 := by
        rcases ht_eq5 with ⟨q, hq⟩
        have ht_eq : (tZ.val : ℤ) = (t0 : ℤ) + 5 * q := by linarith
        have hd : (5 : ℤ) ∣ evalModel 13 44 1 (tZ.val : ℤ) - evalModel 13 44 1 (t0 : ℤ) := by
          rw [ht_eq]; unfold evalModel
          refine ⟨q * (-380 * q - 152 * (t0 : ℤ) + 8800 * q ^ 2 + 5280 * q * (t0 : ℤ) + 1056 * (t0 : ℤ) ^ 2 -
            55500 * q ^ 3 - 44400 * q ^ 2 * (t0 : ℤ) - 13320 * q * (t0 : ℤ) ^ 2 - 1776 * (t0 : ℤ) ^ 3), ?_⟩; ring
        rcases hd with ⟨q', hq'⟩; omega
      unfold isFourthMod at ht0_4 ⊢; push_cast at ht0_4 ⊢; rw [hmod5]; exact ht0_4
    have hchk := residues_case13_ok.1
    rw [List.all_eq_true] at hchk
    have hspec := hchk tZ.val (List.mem_range.mpr tZ.val_lt)
    simp only [h4th, hdot25, Bool.not_true, bne_self_eq_false, Bool.false_or, beq_iff_eq] at hspec
    have hv5 : (5 : ℤ) ∣ v := by
      have h5_uv : (5 : ℤ) ∣ v - (tZ.val : ℤ) * u := dvd_trans (by decide) h125_uv
      have h5_t : (5 : ℤ) ∣ (tZ.val : ℤ) := by omega
      have : v = (v - (tZ.val : ℤ) * u) + (tZ.val : ℤ) * u := by ring
      rw [this]; exact dvd_add h5_uv (dvd_mul_of_dvd_left h5_t u)
    have hW0 : A4.DvdInt 5 ((1 : A4 qB ℤ) ^ (5 ^ 12 - 1) - 1) := by rw [one_pow, sub_self]; exact A4.dvdInt_zero 5
    have hrel : A4.scalar 1 * W = A4.scalar u * 1 + A4.scalar (-v) * theta13 := by
      dsimp only [W]; rw [A4.scalar_one, A4.scalar_neg]; ring
    have hΔ0 := isolation_contradiction (q := qB) (p := 5) (d := 1) (by decide) (by decide) (by decide)
      hU hV hW hW0 (by decide) hpu hrel hLW (annihilate_one 5 _ uB vB)
      (by simpa [pow_one] using dvd_neg.mpr hv5)
      (deriv_bridge (by decide) (by decide) (by decide) hU hV hW0 normal_certs_ok.2.2.2 deriv_certs_ok.2.2.2.2.2.2.2.1)
    have hv0 : v = 0 := by omega
    subst hv0
    have hu4 : u ^ 4 = 1 := by simpa [evalModel] using h
    have hu2 : u ^ 2 = 1 := by nlinarith [show u ^ 4 = (u ^ 2) ^ 2 by ring, sq_nonneg (u ^ 2)]
    have : (u - 1) * (u + 1) = 0 := by linarith
    rcases mul_eq_zero.mp this with h1 | h1
    · left; exact ⟨by omega, rfl⟩
    · right; left; exact ⟨by omega, rfl⟩


end CrystalsH2Proof

theorem OMA.solution : OMA.R_Arxiv_1601_03081_crystals_components_unique_R3.H2 := by
  intro X Y hY
  have hy : Y ^ 2 = CrystalsH2Proof.rhs X := by unfold CrystalsH2Proof.rhs; linarith
  rcases CrystalsH2Proof.reduce_to_five_models X Y hy with rfl | rfl | ⟨x₀, y₀, p, r, q, s, hfive, hdet, hsub⟩
  · decide
  · decide
  · have hev : CrystalsH2Proof.evalModel x₀ y₀ p q = 1 := by
      have ha := congrArg CrystalsH2Proof.QForm.a hsub
      simpa [CrystalsH2Proof.substQ, CrystalsH2Proof.modelQ, CrystalsH2Proof.evalModel] using ha
    rcases hfive with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hpq := CrystalsH2Proof.solve_caseM3 p q hev
      have hrec := CrystalsH2Proof.recover_x_from_subst hdet hsub 1 0 0 1 (by omega) (by norm_num)
      have hx : X = -3 := by
        have hc := hrec.2.2; norm_num [CrystalsH2Proof.substQ, CrystalsH2Proof.modelQ] at hc; omega
      subst hx; decide
    · have hpq := CrystalsH2Proof.solve_case1 p q hev
      rcases hpq with h1 | h1 | h2 | h2
      · have hrec := CrystalsH2Proof.recover_x_from_subst hdet hsub 1 0 0 1 (by omega) (by norm_num)
        have hx : X = 1 := by
          have hc := hrec.2.2; norm_num [CrystalsH2Proof.substQ, CrystalsH2Proof.modelQ] at hc; omega
        subst hx; decide
      · have hrec := CrystalsH2Proof.recover_x_from_subst hdet hsub 1 0 0 1 (by omega) (by norm_num)
        have hx : X = 1 := by
          have hc := hrec.2.2; norm_num [CrystalsH2Proof.substQ, CrystalsH2Proof.modelQ] at hc; omega
        subst hx; decide
      · have hrec := CrystalsH2Proof.recover_x_from_subst hdet hsub (-1) 1 0 (-1) (by omega) (by norm_num)
        have hx : X = 81 := by
          have hc := hrec.2.2; norm_num [CrystalsH2Proof.substQ, CrystalsH2Proof.modelQ] at hc; omega
        subst hx; decide
      · have hrec := CrystalsH2Proof.recover_x_from_subst hdet hsub (-1) 1 0 (-1) (by omega) (by norm_num)
        have hx : X = 81 := by
          have hc := hrec.2.2; norm_num [CrystalsH2Proof.substQ, CrystalsH2Proof.modelQ] at hc; omega
        subst hx; decide
    · have hpq := CrystalsH2Proof.solve_case3 p q hev
      have hrec := CrystalsH2Proof.recover_x_from_subst hdet hsub 1 0 0 1 (by omega) (by norm_num)
      have hx : X = 3 := by
        have hc := hrec.2.2; norm_num [CrystalsH2Proof.substQ, CrystalsH2Proof.modelQ] at hc; omega
      subst hx; decide
    · have hpq := CrystalsH2Proof.solve_case7 p q hev
      have hrec := CrystalsH2Proof.recover_x_from_subst hdet hsub 1 0 0 1 (by omega) (by norm_num)
      have hx : X = 7 := by
        have hc := hrec.2.2; norm_num [CrystalsH2Proof.substQ, CrystalsH2Proof.modelQ] at hc; omega
      subst hx; decide
    · have hpq := CrystalsH2Proof.solve_case13 p q hev
      rcases hpq with h1 | h1 | h2 | h2
      · have hrec := CrystalsH2Proof.recover_x_from_subst hdet hsub 1 0 0 1 (by omega) (by norm_num)
        have hx : X = 13 := by
          have hc := hrec.2.2; norm_num [CrystalsH2Proof.substQ, CrystalsH2Proof.modelQ] at hc; omega
        subst hx; decide
      · have hrec := CrystalsH2Proof.recover_x_from_subst hdet hsub 1 0 0 1 (by omega) (by norm_num)
        have hx : X = 13 := by
          have hc := hrec.2.2; norm_num [CrystalsH2Proof.substQ, CrystalsH2Proof.modelQ] at hc; omega
        subst hx; decide
      · have hrec := CrystalsH2Proof.recover_x_from_subst hdet hsub 5 2 2 1 (by omega) (by norm_num)
        have hx : X = 1197 := by
          have hc := hrec.2.2; norm_num [CrystalsH2Proof.substQ, CrystalsH2Proof.modelQ] at hc; omega
        subst hx; decide
      · have hrec := CrystalsH2Proof.recover_x_from_subst hdet hsub 5 2 2 1 (by omega) (by norm_num)
        have hx : X = 1197 := by
          have hc := hrec.2.2; norm_num [CrystalsH2Proof.substQ, CrystalsH2Proof.modelQ] at hc; omega
        subst hx; decide
