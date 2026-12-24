import OMAReductions.R_oeis_a254595_R1_H2_R2
import Mathlib

/-!
Proof of `oeis-a254595.R1.H2.R2.H1`: exact quadratic-form bijection partitioning
`ways m` into the strictly positive ternary bulk (`z ≥ 1`) and binary boundary (`z = 0`).
-/

private lemma two_dvd_y_pent (y : ℕ) : 2 ∣ y * (3 * y + 1) := by
  rcases Nat.even_or_odd y with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact ⟨k * (3 * (k + k) + 1), by ring⟩
  · exact ⟨(2 * k + 1) * (3 * k + 2), by ring⟩

private lemma two_dvd_z_gp (z : ℕ) : 2 ∣ z * (3 * z - 1) := by
  cases z with
  | zero => simp
  | succ k =>
    have hsub : 3 * (k + 1) - 1 = 3 * k + 2 := by omega
    rw [hsub]
    rcases Nat.even_or_odd (k + 1) with ⟨j, hj⟩ | ⟨j, hj⟩
    · refine ⟨j * (3 * k + 2), ?_⟩
      rw [hj]; ring
    · have hk : k = 2 * j := by omega
      refine ⟨(2 * j + 1) * (3 * j + 1), ?_⟩
      rw [hj, hk]; ring

private lemma pent_mul_24 (y : ℕ) :
    24 * (y * (3 * y + 1) / 2) + 1 = (6 * y + 1) ^ 2 := by
  have hmul : 2 * (y * (3 * y + 1) / 2) = y * (3 * y + 1) :=
    Nat.mul_div_cancel' (two_dvd_y_pent y)
  nlinarith

private lemma gp_succ_mul_24 (k : ℕ) :
    24 * ((k + 1) * (3 * (k + 1) - 1) / 2) + 1 = (6 * k + 5) ^ 2 := by
  have hsub : 3 * (k + 1) - 1 = 3 * k + 2 := by omega
  rw [hsub]
  have hmul : 2 * ((k + 1) * (3 * k + 2) / 2) = (k + 1) * (3 * k + 2) := by
    have := Nat.mul_div_cancel' (two_dvd_z_gp (k + 1))
    rwa [hsub] at this
  nlinarith

private lemma rep_bulk_iff (x y k m : ℕ) :
    x * (x + 1) + y * (3 * y + 1) / 2 + (k + 1) * (3 * (k + 1) - 1) / 2 = m ↔
      6 * (2 * x + 1) ^ 2 + (6 * y + 1) ^ 2 + (6 * k + 5) ^ 2 = 24 * m + 8 := by
  have hx : 24 * (x * (x + 1)) + 6 = 6 * (2 * x + 1) ^ 2 := by ring
  have hy := pent_mul_24 y
  have hz := gp_succ_mul_24 k
  omega

private lemma rep_bdry_iff (x y m : ℕ) :
    x * (x + 1) + y * (3 * y + 1) / 2 = m ↔
      6 * (2 * x + 1) ^ 2 + (6 * y + 1) ^ 2 + 1 = 24 * m + 8 := by
  have hx : 24 * (x * (x + 1)) + 6 = 6 * (2 * x + 1) ^ 2 := by ring
  have hy := pent_mul_24 y
  omega

theorem OMA.solution : OMA.R_oeis_a254595_R1_H2_R2.H1 := by
  intro m
  unfold OMA.S_oeis_a254595.ways
  let S : Set (ℕ × ℕ × ℕ) :=
    {t | t.1 * (t.1 + 1) + t.2.1 * (3 * t.2.1 + 1) / 2 + t.2.2 * (3 * t.2.2 - 1) / 2 = m}
  let Spos : Set (ℕ × ℕ × ℕ) := {t ∈ S | 0 < t.2.2}
  let Szero : Set (ℕ × ℕ × ℕ) := {t ∈ S | t.2.2 = 0}
  let B : Set (ℕ × ℕ × ℕ) :=
    {t | t.1 % 2 = 1 ∧ t.2.1 % 6 = 1 ∧ t.2.2 % 6 = 5 ∧
      6 * t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2 = 24 * m + 8}
  let D : Set (ℕ × ℕ) :=
    {p | p.1 % 2 = 1 ∧ p.2 % 6 = 1 ∧ 6 * p.1 ^ 2 + p.2 ^ 2 + 1 = 24 * m + 8}
  have hBfin : B.Finite := by
    let box := Finset.range (24 * m + 9) ×ˢ (Finset.range (24 * m + 9) ×ˢ Finset.range (24 * m + 9))
    refine box.finite_toSet.subset ?_
    rintro ⟨a, b, c⟩ ⟨_, _, _, heq⟩
    simp only [box, Finset.mem_coe, Finset.mem_product, Finset.mem_range]
    refine ⟨?_, ?_, ?_⟩ <;> nlinarith
  have hDfin : D.Finite := by
    let box := Finset.range (24 * m + 9) ×ˢ Finset.range (24 * m + 9)
    refine box.finite_toSet.subset ?_
    rintro ⟨a, b⟩ ⟨_, _, heq⟩
    simp only [box, Finset.mem_coe, Finset.mem_product, Finset.mem_range]
    refine ⟨?_, ?_⟩ <;> nlinarith
  let fB : ℕ × ℕ × ℕ → ℕ × ℕ × ℕ := fun t => (2 * t.1 + 1, 6 * t.2.1 + 1, 6 * t.2.2 - 1)
  have hfB_inj : Set.InjOn fB Spos := by
    rintro ⟨x₁, y₁, z₁⟩ h₁ ⟨x₂, y₂, z₂⟩ h₂ h
    have hz₁ : 0 < z₁ := h₁.2
    have hz₂ : 0 < z₂ := h₂.2
    simp only [fB, Prod.mk.injEq] at h
    have : x₁ = x₂ ∧ y₁ = y₂ ∧ z₁ = z₂ := by omega
    rcases this with ⟨rfl, rfl, rfl⟩; rfl
  have hfB_img : fB '' Spos = B := by
    ext ⟨a, b, c⟩
    constructor
    · rintro ⟨⟨x, y, z⟩, ⟨hS, hz⟩, heq⟩
      simp only [fB, Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, rfl, rfl⟩
      cases z with
      | zero => simp at hz
      | succ k =>
        have hsub : 6 * (k + 1) - 1 = 6 * k + 5 := by omega
        simp only [hsub, B, Set.mem_ofPred_eq]
        refine ⟨by omega, by omega, by omega, (rep_bulk_iff x y k m).mp hS⟩
    · rintro ⟨ha, hb, hc, heq⟩
      change a % 2 = 1 at ha
      change b % 6 = 1 at hb
      change c % 6 = 5 at hc
      refine ⟨(a / 2, b / 6, c / 6 + 1), ⟨?_, Nat.succ_pos _⟩, ?_⟩
      · change (a / 2) * (a / 2 + 1) + (b / 6) * (3 * (b / 6) + 1) / 2 +
            (c / 6 + 1) * (3 * (c / 6 + 1) - 1) / 2 = m
        rw [rep_bulk_iff]
        have ha' : 2 * (a / 2) + 1 = a := by omega
        have hb' : 6 * (b / 6) + 1 = b := by omega
        have hc' : 6 * (c / 6) + 5 = c := by omega
        rw [ha', hb', hc']; exact heq
      · simp only [fB, Prod.mk.injEq]
        exact ⟨by omega, by omega, by omega⟩
  let fD : ℕ × ℕ × ℕ → ℕ × ℕ := fun t => (2 * t.1 + 1, 6 * t.2.1 + 1)
  have hfD_inj : Set.InjOn fD Szero := by
    rintro ⟨x₁, y₁, z₁⟩ h₁ ⟨x₂, y₂, z₂⟩ h₂ h
    have hz₁ : z₁ = 0 := h₁.2
    have hz₂ : z₂ = 0 := h₂.2
    simp only [fD, Prod.mk.injEq] at h
    have : x₁ = x₂ ∧ y₁ = y₂ := by omega
    rcases this with ⟨rfl, rfl⟩; subst hz₁; subst hz₂; rfl
  have hfD_img : fD '' Szero = D := by
    ext ⟨a, b⟩
    constructor
    · rintro ⟨⟨x, y, z⟩, ⟨hS, hz⟩, heq⟩
      simp only [fD, Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, rfl⟩
      subst hz
      simp only [S, Set.mem_ofPred_eq, zero_mul, Nat.zero_div, add_zero] at hS
      simp only [D, Set.mem_ofPred_eq]
      exact ⟨by omega, by omega, (rep_bdry_iff x y m).mp hS⟩
    · rintro ⟨ha, hb, heq⟩
      refine ⟨(a / 2, b / 6, 0), ⟨?_, rfl⟩, ?_⟩
      · simp only [S, Set.mem_ofPred_eq, zero_mul, Nat.zero_div, add_zero]
        rw [rep_bdry_iff]
        have ha' : 2 * (a / 2) + 1 = a := by omega
        have hb' : 6 * (b / 6) + 1 = b := by omega
        rw [ha', hb']; exact heq
      · simp only [fD, Prod.mk.injEq]
        exact ⟨by omega, by omega⟩
  have hSpos_fin : Spos.Finite := Set.Finite.of_finite_image (hfB_img ▸ hBfin) hfB_inj
  have hSzero_fin : Szero.Finite := Set.Finite.of_finite_image (hfD_img ▸ hDfin) hfD_inj
  have hunion : S = Spos ∪ Szero := by
    ext ⟨x, y, z⟩
    simp only [Spos, Szero, Set.mem_union, Set.mem_ofPred_eq]
    constructor
    · intro h
      by_cases hz : z = 0
      · exact Or.inr ⟨h, hz⟩
      · exact Or.inl ⟨h, Nat.pos_of_ne_zero hz⟩
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  have hdisj : Disjoint Spos Szero := by
    rw [Set.disjoint_left]
    rintro ⟨x, y, z⟩ h1 h2
    have := h1.2; have := h2.2; omega
  change S.ncard = B.ncard + D.ncard
  rw [hunion, Set.ncard_union_eq hdisj hSpos_fin hSzero_fin]
  rw [← hfB_img, ← hfD_img, hfB_inj.ncard_image, hfD_inj.ncard_image]
