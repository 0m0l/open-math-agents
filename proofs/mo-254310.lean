import OMAStatements.S_mo_254310

namespace OMA_mo_254310

open OMA.S_mo_254310

-- Core determinant and Cramer identities on Vec4

private lemma det4_add_0 (a a' b c d : Vec4) :
    det4 (vecAdd a a') b c d = det4 a b c d + det4 a' b c d := by
  unfold det4 det3 det2 vecAdd; grind

private lemma det4_smul_0 (k : Int) (a b c d : Vec4) :
    det4 (vecSmul k a) b c d = k * det4 a b c d := by
  unfold det4 det3 det2 vecSmul; grind

private lemma det4_swap_01 (a b c d : Vec4) : det4 b a c d = -det4 a b c d := by
  unfold det4 det3 det2; grind

private lemma det4_swap_12 (a b c d : Vec4) : det4 a c b d = -det4 a b c d := by
  unfold det4 det3 det2; grind

private lemma det4_swap_23 (a b c d : Vec4) : det4 a b d c = -det4 a b c d := by
  unfold det4 det3 det2; grind

private lemma det4_self_01 (a c d : Vec4) : det4 a a c d = 0 := by
  have := det4_swap_01 a a c d; omega

private lemma det4_self_02 (a b d : Vec4) : det4 a b a d = 0 := by
  have := det4_swap_12 a b a d; rw [det4_self_01] at this; omega

private lemma det4_self_03 (a b c : Vec4) : det4 a b c a = 0 := by
  have := det4_swap_23 a b c a; rw [det4_self_02] at this; omega

private lemma det4_self_12 (a b d : Vec4) : det4 a b b d = 0 := by
  have := det4_swap_12 a b b d; omega

private lemma det4_self_13 (a b c : Vec4) : det4 a b c b = 0 := by
  have := det4_swap_23 a b c b; rw [det4_self_12] at this; omega

private lemma det4_self_23 (a b c : Vec4) : det4 a b c c = 0 := by
  have := det4_swap_23 a b c c; omega

private lemma det4_add_1 (a b b' c d : Vec4) :
    det4 a (vecAdd b b') c d = det4 a b c d + det4 a b' c d := by
  have h1 := det4_swap_01 (vecAdd b b') a c d
  have h2 := det4_swap_01 b a c d
  have h3 := det4_swap_01 b' a c d
  rw [det4_add_0] at h1; omega

private lemma det4_smul_1 (k : Int) (a b c d : Vec4) :
    det4 a (vecSmul k b) c d = k * det4 a b c d := by
  rw [← Int.neg_neg (det4 a _ c d), ← det4_swap_01, det4_smul_0, det4_swap_01]; grind

private lemma det4_add_2 (a b c c' d : Vec4) :
    det4 a b (vecAdd c c') d = det4 a b c d + det4 a b c' d := by
  have h1 := det4_swap_12 a (vecAdd c c') b d
  have h2 := det4_swap_12 a c b d
  have h3 := det4_swap_12 a c' b d
  rw [det4_add_1] at h1; omega

private lemma det4_smul_2 (k : Int) (a b c d : Vec4) :
    det4 a b (vecSmul k c) d = k * det4 a b c d := by
  rw [← Int.neg_neg (det4 a b _ d), ← det4_swap_12, det4_smul_1, det4_swap_12]; grind

private lemma det4_add_3 (a b c d d' : Vec4) :
    det4 a b c (vecAdd d d') = det4 a b c d + det4 a b c d' := by
  have h1 := det4_swap_23 a b (vecAdd d d') c
  have h2 := det4_swap_23 a b d c
  have h3 := det4_swap_23 a b d' c
  rw [det4_add_2] at h1; omega

private lemma det4_smul_3 (k : Int) (a b c d : Vec4) :
    det4 a b c (vecSmul k d) = k * det4 a b c d := by
  rw [← Int.neg_neg (det4 a b c _), ← det4_swap_23, det4_smul_2, det4_swap_23]; grind

private lemma reidSum_add (σ : SimpCone4) (u v : Vec4) :
    reidSum σ (vecAdd u v) = reidSum σ u + reidSum σ v := by
  unfold reidSum cramer0 cramer1 cramer2 cramer3
  rw [det4_add_0, det4_add_1, det4_add_2, det4_add_3]; omega

private lemma reidSum_smul (σ : SimpCone4) (k : Int) (u : Vec4) :
    reidSum σ (vecSmul k u) = k * reidSum σ u := by
  unfold reidSum cramer0 cramer1 cramer2 cramer3
  rw [det4_smul_0, det4_smul_1, det4_smul_2, det4_smul_3]; grind

private lemma reidSum_zero (σ : SimpCone4) : reidSum σ vecZero = 0 := by
  have h : vecZero = vecSmul 0 vecZero := rfl
  rw [h, reidSum_smul, Int.zero_mul]

private lemma cramer_identity (σ : SimpCone4) (u : Vec4) :
    vecSmul (coneDet σ) u =
      vecAdd (vecAdd (vecSmul (cramer0 σ u) σ.r0) (vecSmul (cramer1 σ u) σ.r1))
             (vecAdd (vecSmul (cramer2 σ u) σ.r2) (vecSmul (cramer3 σ u) σ.r3)) := by
  cases σ with | mk r0 r1 r2 r3 =>
  cases r0; cases r1; cases r2; cases r3; cases u
  unfold vecSmul vecAdd coneDet cramer0 cramer1 cramer2 cramer3 det4 det3 det2
  congr 1 <;> grind

private lemma inCone_cramer_nonneg {σ : SimpCone4} {u : Vec4} (hu : InCone σ u) :
    cramer0 σ u * coneDet σ ≥ 0 ∧
    cramer1 σ u * coneDet σ ≥ 0 ∧
    cramer2 σ u * coneDet σ ≥ 0 ∧
    cramer3 σ u * coneDet σ ≥ 0 := by
  obtain ⟨m, c0, c1, c2, c3, hm, hc0, hc1, hc2, hc3, heq⟩ := hu
  have h0 : m * cramer0 σ u = c0 * coneDet σ := by
    unfold cramer0 coneDet
    rw [← det4_smul_0, heq, det4_add_0, det4_add_0, det4_add_0,
        det4_smul_0, det4_smul_0, det4_smul_0, det4_smul_0,
        det4_self_01, det4_self_02, det4_self_03]
    grind
  have h1 : m * cramer1 σ u = c1 * coneDet σ := by
    unfold cramer1 coneDet
    rw [← det4_smul_1, heq, det4_add_1, det4_add_1, det4_add_1,
        det4_smul_1, det4_smul_1, det4_smul_1, det4_smul_1,
        det4_self_01, det4_self_12, det4_self_13]
    grind
  have h2 : m * cramer2 σ u = c2 * coneDet σ := by
    unfold cramer2 coneDet
    rw [← det4_smul_2, heq, det4_add_2, det4_add_2, det4_add_2,
        det4_smul_2, det4_smul_2, det4_smul_2, det4_smul_2,
        det4_self_02, det4_self_12, det4_self_23]
    grind
  have h3 : m * cramer3 σ u = c3 * coneDet σ := by
    unfold cramer3 coneDet
    rw [← det4_smul_3, heq, det4_add_3, det4_add_3, det4_add_3,
        det4_smul_3, det4_smul_3, det4_smul_3, det4_smul_3,
        det4_self_03, det4_self_13, det4_self_23]
    grind
  have hsq : 0 ≤ coneDet σ * coneDet σ := by
    cases coneDet σ with
    | ofNat n => exact Int.natCast_nonneg _
    | negSucc n => change 0 ≤ (((n + 1) * (n + 1) : Nat) : Int); exact Int.natCast_nonneg _
  have hcancel : ∀ x c : Int, c ≥ 0 → m * x = c * coneDet σ → x * coneDet σ ≥ 0 := by
    intro x c hc hmx
    have hmul : m * (x * coneDet σ) = c * (coneDet σ * coneDet σ) := by
      have : m * (x * coneDet σ) = (m * x) * coneDet σ := by grind
      rw [this, hmx]; grind
    have hnn : 0 ≤ m * (x * coneDet σ) := by rw [hmul]; exact Int.mul_nonneg hc hsq
    by_cases hlt : x * coneDet σ < 0
    · have : m * (x * coneDet σ) < 0 := Int.mul_neg_of_pos_of_neg hm hlt
      omega
    · omega
  exact ⟨hcancel _ c0 hc0 h0, hcancel _ c1 hc1 h1, hcancel _ c2 hc2 h2, hcancel _ c3 hc3 h3⟩

-- Helper: determinant of 4 vectors chosen from a 4-element set is 0 or ± det4 a b c d
private lemma det4_perm_abs {a b c d : Vec4} {x0 x1 x2 x3 : Vec4}
    (h0 : x0 = a ∨ x0 = b ∨ x0 = c ∨ x0 = d)
    (h1 : x1 = a ∨ x1 = b ∨ x1 = c ∨ x1 = d)
    (h2 : x2 = a ∨ x2 = b ∨ x2 = c ∨ x2 = d)
    (h3 : x3 = a ∨ x3 = b ∨ x3 = c ∨ x3 = d) :
    det4 x0 x1 x2 x3 = 0 ∨ det4 x0 x1 x2 x3 = det4 a b c d ∨ det4 x0 x1 x2 x3 = -det4 a b c d := by
  -- Use det4_swap_01, det4_swap_12, det4_swap_23 to sort any 4-tuple of {a, b, c, d}
  have h02 : ∀ u v w t, det4 w v u t = -det4 u v w t := fun u v w t => by
    rw [det4_swap_01, det4_swap_12, det4_swap_01]; omega
  have h03 : ∀ u v w t, det4 t v w u = -det4 u v w t := fun u v w t => by
    rw [h02, det4_swap_23, h02]; omega
  have h13 : ∀ u v w t, det4 u t w v = -det4 u v w t := fun u v w t => by
    rw [det4_swap_12, det4_swap_23, det4_swap_12]; omega
  -- Actually, direct case split on the 4^4 = 256 cases is tiny if we handle duplicates first!
  by_cases d01 : x0 = x1
  · subst d01; exact Or.inl (det4_self_01 _ _ _)
  by_cases d02 : x0 = x2
  · subst d02; exact Or.inl (det4_self_02 _ _ _)
  by_cases d03 : x0 = x3
  · subst d03; exact Or.inl (det4_self_03 _ _ _)
  by_cases d12 : x1 = x2
  · subst d12; exact Or.inl (det4_self_12 _ _ _)
  by_cases d13 : x1 = x3
  · subst d13; exact Or.inl (det4_self_13 _ _ _)
  by_cases d23 : x2 = x3
  · subst d23; exact Or.inl (det4_self_23 _ _ _)
  -- Now all 4 are pairwise distinct, so only 24 permutations!
  rcases h0 with rfl | rfl | rfl | rfl <;>
  rcases h1 with rfl | rfl | rfl | rfl <;>
  rcases h2 with rfl | rfl | rfl | rfl <;>
  rcases h3 with rfl | rfl | rfl | rfl <;>
  first
  | exact absurd rfl d01 | exact absurd rfl d02 | exact absurd rfl d03
  | exact absurd rfl d12 | exact absurd rfl d13 | exact absurd rfl d23
  | (right; first
    | exact Or.inl rfl
    | (rw [det4_swap_23]; exact Or.inr rfl)
    | (rw [det4_swap_12]; exact Or.inr rfl)
    | (rw [det4_swap_12, det4_swap_23]; exact Or.inl (by omega))
    | (rw [det4_swap_23, det4_swap_12]; exact Or.inl (by omega))
    | (rw [h13]; exact Or.inr rfl)
    | (rw [det4_swap_01]; exact Or.inr rfl)
    | (rw [det4_swap_01, det4_swap_23]; exact Or.inl (by omega))
    | (rw [det4_swap_01, det4_swap_12]; exact Or.inl (by omega))
    | (rw [det4_swap_01, det4_swap_12, det4_swap_23]; exact Or.inr (by omega))
    | (rw [det4_swap_01, det4_swap_23, det4_swap_12]; exact Or.inr (by omega))
    | (rw [det4_swap_01, h13]; exact Or.inl (by omega))
    | (rw [h02]; exact Or.inr rfl)
    | (rw [h02, det4_swap_23]; exact Or.inl (by omega))
    | (rw [h02, det4_swap_12]; exact Or.inl (by omega))
    | (rw [h02, det4_swap_12, det4_swap_23]; exact Or.inr (by omega))
    | (rw [h02, det4_swap_23, det4_swap_12]; exact Or.inr (by omega))
    | (rw [h02, h13]; exact Or.inl (by omega))
    | (rw [h03]; exact Or.inr rfl)
    | (rw [h03, det4_swap_23]; exact Or.inl (by omega))
    | (rw [h03, det4_swap_12]; exact Or.inl (by omega))
    | (rw [h03, det4_swap_12, det4_swap_23]; exact Or.inr (by omega))
    | (rw [h03, det4_swap_23, det4_swap_12]; exact Or.inr (by omega))
    | (rw [h03, h13]; exact Or.inl (by omega)))

-- Part 1: Every singular Q-factorial toric 4-fold admitting a toric crepant resolution is canonical and not terminal

private lemma part1 (σ : SimpCone4) (fan : List SimpCone4)
    (hqf : IsQFactorial σ) (hns : ¬ IsSmooth σ) (hres : IsToricCrepantResolution σ fan) :
    IsCanonical σ ∧ ¬ IsTerminal σ := by
  constructor
  · refine ⟨hqf.1, ?_⟩
    intro u hu hune
    obtain ⟨τ, hτ_mem, huτ⟩ := hres.2 u hu
    obtain ⟨hτ_sm, hr0, hr1, hr2, hr3⟩ := hres.1 τ hτ_mem
    have hc := inCone_cramer_nonneg huτ
    have hreid_τ : reidSum τ u * coneDet τ ≥ 1 := by
      have hsum : reidSum τ u * coneDet τ =
          cramer0 τ u * coneDet τ + cramer1 τ u * coneDet τ +
          cramer2 τ u * coneDet τ + cramer3 τ u * coneDet τ := by
        unfold reidSum; grind
      by_cases h0 : reidSum τ u * coneDet τ = 0
      · exfalso
        have hc0 : cramer0 τ u * coneDet τ = 0 := by omega
        have hc1 : cramer1 τ u * coneDet τ = 0 := by omega
        have hc2 : cramer2 τ u * coneDet τ = 0 := by omega
        have hc3 : cramer3 τ u * coneDet τ = 0 := by omega
        have hdet_ne : coneDet τ ≠ 0 := by rcases hτ_sm with h | h <;> omega
        have h0' : cramer0 τ u = 0 := (Int.mul_eq_zero.mp hc0).elim id (fun h => absurd h hdet_ne)
        have h1' : cramer1 τ u = 0 := (Int.mul_eq_zero.mp hc1).elim id (fun h => absurd h hdet_ne)
        have h2' : cramer2 τ u = 0 := (Int.mul_eq_zero.mp hc2).elim id (fun h => absurd h hdet_ne)
        have h3' : cramer3 τ u = 0 := (Int.mul_eq_zero.mp hc3).elim id (fun h => absurd h hdet_ne)
        have hcr := cramer_identity τ u
        rw [h0', h1', h2', h3'] at hcr
        have hzero : vecSmul (coneDet τ) u = vecZero := by
          rw [hcr]; simp [vecAdd, vecSmul, vecZero]
        have hu0 : u = vecZero := by
          cases u with | mk x0 x1 x2 x3 =>
          unfold vecSmul vecZero at hzero
          have hx0 : coneDet τ * x0 = 0 := congrArg Vec4.x0 hzero
          have hx1 : coneDet τ * x1 = 0 := congrArg Vec4.x1 hzero
          have hx2 : coneDet τ * x2 = 0 := congrArg Vec4.x2 hzero
          have hx3 : coneDet τ * x3 = 0 := congrArg Vec4.x3 hzero
          have : x0 = 0 := (Int.mul_eq_zero.mp hx0).elim (fun h => absurd h hdet_ne) id
          have : x1 = 0 := (Int.mul_eq_zero.mp hx1).elim (fun h => absurd h hdet_ne) id
          have : x2 = 0 := (Int.mul_eq_zero.mp hx2).elim (fun h => absurd h hdet_ne) id
          have : x3 = 0 := (Int.mul_eq_zero.mp hx3).elim (fun h => absurd h hdet_ne) id
          simp [*, vecZero]
        exact hune hu0
      · omega
    have hreid_eq : coneDet τ * reidSum σ u = reidSum τ u * coneDet σ := by
      have hcr := congrArg (reidSum σ) (cramer_identity τ u)
      rw [reidSum_smul, reidSum_add, reidSum_add, reidSum_add,
          reidSum_smul, reidSum_smul, reidSum_smul, reidSum_smul,
          hr0.2, hr1.2, hr2.2, hr3.2] at hcr
      rw [hcr]
      change cramer0 τ u * coneDet σ + cramer1 τ u * coneDet σ +
          (cramer2 τ u * coneDet σ + cramer3 τ u * coneDet σ) =
          (cramer0 τ u + cramer1 τ u + cramer2 τ u + cramer3 τ u) * coneDet σ
      grind
    have hsq_τ : coneDet τ * coneDet τ = 1 := by rcases hτ_sm with h | h <;> rw [h] <;> rfl
    have hsq_σ : 0 ≤ coneDet σ * coneDet σ := by
      cases coneDet σ with
      | ofNat n => exact Int.natCast_nonneg _
      | negSucc n => change 0 ≤ (((n + 1) * (n + 1) : Nat) : Int); exact Int.natCast_nonneg _
    have hmul : reidSum σ u * coneDet σ = (reidSum τ u * coneDet τ) * (coneDet σ * coneDet σ) := by
      have h1 : (coneDet τ * coneDet τ) * (reidSum σ u * coneDet σ) =
          (coneDet τ * reidSum σ u) * (coneDet τ * coneDet σ) := by grind
      rw [hsq_τ, Int.one_mul, hreid_eq] at h1
      rw [h1]; grind
    rw [hmul]
    have : 0 ≤ (reidSum τ u * coneDet τ - 1) * (coneDet σ * coneDet σ) :=
      Int.mul_nonneg (by omega) hsq_σ
    grind
  · intro hterm
    -- Take r0 ∈ σ, so fan is nonempty
    have hr0_in : InCone σ σ.r0 := ⟨1, 1, 0, 0, 0, by omega, by omega, by omega, by omega, by omega, by
      cases σ.r0; simp [vecSmul, vecAdd]⟩
    obtain ⟨τ, hτ_mem, _⟩ := hres.2 σ.r0 hr0_in
    obtain ⟨hτ_sm, hr0, hr1, hr2, hr3⟩ := hres.1 τ hτ_mem
    have hray : ∀ v : Vec4, IsCrepantPoint σ v → IsRayGenerator σ v := by
      intro v hv
      by_cases hrg : IsRayGenerator σ v
      · exact hrg
      · exfalso
        have hvne : v ≠ vecZero := fun h => by
          have := hv.2; rw [h, reidSum_zero] at this; exact hqf.1 this.symm
        have hgt := hterm.2 v hv.1 hvne hrg
        rw [hv.2] at hgt
        omega
    have hdet := det4_perm_abs (hray _ hr0) (hray _ hr1) (hray _ hr2) (hray _ hr3)
    rcases hdet with h0 | hpos | hneg
    · rcases hτ_sm with h | h <;> unfold coneDet at h <;> omega
    · apply hns
      rcases hτ_sm with h | h
      · exact Or.inl (hpos.symm.trans h)
      · exact Or.inr (hpos.symm.trans h)
    · apply hns
      rcases hτ_sm with h | h
      · exact Or.inr (by unfold coneDet at h ⊢; omega)
      · exact Or.inl (by unfold coneDet at h ⊢; omega)

-- Part 2: Explicit canonical isolated 4-fold singularity C^4 / (1/5)(1, 1, 1, 2)

private def r0Ex : Vec4 := ⟨1, 0, 0, 0⟩
private def r1Ex : Vec4 := ⟨0, 1, 0, 0⟩
private def r2Ex : Vec4 := ⟨0, 0, 1, 0⟩
private def r3Ex : Vec4 := ⟨2, 2, 2, 5⟩
private def uEx : Vec4 := ⟨1, 1, 1, 2⟩

private def sigmaEx : SimpCone4 := ⟨r0Ex, r1Ex, r2Ex, r3Ex⟩
private def tau0Ex : SimpCone4 := ⟨uEx, r1Ex, r2Ex, r3Ex⟩
private def tau1Ex : SimpCone4 := ⟨r0Ex, uEx, r2Ex, r3Ex⟩
private def tau2Ex : SimpCone4 := ⟨r0Ex, r1Ex, uEx, r3Ex⟩
private def sigma'Ex : SimpCone4 := ⟨r0Ex, r1Ex, r2Ex, uEx⟩

private lemma prim_unit0 : IsPrimitive r0Ex :=
  ⟨by decide, fun d hd ⟨h0, _, _, _⟩ => by
    obtain ⟨k, hk⟩ := h0
    dsimp [r0Ex] at hk
    have : d ≤ 1 := by
      by_cases hk0 : k ≤ 0
      · have : d * k ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos (by omega) hk0; omega
      · have : d * 1 ≤ d * k := Int.mul_le_mul_of_nonneg_left (by omega) (by omega); omega
    omega⟩

private lemma prim_unit1 : IsPrimitive r1Ex :=
  ⟨by decide, fun d hd ⟨_, h1, _, _⟩ => by
    obtain ⟨k, hk⟩ := h1; dsimp [r1Ex] at hk
    by_cases hk0 : k ≤ 0
    · have : d * k ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos (by omega) hk0; omega
    · have : d * 1 ≤ d * k := Int.mul_le_mul_of_nonneg_left (by omega) (by omega); omega⟩

private lemma prim_unit2 : IsPrimitive r2Ex :=
  ⟨by decide, fun d hd ⟨_, _, h2, _⟩ => by
    obtain ⟨k, hk⟩ := h2; dsimp [r2Ex] at hk
    by_cases hk0 : k ≤ 0
    · have : d * k ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos (by omega) hk0; omega
    · have : d * 1 ≤ d * k := Int.mul_le_mul_of_nonneg_left (by omega) (by omega); omega⟩

private lemma prim_uEx : IsPrimitive uEx :=
  ⟨by decide, fun d hd ⟨h0, _, _, _⟩ => by
    obtain ⟨k, hk⟩ := h0; dsimp [uEx] at hk
    by_cases hk0 : k ≤ 0
    · have : d * k ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos (by omega) hk0; omega
    · have : d * 1 ≤ d * k := Int.mul_le_mul_of_nonneg_left (by omega) (by omega); omega⟩

private lemma prim_r3Ex : IsPrimitive r3Ex :=
  ⟨by decide, fun d hd ⟨h0, _, _, h3⟩ => by
    obtain ⟨k0, hk0⟩ := h0
    obtain ⟨k3, hk3⟩ := h3
    dsimp [r3Ex] at hk0 hk3
    have h1 : d * (k3 - 2 * k0) = 1 := by grind
    by_cases hk : k3 - 2 * k0 ≤ 0
    · have : d * (k3 - 2 * k0) ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos (by omega) hk; omega
    · have : d * 1 ≤ d * (k3 - 2 * k0) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega); omega⟩

private lemma sigmaEx_cramer (w : Vec4) :
    coneDet sigmaEx = 5 ∧
    cramer0 sigmaEx w = 5 * w.x0 - 2 * w.x3 ∧
    cramer1 sigmaEx w = 5 * w.x1 - 2 * w.x3 ∧
    cramer2 sigmaEx w = 5 * w.x2 - 2 * w.x3 ∧
    cramer3 sigmaEx w = w.x3 ∧
    reidSum sigmaEx w = 5 * (w.x0 + w.x1 + w.x2 - w.x3) := by
  cases w
  refine ⟨by decide, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (dsimp [reidSum, cramer0, cramer1, cramer2, cramer3, sigmaEx, r0Ex, r1Ex, r2Ex, r3Ex, det4, det3, det2]; grind)

private lemma sigma'Ex_cramer (w : Vec4) :
    coneDet sigma'Ex = 2 ∧
    cramer0 sigma'Ex w = 2 * w.x0 - w.x3 ∧
    cramer1 sigma'Ex w = 2 * w.x1 - w.x3 ∧
    cramer2 sigma'Ex w = 2 * w.x2 - w.x3 ∧
    cramer3 sigma'Ex w = w.x3 ∧
    reidSum sigma'Ex w = 2 * (w.x0 + w.x1 + w.x2 - w.x3) := by
  cases w
  refine ⟨by decide, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (dsimp [reidSum, cramer0, cramer1, cramer2, cramer3, sigma'Ex, r0Ex, r1Ex, r2Ex, uEx, det4, det3, det2]; grind)

private lemma part2 :
    ∃ (σ : SimpCone4) (u : Vec4) (τ0 τ1 τ2 σ' : SimpCone4),
      IsQFactorial σ ∧
      IsIsolatedSingularity σ ∧
      IsCanonical σ ∧
      ¬ IsTerminal σ ∧
      IsCrepantPoint σ u ∧
      ¬ IsRayGenerator σ u ∧
      (∀ v : Vec4, IsCrepantPoint σ v → ¬ IsRayGenerator σ v → v = u) ∧
      (∀ fan : List SimpCone4, ¬ IsToricCrepantResolution σ fan) ∧
      IsSmooth τ0 ∧ IsSmooth τ1 ∧ IsSmooth τ2 ∧
      IsQFactorial σ' ∧ IsIsolatedSingularity σ' ∧ IsTerminal σ' ∧
      (∀ w : Vec4, InCone σ w →
        InCone τ0 w ∨ InCone τ1 w ∨ InCone τ2 w ∨ InCone σ' w) := by
  refine ⟨sigmaEx, uEx, tau0Ex, tau1Ex, tau2Ex, sigma'Ex, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- IsQFactorial sigmaEx
    exact ⟨by decide, prim_unit0, prim_unit1, prim_unit2, prim_r3Ex⟩
  · -- IsIsolatedSingularity sigmaEx
    refine ⟨by unfold IsSmooth; decide,
      ⟨⟨1, 0, 0, 2⟩, by decide⟩,
      ⟨⟨0, 1, 0, 2⟩, by decide⟩,
      ⟨⟨0, 0, 1, 2⟩, by decide⟩,
      ⟨⟨0, 0, 0, 1⟩, by decide⟩⟩
  · -- IsCanonical sigmaEx
    refine ⟨by decide, ?_⟩
    intro w hw hwne
    have hc := inCone_cramer_nonneg hw
    have ⟨hdet, h0, h1, h2, h3, hreid⟩ := sigmaEx_cramer w
    rw [hdet] at hc ⊢
    rw [h0, h1, h2, h3] at hc
    rw [hreid]
    by_cases hle : w.x0 + w.x1 + w.x2 - w.x3 ≤ 0
    · exfalso
      have hx3 : w.x3 = 0 := by omega
      have hx0 : w.x0 = 0 := by omega
      have hx1 : w.x1 = 0 := by omega
      have hx2 : w.x2 = 0 := by omega
      cases w; simp_all [vecZero]
    · omega
  · -- ¬ IsTerminal sigmaEx
    intro hterm
    have hu_in : InCone sigmaEx uEx :=
      ⟨5, 1, 1, 1, 2, by omega, by omega, by omega, by omega, by omega, by decide⟩
    have hgt := hterm.2 uEx hu_in (by decide) (by unfold IsRayGenerator sigmaEx r0Ex r1Ex r2Ex r3Ex uEx; decide)
    have : reidSum sigmaEx uEx * coneDet sigmaEx = coneDet sigmaEx * coneDet sigmaEx := by decide
    omega
  · -- IsCrepantPoint sigmaEx uEx
    exact ⟨⟨5, 1, 1, 1, 2, by omega, by omega, by omega, by omega, by omega, by decide⟩, by decide⟩
  · -- ¬ IsRayGenerator sigmaEx uEx
    unfold IsRayGenerator sigmaEx r0Ex r1Ex r2Ex r3Ex uEx; decide
  · -- Unique non-ray crepant point
    intro v ⟨hv_in, hv_reid⟩ hv_nrg
    have hc := inCone_cramer_nonneg hv_in
    have ⟨hdet, h0, h1, h2, h3, hreid⟩ := sigmaEx_cramer v
    rw [hdet] at hc hv_reid
    rw [h0, h1, h2, h3] at hc
    rw [hreid] at hv_reid
    have hsum : v.x0 + v.x1 + v.x2 - v.x3 = 1 := by omega
    have hx3_ge : 0 ≤ v.x3 := by omega
    have hx3_le : v.x3 ≤ 5 := by omega
    cases v with | mk x0 x1 x2 x3 =>
    dsimp only at hc hsum hx3_ge hx3_le
    unfold IsRayGenerator sigmaEx r0Ex r1Ex r2Ex r3Ex at hv_nrg
    by_cases h30 : x3 = 0
    · subst h30
      have : (x0 = 1 ∧ x1 = 0 ∧ x2 = 0) ∨ (x0 = 0 ∧ x1 = 1 ∧ x2 = 0) ∨ (x0 = 0 ∧ x1 = 0 ∧ x2 = 1) := by omega
      rcases this with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
        exact False.elim (hv_nrg (by simp))
    · by_cases h35 : x3 = 5
      · subst h35
        have hx0 : x0 = 2 := by omega
        have hx1 : x1 = 2 := by omega
        have hx2 : x2 = 2 := by omega
        subst hx0; subst hx1; subst hx2
        exact False.elim (hv_nrg (by simp))
      · have hx32 : x3 = 2 := by omega
        subst hx32
        have hx0 : x0 = 1 := by omega
        have hx1 : x1 = 1 := by omega
        have hx2 : x2 = 1 := by omega
        subst hx0; subst hx1; subst hx2; rfl
  · -- No toric crepant resolution of sigmaEx
    intro fan hres
    let w : Vec4 := ⟨1, 1, 1, 1⟩
    have hw_in : InCone sigmaEx w :=
      ⟨5, 3, 3, 3, 1, by omega, by omega, by omega, by omega, by omega, by decide⟩
    obtain ⟨τ, hτ_mem, hwτ⟩ := hres.2 w hw_in
    obtain ⟨hτ_sm, hr0, hr1, hr2, hr3⟩ := hres.1 τ hτ_mem
    have hcrep_mem : ∀ v : Vec4, IsCrepantPoint sigmaEx v →
        v = r0Ex ∨ v = r1Ex ∨ v = r2Ex ∨ v = r3Ex ∨ v = uEx := by
      intro v hv
      by_cases hrg : IsRayGenerator sigmaEx v
      · rcases hrg with rfl | rfl | rfl | rfl <;> simp [sigmaEx]
      · have hc := inCone_cramer_nonneg hv.1
        have ⟨hdet, h0, h1, h2, h3, hreid⟩ := sigmaEx_cramer v
        have hvr := hv.2
        rw [hdet] at hc hvr
        rw [h0, h1, h2, h3] at hc
        rw [hreid] at hvr
        cases v with | mk x0 x1 x2 x3 =>
        dsimp only at hc hvr
        unfold IsRayGenerator sigmaEx r0Ex r1Ex r2Ex r3Ex at hrg
        have hx32 : x3 = 2 := by
          by_cases h30 : x3 = 0
          · subst h30
            have : (x0 = 1 ∧ x1 = 0 ∧ x2 = 0) ∨ (x0 = 0 ∧ x1 = 1 ∧ x2 = 0) ∨ (x0 = 0 ∧ x1 = 0 ∧ x2 = 1) := by omega
            rcases this with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> exact False.elim (hrg (by simp))
          · by_cases h35 : x3 = 5
            · subst h35
              have : x0 = 2 ∧ x1 = 2 ∧ x2 = 2 := by omega
              rcases this with ⟨rfl, rfl, rfl⟩; exact False.elim (hrg (by simp))
            · omega
        subst hx32
        have : x0 = 1 ∧ x1 = 1 ∧ x2 = 1 := by omega
        rcases this with ⟨rfl, rfl, rfl⟩; simp [uEx]
    -- Every ray of τ is in {r0Ex, r1Ex, r2Ex, r3Ex, uEx}
    have hcrw := inCone_cramer_nonneg hwτ
    cases τ with | mk a b c d =>
    have ha := hcrep_mem a hr0
    have hb := hcrep_mem b hr1
    have hc' := hcrep_mem c hr2
    have hd := hcrep_mem d hr3
    -- Case-split on which of the 5 points are a, b, c, d:
    -- Since IsSmooth ⟨a, b, c, d⟩, they must be 4 distinct elements of {r0, r1, r2, r3, u},
    -- and {r0,r1,r2,r3} has |det|=5, {r0,r1,r2,u} has |det|=2,
    -- while for the other 3 cones, cramer_k w * coneDet < 0!
    by_cases d01 : a = b
    · subst d01; rcases hτ_sm with h | h <;> unfold coneDet at h <;> rw [det4_self_01] at h <;> omega
    by_cases d02 : a = c
    · subst d02; rcases hτ_sm with h | h <;> unfold coneDet at h <;> rw [det4_self_02] at h <;> omega
    by_cases d03 : a = d
    · subst d03; rcases hτ_sm with h | h <;> unfold coneDet at h <;> rw [det4_self_03] at h <;> omega
    by_cases d12 : b = c
    · subst d12; rcases hτ_sm with h | h <;> unfold coneDet at h <;> rw [det4_self_12] at h <;> omega
    by_cases d13 : b = d
    · subst d13; rcases hτ_sm with h | h <;> unfold coneDet at h <;> rw [det4_self_13] at h <;> omega
    by_cases d23 : c = d
    · subst d23; rcases hτ_sm with h | h <;> unfold coneDet at h <;> rw [det4_self_23] at h <;> omega
    -- Now use the fact that if r3Ex is NOT among {a, b, c, d}, then |det| = 2;
    -- if uEx is NOT among {a, b, c, d}, then |det| = 5;
    -- if r3Ex IS among {a, b, c, d} (say d = r3Ex, or a/b/c = r3Ex), then its Cramer coord for w = ⟨1,1,1,1⟩ has opposite sign to det!
    have hcontra_r3 : ∀ x y z : Vec4,
        (x = r0Ex ∨ x = r1Ex ∨ x = r2Ex ∨ x = uEx) →
        (y = r0Ex ∨ y = r1Ex ∨ y = r2Ex ∨ y = uEx) →
        (z = r0Ex ∨ z = r1Ex ∨ z = r2Ex ∨ z = uEx) →
        (det4 x y z r3Ex = 1 ∨ det4 x y z r3Ex = -1) →
        det4 x y z w * det4 x y z r3Ex ≥ 0 → False := by
      intro x y z hx hy hz hsm hnn
      by_cases e01 : x = y
      · subst e01; rw [det4_self_01] at hsm; rcases hsm with h | h <;> omega
      by_cases e02 : x = z
      · subst e02; rw [det4_self_02] at hsm; rcases hsm with h | h <;> omega
      by_cases e12 : y = z
      · subst e12; rw [det4_self_12] at hsm; rcases hsm with h | h <;> omega
      rcases hx with rfl | rfl | rfl | rfl <;>
      rcases hy with rfl | rfl | rfl | rfl <;>
      rcases hz with rfl | rfl | rfl | rfl <;>
      first | exact absurd rfl e01 | exact absurd rfl e02 | exact absurd rfl e12 |
        (revert hsm hnn; decide)
    have hcontra_no_r3 : ∀ x y z t : Vec4,
        (x = r0Ex ∨ x = r1Ex ∨ x = r2Ex ∨ x = uEx) →
        (y = r0Ex ∨ y = r1Ex ∨ y = r2Ex ∨ y = uEx) →
        (z = r0Ex ∨ z = r1Ex ∨ z = r2Ex ∨ z = uEx) →
        (t = r0Ex ∨ t = r1Ex ∨ t = r2Ex ∨ t = uEx) →
        ¬ (det4 x y z t = 1 ∨ det4 x y z t = -1) := by
      intro x y z t hx hy hz ht hsm
      have hdet := det4_perm_abs hx hy hz ht
      have h2 : det4 r0Ex r1Ex r2Ex uEx = 2 := by decide
      rw [h2] at hdet
      rcases hdet with h | h | h <;> rcases hsm with h' | h' <;> omega
    have hne_r3 : ∀ v : Vec4, (v = r0Ex ∨ v = r1Ex ∨ v = r2Ex ∨ v = r3Ex ∨ v = uEx) →
        v ≠ r3Ex → v = r0Ex ∨ v = r1Ex ∨ v = r2Ex ∨ v = uEx := fun v hv hne => by
      rcases hv with rfl | rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact absurd rfl hne
      · exact Or.inr (Or.inr (Or.inr rfl))
    by_cases har : a = r3Ex
    · subst har
      have hsm' : det4 d b c r3Ex = 1 ∨ det4 d b c r3Ex = -1 := by
        have h03 : det4 d b c r3Ex = -det4 r3Ex b c d := by
          rw [det4_swap_01, det4_swap_12, det4_swap_23, det4_swap_12, det4_swap_01]; omega
        rcases hτ_sm with h | h <;> dsimp [coneDet] at h
        · right; omega
        · left; omega
      have hnn' : det4 d b c w * det4 d b c r3Ex ≥ 0 := by
        have h0 := hcrw.1; dsimp [cramer0, coneDet] at h0
        have h1 : det4 d b c w = -det4 w b c d := by
          rw [det4_swap_01, det4_swap_12, det4_swap_23, det4_swap_12, det4_swap_01]; omega
        have h2 : det4 d b c r3Ex = -det4 r3Ex b c d := by
          rw [det4_swap_01, det4_swap_12, det4_swap_23, det4_swap_12, det4_swap_01]; omega
        rw [h1, h2]; grind
      exact hcontra_r3 d b c (hne_r3 d hd (Ne.symm d03)) (hne_r3 b hb (Ne.symm d01)) (hne_r3 c hc' (Ne.symm d02)) hsm' hnn'
    · by_cases hbr : b = r3Ex
      · subst hbr
        have hsm' : det4 a d c r3Ex = 1 ∨ det4 a d c r3Ex = -1 := by
          have h13 : det4 a d c r3Ex = -det4 a r3Ex c d := by
            rw [det4_swap_12, det4_swap_23, det4_swap_12]; omega
          rcases hτ_sm with h | h <;> dsimp [coneDet] at h
          · right; omega
          · left; omega
        have hnn' : det4 a d c w * det4 a d c r3Ex ≥ 0 := by
          have h0 := hcrw.2.1; dsimp [cramer1, coneDet] at h0
          have h1 : det4 a d c w = -det4 a w c d := by rw [det4_swap_12, det4_swap_23, det4_swap_12]; omega
          have h2 : det4 a d c r3Ex = -det4 a r3Ex c d := by rw [det4_swap_12, det4_swap_23, det4_swap_12]; omega
          rw [h1, h2]; grind
        exact hcontra_r3 a d c (hne_r3 a ha har) (hne_r3 d hd (Ne.symm d13)) (hne_r3 c hc' (Ne.symm d12)) hsm' hnn'
      · by_cases hcr : c = r3Ex
        · subst hcr
          have hsm' : det4 a b d r3Ex = 1 ∨ det4 a b d r3Ex = -1 := by
            rw [det4_swap_23]; rcases hτ_sm with h | h <;> dsimp [coneDet] at h
            · right; omega
            · left; omega
          have hnn' : det4 a b d w * det4 a b d r3Ex ≥ 0 := by
            have h0 := hcrw.2.2.1; dsimp [cramer2, coneDet] at h0
            rw [det4_swap_23 a b w d, det4_swap_23 a b r3Ex d]; grind
          exact hcontra_r3 a b d (hne_r3 a ha har) (hne_r3 b hb hbr) (hne_r3 d hd (Ne.symm d23)) hsm' hnn'
        · by_cases hdr : d = r3Ex
          · subst hdr
            exact hcontra_r3 a b c (hne_r3 a ha har) (hne_r3 b hb hbr) (hne_r3 c hc' hcr) hτ_sm hcrw.2.2.2
          · exact hcontra_no_r3 a b c d (hne_r3 a ha har) (hne_r3 b hb hbr) (hne_r3 c hc' hcr) (hne_r3 d hd hdr) hτ_sm
  · -- IsSmooth tau0Ex
    exact Or.inl (by decide)
  · -- IsSmooth tau1Ex
    exact Or.inl (by decide)
  · -- IsSmooth tau2Ex
    exact Or.inl (by decide)
  · -- IsQFactorial sigma'Ex
    exact ⟨by decide, prim_unit0, prim_unit1, prim_unit2, prim_uEx⟩
  · -- IsIsolatedSingularity sigma'Ex
    refine ⟨by unfold IsSmooth; decide,
      ⟨⟨1, 0, 0, 1⟩, by decide⟩,
      ⟨⟨0, 1, 0, 1⟩, by decide⟩,
      ⟨⟨0, 0, 1, 1⟩, by decide⟩,
      ⟨⟨0, 0, 0, 1⟩, by decide⟩⟩
  · -- IsTerminal sigma'Ex
    refine ⟨by decide, ?_⟩
    intro w hw hwne hwnrg
    have hc := inCone_cramer_nonneg hw
    have ⟨hdet, h0, h1, h2, h3, hreid⟩ := sigma'Ex_cramer w
    rw [hdet] at hc ⊢
    rw [h0, h1, h2, h3] at hc
    rw [hreid]
    by_cases hle : w.x0 + w.x1 + w.x2 - w.x3 ≤ 1
    · exfalso
      cases w with | mk x0 x1 x2 x3 =>
      dsimp only at hc hle
      unfold IsRayGenerator sigma'Ex r0Ex r1Ex r2Ex uEx at hwnrg
      by_cases hsum0 : x0 + x1 + x2 - x3 ≤ 0
      · have : x0 = 0 ∧ x1 = 0 ∧ x2 = 0 ∧ x3 = 0 := by omega
        rcases this with ⟨rfl, rfl, rfl, rfl⟩; exact hwne rfl
      · have hsum1 : x0 + x1 + x2 - x3 = 1 := by omega
        by_cases h30 : x3 = 0
        · subst h30
          have : (x0 = 1 ∧ x1 = 0 ∧ x2 = 0) ∨ (x0 = 0 ∧ x1 = 1 ∧ x2 = 0) ∨ (x0 = 0 ∧ x1 = 0 ∧ x2 = 1) := by omega
          rcases this with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> exact hwnrg (by simp)
        · have hx32 : x3 = 2 := by omega
          subst hx32
          have : x0 = 1 ∧ x1 = 1 ∧ x2 = 1 := by omega
          rcases this with ⟨rfl, rfl, rfl⟩; exact hwnrg (by simp)
    · omega
  · -- Covering: InCone sigmaEx w → InCone tau0Ex w ∨ InCone tau1Ex w ∨ InCone tau2Ex w ∨ InCone sigma'Ex w
    intro w hw
    have hc := inCone_cramer_nonneg hw
    have ⟨hdet, h0, h1, h2, h3, _⟩ := sigmaEx_cramer w
    rw [hdet] at hc
    rw [h0, h1, h2, h3] at hc
    let c0 := 5 * w.x0 - 2 * w.x3
    let c1 := 5 * w.x1 - 2 * w.x3
    let c2 := 5 * w.x2 - 2 * w.x3
    let c3 := w.x3
    have hc0 : c0 ≥ 0 := by omega
    have hc1 : c1 ≥ 0 := by omega
    have hc2 : c2 ≥ 0 := by omega
    have hc3 : c3 ≥ 0 := by omega
    by_cases m0 : 2 * c0 ≤ 2 * c1 ∧ 2 * c0 ≤ 2 * c2 ∧ 2 * c0 ≤ c3
    · left
      refine ⟨5, 5 * c0, c1 - c0, c2 - c0, c3 - 2 * c0, by omega, by omega, by omega, by omega, by omega, ?_⟩
      cases w; unfold vecSmul vecAdd tau0Ex uEx r1Ex r2Ex r3Ex; congr 1 <;> dsimp [c0, c1, c2, c3] <;> omega
    · by_cases m1 : 2 * c1 ≤ 2 * c0 ∧ 2 * c1 ≤ 2 * c2 ∧ 2 * c1 ≤ c3
      · right; left
        refine ⟨5, c0 - c1, 5 * c1, c2 - c1, c3 - 2 * c1, by omega, by omega, by omega, by omega, by omega, ?_⟩
        cases w; unfold vecSmul vecAdd tau1Ex r0Ex uEx r2Ex r3Ex; congr 1 <;> dsimp [c0, c1, c2, c3] <;> omega
      · by_cases m2 : 2 * c2 ≤ 2 * c0 ∧ 2 * c2 ≤ 2 * c1 ∧ 2 * c2 ≤ c3
        · right; right; left
          refine ⟨5, c0 - c2, c1 - c2, 5 * c2, c3 - 2 * c2, by omega, by omega, by omega, by omega, by omega, ?_⟩
          cases w; unfold vecSmul vecAdd tau2Ex r0Ex r1Ex uEx r3Ex; congr 1 <;> dsimp [c0, c1, c2, c3] <;> omega
        · right; right; right
          refine ⟨10, 2 * c0 - c3, 2 * c1 - c3, 2 * c2 - c3, 5 * c3, by omega, by omega, by omega, by omega, by omega, ?_⟩
          cases w; unfold vecSmul vecAdd sigma'Ex r0Ex r1Ex r2Ex uEx; congr 1 <;> dsimp [c0, c1, c2, c3] <;> omega

end OMA_mo_254310

theorem OMA.solution : type_of% @OMA.S_mo_254310.main :=
  ⟨OMA_mo_254310.part1, OMA_mo_254310.part2⟩
