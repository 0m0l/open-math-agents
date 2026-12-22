import OMAStatements.S_mo_449692

namespace OMA.S_mo_449692

-- ============================================================================
-- Section 0: AddCommGroup cancellation helpers (no `abel` tactic needed)
-- ============================================================================

section AbelianHelpers

private lemma ag_sub_add_cancel {M : Type} [AddCommGroup M] (a b : M) :
    b - (a + b) + a = 0 := by
  simp only [sub_eq_add_neg, neg_add]
  have h : b + (-a + -b) + a = (b + -b) + (-a + a) := by ac_rfl
  rw [h, add_neg_cancel, neg_add_cancel, add_zero]

private lemma ag_eq_add_of_sub_add_eq_zero {M : Type} [AddCommGroup M] {a b c : M}
    (h : b - c + a = 0) : c = a + b := by
  have h1 := congrArg (· + c) h
  simp only [sub_eq_add_neg, zero_add] at h1
  have h2 : b + -c + a + c = (a + b) + (-c + c) := by ac_rfl
  rw [h2, neg_add_cancel, add_zero] at h1
  exact h1.symm

private lemma ag_cech2_c22_cancel {M : Type} [AddCommGroup M] (x y z : M) :
    (y - -x - z) - y + z - x = 0 := by
  simp only [sub_eq_add_neg, neg_neg]
  have h : y + x + -z + -y + z + -x = (y + -y) + (x + -x) + (-z + z) := by ac_rfl
  rw [h, add_neg_cancel, add_neg_cancel, neg_add_cancel, add_zero, add_zero]

private lemma ag_c13_expand {M : Type} [AddCommGroup M] (y3 x3 x2y xy2 : M) :
    (((y3 - xy2) - (xy2 - x2y)) - ((xy2 - x2y) - (x2y - x3))) - y3 + x3 =
    (x2y - xy2) + (x2y - xy2) + (x2y - xy2) := by
  simp only [sub_eq_add_neg, neg_add, neg_neg]
  have h : y3 + -xy2 + (-xy2 + x2y) + (-xy2 + x2y + (x2y + -x3)) + -y3 + x3 =
      (y3 + -y3) + (-x3 + x3) + (x2y + -xy2 + (x2y + -xy2) + (x2y + -xy2)) := by
    ac_rfl
  rw [h, add_neg_cancel, neg_add_cancel, add_zero, zero_add]

private lemma ag_x4_cancel {M : Type} [AddCommGroup M] (a : M) :
    a + -a + a = a := by
  rw [add_neg_cancel, zero_add]

private lemma ag_cup_cancel {M : Type} [Ring M] (a b d : M) :
    b * d - (a * d + b * d) + (a * b + a * d) - a * b = 0 := by
  simp only [sub_eq_add_neg, neg_add]
  have h : b * d + (-(a * d) + -(b * d)) + (a * b + a * d) + -(a * b) =
      (b * d + -(b * d)) + (-(a * d) + a * d) + (a * b + -(a * b)) := by ac_rfl
  rw [h, add_neg_cancel, neg_add_cancel, add_neg_cancel, add_zero, add_zero]

private lemma ag_diff_cech2 {M : Type} [AddCommGroup M]
    (a1 a2 a3 a4 b1 b2 b3 b4 : M) :
    (a1 - b1) - (a2 - b2) + (a3 - b3) - (a4 - b4) =
    (a1 - a2 + a3 - a4) - (b1 - b2 + b3 - b4) := by
  simp only [sub_eq_add_neg, neg_add, neg_neg, add_assoc, add_left_comm, add_comm]

private lemma ag_neg_cech1 {M : Type} [AddCommGroup M] (a b c : M) :
    -(a - b + c) = -a - -b + -c := by
  simp only [sub_eq_add_neg, neg_add, neg_neg]

private lemma ag_cech2_cech1 {M : Type} [AddCommGroup M] (f_bc f_ac f_ab f_cd f_bd f_ad : M) :
    (f_cd - f_bd + f_bc) - (f_cd - f_ad + f_ac) + (f_bd - f_ad + f_ab) - (f_bc - f_ac + f_ab) = 0 := by
  simp only [sub_eq_add_neg, neg_add, neg_neg]
  have h : f_cd + -f_bd + f_bc + (-f_cd + f_ad + -f_ac) + (f_bd + -f_ad + f_ab) + (-f_bc + f_ac + -f_ab) =
      (f_cd + -f_cd) + (-f_bd + f_bd) + (f_bc + -f_bc) + (f_ad + -f_ad) + (-f_ac + f_ac) + (f_ab + -f_ab) := by
    ac_rfl
  rw [h]
  simp only [add_neg_cancel, neg_add_cancel, add_zero]

private lemma ag_pair_cancel {M : Type} [AddCommGroup M] (a b : M) :
    (a + -a) + (b + -b) = 0 := by
  rw [add_neg_cancel, add_neg_cancel, add_zero]

end AbelianHelpers

-- ============================================================================
-- Section 1: Basic DGA, ScalarDGA, and GradedTrace helpers
-- ============================================================================

section BasicHelpers

private lemma altSign_zero {M : Type} [AddCommGroup M] (x : M) : altSign 0 x = x := rfl
private lemma altSign_one {M : Type} [AddCommGroup M] (x : M) : altSign 1 x = -x := rfl
private lemma altSign_two {M : Type} [AddCommGroup M] (x : M) : altSign 2 x = x := rfl
private lemma altSign_three {M : Type} [AddCommGroup M] (x : M) : altSign 3 x = -x := rfl

private lemma dga_d_zero (A : DiffGradedAlg) :
    letI := A.instRing
    A.d 0 = 0 := by
  let _ := A.instRing
  have h := A.d_add 0 0
  rw [add_zero] at h
  have h2 : A.d 0 + A.d 0 = A.d 0 + 0 := by rw [add_zero]; exact h.symm
  exact add_left_cancel h2

private lemma dga_d_neg (A : DiffGradedAlg) (x : A.Carrier) :
    letI := A.instRing
    A.d (-x) = -A.d x := by
  let _ := A.instRing
  have h := A.d_add x (-x)
  rw [add_neg_cancel, dga_d_zero A] at h
  exact eq_neg_of_add_eq_zero_right h.symm

private lemma dga_d_one (A : DiffGradedAlg) :
    letI := A.instRing
    A.d 1 = 0 := by
  let _ := A.instRing
  have h := A.d_mul (p := 0) (x := 1) (y := 1) A.homog_one
  rw [mul_one, mul_one, one_mul, altSign_zero] at h
  have h2 : A.d 1 + A.d 1 = A.d 1 + 0 := by rw [add_zero]; exact h.symm
  exact add_left_cancel h2

private lemma sdga_d_zero (Ω : ScalarDGA) :
    letI := Ω.instRing
    Ω.d 0 = 0 := by
  let _ := Ω.instRing
  have h := Ω.d_add 0 0
  rw [add_zero] at h
  have h2 : Ω.d 0 + Ω.d 0 = Ω.d 0 + 0 := by rw [add_zero]; exact h.symm
  exact add_left_cancel h2

private lemma sdga_d_neg (Ω : ScalarDGA) (x : Ω.Carrier) :
    letI := Ω.instRing
    Ω.d (-x) = -Ω.d x := by
  let _ := Ω.instRing
  have h := Ω.d_add x (-x)
  rw [add_neg_cancel, sdga_d_zero Ω] at h
  exact eq_neg_of_add_eq_zero_right h.symm

private lemma sdga_d_sub (Ω : ScalarDGA) (x y : Ω.Carrier) :
    letI := Ω.instRing
    Ω.d (x - y) = Ω.d x - Ω.d y := by
  let _ := Ω.instRing
  rw [sub_eq_add_neg, Ω.d_add, sdga_d_neg Ω, sub_eq_add_neg]

private lemma sdga_smul_zero (Ω : ScalarDGA) (r : Ω.R) :
    letI := Ω.instRing
    Ω.smul r 0 = 0 := by
  let _ := Ω.instRing
  have h := Ω.smul_add r 0 0
  rw [add_zero] at h
  have h2 : Ω.smul r 0 + Ω.smul r 0 = Ω.smul r 0 + 0 := by rw [add_zero]; exact h.symm
  exact add_left_cancel h2

private lemma sdga_smul_neg (Ω : ScalarDGA) (r : Ω.R) (x : Ω.Carrier) :
    letI := Ω.instRing
    Ω.smul r (-x) = -Ω.smul r x := by
  let _ := Ω.instRing
  have h := Ω.smul_add r x (-x)
  rw [add_neg_cancel, sdga_smul_zero Ω] at h
  exact eq_neg_of_add_eq_zero_right h.symm

private lemma sdga_smul_sub (Ω : ScalarDGA) (r : Ω.R) (x y : Ω.Carrier) :
    letI := Ω.instRing
    Ω.smul r (x - y) = Ω.smul r x - Ω.smul r y := by
  let _ := Ω.instRing
  rw [sub_eq_add_neg, Ω.smul_add, sdga_smul_neg Ω, sub_eq_add_neg]

private lemma sdga_eq_zero_of_eq_neg (Ω : ScalarDGA) (x : Ω.Carrier)
    (h : letI := Ω.instRing; x = -x) :
    letI := Ω.instRing
    x = 0 := by
  let _ := Ω.instCommRing
  let _ := Ω.instRing
  have h2 : x + x = 0 := by
    calc x + x = x + (-x) := by rw [← h]
      _ = 0 := add_neg_cancel x
  have h3 : Ω.smul ((1 : Ω.R) + 1) x = 0 := by
    rw [Ω.add_smul, Ω.one_smul, h2]
  calc x = Ω.smul 1 x := (Ω.one_smul x).symm
    _ = Ω.smul (((1 : Ω.R) + 1) * Ω.inv2) x := by rw [Ω.two_mul_inv2]
    _ = Ω.smul (Ω.inv2 * ((1 : Ω.R) + 1)) x := by rw [mul_comm]
    _ = Ω.smul Ω.inv2 (Ω.smul ((1 : Ω.R) + 1) x) := Ω.mul_smul _ _ _
    _ = Ω.smul Ω.inv2 0 := by rw [h3]
    _ = 0 := sdga_smul_zero Ω _

private lemma sdga_smul_inv3_three (Ω : ScalarDGA) (x : Ω.Carrier) :
    letI := Ω.instRing
    Ω.smul Ω.inv3 (x + x + x) = x := by
  let _ := Ω.instCommRing
  let _ := Ω.instRing
  have h3 : x + x + x = Ω.smul (((1 : Ω.R) + 1) + 1) x := by
    rw [Ω.add_smul, Ω.add_smul, Ω.one_smul]
  rw [h3, ← Ω.mul_smul, mul_comm Ω.inv3, Ω.three_mul_inv3, Ω.one_smul]

private lemma trace_zero {A : DiffGradedAlg} {Ω : ScalarDGA} (T : GradedTrace A Ω) :
    letI := A.instRing
    letI := Ω.instRing
    T.tr 0 = 0 := by
  let _ := A.instRing
  let _ := Ω.instRing
  have h := T.tr_add 0 0
  rw [add_zero] at h
  have h2 : T.tr 0 + T.tr 0 = T.tr 0 + 0 := by rw [add_zero]; exact h.symm
  exact add_left_cancel h2

private lemma trace_neg {A : DiffGradedAlg} {Ω : ScalarDGA} (T : GradedTrace A Ω) (x : A.Carrier) :
    letI := A.instRing
    letI := Ω.instRing
    T.tr (-x) = -T.tr x := by
  let _ := A.instRing
  let _ := Ω.instRing
  have h := T.tr_add x (-x)
  rw [add_neg_cancel, trace_zero T] at h
  exact eq_neg_of_add_eq_zero_right h.symm

private lemma trace_sub {A : DiffGradedAlg} {Ω : ScalarDGA} (T : GradedTrace A Ω) (x y : A.Carrier) :
    letI := A.instRing
    letI := Ω.instRing
    T.tr (x - y) = T.tr x - T.tr y := by
  let _ := A.instRing
  let _ := Ω.instRing
  rw [sub_eq_add_neg, T.tr_add, trace_neg T, sub_eq_add_neg]

private lemma trace_homog_sq_zero {A : DiffGradedAlg} {Ω : ScalarDGA} (T : GradedTrace A Ω)
    {x : A.Carrier} (hx : A.IsHomog 1 x) :
    letI := A.instRing
    letI := Ω.instRing
    T.tr (x * x) = 0 := by
  let _ := A.instRing
  let _ := Ω.instRing
  apply sdga_eq_zero_of_eq_neg Ω
  exact T.tr_cyclic hx hx

private lemma trace_homog_four_zero {A : DiffGradedAlg} {Ω : ScalarDGA} (T : GradedTrace A Ω)
    {x : A.Carrier} (hx : A.IsHomog 1 x) :
    letI := A.instRing
    letI := Ω.instRing
    T.tr (x * x * x * x) = 0 := by
  let _ := A.instRing
  let _ := Ω.instRing
  apply sdga_eq_zero_of_eq_neg Ω
  have hx3 : A.IsHomog 3 (x * x * x) := A.homog_mul (A.homog_mul hx hx) hx
  have h := T.tr_cyclic hx3 hx
  simpa [altSign_three, mul_assoc] using h

private lemma trace_conj {Idx : Type} {A : DiffGradedAlg} {Ω : ScalarDGA}
    (T : GradedTrace A Ω) (G : TransitionCocycle Idx A) (α β : Idx)
    {k : Nat} {x : A.Carrier} (hx : A.IsHomog k x) :
    letI := A.instRing
    T.tr (G.g α β * x * G.g β α) = T.tr x := by
  let _ := A.instRing
  let _ := Ω.instRing
  have h1 : A.IsHomog k (G.g α β * x) := by
    simpa using A.homog_mul (G.g_homog α β) hx
  have hcyc := T.tr_cyclic h1 (G.g_homog β α)
  have h0 : k * 0 = 0 := Nat.mul_zero k
  rw [h0, altSign_zero] at hcyc
  rw [hcyc, ← mul_assoc, G.g_cocycle β α β, G.g_diag β, one_mul]

end BasicHelpers

-- ============================================================================
-- Section 2: Part 1 — Maurer–Cartan equations, cocycle law, and trace equality
-- ============================================================================

section Part1

private lemma theta_homog {Idx : Type} {A : DiffGradedAlg} (G : TransitionCocycle Idx A) (α β : Idx) :
    A.IsHomog 1 (theta G α β) := by
  simpa [theta] using A.homog_mul (A.d_homog (G.g_homog α β)) (G.g_homog β α)

private lemma d_g_inv {Idx : Type} {A : DiffGradedAlg} (G : TransitionCocycle Idx A) (α β : Idx) :
    letI := A.instRing
    A.d (G.g β α) = -(G.g β α * theta G α β) := by
  let _ := A.instRing
  have h0 : A.d (G.g α β * G.g β α) = 0 := by
    rw [G.g_cocycle, G.g_diag, dga_d_one A]
  rw [A.d_mul (G.g_homog α β), altSign_zero] at h0
  have h1 : G.g α β * A.d (G.g β α) = -theta G α β :=
    eq_neg_of_add_eq_zero_right h0
  calc A.d (G.g β α) = 1 * A.d (G.g β α) := (one_mul _).symm
    _ = (G.g β α * G.g α β) * A.d (G.g β α) := by rw [G.g_cocycle, G.g_diag]
    _ = G.g β α * (G.g α β * A.d (G.g β α)) := mul_assoc _ _ _
    _ = G.g β α * (-theta G α β) := by rw [h1]
    _ = -(G.g β α * theta G α β) := mul_neg _ _

private lemma part1_d_theta {Idx : Type} {A : DiffGradedAlg} (G : TransitionCocycle Idx A) (α β : Idx) :
    letI := A.instRing
    A.d (theta G α β) = theta G α β * theta G α β := by
  let _ := A.instRing
  unfold theta
  rw [A.d_mul (A.d_homog (G.g_homog α β)), A.d_d, zero_mul, zero_add, altSign_one]
  rw [d_g_inv G α β, mul_neg, neg_neg, ← mul_assoc]
  rfl

private lemma part1_d_omega {Idx : Type} {A : DiffGradedAlg} (G : TransitionCocycle Idx A) (α β : Idx) :
    letI := A.instRing
    A.d (omega G α β) = -(omega G α β * omega G α β) := by
  let _ := A.instRing
  unfold omega
  rw [A.d_mul (G.g_homog β α), A.d_d, mul_zero, altSign_zero, add_zero]
  rw [d_g_inv G α β, neg_mul]
  unfold theta
  simp only [mul_assoc]

private lemma part1_cocycle {Idx : Type} {A : DiffGradedAlg} (G : TransitionCocycle Idx A) (α β γ : Idx) :
    letI := A.instRing
    theta G α γ = theta G α β + G.g α β * theta G β γ * G.g β α := by
  let _ := A.instRing
  unfold theta
  have hg : G.g α γ = G.g α β * G.g β γ := (G.g_cocycle α β γ).symm
  have hgi : G.g γ α = G.g γ β * G.g β α := (G.g_cocycle γ β α).symm
  rw [hg, hgi, A.d_mul (G.g_homog α β), altSign_zero, add_mul]
  have h1 : A.d (G.g α β) * G.g β γ * (G.g γ β * G.g β α) = A.d (G.g α β) * G.g β α := by
    rw [mul_assoc, ← mul_assoc (G.g β γ), G.g_cocycle β γ β, G.g_diag β, one_mul]
  have h2 : G.g α β * A.d (G.g β γ) * (G.g γ β * G.g β α) =
      G.g α β * (A.d (G.g β γ) * G.g γ β) * G.g β α := by
    simp only [mul_assoc]
  rw [h1, h2]

private lemma part1_tr_omega {Idx : Type} {A : DiffGradedAlg} {Ω : ScalarDGA}
    (T : GradedTrace A Ω) (G : TransitionCocycle Idx A) (α β : Idx) :
    T.tr (omega G α β) = T.tr (theta G α β) := by
  unfold omega theta
  have h := T.tr_cyclic (G.g_homog β α) (A.d_homog (G.g_homog α β))
  simpa [altSign_zero] using h

end Part1

-- ============================================================================
-- Section 3: Part 2 — First Chern class c₁
-- ============================================================================

section Part2

private lemma part2_cech_c11 {Idx : Type} {A : DiffGradedAlg} {Ω : ScalarDGA}
    (T : GradedTrace A Ω) (G : TransitionCocycle Idx A) (α β γ : Idx) :
    letI := Ω.instRing
    cech1 Ω (c11 T G) α β γ = 0 := by
  let _ := A.instRing
  let _ := Ω.instRing
  unfold cech1 c11
  rw [part1_cocycle G α β γ, T.tr_add, trace_conj T G α β (theta_homog G β γ)]
  exact ag_sub_add_cancel _ _

private lemma part2_d_c11 {Idx : Type} {A : DiffGradedAlg} {Ω : ScalarDGA}
    (T : GradedTrace A Ω) (G : TransitionCocycle Idx A) (α β : Idx) :
    letI := Ω.instRing
    Ω.d (c11 T G α β) = 0 := by
  let _ := A.instRing
  let _ := Ω.instRing
  unfold c11
  rw [← T.tr_d, part1_d_theta G α β]
  exact trace_homog_sq_zero T (theta_homog G α β)

end Part2

-- ============================================================================
-- Section 4: Part 3 — Second Chern character ch₂
-- ============================================================================

section Part3

private lemma part3_c22_eq_tr_theta {Idx : Type} {A : DiffGradedAlg} {Ω : ScalarDGA}
    (T : GradedTrace A Ω) (G : TransitionCocycle Idx A) (α β γ : Idx) :
    letI := A.instRing
    c22 T G α β γ = T.tr (theta G α β * theta G α γ) := by
  let _ := A.instRing
  let _ := Ω.instRing
  unfold c22
  rw [mul_sub, trace_sub T, trace_homog_sq_zero T (theta_homog G α β), sub_zero]

private lemma part3_c22_eq_tr_omega {Idx : Type} {A : DiffGradedAlg} {Ω : ScalarDGA}
    (T : GradedTrace A Ω) (G : TransitionCocycle Idx A) (α β γ : Idx) :
    letI := A.instRing
    c22 T G α β γ = T.tr (omega G α β * theta G β γ) := by
  let _ := A.instRing
  let _ := Ω.instRing
  unfold c22
  have hdiff : theta G α γ - theta G α β = G.g α β * theta G β γ * G.g β α := by
    rw [part1_cocycle G α β γ, add_sub_cancel_left]
  rw [hdiff]
  have hhom : A.IsHomog 2 (theta G α β * (G.g α β * theta G β γ)) := by
    simpa using A.homog_mul (theta_homog G α β) (A.homog_mul (G.g_homog α β) (theta_homog G β γ))
  have hassoc : theta G α β * (G.g α β * theta G β γ * G.g β α) =
      (theta G α β * (G.g α β * theta G β γ)) * G.g β α := by
    simp only [mul_assoc]
  rw [hassoc]
  have hcyc := T.tr_cyclic hhom (G.g_homog β α)
  rw [show 2 * 0 = 0 from rfl, altSign_zero] at hcyc
  rw [hcyc]
  have hconj : G.g β α * (theta G α β * (G.g α β * theta G β γ)) = omega G α β * theta G β γ := by
    unfold theta omega
    calc G.g β α * (A.d (G.g α β) * G.g β α * (G.g α β * (A.d (G.g β γ) * G.g γ β)))
        = G.g β α * A.d (G.g α β) * ((G.g β α * G.g α β) * (A.d (G.g β γ) * G.g γ β)) := by
            simp only [mul_assoc]
      _ = G.g β α * A.d (G.g α β) * (A.d (G.g β γ) * G.g γ β) := by
            rw [G.g_cocycle β α β, G.g_diag β, one_mul]
  rw [hconj]

private lemma part3_cech_c22 {Idx : Type} {A : DiffGradedAlg} {Ω : ScalarDGA}
    (T : GradedTrace A Ω) (G : TransitionCocycle Idx A) (α β γ δ : Idx) :
    letI := Ω.instRing
    cech2 Ω (c22 T G) α β γ δ = 0 := by
  let _ := A.instRing
  let _ := Ω.instRing
  unfold cech2
  rw [part3_c22_eq_tr_theta T G β γ δ, part3_c22_eq_tr_theta T G α γ δ,
      part3_c22_eq_tr_theta T G α β δ, part3_c22_eq_tr_theta T G α β γ]
  have hbg : G.g α β * theta G β γ * G.g β α = theta G α γ - theta G α β := by
    rw [part1_cocycle G α β γ, add_sub_cancel_left]
  have hbd : G.g α β * theta G β δ * G.g β α = theta G α δ - theta G α β := by
    rw [part1_cocycle G α β δ, add_sub_cancel_left]
  have hprod : (theta G α γ - theta G α β) * (theta G α δ - theta G α β) =
      G.g α β * (theta G β γ * theta G β δ) * G.g β α := by
    rw [← hbg, ← hbd]
    calc G.g α β * theta G β γ * G.g β α * (G.g α β * theta G β δ * G.g β α)
        = G.g α β * theta G β γ * ((G.g β α * G.g α β) * theta G β δ) * G.g β α := by
            simp only [mul_assoc]
      _ = G.g α β * (theta G β γ * theta G β δ) * G.g β α := by
            rw [G.g_cocycle β α β, G.g_diag β, one_mul]; simp only [mul_assoc]
  have htr : T.tr (theta G β γ * theta G β δ) =
      T.tr ((theta G α γ - theta G α β) * (theta G α δ - theta G α β)) := by
    rw [hprod, trace_conj T G α β (A.homog_mul (theta_homog G β γ) (theta_homog G β δ))]
  rw [htr, sub_mul, mul_sub, mul_sub, trace_sub T, trace_sub T, trace_sub T,
      trace_homog_sq_zero T (theta_homog G α β), sub_zero]
  have hswap : T.tr (theta G α γ * theta G α β) = -T.tr (theta G α β * theta G α γ) := by
    have h := T.tr_cyclic (theta_homog G α γ) (theta_homog G α β)
    simpa [altSign_one] using h
  rw [hswap]
  exact ag_cech2_c22_cancel _ _ _

private lemma part3_d_c22 {Idx : Type} {A : DiffGradedAlg} {Ω : ScalarDGA}
    (T : GradedTrace A Ω) (G : TransitionCocycle Idx A) (α β γ : Idx) :
    letI := Ω.instRing
    Ω.d (c22 T G α β γ) = cech1 Ω (c13 T G) α β γ := by
  let _ := A.instRing
  let _ := Ω.instRing
  let x := theta G α β
  let y := theta G α γ
  have hx : A.IsHomog 1 x := theta_homog G α β
  have hy : A.IsHomog 1 y := theta_homog G α γ
  have hlhs : Ω.d (c22 T G α β γ) = T.tr (x * x * y) - T.tr (x * (y * y)) := by
    rw [part3_c22_eq_tr_theta T G α β γ, ← T.tr_d, A.d_mul hx, altSign_one,
        part1_d_theta G α β, part1_d_theta G α γ, T.tr_add, trace_neg T, sub_eq_add_neg]
  have hbg : G.g α β * theta G β γ * G.g β α = y - x := by
    dsimp only [x, y]
    rw [part1_cocycle G α β γ, add_sub_cancel_left]
  have hbg3 : (y - x) * (y - x) * (y - x) =
      G.g α β * (theta G β γ * theta G β γ * theta G β γ) * G.g β α := by
    rw [← hbg]
    calc G.g α β * theta G β γ * G.g β α * (G.g α β * theta G β γ * G.g β α) *
          (G.g α β * theta G β γ * G.g β α)
        = G.g α β * theta G β γ * ((G.g β α * G.g α β) * theta G β γ) *
          ((G.g β α * G.g α β) * theta G β γ) * G.g β α := by simp only [mul_assoc]
      _ = G.g α β * (theta G β γ * theta G β γ * theta G β γ) * G.g β α := by
            rw [G.g_cocycle β α β, G.g_diag β, one_mul]; simp only [mul_assoc]
  have htr_bg3 : T.tr (theta G β γ * theta G β γ * theta G β γ) =
      T.tr ((y - x) * (y - x) * (y - x)) := by
    rw [hbg3, trace_conj T G α β
      (A.homog_mul (A.homog_mul (theta_homog G β γ) (theta_homog G β γ)) (theta_homog G β γ))]
  have hcy1 : T.tr (y * y * x) = T.tr (x * (y * y)) := by
    have h := T.tr_cyclic (A.homog_mul hy hy) hx
    simpa [altSign_two] using h
  have hcy2 : T.tr (y * x * y) = T.tr (x * (y * y)) := by
    have h := T.tr_cyclic hy (A.homog_mul hx hy)
    simpa [altSign_two, mul_assoc] using h
  have hcx1 : T.tr (y * x * x) = T.tr (x * x * y) := by
    have h := T.tr_cyclic hy (A.homog_mul hx hx)
    simpa [altSign_two, mul_assoc] using h
  have hcx2 : T.tr (x * y * x) = T.tr (x * x * y) := by
    have h := T.tr_cyclic (A.homog_mul hx hy) hx
    simpa [altSign_two, mul_assoc] using h
  have hexp : (y - x) * (y - x) * (y - x) =
      ((y * y * y - y * y * x) - (y * x * y - y * x * x)) -
      ((x * y * y - x * y * x) - (x * x * y - x * x * x)) := by
    calc (y - x) * (y - x) * (y - x)
        = (y * (y - x) - x * (y - x)) * (y - x) := by rw [sub_mul]
      _ = ((y * y - y * x) - (x * y - x * x)) * (y - x) := by rw [mul_sub y, mul_sub x]
      _ = (y * y - y * x) * (y - x) - (x * y - x * x) * (y - x) := by rw [sub_mul]
      _ = (y * y * (y - x) - y * x * (y - x)) - (x * y * (y - x) - x * x * (y - x)) := by rw [sub_mul, sub_mul]
      _ = ((y * y * y - y * y * x) - (y * x * y - y * x * x)) -
          ((x * y * y - x * y * x) - (x * x * y - x * x * x)) := by rw [mul_sub, mul_sub, mul_sub, mul_sub]
  have htr_diff :
      T.tr ((y - x) * (y - x) * (y - x)) - T.tr (y * y * y) + T.tr (x * x * x) =
      (T.tr (x * x * y) - T.tr (x * (y * y))) +
      (T.tr (x * x * y) - T.tr (x * (y * y))) +
      (T.tr (x * x * y) - T.tr (x * (y * y))) := by
    rw [hexp]
    simp only [trace_sub T, mul_assoc]
    have hcy1' : T.tr (y * (y * x)) = T.tr (x * (y * y)) := by simpa [mul_assoc] using hcy1
    have hcy2' : T.tr (y * (x * y)) = T.tr (x * (y * y)) := by simpa [mul_assoc] using hcy2
    have hcx1' : T.tr (y * (x * x)) = T.tr (x * (x * y)) := by simpa [mul_assoc] using hcx1
    have hcx2' : T.tr (x * (y * x)) = T.tr (x * (x * y)) := by simpa [mul_assoc] using hcx2
    rw [hcy1', hcy2', hcx1', hcx2']
    exact ag_c13_expand _ _ _ _
  unfold cech1 c13
  rw [htr_bg3, ← sdga_smul_sub Ω, ← Ω.smul_add, htr_diff, sdga_smul_inv3_three Ω, hlhs]

private lemma part3_d_c13 {Idx : Type} {A : DiffGradedAlg} {Ω : ScalarDGA}
    (T : GradedTrace A Ω) (G : TransitionCocycle Idx A) (α β : Idx) :
    letI := Ω.instRing
    Ω.d (c13 T G α β) = 0 := by
  let _ := A.instRing
  let _ := Ω.instRing
  let x := theta G α β
  have hx : A.IsHomog 1 x := theta_homog G α β
  unfold c13
  rw [Ω.d_smul, ← T.tr_d]
  have hdx3 : A.d (x * x * x) = x * x * x * x := by
    rw [A.d_mul (A.homog_mul hx hx), altSign_two, A.d_mul hx, altSign_one,
        part1_d_theta G α β, add_mul, neg_mul]
    simp only [mul_assoc]
    exact ag_x4_cancel _
  rw [hdx3, trace_homog_four_zero T hx, sdga_smul_zero Ω]

end Part3

-- ============================================================================
-- Section 5: Part 4 — Second Chern class c₂
-- ============================================================================

section Part4

private lemma part4_proof {Idx : Type} {A : DiffGradedAlg} {Ω : ScalarDGA}
    (T : GradedTrace A Ω) (G : TransitionCocycle Idx A) :
    ∃ β : HodgeF2Cocycle4 Idx Ω,
      β.b22 = c2_22 T G ∧ β.b13 = c2_13 T G := by
  let _ := A.instRing
  let _ := Ω.instRing
  refine ⟨{
    b22 := c2_22 T G
    b13 := c2_13 T G
    b22_homog := fun α β γ => by
      unfold c2_22 c11 c22
      apply Ω.smul_homog
      rw [sub_eq_add_neg]
      apply Ω.homog_add
      · exact Ω.homog_mul (T.tr_homog (theta_homog G α β)) (T.tr_homog (theta_homog G β γ))
      · apply Ω.homog_neg
        apply T.tr_homog
        have hd : A.IsHomog 1 (theta G α γ - theta G α β) := by
          rw [sub_eq_add_neg]
          exact A.homog_add (theta_homog G α γ) (A.homog_neg (theta_homog G α β))
        exact A.homog_mul (theta_homog G α β) hd
    b13_homog := fun α β => by
      unfold c2_13 c13
      apply Ω.homog_neg
      apply Ω.smul_homog
      apply Ω.smul_homog
      exact T.tr_homog (A.homog_mul (A.homog_mul (theta_homog G α β) (theta_homog G α β)) (theta_homog G α β))
    cech_b22 := fun α β γ δ => by
      unfold cech2 c2_22
      rw [← sdga_smul_sub Ω, ← Ω.smul_add, ← sdga_smul_sub Ω]
      have hc22 : c22 T G β γ δ - c22 T G α γ δ + c22 T G α β δ - c22 T G α β γ = 0 :=
        part3_cech_c22 T G α β γ δ
      have hcup : c11 T G β γ * c11 T G γ δ - c11 T G α γ * c11 T G γ δ +
                  c11 T G α β * c11 T G β δ - c11 T G α β * c11 T G β γ = 0 := by
        have h1 : c11 T G α γ = c11 T G α β + c11 T G β γ :=
          ag_eq_add_of_sub_add_eq_zero (part2_cech_c11 T G α β γ)
        have h2 : c11 T G β δ = c11 T G β γ + c11 T G γ δ :=
          ag_eq_add_of_sub_add_eq_zero (part2_cech_c11 T G β γ δ)
        rw [h1, h2, add_mul, mul_add]
        exact ag_cup_cancel _ _ _
      rw [ag_diff_cech2, hcup, hc22, sub_zero, sdga_smul_zero Ω]
    d_b22_eq := fun α β γ => by
      unfold c2_22 cech1 c2_13
      rw [Ω.d_smul, sdga_d_sub Ω]
      have hdprod : Ω.d (c11 T G α β * c11 T G β γ) = 0 := by
        have hc11_h : Ω.IsHomog 1 (c11 T G α β) := T.tr_homog (theta_homog G α β)
        rw [Ω.d_mul hc11_h, part2_d_c11 T G α β, part2_d_c11 T G β γ,
            zero_mul, mul_zero, altSign_one, neg_zero, add_zero]
      rw [hdprod, zero_sub, part3_d_c22 T G α β γ]
      unfold cech1
      rw [sdga_smul_neg Ω, Ω.smul_add, sdga_smul_sub Ω]
      exact ag_neg_cech1 _ _ _
    d_b13_zero := fun α β => by
      unfold c2_13
      rw [sdga_d_neg Ω, Ω.d_smul, part3_d_c13 T G α β, sdga_smul_zero Ω, neg_zero]
  }, rfl, rfl⟩

end Part4

-- ============================================================================
-- Section 6: Čech differential identities (δ² = 0, d ∘ δ = δ ∘ d, linearity)
-- ============================================================================

section CechHelpers

private lemma cech1_d {Idx : Type} (Ω : ScalarDGA) (f : Idx → Idx → Ω.Carrier) (α β γ : Idx) :
    Ω.d (cech1 Ω f α β γ) = cech1 Ω (fun a b => Ω.d (f a b)) α β γ := by
  let _ := Ω.instRing
  unfold cech1
  rw [Ω.d_add, sdga_d_sub Ω]

private lemma cech2_d {Idx : Type} (Ω : ScalarDGA) (f : Idx → Idx → Idx → Ω.Carrier) (α β γ δ : Idx) :
    Ω.d (cech2 Ω f α β γ δ) = cech2 Ω (fun a b c => Ω.d (f a b c)) α β γ δ := by
  let _ := Ω.instRing
  unfold cech2
  rw [sdga_d_sub Ω, Ω.d_add, sdga_d_sub Ω]

private lemma cech3_d {Idx : Type} (Ω : ScalarDGA) (f : Idx → Idx → Idx → Idx → Ω.Carrier)
    (α β γ δ ε : Idx) :
    Ω.d (cech3 Ω f α β γ δ ε) = cech3 Ω (fun a b c d => Ω.d (f a b c d)) α β γ δ ε := by
  let _ := Ω.instRing
  unfold cech3
  rw [Ω.d_add, sdga_d_sub Ω, Ω.d_add, sdga_d_sub Ω]

private lemma cech2_cech1 {Idx : Type} (Ω : ScalarDGA) (f : Idx → Idx → Ω.Carrier) (α β γ δ : Idx) :
    letI := Ω.instRing
    cech2 Ω (cech1 Ω f) α β γ δ = 0 := by
  let _ := Ω.instRing
  unfold cech2 cech1
  exact ag_cech2_cech1 _ _ _ _ _ _

private lemma cech3_cech2 {Idx : Type} (Ω : ScalarDGA) (f : Idx → Idx → Idx → Ω.Carrier)
    (α β γ δ ε : Idx) :
    letI := Ω.instRing
    cech3 Ω (cech2 Ω f) α β γ δ ε = 0 := by
  let _ := Ω.instRing
  unfold cech3 cech2
  simp only [sub_eq_add_neg, neg_add, neg_neg]
  have h : f γ δ ε + -f β δ ε + f β γ ε + -f β γ δ +
      (-f γ δ ε + f α δ ε + -f α γ ε + f α γ δ) +
      (f β δ ε + -f α δ ε + f α β ε + -f α β δ) +
      (-f β γ ε + f α γ ε + -f α β ε + f α β γ) +
      (f β γ δ + -f α γ δ + f α β δ + -f α β γ) =
      (f γ δ ε + -f γ δ ε) + (-f β δ ε + f β δ ε) + (f β γ ε + -f β γ ε) +
      (-f β γ δ + f β γ δ) + (f α δ ε + -f α δ ε) + (-f α γ ε + f α γ ε) +
      (f α γ δ + -f α γ δ) + (f α β ε + -f α β ε) + (-f α β δ + f α β δ) +
      (f α β γ + -f α β γ) := by
    ac_rfl
  rw [h]
  simp only [add_neg_cancel, neg_add_cancel, add_zero]

private lemma cech4_cech3 {Idx : Type} (Ω : ScalarDGA) (f : Idx → Idx → Idx → Idx → Ω.Carrier)
    (α β γ δ ε ζ : Idx) :
    letI := Ω.instRing
    cech4 Ω (cech3 Ω f) α β γ δ ε ζ = 0 := by
  let _ := Ω.instRing
  unfold cech4 cech3
  simp only [sub_eq_add_neg, neg_add, neg_neg]
  have h : f γ δ ε ζ + -f β δ ε ζ + f β γ ε ζ + -f β γ δ ζ + f β γ δ ε +
      (-f γ δ ε ζ + f α δ ε ζ + -f α γ ε ζ + f α γ δ ζ + -f α γ δ ε) +
      (f β δ ε ζ + -f α δ ε ζ + f α β ε ζ + -f α β δ ζ + f α β δ ε) +
      (-f β γ ε ζ + f α γ ε ζ + -f α β ε ζ + f α β γ ζ + -f α β γ ε) +
      (f β γ δ ζ + -f α γ δ ζ + f α β δ ζ + -f α β γ ζ + f α β γ δ) +
      (-f β γ δ ε + f α γ δ ε + -f α β δ ε + f α β γ ε + -f α β γ δ) =
      (f γ δ ε ζ + -f γ δ ε ζ) + (-f β δ ε ζ + f β δ ε ζ) + (f β γ ε ζ + -f β γ ε ζ) +
      (-f β γ δ ζ + f β γ δ ζ) + (f β γ δ ε + -f β γ δ ε) + (f α δ ε ζ + -f α δ ε ζ) +
      (-f α γ ε ζ + f α γ ε ζ) + (f α γ δ ζ + -f α γ δ ζ) + (-f α γ δ ε + f α γ δ ε) +
      (f α β ε ζ + -f α β ε ζ) + (-f α β δ ζ + f α β δ ζ) + (f α β δ ε + -f α β δ ε) +
      (f α β γ ζ + -f α β γ ζ) + (-f α β γ ε + f α β γ ε) + (f α β γ δ + -f α β γ δ) := by
    ac_rfl
  rw [h]
  simp only [add_neg_cancel, neg_add_cancel, add_zero]

private lemma cech1_homog {Idx : Type} (Ω : ScalarDGA) {k : Nat} (f : Idx → Idx → Ω.Carrier)
    (hf : ∀ a b, Ω.IsHomog k (f a b)) (α β γ : Idx) :
    Ω.IsHomog k (cech1 Ω f α β γ) := by
  let _ := Ω.instRing
  unfold cech1
  rw [sub_eq_add_neg]
  exact Ω.homog_add (Ω.homog_add (hf β γ) (Ω.homog_neg (hf α γ))) (hf α β)

private lemma cech2_homog {Idx : Type} (Ω : ScalarDGA) {k : Nat} (f : Idx → Idx → Idx → Ω.Carrier)
    (hf : ∀ a b c, Ω.IsHomog k (f a b c)) (α β γ δ : Idx) :
    Ω.IsHomog k (cech2 Ω f α β γ δ) := by
  let _ := Ω.instRing
  unfold cech2
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact Ω.homog_add (Ω.homog_add (Ω.homog_add (hf β γ δ) (Ω.homog_neg (hf α γ δ))) (hf α β δ))
    (Ω.homog_neg (hf α β γ))

private lemma cech3_homog {Idx : Type} (Ω : ScalarDGA) {k : Nat} (f : Idx → Idx → Idx → Idx → Ω.Carrier)
    (hf : ∀ a b c d, Ω.IsHomog k (f a b c d)) (α β γ δ ε : Idx) :
    Ω.IsHomog k (cech3 Ω f α β γ δ ε) := by
  let _ := Ω.instRing
  unfold cech3
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact Ω.homog_add
    (Ω.homog_add (Ω.homog_add (Ω.homog_add (hf β γ δ ε) (Ω.homog_neg (hf α γ δ ε))) (hf α β δ ε))
      (Ω.homog_neg (hf α β γ ε)))
    (hf α β γ δ)

private lemma cech2_add {Idx : Type} (Ω : ScalarDGA) (f g : Idx → Idx → Idx → Ω.Carrier)
    (α β γ δ : Idx) :
    letI := Ω.instRing
    cech2 Ω (fun a b c => f a b c + g a b c) α β γ δ =
      cech2 Ω f α β γ δ + cech2 Ω g α β γ δ := by
  let _ := Ω.instRing
  unfold cech2
  simp only [sub_eq_add_neg, neg_add, add_assoc, add_left_comm, add_comm]

private lemma cech2_sub {Idx : Type} (Ω : ScalarDGA) (f g : Idx → Idx → Idx → Ω.Carrier)
    (α β γ δ : Idx) :
    letI := Ω.instRing
    cech2 Ω (fun a b c => f a b c - g a b c) α β γ δ =
      cech2 Ω f α β γ δ - cech2 Ω g α β γ δ := by
  let _ := Ω.instRing
  unfold cech2
  exact ag_diff_cech2 _ _ _ _ _ _ _ _

private lemma cech3_sub {Idx : Type} (Ω : ScalarDGA) (f g : Idx → Idx → Idx → Idx → Ω.Carrier)
    (α β γ δ ε : Idx) :
    letI := Ω.instRing
    cech3 Ω (fun a b c d => f a b c d - g a b c d) α β γ δ ε =
      cech3 Ω f α β γ δ ε - cech3 Ω g α β γ δ ε := by
  let _ := Ω.instRing
  unfold cech3
  have h4 := ag_diff_cech2 (f β γ δ ε) (f α γ δ ε) (f α β δ ε) (f α β γ ε)
                           (g β γ δ ε) (g α γ δ ε) (g α β δ ε) (g α β γ ε)
  rw [h4]
  simp only [sub_eq_add_neg, neg_add, neg_neg, add_assoc, add_left_comm, add_comm]

end CechHelpers

-- ============================================================================
-- Section 7: Parts 5, 6, 7 — Truncation, Descent, and Canonical Independence
-- ============================================================================

section Parts567

private lemma part5_proof (Idx : Type) (Ω : ScalarDGA) (C₁ C₂ : Deligne4Cocycle4 Idx Ω)
    (h : Deligne4Cohomologous4 C₁ C₂) :
    Deligne4Cohomologous2 (trunc42 C₁) (trunc42 C₂) := by
  rcases h with ⟨w30, η20, η11, _, hw, hdw, hη20, hη11, _, hz, ha30, ha21, _, _⟩
  exact ⟨w30, η20, η11, hw, hdw, hη20, hη11, hz, ha30, ha21⟩

private lemma part6_proof (Idx : Type) (Ω : ScalarDGA) (hP : HasPoincareLemma Ω)
    (β : HodgeF2Cocycle4 Idx Ω) :
    Nonempty (DeligneCone4Cocycle2 β) := by
  let _ := Ω.instRing
  -- Step 1: choose a12 with d(a12) = -b13
  have ha12_ex : ∀ α β', ∃ y : Ω.Carrier, Ω.IsHomog 2 y ∧ Ω.d y = -β.b13 α β' := fun α β' =>
    hP 2 (-β.b13 α β') (Ω.homog_neg (β.b13_homog α β')) (by rw [sdga_d_neg Ω, β.d_b13_zero, neg_zero])
  let a12 : Idx → Idx → Ω.Carrier := fun α β' => Classical.choose (ha12_ex α β')
  have ha12_homog : ∀ α β', Ω.IsHomog 2 (a12 α β') := fun α β' => (Classical.choose_spec (ha12_ex α β')).1
  have ha12_d : ∀ α β', Ω.d (a12 α β') = -β.b13 α β' := fun α β' => (Classical.choose_spec (ha12_ex α β')).2
  -- Step 2: choose a21 with d(a21) = b22 + cech1 a12
  have ha21_ex : ∀ α β' γ, ∃ y : Ω.Carrier, Ω.IsHomog 1 y ∧ Ω.d y = β.b22 α β' γ + cech1 Ω a12 α β' γ :=
    fun α β' γ =>
      hP 1 (β.b22 α β' γ + cech1 Ω a12 α β' γ)
        (Ω.homog_add (β.b22_homog α β' γ) (cech1_homog Ω a12 ha12_homog α β' γ))
        (by
          rw [Ω.d_add, β.d_b22_eq, cech1_d]
          unfold cech1; dsimp only
          rw [ha12_d, ha12_d, ha12_d]
          simp only [sub_eq_add_neg, neg_neg]
          have h : β.b13 β' γ + -β.b13 α γ + β.b13 α β' + (-β.b13 β' γ + β.b13 α γ + -β.b13 α β') =
              (β.b13 β' γ + -β.b13 β' γ) + (-β.b13 α γ + β.b13 α γ) + (β.b13 α β' + -β.b13 α β') := by
            simp only [add_assoc, add_left_comm, add_comm]
          rw [h, add_neg_cancel, neg_add_cancel, add_neg_cancel, add_zero, add_zero])
  let a21 : Idx → Idx → Idx → Ω.Carrier := fun α β' γ => Classical.choose (ha21_ex α β' γ)
  have ha21_homog : ∀ α β' γ, Ω.IsHomog 1 (a21 α β' γ) := fun α β' γ => (Classical.choose_spec (ha21_ex α β' γ)).1
  have ha21_d : ∀ α β' γ, Ω.d (a21 α β' γ) = β.b22 α β' γ + cech1 Ω a12 α β' γ :=
    fun α β' γ => (Classical.choose_spec (ha21_ex α β' γ)).2
  -- Step 3: choose a30 with d(a30) = cech2 a21
  have ha30_ex : ∀ α β' γ δ, ∃ y : Ω.Carrier, Ω.IsHomog 0 y ∧ Ω.d y = cech2 Ω a21 α β' γ δ :=
    fun α β' γ δ =>
      hP 0 (cech2 Ω a21 α β' γ δ)
        (cech2_homog Ω a21 ha21_homog α β' γ δ)
        (by
          rw [cech2_d]
          have h : cech2 Ω (fun a b c => Ω.d (a21 a b c)) α β' γ δ =
              cech2 Ω β.b22 α β' γ δ + cech2 Ω (cech1 Ω a12) α β' γ δ := by
            rw [← cech2_add]
            unfold cech2; dsimp only
            rw [ha21_d, ha21_d, ha21_d, ha21_d]
          rw [h, β.cech_b22, cech2_cech1 Ω, add_zero])
  let a30 : Idx → Idx → Idx → Idx → Ω.Carrier := fun α β' γ δ => Classical.choose (ha30_ex α β' γ δ)
  have ha30_homog : ∀ α β' γ δ, Ω.IsHomog 0 (a30 α β' γ δ) :=
    fun α β' γ δ => (Classical.choose_spec (ha30_ex α β' γ δ)).1
  have ha30_d : ∀ α β' γ δ, Ω.d (a30 α β' γ δ) = cech2 Ω a21 α β' γ δ :=
    fun α β' γ δ => (Classical.choose_spec (ha30_ex α β' γ δ)).2
  -- Step 4: define z40 = cech3 a30
  refine ⟨{
    z40 := cech3 Ω a30
    a30 := a30
    a21 := a21
    a12 := a12
    z40_homog := cech3_homog Ω a30 ha30_homog
    a30_homog := ha30_homog
    a21_homog := ha21_homog
    a12_homog := ha12_homog
    z40_const := fun α β' γ δ ε => by
      rw [cech3_d]
      have h : cech3 Ω (fun a b c d => Ω.d (a30 a b c d)) α β' γ δ ε =
          cech3 Ω (cech2 Ω a21) α β' γ δ ε := by
        unfold cech3; dsimp only
        rw [ha30_d, ha30_d, ha30_d, ha30_d, ha30_d]
      rw [h, cech3_cech2 Ω]
    cech_z40 := cech4_cech3 Ω a30
    cech_a30 := fun _ _ _ _ _ => rfl
    cech_a21 := fun α β' γ δ => (ha30_d α β' γ δ).symm
    d_a21 := ha21_d
    d_a12 := ha12_d
  }⟩

private lemma part7_proof (Idx : Type) (Ω : ScalarDGA) (hP : HasPoincareLemma Ω)
    (β : HodgeF2Cocycle4 Idx Ω) (K₁ K₂ : DeligneCone4Cocycle2 β) :
    Deligne4Cohomologous2 (coneToDeligne2 K₁) (coneToDeligne2 K₂) := by
  let _ := Ω.instRing
  -- Step 1: choose η11 with d(η11) = K₁.a12 - K₂.a12
  have hη11_ex : ∀ α β', ∃ y : Ω.Carrier, Ω.IsHomog 1 y ∧ Ω.d y = K₁.a12 α β' - K₂.a12 α β' :=
    fun α β' =>
      hP 1 (K₁.a12 α β' - K₂.a12 α β')
        (by rw [sub_eq_add_neg]; exact Ω.homog_add (K₁.a12_homog α β') (Ω.homog_neg (K₂.a12_homog α β')))
        (by rw [sdga_d_sub Ω, K₁.d_a12, K₂.d_a12, sub_self])
  let η11 : Idx → Idx → Ω.Carrier := fun α β' => Classical.choose (hη11_ex α β')
  have hη11_homog : ∀ α β', Ω.IsHomog 1 (η11 α β') := fun α β' => (Classical.choose_spec (hη11_ex α β')).1
  have hη11_d : ∀ α β', Ω.d (η11 α β') = K₁.a12 α β' - K₂.a12 α β' :=
    fun α β' => (Classical.choose_spec (hη11_ex α β')).2
  -- Step 2: choose η20 with d(η20) = (K₂.a21 - K₁.a21) + cech1 η11
  have hη20_ex : ∀ α β' γ, ∃ y : Ω.Carrier, Ω.IsHomog 0 y ∧
      Ω.d y = (K₂.a21 α β' γ - K₁.a21 α β' γ) + cech1 Ω η11 α β' γ :=
    fun α β' γ =>
      hP 0 ((K₂.a21 α β' γ - K₁.a21 α β' γ) + cech1 Ω η11 α β' γ)
        (Ω.homog_add
          (by rw [sub_eq_add_neg]; exact Ω.homog_add (K₂.a21_homog α β' γ) (Ω.homog_neg (K₁.a21_homog α β' γ)))
          (cech1_homog Ω η11 hη11_homog α β' γ))
        (by
          rw [Ω.d_add, sdga_d_sub Ω, K₂.d_a21, K₁.d_a21, cech1_d]
          unfold cech1; dsimp only
          rw [hη11_d, hη11_d, hη11_d]
          simp only [sub_eq_add_neg, neg_add, neg_neg]
          have h : β.b22 α β' γ + (K₂.a12 β' γ + -K₂.a12 α γ + K₂.a12 α β') +
              (-β.b22 α β' γ + (-K₁.a12 β' γ + K₁.a12 α γ + -K₁.a12 α β')) +
              (K₁.a12 β' γ + -K₂.a12 β' γ + (-K₁.a12 α γ + K₂.a12 α γ) + (K₁.a12 α β' + -K₂.a12 α β')) =
              (β.b22 α β' γ + -β.b22 α β' γ) +
              (K₂.a12 β' γ + -K₂.a12 β' γ) + (-K₂.a12 α γ + K₂.a12 α γ) + (K₂.a12 α β' + -K₂.a12 α β') +
              (-K₁.a12 β' γ + K₁.a12 β' γ) + (K₁.a12 α γ + -K₁.a12 α γ) + (-K₁.a12 α β' + K₁.a12 α β') := by
            simp only [add_assoc, add_left_comm, add_comm]
          rw [h]
          simp only [add_neg_cancel, neg_add_cancel, add_zero])
  let η20 : Idx → Idx → Idx → Ω.Carrier := fun α β' γ => Classical.choose (hη20_ex α β' γ)
  have hη20_homog : ∀ α β' γ, Ω.IsHomog 0 (η20 α β' γ) :=
    fun α β' γ => (Classical.choose_spec (hη20_ex α β' γ)).1
  have hη20_d : ∀ α β' γ, Ω.d (η20 α β' γ) = (K₂.a21 α β' γ - K₁.a21 α β' γ) + cech1 Ω η11 α β' γ :=
    fun α β' γ => (Classical.choose_spec (hη20_ex α β' γ)).2
  -- Step 3: define w30 = (K₂.a30 - K₁.a30) - cech2 η20
  let w30 : Idx → Idx → Idx → Idx → Ω.Carrier :=
    fun α β' γ δ => (K₂.a30 α β' γ δ - K₁.a30 α β' γ δ) - cech2 Ω η20 α β' γ δ
  refine ⟨w30, η20, η11, ?_, ?_, hη20_homog, hη11_homog, ?_, ?_, ?_⟩
  · intro α β' γ δ
    dsimp [w30]
    rw [sub_eq_add_neg, sub_eq_add_neg]
    exact Ω.homog_add
      (Ω.homog_add (K₂.a30_homog α β' γ δ) (Ω.homog_neg (K₁.a30_homog α β' γ δ)))
      (Ω.homog_neg (cech2_homog Ω η20 hη20_homog α β' γ δ))
  · intro α β' γ δ
    dsimp [w30]
    rw [sdga_d_sub Ω, sdga_d_sub Ω, ← K₂.cech_a21, ← K₁.cech_a21, cech2_d]
    have h : cech2 Ω (fun a b c => Ω.d (η20 a b c)) α β' γ δ =
        cech2 Ω K₂.a21 α β' γ δ - cech2 Ω K₁.a21 α β' γ δ + cech2 Ω (cech1 Ω η11) α β' γ δ := by
      rw [← cech2_sub, ← cech2_add]
      unfold cech2; dsimp only
      rw [hη20_d, hη20_d, hη20_d, hη20_d]
    rw [h, cech2_cech1 Ω, add_zero, sub_self]
  · intro α β' γ δ ε
    dsimp [coneToDeligne2, w30]
    rw [cech3_sub, cech3_sub, K₂.cech_a30, K₁.cech_a30, cech3_cech2 Ω, sub_zero]
  · intro α β' γ δ
    dsimp [coneToDeligne2, w30]
    rw [sub_add_cancel]
  · intro α β' γ
    dsimp [coneToDeligne2]
    rw [hη20_d, add_sub_cancel_right]

end Parts567

end OMA.S_mo_449692

theorem OMA.solution : type_of% @OMA.S_mo_449692.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro Idx A Ω T G α β γ
    exact ⟨OMA.S_mo_449692.part1_d_theta G α β,
           OMA.S_mo_449692.part1_d_omega G α β,
           OMA.S_mo_449692.part1_cocycle G α β γ,
           OMA.S_mo_449692.part1_tr_omega T G α β⟩
  · intro Idx A Ω T G α β γ
    exact ⟨OMA.S_mo_449692.part2_cech_c11 T G α β γ,
           OMA.S_mo_449692.part2_d_c11 T G α β⟩
  · intro Idx A Ω T G α β γ δ
    exact ⟨OMA.S_mo_449692.part3_c22_eq_tr_theta T G α β γ,
           OMA.S_mo_449692.part3_c22_eq_tr_omega T G α β γ,
           OMA.S_mo_449692.part3_cech_c22 T G α β γ δ,
           OMA.S_mo_449692.part3_d_c22 T G α β γ,
           OMA.S_mo_449692.part3_d_c13 T G α β⟩
  · intro Idx A Ω T G
    exact OMA.S_mo_449692.part4_proof T G
  · intro Idx Ω C₁ C₂ h
    exact OMA.S_mo_449692.part5_proof Idx Ω C₁ C₂ h
  · intro Idx Ω hP β
    exact OMA.S_mo_449692.part6_proof Idx Ω hP β
  · intro Idx Ω hP β K₁ K₂
    exact OMA.S_mo_449692.part7_proof Idx Ω hP β K₁ K₂
