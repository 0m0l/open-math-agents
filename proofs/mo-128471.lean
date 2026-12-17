import OMAStatements.S_mo_128471

namespace OMA.P_mo_128471

open OMA.S_mo_128471

/-! ## Module & Finite Sum Helpers -/

private theorem mod_add_right_neg {R : CommRingStruct} (M : RModule R) (a : M.Carrier) :
    M.add a (M.neg a) = M.zero := by
  rw [M.add_comm, M.add_left_neg]

private theorem mod_sub_eq_zero_iff {R : CommRingStruct} (M : RModule R) (a b : M.Carrier) :
    M.add a (M.neg b) = M.zero ↔ a = b := by
  constructor
  · intro h
    have h1 := congrArg (fun t => M.add t b) h
    rw [M.zero_add, M.add_assoc, M.add_left_neg, M.add_zero] at h1
    exact h1
  · rintro rfl
    exact mod_add_right_neg M a

private theorem mod_neg_add {R : CommRingStruct} (M : RModule R) (a b : M.Carrier) :
    M.neg (M.add a b) = M.add (M.neg a) (M.neg b) := by
  have h : M.add (M.add a b) (M.add (M.neg a) (M.neg b)) = M.zero := by
    rw [M.add_assoc, ← M.add_assoc b (M.neg a), M.add_comm b (M.neg a),
        M.add_assoc (M.neg a), mod_add_right_neg, M.add_zero, mod_add_right_neg]
  have h1 := congrArg (M.add (M.neg (M.add a b))) h
  rw [← M.add_assoc, M.add_left_neg, M.zero_add, M.add_zero] at h1
  exact h1.symm

private theorem mod_neg_zero {R : CommRingStruct} (M : RModule R) :
    M.neg M.zero = M.zero := by
  have h := M.add_left_neg M.zero
  rw [M.add_zero] at h
  exact h

private theorem modFinSum_add {R : CommRingStruct} (M : RModule R) :
    ∀ n (f g : Fin n → M.Carrier),
      modFinSum R M n (fun i => M.add (f i) (g i)) =
        M.add (modFinSum R M n f) (modFinSum R M n g)
  | 0, _, _ => (M.zero_add M.zero).symm
  | n + 1, f, g => by
    dsimp [modFinSum]
    rw [modFinSum_add M n (fun i => f i.succ) (fun i => g i.succ)]
    let a := f ⟨0, Nat.zero_lt_succ n⟩
    let b := g ⟨0, Nat.zero_lt_succ n⟩
    let c := modFinSum R M n (fun i => f i.succ)
    let d := modFinSum R M n (fun i => g i.succ)
    change M.add (M.add a b) (M.add c d) = M.add (M.add a c) (M.add b d)
    rw [M.add_assoc, ← M.add_assoc b c d, M.add_comm b c, M.add_assoc c b d, ← M.add_assoc]

private theorem modFinSum_neg {R : CommRingStruct} (M : RModule R) :
    ∀ n (f : Fin n → M.Carrier),
      modFinSum R M n (fun i => M.neg (f i)) = M.neg (modFinSum R M n f)
  | 0, _ => (mod_neg_zero M).symm
  | n + 1, f => by
    dsimp [modFinSum]
    rw [modFinSum_neg M n (fun i => f i.succ), ← mod_neg_add]

private theorem pull_modFinSum {R : CommRingStruct} (Ω : FormDegree R) {S T : Type}
    (f : S → T) : ∀ n (g : Fin n → (Ω.space T).Carrier),
      Ω.pull f (modFinSum R (Ω.space T) n g) =
        modFinSum R (Ω.space S) n (fun i => Ω.pull f (g i))
  | 0, _ => Ω.pull_zero f
  | n + 1, g => by
    dsimp [modFinSum]
    rw [Ω.pull_add, pull_modFinSum Ω f n (fun i => g i.succ)]

private theorem modFinSum_fMul_const {R : CommRingStruct} (Ω : FormDegree R) {S : Type}
    (ω : (Ω.space S).Carrier) : ∀ n (φ : Fin n → S → R.Carrier),
      modFinSum R (Ω.space S) n (fun i => Ω.fMul (φ i) ω) =
        Ω.fMul (fun s => ringFinSum R n (fun i => φ i s)) ω
  | 0, _ => (Ω.fMul_zero ω).symm
  | n + 1, φ => by
    dsimp [modFinSum, ringFinSum]
    rw [modFinSum_fMul_const Ω ω n (fun i => φ i.succ), ← Ω.fMul_add_left]

/-! ## Part 1: Contracting Homotopies & Exactness of the Fibered-Product Mayer–Vietoris Sequence -/

/-- Contracting map `σ_i : U → U ×_X U`, `u ↦ (s_i(π(u)), u)`. -/
private def sigmaMap {R : CommRingStruct} {U X : Type} (cov : SubmersionCover R U X)
    (i : Fin cov.rank) (u : U) : FibProd2 cov.π :=
  ⟨(cov.sec i (cov.π u), u), cov.sec_spec i (cov.π u)⟩

/-- Contracting map `τ_i : U ×_X U → U ×_X U ×_X U`, `(u₁, u₂) ↦ (s_i(π(u₁)), u₁, u₂)`. -/
private def tauMap {R : CommRingStruct} {U X : Type} (cov : SubmersionCover R U X)
    (i : Fin cov.rank) (p : FibProd2 cov.π) : FibProd3 cov.π :=
  ⟨(cov.sec i (cov.π p.1.1), p.1.1, p.1.2), ⟨cov.sec_spec i (cov.π p.1.1), p.2⟩⟩

/-- Homotopy `h₀ : Ω(U) → Ω(X)`, `h₀(α) = ∑_i ρ_i · s_i*(α)`. -/
private def h0 {R : CommRingStruct} {U X : Type} (cov : SubmersionCover R U X)
    (Ω : FormDegree R) (α : (Ω.space U).Carrier) : (Ω.space X).Carrier :=
  modFinSum R (Ω.space X) cov.rank (fun i => Ω.fMul (cov.pou i) (Ω.pull (cov.sec i) α))

/-- Homotopy `h₁ : Ω(U ×_X U) → Ω(U)`, `h₁(κ) = ∑_i (ρ_i ∘ π) · σ_i*(κ)`. -/
private def h1 {R : CommRingStruct} {U X : Type} (cov : SubmersionCover R U X)
    (Ω : FormDegree R) (κ : (Ω.space (FibProd2 cov.π)).Carrier) : (Ω.space U).Carrier :=
  modFinSum R (Ω.space U) cov.rank
    (fun i => Ω.fMul (fun u => cov.pou i (cov.π u)) (Ω.pull (sigmaMap cov i) κ))

private theorem h0_pull_pi {R : CommRingStruct} {U X : Type} (cov : SubmersionCover R U X)
    (Ω : FormDegree R) (ω : (Ω.space X).Carrier) :
    h0 cov Ω (Ω.pull cov.π ω) = ω := by
  unfold h0
  have hstep : (fun i => Ω.fMul (cov.pou i) (Ω.pull (cov.sec i) (Ω.pull cov.π ω))) =
      (fun i => Ω.fMul (cov.pou i) ω) := by
    funext i
    rw [Ω.pull_comp]
    have hcomp : (fun x => cov.π (cov.sec i x)) = id := funext (cov.sec_spec i)
    rw [hcomp, Ω.pull_id]
  rw [hstep, modFinSum_fMul_const]
  have hpou : (fun x => ringFinSum R cov.rank (fun i => cov.pou i x)) = (fun _ => R.one) :=
    funext cov.pou_sum
  rw [hpou, Ω.fMul_one]

private theorem pull_pi_injective {R : CommRingStruct} {U X : Type} (cov : SubmersionCover R U X)
    (Ω : FormDegree R) {ω₁ ω₂ : (Ω.space X).Carrier}
    (h : Ω.pull cov.π ω₁ = Ω.pull cov.π ω₂) : ω₁ = ω₂ := by
  have h' := congrArg (h0 cov Ω) h
  rw [h0_pull_pi, h0_pull_pi] at h'
  exact h'

private theorem exact_at_U {R : CommRingStruct} {U X : Type} (cov : SubmersionCover R U X)
    (Ω : FormDegree R) (α : (Ω.space U).Carrier) :
    Ω.pull (fibProj2 cov.π) α = Ω.pull (fibProj1 cov.π) α ↔
    ∃ ξ : (Ω.space X).Carrier, Ω.pull cov.π ξ = α := by
  constructor
  · intro h
    refine ⟨h0 cov Ω α, ?_⟩
    unfold h0
    rw [pull_modFinSum]
    have hstep : (fun i => Ω.pull cov.π (Ω.fMul (cov.pou i) (Ω.pull (cov.sec i) α))) =
        (fun i => Ω.fMul (fun u => cov.pou i (cov.π u)) α) := by
      funext i
      rw [Ω.pull_fMul, Ω.pull_comp]
      have hpull := congrArg (Ω.pull (sigmaMap cov i)) h
      rw [Ω.pull_comp, Ω.pull_comp] at hpull
      have h2 : (fun u => fibProj2 cov.π (sigmaMap cov i u)) = id := rfl
      have h1 : (fun u => fibProj1 cov.π (sigmaMap cov i u)) = (fun u => cov.sec i (cov.π u)) := rfl
      rw [h2, h1, Ω.pull_id] at hpull
      rw [← hpull]
    rw [hstep, modFinSum_fMul_const]
    have hpou : (fun u => ringFinSum R cov.rank (fun i => cov.pou i (cov.π u))) = (fun _ => R.one) :=
      funext (fun u => cov.pou_sum (cov.π u))
    rw [hpou, Ω.fMul_one]
  · rintro ⟨ξ, rfl⟩
    rw [Ω.pull_comp, Ω.pull_comp]
    have hcomp : (fun p : FibProd2 cov.π => cov.π (fibProj2 cov.π p)) =
        (fun p : FibProd2 cov.π => cov.π (fibProj1 cov.π p)) :=
      funext (fun p => p.2.symm)
    rw [hcomp]

private theorem exact_at_U2 {R : CommRingStruct} {U X : Type} (cov : SubmersionCover R U X)
    (Ω : FormDegree R) (κ : (Ω.space (FibProd2 cov.π)).Carrier) :
    (Ω.space (FibProd3 cov.π)).add
      (Ω.pull (fibProj12 cov.π) κ) (Ω.pull (fibProj23 cov.π) κ) =
      Ω.pull (fibProj13 cov.π) κ ↔
    ∃ lam : (Ω.space U).Carrier,
      (Ω.space (FibProd2 cov.π)).add
        (Ω.pull (fibProj2 cov.π) lam)
        ((Ω.space (FibProd2 cov.π)).neg (Ω.pull (fibProj1 cov.π) lam)) = κ := by
  constructor
  · intro hcoc
    refine ⟨h1 cov Ω κ, ?_⟩
    unfold h1
    rw [pull_modFinSum, pull_modFinSum, ← modFinSum_neg, ← modFinSum_add]
    have hstep : (fun i => (Ω.space (FibProd2 cov.π)).add
        (Ω.pull (fibProj2 cov.π) (Ω.fMul (fun u => cov.pou i (cov.π u)) (Ω.pull (sigmaMap cov i) κ)))
        ((Ω.space (FibProd2 cov.π)).neg
          (Ω.pull (fibProj1 cov.π) (Ω.fMul (fun u => cov.pou i (cov.π u)) (Ω.pull (sigmaMap cov i) κ))))) =
        (fun i => Ω.fMul (fun p => cov.pou i (cov.π (fibProj1 cov.π p))) κ) := by
      funext i
      rw [Ω.pull_fMul, Ω.pull_fMul]
      have hpou_eq : (fun p : FibProd2 cov.π => cov.pou i (cov.π (fibProj2 cov.π p))) =
          (fun p : FibProd2 cov.π => cov.pou i (cov.π (fibProj1 cov.π p))) :=
        funext (fun p => congrArg (cov.pou i) p.2.symm)
      rw [hpou_eq, ← Ω.fMul_neg_right, ← Ω.fMul_add_right]
      -- Pull back the cocycle equation along tauMap cov i
      have htau := congrArg (Ω.pull (tauMap cov i)) hcoc
      rw [Ω.pull_add, Ω.pull_comp, Ω.pull_comp, Ω.pull_comp] at htau
      have h12 : (fun p => fibProj12 cov.π (tauMap cov i p)) =
          (fun p => sigmaMap cov i (fibProj1 cov.π p)) := rfl
      have h23 : (fun p => fibProj23 cov.π (tauMap cov i p)) = id := by
        funext ⟨⟨u1, u2⟩, hu⟩; rfl
      have h13 : (fun p => fibProj13 cov.π (tauMap cov i p)) =
          (fun p => sigmaMap cov i (fibProj2 cov.π p)) := by
        funext ⟨⟨u1, u2⟩, hu⟩
        apply Subtype.ext
        exact Prod.ext (congrArg (cov.sec i) hu) rfl
      rw [h12, h23, h13, Ω.pull_id,
          ← Ω.pull_comp (fibProj1 cov.π) (sigmaMap cov i),
          ← Ω.pull_comp (fibProj2 cov.π) (sigmaMap cov i)] at htau
      -- From π₁*(σ_i* κ) + κ = π₂*(σ_i* κ), deduce π₂*(σ_i* κ) - π₁*(σ_i* κ) = κ
      have hsub : (Ω.space (FibProd2 cov.π)).add
          (Ω.pull (fibProj2 cov.π) (Ω.pull (sigmaMap cov i) κ))
          ((Ω.space (FibProd2 cov.π)).neg (Ω.pull (fibProj1 cov.π) (Ω.pull (sigmaMap cov i) κ))) = κ := by
        rw [← htau, (Ω.space _).add_comm (Ω.pull (fibProj1 cov.π) _),
            (Ω.space _).add_assoc, mod_add_right_neg, (Ω.space _).add_zero]
      rw [hsub]
    rw [hstep, modFinSum_fMul_const]
    have hpou : (fun p : FibProd2 cov.π => ringFinSum R cov.rank (fun i => cov.pou i (cov.π (fibProj1 cov.π p)))) =
        (fun _ => R.one) := funext (fun p => cov.pou_sum (cov.π (fibProj1 cov.π p)))
    rw [hpou, Ω.fMul_one]
  · rintro ⟨lam, rfl⟩
    rw [Ω.pull_add, Ω.pull_add, Ω.pull_add, Ω.pull_neg, Ω.pull_neg, Ω.pull_neg,
        Ω.pull_comp, Ω.pull_comp, Ω.pull_comp, Ω.pull_comp, Ω.pull_comp, Ω.pull_comp]
    have h12_2 : (fun t : FibProd3 cov.π => fibProj2 cov.π (fibProj12 cov.π t)) =
        (fun t : FibProd3 cov.π => fibProj1 cov.π (fibProj23 cov.π t)) := rfl
    have h12_1 : (fun t : FibProd3 cov.π => fibProj1 cov.π (fibProj12 cov.π t)) =
        (fun t : FibProd3 cov.π => fibProj1 cov.π (fibProj13 cov.π t)) := rfl
    have h23_2 : (fun t : FibProd3 cov.π => fibProj2 cov.π (fibProj23 cov.π t)) =
        (fun t : FibProd3 cov.π => fibProj2 cov.π (fibProj13 cov.π t)) := rfl
    rw [h12_2, h12_1, h23_2]
    let M := Ω.space (FibProd3 cov.π)
    let a := Ω.pull (fun t : FibProd3 cov.π => fibProj1 cov.π (fibProj23 cov.π t)) lam
    let b := Ω.pull (fun t : FibProd3 cov.π => fibProj1 cov.π (fibProj13 cov.π t)) lam
    let c := Ω.pull (fun t : FibProd3 cov.π => fibProj2 cov.π (fibProj13 cov.π t)) lam
    change M.add (M.add a (M.neg b)) (M.add c (M.neg a)) = M.add c (M.neg b)
    rw [M.add_comm (M.add a (M.neg b)), M.add_assoc, ← M.add_assoc (M.neg a),
        M.add_left_neg, M.zero_add]

/-! ## Part 2 & 3: Bundle Gerbe 3-Curvature Descent and Cohomological Uniqueness -/

private theorem gerbe_3curvature_descent {R : CommRingStruct} {U X : Type}
    (cov : SubmersionCover R U X) (D : DeRhamSegment R)
    (κ : (D.form2.space (FibProd2 cov.π)).Carrier)
    (hclosed : D.d2 κ = (D.form3.space (FibProd2 cov.π)).zero)
    (hcoc : (D.form2.space (FibProd3 cov.π)).add
      (D.form2.pull (fibProj12 cov.π) κ) (D.form2.pull (fibProj23 cov.π) κ) =
      D.form2.pull (fibProj13 cov.π) κ) :
    ∃ (lam : (D.form2.space U).Carrier) (ξ : (D.form3.space X).Carrier),
      (D.form2.space (FibProd2 cov.π)).add
        (D.form2.pull (fibProj2 cov.π) lam)
        ((D.form2.space (FibProd2 cov.π)).neg (D.form2.pull (fibProj1 cov.π) lam)) = κ ∧
      D.d2 lam = D.form3.pull cov.π ξ ∧
      D.d3 ξ = (D.form4.space X).zero := by
  rcases (exact_at_U2 cov D.form2 κ).mp hcoc with ⟨lam, hlam⟩
  have hdlam_eq : D.form3.pull (fibProj2 cov.π) (D.d2 lam) =
      D.form3.pull (fibProj1 cov.π) (D.d2 lam) := by
    apply (mod_sub_eq_zero_iff (D.form3.space (FibProd2 cov.π)) _ _).mp
    rw [← D.d2_pull, ← D.d2_pull, ← D.d2_neg, ← D.d2_add, hlam, hclosed]
  rcases (exact_at_U cov D.form3 (D.d2 lam)).mp hdlam_eq with ⟨ξ, hξ⟩
  have hd3ξ : D.d3 ξ = (D.form4.space X).zero := by
    apply pull_pi_injective cov D.form4
    rw [← D.d3_pull, hξ, D.d3_d2, D.form4.pull_zero]
  exact ⟨lam, ξ, hlam, hξ.symm, hd3ξ⟩

private theorem gerbe_3curvature_cohom_unique {R : CommRingStruct} {U X : Type}
    (cov : SubmersionCover R U X) (D : DeRhamSegment R)
    (κ : (D.form2.space (FibProd2 cov.π)).Carrier)
    (lam1 lam2 : (D.form2.space U).Carrier)
    (ξ1 ξ2 : (D.form3.space X).Carrier)
    (h1 : (D.form2.space (FibProd2 cov.π)).add
      (D.form2.pull (fibProj2 cov.π) lam1)
      ((D.form2.space (FibProd2 cov.π)).neg (D.form2.pull (fibProj1 cov.π) lam1)) = κ)
    (h2 : (D.form2.space (FibProd2 cov.π)).add
      (D.form2.pull (fibProj2 cov.π) lam2)
      ((D.form2.space (FibProd2 cov.π)).neg (D.form2.pull (fibProj1 cov.π) lam2)) = κ)
    (hd1 : D.d2 lam1 = D.form3.pull cov.π ξ1)
    (hd2 : D.d2 lam2 = D.form3.pull cov.π ξ2) :
    ∃ β : (D.form2.space X).Carrier,
      (D.form3.space X).add ξ2 ((D.form3.space X).neg ξ1) = D.d2 β := by
  let diff := (D.form2.space U).add lam2 ((D.form2.space U).neg lam1)
  have hdiff_eq : D.form2.pull (fibProj2 cov.π) diff = D.form2.pull (fibProj1 cov.π) diff := by
    apply (mod_sub_eq_zero_iff (D.form2.space (FibProd2 cov.π)) _ _).mp
    let M := D.form2.space (FibProd2 cov.π)
    dsimp only [diff]
    rw [D.form2.pull_add, D.form2.pull_neg, D.form2.pull_add, D.form2.pull_neg]
    have hrearr : M.add (M.add (D.form2.pull (fibProj2 cov.π) lam2)
          (M.neg (D.form2.pull (fibProj2 cov.π) lam1)))
        (M.neg (M.add (D.form2.pull (fibProj1 cov.π) lam2)
          (M.neg (D.form2.pull (fibProj1 cov.π) lam1)))) =
        M.add (M.add (D.form2.pull (fibProj2 cov.π) lam2)
          (M.neg (D.form2.pull (fibProj1 cov.π) lam2)))
        (M.neg (M.add (D.form2.pull (fibProj2 cov.π) lam1)
          (M.neg (D.form2.pull (fibProj1 cov.π) lam1)))) := by
      rw [mod_neg_add, mod_neg_add, M.add_assoc, M.add_assoc]
      congr 1
      rw [← M.add_assoc, M.add_comm (M.neg (D.form2.pull (fibProj2 cov.π) lam1)),
          M.add_assoc]
    rw [hrearr, h1, h2, mod_add_right_neg]
  rcases (exact_at_U cov D.form2 diff).mp hdiff_eq with ⟨β, hβ⟩
  refine ⟨β, ?_⟩
  apply pull_pi_injective cov D.form3
  rw [D.form3.pull_add, D.form3.pull_neg, ← hd2, ← hd1, ← D.d2_neg, ← D.d2_add, ← D.d2_pull, hβ]

/-! ## Part 4 & 5: Non-Degenerate Positive and Counterexample Witnesses -/

private theorem positive_witness :
    ∃ (κ : (witnessDeRham.form2.space (FibProd2 boolCover.π)).Carrier)
      (lam : (witnessDeRham.form2.space Bool).Carrier)
      (ξ : (witnessDeRham.form3.space Unit).Carrier),
      κ ≠ (witnessDeRham.form2.space (FibProd2 boolCover.π)).zero ∧
      lam ≠ (witnessDeRham.form2.space Bool).zero ∧
      ξ ≠ (witnessDeRham.form3.space Unit).zero ∧
      witnessDeRham.d2 κ = (witnessDeRham.form3.space (FibProd2 boolCover.π)).zero ∧
      (witnessDeRham.form2.space (FibProd3 boolCover.π)).add
        (witnessDeRham.form2.pull (fibProj12 boolCover.π) κ)
        (witnessDeRham.form2.pull (fibProj23 boolCover.π) κ) =
        witnessDeRham.form2.pull (fibProj13 boolCover.π) κ ∧
      (witnessDeRham.form2.space (FibProd2 boolCover.π)).add
        (witnessDeRham.form2.pull (fibProj2 boolCover.π) lam)
        ((witnessDeRham.form2.space (FibProd2 boolCover.π)).neg
          (witnessDeRham.form2.pull (fibProj1 boolCover.π) lam)) = κ ∧
      witnessDeRham.d2 lam = witnessDeRham.form3.pull boolCover.π ξ ∧
      witnessDeRham.d3 ξ = (witnessDeRham.form4.space Unit).zero := by
  let bit : Bool → Int := fun b => if b then 1 else 0
  let κ : (witnessDeRham.form2.space (FibProd2 boolCover.π)).Carrier :=
    fun p => (bit p.1.2 + -(bit p.1.1), 0)
  let lam : (witnessDeRham.form2.space Bool).Carrier := fun u => (bit u, 1)
  let ξ : (witnessDeRham.form3.space Unit).Carrier := fun _ => 1
  refine ⟨κ, lam, ξ, ?_, ?_, ?_, rfl, ?_, ?_, rfl, rfl⟩
  · intro h
    have h1 := congrFun h ⟨(false, true), rfl⟩
    dsimp [κ, bit, witnessDeRham, witnessForm2, intPairFormMod] at h1
    cases h1
  · intro h
    have h1 := congrFun h true
    dsimp [lam, bit, witnessDeRham, witnessForm2, intPairFormMod] at h1
    cases h1
  · intro h
    have h1 := congrFun h ()
    dsimp [ξ, witnessDeRham, witnessForm3, intScalarFormMod] at h1
    cases h1
  · funext ⟨⟨u1, u2, u3⟩, _⟩
    cases u1 <;> cases u2 <;> cases u3 <;> rfl
  · funext ⟨⟨u1, u2⟩, _⟩
    cases u1 <;> cases u2 <;> rfl

private theorem counterexample_witness :
    ∃ ξ : (witnessForm3.space Unit).Carrier,
      ξ ≠ (witnessForm3.space Unit).zero ∧
      witnessForm3.pull (Empty.elim : Empty → Unit) ξ = (witnessForm3.space Empty).zero := by
  refine ⟨fun _ => 1, ?_, funext (fun e => Empty.elim e)⟩
  intro h
  have h1 := congrFun h ()
  dsimp [witnessForm3, intScalarFormMod] at h1
  cases h1

/-! ## Assemble Main Theorem -/

private theorem main_proof : type_of% @OMA.S_mo_128471.main := by
  refine ⟨?_, ?_, ?_, positive_witness, counterexample_witness⟩
  · intro R U X cov Ω
    exact ⟨fun _ _ h => pull_pi_injective cov Ω h,
           exact_at_U cov Ω,
           exact_at_U2 cov Ω⟩
  · intro R U X cov D κ hcl hcoc
    exact gerbe_3curvature_descent cov D κ hcl hcoc
  · intro R U X cov D κ lam1 lam2 ξ1 ξ2 h1 h2 hd1 hd2
    exact gerbe_3curvature_cohom_unique cov D κ lam1 lam2 ξ1 ξ2 h1 h2 hd1 hd2

end OMA.P_mo_128471

theorem OMA.solution : type_of% @OMA.S_mo_128471.main :=
  OMA.P_mo_128471.main_proof
