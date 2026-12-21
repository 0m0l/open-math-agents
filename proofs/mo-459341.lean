import OMAStatements.S_mo_459341

namespace OMA.S_mo_459341.Proof

open OMA.S_mo_459341

/-! ### Basic `FieldData` arithmetic lemmas -/

private theorem f_add_zero (K : FieldData) (a : K.Carrier) : K.add a K.zero = a := by
  rw [K.add_comm, K.zero_add]

private theorem f_neg_add (K : FieldData) (a : K.Carrier) : K.add (K.neg a) a = K.zero := by
  rw [K.add_comm, K.add_neg]

private theorem f_mul_one (K : FieldData) (a : K.Carrier) : K.mul a K.one = a := by
  rw [K.mul_comm, K.one_mul]

private theorem f_right_distrib (K : FieldData) (a b c : K.Carrier) :
    K.mul (K.add a b) c = K.add (K.mul a c) (K.mul b c) := by
  rw [K.mul_comm, K.left_distrib, K.mul_comm c a, K.mul_comm c b]

private theorem f_add_left_cancel (K : FieldData) {a b c : K.Carrier}
    (h : K.add a b = K.add a c) : b = c := by
  have h1 := congrArg (K.add (K.neg a)) h
  rw [← K.add_assoc, ← K.add_assoc, f_neg_add, K.zero_add, K.zero_add] at h1
  exact h1

private theorem f_add_right_cancel (K : FieldData) {a b c : K.Carrier}
    (h : K.add a c = K.add b c) : a = b := by
  rw [K.add_comm a c, K.add_comm b c] at h
  exact f_add_left_cancel K h

private theorem f_mul_zero (K : FieldData) (a : K.Carrier) : K.mul a K.zero = K.zero := by
  have h : K.add (K.mul a K.zero) (K.mul a K.zero) = K.add (K.mul a K.zero) K.zero := by
    rw [← K.left_distrib, K.zero_add, f_add_zero]
  exact f_add_left_cancel K h

private theorem f_zero_mul (K : FieldData) (a : K.Carrier) : K.mul K.zero a = K.zero := by
  rw [K.mul_comm, f_mul_zero]

private theorem f_neg_zero (K : FieldData) : K.neg K.zero = K.zero := by
  have h := K.add_neg K.zero
  rw [K.zero_add] at h
  exact h

private theorem f_neg_neg (K : FieldData) (a : K.Carrier) : K.neg (K.neg a) = a := by
  have h : K.add (K.neg a) (K.neg (K.neg a)) = K.add (K.neg a) a := by
    rw [K.add_neg, f_neg_add]
  exact f_add_left_cancel K h

private theorem f_neg_add_dist (K : FieldData) (a b : K.Carrier) :
    K.neg (K.add a b) = K.add (K.neg a) (K.neg b) := by
  have h : K.add (K.add a b) (K.neg (K.add a b)) = K.add (K.add a b) (K.add (K.neg a) (K.neg b)) := by
    rw [K.add_neg, K.add_assoc a b, ← K.add_assoc b (K.neg a), K.add_comm b (K.neg a),
        K.add_assoc (K.neg a), K.add_neg, f_add_zero, K.add_neg]
  exact f_add_left_cancel K h

private theorem f_mul_neg (K : FieldData) (a b : K.Carrier) :
    K.mul a (K.neg b) = K.neg (K.mul a b) := by
  have h : K.add (K.mul a b) (K.mul a (K.neg b)) = K.add (K.mul a b) (K.neg (K.mul a b)) := by
    rw [← K.left_distrib, K.add_neg, f_mul_zero, K.add_neg]
  exact f_add_left_cancel K h

private theorem f_neg_mul (K : FieldData) (a b : K.Carrier) :
    K.mul (K.neg a) b = K.neg (K.mul a b) := by
  rw [K.mul_comm, f_mul_neg, K.mul_comm]

private theorem f_neg_mul_neg (K : FieldData) (a b : K.Carrier) :
    K.mul (K.neg a) (K.neg b) = K.mul a b := by
  rw [f_neg_mul, f_mul_neg, f_neg_neg]

private theorem f_inv_mul_cancel (K : FieldData) {a : K.Carrier} (ha : a ≠ K.zero) :
    K.mul (K.inv a) a = K.one := by
  rw [K.mul_comm]; exact K.mul_inv_cancel a ha

private theorem f_mul_eq_zero (K : FieldData) {a b : K.Carrier}
    (h : K.mul a b = K.zero) (ha : a ≠ K.zero) : b = K.zero := by
  have h1 := congrArg (K.mul (K.inv a)) h
  rw [← K.mul_assoc, f_inv_mul_cancel K ha, K.one_mul, f_mul_zero] at h1
  exact h1

private theorem f_sub_eq_zero (K : FieldData) {a b : K.Carrier}
    (h : K.sub a b = K.zero) : a = b := by
  have h1 := congrArg (fun x => K.add x b) h
  simp only [FieldData.sub] at h1
  rw [K.add_assoc, f_neg_add, f_add_zero, K.zero_add] at h1
  exact h1

/-! ### `Mat2` helpers (associativity, identity, trace invariance) -/

private theorem mat2_mul_id (K : FieldData) (M : Mat2 K) : Mat2.mul M (Mat2.id K) = M := by
  cases M with | mk a b c d =>
  simp only [Mat2.mul, Mat2.id, f_mul_one, f_mul_zero, f_add_zero, K.zero_add]

private theorem mat2_id_mul (K : FieldData) (M : Mat2 K) : Mat2.mul (Mat2.id K) M = M := by
  cases M with | mk a b c d =>
  simp only [Mat2.mul, Mat2.id, K.one_mul, f_zero_mul, f_add_zero, K.zero_add]

private theorem mat2_mul_assoc (K : FieldData) (A B C : Mat2 K) :
    Mat2.mul (Mat2.mul A B) C = Mat2.mul A (Mat2.mul B C) := by
  have h4 : ∀ x1 x2 y1 y2 z1 z2 w1 w2 : K.Carrier,
      K.add (K.mul (K.add (K.mul x1 y1) (K.mul x2 z1)) w1)
            (K.mul (K.add (K.mul x1 y2) (K.mul x2 z2)) w2) =
      K.add (K.mul x1 (K.add (K.mul y1 w1) (K.mul y2 w2)))
            (K.mul x2 (K.add (K.mul z1 w1) (K.mul z2 w2))) := by
    intro x1 x2 y1 y2 z1 z2 w1 w2
    rw [f_right_distrib, f_right_distrib, K.left_distrib, K.left_distrib,
        K.mul_assoc, K.mul_assoc, K.mul_assoc, K.mul_assoc,
        K.add_assoc, ← K.add_assoc (K.mul x2 (K.mul z1 w1)),
        K.add_comm (K.mul x2 (K.mul z1 w1)) (K.mul x1 (K.mul y2 w2)),
        K.add_assoc (K.mul x1 (K.mul y2 w2)), ← K.add_assoc]
  cases A; cases B; cases C
  simp only [Mat2.mul]
  rw [h4, h4, h4, h4]

private theorem mat2_tr_mul_comm (K : FieldData) (A B : Mat2 K) :
    (Mat2.mul A B).tr = (Mat2.mul B A).tr := by
  cases A with | mk a1 b1 c1 d1 =>
  cases B with | mk a2 b2 c2 d2 =>
  simp only [Mat2.mul, Mat2.tr]
  rw [K.mul_comm a1 a2, K.mul_comm b1 c2, K.mul_comm c1 b2, K.mul_comm d1 d2,
      K.add_assoc, ← K.add_assoc (K.mul c2 b1), K.add_comm (K.mul c2 b1) (K.mul b2 c1),
      K.add_assoc (K.mul b2 c1), ← K.add_assoc]

private theorem mat2_tr_conj (K : FieldData) (P : GL2 K) (A : Mat2 K) :
    (Mat2.mul (Mat2.mul P.mat A) P.inv).tr = A.tr := by
  rw [mat2_tr_mul_comm, ← mat2_mul_assoc, P.inv_mul, mat2_id_mul]

/-! ### Part 1: Properties of `hypergeomLS K lam` for `lam ≠ 0` -/

private theorem part1 (K : FieldData) (lam : K.Carrier) (hlam : lam ≠ K.zero) :
    IsSL2 (hypergeomLS K lam).M0.mat ∧
    IsSL2 (hypergeomLS K lam).M1.mat ∧
    IsSL2 (hypergeomLS K lam).Minf.mat ∧
    IsUnipotent2 K (hypergeomLS K lam).M0.mat ∧
    IsUnipotent2 K (hypergeomLS K lam).M1.mat ∧
    IsIrreduciblePair K (hypergeomLS K lam).M0.mat (hypergeomLS K lam).M1.mat := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · show K.sub (K.mul K.one K.one) (K.mul K.one K.zero) = K.one
    simp only [FieldData.sub, K.one_mul, f_neg_zero, f_add_zero]
  · show K.sub (K.mul K.one K.one) (K.mul K.zero lam) = K.one
    simp only [FieldData.sub, K.one_mul, f_zero_mul, f_neg_zero, f_add_zero]
  · show K.sub (K.mul K.one (K.add K.one lam)) (K.mul (K.neg K.one) (K.neg lam)) = K.one
    simp only [FieldData.sub, K.one_mul, f_neg_mul_neg, K.add_assoc, K.add_neg, f_add_zero]
  · constructor
    · intro h
      have h1 : K.one = K.zero := congrArg Mat2.b h
      exact K.zero_ne_one h1.symm
    · simp only [hypergeomLS, Mat2.sub, Mat2.add, Mat2.neg, Mat2.id, Mat2.mul, Mat2.zero,
        K.add_neg, f_neg_zero, f_add_zero, K.zero_add, f_zero_mul, f_mul_zero]
  · constructor
    · intro h
      have h1 : lam = K.zero := congrArg Mat2.c h
      exact hlam h1
    · simp only [hypergeomLS, Mat2.sub, Mat2.add, Mat2.neg, Mat2.id, Mat2.mul, Mat2.zero,
        K.add_neg, f_neg_zero, f_add_zero, K.zero_add, f_zero_mul, f_mul_zero]
  · rintro ⟨x, y, α, β, hne, h0a, h0b, h1a, h1b⟩
    simp only [hypergeomLS, K.one_mul, f_zero_mul, K.zero_add, f_add_zero] at h0a h0b h1a h1b
    rcases hne with hx | hy
    · have hβ : K.mul (K.sub β K.one) x = K.zero := by
        simp only [FieldData.sub, f_right_distrib, f_neg_mul, K.one_mul, ← h1a, K.add_neg]
      have hβ1 : β = K.one := f_sub_eq_zero K (by
        rw [K.mul_comm] at hβ; exact f_mul_eq_zero K hβ hx)
      rw [hβ1, K.one_mul] at h1b
      have hlamx : K.mul lam x = K.zero := by
        have h1 := congrArg (fun t => K.add t (K.neg y)) h1b
        rw [K.add_assoc, K.add_neg, f_add_zero] at h1
        exact h1
      exact hx (f_mul_eq_zero K hlamx hlam)
    · have hα : K.mul (K.sub α K.one) y = K.zero := by
        simp only [FieldData.sub, f_right_distrib, f_neg_mul, K.one_mul, ← h0b, K.add_neg]
      have hα1 : α = K.one := f_sub_eq_zero K (by
        rw [K.mul_comm] at hα; exact f_mul_eq_zero K hα hy)
      rw [hα1, K.one_mul] at h0a
      have hyz : y = K.zero := f_add_left_cancel K (by rw [h0a, f_add_zero])
      exact hy hyz

/-! ### Part 2: `SameLocalMonodromyAt01` for all `lam, mu ≠ 0` -/

private def gl2Id (K : FieldData) : GL2 K where
  mat := Mat2.id K
  inv := Mat2.id K
  mul_inv := mat2_id_mul K (Mat2.id K)
  inv_mul := mat2_id_mul K (Mat2.id K)

private theorem part2 (K : FieldData) (lam mu : K.Carrier) (hlam : lam ≠ K.zero) (hmu : mu ≠ K.zero) :
    SameLocalMonodromyAt01 (hypergeomLS K lam) (hypergeomLS K mu) := by
  constructor
  · refine ⟨gl2Id K, ?_⟩
    simp only [gl2Id, mat2_id_mul, mat2_mul_id]
    rfl
  · let r := K.mul mu (K.inv lam)
    let rinv := K.mul lam (K.inv mu)
    have hrr : K.mul r rinv = K.one := by
      simp only [r, rinv]
      calc K.mul (K.mul mu (K.inv lam)) (K.mul lam (K.inv mu))
          = K.mul mu (K.mul (K.mul (K.inv lam) lam) (K.inv mu)) := by
              rw [K.mul_assoc mu, ← K.mul_assoc (K.inv lam)]
        _ = K.mul mu (K.inv mu) := by rw [f_inv_mul_cancel K hlam, K.one_mul]
        _ = K.one := K.mul_inv_cancel mu hmu
    let P : GL2 K := {
      mat := ⟨K.one, K.zero, K.zero, r⟩
      inv := ⟨K.one, K.zero, K.zero, rinv⟩
      mul_inv := by
        simp only [Mat2.mul, Mat2.id, K.one_mul, f_mul_zero, f_zero_mul, f_add_zero, K.zero_add, hrr]
      inv_mul := by
        simp only [Mat2.mul, Mat2.id, K.one_mul, f_mul_zero, f_zero_mul, f_add_zero, K.zero_add]
        rw [K.mul_comm rinv r, hrr]
    }
    refine ⟨P, ?_⟩
    simp only [P, hypergeomLS, Mat2.mul, K.one_mul, f_mul_one, f_mul_zero, f_zero_mul, f_add_zero, K.zero_add, hrr]
    congr 1
    simp only [r, K.mul_assoc, f_inv_mul_cancel K hlam, f_mul_one]

/-! ### Part 3: `GlobalIso (hypergeomLS K lam) (hypergeomLS K mu) ↔ lam = mu` -/

private theorem part3 (K : FieldData) (lam mu : K.Carrier) :
    GlobalIso (hypergeomLS K lam) (hypergeomLS K mu) ↔ lam = mu := by
  constructor
  · rintro ⟨P, h0, h1⟩
    have h01 : Mat2.mul (Mat2.mul P.mat (Mat2.mul (hypergeomLS K lam).M0.mat (hypergeomLS K lam).M1.mat)) P.inv =
        Mat2.mul (hypergeomLS K mu).M0.mat (hypergeomLS K mu).M1.mat := by
      rw [← h0, ← h1]
      calc Mat2.mul (Mat2.mul P.mat (Mat2.mul (hypergeomLS K lam).M0.mat (hypergeomLS K lam).M1.mat)) P.inv
          = Mat2.mul (Mat2.mul P.mat (hypergeomLS K lam).M0.mat)
              (Mat2.mul (Mat2.id K) (Mat2.mul (hypergeomLS K lam).M1.mat P.inv)) := by
              rw [mat2_id_mul, mat2_mul_assoc, mat2_mul_assoc, mat2_mul_assoc]
        _ = Mat2.mul (Mat2.mul (Mat2.mul P.mat (hypergeomLS K lam).M0.mat) P.inv)
              (Mat2.mul (Mat2.mul P.mat (hypergeomLS K lam).M1.mat) P.inv) := by
              rw [← P.inv_mul]
              simp only [mat2_mul_assoc]
    have htr := congrArg Mat2.tr h01
    rw [mat2_tr_conj] at htr
    simp only [hypergeomLS, Mat2.mul, Mat2.tr, K.one_mul, f_zero_mul, K.zero_add] at htr
    -- htr : (1 + lam) + 1 = (1 + mu) + 1
    have h2 := f_add_right_cancel K htr
    exact f_add_left_cancel K h2
  · rintro rfl
    refine ⟨gl2Id K, ?_, ?_⟩
    · simp only [gl2Id, mat2_id_mul, mat2_mul_id]
    · simp only [gl2Id, mat2_id_mul, mat2_mul_id]

/-! ### Part 4: Characteristic polynomial of `Minf` at `katzParam K χ` -/

private theorem part4 (K : FieldData) (χ t : K.Carrier) (hχ : χ ≠ K.zero) :
    CharPolyEval K (hypergeomLS K (katzParam K χ)).Minf.mat t =
    K.mul (K.sub t χ) (K.sub t (K.inv χ)) := by
  have htr : (hypergeomLS K (katzParam K χ)).Minf.mat.tr = K.add χ (K.inv χ) := by
    simp only [hypergeomLS, Mat2.tr, katzParam, FieldData.sub]
    rw [← K.add_assoc K.one K.one, K.add_comm (K.add K.one K.one), K.add_assoc,
        f_neg_add, f_add_zero]
  have hdet : (hypergeomLS K (katzParam K χ)).Minf.mat.det = K.one := by
    simp only [hypergeomLS, Mat2.det, FieldData.sub, K.one_mul, f_neg_mul_neg,
        K.add_assoc, K.add_neg, f_add_zero]
  simp only [CharPolyEval, htr, hdet, FieldData.sub, K.left_distrib, f_right_distrib,
      f_mul_neg, f_neg_mul, f_neg_add_dist, f_neg_neg, K.mul_inv_cancel χ hχ]
  rw [K.mul_comm t (K.inv χ), K.add_assoc, K.add_assoc,
      K.add_comm (K.neg (K.mul (K.inv χ) t)) K.one, ← K.add_assoc]

/-! ### Part 5: `GlobalIso` for Katz parameters `χ₁, χ₂` -/

private theorem part5 (K : FieldData) (χ₁ χ₂ : K.Carrier) (h₁ : χ₁ ≠ K.zero) (h₂ : χ₂ ≠ K.zero) :
    GlobalIso (hypergeomLS K (katzParam K χ₁)) (hypergeomLS K (katzParam K χ₂)) ↔
      χ₁ = χ₂ ∨ χ₁ = K.inv χ₂ := by
  rw [part3]
  constructor
  · intro h
    simp only [katzParam, FieldData.sub] at h
    have hsum : K.add χ₁ (K.inv χ₁) = K.add χ₂ (K.inv χ₂) := f_add_right_cancel K h
    -- Multiply by χ₁ * χ₂: χ₁^2 * χ₂ + χ₂ = χ₁ * χ₂^2 + χ₁
    -- i.e. (χ₁ - χ₂) * (χ₁ * χ₂ - 1) = 0
    have hprod : K.mul (K.sub χ₁ χ₂) (K.sub (K.mul χ₁ χ₂) K.one) = K.zero := by
      have hm := congrArg (K.mul (K.mul χ₁ χ₂)) hsum
      rw [K.left_distrib, K.left_distrib] at hm
      have hL1 : K.mul (K.mul χ₁ χ₂) (K.inv χ₁) = χ₂ := by
        rw [K.mul_comm χ₁ χ₂, K.mul_assoc, K.mul_inv_cancel χ₁ h₁, f_mul_one]
      have hR1 : K.mul (K.mul χ₁ χ₂) (K.inv χ₂) = χ₁ := by
        rw [K.mul_assoc, K.mul_inv_cancel χ₂ h₂, f_mul_one]
      rw [hL1, hR1] at hm
      have hdiff : K.sub (K.add (K.mul (K.mul χ₁ χ₂) χ₁) χ₂) (K.add (K.mul (K.mul χ₁ χ₂) χ₂) χ₁) = K.zero := by
        rw [hm]; exact K.add_neg _
      have hexp : K.mul (K.sub χ₁ χ₂) (K.sub (K.mul χ₁ χ₂) K.one) =
          K.sub (K.add (K.mul (K.mul χ₁ χ₂) χ₁) χ₂) (K.add (K.mul (K.mul χ₁ χ₂) χ₂) χ₁) := by
        simp only [FieldData.sub]
        rw [f_right_distrib, K.left_distrib, K.left_distrib, f_mul_neg, f_mul_neg,
            f_neg_mul, f_neg_mul, f_neg_neg, f_mul_one, f_mul_one, f_neg_add_dist,
            K.mul_comm χ₁ (K.mul χ₁ χ₂), K.mul_comm χ₂ (K.mul χ₁ χ₂)]
        -- (A + -χ₁) + (-B + χ₂) = (A + χ₂) + (-B + -χ₁)
        rw [K.add_assoc, ← K.add_assoc (K.neg χ₁), K.add_comm (K.neg χ₁) (K.neg (K.mul (K.mul χ₁ χ₂) χ₂)),
            K.add_assoc (K.neg (K.mul (K.mul χ₁ χ₂) χ₂)), K.add_comm (K.neg χ₁) χ₂,
            ← K.add_assoc (K.neg (K.mul (K.mul χ₁ χ₂) χ₂)),
            K.add_comm (K.neg (K.mul (K.mul χ₁ χ₂) χ₂)) χ₂,
            K.add_assoc χ₂, ← K.add_assoc]
      rw [hexp, hdiff]
    -- Wait: to split `a * b = 0 → a = 0 ∨ b = 0` without Classical.em?
    -- Actually, we have `FieldData` without DecidableEq, so we DO need Classical.em for `χ₁ = χ₂ ∨ χ₁ ≠ χ₂`!
    by_cases heq : χ₁ = χ₂
    · exact Or.inl heq
    · right
      have hne : K.sub χ₁ χ₂ ≠ K.zero := fun h0 => heq (f_sub_eq_zero K h0)
      have h1 : K.sub (K.mul χ₁ χ₂) K.one = K.zero := f_mul_eq_zero K hprod hne
      have hmul1 : K.mul χ₁ χ₂ = K.one := f_sub_eq_zero K h1
      have hinv := congrArg (fun t => K.mul t (K.inv χ₂)) hmul1
      rw [K.mul_assoc, K.mul_inv_cancel χ₂ h₂, f_mul_one, K.one_mul] at hinv
      exact hinv
  · rintro (rfl | rfl)
    · rfl
    · have hinv_inv : K.inv (K.inv χ₂) = χ₂ := by
        have hne : K.inv χ₂ ≠ K.zero := fun h0 => by
          have h := K.mul_inv_cancel χ₂ h₂
          rw [h0, f_mul_zero] at h
          exact K.zero_ne_one h
        have h1 := K.mul_inv_cancel (K.inv χ₂) hne
        have h2 := congrArg (K.mul χ₂) h1
        rw [← K.mul_assoc, K.mul_inv_cancel χ₂ h₂, K.one_mul, f_mul_one] at h2
        exact h2
      simp only [katzParam, hinv_inv, K.add_comm]

/-! ### Part 6: `K_1 / K_2 ≃ (M_2(K), +)` via `congK1Embed` -/

private theorem part6 (K : FieldData) (X Y : Mat2 K) :
    DualMat2.mul (congK1Embed K X) (congK1Embed K Y) = congK1Embed K (Mat2.add X Y) ∧
    DualMat2.mul (congK1Embed K X) (congK1Embed K (Mat2.neg X)) = DualMat2.id K := by
  constructor
  · simp only [DualMat2.mul, congK1Embed, mat2_id_mul, mat2_mul_id]
    congr 1
    cases X; cases Y; simp only [Mat2.add, K.add_comm]
  · simp only [DualMat2.mul, congK1Embed, DualMat2.id, mat2_id_mul, mat2_mul_id]
    congr 1
    cases X; simp only [Mat2.add, Mat2.neg, Mat2.zero, f_neg_add]

/-! ### Part 7: Laumon local-Fourier non-injectivity -/

private theorem part7 (K : FieldData)
    (h2 : ∃ lam mu : K.Carrier, lam ≠ K.zero ∧ mu ≠ K.zero ∧ lam ≠ mu)
    (GlobalP10Inf FormalDiscLS : Type)
    (fourier : TameLocalSystem K → GlobalP10Inf)
    (res : GlobalP10Inf → FormalDiscLS)
    (hfourier : ∀ E1 E2 : TameLocalSystem K, fourier E1 = fourier E2 → GlobalIso E1 E2)
    (hres : ∀ E1 E2 : TameLocalSystem K,
      SameLocalMonodromyAt01 E1 E2 → res (fourier E1) = res (fourier E2)) :
    ∃ X1 X2 : GlobalP10Inf, X1 ≠ X2 ∧ res X1 = res X2 := by
  rcases h2 with ⟨lam, mu, hlam, hmu, hne⟩
  refine ⟨fourier (hypergeomLS K lam), fourier (hypergeomLS K mu), ?_, ?_⟩
  · intro heq
    exact hne ((part3 K lam mu).mp (hfourier _ _ heq))
  · exact hres _ _ (part2 K lam mu hlam hmu)

/-! ### Part 8: Concrete finite-field witness over `F7` -/

private theorem part8 :
    IsIrreduciblePair F7 (hypergeomLS F7 (katzParam F7 ⟨2, by decide⟩)).M0.mat
      (hypergeomLS F7 (katzParam F7 ⟨2, by decide⟩)).M1.mat ∧
    IsIrreduciblePair F7 (hypergeomLS F7 (katzParam F7 ⟨3, by decide⟩)).M0.mat
      (hypergeomLS F7 (katzParam F7 ⟨3, by decide⟩)).M1.mat ∧
    SameLocalMonodromyAt01 (hypergeomLS F7 (katzParam F7 ⟨2, by decide⟩))
      (hypergeomLS F7 (katzParam F7 ⟨3, by decide⟩)) ∧
    ¬ GlobalIso (hypergeomLS F7 (katzParam F7 ⟨2, by decide⟩))
      (hypergeomLS F7 (katzParam F7 ⟨3, by decide⟩)) := by
  have hk2 : katzParam F7 ⟨2, by decide⟩ ≠ F7.zero := fun h => by cases h
  have hk3 : katzParam F7 ⟨3, by decide⟩ ≠ F7.zero := fun h => by cases h
  have hne : katzParam F7 ⟨2, by decide⟩ ≠ katzParam F7 ⟨3, by decide⟩ := fun h => by cases h
  refine ⟨(part1 F7 _ hk2).2.2.2.2.2, (part1 F7 _ hk3).2.2.2.2.2,
    part2 F7 _ _ hk2 hk3, fun h => hne ((part3 F7 _ _).mp h)⟩

end OMA.S_mo_459341.Proof

theorem OMA.solution : type_of% @OMA.S_mo_459341.main :=
  ⟨OMA.S_mo_459341.Proof.part1,
   OMA.S_mo_459341.Proof.part2,
   OMA.S_mo_459341.Proof.part3,
   OMA.S_mo_459341.Proof.part4,
   OMA.S_mo_459341.Proof.part5,
   OMA.S_mo_459341.Proof.part6,
   OMA.S_mo_459341.Proof.part7,
   OMA.S_mo_459341.Proof.part8⟩
