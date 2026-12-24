import OMAStatements.S_mo_331303

namespace OMA.P_mo_331303

open OMA.S_mo_331303

/-! ### Part 1: Crystallographic restriction for rank-2 generalized Cartan matrices -/

private def chebU (t : Int) : Nat → Int
  | 0 => 0
  | 1 => 1
  | k + 2 => t * chebU t (k + 1) - chebU t k

private theorem chebU_step_and_pos (t : Int) (ht : t ≥ 2) :
    ∀ k : Nat, chebU t (k + 1) ≥ chebU t k + 1 ∧ chebU t (k + 1) ≥ 1 := by
  intro k
  induction k with
  | zero =>
    change (1 : Int) ≥ 0 + 1 ∧ (1 : Int) ≥ 1
    exact ⟨by omega, by omega⟩
  | succ m ih =>
    rcases ih with ⟨hstep, hpos⟩
    have hmul : t * chebU t (m + 1) ≥ 2 * chebU t (m + 1) := by
      have hnn : (t - 2) * chebU t (m + 1) ≥ 0 := Int.mul_nonneg (by omega) (by omega)
      have hsub : (t - 2) * chebU t (m + 1) = t * chebU t (m + 1) - 2 * chebU t (m + 1) :=
        Int.sub_mul t 2 (chebU t (m + 1))
      omega
    change t * chebU t (m + 1) - chebU t m ≥ chebU t (m + 1) + 1 ∧
      t * chebU t (m + 1) - chebU t m ≥ 1
    exact ⟨by omega, by omega⟩

private theorem chebU_pos (t : Int) (ht : t ≥ 2) (k : Nat) : chebU t (k + 1) ≥ 1 :=
  (chebU_step_and_pos t ht k).2

private theorem matPowZ_cartanRot_eq (a b : Nat) :
    ∀ k : Nat,
      matPowZ (cartanRot a b) (k + 1) =
        ⟨chebU ((a * b : Int) - 2) (k + 1) * ((a * b : Int) - 1) - chebU ((a * b : Int) - 2) k,
         -(chebU ((a * b : Int) - 2) (k + 1) * (a : Int)),
         chebU ((a * b : Int) - 2) (k + 1) * (b : Int),
         -(chebU ((a * b : Int) - 2) (k + 1)) - chebU ((a * b : Int) - 2) k⟩ := by
  intro k
  induction k with
  | zero =>
    dsimp [matPowZ, matMulZ, matIdZ, cartanRot, cartanS1, cartanS2, chebU]
    refine congr (congr (congr (congrArg Mat2Z.mk ?_) ?_) ?_) ?_ <;> omega
  | succ m ih =>
    change matMulZ (matPowZ (cartanRot a b) (m + 1)) (cartanRot a b) = _
    rw [ih]
    let t : Int := (a * b : Int) - 2
    let u1 : Int := chebU t (m + 1)
    let u0 : Int := chebU t m
    change matMulZ ⟨u1 * ((a : Int) * (b : Int) - 1) - u0, -(u1 * (a : Int)), u1 * (b : Int), -u1 - u0⟩ (cartanRot a b) =
      ⟨(t * u1 - u0) * ((a : Int) * (b : Int) - 1) - u1, -((t * u1 - u0) * (a : Int)),
       (t * u1 - u0) * (b : Int), -(t * u1 - u0) - u1⟩
    dsimp [matMulZ, cartanRot, cartanS1, cartanS2]
    have hab : (a : Int) * (b : Int) = t + 2 := by omega
    have h_a11 :
        (u1 * ((a : Int) * (b : Int) - 1) - u0) * (-1 * 1 + (a : Int) * (b : Int)) +
          -(u1 * (a : Int)) * (0 * 1 + 1 * (b : Int)) =
        (t * u1 - u0) * ((a : Int) * (b : Int) - 1) - u1 := by
      have h1 : (-1 * 1 + (a : Int) * (b : Int)) = t + 1 := by omega
      have h2 : ((a : Int) * (b : Int) - 1) = t + 1 := by omega
      have h3 : (0 * 1 + 1 * (b : Int)) = (b : Int) := by omega
      rw [h1, h2, h3]
      have hterm1 : (u1 * (t + 1)) * (t + 1) = (t * u1) * (t + 1) + u1 * (t + 1) := by
        rw [Int.mul_assoc, show (t + 1) * (t + 1) = t * (t + 1) + (t + 1) by rw [Int.add_mul, Int.one_mul]]
        rw [Int.mul_add, ← Int.mul_assoc, Int.mul_comm u1 t]
      have hterm2 : u1 * (t + 1) - u1 * (t + 2) = -u1 := by
        rw [Int.mul_add, Int.mul_add, Int.mul_one]
        have h2u : u1 * 2 = u1 + u1 := by rw [show (2 : Int) = 1 + 1 from rfl, Int.mul_add, Int.mul_one]
        omega
      calc (u1 * (t + 1) - u0) * (t + 1) + -(u1 * (a : Int)) * (b : Int)
          = (u1 * (t + 1)) * (t + 1) - u0 * (t + 1) - u1 * ((a : Int) * (b : Int)) := by
              rw [Int.sub_mul, Int.neg_mul, Int.mul_assoc u1 (a : Int) (b : Int)]; omega
        _ = ((t * u1) * (t + 1) + u1 * (t + 1)) - u0 * (t + 1) - u1 * (t + 2) := by
              rw [hterm1, hab]
        _ = (t * u1) * (t + 1) - u0 * (t + 1) - u1 := by omega
        _ = (t * u1 - u0) * (t + 1) - u1 := by rw [← Int.sub_mul (t * u1) u0 (t + 1)]
    have h_a12 :
        (u1 * ((a : Int) * (b : Int) - 1) - u0) * (-1 * 0 + (a : Int) * -1) +
          -(u1 * (a : Int)) * (0 * 0 + 1 * -1) =
        -((t * u1 - u0) * (a : Int)) := by
      have h1 : (-1 * 0 + (a : Int) * -1) = -(a : Int) := by omega
      have h2 : (0 * 0 + 1 * -1) = -1 := by omega
      have h3 : ((a : Int) * (b : Int) - 1) = t + 1 := by omega
      rw [h1, h2, h3]
      calc (u1 * (t + 1) - u0) * -(a : Int) + -(u1 * (a : Int)) * -1
          = -((u1 * (t + 1) - u0) * (a : Int)) + u1 * (a : Int) := by
              rw [Int.mul_neg, Int.neg_mul_neg, Int.mul_one]
        _ = -((u1 * t + u1 - u0) * (a : Int)) + u1 * (a : Int) := by
              rw [Int.mul_add, Int.mul_one]
        _ = -((u1 * t - u0) * (a : Int) + u1 * (a : Int)) + u1 * (a : Int) := by
              have : u1 * t + u1 - u0 = (u1 * t - u0) + u1 := by omega
              rw [this, Int.add_mul]
        _ = -((t * u1 - u0) * (a : Int)) := by
              rw [Int.mul_comm u1 t]; omega
    have h_a21 :
        u1 * (b : Int) * (-1 * 1 + (a : Int) * (b : Int)) +
          (-u1 - u0) * (0 * 1 + 1 * (b : Int)) =
        (t * u1 - u0) * (b : Int) := by
      have h1 : (-1 * 1 + (a : Int) * (b : Int)) = t + 1 := by omega
      have h2 : (0 * 1 + 1 * (b : Int)) = (b : Int) := by omega
      rw [h1, h2]
      calc u1 * (b : Int) * (t + 1) + (-u1 - u0) * (b : Int)
          = (u1 * (t + 1)) * (b : Int) + (-u1 - u0) * (b : Int) := by
              rw [Int.mul_right_comm]
        _ = (u1 * (t + 1) + (-u1 - u0)) * (b : Int) := by rw [← Int.add_mul]
        _ = (t * u1 - u0) * (b : Int) := by
              rw [Int.mul_add, Int.mul_one, Int.mul_comm u1 t]
              have : t * u1 + u1 + (-u1 - u0) = t * u1 - u0 := by omega
              rw [this]
    have h_a22 :
        u1 * (b : Int) * (-1 * 0 + (a : Int) * -1) +
          (-u1 - u0) * (0 * 0 + 1 * -1) =
        -(t * u1 - u0) - u1 := by
      have h1 : (-1 * 0 + (a : Int) * -1) = -(a : Int) := by omega
      have h2 : (0 * 0 + 1 * -1) = -1 := by omega
      rw [h1, h2]
      calc u1 * (b : Int) * -(a : Int) + (-u1 - u0) * -1
          = -(u1 * ((a : Int) * (b : Int))) + (u1 + u0) := by
              rw [Int.mul_neg, Int.mul_assoc, Int.mul_comm (b : Int) (a : Int)]
              have : (-u1 - u0) * -1 = u1 + u0 := by omega
              rw [this]
        _ = -(u1 * (t + 2)) + (u1 + u0) := by rw [hab]
        _ = -(t * u1 - u0) - u1 := by
              rw [Int.mul_add, Int.mul_comm u1 t]
              have h2u : u1 * 2 = u1 + u1 := by rw [show (2 : Int) = 1 + 1 from rfl, Int.mul_add, Int.mul_one]
              omega
    exact congr (congr (congr (congrArg Mat2Z.mk h_a11) h_a12) h_a21) h_a22

private theorem cartan_s1_sq (a : Nat) : matPowZ (cartanS1 a) 2 = matIdZ := by
  dsimp [matPowZ, matMulZ, matIdZ, cartanS1]
  refine congr (congr (congr (congrArg Mat2Z.mk ?_) ?_) ?_) ?_ <;> omega

private theorem cartan_s2_sq (b : Nat) : matPowZ (cartanS2 b) 2 = matIdZ := by
  dsimp [matPowZ, matMulZ, matIdZ, cartanS2]
  refine congr (congr (congr (congrArg Mat2Z.mk ?_) ?_) ?_) ?_ <;> omega

private theorem cartan_rot_ab0 (a b : Nat) (hgc : a = 0 ↔ b = 0) (h : a * b = 0) :
    matPowZ (cartanRot a b) 2 = matIdZ := by
  have hcase : a = 0 ∨ b = 0 := Nat.mul_eq_zero.mp h
  rcases hcase with ha | hb
  · have hb : b = 0 := hgc.mp ha
    subst ha; subst hb; rfl
  · have ha : a = 0 := hgc.mpr hb
    subst ha; subst hb; rfl

private theorem matMulZ_id_left (M : Mat2Z) : matMulZ matIdZ M = M := by
  rcases M with ⟨a11, a12, a21, a22⟩
  dsimp [matMulZ, matIdZ]
  refine congr (congr (congr (congrArg Mat2Z.mk ?_) ?_) ?_) ?_ <;> omega

private theorem cartan_rot_inf (a b : Nat) (h : a * b ≥ 4) (k : Nat) (hk : k ≥ 1) :
    matPowZ (cartanRot a b) k ≠ matIdZ := by
  cases k with
  | zero => omega
  | succ m =>
    intro heq
    rw [matPowZ_cartanRot_eq] at heq
    have ha21 := congrArg Mat2Z.a21 heq
    change chebU ((a * b : Int) - 2) (m + 1) * (b : Int) = 0 at ha21
    have ht : (a * b : Int) - 2 ≥ 2 := by
      have : (a * b : Int) ≥ 4 := Int.ofNat_le.mpr h
      omega
    have hu : chebU ((a * b : Int) - 2) (m + 1) ≥ 1 := chebU_pos _ ht m
    have hb : (b : Int) ≥ 1 := by
      cases b with
      | zero => simp at h
      | succ b1 => omega
    have hpos : chebU ((a * b : Int) - 2) (m + 1) * (b : Int) ≥ 1 :=
      Int.mul_le_mul hu hb (by omega) (by omega)
    omega

private theorem part1_crystallographic :
    ∀ a b : Nat, (a = 0 ↔ b = 0) →
      matPowZ (cartanS1 a) 2 = matIdZ ∧
      matPowZ (cartanS2 b) 2 = matIdZ ∧
      (a * b = 0 → matPowZ (cartanRot a b) 2 = matIdZ) ∧
      (a * b = 1 → matPowZ (cartanRot a b) 3 = matIdZ ∧ cartanRot a b ≠ matIdZ) ∧
      (a * b = 2 → matPowZ (cartanRot a b) 4 = matIdZ ∧ matPowZ (cartanRot a b) 2 ≠ matIdZ) ∧
      (a * b = 3 → matPowZ (cartanRot a b) 6 = matIdZ ∧
        matPowZ (cartanRot a b) 2 ≠ matIdZ ∧ matPowZ (cartanRot a b) 3 ≠ matIdZ) ∧
      (a * b ≥ 4 → ∀ k : Nat, k ≥ 1 → matPowZ (cartanRot a b) k ≠ matIdZ) ∧
      ¬ (matPowZ (cartanRot a b) 5 = matIdZ ∧ cartanRot a b ≠ matIdZ) := by
  intro a b hgc
  have h1 : a * b = 1 → a = 1 ∧ b = 1 := by
    intro h
    cases a with
    | zero => simp at h
    | succ a1 =>
      cases a1 with
      | zero => simp at h; exact ⟨rfl, h⟩
      | succ a2 =>
        cases b with
        | zero => simp at h
        | succ b1 =>
          have hge := Nat.mul_le_mul (show 2 ≤ a2 + 2 by omega) (show 1 ≤ b1 + 1 by omega)
          change (a2 + 2) * (b1 + 1) = 1 at h
          omega
  have h2 : a * b = 2 → (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) := by
    intro h
    cases a with
    | zero => simp at h
    | succ a1 =>
      cases a1 with
      | zero => simp at h; exact Or.inl ⟨rfl, h⟩
      | succ a2 =>
        cases a2 with
        | zero =>
          cases b with
          | zero => simp at h
          | succ b1 =>
            cases b1 with
            | zero => exact Or.inr ⟨rfl, rfl⟩
            | succ b2 => change 2 * (b2 + 2) = 2 at h; omega
        | succ a3 =>
          cases b with
          | zero => simp at h
          | succ b1 =>
            have hge := Nat.mul_le_mul (show 3 ≤ a3 + 3 by omega) (show 1 ≤ b1 + 1 by omega)
            change (a3 + 3) * (b1 + 1) = 2 at h
            omega
  have h3 : a * b = 3 → (a = 1 ∧ b = 3) ∨ (a = 3 ∧ b = 1) := by
    intro h
    cases a with
    | zero => simp at h
    | succ a1 =>
      cases a1 with
      | zero => simp at h; exact Or.inl ⟨rfl, h⟩
      | succ a2 =>
        cases a2 with
        | zero =>
          cases b with
          | zero => simp at h
          | succ b1 =>
            cases b1 with
            | zero => simp at h
            | succ b2 => change 2 * (b2 + 2) = 3 at h; omega
        | succ a3 =>
          cases a3 with
          | zero =>
            cases b with
            | zero => simp at h
            | succ b1 =>
              cases b1 with
              | zero => exact Or.inr ⟨rfl, rfl⟩
              | succ b2 => change 3 * (b2 + 2) = 3 at h; omega
          | succ a4 =>
            cases b with
            | zero => simp at h
            | succ b1 =>
              have hge := Nat.mul_le_mul (show 4 ≤ a4 + 4 by omega) (show 1 ≤ b1 + 1 by omega)
              change (a4 + 4) * (b1 + 1) = 3 at h
              omega
  refine ⟨cartan_s1_sq a, cartan_s2_sq b, cartan_rot_ab0 a b hgc, ?_, ?_, ?_, cartan_rot_inf a b, ?_⟩
  · intro hab
    rcases h1 hab with ⟨rfl, rfl⟩
    decide
  · intro hab
    rcases h2 hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  · intro hab
    rcases h3 hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  · rintro ⟨h5, hne⟩
    by_cases h0 : a * b = 0
    · have hsq := cartan_rot_ab0 a b hgc h0
      have h5eq : matPowZ (cartanRot a b) 5 = cartanRot a b := by
        change matMulZ (matMulZ (matMulZ (matPowZ (cartanRot a b) 2) (cartanRot a b)) (cartanRot a b)) (cartanRot a b) = cartanRot a b
        rw [hsq, matMulZ_id_left]
        have h2eq : matMulZ (cartanRot a b) (cartanRot a b) = matIdZ := by
          have := hsq
          change matMulZ (matMulZ matIdZ (cartanRot a b)) (cartanRot a b) = matIdZ at this
          rw [matMulZ_id_left] at this
          exact this
        rw [h2eq, matMulZ_id_left]
      exact hne (h5eq.symm.trans h5)
    · by_cases h1c : a * b = 1
      · rcases h1 h1c with ⟨rfl, rfl⟩; exact absurd h5 (by decide)
      · by_cases h2c : a * b = 2
        · rcases h2 h2c with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact absurd h5 (by decide)
        · by_cases h3c : a * b = 3
          · rcases h3 h3c with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact absurd h5 (by decide)
          · exact cartan_rot_inf a b (by omega) 5 (by omega) h5

/-! ### Part 2: Non-crystallographic realization of I2(5) over Z[phi] -/

private def repI25Val : I25 → Mat2ZPhi
  | .e => ⟨⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩⟩
  | .s1 => ⟨⟨-1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨1, 0⟩⟩
  | .s2 => ⟨⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨-1, 0⟩⟩
  | .s12 => ⟨⟨0, 1⟩, ⟨0, -1⟩, ⟨0, 1⟩, ⟨-1, 0⟩⟩
  | .s21 => ⟨⟨-1, 0⟩, ⟨0, 1⟩, ⟨0, -1⟩, ⟨0, 1⟩⟩
  | .s121 => ⟨⟨0, -1⟩, ⟨1, 0⟩, ⟨0, -1⟩, ⟨0, 1⟩⟩
  | .s212 => ⟨⟨0, 1⟩, ⟨0, -1⟩, ⟨1, 0⟩, ⟨0, -1⟩⟩
  | .s1212 => ⟨⟨0, 0⟩, ⟨-1, 0⟩, ⟨1, 0⟩, ⟨0, -1⟩⟩
  | .s2121 => ⟨⟨0, -1⟩, ⟨1, 0⟩, ⟨-1, 0⟩, ⟨0, 0⟩⟩
  | .w0 => ⟨⟨0, 0⟩, ⟨-1, 0⟩, ⟨-1, 0⟩, ⟨0, 0⟩⟩

private theorem repI25_eq_val (u : I25) : repI25 u = repI25Val u := by
  cases u <;> rfl

private theorem part2_i25 :
    ZPhi.mul ZPhi.phi ZPhi.phi = ZPhi.add ZPhi.phi ZPhi.one ∧
    (∀ n : Int, ZPhi.phi ≠ ZPhi.ofInt n) ∧
    (∀ u v : I25, repI25 (mulI25 u v) = matMulZPhi (repI25 u) (repI25 v)) ∧
    (∀ u v : I25, repI25 u = repI25 v → u = v) ∧
    matPowZPhi i25S1 2 = matIdZPhi ∧
    matPowZPhi i25S2 2 = matIdZPhi ∧
    matPowZPhi i25Rot 5 = matIdZPhi ∧
    matPowZPhi i25Rot 1 ≠ matIdZPhi ∧
    matPowZPhi i25Rot 2 ≠ matIdZPhi ∧
    matPowZPhi i25Rot 3 ≠ matIdZPhi ∧
    matPowZPhi i25Rot 4 ≠ matIdZPhi := by
  refine ⟨rfl, ?_, ?_, ?_, rfl, rfl, rfl, by decide, by decide, by decide, by decide⟩
  · intro n h
    cases h
  · intro u v
    rw [repI25_eq_val, repI25_eq_val, repI25_eq_val]
    cases u <;> cases v <;> rfl
  · intro u v h
    rw [repI25_eq_val, repI25_eq_val] at h
    cases u <;> cases v <;> first | rfl | cases h

/-! ### Part 3: Kostant-Kumar equivariant cohomology ring H*_T(I2(5)) -/

private theorem zphi_add_assoc (x y z : ZPhi) :
    ZPhi.add (ZPhi.add x y) z = ZPhi.add x (ZPhi.add y z) := by
  rcases x with ⟨a1, b1⟩; rcases y with ⟨a2, b2⟩; rcases z with ⟨a3, b3⟩
  dsimp [ZPhi.add]; exact congrArg₂ ZPhi.mk (by omega) (by omega)

private theorem zphi_add_zero (x : ZPhi) : ZPhi.add x ZPhi.zero = x := by
  rcases x with ⟨a1, b1⟩
  dsimp [ZPhi.add, ZPhi.zero]; exact congrArg₂ ZPhi.mk (by omega) (by omega)

private theorem zphi_zero_add (x : ZPhi) : ZPhi.add ZPhi.zero x = x := by
  rcases x with ⟨a1, b1⟩
  dsimp [ZPhi.add, ZPhi.zero]; exact congrArg₂ ZPhi.mk (by omega) (by omega)

private theorem zphi_mul_zero (x : ZPhi) : ZPhi.mul x ZPhi.zero = ZPhi.zero := by
  rcases x with ⟨a1, b1⟩
  dsimp [ZPhi.mul, ZPhi.zero]; exact congrArg₂ ZPhi.mk (by simp) (by simp)

private theorem zphi_zero_mul (x : ZPhi) : ZPhi.mul ZPhi.zero x = ZPhi.zero := by
  rcases x with ⟨a1, b1⟩
  dsimp [ZPhi.mul, ZPhi.zero]; exact congrArg₂ ZPhi.mk (by simp) (by simp)

private theorem zphi_mul_comm (x y : ZPhi) : ZPhi.mul x y = ZPhi.mul y x := by
  rcases x with ⟨a1, b1⟩; rcases y with ⟨a2, b2⟩
  dsimp [ZPhi.mul]
  refine congrArg₂ ZPhi.mk ?_ ?_
  · rw [Int.mul_comm a1 a2, Int.mul_comm b1 b2]
  · rw [Int.mul_comm a1 b2, Int.mul_comm b1 a2, Int.mul_comm b1 b2]; omega

private theorem zphi_add_mul (x y z : ZPhi) :
    ZPhi.mul (ZPhi.add x y) z = ZPhi.add (ZPhi.mul x z) (ZPhi.mul y z) := by
  rcases x with ⟨a1, b1⟩; rcases y with ⟨a2, b2⟩; rcases z with ⟨a3, b3⟩
  dsimp [ZPhi.mul, ZPhi.add]
  refine congrArg₂ ZPhi.mk ?_ ?_
  · rw [Int.add_mul, Int.add_mul]; omega
  · rw [Int.add_mul, Int.add_mul, Int.add_mul]; omega

private theorem zphi_mul_add (x y z : ZPhi) :
    ZPhi.mul x (ZPhi.add y z) = ZPhi.add (ZPhi.mul x y) (ZPhi.mul x z) := by
  rw [zphi_mul_comm, zphi_add_mul, zphi_mul_comm y x, zphi_mul_comm z x]

private theorem zphi_sub_eq_sub_imp {x y z : ZPhi} (h : ZPhi.sub x z = ZPhi.sub y z) : x = y := by
  rcases x with ⟨a1, b1⟩; rcases y with ⟨a2, b2⟩; rcases z with ⟨a3, b3⟩
  dsimp [ZPhi.sub] at h
  injection h with h1 h2
  exact congrArg₂ ZPhi.mk (by omega) (by omega)

private theorem sumNat_congr (n : Nat) (f g : Nat → ZPhi) (h : ∀ k, k < n → f k = g k) :
    sumNat n f = sumNat n g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    unfold sumNat
    rw [ih (fun k hk => h k (Nat.lt_succ_of_lt hk)), h m (Nat.lt_succ_self m)]

private theorem sumNat_eq_zero (n : Nat) (f : Nat → ZPhi) (h : ∀ k, k < n → f k = ZPhi.zero) :
    sumNat n f = ZPhi.zero := by
  induction n with
  | zero => rfl
  | succ m ih =>
    unfold sumNat
    rw [ih (fun k hk => h k (Nat.lt_succ_of_lt hk)), h m (Nat.lt_succ_self m)]
    rfl

private theorem sumNat_add (n : Nat) (f g : Nat → ZPhi) :
    sumNat n (fun k => ZPhi.add (f k) (g k)) = ZPhi.add (sumNat n f) (sumNat n g) := by
  induction n with
  | zero => rfl
  | succ m ih =>
    unfold sumNat
    rw [ih]
    rcases sumNat m f with ⟨a1, b1⟩; rcases sumNat m g with ⟨a2, b2⟩
    rcases f m with ⟨a3, b3⟩; rcases g m with ⟨a4, b4⟩
    dsimp [ZPhi.add]
    exact congrArg₂ ZPhi.mk (by omega) (by omega)

private theorem sumNat_single (n k0 : Nat) (f : Nat → ZPhi) (h0 : ∀ k, k < n → k ≠ k0 → f k = ZPhi.zero) :
    sumNat n f = if k0 < n then f k0 else ZPhi.zero := by
  induction n with
  | zero => rfl
  | succ m ih =>
    unfold sumNat
    by_cases hkm : k0 = m
    · subst hkm
      have hprev : sumNat k0 f = ZPhi.zero :=
        sumNat_eq_zero k0 f (fun k hk => h0 k (Nat.lt_succ_of_lt hk) (by omega))
      rw [hprev, zphi_zero_add]
      have hlt : k0 < k0 + 1 := Nat.lt_succ_self k0
      simp only [hlt, ite_true]
    · have hfm : f m = ZPhi.zero := h0 m (Nat.lt_succ_self m) (fun heq => hkm heq.symm)
      rw [hfm, zphi_add_zero, ih (fun k hk hne => h0 k (Nat.lt_succ_of_lt hk) hne)]
      by_cases hlt : k0 < m
      · have hlt2 : k0 < m + 1 := Nat.lt_succ_of_lt hlt
        simp only [hlt, hlt2, ite_true]
      · have hlt2 : ¬ (k0 < m + 1) := by omega
        simp only [hlt, hlt2, ite_false]

private theorem polyMul_add_left (p1 p2 q : Poly2) :
    PolyEq (polyMul (polyAdd p1 p2) q) (polyAdd (polyMul p1 q) (polyMul p2 q)) := by
  intro i j
  unfold polyMul polyAdd
  have hinner : ∀ a, sumNat (j + 1) (fun b => ZPhi.mul (ZPhi.add (p1 a b) (p2 a b)) (q (i - a) (j - b))) =
      ZPhi.add (sumNat (j + 1) (fun b => ZPhi.mul (p1 a b) (q (i - a) (j - b))))
               (sumNat (j + 1) (fun b => ZPhi.mul (p2 a b) (q (i - a) (j - b)))) := by
    intro a
    rw [← sumNat_add]
    apply sumNat_congr; intro b _
    exact zphi_add_mul _ _ _
  rw [← sumNat_add]
  apply sumNat_congr; intro a _
  exact hinner a

private theorem polyMul_zero_left (q : Poly2) : PolyEq (polyMul polyZero q) polyZero := by
  intro i j
  unfold polyMul
  apply sumNat_eq_zero; intro a _
  apply sumNat_eq_zero; intro b _
  exact zphi_zero_mul _

private theorem polyMul_congr_left {p1 p2 q : Poly2} (hp : PolyEq p1 p2) :
    PolyEq (polyMul p1 q) (polyMul p2 q) := by
  intro i j
  unfold polyMul
  apply sumNat_congr; intro a _
  apply sumNat_congr; intro b _
  rw [hp a b]

private theorem polyMul_congr_right {p q1 q2 : Poly2} (hq : PolyEq q1 q2) :
    PolyEq (polyMul p q1) (polyMul p q2) := by
  intro i j
  unfold polyMul
  apply sumNat_congr; intro a _
  apply sumNat_congr; intro b _
  rw [hq (i - a) (j - b)]

private def monom (i0 j0 : Nat) (v : ZPhi) : Poly2 :=
  fun i j => if i == i0 && j == j0 then v else ZPhi.zero

private theorem polyMul_monom_left (i0 j0 : Nat) (v : ZPhi) (q : Poly2) (i j : Nat) :
    polyMul (monom i0 j0 v) q i j =
      if i0 ≤ i ∧ j0 ≤ j then ZPhi.mul v (q (i - i0) (j - j0)) else ZPhi.zero := by
  unfold polyMul
  rw [sumNat_single (i + 1) i0]
  · by_cases hi : i0 < i + 1
    · simp only [hi, ite_true]
      rw [sumNat_single (j + 1) j0]
      · by_cases hj : j0 < j + 1
        · simp only [hj, ite_true]
          have hle : i0 ≤ i ∧ j0 ≤ j := ⟨by omega, by omega⟩
          rw [if_pos hle]
          have hm : monom i0 j0 v i0 j0 = v := by
            unfold monom; simp
          rw [hm]
        · simp only [hj, ite_false]
          have hle : ¬ (i0 ≤ i ∧ j0 ≤ j) := by omega
          simp only [hle, ite_false]
      · intro b _ hne
        have hm : monom i0 j0 v i0 b = ZPhi.zero := by
          unfold monom
          have hbf : (b == j0) = false := beq_false_of_ne hne
          simp [hbf]
        rw [hm, zphi_zero_mul]
    · simp only [hi, ite_false]
      have hle : ¬ (i0 ≤ i ∧ j0 ≤ j) := by omega
      simp only [hle, ite_false]
  · intro a _ hne
    apply sumNat_eq_zero; intro b _
    have hm : monom i0 j0 v a b = ZPhi.zero := by
      unfold monom
      have haf : (a == i0) = false := beq_false_of_ne hne
      simp [haf]
    rw [hm, zphi_zero_mul]

private def evalSparse : List (Nat × Nat × ZPhi) → Poly2
  | [] => polyZero
  | (i0, j0, v) :: rest => polyAdd (monom i0 j0 v) (evalSparse rest)

private def sparseScale (i0 j0 : Nat) (v : ZPhi) :
    List (Nat × Nat × ZPhi) → List (Nat × Nat × ZPhi)
  | [] => []
  | (i1, j1, w) :: rest => (i0 + i1, j0 + j1, ZPhi.mul v w) :: sparseScale i0 j0 v rest

private def sparseMul :
    List (Nat × Nat × ZPhi) → List (Nat × Nat × ZPhi) → List (Nat × Nat × ZPhi)
  | [], _ => []
  | (i0, j0, v) :: rest, l2 => sparseScale i0 j0 v l2 ++ sparseMul rest l2

private theorem evalSparse_append (l1 l2 : List (Nat × Nat × ZPhi)) :
    PolyEq (evalSparse (l1 ++ l2)) (polyAdd (evalSparse l1) (evalSparse l2)) := by
  induction l1 with
  | nil =>
    intro i j
    change evalSparse l2 i j = ZPhi.add ZPhi.zero (evalSparse l2 i j)
    exact (zphi_zero_add _).symm
  | cons hd tl ih =>
    rcases hd with ⟨i0, j0, v⟩
    intro i j
    change ZPhi.add (monom i0 j0 v i j) (evalSparse (tl ++ l2) i j) =
      ZPhi.add (ZPhi.add (monom i0 j0 v i j) (evalSparse tl i j)) (evalSparse l2 i j)
    rw [ih i j]
    exact (zphi_add_assoc _ _ _).symm

private theorem polyMul_monom_evalSparse (i0 j0 : Nat) (v : ZPhi)
    (l2 : List (Nat × Nat × ZPhi)) :
    PolyEq (polyMul (monom i0 j0 v) (evalSparse l2)) (evalSparse (sparseScale i0 j0 v l2)) := by
  induction l2 with
  | nil =>
    intro i j
    rw [polyMul_monom_left]
    by_cases hle : i0 ≤ i ∧ j0 ≤ j
    · rw [if_pos hle]; exact zphi_mul_zero v
    · rw [if_neg hle]; rfl
  | cons hd tl ih =>
    rcases hd with ⟨i1, j1, w⟩
    intro i j
    rw [polyMul_monom_left]
    change (if i0 ≤ i ∧ j0 ≤ j then ZPhi.mul v (ZPhi.add (monom i1 j1 w (i - i0) (j - j0)) (evalSparse tl (i - i0) (j - j0))) else ZPhi.zero) =
      ZPhi.add (monom (i0 + i1) (j0 + j1) (ZPhi.mul v w) i j) (evalSparse (sparseScale i0 j0 v tl) i j)
    rw [← ih i j, polyMul_monom_left]
    by_cases hle : i0 ≤ i ∧ j0 ≤ j
    · rw [if_pos hle, if_pos hle, zphi_mul_add]
      refine congrArg (fun x => ZPhi.add x _) ?_
      unfold monom
      by_cases hm : (i == i0 + i1 && j == j0 + j1) = true
      · have hmp := (Bool.and_eq_true _ _).mp hm
        have hi : i = i0 + i1 := eq_of_beq hmp.1
        have hj : j = j0 + j1 := eq_of_beq hmp.2
        have h1 : (i - i0 == i1) = true := beq_iff_eq.mpr (by omega)
        have h2 : (j - j0 == j1) = true := beq_iff_eq.mpr (by omega)
        simp [hm, h1, h2]
      · have hm2 : (i - i0 == i1 && j - j0 == j1) = false := by
          cases hb : (i - i0 == i1 && j - j0 == j1)
          · rfl
          · exfalso
            have hbp := (Bool.and_eq_true _ _).mp hb
            have hi : i - i0 = i1 := eq_of_beq hbp.1
            have hj : j - j0 = j1 := eq_of_beq hbp.2
            have h1 : (i == i0 + i1) = true := beq_iff_eq.mpr (by omega)
            have h2 : (j == j0 + j1) = true := beq_iff_eq.mpr (by omega)
            have : (i == i0 + i1 && j == j0 + j1) = true := by simp [h1, h2]
            exact hm this
        simp [hm, hm2, zphi_mul_zero]
    · rw [if_neg hle, if_neg hle]
      have hm : (i == i0 + i1 && j == j0 + j1) = false := by
        cases hb : (i == i0 + i1 && j == j0 + j1)
        · rfl
        · exfalso
          have hbp := (Bool.and_eq_true _ _).mp hb
          have hi : i = i0 + i1 := eq_of_beq hbp.1
          have hj : j = j0 + j1 := eq_of_beq hbp.2
          exact hle ⟨by omega, by omega⟩
      unfold monom
      simp [hm, zphi_zero_add]

private theorem polyMul_evalSparse (l1 l2 : List (Nat × Nat × ZPhi)) :
    PolyEq (polyMul (evalSparse l1) (evalSparse l2)) (evalSparse (sparseMul l1 l2)) := by
  induction l1 with
  | nil => exact polyMul_zero_left _
  | cons hd tl ih =>
    rcases hd with ⟨i0, j0, v⟩
    intro i j
    change polyMul (polyAdd (monom i0 j0 v) (evalSparse tl)) (evalSparse l2) i j =
      evalSparse (sparseScale i0 j0 v l2 ++ sparseMul tl l2) i j
    rw [polyMul_add_left, evalSparse_append]
    unfold polyAdd
    rw [polyMul_monom_evalSparse, ih]

private theorem polyZero_isHomog (d : Nat) : IsHomog d polyZero :=
  fun _ _ _ => rfl

private theorem polyAdd_isHomog (d : Nat) {p q : Poly2} (hp : IsHomog d p) (hq : IsHomog d q) :
    IsHomog d (polyAdd p q) := by
  intro i j hij
  unfold polyAdd
  rw [hp i j hij, hq i j hij]
  rfl

private theorem polySub_isHomog (d : Nat) {p q : Poly2} (hp : IsHomog d p) (hq : IsHomog d q) :
    IsHomog d (polySub p q) := by
  intro i j hij
  unfold polySub
  rw [hp i j hij, hq i j hij]
  rfl

private theorem polyMul_isHomog {d1 d2 : Nat} {p q : Poly2} (hp : IsHomog d1 p) (hq : IsHomog d2 q) :
    IsHomog (d1 + d2) (polyMul p q) := by
  intro i j hij
  unfold polyMul
  apply sumNat_eq_zero
  intro a ha
  apply sumNat_eq_zero
  intro b hb
  by_cases h1 : a + b = d1
  · have h2 : (i - a) + (j - b) ≠ d2 := by omega
    rw [hq (i - a) (j - b) h2, zphi_mul_zero]
  · rw [hp a b h1, zphi_zero_mul]

private theorem rootPoly_isHomog (v : I25) (b : Bool) : IsHomog 1 (rootPoly v b) := by
  intro i j hij
  unfold rootPoly
  match i, j with
  | 1, 0 => exact absurd rfl hij
  | 0, 1 => exact absurd rfl hij
  | 0, 0 => rfl
  | 0, _ + 2 => rfl
  | 1, _ + 1 => rfl
  | _ + 2, _ => rfl

private theorem sumI25_isHomog (d : Nat) (f : I25 → Poly2) (h : ∀ w, IsHomog d (f w)) :
    IsHomog d (sumI25 f) := by
  unfold sumI25
  exact polyAdd_isHomog d (h .e) (polyAdd_isHomog d (h .s1) (polyAdd_isHomog d (h .s2)
    (polyAdd_isHomog d (h .s12) (polyAdd_isHomog d (h .s21) (polyAdd_isHomog d (h .s121)
      (polyAdd_isHomog d (h .s212) (polyAdd_isHomog d (h .s1212)
        (polyAdd_isHomog d (h .s2121) (h .w0)))))))))

private def allHomogList (d : Nat) : List (Nat × Nat × ZPhi) → Bool
  | [] => true
  | (i0, j0, _) :: rest => (i0 + j0 == d) && allHomogList d rest

private theorem evalSparse_isHomog (d : Nat) (l : List (Nat × Nat × ZPhi))
    (h : allHomogList d l = true) : IsHomog d (evalSparse l) := by
  induction l with
  | nil => exact polyZero_isHomog d
  | cons hd tl ih =>
    rcases hd with ⟨i0, j0, v⟩
    unfold allHomogList at h
    have hpair := (Bool.and_eq_true _ _).mp h
    apply polyAdd_isHomog d _ (ih hpair.2)
    intro i j hij
    unfold monom
    by_cases heq : (i == i0 && j == j0) = true
    · have hijp := (Bool.and_eq_true _ _).mp heq
      have hi : i = i0 := eq_of_beq hijp.1
      have hj : j = j0 := eq_of_beq hijp.2
      have hd0 : i0 + j0 = d := eq_of_beq hpair.1
      exact absurd (by omega : i + j = d) hij
    · simp only [heq]
      rfl

private def allNatPhiList : List (Nat × Nat × ZPhi) → Bool
  | [] => true
  | (_, _, v) :: rest => (decide (v.a ≥ 0) && decide (v.b ≥ 0)) && allNatPhiList rest

private theorem evalSparse_inNatPhi (l : List (Nat × Nat × ZPhi))
    (h : allNatPhiList l = true) : PolyInNatPhi (evalSparse l) := by
  induction l with
  | nil => intro _ _; exact ⟨Int.le_refl 0, Int.le_refl 0⟩
  | cons hd tl ih =>
    rcases hd with ⟨i0, j0, v⟩
    unfold allNatPhiList at h
    have hpair := (Bool.and_eq_true _ _).mp h
    have hvpair := (Bool.and_eq_true _ _).mp hpair.1
    have hva : v.a ≥ 0 := of_decide_eq_true hvpair.1
    have hvb : v.b ≥ 0 := of_decide_eq_true hvpair.2
    intro i j
    have htl := ih hpair.2 i j
    change ZPhi.InNatPhi (ZPhi.add (monom i0 j0 v i j) (evalSparse tl i j))
    have hm : ZPhi.InNatPhi (monom i0 j0 v i j) := by
      unfold monom
      by_cases heq : (i == i0 && j == j0) = true
      · simp only [heq, ite_true]; exact ⟨hva, hvb⟩
      · simp only [heq]; exact ⟨Int.le_refl 0, Int.le_refl 0⟩
    rcases hm with ⟨ha1, hb1⟩; rcases htl with ⟨ha2, hb2⟩
    exact ⟨Int.add_nonneg ha1 ha2, Int.add_nonneg hb1 hb2⟩

private def checkHomogEqGo (d : Nat) (p q : Poly2) : Nat → Bool
  | 0 => p 0 d == q 0 d
  | k + 1 => (p (k + 1) (d - (k + 1)) == q (k + 1) (d - (k + 1))) && checkHomogEqGo d p q k

private theorem checkHomogEqGo_sound (d : Nat) (p q : Poly2) :
    ∀ k : Nat, checkHomogEqGo d p q k = true → ∀ i : Nat, i ≤ k → p i (d - i) = q i (d - i) := by
  intro k hk
  induction k with
  | zero =>
    intro i hi
    have hi0 : i = 0 := by omega
    subst hi0
    unfold checkHomogEqGo at hk
    exact eq_of_beq hk
  | succ m ih =>
    unfold checkHomogEqGo at hk
    have hpair := (Bool.and_eq_true _ _).mp hk
    intro i hi
    by_cases hlast : i = m + 1
    · subst hlast; exact eq_of_beq hpair.1
    · exact ih hpair.2 i (by omega)

private theorem polyEq_of_checkHomogEq (d : Nat) (p q : Poly2)
    (hp : IsHomog d p) (hq : IsHomog d q) (hc : checkHomogEqGo d p q d = true) :
    PolyEq p q := by
  intro i j
  by_cases hij : i + j = d
  · have hj : j = d - i := by omega
    subst hj
    exact checkHomogEqGo_sound d p q d hc i (by omega)
  · rw [hp i j hij, hq i j hij]

/-- Explicit monomial lists for the 10 Kostant-Kumar Schubert classes xi_w(v). -/
private def xiTerms : I25 → I25 → List (Nat × Nat × ZPhi)
  | .e, .e => [(0, 0, ⟨1, 0⟩)]
  | .e, .s1 => [(0, 0, ⟨1, 0⟩)]
  | .e, .s2 => [(0, 0, ⟨1, 0⟩)]
  | .e, .s12 => [(0, 0, ⟨1, 0⟩)]
  | .e, .s21 => [(0, 0, ⟨1, 0⟩)]
  | .e, .s121 => [(0, 0, ⟨1, 0⟩)]
  | .e, .s212 => [(0, 0, ⟨1, 0⟩)]
  | .e, .s1212 => [(0, 0, ⟨1, 0⟩)]
  | .e, .s2121 => [(0, 0, ⟨1, 0⟩)]
  | .e, .w0 => [(0, 0, ⟨1, 0⟩)]
  | .s1, .s1 => [(1, 0, ⟨1, 0⟩)]
  | .s1, .s12 => [(1, 0, ⟨1, 0⟩)]
  | .s1, .s21 => [(0, 1, ⟨0, 1⟩), (1, 0, ⟨1, 0⟩)]
  | .s1, .s121 => [(0, 1, ⟨0, 1⟩), (1, 0, ⟨1, 1⟩)]
  | .s1, .s212 => [(0, 1, ⟨0, 1⟩), (1, 0, ⟨1, 0⟩)]
  | .s1, .s1212 => [(0, 1, ⟨0, 1⟩), (1, 0, ⟨1, 1⟩)]
  | .s1, .s2121 => [(0, 1, ⟨1, 1⟩), (1, 0, ⟨1, 1⟩)]
  | .s1, .w0 => [(0, 1, ⟨1, 1⟩), (1, 0, ⟨1, 1⟩)]
  | .s2, .s2 => [(0, 1, ⟨1, 0⟩)]
  | .s2, .s12 => [(0, 1, ⟨1, 0⟩), (1, 0, ⟨0, 1⟩)]
  | .s2, .s21 => [(0, 1, ⟨1, 0⟩)]
  | .s2, .s121 => [(0, 1, ⟨1, 0⟩), (1, 0, ⟨0, 1⟩)]
  | .s2, .s212 => [(0, 1, ⟨1, 1⟩), (1, 0, ⟨0, 1⟩)]
  | .s2, .s1212 => [(0, 1, ⟨1, 1⟩), (1, 0, ⟨1, 1⟩)]
  | .s2, .s2121 => [(0, 1, ⟨1, 1⟩), (1, 0, ⟨0, 1⟩)]
  | .s2, .w0 => [(0, 1, ⟨1, 1⟩), (1, 0, ⟨1, 1⟩)]
  | .s12, .s12 => [(1, 1, ⟨1, 0⟩), (2, 0, ⟨0, 1⟩)]
  | .s12, .s121 => [(1, 1, ⟨1, 0⟩), (2, 0, ⟨0, 1⟩)]
  | .s12, .s212 => [(0, 2, ⟨1, 1⟩), (1, 1, ⟨1, 2⟩), (2, 0, ⟨0, 1⟩)]
  | .s12, .s1212 => [(0, 2, ⟨1, 1⟩), (1, 1, ⟨2, 3⟩), (2, 0, ⟨1, 2⟩)]
  | .s12, .s2121 => [(0, 2, ⟨1, 1⟩), (1, 1, ⟨1, 2⟩), (2, 0, ⟨0, 1⟩)]
  | .s12, .w0 => [(0, 2, ⟨1, 1⟩), (1, 1, ⟨2, 3⟩), (2, 0, ⟨1, 2⟩)]
  | .s21, .s21 => [(0, 2, ⟨0, 1⟩), (1, 1, ⟨1, 0⟩)]
  | .s21, .s121 => [(0, 2, ⟨0, 1⟩), (1, 1, ⟨1, 2⟩), (2, 0, ⟨1, 1⟩)]
  | .s21, .s212 => [(0, 2, ⟨0, 1⟩), (1, 1, ⟨1, 0⟩)]
  | .s21, .s1212 => [(0, 2, ⟨0, 1⟩), (1, 1, ⟨1, 2⟩), (2, 0, ⟨1, 1⟩)]
  | .s21, .s2121 => [(0, 2, ⟨1, 2⟩), (1, 1, ⟨2, 3⟩), (2, 0, ⟨1, 1⟩)]
  | .s21, .w0 => [(0, 2, ⟨1, 2⟩), (1, 1, ⟨2, 3⟩), (2, 0, ⟨1, 1⟩)]
  | .s121, .s121 => [(1, 2, ⟨0, 1⟩), (2, 1, ⟨1, 2⟩), (3, 0, ⟨1, 1⟩)]
  | .s121, .s1212 => [(1, 2, ⟨0, 1⟩), (2, 1, ⟨1, 2⟩), (3, 0, ⟨1, 1⟩)]
  | .s121, .s2121 => [(0, 3, ⟨1, 1⟩), (1, 2, ⟨2, 4⟩), (2, 1, ⟨2, 4⟩), (3, 0, ⟨1, 1⟩)]
  | .s121, .w0 => [(0, 3, ⟨1, 1⟩), (1, 2, ⟨2, 4⟩), (2, 1, ⟨2, 4⟩), (3, 0, ⟨1, 1⟩)]
  | .s212, .s212 => [(0, 3, ⟨1, 1⟩), (1, 2, ⟨1, 2⟩), (2, 1, ⟨0, 1⟩)]
  | .s212, .s1212 => [(0, 3, ⟨1, 1⟩), (1, 2, ⟨2, 4⟩), (2, 1, ⟨2, 4⟩), (3, 0, ⟨1, 1⟩)]
  | .s212, .s2121 => [(0, 3, ⟨1, 1⟩), (1, 2, ⟨1, 2⟩), (2, 1, ⟨0, 1⟩)]
  | .s212, .w0 => [(0, 3, ⟨1, 1⟩), (1, 2, ⟨2, 4⟩), (2, 1, ⟨2, 4⟩), (3, 0, ⟨1, 1⟩)]
  | .s1212, .s1212 => [(1, 3, ⟨1, 1⟩), (2, 2, ⟨2, 4⟩), (3, 1, ⟨2, 4⟩), (4, 0, ⟨1, 1⟩)]
  | .s1212, .w0 => [(1, 3, ⟨1, 1⟩), (2, 2, ⟨2, 4⟩), (3, 1, ⟨2, 4⟩), (4, 0, ⟨1, 1⟩)]
  | .s2121, .s2121 => [(0, 4, ⟨1, 1⟩), (1, 3, ⟨2, 4⟩), (2, 2, ⟨2, 4⟩), (3, 1, ⟨1, 1⟩)]
  | .s2121, .w0 => [(0, 4, ⟨1, 1⟩), (1, 3, ⟨2, 4⟩), (2, 2, ⟨2, 4⟩), (3, 1, ⟨1, 1⟩)]
  | .w0, .w0 => [(1, 4, ⟨1, 1⟩), (2, 3, ⟨2, 4⟩), (3, 2, ⟨2, 4⟩), (4, 1, ⟨1, 1⟩)]
  | _, _ => []

private def xiWitness (w v : I25) : Poly2 := evalSparse (xiTerms w v)

private theorem xiWitness_isHomog (w v : I25) : IsHomog (lenI25 w) (xiWitness w v) := by
  apply evalSparse_isHomog
  cases w <;> cases v <;> rfl

private def rootTerms (v : I25) (isAlpha1 : Bool) : List (Nat × Nat × ZPhi) :=
  let M := repI25Val v
  let c1 := if isAlpha1 then M.a11 else M.a12
  let c2 := if isAlpha1 then M.a21 else M.a22
  [(1, 0, c1), (0, 1, c2)]

private theorem rootPoly_eq_evalSparse (v : I25) (b : Bool) :
    PolyEq (rootPoly v b) (evalSparse (rootTerms v b)) := by
  intro i j
  unfold rootPoly rootTerms evalSparse polyAdd monom
  rw [repI25_eq_val v]
  match i, j with
  | 1, 0 =>
    dsimp only [evalSparse, polyAdd, monom, polyZero]
    change (if b = true then (repI25Val v).a11 else (repI25Val v).a12) =
      ZPhi.add (if b = true then (repI25Val v).a11 else (repI25Val v).a12) (ZPhi.add ZPhi.zero ZPhi.zero)
    rw [zphi_add_zero, zphi_add_zero]
  | 0, 1 =>
    dsimp only [evalSparse, polyAdd, monom, polyZero]
    change (if b = true then (repI25Val v).a21 else (repI25Val v).a22) =
      ZPhi.add ZPhi.zero (ZPhi.add (if b = true then (repI25Val v).a21 else (repI25Val v).a22) ZPhi.zero)
    rw [zphi_zero_add, zphi_add_zero]
  | 0, 0 => rfl
  | 0, _ + 2 => rfl
  | 1, _ + 1 => rfl
  | _ + 2, _ => rfl

private theorem xiWitness_isKKSchubertBasis : IsKKSchubertBasis xiWitness := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro v
    apply polyEq_of_checkHomogEq 0
    · exact xiWitness_isHomog .e v
    · intro i j hij
      match i, j with
      | 0, 0 => exact absurd rfl hij
      | 0, _ + 1 => rfl
      | _ + 1, _ => rfl
    · cases v <;> rfl
  · intro w hw i j
    cases w with
    | e => exact absurd rfl hw
    | s1 => rfl | s2 => rfl | s12 => rfl | s21 => rfl | s121 => rfl
    | s212 => rfl | s1212 => rfl | s2121 => rfl | w0 => rfl
  · intro w v
    have hrhs : PolyEq (polyMul (rootPoly v true) (if lenI25 (mulI25 w .s1) < lenI25 w then xiWitness (mulI25 w .s1) v else polyZero))
        (evalSparse (sparseMul (rootTerms v true) (if lenI25 (mulI25 w .s1) < lenI25 w then xiTerms (mulI25 w .s1) v else []))) := by
      intro i j
      rw [polyMul_congr_left (rootPoly_eq_evalSparse v true) i j]
      by_cases hlt : lenI25 (mulI25 w .s1) < lenI25 w
      · simp only [hlt, ite_true]
        exact polyMul_evalSparse (rootTerms v true) (xiTerms (mulI25 w .s1) v) i j
      · simp only [hlt, ite_false]
        exact polyMul_evalSparse (rootTerms v true) [] i j
    intro i j
    rw [hrhs i j]
    refine polyEq_of_checkHomogEq (lenI25 w) _ _ ?_ ?_ ?_ i j
    · exact polySub_isHomog (lenI25 w) (xiWitness_isHomog w (mulI25 v .s1)) (xiWitness_isHomog w v)
    · intro a b hab
      rw [← hrhs a b]
      by_cases hlt : lenI25 (mulI25 w .s1) < lenI25 w
      · simp only [hlt, ite_true]
        have hdeg : 1 + lenI25 (mulI25 w .s1) = lenI25 w := by
          cases w <;> simp [lenI25, mulI25, mulRightS1] at hlt ⊢
        rw [← hdeg] at hab
        exact polyMul_isHomog (rootPoly_isHomog v true) (xiWitness_isHomog (mulI25 w .s1) v) a b hab
      · simp only [hlt, ite_false]
        unfold polyMul
        apply sumNat_eq_zero; intro p _
        apply sumNat_eq_zero; intro q _
        exact zphi_mul_zero _
    · cases w <;> cases v <;> rfl
  · intro w v
    have hrhs : PolyEq (polyMul (rootPoly v false) (if lenI25 (mulI25 w .s2) < lenI25 w then xiWitness (mulI25 w .s2) v else polyZero))
        (evalSparse (sparseMul (rootTerms v false) (if lenI25 (mulI25 w .s2) < lenI25 w then xiTerms (mulI25 w .s2) v else []))) := by
      intro i j
      rw [polyMul_congr_left (rootPoly_eq_evalSparse v false) i j]
      by_cases hlt : lenI25 (mulI25 w .s2) < lenI25 w
      · simp only [hlt, ite_true]
        exact polyMul_evalSparse (rootTerms v false) (xiTerms (mulI25 w .s2) v) i j
      · simp only [hlt, ite_false]
        exact polyMul_evalSparse (rootTerms v false) [] i j
    intro i j
    rw [hrhs i j]
    refine polyEq_of_checkHomogEq (lenI25 w) _ _ ?_ ?_ ?_ i j
    · exact polySub_isHomog (lenI25 w) (xiWitness_isHomog w (mulI25 v .s2)) (xiWitness_isHomog w v)
    · intro a b hab
      rw [← hrhs a b]
      by_cases hlt : lenI25 (mulI25 w .s2) < lenI25 w
      · simp only [hlt, ite_true]
        have hdeg : 1 + lenI25 (mulI25 w .s2) = lenI25 w := by
          cases w <;> simp [lenI25, mulI25, mulRightS2] at hlt ⊢
        rw [← hdeg] at hab
        exact polyMul_isHomog (rootPoly_isHomog v false) (xiWitness_isHomog (mulI25 w .s2) v) a b hab
      · simp only [hlt, ite_false]
        unfold polyMul
        apply sumNat_eq_zero; intro p _
        apply sumNat_eq_zero; intro q _
        exact zphi_mul_zero _
    · cases w <;> cases v <;> rfl

private theorem kk_step_s1 {xi1 xi2 : I25 → I25 → Poly2}
    (h1 : IsKKSchubertBasis xi1) (h2 : IsKKSchubertBasis xi2)
    (w v : I25) (hv : PolyEq (xi1 w v) (xi2 w v))
    (hpred : lenI25 (mulI25 w .s1) < lenI25 w → PolyEq (xi1 (mulI25 w .s1) v) (xi2 (mulI25 w .s1) v)) :
    PolyEq (xi1 w (mulI25 v .s1)) (xi2 w (mulI25 v .s1)) := by
  intro i j
  have e1 := h1.2.2.1 w v i j
  have e2 := h2.2.2.1 w v i j
  have hrhs : polyMul (rootPoly v true)
      (if lenI25 (mulI25 w .s1) < lenI25 w then xi1 (mulI25 w .s1) v else polyZero) i j =
      polyMul (rootPoly v true)
      (if lenI25 (mulI25 w .s1) < lenI25 w then xi2 (mulI25 w .s1) v else polyZero) i j := by
    by_cases hlt : lenI25 (mulI25 w .s1) < lenI25 w
    · simp only [hlt, ite_true]
      exact polyMul_congr_right (hpred hlt) i j
    · simp only [hlt, ite_false]
  have hsub : ZPhi.sub (xi1 w (mulI25 v .s1) i j) (xi1 w v i j) =
      ZPhi.sub (xi2 w (mulI25 v .s1) i j) (xi2 w v i j) :=
    e1.trans (hrhs.trans e2.symm)
  rw [hv i j] at hsub
  exact zphi_sub_eq_sub_imp hsub

private theorem kk_step_s2 {xi1 xi2 : I25 → I25 → Poly2}
    (h1 : IsKKSchubertBasis xi1) (h2 : IsKKSchubertBasis xi2)
    (w v : I25) (hv : PolyEq (xi1 w v) (xi2 w v))
    (hpred : lenI25 (mulI25 w .s2) < lenI25 w → PolyEq (xi1 (mulI25 w .s2) v) (xi2 (mulI25 w .s2) v)) :
    PolyEq (xi1 w (mulI25 v .s2)) (xi2 w (mulI25 v .s2)) := by
  intro i j
  have e1 := h1.2.2.2 w v i j
  have e2 := h2.2.2.2 w v i j
  have hrhs : polyMul (rootPoly v false)
      (if lenI25 (mulI25 w .s2) < lenI25 w then xi1 (mulI25 w .s2) v else polyZero) i j =
      polyMul (rootPoly v false)
      (if lenI25 (mulI25 w .s2) < lenI25 w then xi2 (mulI25 w .s2) v else polyZero) i j := by
    by_cases hlt : lenI25 (mulI25 w .s2) < lenI25 w
    · simp only [hlt, ite_true]
      exact polyMul_congr_right (hpred hlt) i j
    · simp only [hlt, ite_false]
  have hsub : ZPhi.sub (xi1 w (mulI25 v .s2) i j) (xi1 w v i j) =
      ZPhi.sub (xi2 w (mulI25 v .s2) i j) (xi2 w v i j) :=
    e1.trans (hrhs.trans e2.symm)
  rw [hv i j] at hsub
  exact zphi_sub_eq_sub_imp hsub

private theorem kk_unique_at_w {xi1 xi2 : I25 → I25 → Poly2}
    (h1 : IsKKSchubertBasis xi1) (h2 : IsKKSchubertBasis xi2)
    (w : I25) (he : PolyEq (xi1 w .e) (xi2 w .e))
    (hlow : ∀ u, lenI25 u < lenI25 w → ∀ v, PolyEq (xi1 u v) (xi2 u v)) :
    ∀ v, PolyEq (xi1 w v) (xi2 w v) := by
  have hs1 : PolyEq (xi1 w .s1) (xi2 w .s1) :=
    kk_step_s1 h1 h2 w .e he (fun hlt => hlow _ hlt .e)
  have hs2 : PolyEq (xi1 w .s2) (xi2 w .s2) :=
    kk_step_s2 h1 h2 w .e he (fun hlt => hlow _ hlt .e)
  have hs12 : PolyEq (xi1 w .s12) (xi2 w .s12) :=
    kk_step_s2 h1 h2 w .s1 hs1 (fun hlt => hlow _ hlt .s1)
  have hs21 : PolyEq (xi1 w .s21) (xi2 w .s21) :=
    kk_step_s1 h1 h2 w .s2 hs2 (fun hlt => hlow _ hlt .s2)
  have hs121 : PolyEq (xi1 w .s121) (xi2 w .s121) :=
    kk_step_s1 h1 h2 w .s12 hs12 (fun hlt => hlow _ hlt .s12)
  have hs212 : PolyEq (xi1 w .s212) (xi2 w .s212) :=
    kk_step_s2 h1 h2 w .s21 hs21 (fun hlt => hlow _ hlt .s21)
  have hs1212 : PolyEq (xi1 w .s1212) (xi2 w .s1212) :=
    kk_step_s2 h1 h2 w .s121 hs121 (fun hlt => hlow _ hlt .s121)
  have hs2121 : PolyEq (xi1 w .s2121) (xi2 w .s2121) :=
    kk_step_s1 h1 h2 w .s212 hs212 (fun hlt => hlow _ hlt .s212)
  have hw0 : PolyEq (xi1 w .w0) (xi2 w .w0) :=
    kk_step_s1 h1 h2 w .s1212 hs1212 (fun hlt => hlow _ hlt .s1212)
  intro v
  cases v with
  | e => exact he | s1 => exact hs1 | s2 => exact hs2 | s12 => exact hs12
  | s21 => exact hs21 | s121 => exact hs121 | s212 => exact hs212
  | s1212 => exact hs1212 | s2121 => exact hs2121 | w0 => exact hw0

private theorem kk_unique {xi1 xi2 : I25 → I25 → Poly2}
    (h1 : IsKKSchubertBasis xi1) (h2 : IsKKSchubertBasis xi2) :
    ∀ w v, PolyEq (xi1 w v) (xi2 w v) := by
  have hlen : ∀ n w, lenI25 w ≤ n → ∀ v, PolyEq (xi1 w v) (xi2 w v) := by
    intro n
    induction n with
    | zero =>
      intro w hw v
      cases w with
      | e => intro i j; exact (h1.1 v i j).trans (h2.1 v i j).symm
      | s1 => simp [lenI25] at hw | s2 => simp [lenI25] at hw
      | s12 => simp [lenI25] at hw | s21 => simp [lenI25] at hw
      | s121 => simp [lenI25] at hw | s212 => simp [lenI25] at hw
      | s1212 => simp [lenI25] at hw | s2121 => simp [lenI25] at hw
      | w0 => simp [lenI25] at hw
    | succ m ih =>
      intro w hw
      by_cases hle : lenI25 w ≤ m
      · exact ih w hle
      · have he : PolyEq (xi1 w .e) (xi2 w .e) := by
          cases w with
          | e => intro i j; exact (h1.1 .e i j).trans (h2.1 .e i j).symm
          | s1 | s2 | s12 | s21 | s121 | s212 | s1212 | s2121 | w0 =>
            intro i j
            exact (h1.2.1 _ (by decide) i j).trans (h2.2.1 _ (by decide) i j).symm
        exact kk_unique_at_w h1 h2 w he (fun u hu => ih u (by omega))
  intro w v
  exact hlen 5 w (by cases w <;> decide) v

/-- Ordering index on I25 to exploit commutativity c_{u,v}^w = c_{v,u}^w. -/
private def idxI25 : I25 → Nat
  | .e => 0 | .s1 => 1 | .s2 => 2 | .s12 => 3 | .s21 => 4
  | .s121 => 5 | .s212 => 6 | .s1212 => 7 | .s2121 => 8 | .w0 => 9

/-- Explicit monomial lists for equivariant Schubert structure constants c_{u,v}^w (idx u <= idx v). -/
private def cTermsOrdered : I25 → I25 → I25 → List (Nat × Nat × ZPhi)
  | .e, .e, .e => [(0, 0, ⟨1, 0⟩)]
  | .e, .s1, .s1 => [(0, 0, ⟨1, 0⟩)]
  | .e, .s2, .s2 => [(0, 0, ⟨1, 0⟩)]
  | .e, .s12, .s12 => [(0, 0, ⟨1, 0⟩)]
  | .e, .s21, .s21 => [(0, 0, ⟨1, 0⟩)]
  | .e, .s121, .s121 => [(0, 0, ⟨1, 0⟩)]
  | .e, .s212, .s212 => [(0, 0, ⟨1, 0⟩)]
  | .e, .s1212, .s1212 => [(0, 0, ⟨1, 0⟩)]
  | .e, .s2121, .s2121 => [(0, 0, ⟨1, 0⟩)]
  | .e, .w0, .w0 => [(0, 0, ⟨1, 0⟩)]
  | .s1, .s1, .s1 => [(1, 0, ⟨1, 0⟩)]
  | .s1, .s1, .s21 => [(0, 0, ⟨0, 1⟩)]
  | .s1, .s2, .s12 => [(0, 0, ⟨1, 0⟩)]
  | .s1, .s2, .s21 => [(0, 0, ⟨1, 0⟩)]
  | .s1, .s12, .s12 => [(1, 0, ⟨1, 0⟩)]
  | .s1, .s12, .s121 => [(0, 0, ⟨1, 0⟩)]
  | .s1, .s12, .s212 => [(0, 0, ⟨0, 1⟩)]
  | .s1, .s21, .s21 => [(0, 1, ⟨0, 1⟩), (1, 0, ⟨1, 0⟩)]
  | .s1, .s21, .s121 => [(0, 0, ⟨0, 1⟩)]
  | .s1, .s121, .s121 => [(0, 1, ⟨0, 1⟩), (1, 0, ⟨1, 1⟩)]
  | .s1, .s121, .s2121 => [(0, 0, ⟨1, 0⟩)]
  | .s1, .s212, .s212 => [(0, 1, ⟨0, 1⟩), (1, 0, ⟨1, 0⟩)]
  | .s1, .s212, .s1212 => [(0, 0, ⟨0, 1⟩)]
  | .s1, .s212, .s2121 => [(0, 0, ⟨1, 0⟩)]
  | .s1, .s1212, .s1212 => [(0, 1, ⟨0, 1⟩), (1, 0, ⟨1, 1⟩)]
  | .s1, .s1212, .w0 => [(0, 0, ⟨1, 0⟩)]
  | .s1, .s2121, .s2121 => [(0, 1, ⟨1, 1⟩), (1, 0, ⟨1, 1⟩)]
  | .s1, .w0, .w0 => [(0, 1, ⟨1, 1⟩), (1, 0, ⟨1, 1⟩)]
  | .s2, .s2, .s2 => [(0, 1, ⟨1, 0⟩)]
  | .s2, .s2, .s12 => [(0, 0, ⟨0, 1⟩)]
  | .s2, .s12, .s12 => [(0, 1, ⟨1, 0⟩), (1, 0, ⟨0, 1⟩)]
  | .s2, .s12, .s212 => [(0, 0, ⟨0, 1⟩)]
  | .s2, .s21, .s21 => [(0, 1, ⟨1, 0⟩)]
  | .s2, .s21, .s121 => [(0, 0, ⟨0, 1⟩)]
  | .s2, .s21, .s212 => [(0, 0, ⟨1, 0⟩)]
  | .s2, .s121, .s121 => [(0, 1, ⟨1, 0⟩), (1, 0, ⟨0, 1⟩)]
  | .s2, .s121, .s1212 => [(0, 0, ⟨1, 0⟩)]
  | .s2, .s121, .s2121 => [(0, 0, ⟨0, 1⟩)]
  | .s2, .s212, .s212 => [(0, 1, ⟨1, 1⟩), (1, 0, ⟨0, 1⟩)]
  | .s2, .s212, .s1212 => [(0, 0, ⟨1, 0⟩)]
  | .s2, .s1212, .s1212 => [(0, 1, ⟨1, 1⟩), (1, 0, ⟨1, 1⟩)]
  | .s2, .s2121, .s2121 => [(0, 1, ⟨1, 1⟩), (1, 0, ⟨0, 1⟩)]
  | .s2, .s2121, .w0 => [(0, 0, ⟨1, 0⟩)]
  | .s2, .w0, .w0 => [(0, 1, ⟨1, 1⟩), (1, 0, ⟨1, 1⟩)]
  | .s12, .s12, .s12 => [(1, 1, ⟨1, 0⟩), (2, 0, ⟨0, 1⟩)]
  | .s12, .s12, .s212 => [(0, 1, ⟨1, 1⟩), (1, 0, ⟨0, 2⟩)]
  | .s12, .s12, .s1212 => [(0, 0, ⟨1, 0⟩)]
  | .s12, .s21, .s121 => [(0, 1, ⟨1, 0⟩), (1, 0, ⟨0, 1⟩)]
  | .s12, .s21, .s212 => [(0, 1, ⟨0, 1⟩), (1, 0, ⟨1, 0⟩)]
  | .s12, .s21, .s1212 => [(0, 0, ⟨0, 1⟩)]
  | .s12, .s21, .s2121 => [(0, 0, ⟨0, 1⟩)]
  | .s12, .s121, .s121 => [(1, 1, ⟨1, 0⟩), (2, 0, ⟨0, 1⟩)]
  | .s12, .s121, .s1212 => [(0, 1, ⟨0, 1⟩), (1, 0, ⟨1, 1⟩)]
  | .s12, .s121, .s2121 => [(0, 1, ⟨1, 1⟩), (1, 0, ⟨0, 2⟩)]
  | .s12, .s121, .w0 => [(0, 0, ⟨1, 0⟩)]
  | .s12, .s212, .s212 => [(0, 2, ⟨1, 1⟩), (1, 1, ⟨1, 2⟩), (2, 0, ⟨0, 1⟩)]
  | .s12, .s212, .s1212 => [(0, 1, ⟨1, 1⟩), (1, 0, ⟨1, 1⟩)]
  | .s12, .s1212, .s1212 => [(0, 2, ⟨1, 1⟩), (1, 1, ⟨2, 3⟩), (2, 0, ⟨1, 2⟩)]
  | .s12, .s2121, .s2121 => [(0, 2, ⟨1, 1⟩), (1, 1, ⟨1, 2⟩), (2, 0, ⟨0, 1⟩)]
  | .s12, .s2121, .w0 => [(0, 1, ⟨1, 1⟩), (1, 0, ⟨1, 1⟩)]
  | .s12, .w0, .w0 => [(0, 2, ⟨1, 1⟩), (1, 1, ⟨2, 3⟩), (2, 0, ⟨1, 2⟩)]
  | .s21, .s21, .s21 => [(0, 2, ⟨0, 1⟩), (1, 1, ⟨1, 0⟩)]
  | .s21, .s21, .s121 => [(0, 1, ⟨0, 2⟩), (1, 0, ⟨1, 1⟩)]
  | .s21, .s21, .s2121 => [(0, 0, ⟨1, 0⟩)]
  | .s21, .s121, .s121 => [(0, 2, ⟨0, 1⟩), (1, 1, ⟨1, 2⟩), (2, 0, ⟨1, 1⟩)]
  | .s21, .s121, .s2121 => [(0, 1, ⟨1, 1⟩), (1, 0, ⟨1, 1⟩)]
  | .s21, .s212, .s212 => [(0, 2, ⟨0, 1⟩), (1, 1, ⟨1, 0⟩)]
  | .s21, .s212, .s1212 => [(0, 1, ⟨0, 2⟩), (1, 0, ⟨1, 1⟩)]
  | .s21, .s212, .s2121 => [(0, 1, ⟨1, 1⟩), (1, 0, ⟨0, 1⟩)]
  | .s21, .s212, .w0 => [(0, 0, ⟨1, 0⟩)]
  | .s21, .s1212, .s1212 => [(0, 2, ⟨0, 1⟩), (1, 1, ⟨1, 2⟩), (2, 0, ⟨1, 1⟩)]
  | .s21, .s1212, .w0 => [(0, 1, ⟨1, 1⟩), (1, 0, ⟨1, 1⟩)]
  | .s21, .s2121, .s2121 => [(0, 2, ⟨1, 2⟩), (1, 1, ⟨2, 3⟩), (2, 0, ⟨1, 1⟩)]
  | .s21, .w0, .w0 => [(0, 2, ⟨1, 2⟩), (1, 1, ⟨2, 3⟩), (2, 0, ⟨1, 1⟩)]
  | .s121, .s121, .s121 => [(1, 2, ⟨0, 1⟩), (2, 1, ⟨1, 2⟩), (3, 0, ⟨1, 1⟩)]
  | .s121, .s121, .s2121 => [(0, 2, ⟨1, 1⟩), (1, 1, ⟨2, 3⟩), (2, 0, ⟨1, 2⟩)]
  | .s121, .s212, .s1212 => [(0, 2, ⟨0, 1⟩), (1, 1, ⟨1, 2⟩), (2, 0, ⟨1, 1⟩)]
  | .s121, .s212, .s2121 => [(0, 2, ⟨1, 1⟩), (1, 1, ⟨1, 2⟩), (2, 0, ⟨0, 1⟩)]
  | .s121, .s212, .w0 => [(0, 1, ⟨1, 1⟩), (1, 0, ⟨1, 1⟩)]
  | .s121, .s1212, .s1212 => [(1, 2, ⟨0, 1⟩), (2, 1, ⟨1, 2⟩), (3, 0, ⟨1, 1⟩)]
  | .s121, .s1212, .w0 => [(0, 2, ⟨1, 1⟩), (1, 1, ⟨2, 3⟩), (2, 0, ⟨1, 2⟩)]
  | .s121, .s2121, .s2121 => [(0, 3, ⟨1, 1⟩), (1, 2, ⟨2, 4⟩), (2, 1, ⟨2, 4⟩), (3, 0, ⟨1, 1⟩)]
  | .s121, .w0, .w0 => [(0, 3, ⟨1, 1⟩), (1, 2, ⟨2, 4⟩), (2, 1, ⟨2, 4⟩), (3, 0, ⟨1, 1⟩)]
  | .s212, .s212, .s212 => [(0, 3, ⟨1, 1⟩), (1, 2, ⟨1, 2⟩), (2, 1, ⟨0, 1⟩)]
  | .s212, .s212, .s1212 => [(0, 2, ⟨1, 2⟩), (1, 1, ⟨2, 3⟩), (2, 0, ⟨1, 1⟩)]
  | .s212, .s1212, .s1212 => [(0, 3, ⟨1, 1⟩), (1, 2, ⟨2, 4⟩), (2, 1, ⟨2, 4⟩), (3, 0, ⟨1, 1⟩)]
  | .s212, .s2121, .s2121 => [(0, 3, ⟨1, 1⟩), (1, 2, ⟨1, 2⟩), (2, 1, ⟨0, 1⟩)]
  | .s212, .s2121, .w0 => [(0, 2, ⟨1, 2⟩), (1, 1, ⟨2, 3⟩), (2, 0, ⟨1, 1⟩)]
  | .s212, .w0, .w0 => [(0, 3, ⟨1, 1⟩), (1, 2, ⟨2, 4⟩), (2, 1, ⟨2, 4⟩), (3, 0, ⟨1, 1⟩)]
  | .s1212, .s1212, .s1212 => [(1, 3, ⟨1, 1⟩), (2, 2, ⟨2, 4⟩), (3, 1, ⟨2, 4⟩), (4, 0, ⟨1, 1⟩)]
  | .s1212, .s2121, .w0 => [(0, 3, ⟨1, 1⟩), (1, 2, ⟨2, 4⟩), (2, 1, ⟨2, 4⟩), (3, 0, ⟨1, 1⟩)]
  | .s1212, .w0, .w0 => [(1, 3, ⟨1, 1⟩), (2, 2, ⟨2, 4⟩), (3, 1, ⟨2, 4⟩), (4, 0, ⟨1, 1⟩)]
  | .s2121, .s2121, .s2121 => [(0, 4, ⟨1, 1⟩), (1, 3, ⟨2, 4⟩), (2, 2, ⟨2, 4⟩), (3, 1, ⟨1, 1⟩)]
  | .s2121, .w0, .w0 => [(0, 4, ⟨1, 1⟩), (1, 3, ⟨2, 4⟩), (2, 2, ⟨2, 4⟩), (3, 1, ⟨1, 1⟩)]
  | .w0, .w0, .w0 => [(1, 4, ⟨1, 1⟩), (2, 3, ⟨2, 4⟩), (3, 2, ⟨2, 4⟩), (4, 1, ⟨1, 1⟩)]
  | _, _, _ => []

private def cTerms (u v w : I25) : List (Nat × Nat × ZPhi) :=
  if idxI25 u ≤ idxI25 v then cTermsOrdered u v w else cTermsOrdered v u w

private def cWitness (u v w : I25) : Poly2 := evalSparse (cTerms u v w)

private theorem cWitness_homog (u v w : I25) :
    (lenI25 u + lenI25 v < lenI25 w → PolyEq (cWitness u v w) polyZero) ∧
    (lenI25 w ≤ lenI25 u + lenI25 v → IsHomog (lenI25 u + lenI25 v - lenI25 w) (cWitness u v w)) := by
  constructor
  · intro hlt i j
    have hnil : cTerms u v w = [] := by
      cases u <;> cases v <;> cases w <;> first | rfl | (simp [lenI25] at hlt)
    unfold cWitness; rw [hnil]; rfl
  · intro _
    apply evalSparse_isHomog
    cases u <;> cases v <;> cases w <;> rfl

private theorem cWitness_inNatPhi (u v w : I25) : PolyInNatPhi (cWitness u v w) := by
  apply evalSparse_inNatPhi
  cases u <;> cases v <;> cases w <;> rfl

private theorem cWitness_term_isHomog (u v w x : I25) :
    IsHomog (lenI25 u + lenI25 v) (polyMul (cWitness u v w) (xiWitness w x)) := by
  by_cases hle : lenI25 w ≤ lenI25 u + lenI25 v
  · have hdeg : (lenI25 u + lenI25 v - lenI25 w) + lenI25 w = lenI25 u + lenI25 v := by omega
    rw [← hdeg]
    exact polyMul_isHomog ((cWitness_homog u v w).2 hle) (xiWitness_isHomog w x)
  · have hz : PolyEq (cWitness u v w) polyZero := (cWitness_homog u v w).1 (by omega)
    intro i j _
    unfold polyMul
    apply sumNat_eq_zero; intro a _
    apply sumNat_eq_zero; intro b _
    rw [hz a b]; exact zphi_zero_mul _

private def sparseSumI25 (f : I25 → List (Nat × Nat × ZPhi)) : List (Nat × Nat × ZPhi) :=
  f .e ++ (f .s1 ++ (f .s2 ++ (f .s12 ++ (f .s21 ++ (f .s121 ++ (f .s212 ++ (f .s1212 ++ (f .s2121 ++ f .w0))))))))

private theorem evalSparse_append_at (l1 l2 : List (Nat × Nat × ZPhi)) (i j : Nat) :
    evalSparse (l1 ++ l2) i j = ZPhi.add (evalSparse l1 i j) (evalSparse l2 i j) :=
  evalSparse_append l1 l2 i j

private theorem evalSparse_sumI25 (f : I25 → List (Nat × Nat × ZPhi)) :
    PolyEq (sumI25 (fun w => evalSparse (f w))) (evalSparse (sparseSumI25 f)) := by
  intro i j
  unfold sumI25 sparseSumI25 polyAdd
  dsimp only
  simp only [evalSparse_append_at]

private theorem cWitness_mul (u v x : I25) :
    PolyEq (polyMul (xiWitness u x) (xiWitness v x))
      (sumI25 (fun w => polyMul (cWitness u v w) (xiWitness w x))) := by
  have hlhs : PolyEq (polyMul (xiWitness u x) (xiWitness v x))
      (evalSparse (sparseMul (xiTerms u x) (xiTerms v x))) :=
    polyMul_evalSparse (xiTerms u x) (xiTerms v x)
  have hrhs : PolyEq (sumI25 (fun w => polyMul (cWitness u v w) (xiWitness w x)))
      (evalSparse (sparseSumI25 (fun w => sparseMul (cTerms u v w) (xiTerms w x)))) := by
    intro i j
    have hterm : ∀ w, polyMul (cWitness u v w) (xiWitness w x) i j =
        evalSparse (sparseMul (cTerms u v w) (xiTerms w x)) i j :=
      fun w => polyMul_evalSparse (cTerms u v w) (xiTerms w x) i j
    have h1 : sumI25 (fun w => polyMul (cWitness u v w) (xiWitness w x)) i j =
        sumI25 (fun w => evalSparse (sparseMul (cTerms u v w) (xiTerms w x))) i j := by
      unfold sumI25 polyAdd
      dsimp only
      rw [hterm .e, hterm .s1, hterm .s2, hterm .s12, hterm .s21,
          hterm .s121, hterm .s212, hterm .s1212, hterm .s2121, hterm .w0]
    exact h1.trans (evalSparse_sumI25 (fun w => sparseMul (cTerms u v w) (xiTerms w x)) i j)
  intro i j
  rw [hlhs i j, hrhs i j]
  refine polyEq_of_checkHomogEq (lenI25 u + lenI25 v) _ _ ?_ ?_ ?_ i j
  · intro a b hab
    rw [← hlhs a b]
    exact polyMul_isHomog (xiWitness_isHomog u x) (xiWitness_isHomog v x) a b hab
  · intro a b hab
    rw [← hrhs a b]
    exact sumI25_isHomog (lenI25 u + lenI25 v) _ (fun w => cWitness_term_isHomog u v w x) a b hab
  · cases u <;> cases v <;> cases x <;> rfl

private theorem cWitness_s1_s1_s21 :
    PolyEq (cWitness .s1 .s1 .s21) (polyConst ZPhi.phi) := by
  intro i j
  match i, j with
  | 0, 0 => rfl
  | 0, _ + 1 => rfl
  | _ + 1, _ => rfl

end OMA.P_mo_331303

theorem OMA.solution : type_of% @OMA.S_mo_331303.main := by
  refine ⟨OMA.P_mo_331303.part1_crystallographic, OMA.P_mo_331303.part2_i25, ?_⟩
  refine ⟨OMA.P_mo_331303.xiWitness, OMA.P_mo_331303.xiWitness_isKKSchubertBasis, ?_, ?_⟩
  · intro xi' hxi'
    exact OMA.P_mo_331303.kk_unique hxi' OMA.P_mo_331303.xiWitness_isKKSchubertBasis
  · exact ⟨OMA.P_mo_331303.cWitness, OMA.P_mo_331303.cWitness_mul,
      OMA.P_mo_331303.cWitness_homog, OMA.P_mo_331303.cWitness_inNatPhi,
      OMA.P_mo_331303.cWitness_s1_s1_s21⟩
