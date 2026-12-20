import OMAStatements.S_mo_393719

open OMA.S_mo_393719

private lemma eis_ext {x y : Eisenstein} (hre : x.re = y.re) (him : x.im = y.im) :
    x = y := by
  cases x
  cases y
  simp only at hre him
  subst hre
  subst him
  rfl

private lemma eis_zero_add (x : Eisenstein) : Eis.add Eis.zero x = x := by
  apply eis_ext <;> dsimp [Eis.add, Eis.zero] <;> ring

private lemma eis_add_zero (x : Eisenstein) : Eis.add x Eis.zero = x := by
  apply eis_ext <;> dsimp [Eis.add, Eis.zero] <;> ring

private lemma eis_zero_mul (x : Eisenstein) : Eis.mul Eis.zero x = Eis.zero := by
  apply eis_ext <;> dsimp [Eis.mul, Eis.zero] <;> ring

private lemma eis_mul_zero (x : Eisenstein) : Eis.mul x Eis.zero = Eis.zero := by
  apply eis_ext <;> dsimp [Eis.mul, Eis.zero] <;> ring

private lemma mat3_ext {A B : Mat3} (h : ∀ i j : Fin 3, A i j = B i j) : A = B :=
  funext (fun i => funext (fun j => h i j))

private lemma fin3_cases {P : Fin 3 → Prop}
    (h0 : P ⟨0, by decide⟩) (h1 : P ⟨1, by decide⟩) (h2 : P ⟨2, by decide⟩) :
    ∀ i : Fin 3, P i
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨2, _⟩ => h2

private lemma mat3_scalar_comm (c : Eisenstein) (M : Mat3) :
    Mat3.mul (Mat3.scalar c) M = Mat3.mul M (Mat3.scalar c) := by
  apply mat3_ext
  refine fin3_cases ?_ ?_ ?_ <;> refine fin3_cases ?_ ?_ ?_ <;>
    (dsimp [Mat3.mul, Mat3.scalar];
     simp only [eis_zero_mul, eis_mul_zero, eis_zero_add, eis_add_zero];
     apply eis_ext <;> dsimp [Eis.mul] <;> ring)

private lemma omega_primitive :
    Eis.mul (Eis.mul Eis.omega Eis.omega) Eis.omega = Eis.one ∧
    Eis.omega ≠ Eis.one ∧
    Eis.sub Eis.omega Eis.omega2 ≠ Eis.zero := by
  refine ⟨rfl, ?_, ?_⟩
  · intro h
    have hre : (0 : Int) = 1 := congrArg Eisenstein.re h
    exact absurd hre (by decide)
  · intro h
    have hre : (1 : Int) = 0 := congrArg Eisenstein.re h
    exact absurd hre (by decide)

private lemma uq_sl2_relations (a b : Eisenstein) :
    Mat3.mul Kmat KinvMat = Mat3.id ∧
    Mat3.mul KinvMat Kmat = Mat3.id ∧
    Mat3.mul Kmat (Emat a b) = Mat3.smul Eis.omega2 (Mat3.mul (Emat a b) Kmat) ∧
    Mat3.mul Kmat (Fmat b) = Mat3.smul Eis.omega (Mat3.mul (Fmat b) Kmat) ∧
    Mat3.smul (Eis.sub Eis.omega Eis.omega2)
      (Mat3.sub (Mat3.mul (Emat a b) (Fmat b)) (Mat3.mul (Fmat b) (Emat a b))) =
      Mat3.sub Kmat KinvMat := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply mat3_ext
    refine fin3_cases ?_ ?_ ?_ <;> refine fin3_cases ?_ ?_ ?_ <;> rfl
  · apply mat3_ext
    refine fin3_cases ?_ ?_ ?_ <;> refine fin3_cases ?_ ?_ ?_ <;> rfl
  · apply mat3_ext
    refine fin3_cases ?_ ?_ ?_ <;> refine fin3_cases ?_ ?_ ?_ <;>
      (dsimp [Mat3.mul, Mat3.smul, Kmat, Emat];
       simp only [eis_zero_mul, eis_mul_zero, eis_zero_add, eis_add_zero];
       all_goals (apply eis_ext <;>
         dsimp [Eis.add, Eis.mul, Eis.zero, Eis.one, Eis.omega, Eis.omega2] <;> ring))
  · apply mat3_ext
    refine fin3_cases ?_ ?_ ?_ <;> refine fin3_cases ?_ ?_ ?_ <;>
      (dsimp [Mat3.mul, Mat3.smul, Kmat, Fmat];
       simp only [eis_zero_mul, eis_mul_zero, eis_zero_add, eis_add_zero];
       all_goals (apply eis_ext <;>
         dsimp [Eis.add, Eis.mul, Eis.zero, Eis.one, Eis.omega, Eis.omega2] <;> ring))
  · apply mat3_ext
    refine fin3_cases ?_ ?_ ?_ <;> refine fin3_cases ?_ ?_ ?_ <;>
      (dsimp [Mat3.mul, Mat3.smul, Mat3.sub, Kmat, KinvMat, Emat, Fmat];
       simp only [eis_zero_mul, eis_mul_zero, eis_zero_add, eis_add_zero];
       all_goals (apply eis_ext <;>
         dsimp [Eis.add, Eis.sub, Eis.mul, Eis.zero, Eis.one, Eis.omega, Eis.omega2] <;> ring))

private lemma frobenius_center (a b : Eisenstein) :
    Mat3.cube (Emat a b) =
      Mat3.scalar (Eis.mul (Eis.mul (Eis.mul a a) b) (Eis.add (Eis.mul a b) Eis.one)) ∧
    Mat3.cube (Fmat b) = Mat3.scalar b ∧
    Mat3.cube Kmat = Mat3.id ∧
    ∀ M : Mat3,
      Mat3.mul (Mat3.cube (Emat a b)) M = Mat3.mul M (Mat3.cube (Emat a b)) ∧
      Mat3.mul (Mat3.cube (Fmat b)) M = Mat3.mul M (Mat3.cube (Fmat b)) ∧
      Mat3.mul (Mat3.cube Kmat) M = Mat3.mul M (Mat3.cube Kmat) := by
  have hE3 : Mat3.cube (Emat a b) =
      Mat3.scalar (Eis.mul (Eis.mul (Eis.mul a a) b) (Eis.add (Eis.mul a b) Eis.one)) := by
    apply mat3_ext
    refine fin3_cases ?_ ?_ ?_ <;> refine fin3_cases ?_ ?_ ?_ <;>
      (dsimp [Mat3.cube, Mat3.mul, Mat3.scalar, Emat];
       simp only [eis_zero_mul, eis_mul_zero, eis_zero_add, eis_add_zero];
       all_goals (apply eis_ext <;> dsimp [Eis.add, Eis.mul, Eis.zero, Eis.one] <;> ring))
  have hF3 : Mat3.cube (Fmat b) = Mat3.scalar b := by
    apply mat3_ext
    refine fin3_cases ?_ ?_ ?_ <;> refine fin3_cases ?_ ?_ ?_ <;>
      (dsimp [Mat3.cube, Mat3.mul, Mat3.scalar, Fmat];
       simp only [eis_zero_mul, eis_mul_zero, eis_zero_add, eis_add_zero];
       all_goals (apply eis_ext <;> dsimp [Eis.add, Eis.mul, Eis.zero, Eis.one] <;> ring))
  have hK3 : Mat3.cube Kmat = Mat3.id := by
    apply mat3_ext
    refine fin3_cases ?_ ?_ ?_ <;> refine fin3_cases ?_ ?_ ?_ <;> rfl
  refine ⟨hE3, hF3, hK3, ?_⟩
  intro M
  rw [hE3, hF3, hK3]
  exact ⟨mat3_scalar_comm _ M, mat3_scalar_comm b M, mat3_scalar_comm Eis.one M⟩

private lemma nonabelian_cyclic (b : Eisenstein) :
    Mat3.mul Kmat (Fmat b) ≠ Mat3.mul (Fmat b) Kmat := by
  intro heq
  have h10 : Mat3.mul Kmat (Fmat b) ⟨1, by decide⟩ ⟨0, by decide⟩ =
      Mat3.mul (Fmat b) Kmat ⟨1, by decide⟩ ⟨0, by decide⟩ :=
    congrFun (congrFun heq ⟨1, by decide⟩) ⟨0, by decide⟩
  have hre : (0 : Int) = 1 := congrArg Eisenstein.re h10
  exact absurd hre (by decide)

theorem OMA.solution : type_of% @OMA.S_mo_393719.main :=
  ⟨omega_primitive, uq_sl2_relations, frobenius_center, nonabelian_cyclic⟩
