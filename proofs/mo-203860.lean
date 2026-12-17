import OMAStatements.S_mo_203860

open OMA.S_mo_203860

private lemma add_map_zero {A B : Type} [AddCommGroup A] [AddCommGroup B]
    {f : A → B} (hf : ∀ x y : A, f (x + y) = f x + f y) : f 0 = 0 := by
  have h1 : f 0 + f 0 = f 0 := by
    rw [← hf 0 0, add_zero]
  have h2 : (f 0 + f 0) + -(f 0) = f 0 + -(f 0) := congrArg (· + -(f 0)) h1
  rw [add_assoc, add_neg_cancel, add_zero] at h2
  exact h2

private lemma add_map_neg {A B : Type} [AddCommGroup A] [AddCommGroup B]
    {f : A → B} (hf : ∀ x y : A, f (x + y) = f x + f y) (x : A) : f (-x) = -(f x) := by
  have h0 : f 0 = 0 := add_map_zero hf
  have h1 : f x + f (-x) = 0 := by
    rw [← hf x (-x), add_neg_cancel, h0]
  have h2 : -(f x) + (f x + f (-x)) = -(f x) + 0 := congrArg (-(f x) + ·) h1
  rw [← add_assoc, neg_add_cancel, zero_add, add_zero] at h2
  exact h2

private lemma add_map_sub {A B : Type} [AddCommGroup A] [AddCommGroup B]
    {f : A → B} (hf : ∀ x y : A, f (x + y) = f x + f y) (x y : A) :
    f (x - y) = f x - f y := by
  rw [sub_eq_add_neg, sub_eq_add_neg, hf, add_map_neg hf]

private lemma neg_add_pure {A : Type} [AddCommGroup A] (a b : A) : -(a + b) = -a + -b := by
  have h1 : (a + b) + (-a + -b) = 0 := by
    rw [add_assoc a b (-a + -b), add_comm (-a) (-b), ← add_assoc b (-b) (-a),
      add_neg_cancel, zero_add, add_neg_cancel]
  have h2 : -(a + b) + ((a + b) + (-a + -b)) = -(a + b) + 0 :=
    congrArg (-(a + b) + ·) h1
  rw [← add_assoc, neg_add_cancel, zero_add, add_zero] at h2
  exact h2.symm

private lemma neg_neg_pure {A : Type} [AddCommGroup A] (a : A) : -(-a) = a := by
  have h1 : -a + a = 0 := neg_add_cancel a
  have h2 : -(-a) + (-a + a) = -(-a) + 0 := congrArg (-(-a) + ·) h1
  rw [← add_assoc, neg_add_cancel, zero_add, add_zero] at h2
  exact h2.symm

private lemma add_four_rearrange {A : Type} [AddCommGroup A] (a b c d : A) :
    (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [add_assoc a b (c + d), ← add_assoc b c d, add_comm b c, add_assoc c b d,
    ← add_assoc a c (b + d)]

private lemma sub_add_sub_comm_pure {A : Type} [AddCommGroup A] (a b c d : A) :
    (a + b) - (c + d) = (a - c) + (b - d) := by
  rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add_pure, add_four_rearrange]

private lemma leibniz_comm_cancel {A : Type} [AddCommGroup A] (a b c d e f : A) :
    ((a + b) + (c + d)) - ((e + c) + (b + f)) = (a - e) + (d - f) := by
  calc
    ((a + b) + (c + d)) - ((e + c) + (b + f))
        = ((a + b) - (e + c)) + ((c + d) - (b + f)) := sub_add_sub_comm_pure _ _ _ _
    _ = ((a - e) + (b - c)) + ((c - b) + (d - f)) := by
          rw [sub_add_sub_comm_pure, sub_add_sub_comm_pure]
    _ = ((a - e) + (d - f)) + ((b - c) + (c - b)) := by
          rw [add_comm (c - b) (d - f), add_four_rearrange]
    _ = ((a - e) + (d - f)) + 0 := by
          have hz : (b - c) + (c - b) = 0 := by
            rw [sub_eq_add_neg, sub_eq_add_neg, add_assoc b (-c), ← add_assoc (-c) c (-b),
              neg_add_cancel, zero_add, add_neg_cancel]
          rw [hz]
    _ = (a - e) + (d - f) := add_zero _

private lemma jacobi_six_cancel {A : Type} [AddCommGroup A] (a b c d e f : A) :
    ((a - b) - (c - f)) + ((c - d) - (e - b)) + ((e - f) - (a - d)) = 0 := by
  have h1 : ((a - b) - (c - f)) + ((c - d) - (e - b)) = (a - d) + (f - e) := by
    rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg,
      sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add_pure, neg_add_pure,
      neg_neg_pure, neg_neg_pure]
    calc
      ((a + -b) + (-c + f)) + ((c + -d) + (-e + b))
          = ((a + -b) + (c + -d)) + ((-c + f) + (-e + b)) := add_four_rearrange _ _ _ _
      _ = ((a + -d) + (-b + c)) + ((-c + b) + (f + -e)) := by
            rw [add_comm c (-d), add_four_rearrange a (-b) (-d) c, add_comm (-e) b,
              add_four_rearrange (-c) f b (-e)]
      _ = (a + -d) + (f + -e) := by
            rw [add_comm (-c + b) (f + -e), add_four_rearrange, add_comm (-c) b,
              add_four_rearrange (-b) c b (-c), neg_add_cancel, add_neg_cancel,
              add_zero, add_zero]
  rw [h1, sub_eq_add_neg (e - f) (a - d), sub_eq_add_neg e f, sub_eq_add_neg f e,
    add_comm (e + -f) (-(a - d)), add_four_rearrange (a - d) (f + -e) (-(a - d)) (e + -f),
    add_neg_cancel, zero_add, add_assoc f (-e), ← add_assoc (-e) e (-f),
    neg_add_cancel, zero_add, add_neg_cancel]

private lemma smul_sub_pure {R A : Type} [CommRing R] [AddCommGroup A] [Module R A]
    (c : R) (u v : A) : c • (u - v) = c • u - c • v :=
  add_map_sub (fun x y => smul_add c x y) u v

private lemma sub_mul_pure {A : Type} [Ring A] (a b c : A) :
    (a - b) * c = a * c - b * c :=
  add_map_sub (f := fun x => x * c) (fun x y => add_mul x y c) a b

private lemma mul_sub_pure {A : Type} [Ring A] (a b c : A) :
    a * (b - c) = a * b - a * c :=
  add_map_sub (fun x y => mul_add a x y) b c

private lemma ring_mul_zero_pure {A : Type} [Ring A] (a : A) : a * 0 = 0 :=
  add_map_zero (fun x y => mul_add a x y)

private lemma ring_zero_mul_pure {A : Type} [Ring A] (a : A) : 0 * a = 0 :=
  add_map_zero (f := fun x => x * a) (fun x y => add_mul x y a)

theorem OMA.solution : type_of% @OMA.S_mo_203860.main := by
  intro R A B X G _ _ _ _ _ br prolong σStar actA actB hpro hactA_add hσ_eq
  rcases hpro with ⟨hpro_der, hpro_add, hpro_smul, hpro_br⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  -- (1) Commutator of derivations is a derivation, with antisymmetry and Jacobi identity
  · refine ⟨?_, ?_, ?_⟩
    · intro D₁ D₂ ⟨h1_add, h1_smul, h1_mul⟩ ⟨h2_add, h2_smul, h2_mul⟩
      refine ⟨?_, ?_, ?_⟩
      · intro u v
        change D₁ (D₂ (u + v)) - D₂ (D₁ (u + v)) =
          (D₁ (D₂ u) - D₂ (D₁ u)) + (D₁ (D₂ v) - D₂ (D₁ v))
        rw [h2_add, h1_add, h1_add, h2_add, sub_add_sub_comm_pure]
      · intro c u
        change D₁ (D₂ (c • u)) - D₂ (D₁ (c • u)) = c • (D₁ (D₂ u) - D₂ (D₁ u))
        rw [h2_smul, h1_smul, h1_smul, h2_smul, smul_sub_pure]
      · intro u v
        change D₁ (D₂ (u * v)) - D₂ (D₁ (u * v)) =
          (D₁ (D₂ u) - D₂ (D₁ u)) * v + u * (D₁ (D₂ v) - D₂ (D₁ v))
        rw [h2_mul, h1_add, h1_mul, h1_mul, h1_mul, h2_add, h2_mul, h2_mul,
          leibniz_comm_cancel, sub_mul_pure, mul_sub_pure]
    · intro D u
      change D (D u) - D (D u) = 0
      exact sub_self _
    · intro D₁ D₂ D₃ ⟨h1_add, _, _⟩ ⟨h2_add, _, _⟩ ⟨h3_add, _, _⟩ u
      change (D₁ (D₂ (D₃ u) - D₃ (D₂ u)) - (D₂ (D₃ (D₁ u)) - D₃ (D₂ (D₁ u)))) +
        (D₂ (D₃ (D₁ u) - D₁ (D₃ u)) - (D₃ (D₁ (D₂ u)) - D₁ (D₃ (D₂ u)))) +
        (D₃ (D₁ (D₂ u) - D₂ (D₁ u)) - (D₁ (D₂ (D₃ u)) - D₂ (D₁ (D₃ u)))) = 0
      rw [add_map_sub h1_add, add_map_sub h2_add, add_map_sub h3_add]
      exact jacobi_six_cancel (D₁ (D₂ (D₃ u))) (D₁ (D₃ (D₂ u))) (D₂ (D₃ (D₁ u)))
        (D₂ (D₁ (D₃ u))) (D₃ (D₁ (D₂ u))) (D₃ (D₂ (D₁ u)))
  -- (2) Kernel of a derivation is a subalgebra
  · intro D ⟨hD_add, hD_smul, hD_mul⟩
    refine ⟨add_map_zero hD_add, ?_, ?_, ?_⟩
    · have h1 : D 1 + D 1 = D 1 := by
        calc
          D 1 + D 1 = D 1 * 1 + 1 * D 1 := by rw [mul_one, one_mul]
          _ = D (1 * 1) := (hD_mul 1 1).symm
          _ = D 1 := by rw [one_mul]
      have h2 : (D 1 + D 1) + -(D 1) = D 1 + -(D 1) := congrArg (· + -(D 1)) h1
      rw [add_assoc, add_neg_cancel, add_zero] at h2
      exact h2
    · intro u v hu hv
      constructor
      · rw [hD_add, hu, hv, add_zero]
      · rw [hD_mul, hu, hv, ring_zero_mul_pure, ring_mul_zero_pure, add_zero]
    · intro c u hu
      rw [hD_smul, hu, smul_zero]
  -- (3) Killing fields of a Gromov geometric structure form a Lie subalgebra of X
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro f
      exact add_map_zero (f := fun x => prolong x (σStar f)) (fun x y => hpro_add x y (σStar f))
    · intro x y hx hy f
      rw [hpro_add, hx f, hy f, add_zero]
    · intro c x hx f
      rw [hpro_smul, hx f, smul_zero]
    · intro x hx f
      have hneg : prolong (-x) (σStar f) = -(prolong x (σStar f)) :=
        add_map_neg (f := fun u => prolong u (σStar f)) (fun u v => hpro_add u v (σStar f)) x
      rw [hneg, hx f, neg_zero]
    · intro x y hx hy f
      rw [hpro_br]
      change prolong x (prolong y (σStar f)) - prolong y (prolong x (σStar f)) = 0
      rw [hy f, hx f, add_map_zero (hpro_der x).1, add_map_zero (hpro_der y).1, sub_self]
  -- (4) G-invariance closure under commutator and orbit propagation along σStar
  · constructor
    · intro D₁ D₂ h1 h2 g u
      change D₁ (D₂ (actA g u)) - D₂ (D₁ (actA g u)) = actA g (D₁ (D₂ u) - D₂ (D₁ u))
      rw [h2 g u, h1 g (D₂ u), h1 g u, h2 g (D₁ u), add_map_sub (hactA_add g)]
    · intro D hD f hf g
      rw [hσ_eq g f, hD g (σStar f), hf, add_map_zero (hactA_add g)]
