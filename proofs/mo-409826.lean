import OMAStatements.S_mo_409826

namespace OMA_mo_409826_Proof

open OMA.S_mo_409826

/-! ### Part 1: Group Factorization Criterion -/

private theorem grp_mul_right_inv (G : GroupData) (a : G.Carrier) : G.mul a (G.inv a) = G.one := by
  have h1 : G.mul (G.inv (G.mul a (G.inv a))) (G.mul a (G.inv a)) = G.one :=
    G.mul_left_inv _
  have h2 : G.mul (G.mul a (G.inv a)) (G.mul a (G.inv a)) = G.mul a (G.inv a) := by
    rw [G.mul_assoc, ← G.mul_assoc (G.inv a), G.mul_left_inv, G.one_mul]
  have h3 := congrArg (fun x => G.mul (G.inv (G.mul a (G.inv a))) x) h2
  rw [← G.mul_assoc, h1, G.one_mul] at h3
  exact h3

private theorem grp_mul_one (G : GroupData) (a : G.Carrier) : G.mul a G.one = a := by
  rw [← G.mul_left_inv a, ← G.mul_assoc, grp_mul_right_inv, G.one_mul]

private theorem grp_hom_one {G H : GroupData} (f : GroupHom G H) : f.toFun G.one = H.one := by
  have h : H.mul (f.toFun G.one) (f.toFun G.one) = f.toFun G.one := by
    rw [← f.map_mul, G.one_mul]
  have h2 := congrArg (fun x => H.mul (H.inv (f.toFun G.one)) x) h
  rw [← H.mul_assoc, H.mul_left_inv, H.one_mul] at h2
  exact h2

private theorem grp_hom_inv {G H : GroupData} (f : GroupHom G H) (a : G.Carrier) :
    f.toFun (G.inv a) = H.inv (f.toFun a) := by
  have h : H.mul (f.toFun (G.inv a)) (f.toFun a) = H.one := by
    rw [← f.map_mul, G.mul_left_inv, grp_hom_one]
  have h2 := congrArg (fun x => H.mul x (H.inv (f.toFun a))) h
  rw [H.mul_assoc, grp_mul_right_inv, grp_mul_one, H.one_mul] at h2
  exact h2

private theorem part1 (S : ExactSeqWithSec) (H : GroupData) (ρ : GroupHom S.G H) :
    (FactorsThrough S.π ρ ↔ ∀ k : S.K.Carrier, ρ.toFun (S.ι.toFun k) = H.one) ∧
    (∀ (sp : InertiaKernelSplit S),
      FactorsThrough S.π ρ ↔
        (∀ p : sp.P.Carrier, ρ.toFun (S.ι.toFun (sp.embP.toFun p)) = H.one) ∧
        (∀ t : sp.Tprim.Carrier, ρ.toFun (S.ι.toFun (sp.embT.toFun t)) = H.one)) := by
  have hcrit : FactorsThrough S.π ρ ↔ ∀ k : S.K.Carrier, ρ.toFun (S.ι.toFun k) = H.one := by
    constructor
    · rintro ⟨ρbar, hρbar⟩ k
      rw [← hρbar (S.ι.toFun k), S.π_ι, grp_hom_one]
    · intro hker
      have hsame : ∀ g1 g2 : S.G.Carrier, S.π.toFun g1 = S.π.toFun g2 → ρ.toFun g1 = ρ.toFun g2 := by
        intro g1 g2 hπ
        have h1 : S.π.toFun (S.G.mul g1 (S.G.inv g2)) = S.Q.one := by
          rw [S.π.map_mul, grp_hom_inv, hπ, grp_mul_right_inv]
        obtain ⟨k, hk⟩ := S.exact _ h1
        have h2 : H.mul (ρ.toFun g1) (H.inv (ρ.toFun g2)) = H.one := by
          rw [← grp_hom_inv, ← ρ.map_mul, ← hk, hker k]
        have h3 := congrArg (fun x => H.mul x (ρ.toFun g2)) h2
        rw [H.mul_assoc, H.mul_left_inv, grp_mul_one, H.one_mul] at h3
        exact h3
      refine ⟨⟨fun q => ρ.toFun (S.sec q), fun q1 q2 => ?_⟩, fun g => ?_⟩
      · rw [← ρ.map_mul]
        apply hsame
        rw [S.π_sec, S.π.map_mul, S.π_sec, S.π_sec]
      · apply hsame
        exact S.π_sec (S.π.toFun g)
  refine ⟨hcrit, fun sp => ?_⟩
  rw [hcrit]
  constructor
  · intro h
    exact ⟨fun p => h (sp.embP.toFun p), fun t => h (sp.embT.toFun t)⟩
  · rintro ⟨hP, hT⟩ k
    obtain ⟨p, t, rfl⟩ := sp.gen k
    rw [S.ι.map_mul, ρ.map_mul, hP p, hT t, H.one_mul]

/-! ### Part 2: Unipotent + Finite-Order Vanishing in Characteristic 0 -/

private theorem alg_add_zero {E : CharZeroFieldData} (A : UnitalEAlg E) (x : A.Carrier) :
    A.add x A.zero = x := by
  rw [A.add_comm, A.zero_add]

private theorem alg_add_right_neg {E : CharZeroFieldData} (A : UnitalEAlg E) (x : A.Carrier) :
    A.add x (A.neg x) = A.zero := by
  rw [A.add_comm, A.add_left_neg]

private theorem alg_eq_of_add_neg_zero {E : CharZeroFieldData} (A : UnitalEAlg E) {x y : A.Carrier}
    (h : A.add x (A.neg y) = A.zero) : x = y := by
  have h1 := congrArg (fun t => A.add t y) h
  rw [A.add_assoc, A.add_left_neg, alg_add_zero, A.zero_add] at h1
  exact h1

private theorem alg_zero_mul {E : CharZeroFieldData} (A : UnitalEAlg E) (x : A.Carrier) :
    A.mul A.zero x = A.zero := by
  have h : A.add (A.mul A.zero x) (A.mul A.zero x) = A.add (A.mul A.zero x) A.zero := by
    rw [← A.right_distrib, A.zero_add, alg_add_zero]
  have h2 := congrArg (fun t => A.add (A.neg (A.mul A.zero x)) t) h
  rw [← A.add_assoc, ← A.add_assoc, A.add_left_neg, A.zero_add, A.zero_add] at h2
  exact h2

private theorem alg_mul_zero {E : CharZeroFieldData} (A : UnitalEAlg E) (x : A.Carrier) :
    A.mul x A.zero = A.zero := by
  have h : A.add (A.mul x A.zero) (A.mul x A.zero) = A.add (A.mul x A.zero) A.zero := by
    rw [← A.left_distrib, A.zero_add, alg_add_zero]
  have h2 := congrArg (fun t => A.add (A.neg (A.mul x A.zero)) t) h
  rw [← A.add_assoc, ← A.add_assoc, A.add_left_neg, A.zero_add, A.zero_add] at h2
  exact h2

private theorem alg_zero_smul {E : CharZeroFieldData} (A : UnitalEAlg E) (x : A.Carrier) :
    A.smul E.zero x = A.zero := by
  have h : A.add (A.smul E.zero x) (A.smul E.zero x) = A.add (A.smul E.zero x) A.zero := by
    rw [← A.add_smul, E.zero_add, alg_add_zero]
  have h2 := congrArg (fun t => A.add (A.neg (A.smul E.zero x)) t) h
  rw [← A.add_assoc, ← A.add_assoc, A.add_left_neg, A.zero_add, A.zero_add] at h2
  exact h2

private theorem alg_smul_zero {E : CharZeroFieldData} (A : UnitalEAlg E) (r : E.Carrier) :
    A.smul r A.zero = A.zero := by
  have h : A.add (A.smul r A.zero) (A.smul r A.zero) = A.add (A.smul r A.zero) A.zero := by
    rw [← A.smul_add, A.zero_add, alg_add_zero]
  have h2 := congrArg (fun t => A.add (A.neg (A.smul r A.zero)) t) h
  rw [← A.add_assoc, ← A.add_assoc, A.add_left_neg, A.zero_add, A.zero_add] at h2
  exact h2

private theorem alg_mul_neg {E : CharZeroFieldData} (A : UnitalEAlg E) (x y : A.Carrier) :
    A.mul x (A.neg y) = A.neg (A.mul x y) := by
  have h : A.add (A.mul x (A.neg y)) (A.mul x y) = A.zero := by
    rw [← A.left_distrib, A.add_left_neg, alg_mul_zero]
  have h2 := congrArg (fun t => A.add t (A.neg (A.mul x y))) h
  rw [A.add_assoc, alg_add_right_neg, alg_add_zero, A.zero_add] at h2
  exact h2

private theorem algPow_mul_comm {E : CharZeroFieldData} (A : UnitalEAlg E) (a : A.Carrier) :
    ∀ n : Nat, A.mul (algPow A a n) a = A.mul a (algPow A a n)
  | 0 => by dsimp only [algPow]; rw [A.one_mul, A.mul_one]
  | n + 1 => by dsimp only [algPow]; rw [A.mul_assoc, algPow_mul_comm A a n]

private def geomSum {E : CharZeroFieldData} (A : UnitalEAlg E) (T : A.Carrier) : Nat → A.Carrier
  | 0 => A.zero
  | m + 1 => A.add (geomSum A T m) (algPow A T m)

private theorem geomSum_mul_sub_one {E : CharZeroFieldData} (A : UnitalEAlg E) (T : A.Carrier) :
    ∀ m : Nat, A.mul (geomSum A T m) (A.add T (A.neg A.one)) = A.add (algPow A T m) (A.neg A.one)
  | 0 => by
    dsimp only [geomSum, algPow]
    rw [alg_zero_mul, alg_add_right_neg]
  | m + 1 => by
    dsimp only [geomSum]
    rw [A.right_distrib, geomSum_mul_sub_one A T m]
    rw [A.left_distrib, alg_mul_neg, A.mul_one, algPow_mul_comm]
    change A.add (A.add (algPow A T m) (A.neg A.one)) (A.add (algPow A T (m + 1)) (A.neg (algPow A T m))) =
      A.add (algPow A T (m + 1)) (A.neg A.one)
    rw [A.add_comm (algPow A T m) (A.neg A.one), A.add_assoc,
      ← A.add_assoc (algPow A T m), A.add_comm (algPow A T m) (algPow A T (m + 1)),
      A.add_assoc (algPow A T (m + 1)), alg_add_right_neg, alg_add_zero, A.add_comm]

private theorem algPow_fix_of_mul_zero {E : CharZeroFieldData} (A : UnitalEAlg E) (T y : A.Carrier)
    (hxy : A.mul (A.add T (A.neg A.one)) y = A.zero) :
    ∀ j : Nat, A.mul (algPow A T j) y = y
  | 0 => A.one_mul y
  | j + 1 => by
    dsimp only [algPow]
    rw [A.mul_assoc, algPow_fix_of_mul_zero A T y hxy j]
    have hT : A.add (A.mul T y) (A.neg y) = A.zero := by
      have hneg1 : A.mul (A.neg A.one) y = A.neg y := by
        have h : A.add (A.mul (A.neg A.one) y) y = A.zero := by
          conv => lhs; rhs; rw [← A.one_mul y]
          rw [← A.right_distrib, A.add_left_neg, alg_zero_mul]
        have h2 := congrArg (fun t => A.add t (A.neg y)) h
        rw [A.add_assoc, alg_add_right_neg, alg_add_zero, A.zero_add] at h2
        exact h2
      rw [← hneg1, ← A.right_distrib]
      exact hxy
    exact alg_eq_of_add_neg_zero A hT

private theorem geomSum_mul_fix {E : CharZeroFieldData} (A : UnitalEAlg E) (T y : A.Carrier)
    (hxy : A.mul (A.add T (A.neg A.one)) y = A.zero) :
    ∀ m : Nat, A.mul (geomSum A T m) y = A.smul (natCastF E m) y
  | 0 => by
    dsimp only [geomSum, natCastF]
    rw [alg_zero_mul, alg_zero_smul]
  | m + 1 => by
    dsimp only [geomSum, natCastF]
    rw [A.right_distrib, geomSum_mul_fix A T y hxy m, algPow_fix_of_mul_zero A T y hxy m,
      A.add_smul, A.one_smul]

private theorem natCastF_eq_rec (E : CharZeroFieldData) :
    ∀ m : Nat, natCastF E m = Nat.rec E.zero (fun _ acc => E.add acc E.one) m
  | 0 => rfl
  | m + 1 => by dsimp only [natCastF]; rw [natCastF_eq_rec E m]

private theorem natCastF_ne_zero (E : CharZeroFieldData) (m : Nat) (hm : 0 < m) :
    natCastF E m ≠ E.zero := by
  rw [natCastF_eq_rec]
  exact E.char_zero m hm

private theorem part2 (E : CharZeroFieldData) (A : UnitalEAlg E) (T : A.Carrier) (m : Nat)
    (hm : 0 < m) (hTm : algPow A T m = A.one) :
    ∀ N : Nat, algPow A (A.add T (A.neg A.one)) N = A.zero → T = A.one
  | 0, h0 => by
    dsimp only [algPow] at h0
    have hT0 : T = A.zero := by rw [← A.mul_one T, h0, alg_mul_zero]
    rw [hT0, h0]
  | 1, h1 => by
    dsimp only [algPow] at h1
    rw [A.mul_one] at h1
    exact alg_eq_of_add_neg_zero A h1
  | k + 2, hk2 => by
    apply part2 E A T m hm hTm (k + 1)
    let X := A.add T (A.neg A.one)
    have hXk1 : A.mul X (algPow A X (k + 1)) = A.zero := hk2
    have hsmul : A.smul (natCastF E m) (algPow A X (k + 1)) = A.zero := by
      rw [← geomSum_mul_fix A T (algPow A X (k + 1)) hXk1 m]
      change A.mul (geomSum A T m) (A.mul X (algPow A X k)) = A.zero
      rw [← A.mul_assoc, geomSum_mul_sub_one A T m, hTm, alg_add_right_neg, alg_zero_mul]
    have hne := natCastF_ne_zero E m hm
    have hcancel := congrArg (fun t => A.smul (E.inv (natCastF E m)) t) hsmul
    rw [← A.mul_smul, E.mul_comm, E.mul_inv_cancel _ hne, A.one_smul, alg_smul_zero] at hcancel
    exact hcancel

/-! ### Part 3: Concrete Semistable Frobenius-Monodromy Witness -/

private theorem fld_add_zero (E : CharZeroFieldData) (a : E.Carrier) : E.add a E.zero = a := by
  rw [E.add_comm, E.zero_add]

private theorem fld_mul_one (E : CharZeroFieldData) (a : E.Carrier) : E.mul a E.one = a := by
  rw [E.mul_comm, E.one_mul]

private theorem fld_zero_mul (E : CharZeroFieldData) (a : E.Carrier) : E.mul E.zero a = E.zero := by
  have h : E.add (E.mul a E.zero) (E.mul a E.zero) = E.add (E.mul a E.zero) E.zero := by
    rw [← E.left_distrib, E.zero_add, fld_add_zero]
  have h2 := congrArg (fun t => E.add (E.neg (E.mul a E.zero)) t) h
  rw [← E.add_assoc, ← E.add_assoc, E.add_left_neg, E.zero_add, E.zero_add] at h2
  rw [E.mul_comm]
  exact h2

private theorem fld_mul_zero (E : CharZeroFieldData) (a : E.Carrier) : E.mul a E.zero = E.zero := by
  rw [E.mul_comm, fld_zero_mul]

private theorem fld_add_right_neg (E : CharZeroFieldData) (a : E.Carrier) : E.add a (E.neg a) = E.zero := by
  rw [E.add_comm, E.add_left_neg]

private theorem fld_neg_zero (E : CharZeroFieldData) : E.neg E.zero = E.zero := by
  have h := E.add_left_neg E.zero
  rw [fld_add_zero] at h
  exact h

private theorem fld_mul_neg (E : CharZeroFieldData) (a b : E.Carrier) :
    E.mul a (E.neg b) = E.neg (E.mul a b) := by
  have h : E.add (E.mul a (E.neg b)) (E.mul a b) = E.zero := by
    rw [← E.left_distrib, E.add_left_neg, fld_mul_zero]
  have h2 := congrArg (fun t => E.add t (E.neg (E.mul a b))) h
  rw [E.add_assoc, fld_add_right_neg, fld_add_zero, E.zero_add] at h2
  exact h2

private theorem fld_neg_mul (E : CharZeroFieldData) (a b : E.Carrier) :
    E.mul (E.neg a) b = E.neg (E.mul a b) := by
  rw [E.mul_comm, fld_mul_neg, E.mul_comm]

private theorem fld_neg_neg (E : CharZeroFieldData) (a : E.Carrier) : E.neg (E.neg a) = a := by
  have h := E.add_left_neg (E.neg a)
  have h2 := congrArg (fun t => E.add t a) h
  rw [E.add_assoc, E.add_left_neg, fld_add_zero, E.zero_add] at h2
  exact h2

private theorem tateTau_pow (E : CharZeroFieldData) :
    ∀ q : Nat, mat2Pow (tateTau E) q = ⟨E.one, natCastF E q, E.zero, E.one⟩
  | 0 => rfl
  | q + 1 => by
    dsimp only [mat2Pow]
    rw [tateTau_pow E q]
    dsimp only [tateTau, mat2Mul, natCastF]
    congr 1
    · rw [E.one_mul, fld_mul_zero, fld_add_zero]
    · rw [E.one_mul, E.one_mul]
    · rw [fld_zero_mul, fld_mul_zero, E.zero_add]
    · rw [fld_zero_mul, E.one_mul, E.zero_add]

private theorem part3 (E : CharZeroFieldData) (q : Nat) (hq : 0 < q) :
    mat2Mul (tatePhi E q) (tatePhiInv E q) = mat2One E ∧
    mat2Mul (tatePhiInv E q) (tatePhi E q) = mat2One E ∧
    mat2Mul (mat2Mul (tatePhi E q) (tateTau E)) (tatePhiInv E q) = mat2Pow (tateTau E) q ∧
    mat2Pow (mat2Add (tateTau E) (mat2Neg (mat2One E))) 2 = mat2Zero E ∧
    tateTau E ≠ mat2One E := by
  have hq0 := natCastF_ne_zero E q hq
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [mat2Mul, tatePhi, tatePhiInv, mat2One]
    congr 1
    · rw [E.mul_inv_cancel _ hq0, fld_zero_mul, fld_add_zero]
    · rw [fld_mul_zero, fld_zero_mul, E.zero_add]
    · rw [fld_zero_mul, fld_mul_zero, E.zero_add]
    · rw [fld_zero_mul, E.one_mul, E.zero_add]
  · dsimp only [mat2Mul, tatePhi, tatePhiInv, mat2One]
    congr 1
    · rw [E.mul_comm, E.mul_inv_cancel _ hq0, fld_zero_mul, fld_add_zero]
    · rw [fld_mul_zero, fld_zero_mul, E.zero_add]
    · rw [fld_zero_mul, fld_mul_zero, E.zero_add]
    · rw [fld_zero_mul, E.one_mul, E.zero_add]
  · rw [tateTau_pow E q]
    dsimp only [mat2Mul, tatePhi, tateTau, tatePhiInv]
    congr 1 <;> simp only [E.zero_add, fld_add_zero, E.one_mul, fld_mul_one, fld_zero_mul, fld_mul_zero, E.mul_inv_cancel _ hq0]
  · dsimp only [mat2Pow, mat2Mul, mat2Add, mat2Neg, tateTau, mat2One, mat2Zero]
    congr 1 <;> simp only [E.zero_add, fld_add_zero, E.one_mul, fld_mul_one, fld_zero_mul, fld_mul_zero, fld_neg_zero, fld_add_right_neg]
  · intro h
    have hb := congrArg Mat2.b h
    exact E.zero_ne_one hb.symm

/-! ### Part 4: Sharpness Counterexamples -/

private theorem part4 :
    ¬ FactorsThrough kummerProj3 kummerChar ∧
    (∀ E : CharZeroFieldData,
      mat2Pow (wildMat3 E) 3 = mat2One E ∧ wildMat3 E ≠ mat2One E) := by
  refine ⟨?_, fun E => ⟨?_, ?_⟩⟩
  · rintro ⟨ρbar, hρbar⟩
    have h0 := hρbar (false, ⟨0, by decide⟩)
    have h1 := hρbar (true, ⟨0, by decide⟩)
    dsimp only [kummerProj3, kummerChar] at h0 h1
    rw [h0] at h1
    exact Bool.noConfusion h1
  · dsimp only [mat2Pow, mat2Mul, wildMat3, mat2One]
    congr 1 <;> simp only [E.zero_add, fld_add_zero, E.one_mul, fld_mul_one, fld_zero_mul, fld_mul_zero,
      fld_neg_zero, fld_mul_neg, fld_neg_mul, fld_neg_neg, E.add_left_neg, fld_add_right_neg]
  · intro h
    have ha := congrArg Mat2.a h
    exact E.zero_ne_one ha

end OMA_mo_409826_Proof

theorem OMA.solution : type_of% @OMA.S_mo_409826.main :=
  ⟨OMA_mo_409826_Proof.part1,
   fun E A T m N hm hTm hXN => OMA_mo_409826_Proof.part2 E A T m hm hTm N hXN,
   OMA_mo_409826_Proof.part3,
   OMA_mo_409826_Proof.part4⟩
