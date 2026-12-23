import OMAStatements.S_mo_385744

namespace OMA.S_mo_385744.Proof

open OMA.S_mo_385744

/-! ### Pillar 1: Discrete Groups and Cyclic Nerve Conjugacy Decomposition -/

lemma isConj_refl (G : GroupData) (x : G.carrier) : IsConj G x x :=
  ⟨G.one, by
    have h1 : G.inv G.one = G.one := by
      calc G.inv G.one = G.mul (G.inv G.one) G.one := (G.mul_one _).symm
        _ = G.one := G.inv_mul G.one
    rw [G.one_mul, h1, G.mul_one]⟩

lemma isConj_symm (G : GroupData) (x y : G.carrier) (h : IsConj G x y) : IsConj G y x := by
  rcases h with ⟨g, rfl⟩
  refine ⟨G.inv g, ?_⟩
  have hinv : G.inv (G.inv g) = g := by
    calc G.inv (G.inv g) = G.mul (G.inv (G.inv g)) G.one := (G.mul_one _).symm
      _ = G.mul (G.inv (G.inv g)) (G.mul (G.inv g) g) := by rw [G.inv_mul]
      _ = G.mul (G.mul (G.inv (G.inv g)) (G.inv g)) g := (G.mul_assoc _ _ _).symm
      _ = G.mul G.one g := by rw [G.inv_mul]
      _ = g := G.one_mul g
  rw [hinv, ← G.mul_assoc, ← G.mul_assoc, G.inv_mul, G.one_mul, G.mul_assoc, G.inv_mul, G.mul_one]

lemma isConj_trans (G : GroupData) (x y z : G.carrier)
    (h1 : IsConj G x y) (h2 : IsConj G y z) : IsConj G x z := by
  rcases h1 with ⟨g1, rfl⟩
  rcases h2 with ⟨g2, rfl⟩
  refine ⟨G.mul g2 g1, ?_⟩
  have hinv : G.inv (G.mul g2 g1) = G.mul (G.inv g1) (G.inv g2) := by
    calc G.inv (G.mul g2 g1)
        = G.mul (G.inv (G.mul g2 g1)) G.one := (G.mul_one _).symm
      _ = G.mul (G.inv (G.mul g2 g1)) (G.mul (G.mul g2 g1) (G.mul (G.inv g1) (G.inv g2))) := by
          rw [G.mul_assoc, ← G.mul_assoc g1 (G.inv g1), G.mul_inv, G.one_mul, G.mul_inv]
      _ = G.mul (G.mul (G.inv (G.mul g2 g1)) (G.mul g2 g1)) (G.mul (G.inv g1) (G.inv g2)) :=
          (G.mul_assoc _ _ _).symm
      _ = G.mul G.one (G.mul (G.inv g1) (G.inv g2)) := by rw [G.inv_mul]
      _ = G.mul (G.inv g1) (G.inv g2) := G.one_mul _
  rw [hinv, G.mul_assoc, G.mul_assoc, G.mul_assoc, G.mul_assoc, G.mul_assoc]

lemma prodFin_congr (G : GroupData) {m : Nat} {v w : Fin m → G.carrier}
    (h : ∀ i : Fin m, v i = w i) : prodFin G v = prodFin G w := by
  have heq : v = w := funext h
  rw [heq]

lemma prodFin_cons (G : GroupData) :
    ∀ {m : Nat} (v : Fin (m + 1) → G.carrier),
      prodFin G v = G.mul (v ⟨0, Nat.zero_lt_succ m⟩)
        (prodFin G (fun i : Fin m => v ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩))
  | 0, v => by
    simp only [prodFin, G.one_mul, G.mul_one]
  | m + 1, v => by
    change G.mul (prodFin G (fun i : Fin (m + 1) => v ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
        (v ⟨m + 1, Nat.lt_succ_self (m + 1)⟩) =
      G.mul (v ⟨0, Nat.zero_lt_succ (m + 1)⟩)
        (G.mul (prodFin G (fun i : Fin m => v ⟨i.val + 1, Nat.lt_succ_of_lt (Nat.succ_lt_succ i.isLt)⟩))
          (v ⟨m + 1, Nat.lt_succ_self (m + 1)⟩))
    rw [prodFin_cons G (fun i : Fin (m + 1) => v ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩), G.mul_assoc]

lemma simplexProd_extraDeg (G : GroupData) (n : Nat) (v : CycSimplex G n) :
    simplexProd G (extraDeg G v) = simplexProd G v := by
  dsimp [simplexProd]
  rw [prodFin_cons G (extraDeg G v)]
  dsimp [extraDeg]
  rw [G.one_mul]

lemma isConj_mul_comm (G : GroupData) (a b : G.carrier) :
    IsConj G (G.mul a b) (G.mul b a) :=
  ⟨b, by rw [G.mul_assoc, G.mul_assoc, G.mul_inv, G.mul_one]⟩

lemma simplexProd_cycOp (G : GroupData) (n : Nat) (v : CycSimplex G n) :
    IsConj G (simplexProd G v) (simplexProd G (cycOp G v)) := by
  dsimp [simplexProd]
  have hL : prodFin G v =
      G.mul (prodFin G (fun i : Fin n => v ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
            (v ⟨n, Nat.lt_succ_self n⟩) := rfl
  have hR : prodFin G (cycOp G v) =
      G.mul (v ⟨n, Nat.lt_succ_self n⟩)
            (prodFin G (fun i : Fin n => v ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)) := by
    rw [prodFin_cons G (cycOp G v)]
    dsimp [cycOp]
  rw [hL, hR]
  exact isConj_mul_comm G _ _

lemma simplexProd_faceLast (G : GroupData) (n : Nat) (v : CycSimplex G (n + 1)) :
    IsConj G (simplexProd G v) (simplexProd G (faceLast G v)) := by
  dsimp [simplexProd]
  have hL : prodFin G v =
      G.mul (prodFin G (fun i : Fin (n + 1) => v ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
            (v ⟨n + 1, Nat.lt_succ_self (n + 1)⟩) := rfl
  have hR : prodFin G (faceLast G v) =
      G.mul (v ⟨n + 1, Nat.lt_succ_self (n + 1)⟩)
            (prodFin G (fun i : Fin (n + 1) => v ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)) := by
    rw [prodFin_cons G (faceLast G v)]
    rw [prodFin_cons G (fun i : Fin (n + 1) => v ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)]
    dsimp [faceLast]
    rw [G.mul_assoc]
  rw [hL, hR]
  exact isConj_mul_comm G _ _

lemma simplexProd_faceInner (G : GroupData) :
    ∀ (n : Nat) (i : Fin (n + 1)) (v : CycSimplex G (n + 1)),
      simplexProd G (faceInner G i v) = simplexProd G v
  | 0, i, v => by
    dsimp [simplexProd, prodFin, faceInner]
    simp [G.one_mul]
  | n + 1, i, v => by
    by_cases hlast : i.val = n + 1
    · dsimp [simplexProd]
      change G.mul (prodFin G (fun j : Fin (n + 1) =>
          faceInner G i v ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩))
        (faceInner G i v ⟨n + 1, Nat.lt_succ_self (n + 1)⟩) =
        G.mul (G.mul (prodFin G (fun j : Fin (n + 1) =>
            v ⟨j.val, Nat.lt_succ_of_lt (Nat.lt_succ_of_lt j.isLt)⟩))
          (v ⟨n + 1, Nat.lt_succ_of_lt (Nat.lt_succ_self (n + 1))⟩))
        (v ⟨n + 2, Nat.lt_succ_self (n + 2)⟩)
      have h1 : prodFin G (fun j : Fin (n + 1) =>
          faceInner G i v ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) =
          prodFin G (fun j : Fin (n + 1) =>
            v ⟨j.val, Nat.lt_succ_of_lt (Nat.lt_succ_of_lt j.isLt)⟩) := by
        apply prodFin_congr
        intro j
        dsimp [faceInner]
        rw [if_pos (by omega)]
      have h2 : faceInner G i v ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ =
          G.mul (v ⟨n + 1, Nat.lt_succ_of_lt (Nat.lt_succ_self (n + 1))⟩)
                (v ⟨n + 2, Nat.lt_succ_self (n + 2)⟩) := by
        dsimp [faceInner]
        rw [if_neg (by omega), if_pos (by omega)]
        congr 1 <;> congr 1 <;> exact Fin.ext (by dsimp; omega)
      rw [h1, h2, ← G.mul_assoc]
    · have hlt : i.val < n + 1 := by omega
      let i' : Fin (n + 1) := ⟨i.val, hlt⟩
      let v' : CycSimplex G (n + 1) := fun j => v ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩
      have ih := simplexProd_faceInner G n i' v'
      dsimp [simplexProd] at ih ⊢
      change G.mul (prodFin G (fun j : Fin (n + 1) =>
          faceInner G i v ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩))
        (faceInner G i v ⟨n + 1, Nat.lt_succ_self (n + 1)⟩) =
        G.mul (prodFin G v') (v ⟨n + 2, Nat.lt_succ_self (n + 2)⟩)
      have h1 : prodFin G (fun j : Fin (n + 1) =>
          faceInner G i v ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) =
          prodFin G (faceInner G i' v') := rfl
      have h2 : faceInner G i v ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ =
          v ⟨n + 2, Nat.lt_succ_self (n + 2)⟩ := by
        dsimp [faceInner]
        rw [if_neg (by omega), if_neg (by omega)]
      rw [h1, ih, h2]

/-! ### Pillar 2: Mixed Complexes, `(d^-)^2 = 0`, and Elliptic Sector (`B = 0`) -/

lemma qvec_add_zero (V : QVec) (x : V.Carrier) : V.add x V.zero = x := by
  rw [V.add_comm, V.zero_add]

lemma qlin_map_zero {V W : QVec} (f : QLinMap V W) : f.toFun V.zero = W.zero := by
  have h1 : W.add (f.toFun V.zero) (f.toFun V.zero) = f.toFun V.zero := by
    rw [← f.map_add, V.zero_add]
  have h2 := congrArg (W.add (W.neg (f.toFun V.zero))) h1
  rw [← W.add_assoc, W.add_left_neg, W.zero_add] at h2
  exact h2

lemma cast_zero (M : MixedComplex) {a b : Int} (h : a = b) :
    (h ▸ (M.deg a).zero : (M.deg b).Carrier) = (M.deg b).zero := by
  subst h; rfl

lemma cast_add (M : MixedComplex) {a b : Int} (h : a = b) (x y : (M.deg a).Carrier) :
    (h ▸ (M.deg a).add x y : (M.deg b).Carrier) = (M.deg b).add (h ▸ x) (h ▸ y) := by
  subst h; rfl

lemma cast_b (M : MixedComplex) {a b : Int} (h : a = b) (x : (M.deg (a + 1)).Carrier) :
    (M.b b).toFun ((by rw [h] : a + 1 = b + 1) ▸ x) = h ▸ (M.b a).toFun x := by
  subst h; rfl

lemma cast_B (M : MixedComplex) {a b : Int} (h : a = b) (x : (M.deg a).Carrier) :
    (M.B b).toFun (h ▸ x) = (by rw [h] : a + 1 = b + 1) ▸ (M.B a).toFun x := by
  subst h; rfl

lemma cast_trans {α : Int → Type} {a b c : Int} (h1 : a = b) (h2 : b = c) (x : α a) :
    h2 ▸ (h1 ▸ x) = (h1.trans h2) ▸ x := by
  subst h1; subst h2; rfl

lemma negCycD_sq (M : MixedComplex) (n : Int) (x : NegCycChain M (n + 1 + 1)) (k : Nat) :
    negCycD M n (negCycD M (n + 1) x) k = negCycZero M n k := by
  cases k with
  | zero =>
    dsimp [negCycD, negCycZero]
    have h1 : negCycDeg (n + 1) 0 = negCycDeg n 0 + 1 := by dsimp [negCycDeg]; omega
    have h2 : negCycDeg (n + 1 + 1) 0 = negCycDeg (n + 1) 0 + 1 := by dsimp [negCycDeg]; omega
    rw [← cast_b M h1]
    rw [cast_trans (α := fun d => (M.deg d).Carrier) h2 (by rw [h1])]
    exact M.b_sq (negCycDeg n 0) _
  | succ k =>
    cases k with
    | zero =>
      dsimp [negCycD, negCycZero]
      rw [cast_add M (by dsimp [negCycDeg]; omega), (M.b (negCycDeg n 1)).map_add]
      have hb2 : (M.b (negCycDeg n 1)).toFun
          ((by dsimp [negCycDeg]; omega : negCycDeg (n + 1) 1 = negCycDeg n 1 + 1) ▸
            (M.b (negCycDeg (n + 1) 1)).toFun
              ((by dsimp [negCycDeg]; omega : negCycDeg (n + 1 + 1) 1 = negCycDeg (n + 1) 1 + 1) ▸ x 1)) =
          (M.deg (negCycDeg n 1)).zero := by
        have h1 : negCycDeg (n + 1) 1 = negCycDeg n 1 + 1 := by dsimp [negCycDeg]; omega
        rw [← cast_b M h1]
        rw [cast_trans (α := fun d => (M.deg d).Carrier)]
        exact M.b_sq (negCycDeg n 1) _
      rw [hb2, (M.deg (negCycDeg n 1)).zero_add]
      -- Now we have `b (B x_0) + B (b x_0) = 0`
      have hanti : ∀ (m : Int) (hm1 : negCycDeg (n + 1 + 1) 0 = m + 1)
          (hm2 : negCycDeg n 1 = m + 1)
          (hm3 : negCycDeg (n + 1) 0 = m)
          (u : (M.deg (m + 1)).Carrier),
          (M.deg (m + 1)).add
            ((M.b (m + 1)).toFun ((by omega : m + 1 + 1 = m + 1 + 1) ▸ (M.B (m + 1)).toFun u))
            ((M.B m).toFun ((M.b m).toFun u)) = (M.deg (m + 1)).zero := by
        intro m _ _ _ u
        exact M.bB_anticomm m u
      let m := negCycDeg (n + 1) 0
      have hm : negCycDeg n 1 = m + 1 := by dsimp [m, negCycDeg]; omega
      have haux : ∀ (a : Int) (ha : a = m + 1) (y : (M.deg (m + 1)).Carrier),
          (M.deg a).add
            ((M.b a).toFun ((by omega : m + 1 + 1 = a + 1) ▸ (M.B (m + 1)).toFun y))
            ((by omega : m + 1 = a) ▸ (M.B m).toFun ((M.b m).toFun y)) = (M.deg a).zero := by
        intro a ha y
        subst ha
        exact M.bB_anticomm m y
      have hcast1 : ((by dsimp [negCycDeg]; omega : negCycDeg (n + 1) 1 = negCycDeg n 1 + 1) ▸
          ((by dsimp [negCycDeg]; omega : negCycDeg (n + 1 + 1) 0 + 1 = negCycDeg (n + 1) 1) ▸
            (M.B (negCycDeg (n + 1 + 1) 0)).toFun (x 0))) =
          ((by dsimp [m, negCycDeg]; omega : m + 1 + 1 = negCycDeg n 1 + 1) ▸
            (M.B (m + 1)).toFun ((by dsimp [m, negCycDeg]; omega : negCycDeg (n + 1 + 1) 0 = m + 1) ▸ x 0)) := by
        rw [cast_B M (by dsimp [m, negCycDeg]; omega : negCycDeg (n + 1 + 1) 0 = m + 1)]
        rw [cast_trans (α := fun d => (M.deg d).Carrier), cast_trans (α := fun d => (M.deg d).Carrier)]
      rw [hcast1]
      exact haux (negCycDeg n 1) hm _
    | succ k =>
      dsimp [negCycD, negCycZero]
      rw [cast_add M (by dsimp [negCycDeg]; omega), (M.b (negCycDeg n (k + 2))).map_add]
      rw [(M.B (negCycDeg (n + 1) (k + 1))).map_add, cast_add M (by dsimp [negCycDeg]; omega)]
      have hb2 : (M.b (negCycDeg n (k + 2))).toFun
          ((by dsimp [negCycDeg]; omega : negCycDeg (n + 1) (k + 2) = negCycDeg n (k + 2) + 1) ▸
            (M.b (negCycDeg (n + 1) (k + 2))).toFun
              ((by dsimp [negCycDeg]; omega : negCycDeg (n + 1 + 1) (k + 2) = negCycDeg (n + 1) (k + 2) + 1) ▸ x (k + 2))) =
          (M.deg (negCycDeg n (k + 2))).zero := by
        have h1 : negCycDeg (n + 1) (k + 2) = negCycDeg n (k + 2) + 1 := by dsimp [negCycDeg]; omega
        rw [← cast_b M h1, cast_trans (α := fun d => (M.deg d).Carrier)]
        exact M.b_sq (negCycDeg n (k + 2)) _
      have hB2 : ((by dsimp [negCycDeg]; omega : negCycDeg (n + 1) (k + 1) + 1 = negCycDeg n (k + 2)) ▸
          (M.B (negCycDeg (n + 1) (k + 1))).toFun
            ((by dsimp [negCycDeg]; omega : negCycDeg (n + 1 + 1) k + 1 = negCycDeg (n + 1) (k + 1)) ▸
              (M.B (negCycDeg (n + 1 + 1) k)).toFun (x k))) =
          (M.deg (negCycDeg n (k + 2))).zero := by
        rw [cast_B M (by dsimp [negCycDeg]; omega : negCycDeg (n + 1 + 1) k + 1 = negCycDeg (n + 1) (k + 1))]
        rw [cast_trans (α := fun d => (M.deg d).Carrier)]
        rw [M.B_sq (negCycDeg (n + 1 + 1) k) (x k)]
        exact cast_zero M _
      rw [hb2, hB2, (M.deg (negCycDeg n (k + 2))).zero_add, qvec_add_zero]
      let m := negCycDeg (n + 1) (k + 1)
      have hm : negCycDeg n (k + 2) = m + 1 := by dsimp [m, negCycDeg]; omega
      have haux : ∀ (a : Int) (ha : a = m + 1) (y : (M.deg (m + 1)).Carrier),
          (M.deg a).add
            ((M.b a).toFun ((by omega : m + 1 + 1 = a + 1) ▸ (M.B (m + 1)).toFun y))
            ((by omega : m + 1 = a) ▸ (M.B m).toFun ((M.b m).toFun y)) = (M.deg a).zero := by
        intro a ha y
        subst ha
        exact M.bB_anticomm m y
      have hcast1 : ((by dsimp [negCycDeg]; omega : negCycDeg (n + 1) (k + 2) = negCycDeg n (k + 2) + 1) ▸
          ((by dsimp [negCycDeg]; omega : negCycDeg (n + 1 + 1) (k + 1) + 1 = negCycDeg (n + 1) (k + 2)) ▸
            (M.B (negCycDeg (n + 1 + 1) (k + 1))).toFun (x (k + 1)))) =
          ((by dsimp [m, negCycDeg]; omega : m + 1 + 1 = negCycDeg n (k + 2) + 1) ▸
            (M.B (m + 1)).toFun ((by dsimp [m, negCycDeg]; omega : negCycDeg (n + 1 + 1) (k + 1) = m + 1) ▸ x (k + 1))) := by
        rw [cast_B M (by dsimp [m, negCycDeg]; omega : negCycDeg (n + 1 + 1) (k + 1) = m + 1)]
        rw [cast_trans (α := fun d => (M.deg d).Carrier), cast_trans (α := fun d => (M.deg d).Carrier)]
      rw [hcast1]
      exact haux (negCycDeg n (k + 2)) hm _

lemma negCycD_eq_b_of_B_zero (M : MixedComplex)
    (hB : ∀ (m : Int) (u : (M.deg m).Carrier), (M.B m).toFun u = (M.deg (m + 1)).zero)
    (n : Int) (y : NegCycChain M (n + 1)) (k : Nat) :
    negCycD M n y k =
      (M.b (negCycDeg n k)).toFun
        ((by dsimp [negCycDeg]; omega : negCycDeg (n + 1) k = negCycDeg n k + 1) ▸ y k) := by
  cases k with
  | zero => rfl
  | succ k =>
    dsimp [negCycD]
    rw [hB _ (y k), cast_zero M _, qvec_add_zero]

lemma elliptic_sector (M : MixedComplex)
    (hB : ∀ (m : Int) (u : (M.deg m).Carrier), (M.B m).toFun u = (M.deg (m + 1)).zero) :
    (∀ (n : Int) (x : NegCycChain M n),
      IsNegCycCycle M n x ↔ ∀ k : Nat, IsHochCycle M (negCycDeg n k) (x k)) ∧
    (∀ (n : Int) (x : NegCycChain M n),
      IsNegCycBdry M n x → ∀ k : Nat, IsHochBdry M (negCycDeg n k) (x k)) ∧
    (∀ (n : Int) (y : NegCycChain M (n + 1)) (x : NegCycChain M n),
      (∀ k : Nat, negCycD M n y k = x k) ↔
      ∀ k : Nat, (M.b (negCycDeg n k)).toFun
        ((by dsimp [negCycDeg]; omega : negCycDeg (n + 1) k = negCycDeg n k + 1) ▸ y k) = x k) := by
  refine ⟨?_, ?_, ?_⟩
  · intro n x
    constructor
    · intro hcyc k
      have hk := hcyc k
      rw [negCycD_eq_b_of_B_zero M hB (n - 1) _ k] at hk
      rw [cast_trans (α := fun d => (M.deg d).Carrier)] at hk
      have hdeg : negCycDeg (n - 1) k = negCycDeg n k - 1 := by dsimp [negCycDeg]; omega
      have haux : ∀ (a b : Int) (hab : a = b) (u : (M.deg (a + 1)).Carrier),
          (M.b a).toFun u = (M.deg a).zero →
          (M.b b).toFun ((by rw [hab] : a + 1 = b + 1) ▸ u) = (M.deg b).zero := by
        intro a b hab u hu; subst hab; exact hu
      have h2 := haux _ _ hdeg _ hk
      rw [cast_trans (α := fun d => (M.deg d).Carrier)] at h2
      exact h2
    · intro hhoch k
      rw [negCycD_eq_b_of_B_zero M hB (n - 1) _ k, cast_trans (α := fun d => (M.deg d).Carrier)]
      have hdeg : negCycDeg n k - 1 = negCycDeg (n - 1) k := by dsimp [negCycDeg]; omega
      have haux : ∀ (a b : Int) (hab : a = b) (u : (M.deg (a + 1)).Carrier),
          (M.b a).toFun u = (M.deg a).zero →
          (M.b b).toFun ((by rw [hab] : a + 1 = b + 1) ▸ u) = (M.deg b).zero := by
        intro a b hab u hu; subst hab; exact hu
      have h2 := haux _ _ hdeg _ (hhoch k)
      rw [cast_trans (α := fun d => (M.deg d).Carrier)] at h2
      exact h2
  · intro n x ⟨y, hy⟩ k
    have hk := hy k
    rw [negCycD_eq_b_of_B_zero M hB n y k] at hk
    exact ⟨_, hk⟩
  · intro n y x
    constructor <;> intro h k
    · rw [← negCycD_eq_b_of_B_zero M hB n y k]; exact h k
    · rw [negCycD_eq_b_of_B_zero M hB n y k]; exact h k

/-! ### Pillar 3: Complete Concrete Calculation for `ℚ[ℤ]` (`laurentMixed m`) -/

lemma laurentDeg_eq_zero_of_ne (d : Int) (h0 : d ≠ 0) (h1 : d ≠ 1)
    (u : (laurentDeg d).Carrier) : u = (laurentDeg d).zero := by
  cases d with
  | ofNat k =>
    cases k with
    | zero => exact absurd rfl h0
    | succ k =>
      cases k with
      | zero => exact absurd rfl h1
      | succ _ => rfl
  | negSucc _ => rfl

lemma laurentMixed_D_zero_at_zero (m : Int) (n : Int) (y : NegCycChain (laurentMixed m) (n + 1)) :
    negCycD (laurentMixed m) n y 0 = (laurentDeg (negCycDeg n 0)).zero := rfl

lemma laurentMixed_D_succ (m : Int) (n : Int) (y : NegCycChain (laurentMixed m) (n + 1)) (k : Nat) :
    negCycD (laurentMixed m) n y (k + 1) =
      ((by dsimp [negCycDeg]; omega : negCycDeg (n + 1) k + 1 = negCycDeg n (k + 1)) ▸
        ((laurentMixed m).B (negCycDeg (n + 1) k)).toFun (y k)) := by
  dsimp [negCycD]
  exact (laurentDeg (negCycDeg n (k + 1))).zero_add _

lemma laurentMixed_zero_B (d : Int) (u : (laurentDeg d).Carrier) :
    ((laurentMixed 0).B d).toFun u = (laurentDeg (d + 1)).zero := by
  cases d with
  | ofNat k =>
    cases k with
    | zero => exact Rat.zero_mul u
    | succ _ => rfl
  | negSucc _ => rfl

lemma laurentMixed_zero_D (n : Int) (y : NegCycChain (laurentMixed 0) (n + 1)) (k : Nat) :
    negCycD (laurentMixed 0) n y k = (laurentDeg (negCycDeg n k)).zero := by
  rw [negCycD_eq_b_of_B_zero (laurentMixed 0) laurentMixed_zero_B n y k]
  rfl

lemma part3_elliptic_le_one (n : Int) (hn : n ≤ 1) :
    ∃ x : NegCycChain (laurentMixed 0) n,
      IsNegCycCycle (laurentMixed 0) n x ∧ ¬ IsNegCycBdry (laurentMixed 0) n x := by
  let k0 : Nat := ((1 - n) / 2).toNat
  have hk0 : negCycDeg n k0 = 0 ∨ negCycDeg n k0 = 1 := by
    dsimp [negCycDeg, k0]; omega
  let x : NegCycChain (laurentMixed 0) n := fun k =>
    if h : k = k0 then
      if h0 : negCycDeg n k = 0 then
        (by rw [h0]; rfl : Rat = (laurentDeg (negCycDeg n k)).Carrier) ▸ (1 : Rat)
      else if h1 : negCycDeg n k = 1 then
        (by rw [h1]; rfl : Rat = (laurentDeg (negCycDeg n k)).Carrier) ▸ (1 : Rat)
      else (laurentDeg (negCycDeg n k)).zero
    else (laurentDeg (negCycDeg n k)).zero
  refine ⟨x, fun k => laurentMixed_zero_D (n - 1) _ k, ?_⟩
  rintro ⟨y, hy⟩
  have h0 := hy k0
  rw [laurentMixed_zero_D n y k0] at h0
  dsimp [x, laurentMixed] at h0
  split at h0
  · rcases hk0 with hdeg | hdeg
    · rw [dif_pos hdeg] at h0
      have h10 : (0 : Rat) = 1 := by
        have aux : ∀ (d : Int) (hd : d = 0),
            (laurentDeg d).zero = ((by rw [hd]; rfl : Rat = (laurentDeg d).Carrier) ▸ (1 : Rat)) →
            (0 : Rat) = 1 := by
          intro d hd heq; subst hd; exact heq
        exact aux (negCycDeg n k0) hdeg h0
      exact absurd h10 (by decide)
    · rw [dif_neg (by omega), dif_pos hdeg] at h0
      have h10 : (0 : Rat) = 1 := by
        have aux : ∀ (d : Int) (hd : d = 1),
            (laurentDeg d).zero = ((by rw [hd]; rfl : Rat = (laurentDeg d).Carrier) ▸ (1 : Rat)) →
            (0 : Rat) = 1 := by
          intro d hd heq; subst hd; exact heq
        exact aux (negCycDeg n k0) hdeg h0
      exact absurd h10 (by decide)
  · next hne => exact absurd rfl hne

lemma part3_elliptic_ge_two (n : Int) (hn : 2 ≤ n)
    (x : NegCycChain (laurentMixed 0) n) (k : Nat) :
    x k = negCycZero (laurentMixed 0) n k := by
  apply laurentDeg_eq_zero_of_ne
  · dsimp [negCycDeg]; omega
  · dsimp [negCycDeg]; omega

lemma part3_hyperbolic (m : Int) (hm : m ≠ 0) :
    (∀ (n : Int), n ≠ 1 →
      ∀ (x : NegCycChain (laurentMixed m) n),
        IsNegCycCycle (laurentMixed m) n x → IsNegCycBdry (laurentMixed m) n x) ∧
    IsNegCycCycle (laurentMixed m) 1 (laurentGen1 m) ∧
    ¬ IsNegCycBdry (laurentMixed m) 1 (laurentGen1 m) ∧
    (∀ (x : NegCycChain (laurentMixed m) 1),
      IsNegCycBdry (laurentMixed m) 1 x → ∀ k : Nat, x k = negCycZero (laurentMixed m) 1 k) ∧
    (∀ (x : NegCycChain (laurentMixed m) 1),
      IsNegCycCycle (laurentMixed m) 1 x →
        ∃ r : Rat, ∀ k : Nat, x k = negCycSmul (laurentMixed m) 1 r (laurentGen1 m) k) := by
  have hm_rat : (m : Rat) ≠ 0 := by
    intro h
    have h0 : m = 0 := by
      cases m with
      | ofNat k =>
        cases k with
        | zero => rfl
        | succ k =>
          have : (Rat.ofInt (Int.ofNat (k + 1))) ≠ 0 := by
            intro hc; have := congrArg Rat.num hc; simp at this; omega
          exact absurd h this
      | negSucc k =>
        have : (Rat.ofInt (Int.negSucc k)) ≠ 0 := by
          intro hc; have := congrArg Rat.num hc; simp at this
        exact absurd h this
    exact hm h0
  -- Helper: `negCycD (laurentMixed m) 1 y k = zero` for all `y, k`
  have hD1 : ∀ (y : NegCycChain (laurentMixed m) (1 + 1)) (k : Nat),
      negCycD (laurentMixed m) 1 y k = negCycZero (laurentMixed m) 1 k := by
    intro y k
    cases k with
    | zero => rfl
    | succ k =>
      apply laurentDeg_eq_zero_of_ne
      · dsimp [negCycDeg]; omega
      · dsimp [negCycDeg]; omega
  -- Helper: `IsNegCycCycle (laurentMixed m) 1 x` holds for ALL `x`
  have hCyc1 : ∀ (x : NegCycChain (laurentMixed m) 1), IsNegCycCycle (laurentMixed m) 1 x := by
    intro x k
    cases k with
    | zero => rfl
    | succ k =>
      apply laurentDeg_eq_zero_of_ne
      · dsimp [negCycDeg]; omega
      · dsimp [negCycDeg]; omega
  refine ⟨?_, hCyc1 (laurentGen1 m), ?_, ?_, ?_⟩
  · -- `n ≠ 1`: every cycle is a boundary
    intro n hn x hcyc
    by_cases hge2 : 2 ≤ n
    · refine ⟨negCycZero (laurentMixed m) (n + 1), fun k => ?_⟩
      have h1 := laurentDeg_eq_zero_of_ne (negCycDeg n k) (by dsimp [negCycDeg]; omega)
        (by dsimp [negCycDeg]; omega) (negCycD (laurentMixed m) n (negCycZero (laurentMixed m) (n + 1)) k)
      have h2 := laurentDeg_eq_zero_of_ne (negCycDeg n k) (by dsimp [negCycDeg]; omega)
        (by dsimp [negCycDeg]; omega) (x k)
      exact h1.trans h2.symm
    · have hle0 : n ≤ 0 := by omega
      by_cases heven : n % 2 = 0
      · -- `n ≤ 0` even: `x = 0` by cycle condition at `k0 + 1`
        let k0 : Nat := ((-n) / 2).toNat
        have hk0 : negCycDeg n k0 = 0 := by dsimp [negCycDeg, k0]; omega
        have hx0 : x k0 = (laurentDeg (negCycDeg n k0)).zero := by
          have hc := hcyc (k0 + 1)
          rw [laurentMixed_D_succ m (n - 1) _ k0] at hc
          have hdeg0 : negCycDeg (n - 1 + 1) k0 = 0 := by dsimp [negCycDeg, k0]; omega
          have hdeg1 : negCycDeg (n - 1) (k0 + 1) = 1 := by dsimp [negCycDeg, k0]; omega
          have haux : ∀ (a b : Int) (ha : a = 0) (hb : b = 1) (u : (laurentDeg a).Carrier),
              ((by omega : a + 1 = b) ▸ ((laurentMixed m).B a).toFun u) = (laurentDeg b).zero →
              u = (laurentDeg a).zero := by
            intro a b ha hb u hu
            subst ha; subst hb
            let u' : Rat := u
            have hu' : (m : Rat) * u' = 0 := hu
            have hinv : (m : Rat)⁻¹ * ((m : Rat) * u') = (m : Rat)⁻¹ * 0 :=
              congrArg ((m : Rat)⁻¹ * ·) hu'
            rw [← Rat.mul_assoc, Rat.inv_mul_cancel _ hm_rat, Rat.one_mul, Rat.mul_zero] at hinv
            exact hinv
          have hu0 := haux _ _ hdeg0 hdeg1 _ hc
          have hcast_eq : ∀ (a b : Int) (hab : a = b) (u : (laurentDeg a).Carrier),
              (hab ▸ u : (laurentDeg b).Carrier) = (laurentDeg b).zero → u = (laurentDeg a).zero := by
            intro a b hab u hu; subst hab; exact hu
          exact hcast_eq _ _ _ (x k0) hu0
        refine ⟨negCycZero (laurentMixed m) (n + 1), fun k => ?_⟩
        by_cases hk : k = k0
        · subst hk
          rw [hx0]
          cases k0 with
          | zero => rfl
          | succ j =>
            rw [laurentMixed_D_succ m n (negCycZero (laurentMixed m) (n + 1)) j]
            exact (congrArg (fun u => ((by dsimp [negCycDeg]; omega :
                negCycDeg (n + 1) j + 1 = negCycDeg n (j + 1)) ▸ u))
              (qlin_map_zero ((laurentMixed m).B (negCycDeg (n + 1) j)))).trans
              (cast_zero (laurentMixed m) _)
        · have h1 := laurentDeg_eq_zero_of_ne (negCycDeg n k) (by dsimp [negCycDeg, k0]; omega)
            (by dsimp [negCycDeg, k0]; omega) (negCycD (laurentMixed m) n (negCycZero (laurentMixed m) (n + 1)) k)
          have h2 := laurentDeg_eq_zero_of_ne (negCycDeg n k) (by dsimp [negCycDeg, k0]; omega)
            (by dsimp [negCycDeg, k0]; omega) (x k)
          exact h1.trans h2.symm
      · -- `n ≤ -1` odd: `negCycDeg n k0 = 1` at `k0 = ((1 - n)/2).toNat ≥ 1`
        let k0 : Nat := ((1 - n) / 2).toNat
        have hk0_pos : 1 ≤ k0 := by dsimp [k0]; omega
        have hk0_deg : negCycDeg n k0 = 1 := by dsimp [negCycDeg, k0]; omega
        have hk0_prev : negCycDeg (n + 1) (k0 - 1) = 0 := by dsimp [negCycDeg, k0]; omega
        let xval : Rat := (by rw [hk0_deg]; rfl : (laurentDeg (negCycDeg n k0)).Carrier = Rat) ▸ x k0
        let y : NegCycChain (laurentMixed m) (n + 1) := fun j =>
          if h : j = k0 - 1 then
            (by rw [h, hk0_prev]; rfl : Rat = (laurentDeg (negCycDeg (n + 1) j)).Carrier) ▸
              ((m : Rat)⁻¹ * xval)
          else (laurentDeg (negCycDeg (n + 1) j)).zero
        refine ⟨y, fun k => ?_⟩
        by_cases hk : k = k0
        · subst hk
          have hk_eq : k0 = (k0 - 1) + 1 := by omega
          have hgoal : ∀ (j : Nat) (hj : j + 1 = k0),
              negCycD (laurentMixed m) n y (j + 1) = x (j + 1) := by
            intro j hj
            have hj' : j = k0 - 1 := by omega
            have hprev : negCycDeg (n + 1) j = 0 := by rw [hj']; exact hk0_prev
            have hdeg : negCycDeg n (j + 1) = 1 := by rw [hj]; exact hk0_deg
            rw [laurentMixed_D_succ m n y j]
            have hyj : y j = (by rw [hprev]; rfl : Rat = (laurentDeg (negCycDeg (n + 1) j)).Carrier) ▸
                ((m : Rat)⁻¹ * ((by rw [hdeg]; rfl : (laurentDeg (negCycDeg n (j + 1))).Carrier = Rat) ▸ x (j + 1))) := by
              have hcast : ∀ (k1 k2 : Nat) (h12 : k1 = k2) (hd1 : negCycDeg n k1 = 1) (hd2 : negCycDeg n k2 = 1),
                  ((by rw [hd1]; rfl : (laurentDeg (negCycDeg n k1)).Carrier = Rat) ▸ x k1) =
                  ((by rw [hd2]; rfl : (laurentDeg (negCycDeg n k2)).Carrier = Rat) ▸ x k2) := by
                intro k1 k2 h12 _ _; subst h12; rfl
              have hxval : xval = ((by rw [hdeg]; rfl : (laurentDeg (negCycDeg n (j + 1))).Carrier = Rat) ▸ x (j + 1)) :=
                hcast k0 (j + 1) hj.symm hk0_deg hdeg
              have hdif : y j = (by rw [hj', hk0_prev]; rfl : Rat = (laurentDeg (negCycDeg (n + 1) j)).Carrier) ▸
                  ((m : Rat)⁻¹ * xval) := dif_pos hj'
              rw [hdif, hxval]
            rw [hyj]
            have haux : ∀ (a b : Int) (ha : a = 0) (hb : b = 1) (u : (laurentDeg b).Carrier),
                ((by omega : a + 1 = b) ▸ ((laurentMixed m).B a).toFun
                  ((by rw [ha]; rfl : Rat = (laurentDeg a).Carrier) ▸
                    ((m : Rat)⁻¹ * ((by rw [hb]; rfl : (laurentDeg b).Carrier = Rat) ▸ u)))) = u := by
              intro a b ha hb u
              subst ha; subst hb
              let u' : Rat := u
              change (m : Rat) * ((m : Rat)⁻¹ * u') = u'
              rw [← Rat.mul_assoc, Rat.mul_inv_cancel _ hm_rat, Rat.one_mul]
            exact haux (negCycDeg (n + 1) j) (negCycDeg n (j + 1)) hprev hdeg (x (j + 1))
          have hres := hgoal (k0 - 1) hk_eq.symm
          exact (by rw [hk_eq]; exact hres)
        · have h1 := laurentDeg_eq_zero_of_ne (negCycDeg n k) (by dsimp [negCycDeg, k0]; omega)
            (by dsimp [negCycDeg, k0]; omega) (negCycD (laurentMixed m) n y k)
          have h2 := laurentDeg_eq_zero_of_ne (negCycDeg n k) (by dsimp [negCycDeg, k0]; omega)
            (by dsimp [negCycDeg, k0]; omega) (x k)
          exact h1.trans h2.symm
  · -- `¬ IsNegCycBdry (laurentMixed m) 1 (laurentGen1 m)`
    rintro ⟨y, hy⟩
    have h0 := hy 0
    rw [hD1 y 0] at h0
    change (0 : Rat) = 1 at h0
    exact absurd h0 (by decide)
  · -- Every 1-boundary is zero
    intro x ⟨y, hy⟩ k
    rw [← hy k, hD1 y k]
  · -- Every 1-cycle is a scalar multiple of `laurentGen1 m`
    intro x _
    let r : Rat := (by rfl : (laurentDeg (negCycDeg 1 0)).Carrier = Rat) ▸ x 0
    refine ⟨r, fun k => ?_⟩
    cases k with
    | zero =>
      change r = r * 1
      exact (Rat.mul_one r).symm
    | succ k =>
      have h1 := laurentDeg_eq_zero_of_ne (negCycDeg 1 (k + 1)) (by dsimp [negCycDeg]; omega)
        (by dsimp [negCycDeg]; omega) (x (k + 1))
      have h2 := laurentDeg_eq_zero_of_ne (negCycDeg 1 (k + 1)) (by dsimp [negCycDeg]; omega)
        (by dsimp [negCycDeg]; omega) (negCycSmul (laurentMixed m) 1 r (laurentGen1 m) (k + 1))
      exact h1.trans h2.symm

end OMA.S_mo_385744.Proof

theorem OMA.solution : type_of% @OMA.S_mo_385744.main :=
  ⟨fun G =>
     ⟨OMA.S_mo_385744.Proof.isConj_refl G,
      OMA.S_mo_385744.Proof.isConj_symm G,
      OMA.S_mo_385744.Proof.isConj_trans G,
      OMA.S_mo_385744.Proof.simplexProd_faceInner G,
      OMA.S_mo_385744.Proof.simplexProd_faceLast G,
      OMA.S_mo_385744.Proof.simplexProd_cycOp G,
      OMA.S_mo_385744.Proof.simplexProd_extraDeg G⟩,
   fun M =>
     ⟨OMA.S_mo_385744.Proof.negCycD_sq M,
      OMA.S_mo_385744.Proof.elliptic_sector M⟩,
   ⟨OMA.S_mo_385744.Proof.part3_elliptic_le_one,
    OMA.S_mo_385744.Proof.part3_elliptic_ge_two,
    OMA.S_mo_385744.Proof.part3_hyperbolic⟩⟩
