import OMAStatements.S_mo_380487

namespace OMA.S_mo_380487

/-! ### Section A: Basic helpers for `finSum`, `ZPoly`, `polyFinSum` -/

private lemma finSum_zero {m : Nat} (f : Fin m → Int) (hf : ∀ i, f i = 0) : finSum f = 0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [finSum]
    rw [ih (fun i => f i.castSucc) (fun i => hf i.castSucc), hf (Fin.last m), Int.add_zero]

private lemma finSum_congr {m : Nat} {f g : Fin m → Int} (h : ∀ i, f i = g i) :
    finSum f = finSum g := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [finSum]
    rw [ih (fun i => h i.castSucc), h (Fin.last m)]

private lemma finSum_add {m : Nat} (f g : Fin m → Int) :
    finSum (fun i => f i + g i) = finSum f + finSum g := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [finSum]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    omega

private lemma finSum_neg {m : Nat} (f : Fin m → Int) :
    finSum (fun i => -f i) = -finSum f := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [finSum]
    rw [ih (fun i => f i.castSucc)]
    omega

private lemma finSum_mul_left {m : Nat} (c : Int) (f : Fin m → Int) :
    finSum (fun i => c * f i) = c * finSum f := by
  induction m with
  | zero => simp [finSum]
  | succ m ih =>
    simp only [finSum]
    rw [ih (fun i => f i.castSucc), Int.mul_add]

private lemma finSum_mul_right {m : Nat} (f : Fin m → Int) (c : Int) :
    finSum (fun i => f i * c) = finSum f * c := by
  induction m with
  | zero => simp [finSum]
  | succ m ih =>
    simp only [finSum]
    rw [ih (fun i => f i.castSucc), Int.add_mul]

private lemma finSum_single {m : Nat} (j : Fin m) (v : Int) :
    finSum (fun i : Fin m => if i = j then v else 0) = v := by
  induction m with
  | zero => exact j.elim0
  | succ m ih =>
    simp only [finSum]
    cases j using Fin.lastCases with
    | last =>
      have h1 : finSum (fun i : Fin m => if i.castSucc = Fin.last m then v else 0) = 0 := by
        apply finSum_zero
        intro i
        have hne : i.castSucc ≠ Fin.last m := fun h => by have := congrArg Fin.val h; simp at this; omega
        simp [hne]
      rw [h1, if_pos rfl, Int.zero_add]
    | cast j' =>
      have hne : Fin.last m ≠ j'.castSucc := fun h => by have := congrArg Fin.val h; simp at this; omega
      rw [if_neg hne, Int.add_zero]
      have h2 : (fun i : Fin m => if i.castSucc = j'.castSucc then v else 0) =
          (fun i : Fin m => if i = j' then v else 0) := by
        funext i
        by_cases h : i = j'
        · subst h; simp
        · have h' : i.castSucc ≠ j'.castSucc := fun heq => h (Fin.ext (by have := congrArg Fin.val heq; simp at this; exact this))
          simp [h, h']
      rw [h2, ih j']

private lemma finSum_succ_first {m : Nat} (g : Fin (m + 1) → Int) :
    finSum g = g ⟨0, Nat.zero_lt_succ m⟩ + finSum (fun i : Fin m => g i.succ) := by
  induction m with
  | zero => simp [finSum]
  | succ m ihm =>
    change finSum (fun i : Fin (m + 1) => g i.castSucc) + g (Fin.last (m + 1)) =
      g ⟨0, Nat.zero_lt_succ (m + 1)⟩ + (finSum (fun i : Fin m => g i.castSucc.succ) + g (Fin.last m).succ)
    rw [ihm (fun i => g i.castSucc), Int.add_assoc]
    rfl

private lemma finSum_append {a b : Nat} (F : Fin (a + b) → Int) :
    finSum F = finSum (fun i : Fin a => F ⟨i.val, by omega⟩) +
               finSum (fun j : Fin b => F ⟨a + j.val, by omega⟩) := by
  induction b with
  | zero =>
    simp only [finSum, Int.add_zero]
    exact finSum_congr (fun i => rfl)
  | succ b ihb =>
    change finSum (fun i : Fin (a + b) => F i.castSucc) + F (Fin.last (a + b)) =
      finSum (fun i : Fin a => F ⟨i.val, by omega⟩) +
      (finSum (fun j : Fin b => F ⟨a + j.val, by omega⟩) + F ⟨a + b, by omega⟩)
    rw [ihb (fun i => F i.castSucc), Int.add_assoc]
    rfl

private lemma finSum_swap {m n : Nat} (f : Fin m → Fin n → Int) :
    finSum (fun i => finSum (fun j => f i j)) = finSum (fun j => finSum (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [finSum]
    symm
    exact finSum_zero _ (fun _ => rfl)
  | succ m ih =>
    simp only [finSum]
    rw [ih (fun i j => f i.castSucc j), ← finSum_add]

private lemma finSum_shift_bound (f : Int → Int) (B1 B2 : Nat)
    (h1 : ∀ n : Int, (B1 : Int) ≤ n ∨ n ≤ -(B1 : Int) → f n = 0)
    (h2 : ∀ n : Int, (B2 : Int) ≤ n ∨ n ≤ -(B2 : Int) → f n = 0) :
    finSum (fun k : Fin (2 * B1 + 1) => f ((k.val : Int) - (B1 : Int))) =
    finSum (fun k : Fin (2 * B2 + 1) => f ((k.val : Int) - (B2 : Int))) := by
  have hstep : ∀ B : Nat,
      (∀ n : Int, (B : Int) ≤ n ∨ n ≤ -(B : Int) → f n = 0) →
      finSum (fun k : Fin (2 * B + 1) => f ((k.val : Int) - (B : Int))) =
      finSum (fun k : Fin (2 * (B + 1) + 1) => f ((k.val : Int) - ((B + 1 : Nat) : Int))) := by
    intro B hB
    rw [finSum_succ_first (m := 2 * (B + 1))]
    have hfirst : f (((0 : Nat) : Int) - ((B + 1 : Nat) : Int)) = 0 := hB _ (Or.inr (by omega))
    rw [hfirst, Int.zero_add]
    change finSum (fun k : Fin (2 * B + 1) => f ((k.val : Int) - (B : Int))) =
      finSum (fun i : Fin (2 * B + 1) => f (((i.castSucc.succ.val : Nat) : Int) - ((B + 1 : Nat) : Int))) +
      f ((((Fin.last (2 * B + 1)).succ.val : Nat) : Int) - ((B + 1 : Nat) : Int))
    have hlast0 : f ((((Fin.last (2 * B + 1)).succ.val : Nat) : Int) - ((B + 1 : Nat) : Int)) = 0 :=
      hB _ (Or.inl (by simp; omega))
    rw [hlast0, Int.add_zero]
    apply finSum_congr
    intro i
    have hi : ((i.castSucc.succ.val : Nat) : Int) - ((B + 1 : Nat) : Int) = (i.val : Int) - (B : Int) := by
      simp; omega
    rw [hi]
  have hle : ∀ (B1 B2 : Nat), B1 ≤ B2 →
      (∀ n : Int, (B1 : Int) ≤ n ∨ n ≤ -(B1 : Int) → f n = 0) →
      finSum (fun k : Fin (2 * B1 + 1) => f ((k.val : Int) - (B1 : Int))) =
      finSum (fun k : Fin (2 * B2 + 1) => f ((k.val : Int) - (B2 : Int))) := by
    intro B1 B2 hle hB1
    induction hle with
    | refl => rfl
    | @step B hB ih =>
      have hB' : B1 ≤ B := hB
      rw [ih]
      apply hstep B
      intro n hn
      apply hB1 n
      rcases hn with h | h
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)
  by_cases h : B1 ≤ B2
  · exact hle B1 B2 h h1
  · exact (hle B2 B1 (by omega) h2).symm

/-! ### Section B: Polynomial helpers -/

private lemma polyEq_refl (p : ZPoly) : polyEq p p := fun _ => rfl
private lemma polyEq_symm {p q : ZPoly} (h : polyEq p q) : polyEq q p := fun n => (h n).symm
private lemma polyEq_trans {p q r : ZPoly} (h1 : polyEq p q) (h2 : polyEq q r) : polyEq p r :=
  fun n => (h1 n).trans (h2 n)

private def polyNeg (p : ZPoly) : ZPoly where
  coeff := fun n => -p.coeff n
  bound := p.bound
  zero_above := fun n hn => by rw [p.zero_above n hn]; rfl

private def polyMonom (d : Nat) (c : Int) : ZPoly where
  coeff := fun n => if n = d then c else 0
  bound := d + 1
  zero_above := fun n hn => by
    have hne : n ≠ d := by omega
    simp [hne]

private lemma polyMul_monom_coeff (d : Nat) (c : Int) (p : ZPoly) (n : Nat) :
    (polyMul (polyMonom d c) p).coeff n = if d ≤ n then c * p.coeff (n - d) else 0 := by
  dsimp only [polyMul, polyMonom]
  by_cases hd : d ≤ n
  · rw [if_pos hd]
    have h1 : (fun k : Fin (n + 1) => (if k.val = d then c else 0) * p.coeff (n - k.val)) =
        (fun k : Fin (n + 1) => if k = ⟨d, by omega⟩ then c * p.coeff (n - d) else 0) := by
      funext k
      by_cases hk : k.val = d
      · have heq : k = ⟨d, by omega⟩ := Fin.ext hk
        rw [if_pos hk, if_pos heq, hk]
      · have hne : k ≠ ⟨d, by omega⟩ := fun heq => hk (congrArg Fin.val heq)
        rw [if_neg hk, if_neg hne, Int.zero_mul]
    rw [h1, finSum_single]
  · rw [if_neg hd]
    apply finSum_zero
    intro k
    have hne : k.val ≠ d := by omega
    rw [if_neg hne, Int.zero_mul]

private lemma polyMul_zero_left (p : ZPoly) : polyEq (polyMul polyZero p) polyZero := by
  intro n
  dsimp only [polyMul, polyZero]
  apply finSum_zero
  intro k
  exact Int.zero_mul _

private lemma polyMul_zero_right (p : ZPoly) : polyEq (polyMul p polyZero) polyZero := by
  intro n
  dsimp only [polyMul, polyZero]
  apply finSum_zero
  intro k
  exact Int.mul_zero _

private lemma polyMul_one_left (p : ZPoly) : polyEq (polyMul polyOne p) p := by
  intro n
  have h : polyOne = polyMonom 0 1 := rfl
  rw [h, polyMul_monom_coeff]
  simp

private lemma polyAdd_congr {p1 p2 q1 q2 : ZPoly} (hp : polyEq p1 p2) (hq : polyEq q1 q2) :
    polyEq (polyAdd p1 q1) (polyAdd p2 q2) := fun n => by
  dsimp only [polyAdd]; rw [hp n, hq n]

private lemma polyFinSum_coeff {m : Nat} (f : Fin m → ZPoly) (n : Nat) :
    (polyFinSum f).coeff n = finSum (fun i => (f i).coeff n) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [polyFinSum, polyAdd, finSum]
    rw [ih (fun i => f i.castSucc)]

private lemma polyFinSum_zero {m : Nat} (f : Fin m → ZPoly) (hf : ∀ i, polyEq (f i) polyZero) :
    polyEq (polyFinSum f) polyZero := by
  intro n
  rw [polyFinSum_coeff]
  exact finSum_zero _ (fun i => hf i n)

private lemma polyFinSum_single {m : Nat} (j : Fin m) (p : ZPoly) :
    polyEq (polyFinSum (fun i : Fin m => if i = j then p else polyZero)) p := by
  intro n
  rw [polyFinSum_coeff]
  have h : (fun i : Fin m => (if i = j then p else polyZero).coeff n) =
      (fun i : Fin m => if i = j then p.coeff n else 0) := by
    funext i; split <;> rfl
  rw [h, finSum_single]

/-! ### Section C: Part 1 — Infinite rank of `FreeZ` -/

private lemma freeLinComb_coeff {m : Nat} (c : Fin m → Int) (v : Fin m → FreeZ) (n : Int) :
    (freeLinComb c v).coeff n = finSum (fun i => c i * (v i).coeff n) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [freeLinComb, freeAdd, freeSmul, finSum]
    rw [ih (fun i => c i.castSucc) (fun i => v i.castSucc)]

private lemma part1a (N : Nat) (c : Fin N → Int)
    (h : freeEq (freeLinComb c (fun i : Fin N => basisO (i.val : Int))) freeZero) :
    ∀ i : Fin N, c i = 0 := by
  intro i
  have hi := h (i.val : Int)
  rw [freeLinComb_coeff] at hi
  have h1 : (fun j : Fin N => c j * (basisO (j.val : Int)).coeff (i.val : Int)) =
      (fun j : Fin N => if j = i then c i else 0) := by
    funext j
    dsimp only [basisO]
    by_cases hji : j = i
    · subst hji; simp
    · have hne : (i.val : Int) ≠ (j.val : Int) := fun heq => hji (Fin.ext (by omega))
      rw [if_neg hne, if_neg hji, Int.mul_zero]
  rw [h1, finSum_single] at hi
  exact hi

private lemma part1b (φ : FreeZ → Int × Int)
    (hadd : ∀ x y, φ (freeAdd x y) = ((φ x).1 + (φ y).1, (φ x).2 + (φ y).2))
    (hsmul : ∀ c x, φ (freeSmul c x) = (c * (φ x).1, c * (φ x).2)) :
    ∃ x y : FreeZ, φ x = φ y ∧ ¬ freeEq x y := by
  have hzero : φ freeZero = (0, 0) := by
    have h0 := hsmul 0 freeZero
    have hfz : freeSmul 0 freeZero = freeZero := rfl
    rw [hfz] at h0
    simp only [Int.zero_mul] at h0
    exact h0
  let v0 := basisO 0
  let v1 := basisO 1
  let v2 := basisO 2
  let x0 := (φ v0).1; let y0 := (φ v0).2
  let x1 := (φ v1).1; let y1 := (φ v1).2
  let x2 := (φ v2).1; let y2 := (φ v2).2
  have hlin : ∀ (c0 c1 c2 : Int),
      φ (freeAdd (freeAdd (freeSmul c0 v0) (freeSmul c1 v1)) (freeSmul c2 v2)) =
      (c0 * x0 + c1 * x1 + c2 * x2, c0 * y0 + c1 * y1 + c2 * y2) := by
    intro c0 c1 c2
    rw [hadd, hadd, hsmul, hsmul, hsmul]
  have hne_zero : ∀ (c0 c1 c2 : Int), (c0 ≠ 0 ∨ c1 ≠ 0 ∨ c2 ≠ 0) →
      ¬ freeEq (freeAdd (freeAdd (freeSmul c0 v0) (freeSmul c1 v1)) (freeSmul c2 v2)) freeZero := by
    intro c0 c1 c2 hne heq
    rcases hne with h0 | h1 | h2
    · have := heq 0; simp [freeAdd, freeSmul, freeZero, v0, v1, v2, basisO] at this; exact h0 this
    · have := heq 1; simp [freeAdd, freeSmul, freeZero, v0, v1, v2, basisO] at this; exact h1 this
    · have := heq 2; simp [freeAdd, freeSmul, freeZero, v0, v1, v2, basisO] at this; exact h2 this
  by_cases h00 : x0 = 0 ∧ y0 = 0
  · refine ⟨v0, freeZero, ?_, ?_⟩
    · rw [hzero]; exact Prod.ext h00.1 h00.2
    · intro heq; have := heq 0; simp [v0, basisO, freeZero] at this
  · by_cases hdet : x0 * y1 - y0 * x1 = 0
    · by_cases hx0 : x0 ≠ 0
      · refine ⟨freeAdd (freeAdd (freeSmul (-x1) v0) (freeSmul x0 v1)) (freeSmul 0 v2), freeZero, ?_,
                hne_zero (-x1) x0 0 (Or.inr (Or.inl hx0))⟩
        rw [hlin, hzero]
        apply Prod.ext
        · have : -x1 * x0 + x0 * x1 + 0 * x2 = 0 := by
            rw [Int.zero_mul, Int.add_zero, Int.neg_mul, Int.mul_comm x1 x0]; omega
          exact this
        · have : -x1 * y0 + x0 * y1 + 0 * y2 = 0 := by
            rw [Int.zero_mul, Int.add_zero, Int.neg_mul, Int.mul_comm x1 y0]
            omega
          exact this
      · have hy0 : y0 ≠ 0 := fun h => h00 ⟨by omega, h⟩
        have hx0_eq : x0 = 0 := by omega
        have hx1_eq : x1 = 0 := by
          rw [hx0_eq, Int.zero_mul, Int.zero_sub] at hdet
          have h1 : y0 * x1 = 0 := by omega
          rcases Int.mul_eq_zero.mp h1 with h | h
          · exact absurd h hy0
          · exact h
        refine ⟨freeAdd (freeAdd (freeSmul (-y1) v0) (freeSmul y0 v1)) (freeSmul 0 v2), freeZero, ?_,
                hne_zero (-y1) y0 0 (Or.inr (Or.inl hy0))⟩
        rw [hlin, hzero]
        apply Prod.ext
        · simp [hx0_eq, hx1_eq]
        · dsimp only; rw [Int.zero_mul, Int.add_zero, Int.neg_mul, Int.mul_comm y1 y0]; omega
    · let d := x0 * y1 - y0 * x1
      let c0 := -(x2 * y1 - y2 * x1)
      let c1 := -(x0 * y2 - y0 * x2)
      refine ⟨freeAdd (freeAdd (freeSmul c0 v0) (freeSmul c1 v1)) (freeSmul d v2), freeZero, ?_,
              hne_zero c0 c1 d (Or.inr (Or.inr hdet))⟩
      rw [hlin, hzero]
      apply Prod.ext
      · dsimp only [c0, c1, d]
        have h1 : -(x2 * y1 - y2 * x1) * x0 + -(x0 * y2 - y0 * x2) * x1 + (x0 * y1 - y0 * x1) * x2 = 0 := by
          have e1 : -(x2 * y1 - y2 * x1) * x0 = y2 * x1 * x0 - x2 * y1 * x0 := by
            rw [Int.neg_mul, Int.sub_mul, Int.neg_sub]
          have e2 : -(x0 * y2 - y0 * x2) * x1 = y0 * x2 * x1 - x0 * y2 * x1 := by
            rw [Int.neg_mul, Int.sub_mul, Int.neg_sub]
          have e3 : (x0 * y1 - y0 * x1) * x2 = x0 * y1 * x2 - y0 * x1 * x2 := Int.sub_mul _ _ _
          rw [e1, e2, e3]
          have m1 : y2 * x1 * x0 = x0 * y2 * x1 := by
            rw [Int.mul_assoc, Int.mul_comm x1 x0, ← Int.mul_assoc, Int.mul_comm y2 x0]
          have m2 : x2 * y1 * x0 = x0 * y1 * x2 := by
            rw [Int.mul_comm x2 y1, Int.mul_assoc, Int.mul_comm x2 x0, ← Int.mul_assoc, Int.mul_comm y1 x0]
          have m3 : y0 * x2 * x1 = y0 * x1 * x2 := by
            rw [Int.mul_assoc, Int.mul_comm x2 x1, ← Int.mul_assoc]
          rw [m1, m2, m3]; omega
        exact h1
      · dsimp only [c0, c1, d]
        have h2 : -(x2 * y1 - y2 * x1) * y0 + -(x0 * y2 - y0 * x2) * y1 + (x0 * y1 - y0 * x1) * y2 = 0 := by
          have e1 : -(x2 * y1 - y2 * x1) * y0 = y2 * x1 * y0 - x2 * y1 * y0 := by
            rw [Int.neg_mul, Int.sub_mul, Int.neg_sub]
          have e2 : -(x0 * y2 - y0 * x2) * y1 = y0 * x2 * y1 - x0 * y2 * y1 := by
            rw [Int.neg_mul, Int.sub_mul, Int.neg_sub]
          have e3 : (x0 * y1 - y0 * x1) * y2 = x0 * y1 * y2 - y0 * x1 * y2 := Int.sub_mul _ _ _
          rw [e1, e2, e3]
          have m1 : y2 * x1 * y0 = y0 * x1 * y2 := by
            rw [Int.mul_comm y2 x1, Int.mul_assoc, Int.mul_comm y2 y0, ← Int.mul_assoc, Int.mul_comm x1 y0]
          have m2 : x2 * y1 * y0 = y0 * x2 * y1 := by
            rw [Int.mul_assoc, Int.mul_comm y1 y0, ← Int.mul_assoc, Int.mul_comm x2 y0, Int.mul_assoc]
          have m3 : x0 * y2 * y1 = x0 * y1 * y2 := by
            rw [Int.mul_assoc, Int.mul_comm y2 y1, ← Int.mul_assoc]
          rw [m1, m2, m3]; omega
        exact h2

/-! ### Section D: Part 2 — Vanishing of `Hom(O(a), O(b))` for `a > b` and non-splitting of Euler SES -/

private lemma polyTransition_neg_zero {a b : Int} (hba : b < a) {p0 p1 : ZPoly}
    (ht : PolyTransition a b p0 p1) :
    polyEq p0 polyZero ∧ polyEq p1 polyZero := by
  have hneg_coeff : ∀ (p : ZPoly) (z : Int), z < 0 → polyCoeffInt p z = 0 := by
    intro p z hz
    cases z with
    | ofNat k => exact absurd hz (by change ¬ ((k : Int) < 0); omega)
    | negSucc k => rfl
  constructor
  · intro n
    have h := ht (n : Int)
    rw [hneg_coeff p1 (b - a - (n : Int)) (by omega)] at h
    exact h
  · intro k
    have h := ht (b - a - (k : Int))
    rw [hneg_coeff p0 (b - a - (k : Int)) (by omega)] at h
    have heq2 : b - a - (b - a - (k : Int)) = (k : Int) := by omega
    rw [heq2] at h
    exact h.symm

private lemma polyTransition_monom (d1 d2 : Int) (k : Nat) (c : Int) (hk : (k : Int) ≤ d2 - d1) :
    PolyTransition d1 d2 (polyMonom k c) (polyMonom ((d2 - d1 - k).toNat) c) := by
  have hmonom : ∀ (d : Nat) (z : Int),
      polyCoeffInt (polyMonom d c) z = if z = (d : Int) then c else 0 := by
    intro d z
    cases z with
    | ofNat m =>
      change (if m = d then c else 0) = if (m : Int) = (d : Int) then c else 0
      by_cases h : m = d
      · subst h; simp
      · have h' : (m : Int) ≠ (d : Int) := by omega
        rw [if_neg h, if_neg h']
    | negSucc m =>
      have h' : Int.negSucc m ≠ (d : Int) := by omega
      rw [if_neg h']; rfl
  intro n
  rw [hmonom k n, hmonom ((d2 - d1 - k).toNat) (d2 - d1 - n)]
  have hiff : n = (k : Int) ↔ d2 - d1 - n = (((d2 - d1 - k).toNat : Nat) : Int) := by omega
  by_cases h : n = (k : Int)
  · rw [if_pos h, if_pos (hiff.mp h)]
  · rw [if_neg h, if_neg (fun h' => h (hiff.mpr h'))]

private lemma polyTransition_zero (d1 d2 : Int) : PolyTransition d1 d2 polyZero polyZero := by
  intro n
  cases n <;> cases h : d2 - d1 - _ <;> rfl

/-! ### Section E: Part 3 — `InEulerIdeal f ↔ rkHom f = 0 ∧ degHom f = 0` and ring structure -/

private lemma rkHom_eq_of_freeEq {f g : FreeZ} (h : freeEq f g) : rkHom f = rkHom g := by
  unfold rkHom
  have h1 := finSum_shift_bound f.coeff f.bound g.bound f.zero_out (fun n hn => by rw [h n]; exact g.zero_out n hn)
  rw [h1]
  exact finSum_congr (fun k => h _)

private lemma degHom_eq_of_freeEq {f g : FreeZ} (h : freeEq f g) : degHom f = degHom g := by
  unfold degHom
  have h1 := finSum_shift_bound (fun idx => idx * f.coeff idx) f.bound g.bound
    (fun n hn => by rw [f.zero_out n hn, Int.mul_zero])
    (fun n hn => by rw [h n, g.zero_out n hn, Int.mul_zero])
  rw [h1]
  exact finSum_congr (fun k => by dsimp only; rw [h _])

private lemma rkHom_zero : rkHom freeZero = 0 := rfl
private lemma degHom_zero : degHom freeZero = 0 := rfl

private lemma rkHom_basisO (m : Int) : rkHom (basisO m) = 1 := by
  unfold rkHom
  let B := (basisO m).bound
  have hB : B = m.natAbs + 1 := rfl
  let k0 : Fin (2 * B + 1) := ⟨(m + (B : Int)).toNat, by omega⟩
  have h1 : (fun k : Fin (2 * B + 1) => (basisO m).coeff ((k.val : Int) - (B : Int))) =
      (fun k : Fin (2 * B + 1) => if k = k0 then 1 else 0) := by
    funext k
    dsimp only [basisO]
    by_cases hk : k = k0
    · subst hk
      have heq : ((k0.val : Int) - (B : Int)) = m := by dsimp only [k0]; omega
      rw [if_pos heq, if_pos rfl]
    · have hne : ((k.val : Int) - (B : Int)) ≠ m := by
        intro heq; apply hk; apply Fin.ext; dsimp only [k0]; omega
      rw [if_neg hne, if_neg hk]
  rw [h1, finSum_single]

private lemma degHom_basisO (m : Int) : degHom (basisO m) = m := by
  unfold degHom
  let B := (basisO m).bound
  have hB : B = m.natAbs + 1 := rfl
  let k0 : Fin (2 * B + 1) := ⟨(m + (B : Int)).toNat, by omega⟩
  have h1 : (fun k : Fin (2 * B + 1) =>
      let idx : Int := (k.val : Int) - (B : Int)
      idx * (basisO m).coeff idx) =
      (fun k : Fin (2 * B + 1) => if k = k0 then m else 0) := by
    funext k
    dsimp only [basisO]
    by_cases hk : k = k0
    · subst hk
      have heq : ((k0.val : Int) - (B : Int)) = m := by dsimp only [k0]; omega
      rw [heq, if_pos rfl, if_pos rfl, Int.mul_one]
    · have hne : ((k.val : Int) - (B : Int)) ≠ m := by
        intro heq; apply hk; apply Fin.ext; dsimp only [k0]; omega
      rw [if_neg hne, if_neg hk, Int.mul_zero]
  rw [h1, finSum_single]

private lemma rkHom_add (f g : FreeZ) : rkHom (freeAdd f g) = rkHom f + rkHom g := by
  unfold rkHom
  have hB : (freeAdd f g).bound = max f.bound g.bound := rfl
  dsimp only [freeAdd]
  rw [finSum_add]
  congr 1
  · exact finSum_shift_bound f.coeff (max f.bound g.bound) f.bound
      (fun n hn => f.zero_out n (by omega)) f.zero_out
  · exact finSum_shift_bound g.coeff (max f.bound g.bound) g.bound
      (fun n hn => g.zero_out n (by omega)) g.zero_out

private lemma degHom_add (f g : FreeZ) : degHom (freeAdd f g) = degHom f + degHom g := by
  unfold degHom
  dsimp only [freeAdd]
  have h1 : (fun k : Fin (2 * max f.bound g.bound + 1) =>
      ((k.val : Int) - ((max f.bound g.bound : Nat) : Int)) *
        (f.coeff ((k.val : Int) - ((max f.bound g.bound : Nat) : Int)) +
         g.coeff ((k.val : Int) - ((max f.bound g.bound : Nat) : Int)))) =
      (fun k : Fin (2 * max f.bound g.bound + 1) =>
      ((k.val : Int) - ((max f.bound g.bound : Nat) : Int)) *
        f.coeff ((k.val : Int) - ((max f.bound g.bound : Nat) : Int)) +
      ((k.val : Int) - ((max f.bound g.bound : Nat) : Int)) *
        g.coeff ((k.val : Int) - ((max f.bound g.bound : Nat) : Int))) := by
    funext k; exact Int.mul_add _ _ _
  rw [h1, finSum_add]
  congr 1
  · exact finSum_shift_bound (fun idx => idx * f.coeff idx) (max f.bound g.bound) f.bound
      (fun n hn => by rw [f.zero_out n (by omega), Int.mul_zero])
      (fun n hn => by rw [f.zero_out n hn, Int.mul_zero])
  · exact finSum_shift_bound (fun idx => idx * g.coeff idx) (max f.bound g.bound) g.bound
      (fun n hn => by rw [g.zero_out n (by omega), Int.mul_zero])
      (fun n hn => by rw [g.zero_out n hn, Int.mul_zero])

private lemma rkHom_neg (f : FreeZ) : rkHom (freeNeg f) = -rkHom f := by
  unfold rkHom; dsimp only [freeNeg]; exact finSum_neg _

private lemma degHom_neg (f : FreeZ) : degHom (freeNeg f) = -degHom f := by
  unfold degHom; dsimp only [freeNeg]
  have h : (fun k : Fin (2 * f.bound + 1) => ((k.val : Int) - (f.bound : Int)) * -f.coeff ((k.val : Int) - (f.bound : Int))) =
      (fun k : Fin (2 * f.bound + 1) => -(((k.val : Int) - (f.bound : Int)) * f.coeff ((k.val : Int) - (f.bound : Int)))) := by
    funext k; exact Int.mul_neg _ _
  rw [h, finSum_neg]

private lemma rkHom_sub (f g : FreeZ) : rkHom (freeSub f g) = rkHom f - rkHom g := by
  unfold freeSub; rw [rkHom_add, rkHom_neg]; omega

private lemma degHom_sub (f g : FreeZ) : degHom (freeSub f g) = degHom f - degHom g := by
  unfold freeSub; rw [degHom_add, degHom_neg]; omega

private lemma rkHom_smul (c : Int) (f : FreeZ) : rkHom (freeSmul c f) = c * rkHom f := by
  unfold rkHom; dsimp only [freeSmul]; exact finSum_mul_left c _

private lemma degHom_smul (c : Int) (f : FreeZ) : degHom (freeSmul c f) = c * degHom f := by
  unfold degHom; dsimp only [freeSmul]
  have h : (fun k : Fin (2 * f.bound + 1) => ((k.val : Int) - (f.bound : Int)) * (c * f.coeff ((k.val : Int) - (f.bound : Int)))) =
      (fun k : Fin (2 * f.bound + 1) => c * (((k.val : Int) - (f.bound : Int)) * f.coeff ((k.val : Int) - (f.bound : Int)))) := by
    funext k; rw [← Int.mul_assoc, Int.mul_comm _ c, Int.mul_assoc]
  rw [h, finSum_mul_left]

private lemma rkHom_linComb {k : Nat} (c : Fin k → Int) (v : Fin k → FreeZ) :
    rkHom (freeLinComb c v) = finSum (fun i => c i * rkHom (v i)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [freeLinComb, finSum]
    rw [rkHom_add, rkHom_smul, ih]

private lemma degHom_linComb {k : Nat} (c : Fin k → Int) (v : Fin k → FreeZ) :
    degHom (freeLinComb c v) = finSum (fun i => c i * degHom (v i)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [freeLinComb, finSum]
    rw [degHom_add, degHom_smul, ih]

private lemma rkHom_eulerRel (m : Int) : rkHom (eulerRel m) = 0 := by
  unfold eulerRel
  rw [rkHom_add, rkHom_sub, rkHom_smul, rkHom_basisO, rkHom_basisO, rkHom_basisO]
  omega

private lemma degHom_eulerRel (m : Int) : degHom (eulerRel m) = 0 := by
  unfold eulerRel
  rw [degHom_add, degHom_sub, degHom_smul, degHom_basisO, degHom_basisO, degHom_basisO]
  omega

private lemma rkHom_quillenRep (r d : Int) : rkHom (quillenRep r d) = r := by
  unfold quillenRep
  rw [rkHom_add, rkHom_smul, rkHom_smul, rkHom_basisO, rkHom_basisO]
  omega

private lemma degHom_quillenRep (r d : Int) : degHom (quillenRep r d) = d := by
  unfold quillenRep
  rw [degHom_add, degHom_smul, degHom_smul, degHom_basisO, degHom_basisO]
  omega

-- Closure properties of InEulerIdeal
private lemma inEulerIdeal_congr {f g : FreeZ} (hfg : freeEq f g) (hf : InEulerIdeal f) :
    InEulerIdeal g := by
  rcases hf with ⟨k, c, m, h⟩
  exact ⟨k, c, m, fun n => (hfg n).symm.trans (h n)⟩

private lemma inEulerIdeal_zero : InEulerIdeal freeZero :=
  ⟨0, Fin.elim0, Fin.elim0, fun _ => rfl⟩

private lemma inEulerIdeal_eulerRel (m : Int) : InEulerIdeal (eulerRel m) :=
  ⟨1, fun _ => 1, fun _ => m, fun n => by
    simp [freeLinComb, freeAdd, freeSmul, freeZero]⟩

private lemma inEulerIdeal_smul (a : Int) {f : FreeZ} (hf : InEulerIdeal f) :
    InEulerIdeal (freeSmul a f) := by
  rcases hf with ⟨k, c, m, h⟩
  refine ⟨k, fun i => a * c i, m, fun n => ?_⟩
  dsimp only [freeSmul]
  rw [h n, freeLinComb_coeff, freeLinComb_coeff, ← finSum_mul_left]
  exact finSum_congr (fun i => (Int.mul_assoc a (c i) _).symm)

private lemma inEulerIdeal_add {f g : FreeZ} (hf : InEulerIdeal f) (hg : InEulerIdeal g) :
    InEulerIdeal (freeAdd f g) := by
  rcases hf with ⟨k1, c1, m1, h1⟩
  rcases hg with ⟨k2, c2, m2, h2⟩
  let c : Fin (k1 + k2) → Int := fun i =>
    if h : i.val < k1 then c1 ⟨i.val, h⟩ else c2 ⟨i.val - k1, by omega⟩
  let m : Fin (k1 + k2) → Int := fun i =>
    if h : i.val < k1 then m1 ⟨i.val, h⟩ else m2 ⟨i.val - k1, by omega⟩
  refine ⟨k1 + k2, c, m, fun n => ?_⟩
  dsimp only [freeAdd]
  rw [h1 n, h2 n, freeLinComb_coeff, freeLinComb_coeff, freeLinComb_coeff, finSum_append]
  congr 1
  · apply finSum_congr; intro i; simp [c, m, i.isLt]
  · apply finSum_congr; intro j
    have hge : ¬ (k1 + j.val < k1) := by omega
    have hsub : k1 + j.val - k1 = j.val := by omega
    simp [c, m, hge, hsub]

private lemma inEulerIdeal_sub {f g : FreeZ} (hf : InEulerIdeal f) (hg : InEulerIdeal g) :
    InEulerIdeal (freeSub f g) := by
  have hneg : freeEq (freeSmul (-1) g) (freeNeg g) := fun n => by
    dsimp only [freeNeg, freeSmul]; omega
  exact inEulerIdeal_add hf (inEulerIdeal_congr hneg (inEulerIdeal_smul (-1) hg))

private lemma basisO_mod_euler (m : Int) :
    InEulerIdeal (freeSub (basisO m) (quillenRep 1 m)) := by
  have h0 : InEulerIdeal (freeSub (basisO 0) (quillenRep 1 0)) := by
    apply inEulerIdeal_congr _ inEulerIdeal_zero
    intro n; dsimp only [freeSub, freeAdd, freeNeg, freeSmul, freeZero, quillenRep, basisO]
    split <;> split <;> omega
  have h1 : InEulerIdeal (freeSub (basisO 1) (quillenRep 1 1)) := by
    apply inEulerIdeal_congr _ inEulerIdeal_zero
    intro n; dsimp only [freeSub, freeAdd, freeNeg, freeSmul, freeZero, quillenRep, basisO]
    split <;> split <;> omega
  have hstep_up : ∀ x : Int,
      InEulerIdeal (freeSub (basisO (x - 1)) (quillenRep 1 (x - 1))) →
      InEulerIdeal (freeSub (basisO x) (quillenRep 1 x)) →
      InEulerIdeal (freeSub (basisO (x + 1)) (quillenRep 1 (x + 1))) := by
    intro x hxm hx
    have hcomb := inEulerIdeal_add (inEulerIdeal_eulerRel x)
      (inEulerIdeal_sub (inEulerIdeal_smul 2 hx) hxm)
    apply inEulerIdeal_congr _ hcomb
    intro n
    dsimp only [eulerRel, freeSub, freeAdd, freeNeg, freeSmul, quillenRep, basisO]
    split <;> split <;> split <;> split <;> split <;> omega
  have hstep_dn : ∀ x : Int,
      InEulerIdeal (freeSub (basisO (x + 1)) (quillenRep 1 (x + 1))) →
      InEulerIdeal (freeSub (basisO x) (quillenRep 1 x)) →
      InEulerIdeal (freeSub (basisO (x - 1)) (quillenRep 1 (x - 1))) := by
    intro x hxp hx
    have hcomb := inEulerIdeal_add (inEulerIdeal_eulerRel x)
      (inEulerIdeal_sub (inEulerIdeal_smul 2 hx) hxp)
    apply inEulerIdeal_congr _ hcomb
    intro n
    dsimp only [eulerRel, freeSub, freeAdd, freeNeg, freeSmul, quillenRep, basisO]
    split <;> split <;> split <;> split <;> split <;> omega
  have hpos : ∀ k : Nat,
      InEulerIdeal (freeSub (basisO (k : Int)) (quillenRep 1 (k : Int))) ∧
      InEulerIdeal (freeSub (basisO ((k : Int) + 1)) (quillenRep 1 ((k : Int) + 1))) := by
    intro k
    induction k with
    | zero => exact ⟨h0, h1⟩
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      have h := hstep_up ((k : Int) + 1) (by simpa using ih.1) ih.2
      simpa [Int.natCast_succ, Int.add_assoc] using h
  have hneg : ∀ k : Nat,
      InEulerIdeal (freeSub (basisO (-(k : Int))) (quillenRep 1 (-(k : Int)))) ∧
      InEulerIdeal (freeSub (basisO (-(k : Int) + 1)) (quillenRep 1 (-(k : Int) + 1))) := by
    intro k
    induction k with
    | zero => exact ⟨h0, h1⟩
    | succ k ih =>
      refine ⟨?_, ?_⟩
      · have h := hstep_dn (-(k : Int)) ih.2 ih.1
        have heq : -(k : Int) - 1 = -((k + 1 : Nat) : Int) := by omega
        rw [heq] at h
        exact h
      · have heq : -((k + 1 : Nat) : Int) + 1 = -(k : Int) := by omega
        rw [heq]
        exact ih.1
  cases m with
  | ofNat k => exact (hpos k).1
  | negSucc k =>
    have heq : Int.negSucc k = -((k + 1 : Nat) : Int) := by omega
    rw [heq]
    exact (hneg (k + 1)).1

private lemma part3_sub_quillenRep (f : FreeZ) :
    InEulerIdeal (freeSub f (quillenRep (rkHom f) (degHom f))) := by
  let B := f.bound
  have hlin : ∀ (m : Nat) (c : Fin m → Int) (v : Fin m → FreeZ),
      (∀ i, InEulerIdeal (v i)) → InEulerIdeal (freeLinComb c v) := by
    intro m c v hv
    induction m with
    | zero => exact inEulerIdeal_zero
    | succ m ih =>
      exact inEulerIdeal_add (ih (fun i => c i.castSucc) (fun i => v i.castSucc) (fun i => hv i.castSucc))
        (inEulerIdeal_smul _ (hv (Fin.last m)))
  have hmem : InEulerIdeal (freeLinComb
      (fun k : Fin (2 * B + 1) => f.coeff ((k.val : Int) - (B : Int)))
      (fun k : Fin (2 * B + 1) => freeSub (basisO ((k.val : Int) - (B : Int)))
        (quillenRep 1 ((k.val : Int) - (B : Int))))) :=
    hlin _ _ _ (fun k => basisO_mod_euler _)
  apply inEulerIdeal_congr _ hmem
  intro n
  rw [freeLinComb_coeff]
  dsimp only [freeSub, freeAdd, freeNeg, freeSmul, quillenRep, basisO, rkHom, degHom]
  have h1 : (fun k : Fin (2 * B + 1) =>
      f.coeff ((k.val : Int) - (B : Int)) *
        ((if n = (k.val : Int) - (B : Int) then 1 else 0) +
         -((1 - ((k.val : Int) - (B : Int))) * (if n = 0 then 1 else 0) +
           ((k.val : Int) - (B : Int)) * (if n = 1 then 1 else 0)))) =
      (fun k : Fin (2 * B + 1) =>
        (if n = (k.val : Int) - (B : Int) then f.coeff ((k.val : Int) - (B : Int)) else 0) +
        -(f.coeff ((k.val : Int) - (B : Int)) * (if n = 0 then 1 else 0) -
          ((k.val : Int) - (B : Int)) * f.coeff ((k.val : Int) - (B : Int)) * (if n = 0 then 1 else 0) +
          ((k.val : Int) - (B : Int)) * f.coeff ((k.val : Int) - (B : Int)) * (if n = 1 then 1 else 0))) := by
    funext k
    let c := f.coeff ((k.val : Int) - (B : Int))
    let idx := (k.val : Int) - (B : Int)
    have hmul : c * idx = idx * c := Int.mul_comm c idx
    change c * ((if n = idx then 1 else 0) + -((1 - idx) * (if n = 0 then 1 else 0) + idx * (if n = 1 then 1 else 0))) =
      (if n = idx then c else 0) + -(c * (if n = 0 then 1 else 0) - idx * c * (if n = 0 then 1 else 0) + idx * c * (if n = 1 then 1 else 0))
    split <;> split <;> split <;> simp only [Int.mul_one, Int.mul_zero, Int.add_zero, Int.zero_add,
      Int.mul_add, Int.mul_neg, Int.mul_sub, hmul] <;> omega
  rw [h1, finSum_add, finSum_neg]
  congr 1
  · by_cases hn : (B : Int) ≤ n ∨ n ≤ -(B : Int)
    · rw [f.zero_out n hn]
      exact finSum_zero (fun k : Fin (2 * B + 1) => if n = (k.val : Int) - (B : Int) then f.coeff ((k.val : Int) - (B : Int)) else 0)
        (fun k => by
          by_cases hkn : n = (k.val : Int) - (B : Int)
          · rw [if_pos hkn, ← hkn, f.zero_out n hn]
          · rw [if_neg hkn])
    · let k0 : Fin (2 * B + 1) := ⟨(n + (B : Int)).toNat, by omega⟩
      have heq_fn : (fun k : Fin (2 * B + 1) =>
          if n = (k.val : Int) - (B : Int) then f.coeff ((k.val : Int) - (B : Int)) else 0) =
          (fun k : Fin (2 * B + 1) => if k = k0 then f.coeff n else 0) := by
        funext k
        by_cases hk : k = k0
        · subst hk
          have hkn : n = (k0.val : Int) - (B : Int) := by dsimp only [k0]; omega
          rw [if_pos hkn, if_pos rfl, ← hkn]
        · have hkn : n ≠ (k.val : Int) - (B : Int) := by
            intro heq; apply hk; apply Fin.ext; dsimp only [k0]; omega
          rw [if_neg hkn, if_neg hk]
      rw [heq_fn, finSum_single]
  · congr 1
    have hsplit : (fun k : Fin (2 * B + 1) =>
        f.coeff ((k.val : Int) - (B : Int)) * (if n = 0 then 1 else 0) -
        ((k.val : Int) - (B : Int)) * f.coeff ((k.val : Int) - (B : Int)) * (if n = 0 then 1 else 0) +
        ((k.val : Int) - (B : Int)) * f.coeff ((k.val : Int) - (B : Int)) * (if n = 1 then 1 else 0)) =
        (fun k : Fin (2 * B + 1) =>
          (f.coeff ((k.val : Int) - (B : Int)) * (if n = 0 then 1 else 0) +
          -(((k.val : Int) - (B : Int)) * f.coeff ((k.val : Int) - (B : Int)) * (if n = 0 then 1 else 0))) +
          ((k.val : Int) - (B : Int)) * f.coeff ((k.val : Int) - (B : Int)) * (if n = 1 then 1 else 0)) := by
      funext k; omega
    rw [hsplit, finSum_add, finSum_add, finSum_neg, finSum_mul_right, finSum_mul_right, finSum_mul_right]
    have hsub : finSum (fun k : Fin (2 * B + 1) => f.coeff ((k.val : Int) - (B : Int))) * (if n = 0 then 1 else 0) +
        -(finSum (fun k : Fin (2 * B + 1) => ((k.val : Int) - (B : Int)) * f.coeff ((k.val : Int) - (B : Int))) * (if n = 0 then 1 else 0)) =
        (finSum (fun k : Fin (2 * B + 1) => f.coeff ((k.val : Int) - (B : Int))) -
         finSum (fun k : Fin (2 * B + 1) => ((k.val : Int) - (B : Int)) * f.coeff ((k.val : Int) - (B : Int)))) * (if n = 0 then 1 else 0) := by
      rw [Int.sub_mul]; omega
    rw [hsub]

private lemma part3_inEulerIdeal_iff (f : FreeZ) :
    InEulerIdeal f ↔ (rkHom f = 0 ∧ degHom f = 0) := by
  constructor
  · rintro ⟨k, c, m, h⟩
    rw [rkHom_eq_of_freeEq h, degHom_eq_of_freeEq h, rkHom_linComb, degHom_linComb]
    constructor
    · exact finSum_zero _ (fun i => by rw [rkHom_eulerRel, Int.mul_zero])
    · exact finSum_zero _ (fun i => by rw [degHom_eulerRel, Int.mul_zero])
  · rintro ⟨hr, hd⟩
    have h := part3_sub_quillenRep f
    rw [hr, hd] at h
    apply inEulerIdeal_congr _ h
    intro n; simp [freeSub, freeAdd, freeNeg, freeSmul, quillenRep]

private lemma finSum_shift_int (h : FreeZ) (B : Nat) (s : Int) (hs : (h.bound : Int) + (s.natAbs : Int) ≤ (B : Int)) :
    finSum (fun m : Fin (2 * B + 1) => h.coeff (((m.val : Int) - (B : Int)) - s)) = rkHom h := by
  have hB0 : finSum (fun m : Fin (2 * B + 1) => h.coeff ((m.val : Int) - (B : Int))) = rkHom h :=
    finSum_shift_bound h.coeff B h.bound (fun n hn => h.zero_out n (by omega)) h.zero_out
  have hshift1 : ∀ t : Int, -(B : Int) - (t + 1) ≤ -(h.bound : Int) → (h.bound : Int) ≤ (B : Int) - t →
      finSum (fun m : Fin (2 * B + 1) => h.coeff (((m.val : Int) - (B : Int)) - (t + 1))) =
      finSum (fun m : Fin (2 * B + 1) => h.coeff (((m.val : Int) - (B : Int)) - t)) := by
    intro t ht1 ht2
    rw [finSum_succ_first (m := 2 * B)]
    have h0 : h.coeff ((((0 : Nat) : Int) - (B : Int)) - (t + 1)) = 0 := h.zero_out _ (Or.inr (by omega))
    rw [h0, Int.zero_add]
    change finSum (fun i : Fin (2 * B) => h.coeff (((i.succ.val : Int) - (B : Int)) - (t + 1))) =
      finSum (fun i : Fin (2 * B) => h.coeff (((i.castSucc.val : Int) - (B : Int)) - t)) +
      h.coeff ((((Fin.last (2 * B)).val : Int) - (B : Int)) - t)
    have hlast0 : h.coeff ((((Fin.last (2 * B)).val : Int) - (B : Int)) - t) = 0 :=
      h.zero_out _ (Or.inl (by simp; omega))
    rw [hlast0, Int.add_zero]
    apply finSum_congr; intro i
    have hi : (((i.succ.val : Int) - (B : Int)) - (t + 1)) = ((i.castSucc.val : Int) - (B : Int)) - t := by
      simp; omega
    rw [hi]
  have hpos : ∀ k : Nat, (h.bound : Int) + (k : Int) ≤ (B : Int) →
      finSum (fun m : Fin (2 * B + 1) => h.coeff (((m.val : Int) - (B : Int)) - (k : Int))) = rkHom h := by
    intro k
    induction k with
    | zero => intro _; simpa using hB0
    | succ k ih =>
      intro hk
      have h1 := hshift1 (k : Int) (by omega) (by omega)
      have heq : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
      rw [heq, h1]
      exact ih (by omega)
  have hneg : ∀ k : Nat, (h.bound : Int) + (k : Int) ≤ (B : Int) →
      finSum (fun m : Fin (2 * B + 1) => h.coeff (((m.val : Int) - (B : Int)) - (-(k : Int)))) = rkHom h := by
    intro k
    induction k with
    | zero => intro _; simpa using hB0
    | succ k ih =>
      intro hk
      have h1 := hshift1 (-((k + 1 : Nat) : Int)) (by omega) (by omega)
      have heq : -((k + 1 : Nat) : Int) + 1 = -(k : Int) := by omega
      rw [heq] at h1
      exact h1.symm.trans (ih (by omega))
  cases s with
  | ofNat k =>
    have hna : (Int.ofNat k).natAbs = k := rfl
    rw [hna] at hs
    exact hpos k hs
  | negSucc k =>
    have hna : (Int.negSucc k).natAbs = k + 1 := rfl
    rw [hna] at hs
    have heq : Int.negSucc k = -((k + 1 : Nat) : Int) := by omega
    rw [heq]
    exact hneg (k + 1) hs

private lemma part3_mul_hom (f g : FreeZ) :
    rkHom (freeMul f g) = rkHom f * rkHom g ∧
    degHom (freeMul f g) = rkHom f * degHom g + degHom f * rkHom g := by
  have hsum_g : ∀ idx : Int, ¬ ((f.bound : Int) ≤ idx ∨ idx ≤ -(f.bound : Int)) →
      finSum (fun m : Fin (2 * (f.bound + g.bound) + 1) =>
        g.coeff (((m.val : Int) - ((f.bound + g.bound : Nat) : Int)) - idx)) = rkHom g := by
    intro idx hidx
    exact finSum_shift_int g (f.bound + g.bound) idx (by omega)
  have hsum_dg : ∀ idx : Int, ¬ ((f.bound : Int) ≤ idx ∨ idx ≤ -(f.bound : Int)) →
      finSum (fun m : Fin (2 * (f.bound + g.bound) + 1) =>
        (((m.val : Int) - ((f.bound + g.bound : Nat) : Int)) - idx) *
        g.coeff (((m.val : Int) - ((f.bound + g.bound : Nat) : Int)) - idx)) = degHom g := by
    intro idx hidx
    let dg : FreeZ := ⟨fun n => n * g.coeff n, g.bound, fun n hn => by rw [g.zero_out n hn, Int.mul_zero]⟩
    exact finSum_shift_int dg (f.bound + g.bound) idx (by dsimp only [dg]; omega)
  constructor
  · unfold rkHom
    dsimp only [freeMul]
    rw [finSum_swap]
    have h1 : finSum (fun k : Fin (2 * f.bound + 1) =>
        finSum (fun m : Fin (2 * (f.bound + g.bound) + 1) =>
          f.coeff ((k.val : Int) - (f.bound : Int)) *
          g.coeff (((m.val : Int) - ((f.bound + g.bound : Nat) : Int)) - ((k.val : Int) - (f.bound : Int))))) =
      finSum (fun k : Fin (2 * f.bound + 1) => f.coeff ((k.val : Int) - (f.bound : Int)) * rkHom g) := by
      apply finSum_congr; intro k
      rw [finSum_mul_left]
      by_cases hk : (f.bound : Int) ≤ (k.val : Int) - (f.bound : Int) ∨
                    (k.val : Int) - (f.bound : Int) ≤ -(f.bound : Int)
      · rw [f.zero_out _ hk, Int.zero_mul, Int.zero_mul]
      · rw [hsum_g _ hk]
    rw [h1, finSum_mul_right]
    rfl
  · unfold degHom
    dsimp only [freeMul]
    have hpull : (fun m : Fin (2 * (f.bound + g.bound) + 1) =>
        ((m.val : Int) - ((f.bound + g.bound : Nat) : Int)) *
          finSum (fun k : Fin (2 * f.bound + 1) =>
            f.coeff ((k.val : Int) - (f.bound : Int)) *
            g.coeff (((m.val : Int) - ((f.bound + g.bound : Nat) : Int)) - ((k.val : Int) - (f.bound : Int))))) =
      (fun m : Fin (2 * (f.bound + g.bound) + 1) =>
        finSum (fun k : Fin (2 * f.bound + 1) =>
          f.coeff ((k.val : Int) - (f.bound : Int)) *
            ((((m.val : Int) - ((f.bound + g.bound : Nat) : Int)) - ((k.val : Int) - (f.bound : Int))) *
              g.coeff (((m.val : Int) - ((f.bound + g.bound : Nat) : Int)) - ((k.val : Int) - (f.bound : Int)))) +
          (((k.val : Int) - (f.bound : Int)) * f.coeff ((k.val : Int) - (f.bound : Int))) *
            g.coeff (((m.val : Int) - ((f.bound + g.bound : Nat) : Int)) - ((k.val : Int) - (f.bound : Int))))) := by
      funext m
      rw [← finSum_mul_left]
      apply finSum_congr; intro k
      let n : Int := (m.val : Int) - ((f.bound + g.bound : Nat) : Int)
      let i : Int := (k.val : Int) - (f.bound : Int)
      have hn : n = (n - i) + i := by omega
      change n * (f.coeff i * g.coeff (n - i)) =
        f.coeff i * ((n - i) * g.coeff (n - i)) + (i * f.coeff i) * g.coeff (n - i)
      calc n * (f.coeff i * g.coeff (n - i))
          = ((n - i) + i) * (f.coeff i * g.coeff (n - i)) := by rw [← hn]
        _ = (n - i) * (f.coeff i * g.coeff (n - i)) + i * (f.coeff i * g.coeff (n - i)) := Int.add_mul _ _ _
        _ = f.coeff i * ((n - i) * g.coeff (n - i)) + (i * f.coeff i) * g.coeff (n - i) := by
          congr 1
          · rw [← Int.mul_assoc, Int.mul_comm (n - i) (f.coeff i), Int.mul_assoc]
          · rw [← Int.mul_assoc]
    rw [hpull, finSum_swap]
    have hsplit : finSum (fun k : Fin (2 * f.bound + 1) =>
        finSum (fun m : Fin (2 * (f.bound + g.bound) + 1) =>
          f.coeff ((k.val : Int) - (f.bound : Int)) *
            ((((m.val : Int) - ((f.bound + g.bound : Nat) : Int)) - ((k.val : Int) - (f.bound : Int))) *
              g.coeff (((m.val : Int) - ((f.bound + g.bound : Nat) : Int)) - ((k.val : Int) - (f.bound : Int)))) +
          (((k.val : Int) - (f.bound : Int)) * f.coeff ((k.val : Int) - (f.bound : Int))) *
            g.coeff (((m.val : Int) - ((f.bound + g.bound : Nat) : Int)) - ((k.val : Int) - (f.bound : Int))))) =
      finSum (fun k : Fin (2 * f.bound + 1) =>
        f.coeff ((k.val : Int) - (f.bound : Int)) * degHom g +
        (((k.val : Int) - (f.bound : Int)) * f.coeff ((k.val : Int) - (f.bound : Int))) * rkHom g) := by
      apply finSum_congr; intro k
      rw [finSum_add, finSum_mul_left, finSum_mul_left]
      by_cases hk : (f.bound : Int) ≤ (k.val : Int) - (f.bound : Int) ∨
                    (k.val : Int) - (f.bound : Int) ≤ -(f.bound : Int)
      · rw [f.zero_out _ hk, Int.mul_zero, Int.zero_mul, Int.zero_mul, Int.zero_mul, Int.zero_mul]
      · rw [hsum_dg _ hk, hsum_g _ hk]
    rw [hsplit, finSum_add, finSum_mul_right, finSum_mul_right]
    rfl

/-! ### Section F: Part 4 — Single-summand Koszul resolution and direct sum of SESs -/

private def koszulF (m : Int) (d : Nat) :
    BundleHom (constBundle d (m - 1)) (constBundle (d + 1) m) where
  mat0 i j :=
    if i.val = j.val then polyMonom 1 (-1)
    else if i.val = j.val + 1 then polyMonom 0 1
    else polyZero
  mat1 i j :=
    if i.val = j.val then polyMonom 0 (-1)
    else if i.val = j.val + 1 then polyMonom 1 1
    else polyZero
  compat i j := by
    dsimp only [constBundle]
    by_cases h1 : i.val = j.val
    · rw [if_pos h1, if_pos h1]
      have h := polyTransition_monom (m - 1) m 1 (-1) (by omega)
      have heq : (m - (m - 1) - (1 : Nat)).toNat = 0 := by omega
      rw [heq] at h; exact h
    · rw [if_neg h1, if_neg h1]
      by_cases h2 : i.val = j.val + 1
      · rw [if_pos h2, if_pos h2]
        have h := polyTransition_monom (m - 1) m 0 1 (by omega)
        have heq : (m - (m - 1) - (0 : Nat)).toNat = 1 := by omega
        rw [heq] at h; exact h
      · rw [if_neg h2, if_neg h2]
        exact polyTransition_zero _ _

private def koszulG (m : Int) (d : Nat) :
    BundleHom (constBundle (d + 1) m) (constBundle 1 (m + (d : Int))) where
  mat0 _ i := polyMonom i.val 1
  mat1 _ i := polyMonom (d - i.val) 1
  compat _ i := by
    dsimp only [constBundle]
    have h := polyTransition_monom m (m + (d : Int)) i.val 1 (by omega)
    have heq : (m + (d : Int) - m - (i.val : Int)).toNat = d - i.val := by omega
    rw [heq] at h; exact h

private lemma applyU0_koszulF_coeff (m : Int) (d : Nat) (w : Fin d → ZPoly) (i : Fin (d + 1)) (n : Nat) :
    (applyU0 (koszulF m d) w i).coeff n =
      (if h : i.val < d then (if 1 ≤ n then -(w ⟨i.val, h⟩).coeff (n - 1) else 0) else 0) +
      (if h : 0 < i.val then (w ⟨i.val - 1, by have := i.isLt; omega⟩).coeff n else 0) := by
  dsimp only [applyU0, koszulF]
  rw [polyFinSum_coeff]
  have hterm : ∀ j : Fin d,
      (polyMul (if i.val = j.val then polyMonom 1 (-1)
                else if i.val = j.val + 1 then polyMonom 0 1
                else polyZero) (w j)).coeff n =
      (if h : i.val < d then if j = ⟨i.val, h⟩ then (if 1 ≤ n then -(w ⟨i.val, h⟩).coeff (n - 1) else 0) else 0 else 0) +
      (if h : 0 < i.val then if j = ⟨i.val - 1, by have := i.isLt; omega⟩ then (w ⟨i.val - 1, by have := i.isLt; omega⟩).coeff n else 0 else 0) := by
    intro j
    by_cases h1 : i.val = j.val
    · have hi : i.val < d := by have := j.isLt; omega
      have hjeq : j = ⟨i.val, hi⟩ := Fin.ext h1.symm
      rw [if_pos h1, polyMul_monom_coeff, dif_pos hi, if_pos hjeq]
      have h2 : ¬ (0 < i.val ∧ j = ⟨i.val - 1, by have := i.isLt; omega⟩) := by
        rintro ⟨hp, heq⟩; have := congrArg Fin.val heq; dsimp only at this; omega
      have hr : (if h : 0 < i.val then if j = ⟨i.val - 1, by have := i.isLt; omega⟩ then (w ⟨i.val - 1, by have := i.isLt; omega⟩).coeff n else 0 else 0) = 0 := by
        split <;> rename_i hp
        · rw [if_neg (fun heq => h2 ⟨hp, heq⟩)]
        · rfl
      rw [hr, Int.add_zero]
      split <;> simp [hjeq]
    · rw [if_neg h1]
      have hl : (if h : i.val < d then if j = ⟨i.val, h⟩ then (if 1 ≤ n then -(w ⟨i.val, h⟩).coeff (n - 1) else 0) else 0 else 0) = 0 := by
        split <;> rename_i hi
        · rw [if_neg (fun heq => h1 (congrArg Fin.val heq).symm)]
        · rfl
      rw [hl, Int.zero_add]
      by_cases h2 : i.val = j.val + 1
      · have hp : 0 < i.val := by omega
        have hjeq : j = ⟨i.val - 1, by have := i.isLt; omega⟩ := Fin.ext (by dsimp only; omega)
        rw [if_pos h2, polyMul_monom_coeff, dif_pos hp, if_pos hjeq]
        simp [hjeq]
      · rw [if_neg h2, polyMul_zero_left]
        split <;> rename_i hp
        · rw [if_neg (fun heq => h2 (by have := congrArg Fin.val heq; dsimp only at this; omega))]; rfl
        · rfl
  rw [finSum_congr hterm, finSum_add]
  congr 1
  · split <;> rename_i hi
    · exact finSum_single ⟨i.val, hi⟩ _
    · exact finSum_zero _ (fun _ => rfl)
  · split <;> rename_i hp
    · exact finSum_single ⟨i.val - 1, by have := i.isLt; omega⟩ _
    · exact finSum_zero _ (fun _ => rfl)

private lemma applyU1_koszulF_coeff (m : Int) (d : Nat) (w : Fin d → ZPoly) (i : Fin (d + 1)) (n : Nat) :
    (applyU1 (koszulF m d) w i).coeff n =
      (if h : i.val < d then -(w ⟨i.val, h⟩).coeff n else 0) +
      (if h : 0 < i.val then (if 1 ≤ n then (w ⟨i.val - 1, by have := i.isLt; omega⟩).coeff (n - 1) else 0) else 0) := by
  dsimp only [applyU1, koszulF]
  rw [polyFinSum_coeff]
  have hterm : ∀ j : Fin d,
      (polyMul (if i.val = j.val then polyMonom 0 (-1)
                else if i.val = j.val + 1 then polyMonom 1 1
                else polyZero) (w j)).coeff n =
      (if h : i.val < d then if j = ⟨i.val, h⟩ then -(w ⟨i.val, h⟩).coeff n else 0 else 0) +
      (if h : 0 < i.val then if j = ⟨i.val - 1, by have := i.isLt; omega⟩ then (if 1 ≤ n then (w ⟨i.val - 1, by have := i.isLt; omega⟩).coeff (n - 1) else 0) else 0 else 0) := by
    intro j
    by_cases h1 : i.val = j.val
    · have hi : i.val < d := by have := j.isLt; omega
      have hjeq : j = ⟨i.val, hi⟩ := Fin.ext h1.symm
      rw [if_pos h1, polyMul_monom_coeff, dif_pos hi, if_pos hjeq]
      have h2 : ¬ (0 < i.val ∧ j = ⟨i.val - 1, by have := i.isLt; omega⟩) := by
        rintro ⟨hp, heq⟩; have := congrArg Fin.val heq; dsimp only at this; omega
      have hr : (if h : 0 < i.val then if j = ⟨i.val - 1, by have := i.isLt; omega⟩ then (if 1 ≤ n then (w ⟨i.val - 1, by have := i.isLt; omega⟩).coeff (n - 1) else 0) else 0 else 0) = 0 := by
        split <;> rename_i hp
        · rw [if_neg (fun heq => h2 ⟨hp, heq⟩)]
        · rfl
      rw [hr, Int.add_zero]
      simp [hjeq]
    · rw [if_neg h1]
      have hl : (if h : i.val < d then if j = ⟨i.val, h⟩ then -(w ⟨i.val, h⟩).coeff n else 0 else 0) = 0 := by
        split <;> rename_i hi
        · rw [if_neg (fun heq => h1 (congrArg Fin.val heq).symm)]
        · rfl
      rw [hl, Int.zero_add]
      by_cases h2 : i.val = j.val + 1
      · have hp : 0 < i.val := by omega
        have hjeq : j = ⟨i.val - 1, by have := i.isLt; omega⟩ := Fin.ext (by dsimp only; omega)
        rw [if_pos h2, polyMul_monom_coeff, dif_pos hp, if_pos hjeq]
        split <;> simp [hjeq]
      · rw [if_neg h2, polyMul_zero_left]
        split <;> rename_i hp
        · rw [if_neg (fun heq => h2 (by have := congrArg Fin.val heq; dsimp only at this; omega))]; rfl
        · rfl
  rw [finSum_congr hterm, finSum_add]
  congr 1
  · split <;> rename_i hi
    · exact finSum_single ⟨i.val, hi⟩ _
    · exact finSum_zero _ (fun _ => rfl)
  · split <;> rename_i hp
    · exact finSum_single ⟨i.val - 1, by have := i.isLt; omega⟩ _
    · exact finSum_zero _ (fun _ => rfl)

private lemma applyU0_koszulG_coeff (m : Int) (d : Nat) (v : Fin (d + 1) → ZPoly) (n : Nat) :
    (applyU0 (koszulG m d) v ⟨0, by decide⟩).coeff n =
      finSum (fun i : Fin (d + 1) => if i.val ≤ n then (v i).coeff (n - i.val) else 0) := by
  dsimp only [applyU0, koszulG]
  rw [polyFinSum_coeff]
  apply finSum_congr; intro i
  rw [polyMul_monom_coeff]
  split <;> simp

private lemma applyU1_koszulG_coeff (m : Int) (d : Nat) (v : Fin (d + 1) → ZPoly) (n : Nat) :
    (applyU1 (koszulG m d) v ⟨0, by decide⟩).coeff n =
      finSum (fun i : Fin (d + 1) => if d - i.val ≤ n then (v i).coeff (n - (d - i.val)) else 0) := by
  dsimp only [applyU1, koszulG]
  rw [polyFinSum_coeff]
  apply finSum_congr; intro i
  rw [polyMul_monom_coeff]
  split <;> simp

private lemma koszul_isGlobalSES (m : Int) (d : Nat) :
    IsGlobalSES (koszulF m d) (koszulG m d) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  -- 1. g ∘ f = 0 on U0
  · intro w i n
    have hi0 : i = ⟨0, by decide⟩ := Fin.ext (by dsimp only; omega)
    subst hi0
    rw [applyU0_koszulG_coeff]
    have h1 : (fun k : Fin (d + 1) => if k.val ≤ n then (applyU0 (koszulF m d) w k).coeff (n - k.val) else 0) =
        (fun k : Fin (d + 1) =>
          (if h : k.val < d then if k.val + 1 ≤ n then -(w ⟨k.val, h⟩).coeff (n - (k.val + 1)) else 0 else 0) +
          (if h : 0 < k.val then if k.val ≤ n then (w ⟨k.val - 1, by omega⟩).coeff (n - k.val) else 0 else 0)) := by
      funext k
      rw [applyU0_koszulF_coeff]
      by_cases hkn : k.val ≤ n
      · rw [if_pos hkn]
        congr 1
        · split <;> rename_i hk
          · by_cases h1 : 1 ≤ n - k.val
            · have h2 : k.val + 1 ≤ n := by omega
              have hsub : n - k.val - 1 = n - (k.val + 1) := by omega
              rw [if_pos h1, if_pos h2, hsub]
            · have h2 : ¬ (k.val + 1 ≤ n) := by omega
              rw [if_neg h1, if_neg h2]
          · rfl
        · split <;> simp [hkn]
      · rw [if_neg hkn]
        have h2 : ¬ (k.val + 1 ≤ n) := by omega
        split <;> split <;> simp [hkn, h2]
    rw [h1, finSum_add]
    have hL : finSum (fun k : Fin (d + 1) =>
        if h : k.val < d then if k.val + 1 ≤ n then -(w ⟨k.val, h⟩).coeff (n - (k.val + 1)) else 0 else 0) =
      -finSum (fun j : Fin d => if j.val + 1 ≤ n then (w j).coeff (n - (j.val + 1)) else 0) := by
      simp only [finSum]
      have hlast : (if h : (Fin.last d).val < d then if (Fin.last d).val + 1 ≤ n then -(w ⟨(Fin.last d).val, h⟩).coeff (n - ((Fin.last d).val + 1)) else 0 else 0) = 0 := by
        simp
      rw [hlast, Int.add_zero, ← finSum_neg]
      apply finSum_congr; intro j
      simp [j.isLt]
      split <;> omega
    have hR : finSum (fun k : Fin (d + 1) =>
        if h : 0 < k.val then if k.val ≤ n then (w ⟨k.val - 1, by omega⟩).coeff (n - k.val) else 0 else 0) =
      finSum (fun j : Fin d => if j.val + 1 ≤ n then (w j).coeff (n - (j.val + 1)) else 0) := by
      rw [finSum_succ_first (m := d)]
      have h0 : (if h : 0 < (⟨0, Nat.zero_lt_succ d⟩ : Fin (d + 1)).val then
          if (⟨0, Nat.zero_lt_succ d⟩ : Fin (d + 1)).val ≤ n then (w ⟨(⟨0, Nat.zero_lt_succ d⟩ : Fin (d + 1)).val - 1, by omega⟩).coeff (n - (⟨0, Nat.zero_lt_succ d⟩ : Fin (d + 1)).val) else 0 else 0) = 0 :=
        dif_neg (Nat.lt_irrefl 0)
      rw [h0, Int.zero_add]
      apply finSum_congr; intro j
      simp
    rw [hL, hR, Int.add_left_neg]; rfl
  -- 2. g ∘ f = 0 on U1
  · intro w i n
    have hi0 : i = ⟨0, by decide⟩ := Fin.ext (by dsimp only; omega)
    subst hi0
    rw [applyU1_koszulG_coeff]
    have h1 : (fun k : Fin (d + 1) => if d - k.val ≤ n then (applyU1 (koszulF m d) w k).coeff (n - (d - k.val)) else 0) =
        (fun k : Fin (d + 1) =>
          (if h : k.val < d then if d - k.val ≤ n then -(w ⟨k.val, h⟩).coeff (n - (d - k.val)) else 0 else 0) +
          (if h : 0 < k.val then if d - k.val + 1 ≤ n then (w ⟨k.val - 1, by omega⟩).coeff (n - (d - k.val + 1)) else 0 else 0)) := by
      funext k
      rw [applyU1_koszulF_coeff]
      by_cases hkn : d - k.val ≤ n
      · rw [if_pos hkn]
        congr 1
        · split <;> simp [hkn]
        · split <;> rename_i hk
          · by_cases h1 : 1 ≤ n - (d - k.val)
            · have h2 : d - k.val + 1 ≤ n := by omega
              have hsub : n - (d - k.val) - 1 = n - (d - k.val + 1) := by omega
              rw [if_pos h1, if_pos h2, hsub]
            · have h2 : ¬ (d - k.val + 1 ≤ n) := by omega
              rw [if_neg h1, if_neg h2]
          · rfl
      · rw [if_neg hkn]
        have h2 : ¬ (d - k.val + 1 ≤ n) := by omega
        split <;> split <;> simp [hkn, h2]
    rw [h1, finSum_add]
    have hL : finSum (fun k : Fin (d + 1) =>
        if h : k.val < d then if d - k.val ≤ n then -(w ⟨k.val, h⟩).coeff (n - (d - k.val)) else 0 else 0) =
      -finSum (fun j : Fin d => if d - j.val ≤ n then (w j).coeff (n - (d - j.val)) else 0) := by
      simp only [finSum]
      have hlast : (if h : (Fin.last d).val < d then if d - (Fin.last d).val ≤ n then -(w ⟨(Fin.last d).val, h⟩).coeff (n - (d - (Fin.last d).val)) else 0 else 0) = 0 := by simp
      rw [hlast, Int.add_zero, ← finSum_neg]
      apply finSum_congr; intro j
      simp [j.isLt]
      split <;> omega
    have hR : finSum (fun k : Fin (d + 1) =>
        if h : 0 < k.val then if d - k.val + 1 ≤ n then (w ⟨k.val - 1, by omega⟩).coeff (n - (d - k.val + 1)) else 0 else 0) =
      finSum (fun j : Fin d => if d - j.val ≤ n then (w j).coeff (n - (d - j.val)) else 0) := by
      rw [finSum_succ_first (m := d)]
      have h0 : (if h : 0 < (⟨0, Nat.zero_lt_succ d⟩ : Fin (d + 1)).val then
          if d - (⟨0, Nat.zero_lt_succ d⟩ : Fin (d + 1)).val + 1 ≤ n then (w ⟨(⟨0, Nat.zero_lt_succ d⟩ : Fin (d + 1)).val - 1, by omega⟩).coeff (n - (d - (⟨0, Nat.zero_lt_succ d⟩ : Fin (d + 1)).val + 1)) else 0 else 0) = 0 :=
        dif_neg (Nat.lt_irrefl 0)
      rw [h0, Int.zero_add]
      apply finSum_congr; intro j
      have hsub : d - (j.val + 1) + 1 = d - j.val := by omega
      simp [hsub]
    rw [hL, hR, Int.add_left_neg]; rfl
  -- 3. Injectivity of f on U0 (downward induction from j = d - 1)
  · intro w hfw
    have hdown : ∀ (k : Nat) (hk : k < d) (n : Nat), (w ⟨d - 1 - k, by omega⟩).coeff n = 0 := by
      intro k
      induction k with
      | zero =>
        intro hk n
        have h := hfw ⟨d, by omega⟩ n
        rw [applyU0_koszulF_coeff] at h
        have hlt : ¬ (d < d) := by omega
        have hpos : 0 < d := by omega
        simp only [hlt, hpos, ↓reduceDIte, Int.zero_add] at h
        exact h
      | succ k ih =>
        intro hk n
        have h := hfw ⟨d - 1 - k, by omega⟩ n
        -- hk : k + 1 < d
        rw [applyU0_koszulF_coeff] at h
        have hlt : d - 1 - k < d := by omega
        have hpos : 0 < d - 1 - k := by omega
        simp only [hlt, hpos, ↓reduceDIte] at h
        have hprev : (if 1 ≤ n then -(w ⟨d - 1 - k, hlt⟩).coeff (n - 1) else 0) = 0 := by
          split
          · rw [ih (by omega) (n - 1)]; rfl
          · rfl
        rw [hprev, Int.zero_add] at h
        have hidx : (⟨d - 1 - k - 1, by omega⟩ : Fin d) = ⟨d - 1 - (k + 1), by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [hidx] at h
        exact h
    intro j n
    have h := hdown (d - 1 - j.val) (by omega) n
    have hidx : (⟨d - 1 - (d - 1 - j.val), by omega⟩ : Fin d) = j := Fin.ext (by dsimp only; omega)
    rw [hidx] at h
    exact h
  -- 4. Injectivity of f on U1 (upward induction from j = 0)
  · intro w hfw
    have hup : ∀ (k : Nat) (hk : k < d) (n : Nat), (w ⟨k, hk⟩).coeff n = 0 := by
      intro k
      induction k with
      | zero =>
        intro hk n
        have h := hfw ⟨0, by omega⟩ n
        rw [applyU1_koszulF_coeff] at h
        simp only [hk, Nat.lt_irrefl, ↓reduceDIte, Int.add_zero] at h
        change -(w ⟨0, hk⟩).coeff n = 0 at h
        omega
      | succ k ih =>
        intro hk n
        have h := hfw ⟨k + 1, by omega⟩ n
        -- hk : k + 1 < d
        rw [applyU1_koszulF_coeff] at h
        have hpos : 0 < k + 1 := by omega
        simp only [hk, hpos, ↓reduceDIte] at h
        have hprev : (if 1 ≤ n then (w ⟨k + 1 - 1, by omega⟩).coeff (n - 1) else 0) = 0 := by
          split
          · exact ih (by omega) (n - 1)
          · rfl
        rw [hprev, Int.add_zero] at h
        change -(w ⟨k + 1, hk⟩).coeff n = 0 at h
        omega
    intro j n
    exact hup j.val j.isLt n
  -- 5. Surjectivity of g on U0: v = (u 0, 0, ..., 0)
  · intro u
    refine ⟨fun i => if i.val = 0 then u ⟨0, by decide⟩ else polyZero, fun i n => ?_⟩
    have hi0 : i = ⟨0, by decide⟩ := Fin.ext (by dsimp only; omega)
    subst hi0
    rw [applyU0_koszulG_coeff]
    have h1 : (fun k : Fin (d + 1) => if k.val ≤ n then (if k.val = 0 then u ⟨0, by decide⟩ else polyZero).coeff (n - k.val) else 0) =
        (fun k : Fin (d + 1) => if k = ⟨0, by omega⟩ then (u ⟨0, by decide⟩).coeff n else 0) := by
      funext k
      by_cases hk : k.val = 0
      · have hkeq : k = ⟨0, by omega⟩ := Fin.ext hk
        rw [if_pos (by omega), if_pos hk, if_pos hkeq, hk, Nat.sub_zero]
      · have hkne : k ≠ ⟨0, by omega⟩ := fun heq => hk (congrArg Fin.val heq)
        rw [if_neg hkne]
        split <;> simp [hk, polyZero]
    rw [h1, finSum_single]
  -- 6. Surjectivity of g on U1: v = (0, ..., 0, u 0)
  · intro u
    refine ⟨fun i => if i.val = d then u ⟨0, by decide⟩ else polyZero, fun i n => ?_⟩
    have hi0 : i = ⟨0, by decide⟩ := Fin.ext (by dsimp only; omega)
    subst hi0
    rw [applyU1_koszulG_coeff]
    have h1 : (fun k : Fin (d + 1) => if d - k.val ≤ n then (if k.val = d then u ⟨0, by decide⟩ else polyZero).coeff (n - (d - k.val)) else 0) =
        (fun k : Fin (d + 1) => if k = ⟨d, by omega⟩ then (u ⟨0, by decide⟩).coeff n else 0) := by
      funext k
      by_cases hk : k.val = d
      · have hkeq : k = ⟨d, by omega⟩ := Fin.ext hk
        rw [if_pos (by omega), if_pos hk, if_pos hkeq, hk, Nat.sub_self, Nat.sub_zero]
      · have hkne : k ≠ ⟨d, by omega⟩ := fun heq => hk (congrArg Fin.val heq)
        rw [if_neg hkne]
        split <;> simp [hk, polyZero]
    rw [h1, finSum_single]
  -- 7. Exactness on U0: g v = 0 → ∃ w, f w = v
  · intro v hgv
    -- w_j = ∑_{k = j+1}^{d} t^{k - j - 1} v_k
    let w : Fin d → ZPoly := fun j =>
      polyFinSum (fun k : Fin (d + 1) =>
        if j.val < k.val then polyMul (polyMonom (k.val - j.val - 1) 1) (v k) else polyZero)
    refine ⟨w, fun i n => ?_⟩
    rw [applyU0_koszulF_coeff]
    have hw_coeff : ∀ (j : Fin d) (m : Nat),
        (w j).coeff m = finSum (fun k : Fin (d + 1) =>
          if j.val < k.val then if k.val - j.val - 1 ≤ m then (v k).coeff (m - (k.val - j.val - 1)) else 0 else 0) := by
      intro j m
      dsimp only [w]
      rw [polyFinSum_coeff]
      apply finSum_congr; intro k
      split
      · rw [polyMul_monom_coeff]; split <;> simp
      · rfl
    by_cases hi0 : i.val = 0
    · -- i = 0
      have hpos : ¬ (0 < i.val) := by omega
      simp only [hpos, ↓reduceDIte, Int.add_zero]
      by_cases hd0 : d = 0
      · subst hd0
        have hlt : ¬ (i.val < 0) := by omega
        simp only [hlt, ↓reduceDIte]
        have hg := hgv ⟨0, by decide⟩ n
        rw [applyU0_koszulG_coeff] at hg
        have hieq : i = ⟨0, by decide⟩ := Fin.ext hi0
        subst hieq
        simp [finSum] at hg
        exact hg.symm
      · have hlt : i.val < d := by omega
        simp only [hlt, ↓reduceDIte]
        have hg := hgv ⟨0, by decide⟩ n
        rw [applyU0_koszulG_coeff] at hg
        rw [finSum_succ_first (m := d)] at hg
        have h0eq : (⟨0, Nat.zero_lt_succ d⟩ : Fin (d + 1)) = i := Fin.ext hi0.symm
        rw [h0eq] at hg
        have hv0 : (if i.val ≤ n then (v i).coeff (n - i.val) else 0) = (v i).coeff n := by
          rw [hi0, if_pos (Nat.zero_le n), Nat.sub_zero]
        rw [hv0] at hg
        -- Now hg : (v i).coeff n + finSum (fun k : Fin d => if k.val + 1 ≤ n then (v k.succ).coeff (n - (k.val + 1)) else 0) = 0
        have hrest : (if 1 ≤ n then -(w ⟨i.val, hlt⟩).coeff (n - 1) else 0) =
            -finSum (fun k : Fin d => if k.val + 1 ≤ n then (v k.succ).coeff (n - (k.val + 1)) else 0) := by
          by_cases hn1 : 1 ≤ n
          · rw [if_pos hn1, hw_coeff, finSum_succ_first (m := d)]
            have h0 : ¬ (i.val < (⟨0, Nat.zero_lt_succ d⟩ : Fin (d + 1)).val) := by simp [hi0]
            rw [if_neg h0, Int.zero_add]
            congr 1
            apply finSum_congr; intro k
            have hlt' : i.val < k.succ.val := by simp [hi0]
            rw [if_pos hlt']
            have hsub1 : k.succ.val - i.val - 1 = k.val := by simp [hi0]
            rw [hsub1]
            by_cases hkn : k.val + 1 ≤ n
            · have hkn' : k.val ≤ n - 1 := by omega
              have hsub2 : n - 1 - k.val = n - (k.val + 1) := by omega
              rw [if_pos hkn', if_pos hkn, hsub2]
            · have hkn' : ¬ (k.val ≤ n - 1) := by omega
              rw [if_neg hkn', if_neg hkn]
          · rw [if_neg hn1]
            have h0 : finSum (fun k : Fin d => if k.val + 1 ≤ n then (v k.succ).coeff (n - (k.val + 1)) else 0) = 0 := by
              apply finSum_zero; intro k
              have : ¬ (k.val + 1 ≤ n) := by omega
              rw [if_neg this]
            rw [h0]; rfl
        rw [hrest]
        change (v i).coeff n + finSum (fun k : Fin d => if k.val + 1 ≤ n then (v k.succ).coeff (n - (k.val + 1)) else 0) = 0 at hg
        omega
    · -- i > 0
      have hpos : 0 < i.val := by omega
      simp only [hpos, ↓reduceDIte]
      by_cases hlt : i.val < d
      · simp only [hlt, ↓reduceDIte]
        rw [hw_coeff ⟨i.val - 1, by omega⟩ n]
        have h1 : (if 1 ≤ n then -(w ⟨i.val, hlt⟩).coeff (n - 1) else 0) =
            finSum (fun k : Fin (d + 1) =>
              if i.val < k.val then if k.val - i.val ≤ n then -(v k).coeff (n - (k.val - i.val)) else 0 else 0) := by
          by_cases hn1 : 1 ≤ n
          · rw [if_pos hn1, hw_coeff, ← finSum_neg]
            apply finSum_congr; intro k
            by_cases hk : i.val < k.val
            · rw [if_pos hk, if_pos hk]
              by_cases hle : k.val - i.val ≤ n
              · have hle' : k.val - i.val - 1 ≤ n - 1 := by omega
                have hsub : n - 1 - (k.val - i.val - 1) = n - (k.val - i.val) := by omega
                rw [if_pos hle', if_pos hle, hsub]
              · have hle' : ¬ (k.val - i.val - 1 ≤ n - 1) := by omega
                rw [if_neg hle', if_neg hle]; rfl
            · rw [if_neg hk, if_neg hk]; rfl
          · rw [if_neg hn1]; symm; apply finSum_zero; intro k
            by_cases hk : i.val < k.val
            · have hle : ¬ (k.val - i.val ≤ n) := by omega
              rw [if_pos hk, if_neg hle]
            · rw [if_neg hk]
        rw [h1, ← finSum_add]
        have h2 : (fun k : Fin (d + 1) =>
            (if i.val < k.val then if k.val - i.val ≤ n then -(v k).coeff (n - (k.val - i.val)) else 0 else 0) +
            (if i.val - 1 < k.val then if k.val - (i.val - 1) - 1 ≤ n then (v k).coeff (n - (k.val - (i.val - 1) - 1)) else 0 else 0)) =
            (fun k : Fin (d + 1) => if k = i then (v i).coeff n else 0) := by
          funext k
          by_cases hki : k = i
          · subst hki
            have h1 : ¬ (k.val < k.val) := by omega
            have h2 : k.val - 1 < k.val := by omega
            have h3 : k.val - (k.val - 1) - 1 = 0 := by omega
            rw [if_neg h1, if_pos h2, h3, if_pos (Nat.zero_le n), Nat.sub_zero, if_pos rfl, Int.zero_add]
          · rw [if_neg hki]
            by_cases hkgt : i.val < k.val
            · have h2 : i.val - 1 < k.val := by omega
              have hsub : k.val - (i.val - 1) - 1 = k.val - i.val := by omega
              rw [if_pos hkgt, if_pos h2, hsub]
              split <;> omega
            · have h2 : ¬ (i.val - 1 < k.val) := by
                have : k.val ≠ i.val := fun heq => hki (Fin.ext heq)
                omega
              rw [if_neg hkgt, if_neg h2]; rfl
        rw [h2, finSum_single]
      · -- i = d
        simp only [hlt, ↓reduceDIte, Int.zero_add]
        rw [hw_coeff ⟨i.val - 1, by omega⟩ n]
        have h2 : (fun k : Fin (d + 1) =>
            if i.val - 1 < k.val then if k.val - (i.val - 1) - 1 ≤ n then (v k).coeff (n - (k.val - (i.val - 1) - 1)) else 0 else 0) =
            (fun k : Fin (d + 1) => if k = i then (v i).coeff n else 0) := by
          funext k
          by_cases hki : k = i
          · subst hki
            have h1 : k.val - 1 < k.val := by omega
            have h2 : k.val - (k.val - 1) - 1 = 0 := by omega
            rw [if_pos h1, h2, if_pos (Nat.zero_le n), Nat.sub_zero, if_pos rfl]
          · have h1 : ¬ (i.val - 1 < k.val) := by
              have : k.val ≠ i.val := fun heq => hki (Fin.ext heq)
              omega
            rw [if_neg h1, if_neg hki]
        rw [h2, finSum_single]
  -- 8. Exactness on U1: g v = 0 → ∃ w, f w = v
  · intro v hgv
    -- w_j = - ∑_{k = 0}^{j} s^{j - k} v_k
    let w : Fin d → ZPoly := fun j =>
      polyFinSum (fun k : Fin (d + 1) =>
        if k.val ≤ j.val then polyMul (polyMonom (j.val - k.val) (-1)) (v k) else polyZero)
    refine ⟨w, fun i n => ?_⟩
    rw [applyU1_koszulF_coeff]
    have hw_coeff : ∀ (j : Fin d) (m : Nat),
        (w j).coeff m = finSum (fun k : Fin (d + 1) =>
          if k.val ≤ j.val then if j.val - k.val ≤ m then -(v k).coeff (m - (j.val - k.val)) else 0 else 0) := by
      intro j m
      dsimp only [w]
      rw [polyFinSum_coeff]
      apply finSum_congr; intro k
      split
      · rw [polyMul_monom_coeff]; split <;> simp
      · rfl
    by_cases hid : i.val = d
    · -- i = d
      have hlt : ¬ (i.val < d) := by omega
      simp only [hlt, ↓reduceDIte, Int.zero_add]
      by_cases hd0 : d = 0
      · subst hd0
        have hpos : ¬ (0 < i.val) := by omega
        simp only [hpos, ↓reduceDIte]
        have hg := hgv ⟨0, by decide⟩ n
        rw [applyU1_koszulG_coeff] at hg
        have hieq : i = ⟨0, by decide⟩ := Fin.ext (by dsimp only; omega)
        subst hieq
        simp [finSum] at hg
        exact hg.symm
      · have hpos : 0 < i.val := by omega
        simp only [hpos, ↓reduceDIte]
        have hg := hgv ⟨0, by decide⟩ n
        rw [applyU1_koszulG_coeff] at hg
        simp only [finSum] at hg
        have hlast : (Fin.last d) = i := Fin.ext (by simp [hid])
        rw [hlast] at hg
        have hvd : (if d - i.val ≤ n then (v i).coeff (n - (d - i.val)) else 0) = (v i).coeff n := by
          rw [hid, Nat.sub_self, if_pos (Nat.zero_le n), Nat.sub_zero]
        rw [hvd] at hg
        have hrest : (if 1 ≤ n then (w ⟨i.val - 1, by omega⟩).coeff (n - 1) else 0) =
            -finSum (fun k : Fin d => if d - k.val ≤ n then (v k.castSucc).coeff (n - (d - k.val)) else 0) := by
          by_cases hn1 : 1 ≤ n
          · rw [if_pos hn1, hw_coeff]
            simp only [finSum]
            have hlast0 : ¬ ((Fin.last d).val ≤ i.val - 1) := by simp; omega
            rw [if_neg hlast0, Int.add_zero, ← finSum_neg]
            apply finSum_congr; intro k
            have hk : k.castSucc.val ≤ i.val - 1 := by simp; omega
            rw [if_pos hk]
            by_cases hle : d - k.val ≤ n
            · have hle' : i.val - 1 - k.castSucc.val ≤ n - 1 := by simp; omega
              have hsub : n - 1 - (i.val - 1 - k.castSucc.val) = n - (d - k.val) := by simp; omega
              rw [if_pos hle', if_pos hle, hsub]
            · have hle' : ¬ (i.val - 1 - k.castSucc.val ≤ n - 1) := by simp; omega
              rw [if_neg hle', if_neg hle]; rfl
          · rw [if_neg hn1]
            have h0 : finSum (fun k : Fin d => if d - k.val ≤ n then (v k.castSucc).coeff (n - (d - k.val)) else 0) = 0 := by
              apply finSum_zero; intro k
              have : ¬ (d - k.val ≤ n) := by omega
              rw [if_neg this]
            rw [h0]; rfl
        rw [hrest]
        change finSum (fun k : Fin d => if d - k.val ≤ n then (v k.castSucc).coeff (n - (d - k.val)) else 0) + (v i).coeff n = 0 at hg
        omega
    · -- i < d
      have hlt : i.val < d := by omega
      simp only [hlt, ↓reduceDIte]
      rw [hw_coeff ⟨i.val, hlt⟩ n, ← finSum_neg]
      by_cases hpos : 0 < i.val
      · simp only [hpos, ↓reduceDIte]
        have h1 : (if 1 ≤ n then (w ⟨i.val - 1, by omega⟩).coeff (n - 1) else 0) =
            finSum (fun k : Fin (d + 1) =>
              if k.val ≤ i.val - 1 then if i.val - k.val ≤ n then -(v k).coeff (n - (i.val - k.val)) else 0 else 0) := by
          by_cases hn1 : 1 ≤ n
          · rw [if_pos hn1, hw_coeff]
            apply finSum_congr; intro k
            by_cases hk : k.val ≤ i.val - 1
            · rw [if_pos hk, if_pos hk]
              by_cases hle : i.val - k.val ≤ n
              · have hle' : i.val - 1 - k.val ≤ n - 1 := by omega
                have hsub : n - 1 - (i.val - 1 - k.val) = n - (i.val - k.val) := by omega
                rw [if_pos hle', if_pos hle, hsub]
              · have hle' : ¬ (i.val - 1 - k.val ≤ n - 1) := by omega
                rw [if_neg hle', if_neg hle]
            · rw [if_neg hk, if_neg hk]
          · rw [if_neg hn1]; symm; apply finSum_zero; intro k
            by_cases hk : k.val ≤ i.val - 1
            · have hle : ¬ (i.val - k.val ≤ n) := by omega
              rw [if_pos hk, if_neg hle]
            · rw [if_neg hk]
        rw [h1, ← finSum_add]
        have h2 : (fun k : Fin (d + 1) =>
            -(if k.val ≤ i.val then if i.val - k.val ≤ n then -(v k).coeff (n - (i.val - k.val)) else 0 else 0) +
            (if k.val ≤ i.val - 1 then if i.val - k.val ≤ n then -(v k).coeff (n - (i.val - k.val)) else 0 else 0)) =
            (fun k : Fin (d + 1) => if k = i then (v i).coeff n else 0) := by
          funext k
          by_cases hki : k = i
          · subst hki
            have h1 : ¬ (k.val ≤ k.val - 1) := by omega
            rw [if_pos (Nat.le_refl _), Nat.sub_self, if_pos (Nat.zero_le n), Nat.sub_zero,
                if_neg h1, if_pos rfl]; omega
          · rw [if_neg hki]
            by_cases hkle : k.val ≤ i.val
            · have hklt : k.val ≤ i.val - 1 := by
                have : k.val ≠ i.val := fun heq => hki (Fin.ext heq)
                omega
              rw [if_pos hkle, if_pos hklt]; split <;> omega
            · have hklt : ¬ (k.val ≤ i.val - 1) := by omega
              rw [if_neg hkle, if_neg hklt]; rfl
        rw [h2, finSum_single]
      · -- i = 0
        simp only [hpos, ↓reduceDIte, Int.add_zero]
        have h2 : (fun k : Fin (d + 1) =>
            -(if k.val ≤ i.val then if i.val - k.val ≤ n then -(v k).coeff (n - (i.val - k.val)) else 0 else 0)) =
            (fun k : Fin (d + 1) => if k = i then (v i).coeff n else 0) := by
          funext k
          by_cases hki : k = i
          · subst hki
            rw [if_pos (Nat.le_refl _), Nat.sub_self, if_pos (Nat.zero_le n), Nat.sub_zero, if_pos rfl]; omega
          · have h1 : ¬ (k.val ≤ i.val) := by
              have : k.val ≠ i.val := fun heq => hki (Fin.ext heq)
              omega
            rw [if_neg h1, if_neg hki]; rfl
        rw [h2, finSum_single]

/-! ### Direct sum of global SESs -/

private def appendBundle {p1 p2 : Nat} (a1 : Fin p1 → Int) (a2 : Fin p2 → Int) : Fin (p1 + p2) → Int :=
  fun i => if h : i.val < p1 then a1 ⟨i.val, h⟩ else a2 ⟨i.val - p1, by omega⟩

private def bundleHomDirectSum {p1 q1 p2 q2 : Nat}
    {a1 : Fin p1 → Int} {b1 : Fin q1 → Int} {a2 : Fin p2 → Int} {b2 : Fin q2 → Int}
    (f1 : BundleHom a1 b1) (f2 : BundleHom a2 b2) :
    BundleHom (appendBundle a1 a2) (appendBundle b1 b2) where
  mat0 i j :=
    if hi : i.val < q1 then
      if hj : j.val < p1 then f1.mat0 ⟨i.val, hi⟩ ⟨j.val, hj⟩ else polyZero
    else
      if hj : j.val < p1 then polyZero else f2.mat0 ⟨i.val - q1, by omega⟩ ⟨j.val - p1, by omega⟩
  mat1 i j :=
    if hi : i.val < q1 then
      if hj : j.val < p1 then f1.mat1 ⟨i.val, hi⟩ ⟨j.val, hj⟩ else polyZero
    else
      if hj : j.val < p1 then polyZero else f2.mat1 ⟨i.val - q1, by omega⟩ ⟨j.val - p1, by omega⟩
  compat i j := by
    dsimp only [appendBundle]
    by_cases hi : i.val < q1 <;> by_cases hj : j.val < p1
    · simp only [hi, hj, ↓reduceDIte]; exact f1.compat ⟨i.val, hi⟩ ⟨j.val, hj⟩
    · simp only [hi, hj, ↓reduceDIte]; exact polyTransition_zero _ _
    · simp only [hi, hj, ↓reduceDIte]; exact polyTransition_zero _ _
    · simp only [hi, hj, ↓reduceDIte]; exact f2.compat ⟨i.val - q1, by omega⟩ ⟨j.val - p1, by omega⟩

private lemma applyU0_directSum_left {p1 q1 p2 q2 : Nat}
    {a1 : Fin p1 → Int} {b1 : Fin q1 → Int} {a2 : Fin p2 → Int} {b2 : Fin q2 → Int}
    (f1 : BundleHom a1 b1) (f2 : BundleHom a2 b2) (v : Fin (p1 + p2) → ZPoly) (i : Fin q1) :
    polyEq (applyU0 (bundleHomDirectSum f1 f2) v ⟨i.val, by omega⟩)
      (applyU0 f1 (fun j : Fin p1 => v ⟨j.val, by omega⟩) i) := by
  intro n
  dsimp only [applyU0, bundleHomDirectSum]
  rw [polyFinSum_coeff, polyFinSum_coeff]
  rw [finSum_append]
  have hR : finSum (fun k : Fin p2 =>
      (polyMul (if hi : i.val < q1 then if hj : p1 + k.val < p1 then f1.mat0 ⟨i.val, hi⟩ ⟨p1 + k.val, hj⟩ else polyZero
                else if hj : p1 + k.val < p1 then polyZero else f2.mat0 ⟨i.val - q1, by omega⟩ ⟨p1 + k.val - p1, by omega⟩)
        (v ⟨p1 + k.val, by omega⟩)).coeff n) = 0 := by
    apply finSum_zero; intro k
    have hge : ¬ (p1 + k.val < p1) := by omega
    simp only [i.isLt, hge, ↓reduceDIte]
    exact polyMul_zero_left _ n
  rw [hR, Int.add_zero]
  apply finSum_congr; intro j
  simp only [i.isLt, j.isLt, ↓reduceDIte]

private lemma applyU0_directSum_right {p1 q1 p2 q2 : Nat}
    {a1 : Fin p1 → Int} {b1 : Fin q1 → Int} {a2 : Fin p2 → Int} {b2 : Fin q2 → Int}
    (f1 : BundleHom a1 b1) (f2 : BundleHom a2 b2) (v : Fin (p1 + p2) → ZPoly) (i : Fin q2) :
    polyEq (applyU0 (bundleHomDirectSum f1 f2) v ⟨q1 + i.val, by omega⟩)
      (applyU0 f2 (fun j : Fin p2 => v ⟨p1 + j.val, by omega⟩) i) := by
  intro n
  dsimp only [applyU0, bundleHomDirectSum]
  rw [polyFinSum_coeff, polyFinSum_coeff]
  rw [finSum_append]
  have hgei : ¬ (q1 + i.val < q1) := by omega
  have hL : finSum (fun k : Fin p1 =>
      (polyMul (if hi : q1 + i.val < q1 then if hj : k.val < p1 then f1.mat0 ⟨q1 + i.val, hi⟩ ⟨k.val, hj⟩ else polyZero
                else if hj : k.val < p1 then polyZero else f2.mat0 ⟨q1 + i.val - q1, by omega⟩ ⟨k.val - p1, by omega⟩)
        (v ⟨k.val, by omega⟩)).coeff n) = 0 := by
    apply finSum_zero; intro k
    simp only [hgei, k.isLt, ↓reduceDIte]
    exact polyMul_zero_left _ n
  rw [hL, Int.zero_add]
  apply finSum_congr; intro j
  have hgej : ¬ (p1 + j.val < p1) := by omega
  simp only [hgei, hgej, ↓reduceDIte]
  have hi' : (⟨q1 + i.val - q1, by omega⟩ : Fin q2) = i := Fin.ext (by dsimp only; omega)
  have hj' : (⟨p1 + j.val - p1, by omega⟩ : Fin p2) = j := Fin.ext (by dsimp only; omega)
  rw [hi', hj']

private lemma applyU1_directSum_left {p1 q1 p2 q2 : Nat}
    {a1 : Fin p1 → Int} {b1 : Fin q1 → Int} {a2 : Fin p2 → Int} {b2 : Fin q2 → Int}
    (f1 : BundleHom a1 b1) (f2 : BundleHom a2 b2) (v : Fin (p1 + p2) → ZPoly) (i : Fin q1) :
    polyEq (applyU1 (bundleHomDirectSum f1 f2) v ⟨i.val, by omega⟩)
      (applyU1 f1 (fun j : Fin p1 => v ⟨j.val, by omega⟩) i) := by
  intro n
  dsimp only [applyU1, bundleHomDirectSum]
  rw [polyFinSum_coeff, polyFinSum_coeff]
  rw [finSum_append]
  have hR : finSum (fun k : Fin p2 =>
      (polyMul (if hi : i.val < q1 then if hj : p1 + k.val < p1 then f1.mat1 ⟨i.val, hi⟩ ⟨p1 + k.val, hj⟩ else polyZero
                else if hj : p1 + k.val < p1 then polyZero else f2.mat1 ⟨i.val - q1, by omega⟩ ⟨p1 + k.val - p1, by omega⟩)
        (v ⟨p1 + k.val, by omega⟩)).coeff n) = 0 := by
    apply finSum_zero; intro k
    have hge : ¬ (p1 + k.val < p1) := by omega
    simp only [i.isLt, hge, ↓reduceDIte]
    exact polyMul_zero_left _ n
  rw [hR, Int.add_zero]
  apply finSum_congr; intro j
  simp only [i.isLt, j.isLt, ↓reduceDIte]

private lemma applyU1_directSum_right {p1 q1 p2 q2 : Nat}
    {a1 : Fin p1 → Int} {b1 : Fin q1 → Int} {a2 : Fin p2 → Int} {b2 : Fin q2 → Int}
    (f1 : BundleHom a1 b1) (f2 : BundleHom a2 b2) (v : Fin (p1 + p2) → ZPoly) (i : Fin q2) :
    polyEq (applyU1 (bundleHomDirectSum f1 f2) v ⟨q1 + i.val, by omega⟩)
      (applyU1 f2 (fun j : Fin p2 => v ⟨p1 + j.val, by omega⟩) i) := by
  intro n
  dsimp only [applyU1, bundleHomDirectSum]
  rw [polyFinSum_coeff, polyFinSum_coeff]
  rw [finSum_append]
  have hgei : ¬ (q1 + i.val < q1) := by omega
  have hL : finSum (fun k : Fin p1 =>
      (polyMul (if hi : q1 + i.val < q1 then if hj : k.val < p1 then f1.mat1 ⟨q1 + i.val, hi⟩ ⟨k.val, hj⟩ else polyZero
                else if hj : k.val < p1 then polyZero else f2.mat1 ⟨q1 + i.val - q1, by omega⟩ ⟨k.val - p1, by omega⟩)
        (v ⟨k.val, by omega⟩)).coeff n) = 0 := by
    apply finSum_zero; intro k
    simp only [hgei, k.isLt, ↓reduceDIte]
    exact polyMul_zero_left _ n
  rw [hL, Int.zero_add]
  apply finSum_congr; intro j
  have hgej : ¬ (p1 + j.val < p1) := by omega
  simp only [hgei, hgej, ↓reduceDIte]
  have hi' : (⟨q1 + i.val - q1, by omega⟩ : Fin q2) = i := Fin.ext (by dsimp only; omega)
  have hj' : (⟨p1 + j.val - p1, by omega⟩ : Fin p2) = j := Fin.ext (by dsimp only; omega)
  rw [hi', hj']

private lemma applyU0_congr {p q : Nat} {a : Fin p → Int} {b : Fin q → Int}
    (φ : BundleHom a b) {u v : Fin p → ZPoly} (h : secEq u v) :
    secEq (applyU0 φ u) (applyU0 φ v) := fun i n => by
  dsimp only [applyU0]
  rw [polyFinSum_coeff, polyFinSum_coeff]
  apply finSum_congr; intro j
  dsimp only [polyMul]
  apply finSum_congr; intro k
  rw [h j (n - k.val)]

private lemma applyU1_congr {p q : Nat} {a : Fin p → Int} {b : Fin q → Int}
    (φ : BundleHom a b) {u v : Fin p → ZPoly} (h : secEq u v) :
    secEq (applyU1 φ u) (applyU1 φ v) := fun i n => by
  dsimp only [applyU1]
  rw [polyFinSum_coeff, polyFinSum_coeff]
  apply finSum_congr; intro j
  dsimp only [polyMul]
  apply finSum_congr; intro k
  rw [h j (n - k.val)]

private lemma isGlobalSES_directSum {p1 q1 r1 p2 q2 r2 : Nat}
    {a1 : Fin p1 → Int} {b1 : Fin q1 → Int} {c1 : Fin r1 → Int}
    {a2 : Fin p2 → Int} {b2 : Fin q2 → Int} {c2 : Fin r2 → Int}
    {f1 : BundleHom a1 b1} {g1 : BundleHom b1 c1}
    {f2 : BundleHom a2 b2} {g2 : BundleHom b2 c2}
    (h1 : IsGlobalSES f1 g1) (h2 : IsGlobalSES f2 g2) :
    IsGlobalSES (bundleHomDirectSum f1 f2) (bundleHomDirectSum g1 g2) := by
  rcases h1 with ⟨gf0_1, gf1_1, inj0_1, inj1_1, surj0_1, surj1_1, ex0_1, ex1_1⟩
  rcases h2 with ⟨gf0_2, gf1_2, inj0_2, inj1_2, surj0_2, surj1_2, ex0_2, ex1_2⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro w i
    by_cases hi : i.val < r1
    · have hieq : i = ⟨i.val, by omega⟩ := Fin.ext rfl
      rw [hieq]
      refine polyEq_trans (applyU0_directSum_left g1 g2 _ ⟨i.val, hi⟩) ?_
      refine polyEq_trans (applyU0_congr g1 (fun j => applyU0_directSum_left f1 f2 w j) ⟨i.val, hi⟩) ?_
      exact gf0_1 _ ⟨i.val, hi⟩
    · have hieq : i = ⟨r1 + (i.val - r1), by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [hieq]
      refine polyEq_trans (applyU0_directSum_right g1 g2 _ ⟨i.val - r1, by omega⟩) ?_
      refine polyEq_trans (applyU0_congr g2 (fun j => applyU0_directSum_right f1 f2 w j) ⟨i.val - r1, by omega⟩) ?_
      exact gf0_2 _ ⟨i.val - r1, by omega⟩
  · intro w i
    by_cases hi : i.val < r1
    · have hieq : i = ⟨i.val, by omega⟩ := Fin.ext rfl
      rw [hieq]
      refine polyEq_trans (applyU1_directSum_left g1 g2 _ ⟨i.val, hi⟩) ?_
      refine polyEq_trans (applyU1_congr g1 (fun j => applyU1_directSum_left f1 f2 w j) ⟨i.val, hi⟩) ?_
      exact gf1_1 _ ⟨i.val, hi⟩
    · have hieq : i = ⟨r1 + (i.val - r1), by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [hieq]
      refine polyEq_trans (applyU1_directSum_right g1 g2 _ ⟨i.val - r1, by omega⟩) ?_
      refine polyEq_trans (applyU1_congr g2 (fun j => applyU1_directSum_right f1 f2 w j) ⟨i.val - r1, by omega⟩) ?_
      exact gf1_2 _ ⟨i.val - r1, by omega⟩
  · intro w hfw
    have hw1 : secEq (fun j : Fin p1 => w ⟨j.val, by omega⟩) secZero :=
      inj0_1 _ (fun i => polyEq_trans (polyEq_symm (applyU0_directSum_left f1 f2 w i)) (hfw ⟨i.val, by omega⟩))
    have hw2 : secEq (fun j : Fin p2 => w ⟨p1 + j.val, by omega⟩) secZero :=
      inj0_2 _ (fun i => polyEq_trans (polyEq_symm (applyU0_directSum_right f1 f2 w i)) (hfw ⟨q1 + i.val, by omega⟩))
    intro j
    by_cases hj : j.val < p1
    · exact hw1 ⟨j.val, hj⟩
    · have hjeq : j = ⟨p1 + (j.val - p1), by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [hjeq]; exact hw2 ⟨j.val - p1, by omega⟩
  · intro w hfw
    have hw1 : secEq (fun j : Fin p1 => w ⟨j.val, by omega⟩) secZero :=
      inj1_1 _ (fun i => polyEq_trans (polyEq_symm (applyU1_directSum_left f1 f2 w i)) (hfw ⟨i.val, by omega⟩))
    have hw2 : secEq (fun j : Fin p2 => w ⟨p1 + j.val, by omega⟩) secZero :=
      inj1_2 _ (fun i => polyEq_trans (polyEq_symm (applyU1_directSum_right f1 f2 w i)) (hfw ⟨q1 + i.val, by omega⟩))
    intro j
    by_cases hj : j.val < p1
    · exact hw1 ⟨j.val, hj⟩
    · have hjeq : j = ⟨p1 + (j.val - p1), by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [hjeq]; exact hw2 ⟨j.val - p1, by omega⟩
  · intro u
    rcases surj0_1 (fun i : Fin r1 => u ⟨i.val, by omega⟩) with ⟨v1, hv1⟩
    rcases surj0_2 (fun i : Fin r2 => u ⟨r1 + i.val, by omega⟩) with ⟨v2, hv2⟩
    refine ⟨fun j => if h : j.val < q1 then v1 ⟨j.val, h⟩ else v2 ⟨j.val - q1, by omega⟩, fun i => ?_⟩
    by_cases hi : i.val < r1
    · have hieq : i = ⟨i.val, by omega⟩ := Fin.ext rfl
      rw [hieq]
      refine polyEq_trans (applyU0_directSum_left g1 g2 _ ⟨i.val, hi⟩) ?_
      refine polyEq_trans (applyU0_congr g1 (fun j => by simp [j.isLt]; exact polyEq_refl _) ⟨i.val, hi⟩) ?_
      exact hv1 ⟨i.val, hi⟩
    · have hieq : i = ⟨r1 + (i.val - r1), by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [hieq]
      refine polyEq_trans (applyU0_directSum_right g1 g2 _ ⟨i.val - r1, by omega⟩) ?_
      refine polyEq_trans (applyU0_congr g2 (fun j => by
        have hge : ¬ (q1 + j.val < q1) := by omega
        have hsub : q1 + j.val - q1 = j.val := by omega
        simp [hge, hsub]; exact polyEq_refl _) ⟨i.val - r1, by omega⟩) ?_
      exact hv2 ⟨i.val - r1, by omega⟩
  · intro u
    rcases surj1_1 (fun i : Fin r1 => u ⟨i.val, by omega⟩) with ⟨v1, hv1⟩
    rcases surj1_2 (fun i : Fin r2 => u ⟨r1 + i.val, by omega⟩) with ⟨v2, hv2⟩
    refine ⟨fun j => if h : j.val < q1 then v1 ⟨j.val, h⟩ else v2 ⟨j.val - q1, by omega⟩, fun i => ?_⟩
    by_cases hi : i.val < r1
    · have hieq : i = ⟨i.val, by omega⟩ := Fin.ext rfl
      rw [hieq]
      refine polyEq_trans (applyU1_directSum_left g1 g2 _ ⟨i.val, hi⟩) ?_
      refine polyEq_trans (applyU1_congr g1 (fun j => by simp [j.isLt]; exact polyEq_refl _) ⟨i.val, hi⟩) ?_
      exact hv1 ⟨i.val, hi⟩
    · have hieq : i = ⟨r1 + (i.val - r1), by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [hieq]
      refine polyEq_trans (applyU1_directSum_right g1 g2 _ ⟨i.val - r1, by omega⟩) ?_
      refine polyEq_trans (applyU1_congr g2 (fun j => by
        have hge : ¬ (q1 + j.val < q1) := by omega
        have hsub : q1 + j.val - q1 = j.val := by omega
        simp [hge, hsub]; exact polyEq_refl _) ⟨i.val - r1, by omega⟩) ?_
      exact hv2 ⟨i.val - r1, by omega⟩
  · intro v hgv
    rcases ex0_1 (fun j : Fin q1 => v ⟨j.val, by omega⟩)
      (fun i => polyEq_trans (polyEq_symm (applyU0_directSum_left g1 g2 v i)) (hgv ⟨i.val, by omega⟩)) with ⟨w1, hw1⟩
    rcases ex0_2 (fun j : Fin q2 => v ⟨q1 + j.val, by omega⟩)
      (fun i => polyEq_trans (polyEq_symm (applyU0_directSum_right g1 g2 v i)) (hgv ⟨r1 + i.val, by omega⟩)) with ⟨w2, hw2⟩
    refine ⟨fun j => if h : j.val < p1 then w1 ⟨j.val, h⟩ else w2 ⟨j.val - p1, by omega⟩, fun i => ?_⟩
    by_cases hi : i.val < q1
    · have hieq : i = ⟨i.val, by omega⟩ := Fin.ext rfl
      rw [hieq]
      refine polyEq_trans (applyU0_directSum_left f1 f2 _ ⟨i.val, hi⟩) ?_
      refine polyEq_trans (applyU0_congr f1 (fun j => by simp [j.isLt]; exact polyEq_refl _) ⟨i.val, hi⟩) ?_
      exact hw1 ⟨i.val, hi⟩
    · have hieq : i = ⟨q1 + (i.val - q1), by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [hieq]
      refine polyEq_trans (applyU0_directSum_right f1 f2 _ ⟨i.val - q1, by omega⟩) ?_
      refine polyEq_trans (applyU0_congr f2 (fun j => by
        have hge : ¬ (p1 + j.val < p1) := by omega
        have hsub : p1 + j.val - p1 = j.val := by omega
        simp [hge, hsub]; exact polyEq_refl _) ⟨i.val - q1, by omega⟩) ?_
      exact hw2 ⟨i.val - q1, by omega⟩
  · intro v hgv
    rcases ex1_1 (fun j : Fin q1 => v ⟨j.val, by omega⟩)
      (fun i => polyEq_trans (polyEq_symm (applyU1_directSum_left g1 g2 v i)) (hgv ⟨i.val, by omega⟩)) with ⟨w1, hw1⟩
    rcases ex1_2 (fun j : Fin q2 => v ⟨q1 + j.val, by omega⟩)
      (fun i => polyEq_trans (polyEq_symm (applyU1_directSum_right g1 g2 v i)) (hgv ⟨r1 + i.val, by omega⟩)) with ⟨w2, hw2⟩
    refine ⟨fun j => if h : j.val < p1 then w1 ⟨j.val, h⟩ else w2 ⟨j.val - p1, by omega⟩, fun i => ?_⟩
    by_cases hi : i.val < q1
    · have hieq : i = ⟨i.val, by omega⟩ := Fin.ext rfl
      rw [hieq]
      refine polyEq_trans (applyU1_directSum_left f1 f2 _ ⟨i.val, hi⟩) ?_
      refine polyEq_trans (applyU1_congr f1 (fun j => by simp [j.isLt]; exact polyEq_refl _) ⟨i.val, hi⟩) ?_
      exact hw1 ⟨i.val, hi⟩
    · have hieq : i = ⟨q1 + (i.val - q1), by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [hieq]
      refine polyEq_trans (applyU1_directSum_right f1 f2 _ ⟨i.val - q1, by omega⟩) ?_
      refine polyEq_trans (applyU1_congr f2 (fun j => by
        have hge : ¬ (p1 + j.val < p1) := by omega
        have hsub : p1 + j.val - p1 = j.val := by omega
        simp [hge, hsub]; exact polyEq_refl _) ⟨i.val - q1, by omega⟩) ?_
      exact hw2 ⟨i.val - q1, by omega⟩

private lemma isGlobalSES_cast {p q r p' q' r' : Nat}
    {a : Fin p → Int} {b : Fin q → Int} {c : Fin r → Int}
    {a' : Fin p' → Int} {b' : Fin q' → Int} {c' : Fin r' → Int}
    (hp : p = p') (hq : q = q') (hr : r = r')
    (ha : hp ▸ a = a') (hb : hq ▸ b = b') (hc : hr ▸ c = c')
    (h : ∃ (f : BundleHom a b) (g : BundleHom b c), IsGlobalSES f g) :
    ∃ (f : BundleHom a' b') (g : BundleHom b' c'), IsGlobalSES f g := by
  subst hp; subst hq; subst hr; subst ha; subst hb; subst hc; exact h

private lemma part4_ses (r : Nat) (a : Fin r → Int) (m : Int) (hm : ∀ i : Fin r, m ≤ a i) :
    let D : Nat := finSumNat (fun i : Fin r => (a i - m).toNat)
    ∃ (f : BundleHom (constBundle D (m - 1)) (constBundle (D + r) m))
      (g : BundleHom (constBundle (D + r) m) a),
      IsGlobalSES f g := by
  induction r with
  | zero =>
    refine ⟨⟨Fin.elim0, Fin.elim0, fun i => i.elim0⟩, ⟨Fin.elim0, Fin.elim0, fun i => i.elim0⟩, ?_⟩
    refine ⟨fun _ i => i.elim0, fun _ i => i.elim0, fun _ _ i => i.elim0, fun _ _ i => i.elim0,
            fun _ => ⟨Fin.elim0, fun i => i.elim0⟩, fun _ => ⟨Fin.elim0, fun i => i.elim0⟩,
            fun _ _ => ⟨Fin.elim0, fun i => i.elim0⟩, fun _ _ => ⟨Fin.elim0, fun i => i.elim0⟩⟩
  | succ r ih =>
    let a' : Fin r → Int := fun i => a i.castSucc
    let dLast : Nat := (a (Fin.last r) - m).toNat
    let D' : Nat := finSumNat (fun i : Fin r => (a' i - m).toNat)
    have hD : finSumNat (fun i : Fin (r + 1) => (a i - m).toNat) = D' + dLast := rfl
    rcases ih a' (fun i => hm i.castSucc) with ⟨f1, g1, hses1⟩
    have hses2 := koszul_isGlobalSES m dLast
    have hsum := isGlobalSES_directSum hses1 hses2
    have ha_eq : appendBundle a' (constBundle 1 (m + (dLast : Int))) = a := by
      funext i
      dsimp only [appendBundle, a', constBundle]
      by_cases hi : i.val < r
      · simp only [hi, ↓reduceDIte]; rfl
      · simp only [hi, ↓reduceDIte]
        have hilast : i = Fin.last r := Fin.ext (by have := i.isLt; simp; omega)
        rw [hilast]
        have hle := hm (Fin.last r)
        dsimp only [dLast]; omega
    have hconst1 : appendBundle (constBundle D' (m - 1)) (constBundle dLast (m - 1)) =
        constBundle (D' + dLast) (m - 1) := by
      funext i; dsimp only [appendBundle, constBundle]; split <;> rfl
    have hdim : (D' + r) + (dLast + 1) = (D' + dLast) + (r + 1) := by omega
    have hconst2 : hdim ▸ appendBundle (constBundle (D' + r) m) (constBundle (dLast + 1) m) =
        constBundle ((D' + dLast) + (r + 1)) m := by
      have h : ∀ (n1 n2 : Nat) (hn : n1 = n2) (b : Fin n1 → Int),
          (∀ i, b i = m) → hn ▸ b = constBundle n2 m := by
        intro n1 n2 hn b hb; subst hn; funext i; exact hb i
      exact h _ _ hdim _ (fun i => by dsimp only [appendBundle, constBundle]; split <;> rfl)
    exact isGlobalSES_cast rfl hdim rfl hconst1 hconst2 ha_eq ⟨_, _, hsum⟩

private lemma rkHom_splitClass {r : Nat} (a : Fin r → Int) : rkHom (splitClass a) = (r : Int) := by
  unfold splitClass
  rw [rkHom_linComb]
  have h1 : (fun i : Fin r => (1 : Int) * rkHom (basisO (a i))) = fun _ => 1 := by
    funext i; rw [rkHom_basisO, Int.mul_one]
  rw [h1]
  clear a h1
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [finSum]
    rw [ih]
    omega

private lemma degHom_splitClass {r : Nat} (a : Fin r → Int) :
    degHom (splitClass a) = finSum a := by
  unfold splitClass
  rw [degHom_linComb]
  apply finSum_congr; intro i
  rw [degHom_basisO, Int.one_mul]

private lemma finSum_eq_rm_plus_D {r : Nat} (a : Fin r → Int) (m : Int) (hm : ∀ i, m ≤ a i) :
    finSum a = (r : Int) * m + (finSumNat (fun i => (a i - m).toNat) : Int) := by
  induction r with
  | zero => simp [finSum, finSumNat]
  | succ r ih =>
    simp only [finSum, finSumNat]
    rw [ih (fun i => a i.castSucc) (fun i => hm i.castSucc)]
    have hlast := hm (Fin.last r)
    simp only [Int.natCast_add, Int.add_mul]
    omega

end OMA.S_mo_380487

open OMA.S_mo_380487 in
theorem OMA.solution : type_of% @OMA.S_mo_380487.main := by
  refine ⟨⟨part1a, part1b⟩, ⟨?_, ?_⟩, ⟨part3_inEulerIdeal_iff, fun r d => ⟨rkHom_quillenRep r d, degHom_quillenRep r d⟩, part3_sub_quillenRep, part3_mul_hom, ?_⟩, ?_⟩
  -- Part 2a
  · intro a b hba φ
    exact polyTransition_neg_zero hba (φ.compat ⟨0, by decide⟩ ⟨0, by decide⟩)
  -- Part 2b: Euler SES from koszulF m 1, koszulG m 1
  · intro m
    have hses := koszul_isGlobalSES m 1
    have h1 : constBundle 1 (m + (1 : Nat)) = constBundle 1 (m + 1) := rfl
    refine ⟨koszulF m 1, koszulG m 1, hses, ?_⟩
    intro σ hcomp
    have h0 := (hcomp ⟨0, by decide⟩ ⟨0, by decide⟩).1 0
    have hzero : ∀ j : Fin 2, polyEq (σ.mat0 j ⟨0, by decide⟩) polyZero := fun j =>
      (polyTransition_neg_zero (by dsimp only [constBundle]; omega) (σ.compat j ⟨0, by decide⟩)).1
    have hL : (polyFinSum (fun j : Fin 2 => polyMul ((koszulG m 1).mat0 ⟨0, by decide⟩ j) (σ.mat0 j ⟨0, by decide⟩))).coeff 0 = 0 := by
      rw [polyFinSum_coeff]
      apply finSum_zero; intro j
      dsimp only [polyMul]
      apply finSum_zero; intro k
      rw [hzero j (0 - k.val)]; exact Int.mul_zero _
    rw [hL] at h0
    simp [polyOne] at h0
  -- Part 3e: InEulerIdeal (ε * ε)
  · rw [part3_inEulerIdeal_iff, (part3_mul_hom _ _).1, (part3_mul_hom _ _).2]
    rw [rkHom_sub, rkHom_basisO, rkHom_basisO]
    simp
  -- Part 4
  · intro r a m hm
    rcases part4_ses r a m hm with ⟨f, g, hses⟩
    refine ⟨f, g, hses, ?_⟩
    rw [part3_inEulerIdeal_iff]
    constructor
    · rw [rkHom_sub, rkHom_sub, rkHom_splitClass, rkHom_smul, rkHom_smul, rkHom_basisO, rkHom_basisO]
      omega
    · rw [degHom_sub, degHom_sub, degHom_splitClass, degHom_smul, degHom_smul, degHom_basisO, degHom_basisO,
          finSum_eq_rm_plus_D a m hm]
      simp only [Int.natCast_add, Int.add_mul, Int.mul_sub, Int.mul_one]
      omega

