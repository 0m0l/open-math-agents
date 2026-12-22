import OMAStatements.S_mo_57838
import Mathlib.Tactic

namespace OMA.S_mo_57838

/-! ### Section 1: Basic `altSign`, `finSum`, `finList`, `tupleToList`, and `face` lemmas -/

private lemma altSign_succ (i : Nat) : altSign (i + 1) = -altSign i := by
  simp only [altSign]
  split_ifs <;> omega

private lemma altSign_add (a b : Nat) : altSign (a + b) = altSign a * altSign b := by
  simp only [altSign]
  split_ifs <;> omega

private lemma altSign_mul_self (i : Nat) : altSign i * altSign i = 1 := by
  simp only [altSign]
  split_ifs <;> rfl

private lemma finSum_zero {m : Nat} : finSum (fun _ : Fin m => (0 : Int)) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [finSum, ih]

private lemma finSum_add {m : Nat} (f g : Fin m → Int) :
    finSum (fun i => f i + g i) = finSum f + finSum g := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [finSum, ih]; ring

private lemma finSum_sub {m : Nat} (f g : Fin m → Int) :
    finSum (fun i => f i - g i) = finSum f - finSum g := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [finSum, ih]; ring

private lemma finSum_neg {m : Nat} (f : Fin m → Int) :
    finSum (fun i => -f i) = -finSum f := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [finSum, ih]; ring

private lemma finSum_mul_left {m : Nat} (c : Int) (f : Fin m → Int) :
    finSum (fun i => c * f i) = c * finSum f := by
  induction m with
  | zero => simp [finSum]
  | succ m ih => simp only [finSum, ih]; ring

private lemma finSum_eq_zero {m : Nat} {f : Fin m → Int} (h : ∀ i, f i = 0) :
    finSum f = 0 := by
  have : f = fun _ => 0 := funext h
  rw [this, finSum_zero]

private lemma finSum_single {m : Nat} (k : Fin m) (f : Fin m → Int)
    (h0 : ∀ i, i ≠ k → f i = 0) : finSum f = f k := by
  induction m with
  | zero => exact Fin.elim0 k
  | succ m ih =>
    simp only [finSum]
    cases k using Fin.cases with
    | zero =>
      rw [finSum_eq_zero (fun i => h0 i.succ (Fin.succ_ne_zero i)), add_zero]; rfl
    | succ k' =>
      rw [h0 ⟨0, Nat.zero_lt_succ _⟩ (Fin.succ_ne_zero k').symm, zero_add]
      exact ih k' (fun i => f i.succ) (fun i hi => h0 i.succ (fun h => hi (Fin.succ_injective _ h)))

private lemma finSum_pair {m : Nat} (a b : Fin m) (hab : a ≠ b) (f : Fin m → Int)
    (h0 : ∀ i, i ≠ a → i ≠ b → f i = 0) : finSum f = f a + f b := by
  induction m with
  | zero => exact Fin.elim0 a
  | succ m ih =>
    simp only [finSum]
    cases a using Fin.cases with
    | zero =>
      cases b using Fin.cases with
      | zero => exact absurd rfl hab
      | succ b' =>
        congr 1
        exact finSum_single b' (fun i => f i.succ)
          (fun i hi => h0 i.succ (Fin.succ_ne_zero i) (fun h => hi (Fin.succ_injective _ h)))
    | succ a' =>
      cases b using Fin.cases with
      | zero =>
        rw [add_comm]
        congr 1
        exact finSum_single a' (fun i => f i.succ)
          (fun i hi => h0 i.succ (fun h => hi (Fin.succ_injective _ h)) (Fin.succ_ne_zero i))
      | succ b' =>
        rw [h0 ⟨0, Nat.zero_lt_succ _⟩ (Fin.succ_ne_zero a').symm (Fin.succ_ne_zero b').symm, zero_add]
        exact ih a' b' (fun h => hab (congrArg Fin.succ h)) (fun i => f i.succ)
          (fun i ha hb => h0 i.succ (fun h => ha (Fin.succ_injective _ h))
                                    (fun h => hb (Fin.succ_injective _ h)))

private lemma finSum_swap {m n : Nat} (f : Fin m → Fin n → Int) :
    finSum (fun i => finSum (fun j => f i j)) = finSum (fun j => finSum (fun i => f i j)) := by
  induction m with
  | zero => simp [finSum, finSum_zero]
  | succ m ih => simp only [finSum, ih, finSum_add]

private lemma mem_finList {m : Nat} (i : Fin m) : i ∈ finList m := by
  induction m with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    cases i using Fin.cases with
    | zero => exact List.mem_cons_self ..
    | succ i' => exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨i', ih i', rfl⟩)

private lemma mem_tupleToList {α : Type} {k : Nat} {v : Fin k → α} {x : α} :
    x ∈ tupleToList v ↔ ∃ i : Fin k, v i = x := by
  induction k with
  | zero => simp [tupleToList]
  | succ k ih =>
    simp only [tupleToList, List.mem_cons, ih]
    constructor
    · rintro (rfl | ⟨i, rfl⟩)
      · exact ⟨0, rfl⟩
      · exact ⟨i.succ, rfl⟩
    · rintro ⟨i, rfl⟩
      cases i using Fin.cases with
      | zero => exact Or.inl rfl
      | succ i' => exact Or.inr ⟨i', rfl⟩

/-! ### Section 2: Part 1 — `δ ∘ δ = 0` and `f^* ∘ δ = δ ∘ f^*` -/

/-- Simplicial identity: for `j < i`, `face j (face i v) = face (i - 1) (face j v)`. -/
private lemma face_face {α : Type} {k : Nat} (v : Fin (k + 3) → α)
    (i : Fin (k + 3)) (j : Fin (k + 2)) (hji : j.val < i.val) :
    face j (face i v) = face ⟨i.val - 1, by omega⟩ (face ⟨j.val, by omega⟩ v) := by
  funext t
  simp only [face]
  split_ifs <;> first | rfl | (congr 1; ext; dsimp; omega) | (dsimp at *; omega)

/-- General cancellation lemma for double sums with `F i j = -F (j, i - 1)` for `j < i`. -/
private lemma finSum_antisym {n : Nat} (F : Fin (n + 1) → Fin n → Int)
    (hanti : ∀ (i : Fin (n + 1)) (j : Fin n) (hji : j.val < i.val),
      F i j + F ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ ⟨i.val - 1, by have := i.isLt; omega⟩ = 0) :
    finSum (fun i : Fin (n + 1) => finSum (fun j : Fin n => F i j)) = 0 := by
  -- Split each inner sum into `j < i` and `j ≥ i`, and pair them up
  have hsplit : ∀ (m : Nat) (G : Fin (m + 1) → Fin m → Int),
      (∀ (i : Fin (m + 1)) (j : Fin m) (hji : j.val < i.val),
        G i j + G ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ ⟨i.val - 1, by have := i.isLt; omega⟩ = 0) →
      finSum (fun i : Fin (m + 1) => finSum (fun j : Fin m => G i j)) = 0 := by
    intro m
    induction m with
    | zero => intro G _; simp [finSum]
    | succ m ih =>
      intro G hG
      -- Peel off i = 0 from outer sum, and j = 0 from inner sums for i = i'.succ
      conv_lhs => rw [finSum]
      have hpeel : finSum (fun i' : Fin (m + 1) => finSum (fun j : Fin (m + 1) => G i'.succ j)) =
          finSum (fun i' : Fin (m + 1) => G i'.succ ⟨0, Nat.zero_lt_succ _⟩) +
          finSum (fun i' : Fin (m + 1) => finSum (fun j' : Fin m => G i'.succ j'.succ)) := by
        rw [← finSum_add]; rfl
      rw [hpeel]
      have hrest : finSum (fun i' : Fin (m + 1) => finSum (fun j' : Fin m => G i'.succ j'.succ)) = 0 :=
        ih (fun i' j' => G i'.succ j'.succ) (fun i' j' hji => by
          have := hG i'.succ j'.succ (by simp; omega)
          have hi' : (⟨i'.val - 1 + 1, by have := i'.isLt; omega⟩ : Fin (m + 1)) = i' :=
            Fin.ext (by dsimp; omega)
          simpa [hi'] using this)
      rw [hrest, add_zero, ← finSum_add]
      apply finSum_eq_zero
      intro i'
      have := hG i'.succ ⟨0, Nat.zero_lt_succ _⟩ (by simp)
      simpa [add_comm] using this
  exact hsplit n F hanti

private lemma coboundary_coboundary {V k : Nat} (c : Cochain V k)
    (v : Fin (k + 3) → Fin V) :
    coboundary (coboundary c) v = 0 := by
  simp only [coboundary]
  simp_rw [← finSum_mul_left]
  apply finSum_antisym
  intro i j hji
  rw [face_face v i j hji]
  have hsign : altSign i.val * altSign j.val + altSign j.val * altSign (i.val - 1) = 0 := by
    have hi : i.val = (i.val - 1) + 1 := by omega
    have hneg : altSign i.val = -altSign (i.val - 1) := by
      conv_lhs => rw [hi]
      exact altSign_succ _
    rw [hneg]; ring
  calc altSign i.val * (altSign j.val * c (face ⟨i.val - 1, _⟩ (face ⟨j.val, _⟩ v))) +
       altSign j.val * (altSign (i.val - 1) * c (face ⟨i.val - 1, _⟩ (face ⟨j.val, _⟩ v)))
      = (altSign i.val * altSign j.val + altSign j.val * altSign (i.val - 1)) *
        c (face ⟨i.val - 1, _⟩ (face ⟨j.val, _⟩ v)) := by ring
    _ = 0 := by rw [hsign, zero_mul]

private lemma pullback_coboundary {K L : FinSimpComplex} (f : SimpMap K L) {k : Nat}
    (c : Cochain L.numVerts k) (v : Fin (k + 2) → Fin K.numVerts) :
    pullback f (coboundary c) v = coboundary (pullback f c) v := by
  simp only [pullback, coboundary]
  congr 1; funext i; congr 2
  funext j; simp only [face]; split_ifs <;> rfl

/-! ### Section 3: Part 2 — Prism operator and simplicial homotopy invariance -/

/-- Prism map inserting `f(v_0), ..., f(v_i), g(v_i), ..., g(v_k)` for `i : Fin (k + 1)`. -/
private def prism {K L : FinSimpComplex} {k : Nat}
    (i : Fin (k + 1)) (f g : SimpMap K L) (v : Fin (k + 1) → Fin K.numVerts) :
    Fin (k + 2) → Fin L.numVerts :=
  fun j =>
    if h : j.val ≤ i.val then
      f.toFun (v ⟨j.val, by omega⟩)
    else
      g.toFun (v ⟨j.val - 1, by omega⟩)

/-- Prism operator `P : C^{k+1}(L) → C^k(K)`. -/
private def prismOp {K L : FinSimpComplex} {k : Nat}
    (f g : SimpMap K L) (c : Cochain L.numVerts (k + 1)) : Cochain K.numVerts k :=
  fun v => finSum (fun i : Fin (k + 1) => altSign i.val * c (prism i f g v))

private lemma prism_memTuple {K L : FinSimpComplex} {k : Nat}
    {f g : SimpMap K L} (hfg : Contiguous f g)
    (v : Fin (k + 1) → Fin K.numVerts) (hv : memTuple K v = true) (i : Fin (k + 1)) :
    memTuple L (prism i f g v) = true := by
  apply L.simplex_subset (hfg (tupleToList v) hv)
  intro x hx
  rw [mem_tupleToList] at hx
  rcases hx with ⟨j, rfl⟩
  simp only [prism]
  split_ifs with h
  · exact List.mem_append_left _ (List.mem_map.mpr ⟨v ⟨j.val, by omega⟩, mem_tupleToList.mpr ⟨_, rfl⟩, rfl⟩)
  · exact List.mem_append_right _ (List.mem_map.mpr ⟨v ⟨j.val - 1, by omega⟩, mem_tupleToList.mpr ⟨_, rfl⟩, rfl⟩)

/-- Fundamental chain homotopy identity for the prism operator:
    `δ (P c) v + P (δ c) v = g^* c v - f^* c v`. -/
private lemma prism_homotopy {K L : FinSimpComplex} {m : Nat}
    (f g : SimpMap K L) (c : Cochain L.numVerts (m + 1))
    (v : Fin (m + 2) → Fin K.numVerts) :
    coboundary (prismOp f g c) v + prismOp f g (coboundary c) v =
    pullback g c v - pullback f c v := by
  -- Expand both double sums
  simp only [coboundary, prismOp]
  simp_rw [← finSum_mul_left]
  -- Term 1: ∑_{i : Fin (m+2)} ∑_{j : Fin (m+1)} (-1)^{i+j} c (prism j f g (face i v))
  -- Term 2: ∑_{a : Fin (m+2)} ∑_{b : Fin (m+3)} (-1)^{a+b} c (face b (prism a f g v))
  -- Split Term 2 into b < a, b = a, b = a + 1, b > a + 1:
  --   * b = a and b = a + 1 telescope to `g^* c v - f^* c v`!
  --   * b < a cancels with i = b, j = a - 1 in Term 1!
  --   * b > a + 1 cancels with i = b - 1, j = a in Term 1!
  have hdiag : finSum (fun a : Fin (m + 2) =>
      altSign a.val * (altSign a.val * c (face ⟨a.val, by omega⟩ (prism a f g v))) +
      altSign a.val * (altSign (a.val + 1) * c (face ⟨a.val + 1, by omega⟩ (prism a f g v)))) =
      pullback g c v - pullback f c v := by
    have hstep : ∀ a : Fin (m + 2),
        altSign a.val * (altSign a.val * c (face ⟨a.val, by omega⟩ (prism a f g v))) +
        altSign a.val * (altSign (a.val + 1) * c (face ⟨a.val + 1, by omega⟩ (prism a f g v))) =
        c (face ⟨a.val, by omega⟩ (prism a f g v)) - c (face ⟨a.val + 1, by omega⟩ (prism a f g v)) := by
      intro a
      rw [altSign_succ, ← mul_assoc, altSign_mul_self, one_mul]
      have : altSign a.val * (-altSign a.val * c (face ⟨a.val + 1, by omega⟩ (prism a f g v))) =
             -(altSign a.val * altSign a.val * c (face ⟨a.val + 1, by omega⟩ (prism a f g v))) := by ring
      rw [this, altSign_mul_self, one_mul]
      ring
    simp_rw [hstep]
    -- Define D : Fin (m + 3) → Int by D k = c (if j < k then f(v_j) else g(v_j))
    let D (k : Fin (m + 3)) : Int :=
      c (fun j : Fin (m + 2) => if j.val < k.val then f.toFun (v j) else g.toFun (v j))
    have hD0 : D 0 = pullback g c v := by
      simp [D, pullback]
    have hDlast : D ⟨m + 2, by omega⟩ = pullback f c v := by
      simp only [D, pullback]; congr 1; funext j; simp [j.isLt]
    have hmatch : ∀ a : Fin (m + 2),
        c (face ⟨a.val, by omega⟩ (prism a f g v)) - c (face ⟨a.val + 1, by omega⟩ (prism a f g v)) =
        D ⟨a.val, by omega⟩ - D ⟨a.val + 1, by omega⟩ := by
      intro a
      congr 1
      · congr 1; funext j; simp only [face, prism]; split_ifs <;> first | rfl | (congr 2; ext; dsimp; omega) | omega
      · congr 1; funext j; simp only [face, prism]; split_ifs <;> first | rfl | (congr 2; ext; dsimp; omega) | omega
    simp_rw [hmatch]
    -- Telescoping sum ∑_{a=0}^{m+1} (D a - D (a+1)) = D 0 - D (m+2)
    have htele : ∀ (n : Nat) (F : Fin (n + 1) → Int),
        finSum (fun a : Fin n => F ⟨a.val, by omega⟩ - F ⟨a.val + 1, by omega⟩) =
        F 0 - F ⟨n, by omega⟩ := by
      intro n
      induction n with
      | zero => intro F; simp [finSum]
      | succ n ih =>
        intro F
        simp only [finSum, Fin.val_succ]
        have := ih (fun k : Fin (n + 1) => F k.succ)
        dsimp at this
        have h0 : F ⟨0, by omega⟩ = F 0 := rfl
        have h1 : F ⟨0 + 1, by omega⟩ = F 1 := rfl
        linarith
    rw [htele (m + 2) D, hD0, hDlast]
  -- Show that Term 1 + (Term 2 - diag) = 0
  have hoff :
      finSum (fun i : Fin (m + 2) => finSum (fun j : Fin (m + 1) =>
        altSign i.val * (altSign j.val * c (prism j f g (face i v))))) +
      finSum (fun a : Fin (m + 2) =>
        finSum (fun b : Fin (m + 3) => altSign a.val * (altSign b.val * c (face b (prism a f g v)))) -
        (altSign a.val * (altSign a.val * c (face ⟨a.val, by omega⟩ (prism a f g v))) +
         altSign a.val * (altSign (a.val + 1) * c (face ⟨a.val + 1, by omega⟩ (prism a f g v))))) = 0 := by
    -- Rewrite the inner difference in Term 2 as a sum over j : Fin (m + 1)
    -- where j < a corresponds to b = j, and j ≥ a corresponds to b = j + 2!
    have hinner : ∀ a : Fin (m + 2),
        finSum (fun b : Fin (m + 3) => altSign a.val * (altSign b.val * c (face b (prism a f g v)))) -
        (altSign a.val * (altSign a.val * c (face ⟨a.val, by omega⟩ (prism a f g v))) +
         altSign a.val * (altSign (a.val + 1) * c (face ⟨a.val + 1, by omega⟩ (prism a f g v)))) =
        finSum (fun j : Fin (m + 1) =>
          if h : j.val < a.val then
            altSign a.val * (altSign j.val * c (face ⟨j.val, by omega⟩ (prism a f g v)))
          else
            altSign a.val * (altSign (j.val + 2) * c (face ⟨j.val + 2, by omega⟩ (prism a f g v)))) := by
      intro a
      -- General lemma: removing two adjacent indices a, a+1 from Fin (n + 2)
      have hrem2 : ∀ (n : Nat) (k : Fin (n + 1)) (F : Fin (n + 2) → Int),
          finSum F - (F ⟨k.val, by omega⟩ + F ⟨k.val + 1, by omega⟩) =
          finSum (fun j : Fin n => if h : j.val < k.val then F ⟨j.val, by omega⟩ else F ⟨j.val + 2, by omega⟩) := by
        intro n
        induction n with
        | zero =>
          intro k F
          have hk : k = 0 := Fin.ext (by omega)
          subst hk; simp [finSum]
        | succ n ih =>
          intro k F
          cases k using Fin.cases with
          | zero =>
            conv_lhs => rw [finSum]; arg 1; arg 2; rw [finSum]
            have h0 : ∀ j : Fin (n + 1), ¬ (j.val < (0 : Fin (n + 2)).val) := by intro j; simp
            simp_rw [dif_neg (h0 _)]
            have : (fun j : Fin (n + 1) => F ⟨j.val + 2, by omega⟩) =
                   (fun j : Fin (n + 1) => F j.succ.succ) := rfl
            rw [this]
            have h00 : F ⟨(0 : Fin (n + 2)).val, by omega⟩ = F ⟨0, Nat.zero_lt_succ _⟩ := rfl
            have h01 : F ⟨(0 : Fin (n + 2)).val + 1, by omega⟩ = F (⟨0, Nat.zero_lt_succ _⟩ : Fin (n + 2)).succ := rfl
            rw [h00, h01]; ring
          | succ k' =>
            conv_lhs => rw [finSum]
            conv_rhs => rw [finSum]
            have hlt0 : 0 < k'.succ.val := by simp
            rw [dif_pos hlt0]
            have hrec := ih k' (fun i : Fin (n + 2) => F i.succ)
            have hshift : (fun j : Fin n =>
                if h : j.succ.val < k'.succ.val then F ⟨j.succ.val, by omega⟩ else F ⟨j.succ.val + 2, by omega⟩) =
                (fun j : Fin n =>
                if h : j.val < k'.val then F (⟨j.val, by omega⟩ : Fin (n + 2)).succ else F (⟨j.val + 2, by omega⟩ : Fin (n + 2)).succ) := by
              funext j
              by_cases hj : j.val < k'.val
              · rw [dif_pos (by simp; omega), dif_pos hj]; rfl
              · rw [dif_neg (by simp; omega), dif_neg hj]; rfl
            rw [hshift, ← hrec]
            have h1 : F ⟨k'.succ.val, by omega⟩ = F (⟨k'.val, by omega⟩ : Fin (n + 2)).succ := rfl
            have h2 : F ⟨k'.succ.val + 1, by omega⟩ = F (⟨k'.val + 1, by omega⟩ : Fin (n + 2)).succ := rfl
            rw [h1, h2]; ring
      exact hrem2 (m + 1) a (fun b => altSign a.val * (altSign b.val * c (face b (prism a f g v))))
    simp_rw [hinner]
    -- Now pair (i, j) in Term 1 with (a, j') in Term 2:
    --   * In Term 1, for j < i: pair with a = j, j' = i - 1 (so j' ≥ a, b = i + 1? wait:
    --     let's check! face b (prism a f g v):
    --     - if b < a: face b (prism a f g v) = prism (a - 1) f g (face b v), with sign (-1)^{a + b},
    --       which cancels Term 1 at i = b, j = a - 1 (sign (-1)^{b + a - 1})!
    --     - if b ≥ a + 2: face b (prism a f g v) = prism a f g (face (b - 1) v), with sign (-1)^{a + b},
    --       which cancels Term 1 at i = b - 1, j = a (sign (-1)^{b - 1 + a})!)
    -- Notice: in Term 2, for fixed (a, j):
    --   - if j < a: i = j, j_1 = a - 1 (here j_1 ≥ i!)
    --   - if j ≥ a: i = j + 1, j_1 = a (here j_1 < i!)
    -- So we can swap Term 1 to sum over j first, then split i ≤ j vs i > j!
    rw [finSum_swap (fun i j => altSign i.val * (altSign j.val * c (prism j f g (face i v))))]
    -- Wait: Term 1 has outer Fin (m + 1) (j) and inner Fin (m + 2) (i).
    -- Term 2 has outer Fin (m + 2) (a) and inner Fin (m + 1) (j).
    -- Swap Term 2 so it ALSO has outer Fin (m + 1) and inner Fin (m + 2)!
    -- Actually even simpler: split Term 2's inner sum into (j < a) + (j ≥ a),
    -- and Term 1's sum into (i ≤ j) + (i > j)!
    let T1_le (i : Fin (m + 2)) (j : Fin (m + 1)) : Int :=
      if i.val ≤ j.val then altSign i.val * (altSign j.val * c (prism j f g (face i v))) else 0
    let T1_gt (i : Fin (m + 2)) (j : Fin (m + 1)) : Int :=
      if j.val < i.val then altSign i.val * (altSign j.val * c (prism j f g (face i v))) else 0
    let T2_lt (a : Fin (m + 2)) (j : Fin (m + 1)) : Int :=
      if j.val < a.val then altSign a.val * (altSign j.val * c (face ⟨j.val, by omega⟩ (prism a f g v))) else 0
    let T2_ge (a : Fin (m + 2)) (j : Fin (m + 1)) : Int :=
      if a.val ≤ j.val then altSign a.val * (altSign (j.val + 2) * c (face ⟨j.val + 2, by omega⟩ (prism a f g v))) else 0
    have hT1 : finSum (fun j : Fin (m + 1) => finSum (fun i : Fin (m + 2) =>
        altSign i.val * (altSign j.val * c (prism j f g (face i v))))) =
        finSum (fun j : Fin (m + 1) => finSum (fun i : Fin (m + 2) => T1_le i j)) +
        finSum (fun j : Fin (m + 1) => finSum (fun i : Fin (m + 2) => T1_gt i j)) := by
      rw [← finSum_add]; congr 1; funext j; rw [← finSum_add]; congr 1; funext i
      simp only [T1_le, T1_gt]; split_ifs <;> omega <;> ring
    have hT2 : finSum (fun a : Fin (m + 2) => finSum (fun j : Fin (m + 1) =>
        if h : j.val < a.val then
          altSign a.val * (altSign j.val * c (face ⟨j.val, by omega⟩ (prism a f g v)))
        else
          altSign a.val * (altSign (j.val + 2) * c (face ⟨j.val + 2, by omega⟩ (prism a f g v))))) =
        finSum (fun a : Fin (m + 2) => finSum (fun j : Fin (m + 1) => T2_lt a j)) +
        finSum (fun a : Fin (m + 2) => finSum (fun j : Fin (m + 1) => T2_ge a j)) := by
      rw [← finSum_add]; congr 1; funext a; rw [← finSum_add]; congr 1; funext j
      simp only [T2_lt, T2_ge]; split_ifs <;> omega <;> ring
    rw [hT1, hT2]
    -- Cancellation 1: ∑_j ∑_i T1_le i j + ∑_a ∑_j T2_lt a j = 0
    -- Reindex a = j.succ (since a = 0 has T2_lt 0 j = 0), and i = j' (since i = m+1 has T1_le (m+1) j = 0)!
    have hcancel1 :
        finSum (fun j : Fin (m + 1) => finSum (fun i : Fin (m + 2) => T1_le i j)) +
        finSum (fun a : Fin (m + 2) => finSum (fun j : Fin (m + 1) => T2_lt a j)) = 0 := by
      have h1 : finSum (fun j : Fin (m + 1) => finSum (fun i : Fin (m + 2) => T1_le i j)) =
          finSum (fun j : Fin (m + 1) => finSum (fun i : Fin (m + 1) => T1_le ⟨i.val, by omega⟩ j)) := by
        congr 1; funext j
        have hdrop : ∀ (n : Nat) (F : Fin (n + 1) → Int), F ⟨n, by omega⟩ = 0 →
            finSum F = finSum (fun i : Fin n => F ⟨i.val, by omega⟩) := by
          intro n
          induction n with
          | zero => intro F hF; simp only [finSum, add_zero]; exact hF
          | succ n ih =>
            intro F hF; simp only [finSum]; congr 1
            exact ih (fun i => F i.succ) hF
        exact hdrop (m + 1) (fun i => T1_le i j) (by simp only [T1_le]; split_ifs with h <;> first | omega | rfl)
      have h2 : finSum (fun a : Fin (m + 2) => finSum (fun j : Fin (m + 1) => T2_lt a j)) =
          finSum (fun a : Fin (m + 1) => finSum (fun j : Fin (m + 1) => T2_lt a.succ j)) := by
        conv_lhs => rw [finSum]
        have h0 : finSum (fun j : Fin (m + 1) => T2_lt ⟨0, Nat.zero_lt_succ _⟩ j) = 0 :=
          finSum_eq_zero (fun j => by simp [T2_lt])
        rw [h0, zero_add]
      rw [h1, h2, ← finSum_add]
      apply finSum_eq_zero; intro a
      rw [← finSum_add]; apply finSum_eq_zero; intro b
      simp only [T1_le, T2_lt]
      by_cases hba : b.val ≤ a.val
      · have hlt : b.val < a.succ.val := by simp; omega
        rw [if_pos hba, if_pos hlt]
        have hface : face ⟨b.val, by omega⟩ (prism a.succ f g v) = prism a f g (face ⟨b.val, by omega⟩ v) := by
          funext t; simp only [face, prism, Fin.val_succ]; split_ifs <;> first | rfl | (congr 2; ext; dsimp; omega) | (dsimp at *; omega)
        rw [hface, Fin.val_succ, altSign_succ]
        ring
      · have hnlt : ¬ (b.val < a.succ.val) := by simp; omega
        rw [if_neg hba, if_neg hnlt, add_zero]
    -- Cancellation 2: ∑_j ∑_i T1_gt i j + ∑_a ∑_j T2_ge a j = 0
    -- In T1_gt i j, i = 0 gives 0, so reindex i = b.succ!
    -- In T2_ge a j, a = m + 1 gives 0, so reindex a = ⟨a', _⟩!
    have hcancel2 :
        finSum (fun j : Fin (m + 1) => finSum (fun i : Fin (m + 2) => T1_gt i j)) +
        finSum (fun a : Fin (m + 2) => finSum (fun j : Fin (m + 1) => T2_ge a j)) = 0 := by
      have h1 : finSum (fun j : Fin (m + 1) => finSum (fun i : Fin (m + 2) => T1_gt i j)) =
          finSum (fun j : Fin (m + 1) => finSum (fun b : Fin (m + 1) => T1_gt b.succ j)) := by
        congr 1; funext j; conv_lhs => rw [finSum]
        have : T1_gt ⟨0, Nat.zero_lt_succ _⟩ j = 0 := by simp [T1_gt]
        rw [this, zero_add]
      have h2 : finSum (fun a : Fin (m + 2) => finSum (fun j : Fin (m + 1) => T2_ge a j)) =
          finSum (fun a : Fin (m + 1) => finSum (fun j : Fin (m + 1) => T2_ge ⟨a.val, by omega⟩ j)) := by
        have hdrop : ∀ (n : Nat) (F : Fin (n + 1) → Int), F ⟨n, by omega⟩ = 0 →
            finSum F = finSum (fun i : Fin n => F ⟨i.val, by omega⟩) := by
          intro n
          induction n with
          | zero => intro F hF; simp only [finSum, add_zero]; exact hF
          | succ n ih =>
            intro F hF; simp only [finSum]; congr 1
            exact ih (fun i => F i.succ) hF
        exact hdrop (m + 1) (fun a => finSum (fun j => T2_ge a j))
          (finSum_eq_zero (fun j => by simp only [T2_ge]; split_ifs with h <;> first | omega | rfl))
      rw [h1, h2, ← finSum_add]
      apply finSum_eq_zero; intro a
      rw [← finSum_add]; apply finSum_eq_zero; intro b
      simp only [T1_gt, T2_ge]
      by_cases hab : a.val ≤ b.val
      · have hlt : a.val < b.succ.val := by simp; omega
        rw [if_pos hlt, if_pos hab]
        have hface : face ⟨b.val + 2, by omega⟩ (prism ⟨a.val, by omega⟩ f g v) =
            prism a f g (face b.succ v) := by
          funext t; simp only [face, prism]; split_ifs <;> first | rfl | (congr 2; ext; dsimp; omega) | (dsimp at *; omega)
        rw [hface, Fin.val_succ, altSign_succ, altSign_succ, altSign_succ]
        ring
      · have hnlt : ¬ (a.val < b.succ.val) := by simp; omega
        rw [if_neg hnlt, if_neg hab, add_zero]
    linarith
  rw [finSum_sub] at hoff
  linarith

private lemma part2 (K L : FinSimpComplex) (f g : SimpMap K L) (m : Nat)
    (c : Cochain L.numVerts (m + 1)) (hfg : SimpHomotopic f g) (hc : IsCocycle L (m + 1) c) :
    IsCoboundary K m (fun v => pullback g c v - pullback f c v) := by
  induction hfg with
  | refl f =>
    refine ⟨fun _ => 0, fun v _ => ?_⟩
    simp [coboundary, finSum_zero]
  | @step f' g' hcont =>
    refine ⟨prismOp f' g' c, fun v hv => ?_⟩
    have h := prism_homotopy f' g' c v
    have hzero : prismOp f' g' (coboundary c) v = 0 := by
      simp only [prismOp]
      apply finSum_eq_zero; intro i
      rw [hc (prism i f' g' v) (prism_memTuple hcont v hv i), mul_zero]
    linarith
  | symm _ ih =>
    rcases ih with ⟨u, hu⟩
    refine ⟨fun v => -u v, fun v hv => ?_⟩
    have hneg : coboundary (fun w => -u w) v = -coboundary u v := by
      simp only [coboundary, mul_neg, finSum_neg]
    rw [hneg, hu v hv]; ring
  | trans _ _ ih1 ih2 =>
    rcases ih1 with ⟨u1, hu1⟩
    rcases ih2 with ⟨u2, hu2⟩
    refine ⟨fun v => u1 v + u2 v, fun v hv => ?_⟩
    have hadd : coboundary (fun w => u1 w + u2 w) v = coboundary u1 v + coboundary u2 v := by
      simp only [coboundary, mul_add, finSum_add]
    rw [hadd, hu1 v hv, hu2 v hv]; ring

/-! ### Section 4: Part 3 — Fundamental sphere cocycle `omegaSphere m` & nullhomotopy obstruction -/

private lemma isTopFacetPerm_iff {m : Nat} (v : Fin (m + 2) → Fin (m + 3)) :
    isTopFacetPerm v = true ↔
      (∀ i : Fin (m + 2), (v i).val < m + 2) ∧ Function.Injective v := by
  simp only [isTopFacetPerm, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not]
  constructor
  · rintro ⟨hlt, hinj⟩
    refine ⟨fun i => hlt i (mem_finList i), fun i j hij => ?_⟩
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt' | hgt'
    · rcases hinj i (mem_finList i) j (mem_finList j) with h1 | h2
      · exact h1 hlt'
      · exact h2 hij
    · rcases hinj j (mem_finList j) i (mem_finList i) with h1 | h2
      · exact h1 hgt'
      · exact h2 hij.symm
  · rintro ⟨hlt, hinj⟩
    refine ⟨fun i _ => hlt i, fun i _ j _ => ?_⟩
    by_cases hlt' : i.val < j.val
    · exact Or.inr (fun h => by have := hinj h; subst this; omega)
    · exact Or.inl hlt'

/-- Parity of `inversionCount` when moving element at index `b - 1` to index `a` (for `a < b`)
    in an injective tuple `face a v` vs `face b v` when `v a = v b`. -/
private lemma inversionCount_face_pair {m : Nat} (v : Fin (m + 3) → Fin (m + 3))
    (a b : Fin (m + 3)) (hab : a.val < b.val) (hvab : v a = v b)
    (hinj : ∀ x y : Fin (m + 3), x ≠ y → v x = v y → (x = a ∧ y = b) ∨ (x = b ∧ y = a)) :
    (inversionCount (face a v) + inversionCount (face b v)) % 2 = (b.val - a.val - 1) % 2 := by
  -- Helper: count pairs (i, j) in `Fin n` with `P i j`
  let cnt {n : Nat} (P : Fin n → Fin n → Bool) : Nat :=
    ((finList n).flatMap fun i => (finList n).flatMap fun j => if P i j then [()] else []).length
  have hcnt_add : ∀ {n : Nat} (P Q : Fin n → Fin n → Bool),
      (∀ i j, ¬ (P i j = true ∧ Q i j = true)) →
      cnt (fun i j => P i j || Q i j) = cnt P + cnt Q := by
    intro n P Q hdisj
    simp only [cnt]
    have hlen : ∀ (l : List (Fin n)),
        (l.flatMap fun i => (finList n).flatMap fun j => if (P i j || Q i j) then [()] else []).length =
        (l.flatMap fun i => (finList n).flatMap fun j => if P i j then [()] else []).length +
        (l.flatMap fun i => (finList n).flatMap fun j => if Q i j then [()] else []).length := by
      intro l
      induction l with
      | nil => rfl
      | cons i ls ih =>
        simp only [List.flatMap_cons, List.length_append, ih]
        have hinner : ∀ (l2 : List (Fin n)),
            (l2.flatMap fun j => if (P i j || Q i j) then [()] else []).length =
            (l2.flatMap fun j => if P i j then [()] else []).length +
            (l2.flatMap fun j => if Q i j then [()] else []).length := by
          intro l2
          induction l2 with
          | nil => rfl
          | cons j l2s ih2 =>
            simp only [List.flatMap_cons, List.length_append, ih2]
            have hd := hdisj i j
            cases hp : P i j <;> cases hq : Q i j <;> simp_all <;> omega
        rw [hinner]; omega
    exact hlen (finList n)
  -- For any `x` strictly between `a` and `b`, `v x ≠ v a` (by `hinj`), so
  -- exactly one of `(v x < v a)` or `(v a < v x)` holds!
  -- In `face a v`: the elements are `v_0..v_{a-1}, v_{a+1}..v_{b-1}, v_b, v_{b+1}..v_{m+2}`.
  -- In `face b v`: the elements are `v_0..v_{a-1}, v_a, v_{a+1}..v_{b-1}, v_{b+1}..v_{m+2}`.
  -- Every pair not involving both `v_a`/`v_b` and an element in `(a, b)` has the EXACT same
  -- inversion status in `face a v` and `face b v`!
  -- For each `t` with `a < t < b`:
  --   * In `face a v`, `(t - 1, b - 1)` is an inversion iff `v_b < v_t` (i.e. `v_a < v_t`).
  --   * In `face b v`, `(a, t)` is an inversion iff `v_t < v_a`.
  -- So the sum of their contributions is ALWAYS 1, for each of the `b - a - 1` values of `t`!
  -- Let's prove this cleanly by comparing `inv (face a v)` and `inv (face b v)` via `cnt`!
  let invA (i j : Fin (m + 2)) : Bool :=
    i.val < j.val && (face a v j).val < (face a v i).val
  let invB (i j : Fin (m + 2)) : Bool :=
    i.val < j.val && (face b v j).val < (face b v i).val
  -- Split `invA` into:
  --   invA_mid: `a ≤ i < b - 1 ∧ j = b - 1`
  --   invA_rest: everything else
  -- Split `invB` into:
  --   invB_mid: `i = a ∧ a < j ≤ b - 1`
  --   invB_rest: everything else
  let isMidA (i j : Fin (m + 2)) : Bool :=
    decide (a.val ≤ i.val ∧ i.val < b.val - 1 ∧ j.val = b.val - 1)
  let isMidB (i j : Fin (m + 2)) : Bool :=
    decide (i.val = a.val ∧ a.val < j.val ∧ j.val ≤ b.val - 1)
  have hA : inversionCount (face a v) =
      cnt (fun i j => invA i j && isMidA i j) + cnt (fun i j => invA i j && !isMidA i j) := by
    rw [← hcnt_add _ _ (fun i j ⟨h1, h2⟩ => by cases isMidA i j <;> simp_all)]
    change cnt invA = _
    congr 1; funext i j; cases invA i j <;> cases isMidA i j <;> rfl
  have hB : inversionCount (face b v) =
      cnt (fun i j => invB i j && isMidB i j) + cnt (fun i j => invB i j && !isMidB i j) := by
    rw [← hcnt_add _ _ (fun i j ⟨h1, h2⟩ => by cases isMidB i j <;> simp_all)]
    change cnt invB = _
    congr 1; funext i j; cases invB i j <;> cases isMidB i j <;> rfl
  -- First, show `cnt (invA && !isMidA) = cnt (invB && !isMidB)` via the bijection `σ : Fin (m+2) → Fin (m+2)`
  -- that maps `face a v` indices to `face b v` indices:
  --   i < a ↦ i
  --   a ≤ i < b - 1 ↦ i + 1
  --   i = b - 1 ↦ a
  --   i ≥ b ↦ i
  let σ (i : Fin (m + 2)) : Fin (m + 2) :=
    if h1 : i.val < a.val then i
    else if h2 : i.val < b.val - 1 then ⟨i.val + 1, by omega⟩
    else if h3 : i.val = b.val - 1 then ⟨a.val, by omega⟩
    else i
  let σInv (i : Fin (m + 2)) : Fin (m + 2) :=
    if h1 : i.val < a.val then i
    else if h2 : i.val = a.val then ⟨b.val - 1, by omega⟩
    else if h3 : i.val < b.val then ⟨i.val - 1, by omega⟩
    else i
  have hσ_left : ∀ i, σInv (σ i) = i := by
    intro i; dsimp only [σ]; split_ifs <;> (dsimp only [σInv]; split_ifs <;> first | rfl | (ext; dsimp; omega) | omega)
  have hσ_right : ∀ i, σ (σInv i) = i := by
    intro i; dsimp only [σInv]; split_ifs <;> (dsimp only [σ]; split_ifs <;> first | rfl | (ext; dsimp; omega) | omega)
  have hface_σ : ∀ i, face b v (σ i) = face a v i := by
    intro i; dsimp only [σ]; split_ifs <;> (dsimp only [face]; split_ifs <;>
      first | rfl | (congr 1; ext; dsimp; omega) | (rw [show (⟨a.val, _⟩ : Fin (m + 3)) = a from rfl, show (⟨i.val + 1, _⟩ : Fin (m + 3)) = b from Fin.ext (by dsimp; omega)]; exact hvab) | omega)
  have hrest_eq : ∀ i j, (invA i j && !isMidA i j) = (invB (σ i) (σ j) && !isMidB (σ i) (σ j)) := by
    intro i j
    have h1 : (i.val < j.val ∧ ¬ (a.val ≤ i.val ∧ i.val < b.val - 1 ∧ j.val = b.val - 1)) ↔
        (i.val < j.val ∧ (σ i).val < (σ j).val) := by
      dsimp only [σ]
      split_ifs <;> (try dsimp) <;> omega
    have h2 : ((σ i).val < (σ j).val ∧ ¬ ((σ i).val = a.val ∧ a.val < (σ j).val ∧ (σ j).val ≤ b.val - 1)) ↔
        (i.val < j.val ∧ (σ i).val < (σ j).val) := by
      dsimp only [σ]
      split_ifs <;> (try dsimp) <;> omega
    apply Bool.eq_iff_iff.mpr
    simp only [invA, invB, isMidA, isMidB, hface_σ, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_true_eq, decide_eq_false_iff_not]
    constructor
    · rintro ⟨⟨hlt, hval⟩, hnm⟩; exact ⟨⟨(h1.mp ⟨hlt, hnm⟩).2, hval⟩, (h2.mpr (h1.mp ⟨hlt, hnm⟩)).2⟩
    · rintro ⟨⟨hlt, hval⟩, hnm⟩; exact ⟨⟨(h2.mp ⟨hlt, hnm⟩).1, hval⟩, (h1.mpr (h2.mp ⟨hlt, hnm⟩)).2⟩
  have hnodup : ∀ n, (finList n).Nodup := by
    intro n
    induction n with
    | zero => exact List.nodup_nil
    | succ n ih =>
      simp only [finList, List.nodup_cons]
      exact ⟨fun h => by rcases List.mem_map.mp h with ⟨_, _, h'⟩; exact Fin.succ_ne_zero _ h',
             ih.map (Fin.succ_injective _)⟩
  have hfinset : ∀ n, (finList n).toFinset = Finset.univ := by
    intro n; ext x; simp [mem_finList]
  have hsum_finList : ∀ {n : Nat} (g : Fin n → Nat), ((finList n).map g).sum = ∑ i : Fin n, g i := by
    intro n g
    rw [← hfinset n, List.sum_toFinset g (hnodup n)]
  have hcnt_sum : ∀ (R : Fin (m + 2) → Fin (m + 2) → Bool),
      cnt R = ∑ i : Fin (m + 2), ∑ j : Fin (m + 2), if R i j = true then 1 else 0 := by
    intro R
    simp only [cnt, List.length_flatMap]
    rw [hsum_finList]
    congr 1; funext i
    rw [hsum_finList]
    congr 1; funext j
    cases R i j <;> rfl
  -- Bijection preserves `cnt`
  have hcnt_bij : ∀ (P Q : Fin (m + 2) → Fin (m + 2) → Bool),
      (∀ i j, P i j = Q (σ i) (σ j)) → cnt P = cnt Q := by
    intro P Q hPQ
    rw [hcnt_sum P, hcnt_sum Q]
    simp_rw [← Finset.sum_product']
    refine Finset.sum_bij (fun p _ => (σ p.1, σ p.2)) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro p1 _ p2 _ heq
      have h1 : σ p1.1 = σ p2.1 := congrArg Prod.fst heq
      have h2 : σ p1.2 = σ p2.2 := congrArg Prod.snd heq
      exact Prod.ext (by rw [← hσ_left p1.1, h1, hσ_left]) (by rw [← hσ_left p1.2, h2, hσ_left])
    · intro q _
      exact ⟨(σInv q.1, σInv q.2), Finset.mem_univ _, Prod.ext (hσ_right q.1) (hσ_right q.2)⟩
    · intro p _; simp [hPQ p.1 p.2]
  -- Second, show `cnt (invA && isMidA) + cnt (invB && isMidB) = b.val - a.val - 1`
  have hmid_sum : cnt (fun i j => invA i j && isMidA i j) + cnt (fun i j => invB i j && isMidB i j) =
      b.val - a.val - 1 := by
    rw [hcnt_sum, hcnt_sum]
    have hmidA : (∑ i : Fin (m + 2), ∑ j : Fin (m + 2), if (invA i j && isMidA i j) = true then 1 else 0) =
        ∑ i : Fin (m + 2), if a.val ≤ i.val ∧ i.val < b.val - 1 ∧ (v b).val < (face a v i).val then 1 else 0 := by
      congr 1; funext i
      rw [Finset.sum_eq_single ⟨b.val - 1, by omega⟩]
      · simp only [invA, isMidA, Bool.and_eq_true, decide_eq_true_eq]
        have hfb : face a v ⟨b.val - 1, by omega⟩ = v b := by
          simp only [face]; rw [dif_neg (by omega)]; congr 1; ext; dsimp; omega
        rw [hfb]
        by_cases h1 : a.val ≤ i.val ∧ i.val < b.val - 1 ∧ (v b).val < (face a v i).val
        · rw [if_pos h1, if_pos ⟨⟨h1.2.1, h1.2.2⟩, h1.1, h1.2.1, trivial⟩]
        · rw [if_neg h1, if_neg (by rintro ⟨⟨_, hlt⟩, hle, hlt2, _⟩; exact h1 ⟨hle, hlt2, hlt⟩)]
      · intro j _ hj
        simp only [isMidA, Bool.and_eq_true, decide_eq_true_eq]
        rw [if_neg (by rintro ⟨_, _, _, hjeq⟩; exact hj (Fin.ext hjeq))]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hmidB : (∑ i : Fin (m + 2), ∑ j : Fin (m + 2), if (invB i j && isMidB i j) = true then 1 else 0) =
        ∑ i : Fin (m + 2), if a.val ≤ i.val ∧ i.val < b.val - 1 ∧ (face a v i).val < (v b).val then 1 else 0 := by
      rw [Finset.sum_eq_single ⟨a.val, by omega⟩]
      · -- Reindex j by `σ`: for `a ≤ i < b - 1`, `σ i = i + 1` and `face b v (i + 1) = face a v i`!
        refine Finset.sum_bij (fun j _ => σInv j) (fun _ _ => Finset.mem_univ _)
          (fun j1 _ j2 _ h => by rw [← hσ_right j1, h, hσ_right])
          (fun i _ => ⟨σ i, Finset.mem_univ _, hσ_left i⟩) ?_
        intro j _
        simp only [invB, isMidB, Bool.and_eq_true, decide_eq_true_eq]
        have hfa : face b v ⟨a.val, by omega⟩ = v b := by
          simp only [face]; rw [dif_pos hab, hvab]
        rw [hfa]
        by_cases hj : a.val < j.val ∧ j.val ≤ b.val - 1
        · have hσj : (σInv j).val = j.val - 1 := by
            simp only [σInv]; rw [dif_neg (by omega), dif_neg (by omega), dif_pos (by omega)]
          have hfj : face a v (σInv j) = face b v j := by
            rw [← hface_σ (σInv j), hσ_right]
          rw [hfj, hσj]
          by_cases hlt : (face b v j).val < (v b).val
          · rw [if_pos ⟨⟨hj.1, hlt⟩, trivial, hj.1, hj.2⟩, if_pos ⟨by omega, by omega, hlt⟩]
          · rw [if_neg (by rintro ⟨⟨_, h⟩, _⟩; exact hlt h), if_neg (by rintro ⟨_, _, h⟩; exact hlt h)]
        · rw [if_neg (by rintro ⟨_, _, h1, h2⟩; exact hj ⟨h1, h2⟩)]
          have hnot : ¬ (a.val ≤ (σInv j).val ∧ (σInv j).val < b.val - 1) := by
            simp only [σInv]; split_ifs <;> (try dsimp) <;> omega
          rw [if_neg (by rintro ⟨h1, h2, _⟩; exact hnot ⟨h1, h2⟩)]
      · intro i _ hi
        apply Finset.sum_eq_zero; intro j _
        simp only [isMidB, Bool.and_eq_true, decide_eq_true_eq]
        rw [if_neg (by rintro ⟨_, hieq, _, _⟩; exact hi (Fin.ext hieq))]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hmidA, hmidB, ← Finset.sum_add_distrib]
    have hcomb : (∑ i : Fin (m + 2),
        ((if a.val ≤ i.val ∧ i.val < b.val - 1 ∧ (v b).val < (face a v i).val then 1 else 0) +
         (if a.val ≤ i.val ∧ i.val < b.val - 1 ∧ (face a v i).val < (v b).val then 1 else 0))) =
        ∑ i : Fin (m + 2), if a.val ≤ i.val ∧ i.val < b.val - 1 then 1 else 0 := by
      congr 1; funext i
      by_cases hi : a.val ≤ i.val ∧ i.val < b.val - 1
      · have hne : face a v i ≠ v b := by
          simp only [face]; rw [dif_neg (by omega)]
          intro heq
          have hne_idx : (⟨i.val + 1, by omega⟩ : Fin (m + 3)) ≠ b := by
            intro h; have := congrArg Fin.val h; dsimp at this; omega
          rcases hinj ⟨i.val + 1, by omega⟩ b hne_idx heq with ⟨h1, _⟩ | ⟨h1, _⟩
          · have := congrArg Fin.val h1; dsimp at this; omega
          · exact hne_idx h1
        have hval_ne : (face a v i).val ≠ (v b).val := fun h => hne (Fin.ext h)
        rcases lt_or_gt_of_ne hval_ne with hlt | hgt
        · rw [if_neg (by omega), if_pos ⟨hi.1, hi.2, hlt⟩, if_pos hi]
        · rw [if_pos ⟨hi.1, hi.2, hgt⟩, if_neg (by omega), if_pos hi]
      · rw [if_neg (by rintro ⟨h1, h2, _⟩; exact hi ⟨h1, h2⟩),
            if_neg (by rintro ⟨h1, h2, _⟩; exact hi ⟨h1, h2⟩), if_neg hi]
    rw [hcomb, Finset.sum_boole]
    -- Card of `{ i : Fin (m + 2) | a ≤ i < b - 1 }` is `b - a - 1`
    have hcard : ((Finset.univ : Finset (Fin (m + 2))).filter fun i => a.val ≤ i.val ∧ i.val < b.val - 1).card =
        (Finset.Ico a.val (b.val - 1)).card := by
      refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
      · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico] at hi ⊢; exact hi
      · intro i1 _ i2 _ h; exact Fin.ext h
      · intro x hx
        simp only [Finset.mem_Ico] at hx
        exact ⟨⟨x, by omega⟩, by simp [hx.1, hx.2], rfl⟩
    rw [hcard, Nat.card_Ico, Nat.cast_id]; omega
  rw [hA, hB, hcnt_bij (fun i j => invA i j && !isMidA i j) (fun i j => invB i j && !isMidB i j) hrest_eq]
  omega

private lemma contains_eq_false_iff {α : Type} [BEq α] [LawfulBEq α] {l : List α} {a : α} :
    l.contains a = false ↔ a ∉ l := by
  rw [← List.contains_iff_mem]
  cases l.contains a <;> simp

private lemma isCocycle_omegaSphere (m : Nat) :
    IsCocycle (sphereComplex (m + 1)) (m + 1) (omegaSphere m) := by
  change ∀ v : Fin (m + 3) → Fin (m + 3), memTuple (sphereComplex (m + 1)) v = true →
    coboundary (omegaSphere m) v = 0
  intro v hv
  simp only [memTuple, sphereComplex, List.any_eq_true, Bool.not_eq_true',
    contains_eq_false_iff] at hv
  rcases hv with ⟨w, _, hw_not⟩
  -- Case 1: some w < m + 2 is missing from v -> no face is a top facet perm
  by_cases hwm : w.val < m + 2
  · simp only [coboundary]
    apply finSum_eq_zero; intro i
    have hnot_perm : isTopFacetPerm (face i v) = false := by
      by_contra h
      have htrue : isTopFacetPerm (face i v) = true := by cases h' : isTopFacetPerm (face i v) <;> simp_all
      rcases (isTopFacetPerm_iff _).mp htrue with ⟨hlt, hinj⟩
      -- `face i v` maps `Fin (m + 2)` injectively into `Fin (m + 2)`, so it is surjective!
      let g : Fin (m + 2) → Fin (m + 2) := fun j => ⟨(face i v j).val, hlt j⟩
      have hginj : Function.Injective g := fun j1 j2 h =>
        hinj (Fin.ext (by simpa [g] using congrArg Fin.val h))
      have hgsurj : Function.Surjective g := Finite.injective_iff_surjective.mp hginj
      rcases hgsurj ⟨w.val, hwm⟩ with ⟨j, hj⟩
      have hfj : face i v j = w := Fin.ext (by simpa [g] using congrArg Fin.val hj)
      apply hw_not
      rw [mem_tupleToList]
      simp only [face] at hfj
      split_ifs at hfj
      · exact ⟨_, hfj⟩
      · exact ⟨_, hfj⟩
    simp [omegaSphere, hnot_perm]
  -- Case 2: w = m + 2 is missing, so ∀ i, (v i).val < m + 2
  · have hall_lt : ∀ i : Fin (m + 3), (v i).val < m + 2 := by
      intro i
      have hne : v i ≠ w := fun h => hw_not (mem_tupleToList.mpr ⟨i, h⟩)
      have hval_ne : (v i).val ≠ w.val := fun h => hne (Fin.ext h)
      omega
    -- By pigeonhole, v : Fin (m + 3) → Fin (m + 2) is not injective
    let g : Fin (m + 3) → Fin (m + 2) := fun i => ⟨(v i).val, hall_lt i⟩
    have hnot_inj : ¬ Function.Injective g := by
      intro hinj
      have hle := Fintype.card_le_of_injective g hinj
      simp at hle
    have hex_pair : ∃ a b : Fin (m + 3), a.val < b.val ∧ v a = v b := by
      by_contra hall
      apply hnot_inj
      intro x y hxy
      by_contra hne
      have hvxy : v x = v y := Fin.ext (by simpa [g] using congrArg Fin.val hxy)
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · exact hall ⟨x, y, hlt, hvxy⟩
      · exact hall ⟨y, x, hgt, hvxy.symm⟩
    rcases hex_pair with ⟨a, b, hab, hvab⟩
    -- Subcase 2a: there is another distinct collision -> every face has a collision
    by_cases huniq : ∀ x y : Fin (m + 3), x ≠ y → v x = v y → (x = a ∧ y = b) ∨ (x = b ∧ y = a)
    · -- Unique collision (a, b): only face a and face b can be permutations
      have hother : ∀ i : Fin (m + 3), i ≠ a → i ≠ b → omegaSphere m (face i v) = 0 := by
        intro i hia hib
        have hnot_perm : isTopFacetPerm (face i v) = false := by
          by_contra h
          have htrue : isTopFacetPerm (face i v) = true := by cases h' : isTopFacetPerm (face i v) <;> simp_all
          rcases (isTopFacetPerm_iff _).mp htrue with ⟨_, hinj⟩
          -- Both a and b survive in `face i v`!
          have hia_val : a.val ≠ i.val := fun h => hia (Fin.ext h.symm)
          have hib_val : b.val ≠ i.val := fun h => hib (Fin.ext h.symm)
          let a' : Fin (m + 2) := if h1 : a.val < i.val then ⟨a.val, by omega⟩ else ⟨a.val - 1, by omega⟩
          let b' : Fin (m + 2) := if h2 : b.val < i.val then ⟨b.val, by omega⟩ else ⟨b.val - 1, by omega⟩
          have hfa' : face i v a' = v a := by
            simp only [face, a']; split_ifs <;> first | rfl | (congr 1; ext; dsimp; omega) | (dsimp at *; omega)
          have hfb' : face i v b' = v b := by
            simp only [face, b']; split_ifs <;> first | rfl | (congr 1; ext; dsimp; omega) | (dsimp at *; omega)
          have heq' : a' = b' := hinj (by rw [hfa', hfb', hvab])
          have hval' := congrArg Fin.val heq'
          simp only [a', b'] at hval'
          split_ifs at hval' <;> dsimp at hval' <;> omega
        simp [omegaSphere, hnot_perm]
      simp only [coboundary]
      rw [finSum_pair a b (Fin.ne_of_lt hab) _ (fun i ha hb => by rw [hother i ha hb, mul_zero])]
      have hpa : isTopFacetPerm (face a v) = true := by
        rw [isTopFacetPerm_iff]
        refine ⟨fun j => by simp only [face]; split_ifs <;> exact hall_lt _, fun j1 j2 h => ?_⟩
        by_contra hne
        simp only [face] at h
        split_ifs at h with h1 h2 h3
        · rcases huniq _ _ (fun heq => hne (Fin.ext (by have := congrArg Fin.val heq; dsimp at this; omega))) h with ⟨h', _⟩ | ⟨_, h'⟩
          · have := congrArg Fin.val h'; dsimp at this; omega
          · have := congrArg Fin.val h'; dsimp at this; omega
        · rcases huniq _ _ (fun heq => by have := congrArg Fin.val heq; dsimp at this; omega) h with ⟨h', _⟩ | ⟨_, h'⟩
          · have := congrArg Fin.val h'; dsimp at this; omega
          · have := congrArg Fin.val h'; dsimp at this; omega
        · rcases huniq _ _ (fun heq => by have := congrArg Fin.val heq; dsimp at this; omega) h with ⟨h', _⟩ | ⟨_, h'⟩
          · have := congrArg Fin.val h'; dsimp at this; omega
          · have := congrArg Fin.val h'; dsimp at this; omega
        · rcases huniq _ _ (fun heq => hne (Fin.ext (by have := congrArg Fin.val heq; dsimp at this; omega))) h with ⟨h', _⟩ | ⟨_, h'⟩
          · have := congrArg Fin.val h'; dsimp at this; omega
          · have := congrArg Fin.val h'; dsimp at this; omega
      have hpb : isTopFacetPerm (face b v) = true := by
        rw [isTopFacetPerm_iff]
        refine ⟨fun j => by simp only [face]; split_ifs <;> exact hall_lt _, fun j1 j2 h => ?_⟩
        by_contra hne
        simp only [face] at h
        split_ifs at h with h1 h2 h3
        · rcases huniq _ _ (fun heq => hne (Fin.ext (by have := congrArg Fin.val heq; dsimp at this; omega))) h with ⟨_, h'⟩ | ⟨h', _⟩
          · have := congrArg Fin.val h'; dsimp at this; omega
          · have := congrArg Fin.val h'; dsimp at this; omega
        · rcases huniq _ _ (fun heq => by have := congrArg Fin.val heq; dsimp at this; omega) h with ⟨_, h'⟩ | ⟨h', _⟩
          · have := congrArg Fin.val h'; dsimp at this; omega
          · have := congrArg Fin.val h'; dsimp at this; omega
        · rcases huniq _ _ (fun heq => by have := congrArg Fin.val heq; dsimp at this; omega) h with ⟨_, h'⟩ | ⟨h', _⟩
          · have := congrArg Fin.val h'; dsimp at this; omega
          · have := congrArg Fin.val h'; dsimp at this; omega
        · rcases huniq _ _ (fun heq => hne (Fin.ext (by have := congrArg Fin.val heq; dsimp at this; omega))) h with ⟨_, h'⟩ | ⟨h', _⟩
          · have := congrArg Fin.val h'; dsimp at this; omega
          · have := congrArg Fin.val h'; dsimp at this; omega
      simp only [omegaSphere, hpa, hpb, ↓reduceIte]
      have hpar := inversionCount_face_pair v a b hab hvab huniq
      rw [← altSign_add, ← altSign_add]
      simp only [altSign]
      split_ifs <;> omega
    · -- Non-unique collision: every face has a collision
      simp only [coboundary]
      apply finSum_eq_zero; intro i
      have hnot_perm : isTopFacetPerm (face i v) = false := by
        by_contra h
        have htrue : isTopFacetPerm (face i v) = true := by cases h' : isTopFacetPerm (face i v) <;> simp_all
        rcases (isTopFacetPerm_iff _).mp htrue with ⟨_, hinj⟩
        push Not at huniq
        rcases huniq with ⟨x, y, hxy_ne, hvxy, hnot_ab, hnot_ba⟩
        -- Either {a, b} avoids i, or {x, y} avoids i!
        have hex_avoid : ∃ p q : Fin (m + 3), p ≠ q ∧ v p = v q ∧ p ≠ i ∧ q ≠ i := by
          by_cases hiab : i ≠ a ∧ i ≠ b
          · exact ⟨a, b, Fin.ne_of_lt hab, hvab, hiab.1.symm, hiab.2.symm⟩
          · by_cases hixy : i ≠ x ∧ i ≠ y
            · exact ⟨x, y, hxy_ne, hvxy, hixy.1.symm, hixy.2.symm⟩
            · -- i ∈ {a, b} and i ∈ {x, y}; the two other elements are distinct and have equal v!
              by_cases hia : i = a
              · subst hia
                by_cases hix : i = x
                · subst hix
                  exact ⟨b, y, fun h => hnot_ab rfl h.symm, hvab.symm.trans hvxy,
                    (Fin.ne_of_lt hab).symm, hxy_ne.symm⟩
                · have hiy : i = y := by tauto
                  subst hiy
                  exact ⟨b, x, fun h => hnot_ba h.symm rfl, hvab.symm.trans hvxy.symm,
                    (Fin.ne_of_lt hab).symm, hxy_ne⟩
              · have hib : i = b := by tauto
                subst hib
                by_cases hix : i = x
                · subst hix
                  exact ⟨a, y, fun h => hnot_ba rfl h.symm, hvab.trans hvxy,
                    Fin.ne_of_lt hab, hxy_ne.symm⟩
                · have hiy : i = y := by tauto
                  subst hiy
                  exact ⟨a, x, fun h => hnot_ab h.symm rfl, hvab.trans hvxy.symm,
                    Fin.ne_of_lt hab, hxy_ne⟩
        rcases hex_avoid with ⟨p, q, hpq, hvpq, hpi, hqi⟩
        have hpq_val : p.val ≠ q.val := fun h => hpq (Fin.ext h)
        have hpi_val : p.val ≠ i.val := fun h => hpi (Fin.ext h)
        have hqi_val : q.val ≠ i.val := fun h => hqi (Fin.ext h)
        let p' : Fin (m + 2) := if h1 : p.val < i.val then ⟨p.val, by omega⟩ else ⟨p.val - 1, by omega⟩
        let q' : Fin (m + 2) := if h2 : q.val < i.val then ⟨q.val, by omega⟩ else ⟨q.val - 1, by omega⟩
        have hfp' : face i v p' = v p := by
          simp only [face, p']; split_ifs <;> first | rfl | (congr 1; ext; dsimp; omega) | (dsimp at *; omega)
        have hfq' : face i v q' = v q := by
          simp only [face, q']; split_ifs <;> first | rfl | (congr 1; ext; dsimp; omega) | (dsimp at *; omega)
        have heq' : p' = q' := hinj (by rw [hfp', hfq', hvpq])
        have hval' := congrArg Fin.val heq'
        simp only [p', q'] at hval'
        split_ifs at hval' <;> dsimp at hval' <;> omega
      simp [omegaSphere, hnot_perm]

private lemma part3 (m : Nat) :
    IsCocycle (sphereComplex (m + 1)) (m + 1) (omegaSphere m) ∧
    ∀ (K : FinSimpComplex) (f : SimpMap K (sphereComplex (m + 1))),
      SimpNullhomotopic f →
      IsCoboundary K m (pullback f (omegaSphere m)) := by
  refine ⟨isCocycle_omegaSphere m, ?_⟩
  intro K f ⟨v0, hv0, hhom⟩
  rcases part2 K (sphereComplex (m + 1)) f (constSimpMap K (sphereComplex (m + 1)) v0 hv0) m
    (omegaSphere m) hhom (isCocycle_omegaSphere m) with ⟨u, hu⟩
  refine ⟨fun w => -u w, fun w hw => ?_⟩
  have hconst : pullback (constSimpMap K (sphereComplex (m + 1)) v0 hv0) (omegaSphere m) w = 0 := by
    have hnot : isTopFacetPerm (fun _ : Fin (m + 2) => v0) = false := by
      by_contra h
      have htrue : isTopFacetPerm (fun _ : Fin (m + 2) => v0) = true := by
        cases h' : isTopFacetPerm (fun _ : Fin (m + 2) => v0) <;> simp_all
      rcases (isTopFacetPerm_iff _).mp htrue with ⟨_, hinj⟩
      have h01 : (⟨0, by omega⟩ : Fin (m + 2)) = ⟨1, by omega⟩ := hinj rfl
      have := congrArg Fin.val h01; simp at this
    simp [pullback, constSimpMap, omegaSphere, hnot]
  have hneg : coboundary (fun x => -u x) w = -coboundary u w := by
    simp only [coboundary, mul_neg, finSum_neg]
  rw [hneg, hu w hw]
  dsimp only
  rw [hconst]
  ring

/-! ### Section 5: Part 4 — Degree invariance & non-contractibility -/

private lemma spherePairing_coboundary {m : Nat} {c : Cochain (m + 3) (m + 1)}
    (hc : IsCoboundary (sphereComplex (m + 1)) m c) :
    spherePairing m c = 0 := by
  rcases hc with ⟨u, hu⟩
  have hmem : ∀ k : Fin (m + 3), memTuple (sphereComplex (m + 1)) (face k (fun i => i)) = true := by
    intro k
    simp only [memTuple, sphereComplex, List.any_eq_true, Bool.not_eq_true',
      contains_eq_false_iff]
    refine ⟨k, mem_finList k, ?_⟩
    rw [mem_tupleToList]
    rintro ⟨j, hj⟩
    simp only [face] at hj
    have hval := congrArg Fin.val hj
    split_ifs at hval <;> dsimp at hval <;> omega
  have heq : spherePairing m c = coboundary (coboundary (u : Cochain (m + 3) m)) (fun i => i) := by
    simp only [spherePairing, coboundary]
    congr 1; funext k
    have hk : coboundary (u : Cochain (m + 3) m) (face k (fun i => i)) = c (face k (fun i => i)) :=
      hu (face k (fun i => i)) (hmem k)
    rw [← hk]; rfl
  exact heq.trans (coboundary_coboundary (u : Cochain (m + 3) m) (fun i => i))

private lemma spherePairing_omegaSphere (m : Nat) :
    spherePairing m (omegaSphere m) = altSign (m + 2) := by
  simp only [spherePairing]
  rw [finSum_single ⟨m + 2, by omega⟩]
  · have hperm : isTopFacetPerm (face ⟨m + 2, by omega⟩ (fun i : Fin (m + 3) => i)) = true := by
      rw [isTopFacetPerm_iff]
      refine ⟨fun j => by simp [face, j.isLt], fun j1 j2 h => ?_⟩
      simp only [face, j1.isLt, j2.isLt, ↓reduceDIte] at h
      exact Fin.ext (by simpa using congrArg Fin.val h)
    have hinv : inversionCount (face ⟨m + 2, by omega⟩ (fun i : Fin (m + 3) => i)) = 0 := by
      simp only [inversionCount, List.length_eq_zero_iff, List.flatMap_eq_nil_iff]
      intro a _ b _
      simp only [face, a.isLt, b.isLt, ↓reduceDIte]
      simp; intro h; exact le_of_lt h
    simp [omegaSphere, hperm, hinv, altSign]
  · intro k hk
    have hklt : k.val < m + 2 := by
      have : k.val ≠ m + 2 := fun h => hk (Fin.ext h)
      omega
    have hnot : isTopFacetPerm (face k (fun i : Fin (m + 3) => i)) = false := by
      by_contra h
      have htrue : isTopFacetPerm (face k (fun i : Fin (m + 3) => i)) = true := by
        cases h' : isTopFacetPerm (face k (fun i : Fin (m + 3) => i)) <;> simp_all
      rcases (isTopFacetPerm_iff _).mp htrue with ⟨hlt, _⟩
      have hlast := hlt ⟨m + 1, by omega⟩
      simp only [face] at hlast
      rw [dif_neg (by omega)] at hlast
      dsimp at hlast; omega
    simp [omegaSphere, hnot]

private lemma part4 (m : Nat) :
    (∀ f g : SimpMap (sphereComplex (m + 1)) (sphereComplex (m + 1)),
      SimpHomotopic f g →
      spherePairing m (pullback f (omegaSphere m)) =
      spherePairing m (pullback g (omegaSphere m))) ∧
    ¬ IsCoboundary (sphereComplex (m + 1)) m
        (pullback (idSimpMap (sphereComplex (m + 1))) (omegaSphere m)) ∧
    ¬ SimpNullhomotopic (idSimpMap (sphereComplex (m + 1))) := by
  have hinv : ∀ f g : SimpMap (sphereComplex (m + 1)) (sphereComplex (m + 1)),
      SimpHomotopic f g →
      spherePairing m (pullback f (omegaSphere m)) =
      spherePairing m (pullback g (omegaSphere m)) := by
    intro f g hfg
    have hcob := part2 (sphereComplex (m + 1)) (sphereComplex (m + 1)) f g m
      (omegaSphere m) hfg (isCocycle_omegaSphere m)
    have h0 := spherePairing_coboundary hcob
    have hsub : spherePairing m (fun v => pullback g (omegaSphere m) v - pullback f (omegaSphere m) v) =
        spherePairing m (pullback g (omegaSphere m)) - spherePairing m (pullback f (omegaSphere m)) := by
      simp only [spherePairing, mul_sub, finSum_sub]
    have h0' : spherePairing m (pullback g (omegaSphere m)) - spherePairing m (pullback f (omegaSphere m)) = 0 :=
      hsub.symm.trans h0
    linarith
  have hncob : ¬ IsCoboundary (sphereComplex (m + 1)) m
      (pullback (idSimpMap (sphereComplex (m + 1))) (omegaSphere m)) := by
    intro hcob
    have h0 := spherePairing_coboundary hcob
    have hid : pullback (idSimpMap (sphereComplex (m + 1))) (omegaSphere m) = omegaSphere m := rfl
    rw [hid, spherePairing_omegaSphere] at h0
    simp only [altSign] at h0
    split_ifs at h0 <;> omega
  have hnnull : ¬ SimpNullhomotopic (idSimpMap (sphereComplex (m + 1))) := fun h =>
    hncob ((part3 m).2 (sphereComplex (m + 1)) (idSimpMap (sphereComplex (m + 1))) h)
  exact ⟨hinv, hncob, hnnull⟩

/-! ### Section 6: Part 5 — Decidability -/

private lemma part5 :
    ∃ dec : (K : FinSimpComplex) → (m : Nat) → Cochain K.numVerts (m + 1) → Bool,
      (∀ K m c, dec K m c = true ↔ IsCoboundary K m c) ∧
      (∀ (K : FinSimpComplex) (m : Nat) (f : SimpMap K (sphereComplex (m + 1))),
        SimpNullhomotopic f →
        dec K m (pullback f (omegaSphere m)) = true) := by
  classical
  refine ⟨fun K m c => decide (IsCoboundary K m c), fun K m c => by simp, ?_⟩
  intro K m f hf
  rw [decide_eq_true_eq]
  exact (part3 m).2 K f hf

/-! ### Section 7: Part 6 — Non-constant nullhomotopic self-map of `∂Δ^{m+2}` -/

private lemma part6 (m : Nat) :
    ∃ f : SimpMap (sphereComplex (m + 1)) (sphereComplex (m + 1)),
      (∃ u v, f.toFun u ≠ f.toFun v) ∧
      SimpNullhomotopic f ∧
      IsCoboundary (sphereComplex (m + 1)) m (pullback f (omegaSphere m)) := by
  let v0 : Fin (m + 3) := ⟨0, by omega⟩
  let v1 : Fin (m + 3) := ⟨1, by omega⟩
  let v2 : Fin (m + 3) := ⟨2, by omega⟩
  let f : SimpMap (sphereComplex (m + 1)) (sphereComplex (m + 1)) := {
    toFun := fun i => if i.val = 0 then v0 else v1
    map_simplex := fun s _ => by
      simp only [sphereComplex, List.any_eq_true, Bool.not_eq_true',
        contains_eq_false_iff]
      refine ⟨v2, mem_finList v2, ?_⟩
      intro hmem
      rcases List.mem_map.mp hmem with ⟨x, _, hx⟩
      split_ifs at hx
      · have := congrArg Fin.val hx; simp [v0, v2] at this
      · have := congrArg Fin.val hx; simp [v1, v2] at this
  }
  have hnc : ∃ u v, f.toFun u ≠ f.toFun v :=
    ⟨v0, v1, fun h => by
      have := congrArg Fin.val h
      simp [f, v0, v1] at this⟩
  have hv0 : (sphereComplex (m + 1)).isSimplex [v0] = true := by
    simp only [sphereComplex, List.any_eq_true, Bool.not_eq_true',
      contains_eq_false_iff]
    refine ⟨v2, mem_finList v2, fun h => ?_⟩
    rcases List.mem_singleton.mp h with heq
    have := congrArg Fin.val heq; dsimp [v0, v2] at this; omega
  have hnull : SimpNullhomotopic f := by
    refine ⟨v0, hv0, SimpHomotopic.step fun s _ => ?_⟩
    simp only [sphereComplex, List.any_eq_true, Bool.not_eq_true',
      contains_eq_false_iff]
    refine ⟨v2, mem_finList v2, fun hmem => ?_⟩
    rcases List.mem_append.mp hmem with h1 | h2
    · rcases List.mem_map.mp h1 with ⟨x, _, hx⟩
      have hval : (if x.val = 0 then v0 else v1).val = v2.val := congrArg Fin.val hx
      by_cases hx0 : x.val = 0 <;> simp [hx0, v0, v1, v2] at hval
    · rcases List.mem_map.mp h2 with ⟨x, _, hx⟩
      have := congrArg Fin.val hx; dsimp [constSimpMap, v0, v2] at this; omega
  exact ⟨f, hnc, hnull, (part3 m).2 (sphereComplex (m + 1)) f hnull⟩

end OMA.S_mo_57838

theorem OMA.solution : type_of% @OMA.S_mo_57838.main :=
  ⟨fun _ _ f _ c => ⟨OMA.S_mo_57838.coboundary_coboundary c, OMA.S_mo_57838.pullback_coboundary f c⟩,
   OMA.S_mo_57838.part2,
   OMA.S_mo_57838.part3,
   OMA.S_mo_57838.part4,
   OMA.S_mo_57838.part5,
   OMA.S_mo_57838.part6⟩

