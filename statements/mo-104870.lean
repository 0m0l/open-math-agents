import Mathlib.Logic.Basic

namespace OMA.S_mo_104870

/-- Sum of a function `f : Fin n → Rat` over all indices `0, 1, ..., n - 1`. -/
def finSum : {n : Nat} → (Fin n → Rat) → Rat
  | 0, _ => 0
  | n + 1, f => finSum (fun i : Fin n => f i.castSucc) + f ⟨n, Nat.lt_succ_self n⟩

/-- Number of indices `i : Fin n` where `p i = true`. -/
def finCount : {n : Nat} → (Fin n → Bool) → Nat
  | 0, _ => 0
  | n + 1, p =>
      finCount (fun i : Fin n => p i.castSucc) +
      (if p ⟨n, Nat.lt_succ_self n⟩ then 1 else 0)

/-- A finite simple `d`-regular graph on `n` vertices `Fin n`. -/
structure RegGraph (n d : Nat) where
  adj : Fin n → Fin n → Bool
  symm : ∀ i j : Fin n, adj i j = adj j i
  loopless : ∀ i : Fin n, adj i i = false
  deg_eq : ∀ i : Fin n, finCount (fun j : Fin n => adj i j) = d

/-- Adjacency matrix-vector product `(A v)_i = ∑_{j ~ i} v_j`. -/
def adjMul {n d : Nat} (G : RegGraph n d) (v : Fin n → Rat) : Fin n → Rat :=
  fun i => finSum (fun j : Fin n => if G.adj i j then v j else 0)

/-- Standard Euclidean inner product `⟨u, v⟩ = ∑_i u_i v_i` on `ℚⁿ`. -/
def innerProd {n : Nat} (u v : Fin n → Rat) : Rat :=
  finSum (fun i : Fin n => u i * v i)

/-- Squared Euclidean norm `‖v‖₂² = ∑_i v_i²`. -/
def normSq {n : Nat} (v : Fin n → Rat) : Rat :=
  finSum (fun i : Fin n => v i * v i)

/-- Fourth-power coordinate sum `‖v‖₄⁴ = ∑_i v_i⁴` (numerator of the inverse
participation ratio `IPR(v) = ‖v‖₄⁴ / ‖v‖₂⁴`). -/
def fourthSum {n : Nat} (v : Fin n → Rat) : Rat :=
  finSum (fun i : Fin n => (v i * v i) * (v i * v i))

/-- `v` is an eigenvector of `G` with eigenvalue `lam` if `A v = lam • v`
and `v` is nonzero (`∃ i, v i ≠ 0`). -/
def IsEigenvector {n d : Nat} (G : RegGraph n d) (lam : Rat) (v : Fin n → Rat) : Prop :=
  (∃ i : Fin n, v i ≠ 0) ∧ ∀ i : Fin n, adjMul G v i = lam * v i

/-- The complete `d`-regular graph `K_{d+1}` on `d + 1` vertices. -/
def completeRegGraph (d : Nat) : RegGraph (d + 1) d where
  adj := fun i j => decide (i.val ≠ j.val)
  symm := fun i j => by
    if h : i.val = j.val then
      rw [h]
    else
      have h' : j.val ≠ i.val := fun hji => h hji.symm
      simp [h, h']
  loopless := fun i => by simp
  deg_eq := fun i => by
    have hcount_true : ∀ (r : Nat) (p : Fin r → Bool),
        (∀ j : Fin r, p j = true) → finCount p = r := by
      intro r
      induction r with
      | zero => intro _ _; rfl
      | succ r' ihr =>
        intro p hp
        dsimp only [finCount]
        have h1 := ihr (fun j => p j.castSucc) (fun j => hp j.castSucc)
        have h2 := hp ⟨r', Nat.lt_succ_self r'⟩
        simp [h1, h2]
    have hcnt : ∀ (m : Nat) (k : Fin m),
        finCount (fun j : Fin m => decide (k.val ≠ j.val)) + 1 = m := by
      intro m
      induction m with
      | zero => intro k; exact Fin.elim0 k
      | succ m' ih =>
        intro k
        dsimp only [finCount]
        if hk : k.val = m' then
          have hall : ∀ j : Fin m', decide (k.val ≠ j.castSucc.val) = true := by
            intro j
            have hne : k.val ≠ j.val := by have := j.isLt; omega
            exact decide_eq_true hne
          have h1 := hcount_true m' _ hall
          have hlast : (if decide (k.val ≠ m') = true then 1 else 0) = 0 :=
            if_neg (by simp [hk])
          rw [h1, hlast]
        else
          have hlt : k.val < m' := by have := k.isLt; omega
          let k' : Fin m' := ⟨k.val, hlt⟩
          have hfun : (fun j : Fin m' => decide (k.val ≠ j.castSucc.val)) =
              (fun j : Fin m' => decide (k'.val ≠ j.val)) := rfl
          have hlast : (if decide (k.val ≠ m') = true then 1 else 0) = 1 :=
            if_pos (decide_eq_true hk)
          have h1 := ih k'
          rw [hfun, hlast]
          omega
    have := hcnt (d + 1) i
    omega

/-- The 3-dimensional hypercube graph `Q₃` (a concrete `3`-regular graph on `8`
vertices whose adjacency relation connects vertices differing in one bit). -/
def cube3Graph : RegGraph 8 3 where
  adj := fun i j =>
    let x := i.val ^^^ j.val
    decide (x = 1 ∨ x = 2 ∨ x = 4)
  symm := fun i j => by
    have : i.val ^^^ j.val = j.val ^^^ i.val := Nat.xor_comm i.val j.val
    simp [this]
  loopless := fun i => by
    have : i.val ^^^ i.val = 0 := Nat.xor_self i.val
    simp [this]
  deg_eq := by decide

/-- Disjoint union `K_{d+1} ⊔ K_{d+1}` of two `(d+1)`-cliques (a concrete
`d`-regular graph on `2 * (d + 1)` vertices). -/
def twoCliqueGraph (d : Nat) : RegGraph ((d + 1) + (d + 1)) d where
  adj := fun i j =>
    decide (i.val ≠ j.val ∧
      ((i.val < d + 1 ∧ j.val < d + 1) ∨ (d + 1 ≤ i.val ∧ d + 1 ≤ j.val)))
  symm := fun i j => by
    if h : i.val = j.val then
      rw [h]
    else
      have h' : j.val ≠ i.val := fun hji => h hji.symm
      if hi : i.val < d + 1 then
        if hj : j.val < d + 1 then
          simp [h, h', hi, hj]
        else
          have hni : ¬ (d + 1 ≤ i.val) := by omega
          simp [h, h', hi, hj, hni]
      else
        if hj : j.val < d + 1 then
          have hnj : ¬ (d + 1 ≤ j.val) := by omega
          simp [h, h', hi, hj, hnj]
        else
          have hgi : d + 1 ≤ i.val := by omega
          have hgj : d + 1 ≤ j.val := by omega
          simp [h, h', hi, hj, hgi, hgj]
  loopless := fun i => by simp
  deg_eq := fun i => by
    have hsplit : ∀ (a b : Nat) (p : Fin (a + b) → Bool),
        finCount p =
        finCount (fun x : Fin a => p ⟨x.val, Nat.lt_of_lt_of_le x.isLt (Nat.le_add_right a b)⟩) +
        finCount (fun y : Fin b => p ⟨a + y.val, Nat.add_lt_add_left y.isLt a⟩) := by
      intro a b
      induction b with
      | zero =>
        intro p
        dsimp only [finCount]
        exact (Nat.add_zero _).symm
      | succ b' ih =>
        intro p
        dsimp only [finCount]
        have hstep := ih (fun z : Fin (a + b') => p z.castSucc)
        calc
          finCount (fun z : Fin (a + b') => p z.castSucc) +
              (if p ⟨a + b', Nat.lt_succ_self (a + b')⟩ then 1 else 0)
            = (finCount (fun x : Fin a => p ⟨x.val, Nat.lt_of_lt_of_le x.isLt (Nat.le_add_right a (b' + 1))⟩) +
               finCount (fun y : Fin b' => p ⟨a + y.val, Nat.add_lt_add_left (Nat.lt_succ_of_lt y.isLt) a⟩)) +
              (if p ⟨a + b', Nat.lt_succ_self (a + b')⟩ then 1 else 0) :=
                congrArg (· + _) hstep
          _ = _ := Nat.add_assoc _ _ _
    have hzero : ∀ (r : Nat) (p : Fin r → Bool), (∀ x : Fin r, p x = false) → finCount p = 0 := by
      intro r
      induction r with
      | zero => intro _ _; rfl
      | succ r' ih =>
        intro p hp
        dsimp only [finCount]
        have h1 := ih (fun x => p x.castSucc) (fun x => hp x.castSucc)
        have h2 := hp ⟨r', Nat.lt_succ_self r'⟩
        simp [h1, h2]
    rw [hsplit (d + 1) (d + 1)]
    if hi : i.val < d + 1 then
      have hR : finCount (fun y : Fin (d + 1) =>
          decide (i.val ≠ d + 1 + y.val ∧
            ((i.val < d + 1 ∧ d + 1 + y.val < d + 1) ∨
             (d + 1 ≤ i.val ∧ d + 1 ≤ d + 1 + y.val)))) = 0 := by
        apply hzero
        intro y
        have hnot : ¬ (d + 1 + y.val < d + 1) := by omega
        have hnoti : ¬ (d + 1 ≤ i.val) := by omega
        simp [hnot, hnoti]
      rw [hR, Nat.add_zero]
      let i0 : Fin (d + 1) := ⟨i.val, hi⟩
      have hL : (fun x : Fin (d + 1) =>
          decide (i.val ≠ x.val ∧
            ((i.val < d + 1 ∧ x.val < d + 1) ∨
             (d + 1 ≤ i.val ∧ d + 1 ≤ x.val)))) =
          (fun x : Fin (d + 1) => (completeRegGraph d).adj i0 x) := by
        funext x
        dsimp only [completeRegGraph, i0]
        have hx : x.val < d + 1 := x.isLt
        if hix : i.val = x.val then
          simp [hix]
        else
          simp [hix, hi, hx]
      rw [hL]
      exact (completeRegGraph d).deg_eq i0
    else
      have hge : d + 1 ≤ i.val := by omega
      have hL : finCount (fun x : Fin (d + 1) =>
          decide (i.val ≠ x.val ∧
            ((i.val < d + 1 ∧ x.val < d + 1) ∨
             (d + 1 ≤ i.val ∧ d + 1 ≤ x.val)))) = 0 := by
        apply hzero
        intro x
        have hnotx : ¬ (d + 1 ≤ x.val) := by have := x.isLt; omega
        simp [hi, hnotx]
      rw [hL, Nat.zero_add]
      let i1 : Fin (d + 1) := ⟨i.val - (d + 1), by have := i.isLt; omega⟩
      have hR : (fun y : Fin (d + 1) =>
          decide (i.val ≠ d + 1 + y.val ∧
            ((i.val < d + 1 ∧ d + 1 + y.val < d + 1) ∨
             (d + 1 ≤ i.val ∧ d + 1 ≤ d + 1 + y.val)))) =
          (fun y : Fin (d + 1) => (completeRegGraph d).adj i1 y) := by
        funext y
        dsimp only [completeRegGraph, i1]
        have hy : d + 1 ≤ d + 1 + y.val := by omega
        if hiy : i.val - (d + 1) = y.val then
          have hval : i.val = d + 1 + y.val := by omega
          simp [hval]
        else
          have hval : i.val ≠ d + 1 + y.val := by omega
          simp [hiy, hval, hge, hy]
      rw [hR]
      exact (completeRegGraph d).deg_eq i1

/-- Main theorem for `mo-104870` (Distribution of coordinates of eigenvectors
of large `d`-regular graphs):

1. **General spectral & coordinate-distribution laws for any `d`-regular graph
   `G : RegGraph n d`**:
   - Self-adjointness: `innerProd (adjMul G u) v = innerProd u (adjMul G v)`.
   - Constant eigenvector: `adjMul G (fun _ => 1) i = (d : Rat)`.
   - Spectral radius bound: every eigenvector `(lam, v)` satisfies
     `lam * lam ≤ (d : Rat) * (d : Rat)`.
   - Zero-mean coordinate law: every non-trivial eigenvector (`lam ≠ d`) has
     exact coordinate mean zero (`finSum v = 0`).
2. **Universal coordinate localization & delocalization bounds for zero-mean
   vectors (`finSum v = 0`) on `n` vertices**:
   - Delocalization floor: if `n ≥ 1`, there exists `i : Fin n` with
     `(n : Rat) * (v i * v i) ≥ normSq v`.
   - Sharp `ℓ∞` localization ceiling: for every `i : Fin n` (when `n ≥ 1`),
     `(n : Rat) * (v i * v i) ≤ ((n - 1 : Nat) : Rat) * normSq v`.
   - Inverse Participation Ratio (fourth-moment flatness) lower bound:
     `(n : Rat) * fourthSum v ≥ normSq v * normSq v`.
3. **Sharpness on concrete `d`-regular graph families (`d ≥ 3`)**:
   - On `completeRegGraph d` (`K_{d+1}`, `n = d + 1`): every nonzero zero-mean
     vector is an eigenvector with eigenvalue `-1`; in particular on `K₄`
     (`d = 3`), there exist BOTH a maximally delocalized flat `±1` eigenvector
     attaining `4 * fourthSum v = normSq v * normSq v` AND a maximally
     localized spiky eigenvector attaining `4 * (v 0 * v 0) = 3 * normSq v`.
   - On the `3`-regular hypercube `cube3Graph` (`Q₃`, `n = 8`, `d = 3`): there
     exists a balanced `±1` second eigenvector with eigenvalue `λ₂ = 1`
     attaining exact IPR flatness `8 * fourthSum v = normSq v * normSq v`.
   - On `twoCliqueGraph d` (`K_{d+1} ⊔ K_{d+1}`, `n = 2(d + 1)`, for every
     `d ≥ 3`): there exists BOTH a flat `±1` second eigenvector with eigenvalue
     `λ₂ = d` attaining `((d+1)+(d+1) : Rat) * fourthSum v = normSq v * normSq v`,
     AND a `2`-vertex localized eigenvector with eigenvalue `-1` supported on
     only `2` of the `2(d + 1)` vertices (`normSq v = 2` and `fourthSum v = 2`,
     so `2 * fourthSum v = normSq v * normSq v`). -/
theorem main :
    (∀ (n d : Nat) (G : RegGraph n d),
      (∀ u v : Fin n → Rat, innerProd (adjMul G u) v = innerProd u (adjMul G v)) ∧
      (∀ i : Fin n, adjMul G (fun _ => 1) i = (d : Rat)) ∧
      (∀ (lam : Rat) (v : Fin n → Rat),
        IsEigenvector G lam v → lam * lam ≤ (d : Rat) * (d : Rat)) ∧
      (∀ (lam : Rat) (v : Fin n → Rat),
        IsEigenvector G lam v → lam ≠ (d : Rat) → finSum v = 0)) ∧
    (∀ (n : Nat) (v : Fin n → Rat),
      finSum v = 0 →
      (1 ≤ n → ∃ i : Fin n, normSq v ≤ (n : Rat) * (v i * v i)) ∧
      (1 ≤ n → ∀ i : Fin n, (n : Rat) * (v i * v i) ≤ ((n - 1 : Nat) : Rat) * normSq v) ∧
      normSq v * normSq v ≤ (n : Rat) * fourthSum v) ∧
    ((∀ (d : Nat) (v : Fin (d + 1) → Rat),
        (∃ i : Fin (d + 1), v i ≠ 0) → finSum v = 0 →
        IsEigenvector (completeRegGraph d) (-1) v) ∧
      (∃ v : Fin 4 → Rat,
        IsEigenvector (completeRegGraph 3) (-1) v ∧
        (4 : Rat) * fourthSum v = normSq v * normSq v) ∧
      (∃ v : Fin 4 → Rat,
        IsEigenvector (completeRegGraph 3) (-1) v ∧
        (4 : Rat) * (v ⟨0, by decide⟩ * v ⟨0, by decide⟩) = (3 : Rat) * normSq v) ∧
      (∃ v : Fin 8 → Rat,
        IsEigenvector cube3Graph 1 v ∧
        finSum v = 0 ∧
        (8 : Rat) * fourthSum v = normSq v * normSq v) ∧
      (∀ d : Nat, 3 ≤ d →
        (∃ v : Fin ((d + 1) + (d + 1)) → Rat,
          IsEigenvector (twoCliqueGraph d) (d : Rat) v ∧
          finSum v = 0 ∧
          ((((d + 1) + (d + 1) : Nat) : Rat)) * fourthSum v = normSq v * normSq v) ∧
        (∃ v : Fin ((d + 1) + (d + 1)) → Rat,
          IsEigenvector (twoCliqueGraph d) (-1) v ∧
          normSq v = 2 ∧
          fourthSum v = 2))) := by
  sorry

end OMA.S_mo_104870
