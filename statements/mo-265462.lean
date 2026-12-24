import Mathlib.Init

namespace OMA.S_mo_265462

/-!
# Regular Epimorphisms of Cocommutative Coalgebras (MathOverflow 265462)

We formalize finite-dimensional coalgebras over Q, their cocommutativity,
the cotensor product kernel pair D square_C D inside D otimes D,
the canonical coideal I_f = im(pi_1 - pi_2 : D square_C D -> D),
the categorical notion of regular epimorphism in Coalg_Q^{cocomm},
the left C-comodule section criterion, the duality criterion via
commutative algebra equalizers in D* otimes_{C*} D*, and an explicit
6-dimensional counterexample D_6 -> C_3 (dual to span(1, x, xy) subset
Q[x, y]/(x^2, y^3)) showing that surjective morphisms (epimorphisms)
of cocommutative coalgebras need not be regular epimorphisms.
-/

def sumFin : (n : Nat) → (Fin n → Rat) → Rat
  | 0, _ => 0
  | n + 1, f => sumFin n (fun i => f i.castSucc) + f ⟨n, Nat.lt_succ_self n⟩

structure FinCoalgData (n : Nat) where
  Δ : Fin n → Fin n → Fin n → Rat
  ε : Fin n → Rat

def IsCoalg {n : Nat} (C : FinCoalgData n) : Prop :=
  (∀ k i j l : Fin n,
    sumFin n (fun p => C.Δ k p l * C.Δ p i j) = sumFin n (fun p => C.Δ k i p * C.Δ p j l)) ∧
  (∀ k j : Fin n, sumFin n (fun i => C.ε i * C.Δ k i j) = if k = j then 1 else 0) ∧
  (∀ k i : Fin n, sumFin n (fun j => C.Δ k i j * C.ε j) = if k = i then 1 else 0)

def IsCocomm {n : Nat} (C : FinCoalgData n) : Prop :=
  ∀ k i j : Fin n, C.Δ k i j = C.Δ k j i

def IsCoalgHom {m n : Nat} (D : FinCoalgData m) (C : FinCoalgData n)
    (f : Fin n → Fin m → Rat) : Prop :=
  (∀ (k : Fin m) (a b : Fin n),
    sumFin n (fun c => C.Δ c a b * f c k) =
      sumFin m (fun i => sumFin m (fun j => D.Δ k i j * f a i * f b j))) ∧
  (∀ k : Fin m, sumFin n (fun c => C.ε c * f c k) = D.ε k)

def applyLin {m n : Nat} (M : Fin n → Fin m → Rat) (v : Fin m → Rat) : Fin n → Rat :=
  fun a => sumFin m (fun k => M a k * v k)

def compMat {l m n : Nat} (g : Fin n → Fin m → Rat) (f : Fin m → Fin l → Rat) :
    Fin n → Fin l → Rat :=
  fun a k => sumFin m (fun b => g a b * f b k)

def IsSurj {m n : Nat} (f : Fin n → Fin m → Rat) : Prop :=
  ∀ w : Fin n → Rat, ∃ v : Fin m → Rat, applyLin f v = w

def IsEpi {m n : Nat} (C : FinCoalgData n) (f : Fin n → Fin m → Rat) : Prop :=
  ∀ (p : Nat) (E : FinCoalgData p), IsCoalg E → IsCocomm E →
    ∀ (g₁ g₂ : Fin p → Fin n → Rat),
      IsCoalgHom C E g₁ → IsCoalgHom C E g₂ →
      compMat g₁ f = compMat g₂ f → g₁ = g₂

def InKer {m n : Nat} (f : Fin n → Fin m → Rat) (v : Fin m → Rat) : Prop :=
  applyLin f v = fun _ => 0

def InCotensor {m n : Nat} (D : FinCoalgData m)
    (f : Fin n → Fin m → Rat) (z : Fin m → Fin m → Rat) : Prop :=
  ∀ (i : Fin m) (a : Fin n) (j : Fin m),
    sumFin m (fun p => sumFin m (fun r => z p j * D.Δ p i r * f a r)) =
      sumFin m (fun q => sumFin m (fun s => z i q * D.Δ q s j * f a s))

def pi1 {m : Nat} (D : FinCoalgData m) (z : Fin m → Fin m → Rat) : Fin m → Rat :=
  fun i => sumFin m (fun j => z i j * D.ε j)

def pi2 {m : Nat} (D : FinCoalgData m) (z : Fin m → Fin m → Rat) : Fin m → Rat :=
  fun j => sumFin m (fun i => D.ε i * z i j)

def piDiff {m : Nat} (D : FinCoalgData m) (z : Fin m → Fin m → Rat) : Fin m → Rat :=
  fun i => pi1 D z i - pi2 D z i

def InCotensorDiff {m n : Nat} (D : FinCoalgData m)
    (f : Fin n → Fin m → Rat) (v : Fin m → Rat) : Prop :=
  ∃ z : Fin m → Fin m → Rat, InCotensor D f z ∧ piDiff D z = v

def pairMap {l m : Nat} (T : FinCoalgData l) (g h : Fin m → Fin l → Rat) (t : Fin l) :
    Fin m → Fin m → Rat :=
  fun i j => sumFin l (fun u => sumFin l (fun v => T.Δ t u v * g i u * h j v))

def IsRegEpi {m n : Nat} (D : FinCoalgData m) (C : FinCoalgData n)
    (f : Fin n → Fin m → Rat) : Prop :=
  (∀ z : Fin m → Fin m → Rat, InCotensor D f z →
      applyLin f (pi1 D z) = applyLin f (pi2 D z)) ∧
  ∀ (p : Nat) (E : FinCoalgData p), IsCoalg E → IsCocomm E →
    ∀ (g : Fin p → Fin m → Rat), IsCoalgHom D E g →
      (∀ z : Fin m → Fin m → Rat, InCotensor D f z →
        applyLin g (pi1 D z) = applyLin g (pi2 D z)) →
      ∃ h : Fin p → Fin n → Rat,
        IsCoalgHom C E h ∧ compMat h f = g ∧
        ∀ h' : Fin p → Fin n → Rat, IsCoalgHom C E h' → compMat h' f = g → h' = h

def IsComoduleSection {m n : Nat} (D : FinCoalgData m) (C : FinCoalgData n)
    (f : Fin n → Fin m → Rat) (s : Fin m → Fin n → Rat) : Prop :=
  compMat f s = (fun a b => if a = b then 1 else 0) ∧
  (∀ c : Fin n, sumFin m (fun k => D.ε k * s k c) = C.ε c) ∧
  (∀ (c a : Fin n) (j : Fin m),
    sumFin m (fun k => sumFin m (fun r => s k c * D.Δ k r j * f a r)) =
      sumFin n (fun b => C.Δ c a b * s j b))

def dualMul {m : Nat} (D : FinCoalgData m) (x y : Fin m → Rat) : Fin m → Rat :=
  fun k => sumFin m (fun i => sumFin m (fun j => D.Δ k i j * x i * y j))

def dualPull {m n : Nat} (f : Fin n → Fin m → Rat) (a : Fin n → Rat) : Fin m → Rat :=
  fun k => sumFin n (fun c => a c * f c k)

def InDualEq {m n : Nat} (D : FinCoalgData m)
    (f : Fin n → Fin m → Rat) (b : Fin m → Rat) : Prop :=
  ∃ (k : Nat) (a : Fin k → Fin n → Rat) (x y : Fin k → Fin m → Rat),
    ∀ i j : Fin m,
      b i * D.ε j - D.ε i * b j =
        sumFin k (fun t =>
          dualMul D (dualPull f (a t)) (x t) i * y t j -
          x t i * dualMul D (dualPull f (a t)) (y t) j)

def pairDot {m : Nat} (b v : Fin m → Rat) : Rat :=
  sumFin m (fun i => b i * v i)

/-! Concrete 6D / 3D / 4D counterexample coalgebras:
    exD = (Q[x, y]/(x^2, y^3))* with basis 0:1, 1:x, 2:y, 3:y^2, 4:xy, 5:xy^2
    exC = (span(1, x, xy))* with basis 0:1, 1:x, 2:xy
    exQ = (span(1, x, xy, xy^2))* with basis 0:1, 1:x, 2:xy, 3:xy^2 -/

def exD : FinCoalgData 6 where
  Δ k i j :=
    match k.val, i.val, j.val with
    | 0, 0, 0 => 1
    | 1, 0, 1 => 1 | 1, 1, 0 => 1
    | 2, 0, 2 => 1 | 2, 2, 0 => 1
    | 3, 0, 3 => 1 | 3, 2, 2 => 1 | 3, 3, 0 => 1
    | 4, 0, 4 => 1 | 4, 1, 2 => 1 | 4, 2, 1 => 1 | 4, 4, 0 => 1
    | 5, 0, 5 => 1 | 5, 1, 3 => 1 | 5, 2, 4 => 1 | 5, 3, 1 => 1 | 5, 4, 2 => 1 | 5, 5, 0 => 1
    | _, _, _ => 0
  ε k := if k.val = 0 then 1 else 0

def exC : FinCoalgData 3 where
  Δ k i j :=
    match k.val, i.val, j.val with
    | 0, 0, 0 => 1
    | 1, 0, 1 => 1 | 1, 1, 0 => 1
    | 2, 0, 2 => 1 | 2, 2, 0 => 1
    | _, _, _ => 0
  ε k := if k.val = 0 then 1 else 0

def exQ : FinCoalgData 4 where
  Δ k i j :=
    match k.val, i.val, j.val with
    | 0, 0, 0 => 1
    | 1, 0, 1 => 1 | 1, 1, 0 => 1
    | 2, 0, 2 => 1 | 2, 2, 0 => 1
    | 3, 0, 3 => 1 | 3, 3, 0 => 1
    | _, _, _ => 0
  ε k := if k.val = 0 then 1 else 0

def exF (a : Fin 3) (k : Fin 6) : Rat :=
  match a.val, k.val with
  | 0, 0 => 1
  | 1, 1 => 1
  | 2, 4 => 1
  | _, _ => 0

def exQMap (a : Fin 4) (k : Fin 6) : Rat :=
  match a.val, k.val with
  | 0, 0 => 1
  | 1, 1 => 1
  | 2, 4 => 1
  | 3, 5 => 1
  | _, _ => 0

def exBasis5 : Fin 6 → Rat := fun i => if i.val = 5 then 1 else 0

theorem main :
    -- Part 1a: Kernel pair property of the cotensor product D square_C D in Coalg_Q^{cocomm}
    (∀ (m n : Nat) (D : FinCoalgData m) (C : FinCoalgData n) (f : Fin n → Fin m → Rat),
      IsCoalg D → IsCoalg C → IsCocomm D → IsCocomm C → IsCoalgHom D C f →
      (∀ (l : Nat) (T : FinCoalgData l) (g h : Fin m → Fin l → Rat),
        IsCoalg T → IsCoalgHom T D g → IsCoalgHom T D h →
        compMat f g = compMat f h →
        ∀ t : Fin l,
          InCotensor D f (pairMap T g h t) ∧
          pi1 D (pairMap T g h t) = (fun i => g i t) ∧
          pi2 D (pairMap T g h t) = (fun j => h j t)) ∧
      (∀ v : Fin m → Rat, InCotensorDiff D f v → InKer f v)) ∧
    -- Part 1b: Exact characterization of regular epimorphisms in Coalg_Q^{cocomm}
    (∀ (m n : Nat) (D : FinCoalgData m) (C : FinCoalgData n) (f : Fin n → Fin m → Rat),
      IsCoalg D → IsCoalg C → IsCocomm D → IsCocomm C → IsCoalgHom D C f →
      (IsRegEpi D C f ↔ IsSurj f ∧ ∀ v : Fin m → Rat, InKer f v → InCotensorDiff D f v)) ∧
    -- Part 2: Left C-comodule-split surjections are regular epimorphisms
    (∀ (m n : Nat) (D : FinCoalgData m) (C : FinCoalgData n)
      (f : Fin n → Fin m → Rat) (s : Fin m → Fin n → Rat),
      IsCoalg D → IsCoalg C → IsCocomm D → IsCocomm C → IsCoalgHom D C f →
      IsComoduleSection D C f s → IsRegEpi D C f) ∧
    -- Part 3: Duality obstruction from commutative algebra equalizers in D* otimes_{C*} D*
    (∀ (m n : Nat) (D : FinCoalgData m) (C : FinCoalgData n)
      (f : Fin n → Fin m → Rat) (b : Fin m → Rat),
      IsCoalg D → IsCoalg C → IsCocomm D → IsCocomm C → IsCoalgHom D C f →
      InDualEq D f b →
      ∀ w : Fin m → Rat, InCotensorDiff D f w → pairDot b w = 0) ∧
    -- Part 4: Explicit 6D -> 3D counterexample: epimorphism of cocommutative coalgebras
    --         that is NOT a regular epimorphism, with 4D intermediate coequalizer exQ
    (IsCoalg exD ∧ IsCoalg exC ∧ IsCoalg exQ ∧
      IsCocomm exD ∧ IsCocomm exC ∧ IsCocomm exQ ∧
      IsCoalgHom exD exC exF ∧ IsCoalgHom exD exQ exQMap ∧
      IsSurj exF ∧ IsEpi exC exF ∧
      InKer exF exBasis5 ∧ ¬ InCotensorDiff exD exF exBasis5 ∧
      ¬ IsRegEpi exD exC exF ∧
      (∀ z : Fin 6 → Fin 6 → Rat, InCotensor exD exF z →
        applyLin exQMap (pi1 exD z) = applyLin exQMap (pi2 exD z)) ∧
      ¬ ∃ h : Fin 4 → Fin 3 → Rat, IsCoalgHom exC exQ h ∧ compMat h exF = exQMap) := by
  sorry

end OMA.S_mo_265462
