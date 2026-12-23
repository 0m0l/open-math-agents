import Mathlib.Logic.Basic

/-!
# Anderson-Putnam CW-Complex Construction in 1D and 2D (mo-409439)

We formalize the Anderson-Putnam (AP) CW-complex construction and its induced
cellular cochain complex and substitution pullback endomorphism for both
1-dimensional symbolic substitutions (uncollared and collared complexes) and
2-dimensional square-tile substitutions, together with concrete instantiations:
- 1D Thue-Morse (demonstrating why collaring recovers the eigenvalue `-1` class
  in `H^1` missed by the uncollared complex),
- 1D Fibonacci (unimodular substitution action on `H^1`),
- 2D Thue-Morse x Thue-Morse (`4` prototiles, torus-product structure with
  vanishing coboundaries and `4x` area scaling on `H^2`),
- 2D Bipartite 3-letter product (`9` prototiles, non-vanishing `d0` and `d1`,
  and an infinite-order `4x` area-scaling class in `H^2`).
-/

namespace OMA.S_mo_409439

/-! ### Part 1: List Helpers and 1D Substitution Systems -/

/-- First element of a non-empty list. -/
def listHead {α : Type} : (l : List α) → l ≠ [] → α
  | a :: _, _ => a

/-- Last element of a non-empty list. -/
def listLast {α : Type} : (l : List α) → l ≠ [] → α
  | [a], _ => a
  | _ :: b :: rest, _ => listLast (b :: rest) (List.cons_ne_nil b rest)

/-- Sum of a list of integers. -/
def sumList : List Int → Int
  | [] => 0
  | x :: xs => x + sumList xs

/-- Consecutive adjacent pairs occurring inside a list. -/
def adjPairs {α : Type} : List α → List (α × α)
  | [] => []
  | [_] => []
  | a :: b :: rest => (a, b) :: adjPairs (b :: rest)

/-- Consecutive 3-letter windows occurring inside a list. -/
def adjTriples {α : Type} : List α → List (α × α × α)
  | [] => []
  | [_] => []
  | [_, _] => []
  | a :: b :: c :: rest => (a, b, c) :: adjTriples (b :: c :: rest)

/-- Collared 3-letter tiles along a word `w` flanked by left letter `l` and right letter `r`. -/
def collaredTriples {α : Type} (l : α) (w : List α) (r : α) : List (α × α × α) :=
  adjTriples (l :: (w ++ [r]))

/-- A 1-dimensional substitution system on a finite alphabet `Fin k`, equipped with
its allowed 2-letter and 3-letter words closed under substitution. -/
structure Sub1D (k : Nat) where
  img : Fin k → List (Fin k)
  img_ne_nil : ∀ a : Fin k, img a ≠ []
  adj2 : Fin k → Fin k → Bool
  adj3 : Fin k → Fin k → Fin k → Bool
  adj3_left : ∀ a b c : Fin k, adj3 a b c = true → adj2 a b = true
  adj3_right : ∀ a b c : Fin k, adj3 a b c = true → adj2 b c = true
  img_adj2_int : ∀ (a : Fin k) (p : Fin k × Fin k), p ∈ adjPairs (img a) → adj2 p.1 p.2 = true
  img_adj2_bdry : ∀ a b : Fin k, adj2 a b = true →
    adj2 (listLast (img a) (img_ne_nil a)) (listHead (img b) (img_ne_nil b)) = true
  img_adj3 : ∀ (a b c : Fin k), adj3 a b c = true →
    ∀ t ∈ collaredTriples (listLast (img a) (img_ne_nil a)) (img b)
      (listHead (img c) (img_ne_nil c)),
    adj3 t.1 t.2.1 t.2.2 = true

/-! ### Part 2: 1D Uncollared and Collared Anderson-Putnam Cochain Complexes -/

/-- A 0-cochain on the uncollared 1D AP complex assigns integers to tile endpoints
`(a, false)` (left) and `(a, true)` (right), agreeing whenever `a` can precede `b`. -/
def IsC0Uncollared {k : Nat} (S : Sub1D k) (f : Fin k × Bool → Int) : Prop :=
  ∀ a b : Fin k, S.adj2 a b = true → f (a, true) = f (b, false)

/-- Cellular coboundary `d^0 : C^0(Gamma_0) -> C^1(Gamma_0)` on the uncollared AP 1-complex. -/
def d0Uncollared {k : Nat} (f : Fin k × Bool → Int) : Fin k → Int :=
  fun a => f (a, true) - f (a, false)

/-- Substitution pullback `gamma^0` on uncollared 0-cochains. -/
def gamma0Uncollared {k : Nat} (S : Sub1D k) (f : Fin k × Bool → Int) : Fin k × Bool → Int :=
  fun p =>
    match p.2 with
    | false => f (listHead (S.img p.1) (S.img_ne_nil p.1), false)
    | true => f (listLast (S.img p.1) (S.img_ne_nil p.1), true)

/-- Substitution pullback `gamma^1` on uncollared 1-cochains (transpose of substitution matrix). -/
def gamma1Uncollared {k : Nat} (S : Sub1D k) (g : Fin k → Int) : Fin k → Int :=
  fun a => sumList ((S.img a).map g)

/-- Cellular coboundary `d^0_c : C^0(Gamma_1) -> C^1(Gamma_1)` on the collared AP 1-complex,
where 0-cells are allowed 2-letter words `(a, b)` and 1-cells are collared tiles `(a, b, c)`. -/
def d0Collared {k : Nat} (f : Fin k → Fin k → Int) : Fin k → Fin k → Fin k → Int :=
  fun a b c => f b c - f a b

/-- Substitution pullback `gamma^0_c` on collared 0-cochains. -/
def gamma0Collared {k : Nat} (S : Sub1D k) (f : Fin k → Fin k → Int) : Fin k → Fin k → Int :=
  fun a b => f (listLast (S.img a) (S.img_ne_nil a)) (listHead (S.img b) (S.img_ne_nil b))

/-- Substitution pullback `gamma^1_c` on collared 1-cochains. -/
def gamma1Collared {k : Nat} (S : Sub1D k) (g : Fin k → Fin k → Fin k → Int) :
    Fin k → Fin k → Fin k → Int :=
  fun a b c =>
    sumList ((collaredTriples (listLast (S.img a) (S.img_ne_nil a)) (S.img b)
      (listHead (S.img c) (S.img_ne_nil c))).map (fun t => g t.1 t.2.1 t.2.2))

/-- Canonical forgetful map `pi^0 : C^0(Gamma_0) -> C^0(Gamma_1)` from uncollared to collared
0-cochains. -/
def forget0 {k : Nat} (f : Fin k × Bool → Int) : Fin k → Fin k → Int :=
  fun a _ => f (a, true)

/-- Canonical forgetful map `pi^1 : C^1(Gamma_0) -> C^1(Gamma_1)` from uncollared to collared
1-cochains. -/
def forget1 {k : Nat} (g : Fin k → Int) : Fin k → Fin k → Fin k → Int :=
  fun _ b _ => g b

/-! ### Part 3: 2D Square-Tile Substitutions and 2D Anderson-Putnam CW-Complex -/

/-- The four oriented boundary sides of a unit square prototile. -/
inductive Side : Type
  | S | N | W | E
  deriving DecidableEq

/-- The four corners of a unit square prototile. -/
inductive Corner : Type
  | SW | SE | NW | NE
  deriving DecidableEq

/-- A 2-dimensional `m x m` square-tile substitution system on `Fin p` prototiles,
with horizontal adjacency `adjH` (`t1` left of `t2`) and vertical adjacency `adjV`
(`t1` below `t2`). Grid coordinates `(i, j)` run left-to-right (`i`) and bottom-to-top (`j`). -/
structure Sub2D (p m : Nat) where
  hm : 0 < m
  grid : Fin p → Fin m → Fin m → Fin p
  adjH : Fin p → Fin p → Bool
  adjV : Fin p → Fin p → Bool
  grid_adjH_int : ∀ (t : Fin p) (i : Nat) (hi : i + 1 < m) (j : Fin m),
    adjH (grid t ⟨i, Nat.lt_of_succ_lt hi⟩ j) (grid t ⟨i + 1, hi⟩ j) = true
  grid_adjV_int : ∀ (t : Fin p) (i : Fin m) (j : Nat) (hj : j + 1 < m),
    adjV (grid t i ⟨j, Nat.lt_of_succ_lt hj⟩) (grid t i ⟨j + 1, hj⟩) = true
  grid_adjH_bdry : ∀ t1 t2 : Fin p, adjH t1 t2 = true →
    ∀ j : Fin m, adjH (grid t1 ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩ j) (grid t2 ⟨0, hm⟩ j) = true
  grid_adjV_bdry : ∀ t1 t2 : Fin p, adjV t1 t2 = true →
    ∀ i : Fin m, adjV (grid t1 i ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩) (grid t2 i ⟨0, hm⟩) = true

/-- A 0-cochain on the 2D AP complex assigns integers to tile corners, respecting
all horizontal and vertical corner identifications induced by edge gluings. -/
def IsC0_2D {p m : Nat} (T : Sub2D p m) (f : Fin p → Corner → Int) : Prop :=
  (∀ t1 t2 : Fin p, T.adjH t1 t2 = true → f t1 Corner.SE = f t2 Corner.SW ∧ f t1 Corner.NE = f t2 Corner.NW) ∧
  (∀ t1 t2 : Fin p, T.adjV t1 t2 = true → f t1 Corner.NW = f t2 Corner.SW ∧ f t1 Corner.NE = f t2 Corner.SE)

/-- A 1-cochain on the 2D AP complex assigns integers to oriented tile sides,
identifying `E(t1) ~ W(t2)` across horizontal dominoes and `N(t1) ~ S(t2)` across
vertical dominoes. -/
def IsC1_2D {p m : Nat} (T : Sub2D p m) (g : Fin p → Side → Int) : Prop :=
  (∀ t1 t2 : Fin p, T.adjH t1 t2 = true → g t1 Side.E = g t2 Side.W) ∧
  (∀ t1 t2 : Fin p, T.adjV t1 t2 = true → g t1 Side.N = g t2 Side.S)

/-- Cellular coboundary `d^0 : C^0(Gamma^(2)) -> C^1(Gamma^(2))`. -/
def d0_2D {p : Nat} (f : Fin p → Corner → Int) : Fin p → Side → Int :=
  fun t s =>
    match s with
    | Side.S => f t Corner.SE - f t Corner.SW
    | Side.N => f t Corner.NE - f t Corner.NW
    | Side.W => f t Corner.NW - f t Corner.SW
    | Side.E => f t Corner.NE - f t Corner.SE

/-- Cellular coboundary `d^1 : C^1(Gamma^(2)) -> C^2(Gamma^(2))`
(counterclockwise boundary sum `S + E - N - W`). -/
def d1_2D {p : Nat} (g : Fin p → Side → Int) : Fin p → Int :=
  fun t => g t Side.S + g t Side.E - g t Side.N - g t Side.W

/-- Substitution pullback `gamma^0` on 2D 0-cochains. -/
def gamma0_2D {p m : Nat} (T : Sub2D p m) (f : Fin p → Corner → Int) : Fin p → Corner → Int :=
  let i0 : Fin m := ⟨0, T.hm⟩
  let im : Fin m := ⟨m - 1, Nat.sub_lt T.hm Nat.zero_lt_one⟩
  fun t c =>
    match c with
    | Corner.SW => f (T.grid t i0 i0) Corner.SW
    | Corner.SE => f (T.grid t im i0) Corner.SE
    | Corner.NW => f (T.grid t i0 im) Corner.NW
    | Corner.NE => f (T.grid t im im) Corner.NE

/-- Substitution pullback `gamma^1` on 2D 1-cochains (summing along each subdivided boundary edge). -/
def gamma1_2D {p m : Nat} (T : Sub2D p m) (g : Fin p → Side → Int) : Fin p → Side → Int :=
  let i0 : Fin m := ⟨0, T.hm⟩
  let im : Fin m := ⟨m - 1, Nat.sub_lt T.hm Nat.zero_lt_one⟩
  fun t s =>
    match s with
    | Side.S => sumList ((List.finRange m).map (fun i => g (T.grid t i i0) Side.S))
    | Side.N => sumList ((List.finRange m).map (fun i => g (T.grid t i im) Side.N))
    | Side.W => sumList ((List.finRange m).map (fun j => g (T.grid t i0 j) Side.W))
    | Side.E => sumList ((List.finRange m).map (fun j => g (T.grid t im j) Side.E))

/-- Substitution pullback `gamma^2` on 2D 2-cochains (summing over all `m x m` subtiles). -/
def gamma2_2D {p m : Nat} (T : Sub2D p m) (h : Fin p → Int) : Fin p → Int :=
  fun t =>
    sumList ((List.finRange m).map (fun i =>
      sumList ((List.finRange m).map (fun j => h (T.grid t i j)))))

/-! ### Part 4: Concrete 1D and 2D Substitution Instantiations -/

/-- Thue-Morse substitution `0 -> 01`, `1 -> 10` with full 2-letter language and
cube-free 3-letter language (`000` and `111` forbidden). -/
def thueMorseSub : Sub1D 2 where
  img := fun a => if a.val = 0 then [⟨0, by decide⟩, ⟨1, by decide⟩] else [⟨1, by decide⟩, ⟨0, by decide⟩]
  img_ne_nil := by decide
  adj2 := fun _ _ => true
  adj3 := fun a b c => !(decide (a = b ∧ b = c))
  adj3_left := fun _ _ _ _ => rfl
  adj3_right := fun _ _ _ _ => rfl
  img_adj2_int := fun _ _ _ => rfl
  img_adj2_bdry := fun _ _ _ => rfl
  img_adj3 := by decide

/-- Fibonacci substitution `0 -> 01`, `1 -> 0` with `11` forbidden. -/
def fibonacciSub : Sub1D 2 where
  img := fun a => if a.val = 0 then [⟨0, by decide⟩, ⟨1, by decide⟩] else [⟨0, by decide⟩]
  img_ne_nil := by decide
  adj2 := fun a b => !(decide (a.val = 1 ∧ b.val = 1))
  adj3 := fun a b c => !(decide (a.val = 1 ∧ b.val = 1)) && !(decide (b.val = 1 ∧ c.val = 1))
  adj3_left := by decide
  adj3_right := by decide
  img_adj2_int := by decide
  img_adj2_bdry := by decide
  img_adj3 := by decide

/-- 2D Thue-Morse x Thue-Morse substitution (`4` prototiles indexed as `2 * x + y`,
`2 x 2` inflation). -/
def tm2D : Sub2D 4 2 where
  hm := by decide
  grid := fun t i j =>
    let x' : Nat := if i.val = 0 then t.val / 2 else 1 - t.val / 2
    let y' : Nat := if j.val = 0 then t.val % 2 else 1 - t.val % 2
    ⟨2 * x' + y', by
      have hx : x' < 2 := by dsimp only [x']; split <;> omega
      have hy : y' < 2 := by dsimp only [y']; split <;> omega
      omega⟩
  adjH := fun t1 t2 => decide (t1.val % 2 = t2.val % 2)
  adjV := fun t1 t2 => decide (t1.val / 2 = t2.val / 2)
  grid_adjH_int := by
    intro t i hi j
    have hi0 : i = 0 := by omega
    subst hi0
    have h0 : (⟨0, Nat.lt_of_succ_lt hi⟩ : Fin 2) = ⟨0, by decide⟩ := rfl
    have h1 : (⟨0 + 1, hi⟩ : Fin 2) = ⟨1, by decide⟩ := rfl
    rw [h0, h1]
    revert t j
    decide
  grid_adjV_int := by
    intro t i j hj
    have hj0 : j = 0 := by omega
    subst hj0
    have h0 : (⟨0, Nat.lt_of_succ_lt hj⟩ : Fin 2) = ⟨0, by decide⟩ := rfl
    have h1 : (⟨0 + 1, hj⟩ : Fin 2) = ⟨1, by decide⟩ := rfl
    rw [h0, h1]
    revert t i
    decide
  grid_adjH_bdry := by decide
  grid_adjV_bdry := by decide

/-- 1D bipartite 3-letter adjacency: `0` alternates with `{1, 2}`. -/
def bipAdj (x y : Nat) : Bool :=
  (decide (x = 0) && decide (y = 1 ∨ y = 2)) || (decide (x = 1 ∨ x = 2) && decide (y = 0))

/-- 1D bipartite 3-letter length-2 substitution: `0 -> 01`, `1 -> 02`, `2 -> 01`. -/
def bipLetter (x i : Nat) : Nat :=
  if i = 0 then 0 else if x = 1 then 2 else 1

/-- 2D product of the bipartite 3-letter substitution with itself (`9` prototiles
indexed as `3 * x + y`, `2 x 2` inflation), yielding a 2D Anderson-Putnam complex
with non-trivial coboundaries in both degrees (`d^0 != 0` and `d^1 != 0`). -/
def bip2D : Sub2D 9 2 where
  hm := by decide
  grid := fun t i j =>
    let x' : Nat := bipLetter (t.val / 3) i.val
    let y' : Nat := bipLetter (t.val % 3) j.val
    ⟨3 * x' + y', by
      have hx : x' < 3 := by dsimp only [x', bipLetter]; split <;> (first | omega | (split <;> omega))
      have hy : y' < 3 := by dsimp only [y', bipLetter]; split <;> (first | omega | (split <;> omega))
      omega⟩
  adjH := fun t1 t2 => bipAdj (t1.val / 3) (t2.val / 3) && decide (t1.val % 3 = t2.val % 3)
  adjV := fun t1 t2 => decide (t1.val / 3 = t2.val / 3) && bipAdj (t1.val % 3) (t2.val % 3)
  grid_adjH_int := by
    intro t i hi j
    have hi0 : i = 0 := by omega
    subst hi0
    have h0 : (⟨0, Nat.lt_of_succ_lt hi⟩ : Fin 2) = ⟨0, by decide⟩ := rfl
    have h1 : (⟨0 + 1, hi⟩ : Fin 2) = ⟨1, by decide⟩ := rfl
    rw [h0, h1]
    revert t j
    decide
  grid_adjV_int := by
    intro t i j hj
    have hj0 : j = 0 := by omega
    subst hj0
    have h0 : (⟨0, Nat.lt_of_succ_lt hj⟩ : Fin 2) = ⟨0, by decide⟩ := rfl
    have h1 : (⟨0 + 1, hj⟩ : Fin 2) = ⟨1, by decide⟩ := rfl
    rw [h0, h1]
    revert t i
    decide
  grid_adjH_bdry := by decide
  grid_adjV_bdry := by decide

/-! ### Main Theorem -/

/-- Complete first-principles characterization of 1D (uncollared and collared) and 2D
Anderson-Putnam CW-complexes, their cellular cochain complexes and substitution
pullback chain maps, and concrete 1D and 2D instantiations. -/
theorem main :
    -- Part 1: General 1D uncollared and collared AP complexes and forgetful map
    (∀ (k : Nat) (S : Sub1D k),
      (∀ f : Fin k × Bool → Int, IsC0Uncollared S f →
        IsC0Uncollared S (gamma0Uncollared S f) ∧
        d0Uncollared (gamma0Uncollared S f) = gamma1Uncollared S (d0Uncollared f)) ∧
      (∀ (f : Fin k → Fin k → Int) (a b c : Fin k), S.adj3 a b c = true →
        d0Collared (gamma0Collared S f) a b c = gamma1Collared S (d0Collared f) a b c) ∧
      (∀ (f : Fin k × Bool → Int), IsC0Uncollared S f →
        (∀ a b c : Fin k, S.adj3 a b c = true →
          d0Collared (forget0 f) a b c = forget1 (d0Uncollared f) a b c) ∧
        (∀ a b : Fin k, S.adj2 a b = true →
          gamma0Collared S (forget0 f) a b = forget0 (gamma0Uncollared S f) a b)) ∧
      (∀ (g : Fin k → Int) (a b c : Fin k), S.adj3 a b c = true →
        gamma1Collared S (forget1 g) a b c = forget1 (gamma1Uncollared S g) a b c)) ∧
    -- Part 2: Concrete 1D instantiations (Thue-Morse collaring necessity & Fibonacci unimodularity)
    ((∀ f : Fin 2 × Bool → Int, IsC0Uncollared thueMorseSub f → d0Uncollared f = fun _ => 0) ∧
     gamma1Uncollared thueMorseSub (fun _ => 1) = (fun _ => 2) ∧
     gamma1Uncollared thueMorseSub (fun i => if i.val = 0 then 1 else -1) = (fun _ => 0) ∧
     (∃ u v : Fin 2 → Fin 2 → Fin 2 → Int,
       (∀ a b c : Fin 2, thueMorseSub.adj3 a b c = true →
         gamma1Collared thueMorseSub u a b c = 2 * u a b c ∧
         gamma1Collared thueMorseSub v a b c = -(v a b c)) ∧
       (∀ (c1 c2 : Int) (f : Fin 2 → Fin 2 → Int),
         (∀ a b c : Fin 2, thueMorseSub.adj3 a b c = true →
           c1 * u a b c + c2 * v a b c = d0Collared f a b c) →
         c1 = 0 ∧ c2 = 0)) ∧
     (∀ f : Fin 2 × Bool → Int, IsC0Uncollared fibonacciSub f → d0Uncollared f = fun _ => 0) ∧
     (∃ inv : (Fin 2 → Int) → (Fin 2 → Int),
       (∀ g : Fin 2 → Int, inv (gamma1Uncollared fibonacciSub g) = g) ∧
       (∀ g : Fin 2 → Int, gamma1Uncollared fibonacciSub (inv g) = g))) ∧
    -- Part 3: General 2D AP CW-complex (cochain complex d^1 o d^0 = 0 & substitution chain map)
    (∀ (p m : Nat) (T : Sub2D p m),
      (∀ f : Fin p → Corner → Int, IsC0_2D T f → IsC1_2D T (d0_2D f)) ∧
      (∀ f : Fin p → Corner → Int, d1_2D (d0_2D f) = fun _ => 0) ∧
      (∀ f : Fin p → Corner → Int, IsC0_2D T f →
        IsC0_2D T (gamma0_2D T f) ∧
        d0_2D (gamma0_2D T f) = gamma1_2D T (d0_2D f)) ∧
      (∀ g : Fin p → Side → Int, IsC1_2D T g →
        IsC1_2D T (gamma1_2D T g) ∧
        d1_2D (gamma1_2D T g) = gamma2_2D T (d1_2D g))) ∧
    -- Part 4: Concrete 2D AP CW-complexes (tm2D torus-product vs bip2D non-trivial boundaries)
    ((∀ f : Fin 4 → Corner → Int, IsC0_2D tm2D f → d0_2D f = fun _ _ => 0) ∧
     (∀ g : Fin 4 → Side → Int, IsC1_2D tm2D g → d1_2D g = fun _ => 0) ∧
     gamma2_2D tm2D (fun _ => 1) = (fun _ => 4) ∧
     (∃ f : Fin 9 → Corner → Int, IsC0_2D bip2D f ∧ ∃ t : Fin 9, ∃ s : Side, d0_2D f t s ≠ 0) ∧
     (∃ g : Fin 9 → Side → Int, IsC1_2D bip2D g ∧ ∃ t : Fin 9, d1_2D g t ≠ 0) ∧
     gamma2_2D bip2D (fun _ => 1) = (fun _ => 4) ∧
     (∀ (c : Int), c ≠ 0 → ∀ g : Fin 9 → Side → Int, IsC1_2D bip2D g → d1_2D g ≠ fun _ => c)) := by
  sorry

end OMA.S_mo_409439
