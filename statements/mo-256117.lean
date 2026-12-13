import Mathlib.Logic.Equiv.Defs

namespace OMA.S_mo_256117

universe u

/-- A commutative unital ring, bundled explicitly to avoid heavy Mathlib imports. -/
structure CommRingData where
  Carrier : Type u
  zero : Carrier
  one : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  mul : Carrier → Carrier → Carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_neg : ∀ a, add a (neg a) = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)

/-- The ring of integers as a `CommRingData.{0}`. -/
def ZRing : CommRingData.{0} where
  Carrier := Int
  zero := 0
  one := 1
  add := Int.add
  neg := Int.neg
  mul := Int.mul
  add_assoc := Int.add_assoc
  add_comm := Int.add_comm
  zero_add := Int.zero_add
  add_neg := Int.add_right_neg
  mul_assoc := Int.mul_assoc
  mul_comm := Int.mul_comm
  one_mul := Int.one_mul
  left_distrib := Int.mul_add

/-- Sign `(-1)^k` in a commutative ring `R`. -/
def signR (R : CommRingData.{u}) (k : Int) : R.Carrier :=
  if k % 2 = 0 then R.one else R.neg R.one

/-- Basic ring identities used only to define quotient-lifted free module operations. -/
def ring_add_zero (R : CommRingData.{u}) (a : R.Carrier) : R.add a R.zero = a := by
  rw [R.add_comm, R.zero_add]

def ring_neg_add (R : CommRingData.{u}) (a : R.Carrier) : R.add (R.neg a) a = R.zero := by
  rw [R.add_comm, R.add_neg]

def ring_right_distrib (R : CommRingData.{u}) (a b c : R.Carrier) :
    R.mul (R.add a b) c = R.add (R.mul a c) (R.mul b c) := by
  rw [R.mul_comm, R.left_distrib, R.mul_comm c a, R.mul_comm c b]

def ring_mul_zero (R : CommRingData.{u}) (a : R.Carrier) : R.mul a R.zero = R.zero := by
  have h : R.mul a R.zero = R.add (R.mul a R.zero) (R.mul a R.zero) := by
    have := R.left_distrib a R.zero R.zero
    rw [R.zero_add] at this
    exact this
  have h2 : R.add (R.mul a R.zero) (R.neg (R.mul a R.zero)) =
      R.add (R.add (R.mul a R.zero) (R.mul a R.zero)) (R.neg (R.mul a R.zero)) := by
    rw [← h]
  rw [R.add_neg, R.add_assoc, R.add_neg, ring_add_zero] at h2
  exact h2.symm

def ring_zero_mul (R : CommRingData.{u}) (a : R.Carrier) : R.mul R.zero a = R.zero := by
  rw [R.mul_comm, ring_mul_zero]

/-- Sum of a list of ring elements. -/
def sumRing (R : CommRingData.{u}) : List R.Carrier → R.Carrier
  | [] => R.zero
  | r :: rest => R.add r (sumRing R rest)

/-- Coefficient of basis element `a` in a formal linear combination `l`. -/
def evalList {α : Type u} [DecidableEq α] (R : CommRingData.{u}) :
    List (α × R.Carrier) → α → R.Carrier
  | [], _ => R.zero
  | p :: rest, a => if p.1 = a then R.add p.2 (evalList R rest a) else evalList R rest a

/-- Equivalence relation on formal linear combinations: identical coefficients everywhere. -/
def evalEq {α : Type u} [DecidableEq α] (R : CommRingData.{u})
    (l₁ l₂ : List (α × R.Carrier)) : Prop :=
  ∀ a, evalList R l₁ a = evalList R l₂ a

/-- Free `R`-module on a basis type `α`, constructed constructively as a quotient of formal sums. -/
def FreeMod (R : CommRingData.{u}) (α : Type u) [DecidableEq α] : Type u :=
  Quot (evalEq (α := α) R)

namespace FreeMod

/-- Extract the coefficient of basis element `a`. -/
def coeff {α : Type u} [DecidableEq α] (R : CommRingData.{u}) (x : FreeMod R α) (a : α) :
    R.Carrier :=
  Quot.lift (fun l => evalList R l a) (fun _ _ h => h a) x

/-- Zero element of the free `R`-module. -/
def zero {α : Type u} [DecidableEq α] (R : CommRingData.{u}) : FreeMod R α :=
  Quot.mk _ []

/-- Single term `r • e_a`. -/
def single {α : Type u} [DecidableEq α] (R : CommRingData.{u}) (a : α) (r : R.Carrier) :
    FreeMod R α :=
  Quot.mk _ [(a, r)]

/-- Basis element `1 • e_a`. -/
def basis {α : Type u} [DecidableEq α] (R : CommRingData.{u}) (a : α) : FreeMod R α :=
  single R a R.one

def evalList_append {α : Type u} [DecidableEq α] (R : CommRingData.{u})
    (l₁ l₂ : List (α × R.Carrier)) (a : α) :
    evalList R (l₁ ++ l₂) a = R.add (evalList R l₁ a) (evalList R l₂ a) := by
  induction l₁ with
  | nil => simp [evalList, R.zero_add]
  | cons p rest ih =>
    simp only [List.cons_append, evalList]
    split
    · rw [ih, R.add_assoc]
    · exact ih

def evalList_map_mul {α : Type u} [DecidableEq α] (R : CommRingData.{u})
    (r : R.Carrier) (l : List (α × R.Carrier)) (a : α) :
    evalList R (l.map (fun p => (p.1, R.mul r p.2))) a = R.mul r (evalList R l a) := by
  induction l with
  | nil => simp [evalList, ring_mul_zero]
  | cons p rest ih =>
    simp only [List.map_cons, evalList]
    split
    · rw [ih, R.left_distrib]
    · exact ih

/-- Addition in the free `R`-module. -/
def add {α : Type u} [DecidableEq α] (R : CommRingData.{u}) (x y : FreeMod R α) : FreeMod R α :=
  Quot.liftOn₂ x y (fun l₁ l₂ => Quot.mk _ (l₁ ++ l₂))
    (fun l₁ l₂ l₂' h => Quot.sound (fun a => by
      rw [evalList_append, evalList_append, h a]))
    (fun l₁ l₁' l₂ h => Quot.sound (fun a => by
      rw [evalList_append, evalList_append, h a]))

/-- Scalar multiplication in the free `R`-module. -/
def smul {α : Type u} [DecidableEq α] (R : CommRingData.{u}) (r : R.Carrier)
    (x : FreeMod R α) : FreeMod R α :=
  Quot.lift (fun l => Quot.mk _ (l.map (fun p => (p.1, R.mul r p.2))))
    (fun l₁ l₂ h => Quot.sound (fun a => by
      rw [evalList_map_mul, evalList_map_mul, h a])) x

/-- Negation in the free `R`-module. -/
def neg {α : Type u} [DecidableEq α] (R : CommRingData.{u}) (x : FreeMod R α) : FreeMod R α :=
  smul R (R.neg R.one) x

/-- Sum of a list of elements in a free `R`-module. -/
def sumList {α : Type u} [DecidableEq α] (R : CommRingData.{u}) :
    List (FreeMod R α) → FreeMod R α
  | [] => zero R
  | x :: rest => add R x (sumList R rest)

/-- Deduplicate a list of keys constructively using `DecidableEq`. -/
def dedup {α : Type u} [DecidableEq α] : List α → List α
  | [] => []
  | a :: rest => if a ∈ rest then dedup rest else a :: dedup rest

def mem_dedup {α : Type u} [DecidableEq α] (l : List α) (a : α) :
    a ∈ dedup l ↔ a ∈ l := by
  induction l with
  | nil => simp [dedup]
  | cons x rest ih =>
    simp only [dedup]
    split
    · next hx =>
      rw [ih]
      constructor
      · intro h; exact List.mem_cons_of_mem x h
      · intro h
        cases h with
        | head => exact hx
        | tail _ h' => exact h'
    · simp [ih]

def nodup_dedup {α : Type u} [DecidableEq α] (l : List α) : (dedup l).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x rest ih =>
    simp only [dedup]
    split
    · exact ih
    · next hnx =>
      refine List.nodup_cons.mpr ⟨?_, ih⟩
      intro hm
      exact hnx ((mem_dedup rest x).mp hm)

def sumRing_zero_map {α : Type u} (R : CommRingData.{u}) (U : List α) (g : α → R.Carrier) :
    sumRing R (U.map (fun a => R.mul R.zero (g a))) = R.zero := by
  induction U with
  | nil => rfl
  | cons u rest ih =>
    simp only [List.map_cons, sumRing]
    rw [ring_zero_mul, R.zero_add, ih]

def sumRing_update {α : Type u} [DecidableEq α] (R : CommRingData.{u})
    (U : List α) (hU : U.Nodup) (a₀ : α) (ha₀ : a₀ ∈ U)
    (r : R.Carrier) (f g : α → R.Carrier) :
    sumRing R (U.map (fun a => R.mul (if a₀ = a then R.add r (f a) else f a) (g a))) =
    R.add (R.mul r (g a₀)) (sumRing R (U.map (fun a => R.mul (f a) (g a)))) := by
  induction U with
  | nil => cases ha₀
  | cons u rest ih =>
    have ⟨hnu, hrest⟩ := List.nodup_cons.mp hU
    simp only [List.map_cons, sumRing]
    by_cases heq : a₀ = u
    · subst heq
      simp only [ite_true]
      have htail : rest.map (fun a => R.mul (if a₀ = a then R.add r (f a) else f a) (g a)) =
          rest.map (fun a => R.mul (f a) (g a)) := by
        apply List.map_congr_left
        intro a ha
        have hne : a₀ ≠ a := fun h => hnu (h ▸ ha)
        simp [hne]
      rw [htail, ring_right_distrib, R.add_assoc]
    · simp only [heq, ite_false]
      have ha₀' : a₀ ∈ rest := by
        cases ha₀ with
        | head => exact absurd rfl heq
        | tail _ hm => exact hm
      rw [ih hrest ha₀', ← R.add_assoc, R.add_comm (R.mul (f u) (g u)) (R.mul r (g a₀)), R.add_assoc]

def sumRing_evalList {α : Type u} [DecidableEq α] (R : CommRingData.{u})
    (U : List α) (hU : U.Nodup) (l : List (α × R.Carrier))
    (hsub : ∀ p ∈ l, p.1 ∈ U) (g : α → R.Carrier) :
    sumRing R (l.map (fun p => R.mul p.2 (g p.1))) =
    sumRing R (U.map (fun a => R.mul (evalList R l a) (g a))) := by
  induction l with
  | nil =>
    simp only [List.map_nil, sumRing, evalList]
    exact (sumRing_zero_map R U g).symm
  | cons p rest ih =>
    simp only [List.map_cons, sumRing]
    have hp : p.1 ∈ U := hsub p (List.mem_cons_self ..)
    have hrest : ∀ q ∈ rest, q.1 ∈ U := fun q hq => hsub q (List.mem_cons_of_mem p hq)
    rw [ih hrest]
    symm
    exact sumRing_update R U hU p.1 hp p.2 (evalList R rest) g

def extendList {α β : Type u} [DecidableEq α] [DecidableEq β] (R : CommRingData.{u})
    (f : α → FreeMod R β) : List (α × R.Carrier) → FreeMod R β
  | [] => zero R
  | (a, r) :: rest => add R (smul R r (f a)) (extendList R f rest)

def coeff_add_def {α : Type u} [DecidableEq α] (R : CommRingData.{u})
    (x y : FreeMod R α) (a : α) :
    coeff R (add R x y) a = R.add (coeff R x a) (coeff R y a) := by
  exact Quot.inductionOn x (fun l₁ => Quot.inductionOn y (fun l₂ => evalList_append R l₁ l₂ a))

def coeff_smul_def {α : Type u} [DecidableEq α] (R : CommRingData.{u})
    (r : R.Carrier) (x : FreeMod R α) (a : α) :
    coeff R (smul R r x) a = R.mul r (coeff R x a) := by
  refine Quot.inductionOn x (fun l => ?_)
  exact evalList_map_mul R r l a

def coeff_extendList {α β : Type u} [DecidableEq α] [DecidableEq β] (R : CommRingData.{u})
    (f : α → FreeMod R β) (l : List (α × R.Carrier)) (b : β) :
    coeff R (extendList R f l) b = sumRing R (l.map (fun p => R.mul p.2 (coeff R (f p.1) b))) := by
  induction l with
  | nil => rfl
  | cons p rest ih =>
    simp only [extendList, List.map_cons, sumRing]
    rw [coeff_add_def, coeff_smul_def, ih]

def ext_def {α : Type u} [DecidableEq α] (R : CommRingData.{u}) {x y : FreeMod R α}
    (h : ∀ a, coeff R x a = coeff R y a) : x = y := by
  exact Quot.inductionOn x (fun l₁ => Quot.inductionOn y (fun l₂ h' => Quot.sound h')) h

/-- Unique `R`-linear extension of a basis map `f : α → FreeMod R β`. -/
def extend {α β : Type u} [DecidableEq α] [DecidableEq β] (R : CommRingData.{u})
    (f : α → FreeMod R β) (x : FreeMod R α) : FreeMod R β :=
  Quot.lift (extendList R f) (fun l₁ l₂ heq => by
    apply ext_def R
    intro b
    rw [coeff_extendList, coeff_extendList]
    let U := dedup (l₁.map Prod.fst ++ l₂.map Prod.fst)
    have hU : U.Nodup := nodup_dedup _
    have hsub1 : ∀ p ∈ l₁, p.1 ∈ U := fun p hp =>
      (mem_dedup _ _).mpr (List.mem_append_left _ (List.mem_map_of_mem hp))
    have hsub2 : ∀ p ∈ l₂, p.1 ∈ U := fun p hp =>
      (mem_dedup _ _).mpr (List.mem_append_right _ (List.mem_map_of_mem hp))
    rw [sumRing_evalList R U hU l₁ hsub1 (fun a => coeff R (f a) b), sumRing_evalList R U hU l₂ hsub2 (fun a => coeff R (f a) b)]
    congr 1
    apply List.map_congr_left
    intro a _
    rw [heq a]) x

end FreeMod

/-- Non-empty words over a basis `I`: the canonical basis of the reduced tensor coalgebra `Tbar^c(V)`. -/
abbrev Word (I : Type u) := { w : List I // w ≠ [] }

/-- Total degree of a list of basis elements. -/
def degList {I : Type u} (deg : I → Int) : List I → Int
  | [] => 0
  | x :: rest => deg x + degList deg rest

/-- Total degree of a non-empty word. -/
def degWord {I : Type u} (deg : I → Int) (w : Word I) : Int :=
  degList deg w.1

/-- Suspension grading `|s x| = |x| - 1` (cohomological shift `sA = A[1]`). -/
def sDeg {I : Type u} (deg : I → Int) : I → Int :=
  fun i => deg i - 1

/-- All non-empty 2-splits `(u, v)` with `u ++ v = l`. -/
def splits {I : Type u} : List I → List (Word I × Word I)
  | [] => []
  | [_] => []
  | x :: y :: rest =>
      (⟨[x], List.cons_ne_nil _ _⟩, ⟨y :: rest, List.cons_ne_nil _ _⟩) ::
      (splits (y :: rest)).map (fun p => (⟨x :: p.1.1, List.cons_ne_nil _ _⟩, p.2))

/-- The deconcatenation coproduct `Delta : Tbar^c(V) → Tbar^c(V) ⊗ Tbar^c(V)` on basis words. -/
def deconcat {I : Type u} [DecidableEq I] (R : CommRingData.{u}) (w : Word I) :
    FreeMod R (Word I × Word I) :=
  FreeMod.sumList R ((splits w.1).map (fun p => FreeMod.basis R p))

/-- Left-factor graded tensor map `f ⊗ id`. -/
def tensorLeft {α α' β : Type u} [DecidableEq α] [DecidableEq α'] [DecidableEq β]
    (R : CommRingData.{u}) (f : α → FreeMod R α') (p : α × β) :
    FreeMod R (α' × β) :=
  FreeMod.extend R (fun a' => FreeMod.basis R (a', p.2)) (f p.1)

/-- Right-factor graded tensor map `id ⊗_d g` with Koszul sign `(-1)^(d * degA a)`. -/
def tensorRight {α β β' : Type u} [DecidableEq α] [DecidableEq β] [DecidableEq β']
    (R : CommRingData.{u}) (degA : α → Int) (d : Int) (g : β → FreeMod R β') (p : α × β) :
    FreeMod R (α × β') :=
  FreeMod.smul R (signR R (d * degA p.1))
    (FreeMod.extend R (fun b' => FreeMod.basis R (p.1, b')) (g p.2))

/-- Coassociativity of the deconcatenation coproduct on `Tbar^c(V)`. -/
def IsCoassociative {I : Type u} [DecidableEq I] (R : CommRingData.{u}) : Prop :=
  ∀ w : Word I,
    FreeMod.extend R (fun p => FreeMod.extend R (fun q => FreeMod.basis R ((q.1, q.2), p.2))
      (deconcat R p.1)) (deconcat R w) =
    FreeMod.extend R (fun p => FreeMod.extend R (fun q => FreeMod.basis R ((p.1, q.1), q.2))
      (deconcat R p.2)) (deconcat R w)

/-- A degree-`d` graded `R`-linear endomorphism of `Tbar^c(V)`. -/
structure GradedEndo (R : CommRingData.{u}) (I : Type u) [DecidableEq I]
    (deg : I → Int) (d : Int) where
  fn : Word I → FreeMod R (Word I)
  isDeg : ∀ w u, FreeMod.coeff R (fn w) u ≠ R.zero → degWord deg u = degWord deg w + d

/-- Composition of two graded endomorphisms of `Tbar^c(V)`. -/
def compEndo {I : Type u} [DecidableEq I] (R : CommRingData.{u})
    (deg : I → Int) {d₁ d₂ : Int}
    (F : GradedEndo R I deg d₁) (G : GradedEndo R I deg d₂) :
    Word I → FreeMod R (Word I) :=
  fun w => FreeMod.extend R F.fn (G.fn w)

/-- The graded co-Leibniz coderivation condition `Delta ∘ D = (D ⊗ id + id ⊗_d D) ∘ Delta`. -/
def IsCoderivation {I : Type u} [DecidableEq I] (R : CommRingData.{u})
    (deg : I → Int) {d : Int} (D : GradedEndo R I deg d) : Prop :=
  ∀ w : Word I,
    FreeMod.extend R (deconcat R) (D.fn w) =
    FreeMod.extend R (fun p => FreeMod.add R
      (tensorLeft R D.fn p)
      (tensorRight R (degWord deg) d D.fn p)) (deconcat R w)

/-- The type of degree-`d` coderivations on the reduced tensor coalgebra `Tbar^c(V)`. -/
structure Coderiv (R : CommRingData.{u}) (I : Type u) [DecidableEq I]
    (deg : I → Int) (d : Int) where
  endo : GradedEndo R I deg d
  isCoder : IsCoderivation R deg endo

/-- A family of degree-`d` multilinear maps `(b_n : V^{⊗ n} → V)_{n ≥ 1}`. -/
structure MultilinearFamily (R : CommRingData.{u}) (I : Type u) [DecidableEq I]
    (deg : I → Int) (d : Int) where
  map : Word I → FreeMod R I
  isDeg : ∀ w y, FreeMod.coeff R (map w) y ≠ R.zero → deg y = degWord deg w + d

/-- All non-empty prefixes `(v, z)` with `v ++ z = l`. -/
def prefixesNonempty {I : Type u} : List I → List (Word I × List I)
  | [] => []
  | x :: rest =>
      (⟨[x], List.cons_ne_nil _ _⟩, rest) ::
      (prefixesNonempty rest).map (fun p => (⟨x :: p.1.1, List.cons_ne_nil _ _⟩, p.2))

/-- All 3-splits `(u, v, z)` with `u ++ v ++ z = l` and `v ≠ []`. -/
def triples {I : Type u} : List I → List (List I × Word I × List I)
  | [] => []
  | x :: rest =>
      (prefixesNonempty (x :: rest)).map (fun p => ([], p.1, p.2)) ++
      (triples rest).map (fun t => (x :: t.1, t.2.1, t.2.2))

/-- Helper proof that `u ++ [y] ++ z ≠ []`. -/
def middle_ne_nil {I : Type u} (u z : List I) (y : I) : u ++ [y] ++ z ≠ [] := by
  cases u with
  | nil => simp
  | cons _ _ => simp

/-- The décalage exponent `sum_{i=0}^{n-1} (n - 1 - i) * deg(x_i)` for a word. -/
def decalageExp {I : Type u} (deg : I → Int) : List I → Int
  | [] => 0
  | x :: rest => (rest.length : Int) * deg x + decalageExp deg rest

/-- A Stasheff `A_infinity`-algebra structure `(m_n)_{n ≥ 1}` on the graded free `R`-module `(I, deg)`:
    `m_n : A^{⊗ n} → A` has cohomological degree `2 - n` and satisfies the Stasheff `A_infinity`-relations. -/
structure AInfStruct (R : CommRingData.{u}) (I : Type u) [DecidableEq I] (deg : I → Int) where
  m : Word I → FreeMod R I
  isDeg : ∀ w y, FreeMod.coeff R (m w) y ≠ R.zero →
    deg y = degWord deg w + (2 - (w.1.length : Int))
  stasheff : ∀ w : Word I,
    FreeMod.sumList R ((triples w.1).map (fun tr =>
      let u := tr.1
      let v := tr.2.1
      let z := tr.2.2
      let r : Int := u.length
      let s : Int := v.1.length
      let t : Int := z.length
      let sgn := signR R (r + s * t + (2 - s) * degList deg u)
      FreeMod.smul R sgn
        (FreeMod.extend R (fun y => m ⟨u ++ [y] ++ z, middle_ne_nil u z y⟩) (m v)))) =
    FreeMod.zero R

/-- A degree-1 coderivation `D` on the reduced tensor coalgebra `Tbar^c(sA)` satisfying `D ∘ D = 0`. -/
structure SquareZeroCoderiv (R : CommRingData.{u}) (I : Type u) [DecidableEq I] (deg : I → Int) where
  coder : Coderiv R I (sDeg deg) 1
  sq_zero : ∀ w : Word I, compEndo R (sDeg deg) coder.endo coder.endo w = FreeMod.zero R

/--
Main theorem for MO 256117 (Formulation of A_infinity structures in terms of coalgebras):
1. Coassociativity of the reduced tensor coalgebra `(Tbar^c(V), Delta)`.
2. Universal property of degree-`d` coderivations on `Tbar^c(V)`: they correspond bijectively
   to families of degree-`d` multilinear maps `(b_n : V^{⊗ n} → V)_{n ≥ 1}` via projection to length 1.
3. Stasheff / Bar-construction equivalence: `A_infinity`-algebra structures `(m_n)_{n ≥ 1}` on a
   graded free module `A` correspond bijectively to degree-1 coderivations `D` on `Tbar^c(sA)`
   with `D ∘ D = 0`, matching `m_n` on length-1 outputs via the décalage sign `(-1)^{phi(w)}`.
4. Non-degeneracy witnesses over `Z`:
   (a) a non-trivial DGA (`m_1 ≠ 0`, `m_2 ≠ 0`, `m_{≥ 3} = 0`), and
   (b) a strict higher `A_infinity`-algebra (`m_3 ≠ 0`) whose square-zero coderivation acts
       non-trivially on length-4 tensors.
-/
theorem main :
    (∀ (R : CommRingData.{u}) (I : Type u) [DecidableEq I], IsCoassociative R (I := I)) ∧
    (∀ (R : CommRingData.{u}) (I : Type u) [DecidableEq I] (deg : I → Int) (d : Int),
      ∃ e : Coderiv R I deg d ≃ MultilinearFamily R I deg d,
        ∀ (D : Coderiv R I deg d) (w : Word I) (y : I),
          FreeMod.coeff R ((e D).map w) y =
            FreeMod.coeff R (D.endo.fn w) ⟨[y], List.cons_ne_nil _ _⟩) ∧
    (∀ (R : CommRingData.{u}) (I : Type u) [DecidableEq I] (deg : I → Int),
      ∃ e : AInfStruct R I deg ≃ SquareZeroCoderiv R I deg,
        ∀ (A : AInfStruct R I deg) (w : Word I) (y : I),
          FreeMod.coeff R ((e A).coder.endo.fn w) ⟨[y], List.cons_ne_nil _ _⟩ =
            R.mul (signR R (decalageExp deg w.1)) (FreeMod.coeff R (A.m w) y)) ∧
    (∃ (I : Type) (_ : DecidableEq I) (deg : I → Int) (A : AInfStruct ZRing I deg),
      (∃ x y, FreeMod.coeff ZRing (A.m ⟨[x], List.cons_ne_nil _ _⟩) y ≠ ZRing.zero) ∧
      (∃ x₁ x₂ y, FreeMod.coeff ZRing (A.m ⟨[x₁, x₂], List.cons_ne_nil _ _⟩) y ≠ ZRing.zero) ∧
      (∀ w, w.1.length ≥ 3 → A.m w = FreeMod.zero ZRing)) ∧
    (∃ (I : Type) (_ : DecidableEq I) (deg : I → Int)
        (A : AInfStruct ZRing I deg) (D : SquareZeroCoderiv ZRing I deg),
      (∃ x₁ x₂ x₃ y, FreeMod.coeff ZRing (A.m ⟨[x₁, x₂, x₃], List.cons_ne_nil _ _⟩) y ≠ ZRing.zero) ∧
      (∀ w y, FreeMod.coeff ZRing (D.coder.endo.fn w) ⟨[y], List.cons_ne_nil _ _⟩ =
        ZRing.mul (signR ZRing (decalageExp deg w.1)) (FreeMod.coeff ZRing (A.m w) y)) ∧
      (∃ w u, w.1.length = 4 ∧ u.1.length = 2 ∧ FreeMod.coeff ZRing (D.coder.endo.fn w) u ≠ ZRing.zero)) := by
  sorry

end OMA.S_mo_256117
