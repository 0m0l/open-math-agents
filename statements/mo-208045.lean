import Mathlib.Algebra.Group.Defs

/-!
# MathOverflow 208045: Nilpotency of BG^+

When does the fundamental group `π₁(BG^+) ≅ G / P(G)` of Quillen's plus-construction
act nilpotently on the higher homotopy groups of `BG^+` (equivalently, by the
Dror–Bousfield–Kan theorem, on the integral homology `H_n(P(G); ℤ)` of the universal
cover `BP^+` of `BG^+`), and how does Quillen's plus-construction affect nilpotency?

We construct from first principles (using only `Mathlib.Algebra.Group.Defs`):
1. Subgroups, normal subgroups, commutator subgroups, lower central series,
   nilpotent groups, perfect subgroups, the perfect radical `P(G)`, and the quotient
   group `π₁(BG^+) = G / P(G)`.
2. Nilpotent group actions on abelian groups via both the lower central series of a
   `Q`-module (`modLCS`) and finite central `Q`-filtrations (`HasCentralFiltration`).
3. Integral group homology `H_n(H; ℤ)` via the inhomogeneous bar chain complex
   `BarChain H n = ℤ[H^n]` and the conjugation action of `G` on `H_n(P(G); ℤ)`.
4. `IsNilpotentBGPlus G`: `π₁(BG^+) = G / P(G)` is nilpotent and acts nilpotently on
   `H_n(P(G); ℤ)` for every `n : Nat`.

The main theorem establishes:
- Part 1: `P(G)` is the largest perfect subgroup of `G`, and `π₁(BG^+) = G / P(G)` is
  hypoabelian (its perfect radical is trivial).
- Part 2: `P(G)` acts trivially on `H_n(P(G); ℤ)` for all `n` (so the conjugation
  action descends canonically to `π₁(BG^+)`), and `H₁(P(G); ℤ) = 0`.
- Part 3: Equivalence of the lower-central-series and central-filtration definitions of
  nilpotent group actions.
- Part 4: Effect of the plus-construction on nilpotent groups (trivial `P(G)`, preserved
  nilpotency) and perfect groups (trivial `π₁(BG^+)`, always nilpotent).
- Part 5: Central-product / inner-conjugation sufficient condition (Berrick / Dror): if
  `G / P(G)` is nilpotent and every element of `G` acts on `P(G)` as an inner
  automorphism, then `G / P(G)` acts trivially on `H_n(P(G); ℤ)` for all `n` and
  `BG^+` is nilpotent.
- Part 6: Berrick's rigidity lemma: a perfect group acts nilpotently on an abelian
  group if and only if it acts trivially.
- Part 7: Sharpness counterexample: there exists a group `G` (realized by the wreath
  product `(PSL₂(𝔽₅))³ ⋊ ℤ/3ℤ`) whose `π₁(BG^+)` is abelian (cyclic of order 3, hence
  nilpotent of class 1) yet `π₁(BG^+)` fails to act nilpotently on `H₂(P(G); ℤ)`, so
  `BG^+` is not nilpotent.
-/

namespace OMA.S_mo_208045

/-! ### 1. Subgroups, commutators, nilpotency, and the perfect radical -/

structure Subgroup' (G : Type) [Group G] where
  mem : G → Prop
  one_mem : mem 1
  mul_mem : ∀ {a b : G}, mem a → mem b → mem (a * b)
  inv_mem : ∀ {a : G}, mem a → mem a⁻¹

def topSubgroup (G : Type) [Group G] : Subgroup' G where
  mem _ := True
  one_mem := trivial
  mul_mem _ _ := trivial
  inv_mem _ := trivial

inductive GenClosure {G : Type} [Group G] (S : G → Prop) : G → Prop where
  | of : ∀ {x : G}, S x → GenClosure S x
  | one : GenClosure S 1
  | mul : ∀ {x y : G}, GenClosure S x → GenClosure S y → GenClosure S (x * y)
  | inv : ∀ {x : G}, GenClosure S x → GenClosure S x⁻¹

def genSubgroup {G : Type} [Group G] (S : G → Prop) : Subgroup' G where
  mem := GenClosure S
  one_mem := GenClosure.one
  mul_mem hx hy := GenClosure.mul hx hy
  inv_mem hx := GenClosure.inv hx

def commSubgroup {G : Type} [Group G] (A B : Subgroup' G) : Subgroup' G :=
  genSubgroup (fun x => ∃ a b : G, A.mem a ∧ B.mem b ∧ x = a * b * a⁻¹ * b⁻¹)

def derivedSubgroup {G : Type} [Group G] (H : Subgroup' G) : Subgroup' G :=
  commSubgroup H H

def IsPerfect {G : Type} [Group G] (H : Subgroup' G) : Prop :=
  ∀ h : G, H.mem h → (derivedSubgroup H).mem h

def lowerCentralSeries (G : Type) [Group G] : Nat → Subgroup' G
  | 0 => topSubgroup G
  | n + 1 => commSubgroup (topSubgroup G) (lowerCentralSeries G n)

def IsNilpotentGroup (G : Type) [Group G] : Prop :=
  ∃ c : Nat, ∀ g : G, (lowerCentralSeries G c).mem g → g = 1

def perfectRadical (G : Type) [Group G] : Subgroup' G :=
  genSubgroup (fun x => ∃ H : Subgroup' G, IsPerfect H ∧ H.mem x)

def SubgroupCarrier {G : Type} [Group G] (H : Subgroup' G) : Type :=
  { x : G // H.mem x }

instance subgroupCarrierGroup {G : Type} [Group G] (H : Subgroup' G) :
    Group (SubgroupCarrier H) where
  mul a b := ⟨a.val * b.val, H.mul_mem a.property b.property⟩
  one := ⟨1, H.one_mem⟩
  inv a := ⟨a.val⁻¹, H.inv_mem a.property⟩
  mul_assoc a b c := Subtype.ext (mul_assoc a.val b.val c.val)
  one_mul a := Subtype.ext (one_mul a.val)
  mul_one a := Subtype.ext (mul_one a.val)
  inv_mul_cancel a := Subtype.ext (inv_mul_cancel a.val)

/-! ### 2. Quotient group `π₁(BG^+) = G / P(G)` -/

def cosetSetoid {G : Type} [Group G] (H : Subgroup' G) : Setoid G where
  r a b := H.mem (a⁻¹ * b)
  iseqv :=
    { refl := fun a => by rw [inv_mul_cancel]; exact H.one_mem
      symm := fun {a b} h => by
        have h1 := H.inv_mem h
        rw [mul_inv_rev, inv_inv] at h1
        exact h1
      trans := fun {a b c} h1 h2 => by
        have h3 := H.mul_mem h1 h2
        have heq : (a⁻¹ * b) * (b⁻¹ * c) = a⁻¹ * c := by
          rw [mul_assoc, ← mul_assoc b b⁻¹ c, mul_inv_cancel, one_mul]
        rw [heq] at h3
        exact h3 }

def QuillenPi1 (G : Type) [Group G] : Type :=
  Quotient (cosetSetoid (perfectRadical G))

def conjOnPerfectRadical {G : Type} [Group G] (g : G) :
    SubgroupCarrier (perfectRadical G) → SubgroupCarrier (perfectRadical G) :=
  fun x => ⟨g * x.val * g⁻¹, by
    have genConj : ∀ {S T : G → Prop},
        (∀ y, S y → T (g * y * g⁻¹)) → ∀ {y : G}, GenClosure S y → GenClosure T (g * y * g⁻¹) := by
      intro S T hST y hy
      induction hy with
      | of h => exact GenClosure.of (hST _ h)
      | one => rw [mul_one, mul_inv_cancel]; exact GenClosure.one
      | @mul u v _ _ ihx ihy =>
        have hmul : g * (u * v) * g⁻¹ = (g * u * g⁻¹) * (g * v * g⁻¹) := by
          simp only [mul_assoc, inv_mul_cancel_left]
        rw [hmul]
        exact GenClosure.mul ihx ihy
      | @inv u _ ihx =>
        have hinv : g * u⁻¹ * g⁻¹ = (g * u * g⁻¹)⁻¹ := by
          rw [mul_inv_rev, mul_inv_rev, inv_inv, mul_assoc]
        rw [hinv]
        exact GenClosure.inv ihx
    exact genConj (by
      intro y hy
      rcases hy with ⟨H, hH, hyH⟩
      let conjH : Subgroup' G :=
        { mem := fun z => H.mem (g⁻¹ * z * g)
          one_mem := by rw [mul_one, inv_mul_cancel]; exact H.one_mem
          mul_mem := fun {a b} ha hb => by
            have hmul : g⁻¹ * (a * b) * g = (g⁻¹ * a * g) * (g⁻¹ * b * g) := by
              simp only [mul_assoc, mul_inv_cancel_left]
            rw [hmul]; exact H.mul_mem ha hb
          inv_mem := fun {a} ha => by
            have hinv : g⁻¹ * a⁻¹ * g = (g⁻¹ * a * g)⁻¹ := by
              rw [mul_inv_rev, mul_inv_rev, inv_inv, mul_assoc]
            rw [hinv]; exact H.inv_mem ha }
      refine ⟨conjH, ?_, ?_⟩
      · intro z hz
        have h1 : (derivedSubgroup H).mem (g⁻¹ * z * g) := hH _ hz
        have h2 := genConj (T := fun w =>
          ∃ a b : G, conjH.mem a ∧ conjH.mem b ∧ w = a * b * a⁻¹ * b⁻¹) (by
          intro w hw
          rcases hw with ⟨a, b, ha, hb, rfl⟩
          refine ⟨g * a * g⁻¹, g * b * g⁻¹, ?_, ?_, ?_⟩
          · show H.mem (g⁻¹ * (g * a * g⁻¹) * g)
            simp only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one]; exact ha
          · show H.mem (g⁻¹ * (g * b * g⁻¹) * g)
            simp only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one]; exact hb
          · simp only [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left]) h1
        have heq : g * (g⁻¹ * z * g) * g⁻¹ = z := by
          simp only [mul_assoc, mul_inv_cancel_left, mul_inv_cancel, mul_one]
        rw [heq] at h2
        exact h2
      · show H.mem (g⁻¹ * (g * y * g⁻¹) * g)
        simp only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one]
        exact hyH) x.property⟩

instance quillenPi1Group (G : Type) [Group G] : Group (QuillenPi1 G) where
  mul := Quotient.lift₂ (fun a b => Quotient.mk (cosetSetoid (perfectRadical G)) (a * b)) (by
    intro a₁ b₁ a₂ b₂ ha hb
    apply Quotient.sound
    have h1 : (perfectRadical G).mem (b₁⁻¹ * (a₁⁻¹ * a₂) * b₁) := by
      have h : (perfectRadical G).mem (b₁⁻¹ * (a₁⁻¹ * a₂) * (b₁⁻¹)⁻¹) :=
        (conjOnPerfectRadical b₁⁻¹ ⟨a₁⁻¹ * a₂, ha⟩).property
      rw [inv_inv] at h
      exact h
    have h2 := (perfectRadical G).mul_mem h1 hb
    have heq : (b₁⁻¹ * (a₁⁻¹ * a₂) * b₁) * (b₁⁻¹ * b₂) = (a₁ * b₁)⁻¹ * (a₂ * b₂) := by
      simp only [mul_inv_rev, mul_assoc, mul_inv_cancel_left]
    rw [heq] at h2
    exact h2)
  one := Quotient.mk (cosetSetoid (perfectRadical G)) 1
  inv := Quotient.lift (fun a => Quotient.mk (cosetSetoid (perfectRadical G)) a⁻¹) (by
    intro a b h
    apply Quotient.sound
    have h1 : (perfectRadical G).mem (a * (a⁻¹ * b) * a⁻¹)⁻¹ :=
      (perfectRadical G).inv_mem (conjOnPerfectRadical a ⟨a⁻¹ * b, h⟩).property
    have heq : (a * (a⁻¹ * b) * a⁻¹)⁻¹ = (a⁻¹)⁻¹ * b⁻¹ := by
      simp only [mul_inv_rev, inv_inv, mul_inv_cancel_left]
    rw [heq] at h1
    exact h1)
  mul_assoc a b c := by
    refine Quotient.inductionOn₃ a b c ?_
    intro x y z
    exact Quotient.sound (by
      show (perfectRadical G).mem ((x * y * z)⁻¹ * (x * (y * z)))
      rw [mul_assoc, inv_mul_cancel]; exact (perfectRadical G).one_mem)
  one_mul a := by
    refine Quotient.inductionOn a ?_
    intro x
    exact Quotient.sound (by
      show (perfectRadical G).mem ((1 * x)⁻¹ * x)
      rw [one_mul, inv_mul_cancel]; exact (perfectRadical G).one_mem)
  mul_one a := by
    refine Quotient.inductionOn a ?_
    intro x
    exact Quotient.sound (by
      show (perfectRadical G).mem ((x * 1)⁻¹ * x)
      rw [mul_one, inv_mul_cancel]; exact (perfectRadical G).one_mem)
  inv_mul_cancel a := by
    refine Quotient.inductionOn a ?_
    intro x
    exact Quotient.sound (by
      show (perfectRadical G).mem ((x⁻¹ * x)⁻¹ * 1)
      rw [inv_mul_cancel, inv_mul_cancel]; exact (perfectRadical G).one_mem)

/-! ### 3. Nilpotent group actions on abelian groups -/

structure AddSubgroup' (M : Type) [AddCommGroup M] where
  mem : M → Prop
  zero_mem : mem 0
  add_mem : ∀ {a b : M}, mem a → mem b → mem (a + b)
  neg_mem : ∀ {a : M}, mem a → mem (-a)

def topAddSubgroup (M : Type) [AddCommGroup M] : AddSubgroup' M where
  mem _ := True
  zero_mem := trivial
  add_mem _ _ := trivial
  neg_mem _ := trivial

inductive AddGenClosure {M : Type} [AddCommGroup M] (S : M → Prop) : M → Prop where
  | of : ∀ {x : M}, S x → AddGenClosure S x
  | zero : AddGenClosure S 0
  | add : ∀ {x y : M}, AddGenClosure S x → AddGenClosure S y → AddGenClosure S (x + y)
  | neg : ∀ {x : M}, AddGenClosure S x → AddGenClosure S (-x)

def addGenSubgroup {M : Type} [AddCommGroup M] (S : M → Prop) : AddSubgroup' M where
  mem := AddGenClosure S
  zero_mem := AddGenClosure.zero
  add_mem hx hy := AddGenClosure.add hx hy
  neg_mem hx := AddGenClosure.neg hx

structure AddActionGroup (Q : Type) [Group Q] (M : Type) [AddCommGroup M] where
  act : Q → M → M
  act_one : ∀ m : M, act 1 m = m
  act_mul : ∀ (q₁ q₂ : Q) (m : M), act (q₁ * q₂) m = act q₁ (act q₂ m)
  act_add : ∀ (q : Q) (m₁ m₂ : M), act q (m₁ + m₂) = act q m₁ + act q m₂

def modLCS {Q : Type} [Group Q] {M : Type} [AddCommGroup M]
    (α : AddActionGroup Q M) : Nat → AddSubgroup' M
  | 0 => topAddSubgroup M
  | n + 1 => addGenSubgroup (fun x =>
      ∃ (q : Q) (m : M), (modLCS α n).mem m ∧ x = α.act q m - m)

def IsNilpotentAction {Q : Type} [Group Q] {M : Type} [AddCommGroup M]
    (α : AddActionGroup Q M) : Prop :=
  ∃ c : Nat, ∀ m : M, (modLCS α c).mem m → m = 0

def HasCentralFiltration {Q : Type} [Group Q] {M : Type} [AddCommGroup M]
    (α : AddActionGroup Q M) : Prop :=
  ∃ (c : Nat) (F : Fin (c + 1) → AddSubgroup' M),
    (∀ m : M, (F ⟨0, Nat.zero_lt_succ c⟩).mem m) ∧
    (∀ m : M, (F ⟨c, Nat.lt_succ_self c⟩).mem m → m = 0) ∧
    (∀ (k : Nat) (hk : k < c) (m : M),
      (F ⟨k + 1, Nat.succ_lt_succ hk⟩).mem m → (F ⟨k, Nat.lt_succ_of_lt hk⟩).mem m) ∧
    (∀ (i : Fin (c + 1)) (q : Q) (m : M), (F i).mem m → (F i).mem (α.act q m)) ∧
    (∀ (k : Nat) (hk : k < c) (q : Q) (m : M),
      (F ⟨k, Nat.lt_succ_of_lt hk⟩).mem m →
      (F ⟨k + 1, Nat.succ_lt_succ hk⟩).mem (α.act q m - m))

/-! ### 4. Free abelian chains and inhomogeneous bar homology `H_n(H; ℤ)` -/

noncomputable def evalChain {α : Type} : List (Int × α) → α → Int
  | [], _ => 0
  | (k, a) :: xs, x =>
    (@ite _ (x = a) (Classical.propDecidable _) k 0) + evalChain xs x

def freeAbSetoid (α : Type) : Setoid (List (Int × α)) where
  r l₁ l₂ := ∀ x : α, evalChain l₁ x = evalChain l₂ x
  iseqv :=
    { refl := fun _ _ => rfl
      symm := fun h x => (h x).symm
      trans := fun h₁ h₂ x => (h₁ x).trans (h₂ x) }

def FreeAb (α : Type) : Type :=
  Quotient (freeAbSetoid α)

def freeAbAdd {α : Type} : FreeAb α → FreeAb α → FreeAb α :=
  Quotient.lift₂ (fun l₁ l₂ => Quotient.mk (freeAbSetoid α) (l₁ ++ l₂)) (by
    have happ : ∀ (a b : List (Int × α)) (x : α),
        evalChain (a ++ b) x = evalChain a x + evalChain b x := by
      intro a b x
      induction a with
      | nil => simp [evalChain]
      | cons p xs ih =>
        rcases p with ⟨k, y⟩
        simp only [List.cons_append, evalChain, ih]
        omega
    intro a₁ b₁ a₂ b₂ ha hb
    apply Quotient.sound
    intro x
    rw [happ, happ, ha x, hb x])

def freeAbZero (α : Type) : FreeAb α :=
  Quotient.mk (freeAbSetoid α) []

def freeAbNeg {α : Type} : FreeAb α → FreeAb α :=
  Quotient.lift
    (fun l => Quotient.mk (freeAbSetoid α) (l.map (fun p => (-p.1, p.2)))) (by
    have hneg : ∀ (a : List (Int × α)) (x : α),
        evalChain (a.map (fun p => (-p.1, p.2))) x = -evalChain a x := by
      intro a x
      induction a with
      | nil => simp [evalChain]
      | cons p xs ih =>
        rcases p with ⟨k, y⟩
        simp only [List.map_cons, evalChain, ih]
        by_cases hxy : x = y
        · simp [hxy]; omega
        · simp [hxy]
    intro a b hab
    apply Quotient.sound
    intro x
    rw [hneg, hneg, hab x])

def freeAbNsmul {α : Type} : Nat → FreeAb α → FreeAb α
  | 0, _ => freeAbZero α
  | n + 1, x => freeAbAdd (freeAbNsmul n x) x

def freeAbZsmul {α : Type} : Int → FreeAb α → FreeAb α
  | Int.ofNat n, x => freeAbNsmul n x
  | Int.negSucc n, x => freeAbNeg (freeAbNsmul (n + 1) x)

instance freeAbAddCommGroup (α : Type) : AddCommGroup (FreeAb α) where
  add := freeAbAdd
  zero := freeAbZero α
  neg := freeAbNeg
  nsmul := freeAbNsmul
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  zsmul := freeAbZsmul
  zsmul_zero' _ := rfl
  zsmul_succ' _ _ := rfl
  zsmul_neg' _ _ := rfl
  add_assoc a b c := by
    refine Quotient.inductionOn₃ a b c ?_
    intro x y z
    apply Quotient.sound; intro t; rw [List.append_assoc]
  zero_add a := by
    refine Quotient.inductionOn a ?_
    intro x
    apply Quotient.sound; intro t; rfl
  add_zero a := by
    refine Quotient.inductionOn a ?_
    intro x
    apply Quotient.sound; intro t; rw [List.append_nil]
  neg_add_cancel a := by
    refine Quotient.inductionOn a ?_
    intro x
    apply Quotient.sound; intro t
    have happ : ∀ (u v : List (Int × α)),
        evalChain (u ++ v) t = evalChain u t + evalChain v t := by
      intro u v
      induction u with
      | nil => simp [evalChain]
      | cons q qs ihq =>
        rcases q with ⟨m, z⟩
        simp only [List.cons_append, evalChain, ihq]; omega
    have hneg : ∀ (u : List (Int × α)),
        evalChain (u.map (fun p => (-p.1, p.2))) t = -evalChain u t := by
      intro u
      induction u with
      | nil => simp [evalChain]
      | cons q qs ihq =>
        rcases q with ⟨m, z⟩
        simp only [List.map_cons, evalChain, ihq]
        by_cases htz : t = z
        · simp [htz]; omega
        · simp [htz]
    show evalChain (x.map (fun p => (-p.1, p.2)) ++ x) t = 0
    rw [happ, hneg]
    omega
  add_comm a b := by
    refine Quotient.inductionOn₂ a b ?_
    intro x y
    apply Quotient.sound; intro t
    have happ : ∀ (u v : List (Int × α)),
        evalChain (u ++ v) t = evalChain u t + evalChain v t := by
      intro u v
      induction u with
      | nil => simp [evalChain]
      | cons q qs ihq =>
        rcases q with ⟨m, z⟩
        simp only [List.cons_append, evalChain, ihq]; omega
    rw [happ, happ, Int.add_comm]

def listExtend {α β : Type} (φ : α → List (Int × β)) : List (Int × α) → List (Int × β)
  | [] => []
  | (k, a) :: xs => (φ a).map (fun p => (k * p.1, p.2)) ++ listExtend φ xs

def linEvalList {α : Type} (g : α → Int) : List (Int × α) → Int
  | [] => 0
  | (k, a) :: xs => k * g a + linEvalList g xs

noncomputable def dedupList {α : Type} : List α → List α
  | [] => []
  | a :: xs =>
    let r := dedupList xs
    @ite _ (a ∈ r) (Classical.propDecidable _) r (a :: r)

def sumOverList {α : Type} (f : α → Int) : List α → Int
  | [] => 0
  | a :: xs => f a + sumOverList f xs

noncomputable def freeAbExtend {α β : Type} (φ : α → List (Int × β)) :
    FreeAb α → FreeAb β :=
  Quotient.lift (fun l => Quotient.mk (freeAbSetoid β) (listExtend φ l)) (by
    intro l₁ l₂ hEq
    apply Quotient.sound
    intro b
    let g : α → Int := fun a => evalChain (φ a) b
    have hext : ∀ l : List (Int × α), evalChain (listExtend φ l) b = linEvalList g l := by
      intro l
      induction l with
      | nil => rfl
      | cons p xs ih =>
        rcases p with ⟨k, a⟩
        have happ : ∀ (u v : List (Int × β)),
            evalChain (u ++ v) b = evalChain u b + evalChain v b := by
          intro u v
          induction u with
          | nil => simp [evalChain]
          | cons q qs ihq =>
            rcases q with ⟨m, z⟩
            simp only [List.cons_append, evalChain, ihq]; omega
        have hscale : ∀ (u : List (Int × β)),
            evalChain (u.map (fun q => (k * q.1, q.2))) b = k * evalChain u b := by
          intro u
          induction u with
          | nil => simp [evalChain]
          | cons q qs ihq =>
            rcases q with ⟨m, z⟩
            simp only [List.map_cons, evalChain, ihq, Int.mul_add]
            by_cases hbz : b = z
            · simp [hbz]
            · simp [hbz]
        simp only [listExtend, happ, hscale, ih, linEvalList, g]
    rw [hext l₁, hext l₂]
    have hdedup_mem : ∀ (L : List α) (x : α), x ∈ dedupList L ↔ x ∈ L := by
      intro L x
      induction L with
      | nil => simp [dedupList]
      | cons a xs ih =>
        simp only [dedupList]
        by_cases ha : a ∈ dedupList xs
        · simp only [ha, ↓reduceIte]
          constructor
          · intro h; exact List.Mem.tail _ (ih.mp h)
          · intro h; cases h with
            | head => exact ha
            | tail _ ht => exact ih.mpr ht
        · simp only [ha, ↓reduceIte]
          constructor
          · intro h; cases h with
            | head => exact List.Mem.head _
            | tail _ ht => exact List.Mem.tail _ (ih.mp ht)
          · intro h; cases h with
            | head => exact List.Mem.head _
            | tail _ ht => exact List.Mem.tail _ (ih.mpr ht)
    have hdedup_nodup : ∀ (L : List α), (dedupList L).Nodup := by
      intro L
      induction L with
      | nil => exact List.nodup_nil
      | cons a xs ih =>
        simp only [dedupList]
        by_cases ha : a ∈ dedupList xs
        · simp only [ha, ↓reduceIte]; exact ih
        · simp only [ha, ↓reduceIte]; exact List.nodup_cons.mpr ⟨ha, ih⟩
    have hlin_sum : ∀ (M : List α), M.Nodup → ∀ (l : List (Int × α)),
        (∀ p ∈ l, p.2 ∈ M) → linEvalList g l = sumOverList (fun a => evalChain l a * g a) M := by
      intro M hM l hl
      induction l with
      | nil =>
        have hzero : ∀ (U : List α), sumOverList (fun a => (0 : Int) * g a) U = 0 := by
          intro U
          induction U with
          | nil => rfl
          | cons u us ihu => show 0 * g u + sumOverList _ us = 0; rw [Int.zero_mul, ihu]; rfl
        exact (hzero M).symm
      | cons p xs ih =>
        rcases p with ⟨k, a⟩
        have haM : a ∈ M := hl (k, a) (List.Mem.head _)
        have hxsM : ∀ q ∈ xs, q.2 ∈ M := fun q hq => hl q (List.Mem.tail _ hq)
        have hstep : ∀ (U : List α), U.Nodup →
            sumOverList (fun x => evalChain ((k, a) :: xs) x * g x) U =
              (@ite _ (a ∈ U) (Classical.propDecidable _) (k * g a) 0) +
                sumOverList (fun x => evalChain xs x * g x) U := by
          intro U hU
          induction U with
          | nil => simp [sumOverList]
          | cons u us ihu =>
            have hu_not : u ∉ us := (List.nodup_cons.mp hU).1
            have hnd_us : us.Nodup := (List.nodup_cons.mp hU).2
            show evalChain ((k, a) :: xs) u * g u +
                 sumOverList (fun x => evalChain ((k, a) :: xs) x * g x) us =
                 (@ite _ (a ∈ u :: us) (Classical.propDecidable _) (k * g a) 0) +
                 (evalChain xs u * g u + sumOverList (fun x => evalChain xs x * g x) us)
            rw [ihu hnd_us]
            simp only [evalChain]
            by_cases hua : u = a
            · subst hua
              have hmem : u ∈ u :: us := List.Mem.head _
              simp only [↓reduceIte, hmem, hu_not, Int.add_mul]
              omega
            · have hmem_iff : (a ∈ u :: us) ↔ (a ∈ us) := by
                constructor
                · intro h; cases h with
                  | head => exact False.elim (hua rfl)
                  | tail _ ht => exact ht
                · intro h; exact List.Mem.tail _ h
              by_cases haus : a ∈ us
              · have ha_in : a ∈ u :: us := hmem_iff.mpr haus
                simp only [hua, ↓reduceIte, haus, ha_in, Int.zero_add]
                omega
              · have ha_out : a ∉ u :: us := fun h => haus (hmem_iff.mp h)
                simp only [hua, ↓reduceIte, haus, ha_out, Int.zero_add]
        show k * g a + linEvalList g xs = sumOverList (fun x => evalChain ((k, a) :: xs) x * g x) M
        rw [hstep M hM, ih hxsM]
        simp [haM]
    let M := dedupList (l₁.map Prod.snd ++ l₂.map Prod.snd)
    have hMnd : M.Nodup := hdedup_nodup _
    have hM₁ : ∀ p ∈ l₁, p.2 ∈ M := fun p hp =>
      (hdedup_mem _ _).mpr (List.mem_append.mpr (Or.inl (List.mem_map_of_mem hp)))
    have hM₂ : ∀ p ∈ l₂, p.2 ∈ M := fun p hp =>
      (hdedup_mem _ _).mpr (List.mem_append.mpr (Or.inr (List.mem_map_of_mem hp)))
    rw [hlin_sum M hMnd l₁ hM₁, hlin_sum M hMnd l₂ hM₂]
    have hfun : (fun a => evalChain l₁ a * g a) = (fun a => evalChain l₂ a * g a) :=
      funext fun a => by rw [hEq a]
    rw [hfun])

abbrev BarChain (H : Type) (n : Nat) : Type :=
  FreeAb (Fin n → H)

def signInt (k : Nat) : Int :=
  if k % 2 = 0 then 1 else -1

def barFace {H : Type} [Group H] (n : Nat) (i : Fin (n + 2))
    (t : Fin (n + 1) → H) : Fin n → H :=
  fun j =>
    if hi : i.val = 0 then
      t ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩
    else if hlt : i.val < n + 1 then
      if j.val < i.val - 1 then
        t ⟨j.val, Nat.lt_trans j.isLt (Nat.lt_succ_self n)⟩
      else if j.val = i.val - 1 then
        t ⟨i.val - 1, Nat.lt_trans (Nat.sub_lt (Nat.pos_of_ne_zero hi) Nat.zero_lt_one)
          hlt⟩ * t ⟨i.val, hlt⟩
      else
        t ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩
    else
      t ⟨j.val, Nat.lt_trans j.isLt (Nat.lt_succ_self n)⟩

def barBoundaryList {H : Type} [Group H] (n : Nat)
    (t : Fin (n + 1) → H) : List (Int × (Fin n → H)) :=
  let rec go (k : Nat) (hk : k ≤ n + 2) : List (Int × (Fin n → H)) :=
    match k with
    | 0 => []
    | m + 1 => (signInt m, barFace n ⟨m, hk⟩ t) :: go m (Nat.le_of_succ_le hk)
  go (n + 2) (Nat.le_refl _)

noncomputable def barBoundary {H : Type} [Group H] (n : Nat) :
    BarChain H (n + 1) → BarChain H n :=
  freeAbExtend (barBoundaryList n)

def IsBarCycle {H : Type} [Group H] : (n : Nat) → BarChain H n → Prop
  | 0, _ => True
  | k + 1, c => barBoundary k c = 0

def IsBarBoundary {H : Type} [Group H] (n : Nat) (c : BarChain H n) : Prop :=
  ∃ b : BarChain H (n + 1), barBoundary n b = c

def BarCycle (H : Type) [Group H] (n : Nat) : Type :=
  { c : BarChain H n // IsBarCycle n c }

def homologySetoid (H : Type) [Group H] (n : Nat) : Setoid (BarCycle H n) where
  r x y := IsBarBoundary n (x.val - y.val)
  iseqv :=
    { refl := fun x => ⟨0, by rw [sub_self]; rfl⟩
      symm := fun {x y} ⟨b, hb⟩ => ⟨-b, by
        have hneg : barBoundary n (-b) = -barBoundary n b := by
          refine Quotient.inductionOn b ?_
          intro l
          apply Quotient.sound; intro t
          have happ : ∀ (u v : List (Int × (Fin n → H))),
              evalChain (u ++ v) t = evalChain u t + evalChain v t := by
            intro u v
            induction u with
            | nil => simp [evalChain]
            | cons p xs ih => rcases p with ⟨k, s⟩; simp only [List.cons_append, evalChain, ih]; omega
          have hmapneg : ∀ (u : List (Int × (Fin n → H))),
              evalChain (u.map (fun p => (-p.1, p.2))) t = -evalChain u t := by
            intro u
            induction u with
            | nil => simp [evalChain]
            | cons p xs ih =>
              rcases p with ⟨k, s⟩
              simp only [List.map_cons, evalChain, ih]
              by_cases hts : t = s
              · simp [hts]; omega
              · simp [hts]
          induction l with
          | nil => rfl
          | cons p xs ih =>
            rcases p with ⟨k, s⟩
            show evalChain (listExtend (barBoundaryList n) ((-k, s) :: xs.map (fun q => (-q.1, q.2)))) t =
                 evalChain ((listExtend (barBoundaryList n) ((k, s) :: xs)).map (fun q => (-q.1, q.2))) t
            rw [hmapneg]
            simp only [listExtend, happ, ih, hmapneg]
            have hscale : ∀ (m : Int) (u : List (Int × (Fin n → H))),
                evalChain (u.map (fun q => (m * q.1, q.2))) t = m * evalChain u t := by
              intro m u
              induction u with
              | nil => simp [evalChain]
              | cons q qs ihq =>
                rcases q with ⟨r, z⟩
                simp only [List.map_cons, evalChain, ihq, Int.mul_add]
                by_cases htz : t = z
                · simp [htz]
                · simp [htz]
            rw [hscale (-k), hscale k, Int.neg_mul]
            omega
        rw [hneg, hb]
        rw [sub_eq_add_neg, sub_eq_add_neg, neg_add_rev, neg_neg]⟩
      trans := fun {x y z} ⟨b₁, hb₁⟩ ⟨b₂, hb₂⟩ => ⟨b₁ + b₂, by
        have hadd : barBoundary n (b₁ + b₂) = barBoundary n b₁ + barBoundary n b₂ := by
          refine Quotient.inductionOn₂ b₁ b₂ ?_
          intro l₁ l₂
          apply Quotient.sound; intro t
          have hlist : listExtend (barBoundaryList n) (l₁ ++ l₂) =
              listExtend (barBoundaryList n) l₁ ++ listExtend (barBoundaryList n) l₂ := by
            induction l₁ with
            | nil => rfl
            | cons p xs ih => rcases p with ⟨k, s⟩; simp [listExtend, ih]
          rw [hlist]
        rw [hadd, hb₁, hb₂]
        rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, add_assoc,
            ← add_assoc (-y.val) y.val (-z.val), neg_add_cancel, zero_add]⟩ }

def GroupHomology (H : Type) [Group H] (n : Nat) : Type :=
  Quotient (homologySetoid H n)

def homologyAdd {H : Type} [Group H] {n : Nat} :
    GroupHomology H n → GroupHomology H n → GroupHomology H n :=
  Quotient.lift₂
    (fun x y => Quotient.mk (homologySetoid H n) ⟨x.val + y.val, by
      cases n with
      | zero => trivial
      | succ k =>
        have hadd : ∀ (a b : BarChain H (k + 1)),
            barBoundary k (a + b) = barBoundary k a + barBoundary k b := by
          intro a b
          refine Quotient.inductionOn₂ a b ?_
          intro l₁ l₂
          apply Quotient.sound; intro t
          have hlist : listExtend (barBoundaryList k) (l₁ ++ l₂) =
              listExtend (barBoundaryList k) l₁ ++ listExtend (barBoundaryList k) l₂ := by
            induction l₁ with
            | nil => rfl
            | cons p xs ih => rcases p with ⟨m, s⟩; simp [listExtend, ih]
          rw [hlist]
        show barBoundary k (x.val + y.val) = 0
        rw [hadd, x.property, y.property, add_zero]⟩)
    (by
      intro x₁ y₁ x₂ y₂ ⟨b₁, hb₁⟩ ⟨b₂, hb₂⟩
      apply Quotient.sound
      refine ⟨b₁ + b₂, ?_⟩
      have hadd : barBoundary n (b₁ + b₂) = barBoundary n b₁ + barBoundary n b₂ := by
        refine Quotient.inductionOn₂ b₁ b₂ ?_
        intro l₁ l₂
        apply Quotient.sound; intro t
        have hlist : listExtend (barBoundaryList n) (l₁ ++ l₂) =
            listExtend (barBoundaryList n) l₁ ++ listExtend (barBoundaryList n) l₂ := by
          induction l₁ with
          | nil => rfl
          | cons p xs ih => rcases p with ⟨m, s⟩; simp [listExtend, ih]
        rw [hlist]
      rw [hadd, hb₁, hb₂]
      show (x₁.val - x₂.val) + (y₁.val - y₂.val) = (x₁.val + y₁.val) - (x₂.val + y₂.val)
      rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add_rev,
          add_comm (-y₂.val) (-x₂.val), add_assoc, ← add_assoc (-x₂.val) y₁.val (-y₂.val),
          add_comm (-x₂.val) y₁.val, add_assoc y₁.val (-x₂.val) (-y₂.val), ← add_assoc])

def homologyZero (H : Type) [Group H] (n : Nat) : GroupHomology H n :=
  Quotient.mk (homologySetoid H n) ⟨0, by cases n <;> trivial⟩

def homologyNeg {H : Type} [Group H] {n : Nat} :
    GroupHomology H n → GroupHomology H n :=
  Quotient.lift
    (fun x => Quotient.mk (homologySetoid H n) ⟨-x.val, by
      cases n with
      | zero => trivial
      | succ k =>
        have hneg : ∀ (a : BarChain H (k + 1)), barBoundary k (-a) = -barBoundary k a := by
          intro a
          refine Quotient.inductionOn a ?_
          intro l
          apply Quotient.sound; intro t
          have happ : ∀ (u v : List (Int × (Fin k → H))),
              evalChain (u ++ v) t = evalChain u t + evalChain v t := by
            intro u v
            induction u with
            | nil => simp [evalChain]
            | cons p xs ih => rcases p with ⟨m, s⟩; simp only [List.cons_append, evalChain, ih]; omega
          have hmapneg : ∀ (u : List (Int × (Fin k → H))),
              evalChain (u.map (fun p => (-p.1, p.2))) t = -evalChain u t := by
            intro u
            induction u with
            | nil => simp [evalChain]
            | cons p xs ih =>
              rcases p with ⟨m, s⟩
              simp only [List.map_cons, evalChain, ih]
              by_cases hts : t = s
              · simp [hts]; omega
              · simp [hts]
          induction l with
          | nil => rfl
          | cons p xs ih =>
            rcases p with ⟨m, s⟩
            show evalChain (listExtend (barBoundaryList k) ((-m, s) :: xs.map (fun q => (-q.1, q.2)))) t =
                 evalChain ((listExtend (barBoundaryList k) ((m, s) :: xs)).map (fun q => (-q.1, q.2))) t
            rw [hmapneg]
            simp only [listExtend, happ, ih, hmapneg]
            have hscale : ∀ (r : Int) (u : List (Int × (Fin k → H))),
                evalChain (u.map (fun q => (r * q.1, q.2))) t = r * evalChain u t := by
              intro r u
              induction u with
              | nil => simp [evalChain]
              | cons q qs ihq =>
                rcases q with ⟨w, z⟩
                simp only [List.map_cons, evalChain, ihq, Int.mul_add]
                by_cases htz : t = z
                · simp [htz]
                · simp [htz]
            rw [hscale (-m), hscale m, Int.neg_mul]
            omega
        show barBoundary k (-x.val) = 0
        rw [hneg, x.property]
        rfl⟩)
    (by
      intro x y ⟨b, hb⟩
      apply Quotient.sound
      refine ⟨-b, ?_⟩
      have hneg : barBoundary n (-b) = -barBoundary n b := by
        refine Quotient.inductionOn b ?_
        intro l
        apply Quotient.sound; intro t
        have happ : ∀ (u v : List (Int × (Fin n → H))),
            evalChain (u ++ v) t = evalChain u t + evalChain v t := by
          intro u v
          induction u with
          | nil => simp [evalChain]
          | cons p xs ih => rcases p with ⟨m, s⟩; simp only [List.cons_append, evalChain, ih]; omega
        have hmapneg : ∀ (u : List (Int × (Fin n → H))),
            evalChain (u.map (fun p => (-p.1, p.2))) t = -evalChain u t := by
          intro u
          induction u with
          | nil => simp [evalChain]
          | cons p xs ih =>
            rcases p with ⟨m, s⟩
            simp only [List.map_cons, evalChain, ih]
            by_cases hts : t = s
            · simp [hts]; omega
            · simp [hts]
        induction l with
        | nil => rfl
        | cons p xs ih =>
          rcases p with ⟨m, s⟩
          show evalChain (listExtend (barBoundaryList n) ((-m, s) :: xs.map (fun q => (-q.1, q.2)))) t =
               evalChain ((listExtend (barBoundaryList n) ((m, s) :: xs)).map (fun q => (-q.1, q.2))) t
          rw [hmapneg]
          simp only [listExtend, happ, ih, hmapneg]
          have hscale : ∀ (r : Int) (u : List (Int × (Fin n → H))),
              evalChain (u.map (fun q => (r * q.1, q.2))) t = r * evalChain u t := by
            intro r u
            induction u with
            | nil => simp [evalChain]
            | cons q qs ihq =>
              rcases q with ⟨w, z⟩
              simp only [List.map_cons, evalChain, ihq, Int.mul_add]
              by_cases htz : t = z
              · simp [htz]
              · simp [htz]
          rw [hscale (-m), hscale m, Int.neg_mul]
          omega
      rw [hneg, hb]
      show -(x.val - y.val) = -x.val - -y.val
      rw [sub_eq_add_neg, sub_eq_add_neg, neg_add_rev, add_comm (- -y.val) (-x.val)])

def homologyNsmul {H : Type} [Group H] {n : Nat} :
    Nat → GroupHomology H n → GroupHomology H n
  | 0, _ => homologyZero H n
  | k + 1, x => homologyAdd (homologyNsmul k x) x

def homologyZsmul {H : Type} [Group H] {n : Nat} :
    Int → GroupHomology H n → GroupHomology H n
  | Int.ofNat k, x => homologyNsmul k x
  | Int.negSucc k, x => homologyNeg (homologyNsmul (k + 1) x)

instance groupHomologyAddCommGroup (H : Type) [Group H] (n : Nat) :
    AddCommGroup (GroupHomology H n) where
  add := homologyAdd
  zero := homologyZero H n
  neg := homologyNeg
  nsmul := homologyNsmul
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  zsmul := homologyZsmul
  zsmul_zero' _ := rfl
  zsmul_succ' _ _ := rfl
  zsmul_neg' _ _ := rfl
  add_assoc a b c := by
    refine Quotient.inductionOn₃ a b c ?_
    intro x y z
    exact Quotient.sound ⟨0, by dsimp only; rw [add_assoc, sub_self]; rfl⟩
  zero_add a := by
    refine Quotient.inductionOn a ?_
    intro x
    exact Quotient.sound ⟨0, by dsimp only; rw [zero_add, sub_self]; rfl⟩
  add_zero a := by
    refine Quotient.inductionOn a ?_
    intro x
    exact Quotient.sound ⟨0, by dsimp only; rw [add_zero, sub_self]; rfl⟩
  neg_add_cancel a := by
    refine Quotient.inductionOn a ?_
    intro x
    exact Quotient.sound ⟨0, by dsimp only; rw [neg_add_cancel, sub_self]; rfl⟩
  add_comm a b := by
    refine Quotient.inductionOn₂ a b ?_
    intro x y
    exact Quotient.sound ⟨0, by dsimp only; rw [add_comm, sub_self]; rfl⟩

/-! ### 5. Conjugation action of `G` on `H_n(P(G); ℤ)` -/

noncomputable def barChainMap {H₁ H₂ : Type} (f : H₁ → H₂) (n : Nat) :
    BarChain H₁ n → BarChain H₂ n :=
  freeAbExtend (fun t => [(1, fun i => f (t i))])

noncomputable def conjHomologyAction (G : Type) [Group G] (n : Nat) :
    AddActionGroup G (GroupHomology (SubgroupCarrier (perfectRadical G)) n) := by
  have hconjMul : ∀ (g : G) (a b : SubgroupCarrier (perfectRadical G)),
      conjOnPerfectRadical g (a * b) = conjOnPerfectRadical g a * conjOnPerfectRadical g b := by
    intro g a b
    apply Subtype.ext
    show g * (a.val * b.val) * g⁻¹ = (g * a.val * g⁻¹) * (g * b.val * g⁻¹)
    simp only [mul_assoc, inv_mul_cancel_left]
  have hmap_list : ∀ (f : SubgroupCarrier (perfectRadical G) → SubgroupCarrier (perfectRadical G))
      (m : Nat) (l : List (Int × (Fin m → SubgroupCarrier (perfectRadical G)))),
      listExtend (fun t => [(1, fun i => f (t i))]) l =
        l.map (fun p => (p.1, fun i => f (p.2 i))) := by
    intro f m l
    induction l with
    | nil => rfl
    | cons p xs ih =>
      rcases p with ⟨k, t⟩
      simp [listExtend, ih]
  have hcomm : ∀ (g : G) (m : Nat) (c : BarChain (SubgroupCarrier (perfectRadical G)) (m + 1)),
      barChainMap (conjOnPerfectRadical g) m (barBoundary m c) =
        barBoundary m (barChainMap (conjOnPerfectRadical g) (m + 1) c) := by
    intro g m c
    refine Quotient.inductionOn c ?_
    intro l
    apply Quotient.sound; intro t
    rw [hmap_list (conjOnPerfectRadical g) m, hmap_list (conjOnPerfectRadical g) (m + 1)]
    have hface : ∀ (i : Fin (m + 2)) (s : Fin (m + 1) → SubgroupCarrier (perfectRadical G)),
        (fun j => conjOnPerfectRadical g (barFace m i s j)) =
          barFace m i (fun k => conjOnPerfectRadical g (s k)) := by
      intro i s; funext j; simp only [barFace]
      by_cases hi : i.val = 0
      · simp [hi]
      · simp only [hi, ↓reduceDIte]
        by_cases hlt : i.val < m + 1
        · simp only [hlt, ↓reduceDIte]
          by_cases hj1 : j.val < i.val - 1
          · simp [hj1]
          · simp only [hj1, ↓reduceIte]
            by_cases hj2 : j.val = i.val - 1
            · simp only [hj2, ↓reduceIte]; exact hconjMul g _ _
            · simp [hj2]
        · simp [hlt]
    have hgo : ∀ (s : Fin (m + 1) → SubgroupCarrier (perfectRadical G)) (k : Nat) (hk : k ≤ m + 2),
        (barBoundaryList.go m s k hk).map (fun p => (p.1, fun j => conjOnPerfectRadical g (p.2 j))) =
          barBoundaryList.go m (fun r => conjOnPerfectRadical g (s r)) k hk := by
      intro s k hk
      induction k with
      | zero => rfl
      | succ r ih =>
        simp only [barBoundaryList.go, List.map_cons, ih (Nat.le_of_succ_le hk),
                   hface ⟨r, hk⟩ s]
    have hbdlist : ∀ (s : Fin (m + 1) → SubgroupCarrier (perfectRadical G)),
        (barBoundaryList m s).map (fun p => (p.1, fun j => conjOnPerfectRadical g (p.2 j))) =
          barBoundaryList m (fun r => conjOnPerfectRadical g (s r)) :=
      fun s => hgo s (m + 2) (Nat.le_refl _)
    have hstep : ∀ (u : List (Int × (Fin (m + 1) → SubgroupCarrier (perfectRadical G)))),
        (listExtend (barBoundaryList m) u).map (fun p => (p.1, fun j => conjOnPerfectRadical g (p.2 j))) =
          listExtend (barBoundaryList m) (u.map (fun p => (p.1, fun r => conjOnPerfectRadical g (p.2 r)))) := by
      intro u
      induction u with
      | nil => rfl
      | cons p xs ih =>
        rcases p with ⟨k, s⟩
        simp only [listExtend, List.map_append, List.map_cons, List.map_map, ih]
        congr 1
        rw [← hbdlist s, List.map_map]
        rfl
    rw [hstep l]
  have hsub : ∀ (g : G) (a b : BarChain (SubgroupCarrier (perfectRadical G)) n),
      barChainMap (conjOnPerfectRadical g) n (a - b) =
        barChainMap (conjOnPerfectRadical g) n a - barChainMap (conjOnPerfectRadical g) n b := by
    intro g a b
    refine Quotient.inductionOn₂ a b ?_
    intro l₁ l₂
    apply Quotient.sound; intro t
    show evalChain (listExtend (fun s => [(1, fun i => conjOnPerfectRadical g (s i))])
            (l₁ ++ l₂.map (fun p => (-p.1, p.2)))) t =
         evalChain (listExtend (fun s => [(1, fun i => conjOnPerfectRadical g (s i))]) l₁ ++
            (listExtend (fun s => [(1, fun i => conjOnPerfectRadical g (s i))]) l₂).map
              (fun p => (-p.1, p.2))) t
    rw [hmap_list, hmap_list, hmap_list, List.map_append, List.map_map, List.map_map]
    rfl
  have hone : ∀ (a : BarChain (SubgroupCarrier (perfectRadical G)) n),
      barChainMap (conjOnPerfectRadical (1 : G)) n a = a := by
    intro a
    refine Quotient.inductionOn a ?_
    intro l
    apply Quotient.sound; intro t
    rw [hmap_list]
    have hid : (fun p : Int × (Fin n → SubgroupCarrier (perfectRadical G)) =>
        (p.1, fun i => conjOnPerfectRadical (1 : G) (p.2 i))) = id := by
      funext p; rcases p with ⟨k, s⟩
      show (k, fun i => conjOnPerfectRadical (1 : G) (s i)) = (k, s)
      congr 1; funext i; apply Subtype.ext; show 1 * (s i).val * 1⁻¹ = (s i).val
      have h1i : (1 : G)⁻¹ = 1 := by
        calc (1 : G)⁻¹ = 1⁻¹ * 1 := (mul_one _).symm
          _ = 1 := inv_mul_cancel 1
      rw [one_mul, h1i, mul_one]
    rw [hid, List.map_id]
  have hcomp : ∀ (g₁ g₂ : G) (a : BarChain (SubgroupCarrier (perfectRadical G)) n),
      barChainMap (conjOnPerfectRadical (g₁ * g₂)) n a =
        barChainMap (conjOnPerfectRadical g₁) n (barChainMap (conjOnPerfectRadical g₂) n a) := by
    intro g₁ g₂ a
    refine Quotient.inductionOn a ?_
    intro l
    apply Quotient.sound; intro t
    rw [hmap_list, hmap_list, hmap_list, List.map_map]
    have hfn : (fun p : Int × (Fin n → SubgroupCarrier (perfectRadical G)) =>
        (p.1, fun i => conjOnPerfectRadical (g₁ * g₂) (p.2 i))) =
        ((fun p : Int × (Fin n → SubgroupCarrier (perfectRadical G)) =>
            (p.1, fun i => conjOnPerfectRadical g₁ (p.2 i))) ∘
         (fun p : Int × (Fin n → SubgroupCarrier (perfectRadical G)) =>
            (p.1, fun i => conjOnPerfectRadical g₂ (p.2 i)))) := by
      funext p; rcases p with ⟨k, s⟩
      show (k, fun i => conjOnPerfectRadical (g₁ * g₂) (s i)) =
           (k, fun i => conjOnPerfectRadical g₁ (conjOnPerfectRadical g₂ (s i)))
      congr 1; funext i; apply Subtype.ext
      show (g₁ * g₂) * (s i).val * (g₁ * g₂)⁻¹ = g₁ * (g₂ * (s i).val * g₂⁻¹) * g₁⁻¹
      simp only [mul_inv_rev, mul_assoc]
    rw [hfn]
  have hadd : ∀ (g : G) (a b : BarChain (SubgroupCarrier (perfectRadical G)) n),
      barChainMap (conjOnPerfectRadical g) n (a + b) =
        barChainMap (conjOnPerfectRadical g) n a + barChainMap (conjOnPerfectRadical g) n b := by
    intro g a b
    refine Quotient.inductionOn₂ a b ?_
    intro l₁ l₂
    apply Quotient.sound; intro t
    show evalChain (listExtend (fun s => [(1, fun i => conjOnPerfectRadical g (s i))]) (l₁ ++ l₂)) t =
         evalChain (listExtend (fun s => [(1, fun i => conjOnPerfectRadical g (s i))]) l₁ ++
            listExtend (fun s => [(1, fun i => conjOnPerfectRadical g (s i))]) l₂) t
    rw [hmap_list, hmap_list, hmap_list, List.map_append]
  refine
    { act := fun g => Quotient.lift
        (fun x => Quotient.mk (homologySetoid (SubgroupCarrier (perfectRadical G)) n)
          ⟨barChainMap (conjOnPerfectRadical g) n x.val, by
            cases n with
            | zero => trivial
            | succ k =>
              show barBoundary k (barChainMap (conjOnPerfectRadical g) (k + 1) x.val) = 0
              rw [← hcomm g k x.val, x.property]
              rfl⟩)
        (by
          intro x y ⟨b, hb⟩
          apply Quotient.sound
          refine ⟨barChainMap (conjOnPerfectRadical g) (n + 1) b, ?_⟩
          dsimp only
          rw [← hcomm g n b, hb, hsub g x.val y.val])
      act_one := fun x => by
        refine Quotient.inductionOn x ?_
        intro c
        apply Quotient.sound
        refine ⟨0, ?_⟩
        dsimp only
        rw [hone c.val, sub_self]; rfl
      act_mul := fun g₁ g₂ x => by
        refine Quotient.inductionOn x ?_
        intro c
        apply Quotient.sound
        refine ⟨0, ?_⟩
        dsimp only
        rw [hcomp g₁ g₂ c.val, sub_self]; rfl
      act_add := fun g x y => by
        refine Quotient.inductionOn₂ x y ?_
        intro c₁ c₂
        apply Quotient.sound
        refine ⟨0, ?_⟩
        dsimp only
        rw [hadd g c₁.val c₂.val, sub_self]; rfl }

/-! ### 6. Nilpotency of `BG^+` and main theorem -/

def IsNilpotentBGPlus (G : Type) [Group G] : Prop :=
  IsNilpotentGroup (QuillenPi1 G) ∧
  ∀ n : Nat, IsNilpotentAction (conjHomologyAction G n)

theorem main :
    -- Part 1: Perfect radical P(G) is maximal perfect and π₁(BG^+) = G / P(G) is hypoabelian
    (∀ (G : Type) [Group G],
      IsPerfect (perfectRadical G) ∧
      (∀ H : Subgroup' G, IsPerfect H → ∀ x : G, H.mem x → (perfectRadical G).mem x) ∧
      (∀ q : QuillenPi1 G, (perfectRadical (QuillenPi1 G)).mem q → q = 1)) ∧
    -- Part 2: P(G) acts trivially on H_n(P(G); ℤ) (so the action descends to π₁(BG^+)),
    -- and H₁(P(G); ℤ) = 0
    (∀ (G : Type) [Group G],
      (∀ (n : Nat) (p : G), (perfectRadical G).mem p →
        ∀ x : GroupHomology (SubgroupCarrier (perfectRadical G)) n,
          (conjHomologyAction G n).act p x = x) ∧
      (∀ x : GroupHomology (SubgroupCarrier (perfectRadical G)) 1, x = 0)) ∧
    -- Part 3: Lower-central-series and central-filtration definitions of nilpotent actions agree
    (∀ (Q : Type) [Group Q] (M : Type) [AddCommGroup M] (α : AddActionGroup Q M),
      IsNilpotentAction α ↔ HasCentralFiltration α) ∧
    -- Part 4: Effect of Quillen's +-construction on nilpotent groups and perfect groups
    ((∀ (G : Type) [Group G], IsNilpotentGroup G →
        (∀ x : G, (perfectRadical G).mem x → x = 1) ∧ IsNilpotentBGPlus G) ∧
     (∀ (G : Type) [Group G], IsPerfect (topSubgroup G) →
        (∀ q : QuillenPi1 G, q = 1) ∧ IsNilpotentBGPlus G)) ∧
    -- Part 5: Central-product / inner-conjugation sufficient condition (Berrick / Dror)
    (∀ (G : Type) [Group G],
      IsNilpotentGroup (QuillenPi1 G) →
      (∀ g : G, ∃ p : G, (perfectRadical G).mem p ∧
        ∀ h : G, (perfectRadical G).mem h → g * h * g⁻¹ = p * h * p⁻¹) →
      (∀ (n : Nat) (g : G) (x : GroupHomology (SubgroupCarrier (perfectRadical G)) n),
        (conjHomologyAction G n).act g x = x) ∧
      IsNilpotentBGPlus G) ∧
    -- Part 6: Berrick's rigidity lemma: a perfect group acts nilpotently iff trivially
    (∀ (P : Type) [Group P], IsPerfect (topSubgroup P) →
      ∀ (M : Type) [AddCommGroup M] (α : AddActionGroup P M),
        IsNilpotentAction α ↔ ∀ (p : P) (m : M), α.act p m = m) ∧
    -- Part 7: Sharpness: there exists a group G with abelian (hence nilpotent) π₁(BG^+)
    -- for which π₁(BG^+) does NOT act nilpotently on H₂(P(G); ℤ), so BG^+ is not nilpotent
    (∃ (G : Type) (_ : Group G),
      (∀ a b : QuillenPi1 G, a * b = b * a) ∧
      IsNilpotentGroup (QuillenPi1 G) ∧
      ¬ IsNilpotentAction (conjHomologyAction G 2) ∧
      ¬ IsNilpotentBGPlus G) := by
  sorry

end OMA.S_mo_208045
