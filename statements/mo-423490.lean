import Mathlib.Init

/-!
# MathOverflow 423490: Is there a strongly noncommutative Grothendieck ring?

First-principles formalization of finite-rank fusion rings (based rings / Grothendieck rings of
fusion categories), pointed fusion rings `ℤ[G]` of finite groups, fusion categorification systems,
Morita equivalence, categorical Morita equivalence (1-step and transitive closure), and strong
noncommutativity of fusion categories and Grothendieck rings.
-/

namespace OMA.S_mo_423490

/-- Finite sum `∑_{i : Fin n} f i` in `Nat`, defined recursively for direct computation. -/
def sumFin : (n : Nat) → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => sumFin n (fun i => f i.castSucc) + f ⟨n, Nat.lt_succ_self n⟩

/-- A finite-rank fusion ring (based ring with non-negative integer fusion rules `N i j k`). -/
structure FusionRing where
  rank : Nat
  unit : Fin rank
  dual : Fin rank → Fin rank
  N : Fin rank → Fin rank → Fin rank → Nat
  dual_invol : ∀ i : Fin rank, dual (dual i) = i
  dual_unit : dual unit = unit
  mul_unit_left : ∀ j k : Fin rank, N unit j k = if j = k then 1 else 0
  mul_unit_right : ∀ i k : Fin rank, N i unit k = if i = k then 1 else 0
  assoc : ∀ i j k l : Fin rank,
    sumFin rank (fun m => N i j m * N m k l) = sumFin rank (fun m => N i m l * N j k m)
  duality_unit : ∀ i j : Fin rank, N i j unit = if i = dual j then 1 else 0
  frobenius_left : ∀ i j k : Fin rank, N i j k = N (dual i) k j
  frobenius_right : ∀ i j k : Fin rank, N i j k = N k (dual j) i

/-- A fusion ring is commutative if `N i j k = N j i k` for all basis elements `i, j, k`. -/
def IsCommutative (R : FusionRing) : Prop :=
  ∀ i j k : Fin R.rank, R.N i j k = R.N j i k

/-- An isomorphism of fusion rings (based-ring isomorphism preserving unit, duality, and fusion rules). -/
structure FusionRingIso (R S : FusionRing) where
  toFun : Fin R.rank → Fin S.rank
  invFun : Fin S.rank → Fin R.rank
  left_inv : ∀ i : Fin R.rank, invFun (toFun i) = i
  right_inv : ∀ j : Fin S.rank, toFun (invFun j) = j
  map_unit : toFun R.unit = S.unit
  map_dual : ∀ i : Fin R.rank, toFun (R.dual i) = S.dual (toFun i)
  map_N : ∀ i j k : Fin R.rank, S.N (toFun i) (toFun j) (toFun k) = R.N i j k

/-- Two fusion rings are Grothendieck equivalent if they are isomorphic as based rings. -/
def GrothendieckEquiv (R S : FusionRing) : Prop :=
  Nonempty (FusionRingIso R S)

/-- A finite group on `Fin order`. -/
structure FinGroup where
  order : Nat
  e : Fin order
  mul : Fin order → Fin order → Fin order
  inv : Fin order → Fin order
  mul_assoc : ∀ a b c : Fin order, mul (mul a b) c = mul a (mul b c)
  e_mul : ∀ a : Fin order, mul e a = a
  mul_e : ∀ a : Fin order, mul a e = a
  inv_mul : ∀ a : Fin order, mul (inv a) a = e
  mul_inv : ∀ a : Fin order, mul a (inv a) = e

/-- A finite group is abelian if its multiplication is commutative. -/
def IsAbelian (G : FinGroup) : Prop :=
  ∀ a b : Fin G.order, G.mul a b = G.mul b a

/-- The pointed fusion ring `ℤ[G]` associated to a finite group `G`. -/
def groupFusionRing (G : FinGroup) : FusionRing where
  rank := G.order
  unit := G.e
  dual := G.inv
  N i j k := if G.mul i j = k then 1 else 0
  dual_invol i := by
    have h1 : G.mul (G.inv (G.inv i)) (G.mul (G.inv i) i) = G.mul (G.inv (G.inv i)) G.e :=
      congrArg (G.mul (G.inv (G.inv i))) (G.inv_mul i)
    rw [G.mul_e, ← G.mul_assoc, G.inv_mul, G.e_mul] at h1
    exact h1.symm
  dual_unit := by
    have h := G.mul_e (G.inv G.e)
    rw [G.inv_mul] at h
    exact h.symm
  mul_unit_left j k := by
    rw [G.e_mul]
  mul_unit_right i k := by
    rw [G.mul_e]
  assoc i j k l := by
    have hSum : ∀ (n : Nat) (p : Fin n → Prop) [DecidablePred p] (q : Fin n → Nat),
        (∀ x : Fin n, p x → ∀ y : Fin n, p y → x = y) →
        ∀ a : Fin n, p a → sumFin n (fun m => (if p m then 1 else 0) * q m) = q a := by
      intro n
      induction n with
      | zero =>
        intro p _ q _ a
        exact Fin.elim0 a
      | succ n ih =>
        intro p _ q huniq a ha
        dsimp only [sumFin]
        by_cases hLast : p ⟨n, Nat.lt_succ_self n⟩
        · have haEq : a = ⟨n, Nat.lt_succ_self n⟩ := huniq a ha ⟨n, Nat.lt_succ_self n⟩ hLast
          have hZero : ∀ (m : Nat) (f : Fin m → Nat), (∀ x, f x = 0) → sumFin m f = 0 := by
            intro m
            induction m with
            | zero => intro _ _; rfl
            | succ m ihm =>
              intro f hf
              dsimp only [sumFin]
              rw [ihm (fun x => f x.castSucc) (fun x => hf x.castSucc), hf ⟨m, Nat.lt_succ_self m⟩]
          have hLeft : sumFin n (fun x => (if p x.castSucc then 1 else 0) * q x.castSucc) = 0 := by
            apply hZero
            intro x
            have hNot : ¬ p x.castSucc := by
              intro hx
              have hEq := huniq x.castSucc hx ⟨n, Nat.lt_succ_self n⟩ hLast
              have hVal : x.val = n := congrArg (fun z : Fin (n + 1) => z.val) hEq
              exact Nat.ne_of_lt x.isLt hVal
            rw [if_neg hNot, Nat.zero_mul]
          rw [hLeft, Nat.zero_add, if_pos hLast, Nat.one_mul, haEq]
        · have haLt : a.val < n := by
            have hne : a ≠ ⟨n, Nat.lt_succ_self n⟩ := fun h => hLast (h ▸ ha)
            have hneVal : a.val ≠ n := fun h => hne (Fin.ext h)
            have hle : a.val ≤ n := Nat.le_of_lt_succ a.isLt
            exact Nat.lt_of_le_of_ne hle hneVal
          let a' : Fin n := ⟨a.val, haLt⟩
          have ha'Cast : a'.castSucc = a := Fin.ext rfl
          have hRight : (if p ⟨n, Nat.lt_succ_self n⟩ then 1 else 0) * q ⟨n, Nat.lt_succ_self n⟩ = 0 := by
            rw [if_neg hLast, Nat.zero_mul]
          rw [hRight, Nat.add_zero]
          have hIH := ih (fun x => p x.castSucc) (fun x => q x.castSucc)
            (fun x hx y hy => by
              have hxy := huniq x.castSucc hx y.castSucc hy
              exact Fin.ext (congrArg (fun z : Fin (n + 1) => z.val) hxy))
            a' (ha'Cast.symm ▸ ha)
          rw [hIH, ha'Cast]
    have hL : sumFin G.order (fun m => (if G.mul i j = m then 1 else 0) * (if G.mul m k = l then 1 else 0)) =
        (if G.mul (G.mul i j) k = l then 1 else 0) :=
      hSum G.order (fun m => G.mul i j = m) (fun m => if G.mul m k = l then 1 else 0)
        (fun x hx y hy => hx.symm.trans hy) (G.mul i j) rfl
    have hRComm : sumFin G.order (fun m => (if G.mul i m = l then 1 else 0) * (if G.mul j k = m then 1 else 0)) =
        sumFin G.order (fun m => (if G.mul j k = m then 1 else 0) * (if G.mul i m = l then 1 else 0)) := by
      have hCon : ∀ (n : Nat) (f g : Fin n → Nat), (∀ x, f x = g x) → sumFin n f = sumFin n g := by
        intro n
        induction n with
        | zero => intro _ _ _; rfl
        | succ n ih =>
          intro f g hfg
          dsimp only [sumFin]
          rw [ih (fun x => f x.castSucc) (fun x => g x.castSucc) (fun x => hfg x.castSucc),
            hfg ⟨n, Nat.lt_succ_self n⟩]
      exact hCon G.order _ _ (fun m => Nat.mul_comm _ _)
    have hR : sumFin G.order (fun m => (if G.mul j k = m then 1 else 0) * (if G.mul i m = l then 1 else 0)) =
        (if G.mul i (G.mul j k) = l then 1 else 0) :=
      hSum G.order (fun m => G.mul j k = m) (fun m => if G.mul i m = l then 1 else 0)
        (fun x hx y hy => hx.symm.trans hy) (G.mul j k) rfl
    rw [hL, hRComm, hR, G.mul_assoc]
  duality_unit i j := by
    have hIff : G.mul i j = G.e ↔ i = G.inv j := by
      constructor
      · intro h
        have h1 := congrArg (fun x => G.mul x (G.inv j)) h
        rw [G.mul_assoc, G.mul_inv, G.mul_e, G.e_mul] at h1
        exact h1
      · intro h
        rw [h, G.inv_mul]
    by_cases h : G.mul i j = G.e
    · rw [if_pos h, if_pos (hIff.mp h)]
    · rw [if_neg h, if_neg (fun h' => h (hIff.mpr h'))]
  frobenius_left i j k := by
    have hIff : G.mul i j = k ↔ G.mul (G.inv i) k = j := by
      constructor
      · intro h
        rw [← h, ← G.mul_assoc, G.inv_mul, G.e_mul]
      · intro h
        rw [← h, ← G.mul_assoc, G.mul_inv, G.e_mul]
    by_cases h : G.mul i j = k
    · rw [if_pos h, if_pos (hIff.mp h)]
    · rw [if_neg h, if_neg (fun h' => h (hIff.mpr h'))]
  frobenius_right i j k := by
    have hIff : G.mul i j = k ↔ G.mul k (G.inv j) = i := by
      constructor
      · intro h
        rw [← h, G.mul_assoc, G.mul_inv, G.mul_e]
      · intro h
        rw [← h, G.mul_assoc, G.inv_mul, G.mul_e]
    by_cases h : G.mul i j = k
    · rw [if_pos h, if_pos (hIff.mp h)]
    · rw [if_neg h, if_neg (fun h' => h (hIff.mpr h'))]

/-- A system of fusion categories equipped with Grothendieck rings and Morita equivalence. -/
structure FusionCatSystem where
  Cat : Type
  grothendieck : Cat → FusionRing
  MoritaEquiv : Cat → Cat → Prop
  morita_refl : ∀ C : Cat, MoritaEquiv C C
  morita_symm : ∀ {C D : Cat}, MoritaEquiv C D → MoritaEquiv D C
  morita_trans : ∀ {C D E : Cat}, MoritaEquiv C D → MoritaEquiv D E → MoritaEquiv C E

/-- A fusion category `C` is a categorification of a fusion ring `R` if `K₀(C) ≅ R`. -/
def IsCategorification (S : FusionCatSystem) (C : S.Cat) (R : FusionRing) : Prop :=
  GrothendieckEquiv (S.grothendieck C) R

/-- A fusion category `C` is strongly noncommutative if every fusion category Morita equivalent
to `C` has a noncommutative Grothendieck ring. -/
def IsStronglyNoncommCat (S : FusionCatSystem) (C : S.Cat) : Prop :=
  ∀ D : S.Cat, S.MoritaEquiv C D → ¬ IsCommutative (S.grothendieck D)

/-- A Grothendieck ring `R` is strongly noncommutative (Palcoux, MO 423490) if it admits at least
one categorification and every categorification of `R` is a strongly noncommutative fusion category. -/
def IsStronglyNoncommRing (S : FusionCatSystem) (R : FusionRing) : Prop :=
  (∃ C : S.Cat, IsCategorification S C R) ∧
  (∀ C : S.Cat, IsCategorification S C R → IsStronglyNoncommCat S C)

/-- One-step categorical Morita equivalence of Grothendieck rings: there exist categorifications
`C₁` of `R₁` and `C₂` of `R₂` that are Morita equivalent. -/
def CatMoritaEquivOne (S : FusionCatSystem) (R₁ R₂ : FusionRing) : Prop :=
  ∃ C₁ C₂ : S.Cat, IsCategorification S C₁ R₁ ∧ IsCategorification S C₂ R₂ ∧ S.MoritaEquiv C₁ C₂

/-- Transitive closure of categorical Morita equivalence on Grothendieck rings. -/
inductive CatMoritaEquivTrans (S : FusionCatSystem) : FusionRing → FusionRing → Prop
  | single {R₁ R₂ : FusionRing} : CatMoritaEquivOne S R₁ R₂ → CatMoritaEquivTrans S R₁ R₂
  | trans {R₁ R₂ R₃ : FusionRing} :
      CatMoritaEquivTrans S R₁ R₂ → CatMoritaEquivTrans S R₂ R₃ → CatMoritaEquivTrans S R₁ R₃

/-- Transitive (Morita-closed) strong noncommutativity: `R` is categorifiable and no ring in its
transitive categorical Morita equivalence class is commutative. -/
def IsTransStronglyNoncommRing (S : FusionCatSystem) (R : FusionRing) : Prop :=
  (∃ C : S.Cat, IsCategorification S C R) ∧
  (∀ R' : FusionRing, CatMoritaEquivTrans S R R' → ¬ IsCommutative R')

/-- Main theorem answering MathOverflow 423490:
1. Pointed fusion rings `ℤ[G]` are commutative iff `G` is abelian, with concrete witnesses for
   both a noncommutative pointed fusion ring (`ℤ[S₃]`) and a commutative non-pointed fusion ring
   (`K₀(Rep(S₃))` of rank 3).
2. Morita invariance of `IsStronglyNoncommCat`, Grothendieck-isomorphism invariance of
   `IsStronglyNoncommRing`, noncommutativity of strongly noncommutative rings, and the Pointed
   Obstruction Theorem: whenever `Vec_G ~_M Rep(G)` holds in a system, `ℤ[G]` is never strongly
   noncommutative (even for non-abelian `G`).
3. Transitive strong noncommutativity `IsTransStronglyNoncommRing` is invariant under
   `CatMoritaEquivTrans` and implies `IsStronglyNoncommRing`.
4. Exact characterization of Palcoux's bonus question: `IsStronglyNoncommRing S` is invariant
   under 1-step categorical Morita equivalence `CatMoritaEquivOne S` if and only if
   `IsStronglyNoncommRing S` coincides with `IsTransStronglyNoncommRing S` on all fusion rings.
5. Concrete separation witness (built from genuine `K₀(Rep(S₃))`, `ℤ[S₃]`, and `ℤ[D₄]`):
   (a) `ℤ[S₃]` simultaneously admits a strongly noncommutative categorification and a
       non-strongly-noncommutative categorification;
   (b) a strongly noncommutative Grothendieck ring (`ℤ[D₄]`) is 1-step categorically Morita
       equivalent to a non-strongly-noncommutative ring (`ℤ[S₃]`), proving that strong
       noncommutativity is NOT invariant under categorical Morita equivalence and strictly
       separating `IsStronglyNoncommRing` from `IsTransStronglyNoncommRing`;
   (c) 1-step categorical Morita equivalence `CatMoritaEquivOne` is NOT transitive. -/
theorem main :
    -- (1) Commutativity characterization for pointed fusion rings & concrete witnesses
    (∀ G : FinGroup, IsCommutative (groupFusionRing G) ↔ IsAbelian G) ∧
    (∃ G : FinGroup, ¬ IsCommutative (groupFusionRing G)) ∧
    (∃ R : FusionRing, R.rank = 3 ∧ IsCommutative R ∧
      ∃ i : Fin R.rank, R.N i i R.unit = 1 ∧ R.N i i i = 1) ∧
    -- (2) Fundamental invariance laws & Pointed Obstruction Theorem
    (∀ (S : FusionCatSystem) (C D : S.Cat),
      S.MoritaEquiv C D → (IsStronglyNoncommCat S C ↔ IsStronglyNoncommCat S D)) ∧
    (∀ (S : FusionCatSystem) (R₁ R₂ : FusionRing),
      GrothendieckEquiv R₁ R₂ → (IsStronglyNoncommRing S R₁ ↔ IsStronglyNoncommRing S R₂)) ∧
    (∀ (S : FusionCatSystem) (R : FusionRing),
      IsStronglyNoncommRing S R → ¬ IsCommutative R) ∧
    (∀ (S : FusionCatSystem) (G : FinGroup) (Cvec Crep : S.Cat),
      IsCategorification S Cvec (groupFusionRing G) →
      IsCommutative (S.grothendieck Crep) →
      S.MoritaEquiv Cvec Crep →
      ¬ IsStronglyNoncommRing S (groupFusionRing G)) ∧
    -- (3) Transitive strong noncommutativity is invariant and implies strong noncommutativity
    (∀ (S : FusionCatSystem) (R₁ R₂ : FusionRing),
      CatMoritaEquivTrans S R₁ R₂ →
      (IsTransStronglyNoncommRing S R₁ ↔ IsTransStronglyNoncommRing S R₂)) ∧
    (∀ (S : FusionCatSystem) (R : FusionRing),
      IsTransStronglyNoncommRing S R → IsStronglyNoncommRing S R) ∧
    -- (4) Exact characterization of the bonus question
    (∀ S : FusionCatSystem,
      (∀ R₁ R₂ : FusionRing, CatMoritaEquivOne S R₁ R₂ →
        (IsStronglyNoncommRing S R₁ ↔ IsStronglyNoncommRing S R₂)) ↔
      (∀ R : FusionRing, IsStronglyNoncommRing S R ↔ IsTransStronglyNoncommRing S R)) ∧
    -- (5) Concrete separation: non-invariance, non-transitivity, and strict separation
    (∃ (S : FusionCatSystem) (R₁ R₂ R₃ : FusionRing) (C₂a C₂b : S.Cat),
      ¬ IsCommutative R₁ ∧ ¬ IsCommutative R₂ ∧ IsCommutative R₃ ∧
      IsCategorification S C₂a R₂ ∧ IsStronglyNoncommCat S C₂a ∧
      IsCategorification S C₂b R₂ ∧ ¬ IsStronglyNoncommCat S C₂b ∧
      IsStronglyNoncommRing S R₁ ∧ ¬ IsStronglyNoncommRing S R₂ ∧
      ¬ IsTransStronglyNoncommRing S R₁ ∧
      CatMoritaEquivOne S R₁ R₂ ∧ CatMoritaEquivOne S R₂ R₃ ∧
      ¬ CatMoritaEquivOne S R₁ R₃) := by
  sorry

end OMA.S_mo_423490
