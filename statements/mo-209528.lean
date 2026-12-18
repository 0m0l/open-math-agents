import Mathlib.Logic.Equiv.Defs

/-!
# MathOverflow 209528: Noncommutative fusion categories and based rings

Determines the smallest rank admitting a noncommutative unital based ring (fusion ring)
and a noncommutative fusion category:
- Every unital based ring (fusion ring) of rank at most 5 is commutative, hence every
  fusion category of rank at most 5 has a commutative Grothendieck ring.
- Rank 6 is the exact minimum for both: realized by the group ring `Z[S_3]` and the
  pointed fusion category `Vec_{S_3}` of finite-dimensional `S_3`-graded vector spaces.
- A non-pointed (non-group) fusion ring witness (the Fibonacci fusion ring of rank 2)
  certifies nondegeneracy of the `FusionRing` definition beyond group rings.
-/

namespace OMA.S_mo_209528

/-- Sum of a `Nat`-valued function over `Fin n`. -/
def finSum : (n : Nat) → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => finSum n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + f ⟨n, Nat.lt_succ_self n⟩

/-- A unital based ring (fusion ring) of finite rank `r` with basis indexed by `Fin r`
(EGNO, *Tensor Categories*, Definitions 3.1.1 and 3.1.7). -/
structure FusionRing (r : Nat) where
  unit : Fin r
  dual : Fin r → Fin r
  N : Fin r → Fin r → Fin r → Nat
  dual_dual : ∀ i, dual (dual i) = i
  dual_unit : dual unit = unit
  unit_left : ∀ i k, N unit i k = if i = k then 1 else 0
  unit_right : ∀ i k, N i unit k = if i = k then 1 else 0
  assoc : ∀ i j k l,
    finSum r (fun m => N i j m * N m k l) = finSum r (fun m => N j k m * N i m l)
  dual_unit_coeff : ∀ i j, N i j unit = if i = dual j then 1 else 0
  anti_inv : ∀ i j k, N (dual j) (dual i) (dual k) = N i j k

/-- A fusion ring is commutative if `b_i b_j = b_j b_i` for all basis elements `i, j`. -/
def IsCommutative {r : Nat} (R : FusionRing r) : Prop :=
  ∀ i j k, R.N i j k = R.N j i k

/-- A finite group structure on `Fin r`. -/
structure FinGroup (r : Nat) where
  one : Fin r
  mul : Fin r → Fin r → Fin r
  inv : Fin r → Fin r
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  inv_mul : ∀ a, mul (inv a) a = one
  mul_inv : ∀ a, mul a (inv a) = one

/-- The group fusion ring `Z[G]` associated to a finite group `G` on `Fin r`. -/
def groupFusionRing {r : Nat} (G : FinGroup r) : FusionRing r where
  unit := G.one
  dual := G.inv
  N i j k := if G.mul i j = k then 1 else 0
  dual_dual a := by
    have h1 : G.mul (G.inv (G.inv a)) (G.inv a) = G.one := G.inv_mul (G.inv a)
    have h2 : G.mul (G.mul (G.inv (G.inv a)) (G.inv a)) a = G.mul G.one a :=
      congrArg (fun x => G.mul x a) h1
    rw [G.mul_assoc, G.inv_mul, G.mul_one, G.one_mul] at h2
    exact h2
  dual_unit := by
    have h := G.mul_one (G.inv G.one)
    rw [G.inv_mul] at h
    exact h.symm
  unit_left i k := by rw [G.one_mul]
  unit_right i k := by rw [G.mul_one]
  assoc i j k l := by
    have hsum : ∀ (n : Nat) (f : Fin n → Nat) (p : Fin n),
        (∀ x, x ≠ p → f x = 0) → finSum n f = f p := by
      intro n
      induction n with
      | zero => intro _ p _; exact Fin.elim0 p
      | succ n ih =>
        intro f p hp
        simp only [finSum]
        by_cases hpn : p.val = n
        · have hp_eq : p = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hpn
          have hzero : ∀ (m : Nat) (g : Fin m → Nat), (∀ x, g x = 0) → finSum m g = 0 := by
            intro m
            induction m with
            | zero => intros; rfl
            | succ m ihm =>
              intro g hg
              simp only [finSum]
              rw [ihm (fun x => g ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩) (fun x => hg _), hg]
          rw [hzero n _ (fun x => hp ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩ (by
            intro heq
            have : x.val = n := (congrArg Fin.val heq).trans hpn
            exact Nat.ne_of_lt x.isLt this))]
          rw [Nat.zero_add, hp_eq]
        · have hlt : p.val < n := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp p.isLt) hpn
          have hlast : f ⟨n, Nat.lt_succ_self n⟩ = 0 := hp ⟨n, Nat.lt_succ_self n⟩ (by
            intro heq; exact hpn (congrArg Fin.val heq).symm)
          rw [hlast, Nat.add_zero]
          exact ih (fun x => f ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩) ⟨p.val, hlt⟩ (fun x hx => by
            apply hp
            intro heq
            apply hx
            exact Fin.ext (show x.val = p.val from congrArg Fin.val heq))
    rw [hsum r _ (G.mul i j) (fun x hx => by simp [Ne.symm hx])]
    rw [hsum r _ (G.mul j k) (fun x hx => by simp [Ne.symm hx])]
    simp [G.mul_assoc]
  dual_unit_coeff i j := by
    by_cases h : i = G.inv j
    · subst h; simp [G.inv_mul]
    · simp only [h, ↓reduceIte]
      by_cases hm : G.mul i j = G.one
      · exfalso; apply h
        have h1 : G.mul (G.mul i j) (G.inv j) = G.mul G.one (G.inv j) :=
          congrArg (fun x => G.mul x (G.inv j)) hm
        rw [G.mul_assoc, G.mul_inv, G.mul_one, G.one_mul] at h1
        exact h1
      · simp [hm]
  anti_inv i j k := by
    have hinv_mul : ∀ a b, G.inv (G.mul a b) = G.mul (G.inv b) (G.inv a) := by
      intro a b
      have h1 : G.mul (G.mul (G.inv b) (G.inv a)) (G.mul a b) = G.one := by
        rw [G.mul_assoc, ← G.mul_assoc (G.inv a) a b, G.inv_mul, G.one_mul, G.inv_mul]
      have h2 := congrArg (fun x => G.mul x (G.inv (G.mul a b))) h1
      rw [G.mul_assoc, G.mul_inv, G.mul_one, G.one_mul] at h2
      exact h2.symm
    have hinv_inj : ∀ a b, G.inv a = G.inv b → a = b := by
      intro a b hab
      have h1 : G.mul (G.inv a) a = G.mul (G.inv b) a := congrArg (fun x => G.mul x a) hab
      rw [G.inv_mul] at h1
      have h2 := congrArg (fun x => G.mul b x) h1
      rw [G.mul_one, ← G.mul_assoc, G.mul_inv, G.one_mul] at h2
      exact h2.symm
    by_cases h : G.mul i j = k
    · subst h
      rw [hinv_mul]
      simp
    · simp only [h, ↓reduceIte]
      by_cases h2 : G.mul (G.inv j) (G.inv i) = G.inv k
      · exfalso; apply h
        apply hinv_inj
        rw [hinv_mul]
        exact h2
      · simp [h2]

/-- Simple object in the pointed fusion category `Vec_G` of finite-dimensional `G`-graded
vector spaces, represented by its graded dimension vector `Fin r → Nat`. -/
def simpleObj {r : Nat} (g : Fin r) : Fin r → Nat :=
  fun x => if x = g then 1 else 0

/-- Tensor product of graded dimension vectors in `Vec_G`:
`(V ⊗ W)_g = ∑_{h₁ · h₂ = g} V_{h₁} · W_{h₂}`. -/
def tensorObj {r : Nat} (G : FinGroup r) (V W : Fin r → Nat) : Fin r → Nat :=
  fun g => finSum r (fun h1 => finSum r (fun h2 => if G.mul h1 h2 = g then V h1 * W h2 else 0))

/-- The smallest rank admitting a noncommutative unital based ring (fusion ring) or a
noncommutative fusion category is 6:
1. Every fusion ring of rank at most 5 is commutative.
2. There exists a finite group `G` of order 6 (namely `S_3`) whose group fusion ring
   `Z[G]` is noncommutative and whose pointed fusion category `Vec_G` has simple objects
   with non-isomorphic tensor products `k_a ⊗ k_b ≇ k_b ⊗ k_a`.
3. Nondegeneracy witness: there exists a non-pointed fusion ring of rank 2 (Fibonacci)
   with total product multiplicity at least 2. -/
theorem main :
    (∀ (r : Nat), r ≤ 5 → ∀ (R : FusionRing r), IsCommutative R) ∧
    (∃ (G : FinGroup 6),
      ¬ IsCommutative (groupFusionRing G) ∧
      ∃ (a b : Fin 6),
        tensorObj G (simpleObj a) (simpleObj b) ≠ tensorObj G (simpleObj b) (simpleObj a)) ∧
    (∃ (R : FusionRing 2), ∃ (i j : Fin 2), finSum 2 (fun k => R.N i j k) ≥ 2) := by
  sorry

end OMA.S_mo_209528
