import Mathlib.Logic.Equiv.Defs

namespace OMA.S_mo_409279

/-!
# MathOverflow 409279: Decomposition of primes in cyclotomic extensions and their ramifications

Let `p` be a prime (in fact any integer `p ≥ 2`), `L / K` a degree-`p` Galois extension
in which `p` splits completely, and `K_∞ = ⋃ K_n`, `L_∞ = ⋃ L_n` the cyclotomic
`ℤ_p`-extensions of `K` and `L`.

We model the compatible tower of finite Galois groups `G_n = Gal(L_n / K)` together with
the normal subgroups `H_n = Gal(L_n / L)` (of order `p^n`), `N_n = Gal(L_n / K_n)` (of order `p`),
the decomposition group `D_n`, and the inertia group `I_n ≤ D_n` at a prime above `v_i`.

The two hypotheses of the problem are:
- `SplitsInL`: `v_i` splits completely in `L / K` (`D_n ≤ H_n`), and
- `TotallyRamInKInf`: `v_i` is totally ramified in `K_n / K` (`G_n = I_n · N_n`).

Main theorem `main` establishes all three questions of MathOverflow 409279 plus sharp witnesses:
1. **Ramification indices**: `I_n = D_n = H_n`, so at every finite layer `n`,
   `f_{j,v_i,n} = |I_n ∩ H_n| = p^n = e_{v_i,n}`, and the relative ramification index
   `e(𝔊_{j,v_i,n} / 𝔓_{v_i,n}) = |I_n ∩ N_n| = 1`.
2. **Splitting of `𝔓_{v_i}` in `L_n` and `L_∞`**: the canonical map `b ↦ b D_n` is a bijection
   from `N_n` (of size `p`) onto the coset space `G_n / D_n` of primes above `v_i` in `L_n`,
   and evaluation at layer `0` is a bijection from the inverse-limit prime set `InvLimPrimes`
   of `L_∞` onto `G_0 / D_0` (and canonically onto `N_0` of size `p`).
3. **Local extension and `p`-cohomological dimension**: the local Galois group `D_n ∩ N_n`
   is trivial (so `[L_{n,𝔊} : K_{n,𝔓}] = 1` and `L_{∞,𝔊} = K_{∞,𝔓}`), while the local degree
   tower `|D_n| = p^n` annihilates every `p`-primary Brauer class `(k, a)` at layer `n = k`
   (unlike any single finite layer where `p`-torsion Brauer classes survive), explaining why
   `cd_p(G_{L_{∞,𝔊}}) = cd_p(G_{K_{∞,𝔓}}) = 1`.
4. **Non-degenerate positive and negative witnesses**: for every `p ≥ 2`, an explicit split
   cyclotomic tower satisfies all hypotheses and conclusions, while an explicit inert tower
   (dropping `SplitsInL`) has non-trivial local degree `|D_n ∩ N_n| = p` and only `1` prime
   above `𝔓_{v_i}`.
-/

/-- A finite group equipped with an explicit carrier bijection to `Fin card`. -/
structure FinGroup where
  Carrier : Type
  card : Nat
  toFin : Equiv Carrier (Fin card)
  one : Carrier
  mul : Carrier → Carrier → Carrier
  inv : Carrier → Carrier
  mul_assoc : ∀ a b c : Carrier, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a : Carrier, mul one a = a
  mul_one : ∀ a : Carrier, mul a one = a
  mul_left_inv : ∀ a : Carrier, mul (inv a) a = one
  mul_right_inv : ∀ a : Carrier, mul a (inv a) = one

/-- A decidable subgroup of a finite group `G`. -/
structure Subgrp (G : FinGroup) where
  mem : G.Carrier → Bool
  one_mem : mem G.one = true
  mul_mem : ∀ a b : G.Carrier, mem a = true → mem b = true → mem (G.mul a b) = true
  inv_mem : ∀ a : G.Carrier, mem a = true → mem (G.inv a) = true

/-- Count of indices `i < k` satisfying a boolean predicate on `Fin n`. -/
def countFinPred {n : Nat} (P : Fin n → Bool) : (k : Nat) → k ≤ n → Nat
  | 0, _ => 0
  | k + 1, hk =>
    countFinPred P k (Nat.le_of_succ_le hk) + (if P ⟨k, hk⟩ then 1 else 0)

/-- Cardinality of a subgroup `H ≤ G`. -/
def subgrpCard (G : FinGroup) (H : Subgrp G) : Nat :=
  countFinPred (fun i : Fin G.card => H.mem (G.toFin.invFun i)) G.card (Nat.le_refl G.card)

/-- Normality of a subgroup `H ≤ G`. -/
def IsNormal (G : FinGroup) (H : Subgrp G) : Prop :=
  ∀ g h : G.Carrier, H.mem h = true → H.mem (G.mul (G.mul g h) (G.inv g)) = true

/-- Intersection of two subgroups of `G`. -/
def interSubgrp (G : FinGroup) (A B : Subgrp G) : Subgrp G where
  mem x := A.mem x && B.mem x
  one_mem := by rw [A.one_mem, B.one_mem]; rfl
  mul_mem a b ha hb := by
    cases hA : A.mem a <;> cases hB : B.mem a <;>
    cases hA' : A.mem b <;> cases hB' : B.mem b
    all_goals try (simp [hA, hB] at ha)
    all_goals try (simp [hA', hB'] at hb)
    rw [A.mul_mem a b hA hA', B.mul_mem a b hB hB']
    rfl
  inv_mem a ha := by
    cases hA : A.mem a <;> cases hB : B.mem a
    all_goals try (simp [hA, hB] at ha)
    rw [A.inv_mem a hA, B.inv_mem a hB]
    rfl

/-- Product coverage `G = A · B` for two subgroups `A, B ≤ G`. -/
def ProdCovers (G : FinGroup) (A B : Subgrp G) : Prop :=
  ∀ g : G.Carrier, ∃ a b : G.Carrier, A.mem a = true ∧ B.mem b = true ∧ g = G.mul a b

/-- Group homomorphism between finite groups. -/
structure FinGroupHom (G1 G2 : FinGroup) where
  toFun : G1.Carrier → G2.Carrier
  map_mul : ∀ a b : G1.Carrier, toFun (G1.mul a b) = G2.mul (toFun a) (toFun b)

/-- Surjectivity of a group homomorphism. -/
def IsSurj {G1 G2 : FinGroup} (f : FinGroupHom G1 G2) : Prop :=
  ∀ y : G2.Carrier, ∃ x : G1.Carrier, f.toFun x = y

/-- Left coset equivalence relation `a ~ b ↔ a⁻¹ b ∈ D` representing primes in `G / D`. -/
def cosetSetoid (G : FinGroup) (D : Subgrp G) : Setoid G.Carrier where
  r a b := D.mem (G.mul (G.inv a) b) = true
  iseqv :=
    { refl := fun a => by
        rw [G.mul_left_inv]
        exact D.one_mem
      symm := fun {a b} hab => by
        have hinv := D.inv_mem _ hab
        have h1 : G.mul (G.mul (G.inv a) b) (G.mul (G.inv b) a) = G.one := by
          rw [G.mul_assoc, ← G.mul_assoc b (G.inv b) a, G.mul_right_inv, G.one_mul, G.mul_left_inv]
        have h4 : G.mul (G.inv (G.mul (G.inv a) b)) (G.mul (G.mul (G.inv a) b) (G.mul (G.inv b) a)) =
            G.mul (G.inv (G.mul (G.inv a) b)) G.one :=
          congrArg (G.mul (G.inv (G.mul (G.inv a) b))) h1
        rw [← G.mul_assoc, G.mul_left_inv, G.one_mul, G.mul_one] at h4
        rw [h4]
        exact hinv
      trans := fun {a b c} hab hbc => by
        have hmul := D.mul_mem _ _ hab hbc
        have heq : G.mul (G.mul (G.inv a) b) (G.mul (G.inv b) c) = G.mul (G.inv a) c := by
          rw [G.mul_assoc, ← G.mul_assoc b (G.inv b) c, G.mul_right_inv, G.one_mul]
        rw [← heq]
        exact hmul }

/-- Left coset space `G / D`, indexing the primes of `L_n` lying over `v_i`. -/
def CosetSpace (G : FinGroup) (D : Subgrp G) : Type :=
  Quotient (cosetSetoid G D)

/-- Canonical map `b ↦ b D` from elements of `N` to the coset space `G / D`. -/
def canonicalSplitMap (G : FinGroup) (N D : Subgrp G) :
    { x : G.Carrier // N.mem x = true } → CosetSpace G D :=
  fun x => Quotient.mk (cosetSetoid G D) x.val

/-- Map on coset spaces induced by a homomorphism `f : G1 → G2` mapping `D1` into `D2`. -/
def inducedCosetMap {G1 G2 : FinGroup} {D1 : Subgrp G1} {D2 : Subgrp G2}
    (f : FinGroupHom G1 G2)
    (hD : ∀ x : G1.Carrier, D1.mem x = true → D2.mem (f.toFun x) = true) :
    CosetSpace G1 D1 → CosetSpace G2 D2 :=
  Quotient.lift (fun a => Quotient.mk (cosetSetoid G2 D2) (f.toFun a)) (fun a b hab => by
    apply Quotient.sound
    have hmap1 : f.toFun G1.one = G2.one := by
      have h1 := f.map_mul G1.one G1.one
      rw [G1.one_mul] at h1
      have h2 : G2.mul (G2.inv (f.toFun G1.one)) (f.toFun G1.one) =
          G2.mul (G2.inv (f.toFun G1.one)) (G2.mul (f.toFun G1.one) (f.toFun G1.one)) :=
        congrArg (G2.mul (G2.inv (f.toFun G1.one))) h1
      rw [← G2.mul_assoc, G2.mul_left_inv, G2.one_mul] at h2
      exact h2.symm
    have hmap_inv : f.toFun (G1.inv a) = G2.inv (f.toFun a) := by
      have h1 := f.map_mul (G1.inv a) a
      rw [G1.mul_left_inv, hmap1] at h1
      have h2 : G2.mul G2.one (G2.inv (f.toFun a)) =
          G2.mul (G2.mul (f.toFun (G1.inv a)) (f.toFun a)) (G2.inv (f.toFun a)) :=
        congrArg (fun z => G2.mul z (G2.inv (f.toFun a))) h1
      rw [G2.mul_assoc, G2.mul_right_inv, G2.mul_one, G2.one_mul] at h2
      exact h2.symm
    have hmul := f.map_mul (G1.inv a) b
    rw [hmap_inv] at hmul
    change D2.mem (G2.mul (G2.inv (f.toFun a)) (f.toFun b)) = true
    rw [← hmul]
    exact hD _ hab)

/-- A compatible cyclotomic Galois diamond tower `G_n = Gal(L_n / K)` with normal subgroups
`H_n = Gal(L_n / L)` (order `p^n`), `N_n = Gal(L_n / K_n)` (order `p`), decomposition group `D_n`,
and inertia group `I_n ≤ D_n`. -/
structure CycloDiamondTower (p : Nat) where
  p_ge_two : 2 ≤ p
  G : Nat → FinGroup
  G_card : ∀ n : Nat, (G n).card = p ^ (n + 1)
  H : ∀ n : Nat, Subgrp (G n)
  H_normal : ∀ n : Nat, IsNormal (G n) (H n)
  H_card : ∀ n : Nat, subgrpCard (G n) (H n) = p ^ n
  N : ∀ n : Nat, Subgrp (G n)
  N_normal : ∀ n : Nat, IsNormal (G n) (N n)
  N_card : ∀ n : Nat, subgrpCard (G n) (N n) = p
  D : ∀ n : Nat, Subgrp (G n)
  I : ∀ n : Nat, Subgrp (G n)
  I_le_D : ∀ n : Nat, ∀ x : (G n).Carrier, (I n).mem x = true → (D n).mem x = true
  proj : ∀ n : Nat, FinGroupHom (G (n + 1)) (G n)
  proj_surj : ∀ n : Nat, IsSurj (proj n)
  proj_maps_H : ∀ n : Nat, ∀ x, (H (n + 1)).mem x = true → (H n).mem ((proj n).toFun x) = true
  proj_maps_N : ∀ n : Nat, ∀ x, (N (n + 1)).mem x = true → (N n).mem ((proj n).toFun x) = true
  proj_N_inj : ∀ n : Nat, ∀ x y,
    (N (n + 1)).mem x = true → (N (n + 1)).mem y = true →
    (proj n).toFun x = (proj n).toFun y → x = y
  proj_maps_D : ∀ n : Nat, ∀ x, (D (n + 1)).mem x = true → (D n).mem ((proj n).toFun x) = true
  proj_D_surj : ∀ n : Nat, ∀ y, (D n).mem y = true →
    ∃ x, (D (n + 1)).mem x = true ∧ (proj n).toFun x = y

/-- Hypothesis (A): `v_i` splits completely in `L / K` (`D_n ≤ H_n`). -/
def SplitsInL {p : Nat} (T : CycloDiamondTower p) : Prop :=
  ∀ n : Nat, ∀ x : (T.G n).Carrier, (T.D n).mem x = true → (T.H n).mem x = true

/-- Hypothesis (B): `v_i` is totally ramified in `K_n / K` (`G_n = I_n · N_n`). -/
def TotallyRamInKInf {p : Nat} (T : CycloDiamondTower p) : Prop :=
  ∀ n : Nat, ProdCovers (T.G n) (T.I n) (T.N n)

/-- Compatible sequences of primes in `L_∞` lying over `v_i`, i.e., `varprojlim (G_n / D_n)`. -/
structure InvLimPrimes {p : Nat} (T : CycloDiamondTower p) where
  seq : ∀ n : Nat, CosetSpace (T.G n) (T.D n)
  compat : ∀ n : Nat, inducedCosetMap (T.proj n) (T.proj_maps_D n) (seq (n + 1)) = seq n

/-- Canonical projection from `InvLimPrimes T` to the base layer `G_0 / D_0`. -/
def evalAtZero {p : Nat} (T : CycloDiamondTower p) :
    InvLimPrimes T → CosetSpace (T.G 0) (T.D 0) :=
  fun s => s.seq 0

/-- A `p`-primary Brauer class `a / p^k mod 1` in `Br(K_0)[p^∞] ≅ ℚ_p / ℤ_p`,
which is trivial iff `p^k ∣ a` and transforms under local restriction of degree `d`
by `a ↦ a * d`. -/
def brauerTrivial (p k a : Nat) : Prop :=
  p ^ k ∣ a

theorem main :
    -- Part 1: Ramification indices and squeezing I_n = D_n = H_n
    (∀ (p : Nat) (T : CycloDiamondTower p),
      SplitsInL T → TotallyRamInKInf T →
      ∀ n : Nat,
        (∀ x : (T.G n).Carrier, (T.I n).mem x = (T.H n).mem x) ∧
        (∀ x : (T.G n).Carrier, (T.D n).mem x = (T.H n).mem x) ∧
        subgrpCard (T.G n) (interSubgrp (T.G n) (T.I n) (T.H n)) = p ^ n ∧
        subgrpCard (T.G n) (interSubgrp (T.G n) (T.I n) (T.N n)) = 1) ∧
    -- Part 2: Complete splitting of P_{v_i} into p primes in L_n and in L_∞ (canonical bijections)
    (∀ (p : Nat) (T : CycloDiamondTower p),
      SplitsInL T → TotallyRamInKInf T →
      (∀ n : Nat,
        ∃ e : Equiv { x : (T.G n).Carrier // (T.N n).mem x = true }
          (CosetSpace (T.G n) (T.D n)),
          ∀ x, e.toFun x = canonicalSplitMap (T.G n) (T.N n) (T.D n) x) ∧
      (∃ e0 : Equiv (InvLimPrimes T) (CosetSpace (T.G 0) (T.D 0)),
        ∀ s, e0.toFun s = evalAtZero T s)) ∧
    -- Part 3: Trivial local extension and Brauer p-torsion vanishing (cd_p = 1 mechanism)
    (∀ (p : Nat) (T : CycloDiamondTower p),
      SplitsInL T → TotallyRamInKInf T →
      (∀ n : Nat,
        subgrpCard (T.G n) (interSubgrp (T.G n) (T.D n) (T.N n)) = 1 ∧
        ∀ x : (T.G n).Carrier,
          (interSubgrp (T.G n) (T.D n) (T.N n)).mem x = true → x = (T.G n).one) ∧
      (∀ k a : Nat, ∃ n : Nat,
        brauerTrivial p k (a * subgrpCard (T.G n) (T.D n))) ∧
      (¬ brauerTrivial p 1 1)) ∧
    -- Part 4: Explicit positive witness (split tower) and negative witness (inert tower) for all p ≥ 2
    (∀ p : Nat, 2 ≤ p →
      (∃ T_split : CycloDiamondTower p,
        SplitsInL T_split ∧ TotallyRamInKInf T_split) ∧
      (∃ T_inert : CycloDiamondTower p,
        TotallyRamInKInf T_inert ∧ ¬ SplitsInL T_inert ∧
        (∀ n : Nat,
          subgrpCard (T_inert.G n) (interSubgrp (T_inert.G n) (T_inert.D n) (T_inert.N n)) = p) ∧
        (∀ n : Nat, ∀ c1 c2 : CosetSpace (T_inert.G n) (T_inert.D n), c1 = c2))) := by
  sorry

end OMA.S_mo_409279
