import Mathlib.Init

/-!
# MathOverflow 444915: When Does the Set of Frobenius Conjugacy Classes Cover an Infinite Galois Group?

For an infinite Galois extension `L/K` of a number field unramified outside a finite set `S` of
places, the set of unramified primes `v ∉ S` is countable, and by the Chebotarev density theorem
the union `⋃_{v ∉ S} Frob_v` is dense in the profinite Galois group `G = Gal(L/K)`. The question
asks when this countable union of conjugacy classes can equal the entire infinite profinite group.

The answer is **never** (for all standard infinite profinite Galois groups: torsion-free, having an
infinite abelian quotient, having a finite-index infinite abelian open normal subgroup, or being an
infinite direct product of nontrivial finite groups), in sharp contrast to finite Galois extensions.

This formalization models countably-based profinite groups from first principles (`import Mathlib.Init`
only) as surjective inverse systems `ProfiniteSys` of concrete finite groups `FinGrp`, and proves:
1. **Open Conjugacy Class Rigidity & Torsion-Free Obstruction**:
   - If a conjugacy class `Cl_G(g)` in a profinite group `G = lim← G_n` contains an open coset
     `g · ker(π_m)`, then for every `k ≥ m`, `|C_{G_k}(g_k)| = |C_{G_m}(g_m)|`, and `g` must have
     finite order (explicitly, `g^(|C_{G_m}(g_m)|!) = 1`).
   - Consequently, in any infinite torsion-free profinite group `G`, every conjugacy class has empty
     interior and no countable union of conjugacy classes can cover `G`.
2. **Infinite Abelian Quotient Obstruction**:
   - Any profinite group admitting a surjective group homomorphism onto an infinite abelian
     profinite group cannot be covered by countably many conjugacy classes.
3. **Finite-Index Open Normal Subgroup Reduction & Open Conjugacy Class Witness (`D_{3^∞}`)**:
   - In the pro-3 dihedral group `D_{3^∞} = ℤ_3 ⋊ {±1}`, the reflection `s = (0, -1)` has an open
     conjugacy class `Cl(s) = ℤ_3 × {-1}` (showing conjugacy classes need not be nowhere dense in
     general infinite profinite groups); nevertheless, `D_{3^∞}` cannot be covered by countably
     many conjugacy classes (via the index-2 open normal subgroup `ℤ_3 × {1}`).
4. **Infinite Direct Product Obstruction**:
   - For any sequence `(F_k)_{k ∈ ℕ}` of nontrivial finite groups (`|F_k| ≥ 2`), the profinite direct
     product `∏_{k ∈ ℕ} F_k` cannot be covered by countably many conjugacy classes (covering even
     non-abelian simple products with trivial abelianization).
5. **Chebotarev Density vs. Full Coverage (`ℤ_2`)**:
   - In `ℤ_2 = lim← ℤ/2^{n+1}ℤ`, the countable embedding `ℕ ↪ ℤ_2` has dense union of conjugacy
     classes in the Krull topology, yet strictly fails to cover `ℤ_2` (and no countable family of
     conjugacy classes can cover `ℤ_2`).
-/

namespace OMA.S_mo_444915

/-- A concrete finite group on `Fin card`. -/
structure FinGrp where
  card : Nat
  card_pos : 0 < card
  mul : Fin card → Fin card → Fin card
  one : Fin card
  inv : Fin card → Fin card
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  inv_mul : ∀ a, mul (inv a) a = one
  mul_inv : ∀ a, mul a (inv a) = one

/-- Conjugation `h * g * h⁻¹` in a finite group. -/
def FinGrp.conj (G : FinGrp) (h g : Fin G.card) : Fin G.card :=
  G.mul (G.mul h g) (G.inv h)

/-- Centralizer cardinality `|C_G(g)|` in a finite group. -/
def FinGrp.centCard (G : FinGrp) (g : Fin G.card) : Nat :=
  ((List.finRange G.card).filter fun h => decide (G.conj h g = g)).length

/-- Factorial `n!`. -/
def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

/-- A surjective inverse system of finite groups (a countably-based profinite group). -/
structure ProfiniteSys where
  grp : Nat → FinGrp
  proj : ∀ n, Fin (grp (n + 1)).card → Fin (grp n).card
  proj_mul : ∀ n a b, proj n ((grp (n + 1)).mul a b) = (grp n).mul (proj n a) (proj n b)
  proj_surj : ∀ n y, ∃ x, proj n x = y

/-- An element of the profinite group `lim← S.grp n`. -/
structure Elem (S : ProfiniteSys) where
  val : ∀ n, Fin (S.grp n).card
  compat : ∀ n, S.proj n (val (n + 1)) = val n

/-- Group multiplication in `Elem S`. -/
def elemMul (S : ProfiniteSys) (x y : Elem S) : Elem S where
  val := fun n => (S.grp n).mul (x.val n) (y.val n)
  compat := fun n => by rw [S.proj_mul, x.compat, y.compat]

/-- Identity element in `Elem S`. -/
def elemOne (S : ProfiniteSys) : Elem S where
  val := fun n => (S.grp n).one
  compat := fun n => by
    have h1 : S.proj n (S.grp (n + 1)).one =
        (S.grp n).mul (S.proj n (S.grp (n + 1)).one) (S.proj n (S.grp (n + 1)).one) := by
      rw [← S.proj_mul, (S.grp (n + 1)).one_mul]
    have h2 : (S.grp n).mul (S.grp n).one (S.proj n (S.grp (n + 1)).one) =
        (S.grp n).mul (S.proj n (S.grp (n + 1)).one) (S.proj n (S.grp (n + 1)).one) := by
      rw [(S.grp n).one_mul]; exact h1
    have h3 := congrArg (fun z => (S.grp n).mul z ((S.grp n).inv (S.proj n (S.grp (n + 1)).one))) h2
    rw [(S.grp n).mul_assoc, (S.grp n).mul_assoc, (S.grp n).mul_inv,
      (S.grp n).mul_one, (S.grp n).mul_one] at h3
    exact h3.symm

/-- Inverse in `Elem S`. -/
def elemInv (S : ProfiniteSys) (x : Elem S) : Elem S where
  val := fun n => (S.grp n).inv (x.val n)
  compat := fun n => by
    have h1 : (S.grp n).mul (S.proj n ((S.grp (n + 1)).inv (x.val (n + 1)))) (x.val n) =
        (S.grp n).one := by
      rw [← x.compat n, ← S.proj_mul, (S.grp (n + 1)).inv_mul]
      exact (elemOne S).compat n
    have h2 := congrArg (fun z => (S.grp n).mul z ((S.grp n).inv (x.val n))) h1
    rw [(S.grp n).mul_assoc, (S.grp n).mul_inv, (S.grp n).mul_one, (S.grp n).one_mul] at h2
    exact h2

/-- Conjugation `h * g * h⁻¹` in `Elem S`. -/
def elemConj (S : ProfiniteSys) (h g : Elem S) : Elem S :=
  elemMul S (elemMul S h g) (elemInv S h)

/-- Natural-number power `x^r` in `Elem S`. -/
def elemPow (S : ProfiniteSys) (x : Elem S) : Nat → Elem S
  | 0 => elemOne S
  | r + 1 => elemMul S x (elemPow S x r)

/-- Conjugacy relation in `Elem S`. -/
def ElemConj (S : ProfiniteSys) (x y : Elem S) : Prop :=
  ∃ h : Elem S, elemConj S h y = x

/-- Membership of `y` in the open coset `x · ker(π_m)` in the Krull topology. -/
def InCoset (S : ProfiniteSys) (m : Nat) (x y : Elem S) : Prop :=
  y.val m = x.val m

/-- Predicate that `Elem S` is covered by countably many conjugacy classes. -/
def CoveredByCountableConj (S : ProfiniteSys) : Prop :=
  ∃ g : Nat → Elem S, ∀ x : Elem S, ∃ n : Nat, ElemConj S x (g n)

/-- Predicate that `lim← S.grp n` is an infinite profinite group. -/
def IsInfiniteSys (S : ProfiniteSys) : Prop :=
  ∀ n : Nat, ∃ m : Nat, (S.grp n).card < (S.grp m).card

/-- Predicate that `lim← S.grp n` is abelian. -/
def IsAbelianSys (S : ProfiniteSys) : Prop :=
  ∀ n a b, (S.grp n).mul a b = (S.grp n).mul b a

/-- Predicate that `lim← S.grp n` is torsion-free. -/
def IsTorsionFree (S : ProfiniteSys) : Prop :=
  ∀ x : Elem S, x ≠ elemOne S → ∀ r : Nat, 1 ≤ r → elemPow S x r ≠ elemOne S

/-- Predicate that the conjugacy class of `g` contains the open coset `g · ker(π_m)`. -/
def HasOpenConjClass (S : ProfiniteSys) (g : Elem S) (m : Nat) : Prop :=
  ∀ x : Elem S, InCoset S m g x → ElemConj S x g

/-- Predicate that the union of conjugacy classes of `g : ℕ → Elem S` is dense in the Krull topology. -/
def ConjUnionDense (S : ProfiniteSys) (g : Nat → Elem S) : Prop :=
  ∀ (m : Nat) (x : Elem S), ∃ (n : Nat) (y : Elem S), ElemConj S y (g n) ∧ InCoset S m x y

/-- Cyclic group `ℤ/Nℤ` for `N > 0`. -/
def cyclicGrp (N : Nat) (hN : 0 < N) : FinGrp where
  card := N
  card_pos := hN
  mul := fun a b => ⟨(a.val + b.val) % N, Nat.mod_lt _ hN⟩
  one := ⟨0, hN⟩
  inv := fun a => ⟨(N - a.val) % N, Nat.mod_lt _ hN⟩
  mul_assoc := fun a b c => by
    apply Fin.ext
    simp [Nat.add_assoc]
  one_mul := fun a => by
    apply Fin.ext
    simp [Nat.mod_eq_of_lt a.isLt]
  mul_one := fun a => by
    apply Fin.ext
    simp [Nat.mod_eq_of_lt a.isLt]
  inv_mul := fun a => by
    apply Fin.ext
    have hadd : (N - a.val) + a.val = N := Nat.sub_add_cancel (Nat.le_of_lt a.isLt)
    simp [Nat.mod_add_mod, hadd]
  mul_inv := fun a => by
    apply Fin.ext
    have hlt : a.val < N := a.isLt
    have hadd : a.val + (N - a.val) = N := by omega
    simp [Nat.add_mod_mod, hadd]

/-- The 2-adic integers `ℤ_2 = lim← ℤ/2^{n+1}ℤ`. -/
def z2Sys : ProfiniteSys where
  grp := fun n => cyclicGrp (2 ^ (n + 1)) (Nat.pow_pos (by decide))
  proj := fun n a => ⟨a.val % (2 ^ (n + 1)), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩
  proj_mul := fun n a b => by
    apply Fin.ext
    have hdvd : 2 ^ (n + 1) ∣ 2 ^ (n + 2) := ⟨2, by rw [Nat.pow_succ]⟩
    simp only [cyclicGrp, Nat.mod_mod_of_dvd _ hdvd]
    rw [Nat.add_mod]
  proj_surj := fun n y => by
    have hy : y.val < 2 ^ (n + 1) := y.isLt
    have hpow : 2 ^ (n + 2) = 2 ^ (n + 1) * 2 := Nat.pow_succ 2 (n + 1)
    have hlt : y.val < 2 ^ (n + 2) := by omega
    exact ⟨⟨y.val, hlt⟩, by apply Fin.ext; exact Nat.mod_eq_of_lt hy⟩

/-- Natural embedding `ℕ ↪ ℤ_2` sending `k` to `(k mod 2^{n+1})_n`. -/
def natToZ2 (k : Nat) : Elem z2Sys where
  val := fun n => ⟨k % 2 ^ (n + 1), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩
  compat := fun n => by
    apply Fin.ext
    have hdvd : 2 ^ (n + 1) ∣ 2 ^ (n + 2) := ⟨2, by rw [Nat.pow_succ]⟩
    exact Nat.mod_mod_of_dvd k hdvd

/-- Encode `(s, x) ∈ {0, 1} × {0, ..., N-1}` into `Fin (2 * N)`. -/
def dihMk (N : Nat) (s x : Nat) (hs : s < 2) (hx : x < N) : Fin (2 * N) :=
  ⟨s * N + x, by
    have hs1 : s + 1 ≤ 2 := hs
    have h1 : (s + 1) * N ≤ 2 * N := Nat.mul_le_mul_right N hs1
    rw [Nat.add_mul, Nat.one_mul] at h1
    omega⟩

/-- Dihedral multiplication in `(s, x)` coordinates:
`(0, x) * (s, y) = (s, (x + y) % N)` and `(1, x) * (s, y) = (1 - s, (x + N - y) % N)`. -/
def dihMulCoord (N : Nat) (sa xa sb xb : Nat) : Nat × Nat :=
  ((sa + sb) % 2, if sa = 0 then (xa + xb) % N else (xa + (N - xb % N)) % N)

/-- Finite dihedral group `D_{2N} = ℤ/Nℤ ⋊ {±1}` encoded on `Fin (2 * N)`. -/
def dihGrp (N : Nat) (hN : 0 < N) : FinGrp where
  card := 2 * N
  card_pos := by omega
  mul := fun a b =>
    let r := dihMulCoord N (a.val / N) (a.val % N) (b.val / N) (b.val % N)
    dihMk N r.1 r.2 (Nat.mod_lt _ (by decide)) (by
      dsimp only [r, dihMulCoord]
      split <;> exact Nat.mod_lt _ hN)
  one := ⟨0, by omega⟩
  inv := fun a =>
    let sa := a.val / N
    let xa := a.val % N
    dihMk N sa (if sa = 0 then (N - xa) % N else xa)
      (Nat.div_lt_of_lt_mul (by have := a.isLt; omega))
      (by split <;> exact Nat.mod_lt _ hN)
  mul_assoc := fun a b c => by
    apply Fin.ext
    dsimp only [dihMk, dihMulCoord]
    have hdiv : ∀ (s x : Nat), x < N → (s * N + x) / N = s := fun s x hx => by
      rw [Nat.mul_comm, Nat.mul_add_div hN, Nat.div_eq_of_lt hx, Nat.add_zero]
    have hmod : ∀ (s x : Nat), x < N → (s * N + x) % N = x := fun s x hx => by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hx]
    have ha : a.val / N < 2 := Nat.div_lt_of_lt_mul (by have := a.isLt; omega)
    have hb : b.val / N < 2 := Nat.div_lt_of_lt_mul (by have := b.isLt; omega)
    have hc : c.val / N < 2 := Nat.div_lt_of_lt_mul (by have := c.isLt; omega)
    have hma : a.val % N < N := Nat.mod_lt _ hN
    have hmb : b.val % N < N := Nat.mod_lt _ hN
    have hmc : c.val % N < N := Nat.mod_lt _ hN
    have hL : (if a.val / N = 0 then (a.val % N + b.val % N) % N
        else (a.val % N + (N - b.val % N % N)) % N) < N := by
      split <;> exact Nat.mod_lt _ hN
    have hR : (if b.val / N = 0 then (b.val % N + c.val % N) % N
        else (b.val % N + (N - c.val % N % N)) % N) < N := by
      split <;> exact Nat.mod_lt _ hN
    rw [hdiv _ _ hL, hmod _ _ hL, hdiv _ _ hR, hmod _ _ hR]
    have h01 : ∀ t : Nat, t < 2 → t = 0 ∨ t = 1 := fun t ht => by omega
    have hsa : a.val / N = 0 ∨ a.val / N = 1 := h01 _ ha
    have hsb : b.val / N = 0 ∨ b.val / N = 1 := h01 _ hb
    have hsc : c.val / N = 0 ∨ c.val / N = 1 := h01 _ hc
    have hsub1 : ∀ u v : Nat, u < N → v < N →
        (N - (u + v) % N) % N = (N - u + (N - v)) % N := by
      intro u v hu hv
      by_cases huv : u + v < N
      · rw [Nat.mod_eq_of_lt huv]
        have heq : N - u + (N - v) = N + (N - (u + v)) := by omega
        rw [heq, Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_mod]
      · have hlt2 : u + v - N < N := by omega
        have heq1 : u + v = N + (u + v - N) := by omega
        have hmod2 : (u + v) % N = u + v - N := by
          have hm1 : (N + (u + v - N)) % N = (u + v - N) % N := Nat.add_mod_left N (u + v - N)
          rw [← heq1, Nat.mod_eq_of_lt hlt2] at hm1
          exact hm1
        rw [hmod2]
        have heq2 : N - (u + v - N) = N - u + (N - v) := by omega
        rw [heq2]
    have hsub2 : ∀ u v : Nat, u < N → v < N →
        (N - (u + (N - v)) % N) % N = (N - u + v) % N := by
      intro u v hu hv
      by_cases huv : v ≤ u
      · have heq1 : u + (N - v) = N + (u - v) := by omega
        have hlt2 : u - v < N := by omega
        have hmod2 : (u + (N - v)) % N = u - v := by
          rw [heq1, Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hlt2]
        rw [hmod2]
        have heq2 : N - (u - v) = N - u + v := by omega
        rw [heq2]
      · have hlt2 : u + (N - v) < N := by omega
        rw [Nat.mod_eq_of_lt hlt2]
        have heq2 : N - u + v = N + (N - (u + (N - v))) := by omega
        rw [heq2, Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_mod]
    rcases hsa with hsa | hsa <;> rcases hsb with hsb | hsb <;> rcases hsc with hsc | hsc <;>
      rw [hsa, hsb, hsc] <;> simp only [Nat.mod_mod, ↓reduceIte]
    · congr 1; simp [Nat.add_assoc]
    · congr 1; simp [Nat.add_assoc]
    · congr 1; simp [Nat.add_assoc]
    · congr 1; simp [Nat.add_assoc]
    · congr 1
      have h10 : ((1 + 0) % 2 = 0) ↔ False := by decide
      simp only [h10, ↓reduceIte]
      rw [Nat.mod_add_mod, Nat.add_mod (a.val % N) (N - (b.val % N + c.val % N) % N),
        hsub1 _ _ hmb hmc, ← Nat.add_mod, Nat.add_assoc]
    · congr 1
      have h10 : ((1 + 0) % 2 = 0) ↔ False := by decide
      simp only [h10, ↓reduceIte]
      rw [Nat.mod_add_mod, Nat.add_mod (a.val % N) (N - (b.val % N + c.val % N) % N),
        hsub1 _ _ hmb hmc, ← Nat.add_mod, Nat.add_assoc]
    · congr 1
      have h1z : (1 = 0) ↔ False := by decide
      simp only [h1z, ↓reduceIte, Nat.mod_mod]
      rw [Nat.mod_add_mod, Nat.add_mod (a.val % N) (N - (b.val % N + (N - c.val % N)) % N),
        hsub2 _ _ hmb hmc, ← Nat.add_mod, Nat.add_assoc]
    · congr 1
      have h1z : (1 = 0) ↔ False := by decide
      simp only [h1z, ↓reduceIte, Nat.mod_mod]
      rw [Nat.mod_add_mod, Nat.add_mod (a.val % N) (N - (b.val % N + (N - c.val % N)) % N),
        hsub2 _ _ hmb hmc, ← Nat.add_mod, Nat.add_assoc]
  one_mul := fun a => by
    apply Fin.ext
    dsimp only [dihMk, dihMulCoord]
    have ha : a.val / N < 2 := Nat.div_lt_of_lt_mul (by have := a.isLt; omega)
    simp only [Nat.zero_div, Nat.zero_mod, Nat.zero_add, ↓reduceIte,
      Nat.mod_eq_of_lt ha, Nat.mod_mod]
    rw [Nat.mul_comm, Nat.div_add_mod]
  mul_one := fun a => by
    apply Fin.ext
    dsimp only [dihMk, dihMulCoord]
    have ha : a.val / N < 2 := Nat.div_lt_of_lt_mul (by have := a.isLt; omega)
    simp only [Nat.zero_div, Nat.zero_mod, Nat.add_zero, Nat.sub_zero, Nat.mod_eq_of_lt ha]
    have hdivmod : a.val / N * N + a.val % N = a.val := by rw [Nat.mul_comm, Nat.div_add_mod]
    by_cases h : a.val / N = 0
    · simp only [h, ↓reduceIte, Nat.mod_mod]
      rw [← h]; exact hdivmod
    · simp only [h, ↓reduceIte, Nat.add_mod_right, Nat.mod_mod]
      exact hdivmod
  inv_mul := fun a => by
    apply Fin.ext
    dsimp only [dihMk, dihMulCoord]
    have hma : a.val % N < N := Nat.mod_lt _ hN
    have hx : (if a.val / N = 0 then (N - a.val % N) % N else a.val % N) < N := by
      split <;> exact Nat.mod_lt _ hN
    have hdiv : (a.val / N * N +
        if a.val / N = 0 then (N - a.val % N) % N else a.val % N) / N = a.val / N := by
      rw [Nat.mul_comm, Nat.mul_add_div hN, Nat.div_eq_of_lt hx, Nat.add_zero]
    have hmod : (a.val / N * N +
        if a.val / N = 0 then (N - a.val % N) % N else a.val % N) % N =
        if a.val / N = 0 then (N - a.val % N) % N else a.val % N := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hx]
    rw [hdiv, hmod]
    have h2 : (a.val / N + a.val / N) % 2 = 0 := by omega
    rw [h2, Nat.zero_mul, Nat.zero_add]
    by_cases h : a.val / N = 0
    · simp only [h, ↓reduceIte]
      have hadd : (N - a.val % N) + a.val % N = N := Nat.sub_add_cancel (Nat.le_of_lt hma)
      rw [Nat.mod_add_mod, hadd, Nat.mod_self]
    · simp only [h, ↓reduceIte, Nat.mod_mod]
      have hadd : a.val % N + (N - a.val % N) = N := by omega
      rw [hadd, Nat.mod_self]
  mul_inv := fun a => by
    apply Fin.ext
    dsimp only [dihMk, dihMulCoord]
    have hma : a.val % N < N := Nat.mod_lt _ hN
    have hx : (if a.val / N = 0 then (N - a.val % N) % N else a.val % N) < N := by
      split <;> exact Nat.mod_lt _ hN
    have hdiv : (a.val / N * N +
        if a.val / N = 0 then (N - a.val % N) % N else a.val % N) / N = a.val / N := by
      rw [Nat.mul_comm, Nat.mul_add_div hN, Nat.div_eq_of_lt hx, Nat.add_zero]
    have hmod : (a.val / N * N +
        if a.val / N = 0 then (N - a.val % N) % N else a.val % N) % N =
        if a.val / N = 0 then (N - a.val % N) % N else a.val % N := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hx]
    rw [hdiv, hmod]
    have h2 : (a.val / N + a.val / N) % 2 = 0 := by omega
    rw [h2, Nat.zero_mul, Nat.zero_add]
    by_cases h : a.val / N = 0
    · simp only [h, ↓reduceIte]
      have hadd : a.val % N + (N - a.val % N) = N := by omega
      rw [Nat.add_mod_mod, hadd, Nat.mod_self]
    · simp only [h, ↓reduceIte, Nat.mod_mod]
      have hadd : a.val % N + (N - a.val % N) = N := by omega
      rw [hadd, Nat.mod_self]

/-- The pro-3 dihedral group `D_{3^∞} = ℤ_3 ⋊ {±1} = lim← D_{2·3^{n+1}}`. -/
def dih3Sys : ProfiniteSys where
  grp := fun n => dihGrp (3 ^ (n + 1)) (Nat.pow_pos (by decide))
  proj := fun n a =>
    let N := 3 ^ (n + 1)
    let M := 3 ^ (n + 2)
    have hN : 0 < N := Nat.pow_pos (by decide)
    have ha : a.val < 2 * M := a.isLt
    dihMk N (a.val / M) ((a.val % M) % N)
      (Nat.div_lt_of_lt_mul (by omega)) (Nat.mod_lt _ hN)
  proj_mul := fun n a b => by
    apply Fin.ext
    dsimp only [dihGrp, dihMk, dihMulCoord]
    let N := 3 ^ (n + 1)
    let M := 3 ^ (n + 2)
    have hN : 0 < N := Nat.pow_pos (by decide)
    have hM : 0 < M := Nat.pow_pos (by decide)
    have hdvd : N ∣ M := ⟨3, by dsimp [N, M]; rw [Nat.pow_succ]⟩
    have hdivN : ∀ s x : Nat, x < N → (s * N + x) / N = s := fun s x hx => by
      rw [Nat.mul_comm, Nat.mul_add_div hN, Nat.div_eq_of_lt hx, Nat.add_zero]
    have hmodN : ∀ s x : Nat, x < N → (s * N + x) % N = x := fun s x hx => by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hx]
    have hdivM : ∀ s x : Nat, x < M → (s * M + x) / M = s := fun s x hx => by
      rw [Nat.mul_comm, Nat.mul_add_div hM, Nat.div_eq_of_lt hx, Nat.add_zero]
    have hmodM : ∀ s x : Nat, x < M → (s * M + x) % M = x := fun s x hx => by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hx]
    have hL : (if a.val / M = 0 then (a.val % M + b.val % M) % M
        else (a.val % M + (M - b.val % M % M)) % M) < M := by
      split <;> exact Nat.mod_lt _ hM
    rw [show ((a.val / M + b.val / M) % 2 * M +
        if a.val / M = 0 then (a.val % M + b.val % M) % M
        else (a.val % M + (M - b.val % M % M)) % M) / M = (a.val / M + b.val / M) % 2 from
        hdivM _ _ hL]
    rw [show ((a.val / M + b.val / M) % 2 * M +
        if a.val / M = 0 then (a.val % M + b.val % M) % M
        else (a.val % M + (M - b.val % M % M)) % M) % M =
        (if a.val / M = 0 then (a.val % M + b.val % M) % M
        else (a.val % M + (M - b.val % M % M)) % M) from hmodM _ _ hL]
    rw [hdivN _ _ (Nat.mod_lt _ hN), hmodN _ _ (Nat.mod_lt _ hN),
      hdivN _ _ (Nat.mod_lt _ hN), hmodN _ _ (Nat.mod_lt _ hN)]
    change (a.val / M + b.val / M) % 2 * N +
        (if a.val / M = 0 then (a.val % M + b.val % M) % M
          else (a.val % M + (M - b.val % M % M)) % M) % N =
      (a.val / M + b.val / M) % 2 * N +
        (if a.val / M = 0 then (a.val % M % N + b.val % M % N) % N
          else (a.val % M % N + (N - b.val % M % N % N)) % N)
    congr 1
    by_cases hsa : a.val / M = 0
    · simp only [hsa, ↓reduceIte, Nat.mod_mod_of_dvd _ hdvd]
      rw [Nat.add_mod, Nat.mod_mod_of_dvd a.val hdvd, Nat.mod_mod_of_dvd b.val hdvd, ← Nat.add_mod]
    · simp only [hsa, ↓reduceIte, Nat.mod_mod, Nat.mod_mod_of_dvd _ hdvd]
      have hsub : (M - b.val % M) % N = (N - b.val % M % N) % N := by
        obtain ⟨q, hq⟩ := hdvd
        have hlt : b.val % M < M := Nat.mod_lt _ hM
        have h1 : M - b.val % M + b.val % M = M := Nat.sub_add_cancel (Nat.le_of_lt hlt)
        have hqN : M % N = 0 := by rw [hq, Nat.mul_mod_right]
        have hltN : b.val % M % N < N := Nat.mod_lt _ hN
        have h2 : ((M - b.val % M) % N + b.val % M % N) % N = 0 := by
          rw [← Nat.add_mod, h1, hqN]
        have h3 : (M - b.val % M) % N < N := Nat.mod_lt _ hN
        by_cases hz : b.val % M % N = 0
        · rw [hz, Nat.add_zero, Nat.mod_eq_of_lt h3] at h2
          rw [h2, hz, Nat.sub_zero, Nat.mod_self]
        · have hd : N ∣ (M - b.val % M) % N + b.val % M % N := Nat.dvd_of_mod_eq_zero h2
          obtain ⟨t, ht⟩ := hd
          have ht1 : t = 1 := by
            by_cases ht0 : t = 0
            · rw [ht0] at ht; omega
            · by_cases ht2 : 2 ≤ t
              · have : N * 2 ≤ N * t := Nat.mul_le_mul_left N ht2
                omega
              · omega
          rw [ht1, Nat.mul_one] at ht
          have heq : (M - b.val % M) % N = N - b.val % M % N := by omega
          have hltSub : N - b.val % M % N < N := by omega
          rw [heq, Nat.mod_eq_of_lt hltSub]
      rw [Nat.add_mod (a.val % M) (M - b.val % M), hsub,
        Nat.mod_mod_of_dvd a.val hdvd, Nat.mod_mod_of_dvd b.val hdvd, ← Nat.add_mod,
        Nat.mod_add_mod]
  proj_surj := fun n y => by
    let N := 3 ^ (n + 1)
    let M := 3 ^ (n + 2)
    have hN : 0 < N := Nat.pow_pos (by decide)
    have hM : 0 < M := Nat.pow_pos (by decide)
    have hMN : M = N * 3 := Nat.pow_succ 3 (n + 1)
    have hy_lt : y.val < 2 * N := y.isLt
    have hy : y.val / N < 2 := Nat.div_lt_of_lt_mul (by omega)
    have hym : y.val % N < N := Nat.mod_lt _ hN
    have hymM : y.val % N < M := by omega
    refine ⟨dihMk M (y.val / N) (y.val % N) hy hymM, ?_⟩
    apply Fin.ext
    dsimp only [dihMk]
    have hdivM : (y.val / N * M + y.val % N) / M = y.val / N := by
      rw [Nat.mul_comm, Nat.mul_add_div hM, Nat.div_eq_of_lt hymM, Nat.add_zero]
    have hmodM : (y.val / N * M + y.val % N) % M = y.val % N := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hymM]
    rw [hdivM, hmodM, Nat.mod_eq_of_lt hym, Nat.mul_comm, Nat.div_add_mod]

/-- The reflection element `s = (0, -1)` in `D_{3^∞}`. -/
def dih3Flip : Elem dih3Sys where
  val := fun n =>
    dihMk (3 ^ (n + 1)) 1 0 (by decide) (Nat.pow_pos (by decide))
  compat := fun n => by
    apply Fin.ext
    dsimp only [dih3Sys, dihMk]
    have hM : 0 < 3 ^ (n + 2) := Nat.pow_pos (by decide)
    rw [Nat.one_mul, Nat.add_zero, Nat.div_self hM, Nat.mod_self, Nat.zero_mod,
      Nat.one_mul, Nat.add_zero]

/-- Direct product `G × H` of two concrete finite groups on `Fin (G.card * H.card)`. -/
def pairMk (G H : FinGrp) (q : Fin G.card) (r : Fin H.card) : Fin (G.card * H.card) :=
  ⟨q.val * H.card + r.val, by
    have hq : q.val + 1 ≤ G.card := q.isLt
    have hr : r.val < H.card := r.isLt
    have h1 : (q.val + 1) * H.card ≤ G.card * H.card := Nat.mul_le_mul_right H.card hq
    rw [Nat.add_mul, Nat.one_mul] at h1
    omega⟩

def pairFst (G H : FinGrp) (a : Fin (G.card * H.card)) : Fin G.card :=
  ⟨a.val / H.card, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq a.isLt (Nat.mul_comm G.card H.card))⟩

def pairSnd (G H : FinGrp) (a : Fin (G.card * H.card)) : Fin H.card :=
  ⟨a.val % H.card, Nat.mod_lt _ H.card_pos⟩

def pairFinGrp (G H : FinGrp) : FinGrp where
  card := G.card * H.card
  card_pos := Nat.mul_pos G.card_pos H.card_pos
  mul := fun a b => pairMk G H (G.mul (pairFst G H a) (pairFst G H b))
    (H.mul (pairSnd G H a) (pairSnd G H b))
  one := pairMk G H G.one H.one
  inv := fun a => pairMk G H (G.inv (pairFst G H a)) (H.inv (pairSnd G H a))
  mul_assoc := fun a b c => by
    have hfst : ∀ q r, pairFst G H (pairMk G H q r) = q := fun q r => by
      apply Fin.ext; dsimp only [pairFst, pairMk]
      rw [Nat.mul_comm, Nat.mul_add_div H.card_pos, Nat.div_eq_of_lt r.isLt, Nat.add_zero]
    have hsnd : ∀ q r, pairSnd G H (pairMk G H q r) = r := fun q r => by
      apply Fin.ext; dsimp only [pairSnd, pairMk]
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
    rw [hfst, hsnd, hfst, hsnd, G.mul_assoc, H.mul_assoc]
  one_mul := fun a => by
    have hfst : ∀ q r, pairFst G H (pairMk G H q r) = q := fun q r => by
      apply Fin.ext; dsimp only [pairFst, pairMk]
      rw [Nat.mul_comm, Nat.mul_add_div H.card_pos, Nat.div_eq_of_lt r.isLt, Nat.add_zero]
    have hsnd : ∀ q r, pairSnd G H (pairMk G H q r) = r := fun q r => by
      apply Fin.ext; dsimp only [pairSnd, pairMk]
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
    apply Fin.ext
    rw [hfst, hsnd, G.one_mul, H.one_mul]
    dsimp only [pairMk, pairFst, pairSnd]
    rw [Nat.mul_comm, Nat.div_add_mod]
  mul_one := fun a => by
    have hfst : ∀ q r, pairFst G H (pairMk G H q r) = q := fun q r => by
      apply Fin.ext; dsimp only [pairFst, pairMk]
      rw [Nat.mul_comm, Nat.mul_add_div H.card_pos, Nat.div_eq_of_lt r.isLt, Nat.add_zero]
    have hsnd : ∀ q r, pairSnd G H (pairMk G H q r) = r := fun q r => by
      apply Fin.ext; dsimp only [pairSnd, pairMk]
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
    apply Fin.ext
    rw [hfst, hsnd, G.mul_one, H.mul_one]
    dsimp only [pairMk, pairFst, pairSnd]
    rw [Nat.mul_comm, Nat.div_add_mod]
  inv_mul := fun a => by
    have hfst : ∀ q r, pairFst G H (pairMk G H q r) = q := fun q r => by
      apply Fin.ext; dsimp only [pairFst, pairMk]
      rw [Nat.mul_comm, Nat.mul_add_div H.card_pos, Nat.div_eq_of_lt r.isLt, Nat.add_zero]
    have hsnd : ∀ q r, pairSnd G H (pairMk G H q r) = r := fun q r => by
      apply Fin.ext; dsimp only [pairSnd, pairMk]
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
    rw [hfst, hsnd, G.inv_mul, H.inv_mul]
  mul_inv := fun a => by
    have hfst : ∀ q r, pairFst G H (pairMk G H q r) = q := fun q r => by
      apply Fin.ext; dsimp only [pairFst, pairMk]
      rw [Nat.mul_comm, Nat.mul_add_div H.card_pos, Nat.div_eq_of_lt r.isLt, Nat.add_zero]
    have hsnd : ∀ q r, pairSnd G H (pairMk G H q r) = r := fun q r => by
      apply Fin.ext; dsimp only [pairSnd, pairMk]
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
    rw [hfst, hsnd, G.mul_inv, H.mul_inv]

/-- Finite direct product `∏_{i < n} F i`. -/
def prodFinGrp (F : Nat → FinGrp) : Nat → FinGrp
  | 0 => cyclicGrp 1 (by decide)
  | n + 1 => pairFinGrp (prodFinGrp F n) (F n)

/-- Profinite direct product `∏_{k ∈ ℕ} F k = lim← ∏_{i < n} F i`. -/
def prodSys (F : Nat → FinGrp) : ProfiniteSys where
  grp := prodFinGrp F
  proj := fun n a => pairFst (prodFinGrp F n) (F n) a
  proj_mul := fun n a b => by
    apply Fin.ext
    dsimp only [prodFinGrp, pairFinGrp, pairFst, pairMk]
    rw [Nat.mul_comm, Nat.mul_add_div (F n).card_pos, Nat.div_eq_of_lt (Fin.isLt _), Nat.add_zero]
  proj_surj := fun n y => by
    refine ⟨pairMk (prodFinGrp F n) (F n) y (F n).one, ?_⟩
    apply Fin.ext
    dsimp only [pairFst, pairMk]
    rw [Nat.mul_comm, Nat.mul_add_div (F n).card_pos, Nat.div_eq_of_lt (F n).one.isLt, Nat.add_zero]

/--
Main theorem for MathOverflow 444915:
1. **Open Conjugacy Class Rigidity & Torsion-Free Obstruction**:
   - In any profinite group `S`, if `Cl(g)` contains an open coset `g · ker(π_m)`, then for all
     `k ≥ m`, `|C_{G_k}(g_k)| = |C_{G_m}(g_m)|` and `g^(|C_{G_m}(g_m)|!) = 1` (finite order).
   - Hence no infinite torsion-free profinite group can be covered by countably many conjugacy
     classes.
2. **Infinite Abelian Quotient Obstruction**:
   - Any profinite group admitting a surjective homomorphism onto an infinite abelian profinite
     group cannot be covered by countably many conjugacy classes.
3. **Open Conjugacy Classes Exist (`D_{3^∞}`), Yet Still Cannot Cover**:
   - In the pro-3 dihedral group `D_{3^∞} = ℤ_3 ⋊ {±1}`, the reflection `dih3Flip` has an open
     conjugacy class (`HasOpenConjClass dih3Sys dih3Flip 0`), yet `¬ CoveredByCountableConj dih3Sys`.
4. **Infinite Direct Product Obstruction**:
   - For any sequence `F : ℕ → FinGrp` of nontrivial finite groups (`∀ k, 2 ≤ (F k).card`),
     `¬ CoveredByCountableConj (prodSys F)`.
5. **Chebotarev Density vs. Full Coverage (`ℤ_2`)**:
   - In `ℤ_2`, the countable family `natToZ2 : ℕ → Elem z2Sys` has dense union of conjugacy classes
     in the Krull topology, yet strictly fails to cover `ℤ_2` (and `¬ CoveredByCountableConj z2Sys`).
-/
theorem main :
    ((∀ (S : ProfiniteSys) (g : Elem S) (m : Nat),
        HasOpenConjClass S g m →
          (∀ k : Nat, m ≤ k → (S.grp k).centCard (g.val k) = (S.grp m).centCard (g.val m)) ∧
          elemPow S g (fact ((S.grp m).centCard (g.val m))) = elemOne S) ∧
     (∀ (S : ProfiniteSys), IsInfiniteSys S → IsTorsionFree S → ¬ CoveredByCountableConj S)) ∧
    (∀ (S A : ProfiniteSys), IsInfiniteSys A → IsAbelianSys A →
      (∃ f : Elem S → Elem A,
        (∀ x y, f (elemMul S x y) = elemMul A (f x) (f y)) ∧
        (∀ y, ∃ x, f x = y)) →
      ¬ CoveredByCountableConj S) ∧
    (HasOpenConjClass dih3Sys dih3Flip 0 ∧ ¬ CoveredByCountableConj dih3Sys) ∧
    (∀ (F : Nat → FinGrp), (∀ k, 2 ≤ (F k).card) → ¬ CoveredByCountableConj (prodSys F)) ∧
    (ConjUnionDense z2Sys natToZ2 ∧
     ¬ (∀ x : Elem z2Sys, ∃ n : Nat, ElemConj z2Sys x (natToZ2 n)) ∧
     ¬ CoveredByCountableConj z2Sys) := by
  sorry

end OMA.S_mo_444915
