import Mathlib.Logic.Basic

/-!
# Intersection of Components in Springer Fibers of Type A (MO 331876)

For a partition $\lambda \vdash n$ and a nilpotent endomorphism $N$ of Jordan type $\lambda$
on $V = F^n$, the Springer fiber $\mathcal{B}_\lambda$ consists of complete $N$-stable flags
$0 = F_0 \subset F_1 \subset \dots \subset F_n = V$ ($N(F_{k+1}) \subseteq F_k$), and its
irreducible components $\mathcal{B}_\lambda^T$ are parametrized by standard Young tableaux
$T \in \mathrm{SYT}(\lambda)$.

From first principles over an arbitrary field `FieldData`, we formalize the combinatorial
characterization of non-empty component intersections $\mathcal{B}_\lambda^{T_1} \cap \mathcal{B}_\lambda^{T_2} \neq \emptyset$:

1. **Faithfulness of hook component equations**: for any hook partition $\lambda = (a, 1^b)$
   and any $T \in \mathrm{SYT}(a, 1^b)$, every $N$-stable flag in the open Spaltenstein
   stratum (where $N|_{F_m}$ has nilpotency index $\le r_T(m)$ and $N^{a-1}(F_{i_a(T)}) \neq 0$)
   satisfies the closed component equations $F_m \subseteq \ker(N^{r_T(m)})$ and
   $\mathrm{im}(N^r) \subseteq F_{i_a(T) - r}$ ($1 \le r < a$).
2. **Exact combinatorial criterion for hook Springer fibers $\mathcal{B}_{(a, 1^b)}$**:
   two components $\mathcal{V}_{(a, 1^b)}^{T_1}$ and $\mathcal{V}_{(a, 1^b)}^{T_2}$ have
   non-empty intersection if and only if
   $$\forall r \in \{1, \dots, a - 1\},\quad r + \min(r_{T_1}(L - r), r_{T_2}(L - r)) \ge a,$$
   where $L = \min(i_a(T_1), i_a(T_2))$.
3. **Smallest disjoint example ($\lambda = (3, 1)$)**: among the three components
   $T_1, T_2, T_3 \in \mathrm{SYT}(3, 1)$, adjacent pairs intersect while the two extreme
   components $\mathcal{V}_{(3, 1)}^{T_1}$ and $\mathcal{V}_{(3, 1)}^{T_3}$ are disjoint.
4. **Universal intersection for two-row rectangular Springer fibers $\mathcal{B}_{(k, k)}$**:
   for every $k \ge 1$ and any two crossingless cup diagrams $T_1, T_2$ of shape $(k, k)$,
   the Fung–Khovanov closed components $\mathcal{V}_{(k, k)}^{T_1}$ and $\mathcal{V}_{(k, k)}^{T_2}$
   always intersect (witnessed by the alternating coordinate flag).
-/

namespace OMA.S_mo_331876

/-- First-principles field structure. -/
structure FieldData where
  Carrier : Type
  zero : Carrier
  one : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  mul : Carrier → Carrier → Carrier
  inv : Carrier → Carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_neg : ∀ a, add a (neg a) = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  zero_ne_one : zero ≠ one
  mul_inv : ∀ a, a ≠ zero → mul a (inv a) = one

/-- Zero vector in `F^n`. -/
def vecZero (F : FieldData) (n : Nat) : Fin n → F.Carrier :=
  fun _ => F.zero

/-- Vector addition in `F^n`. -/
def vecAdd (F : FieldData) {n : Nat} (u v : Fin n → F.Carrier) : Fin n → F.Carrier :=
  fun i => F.add (u i) (v i)

/-- Scalar multiplication in `F^n`. -/
def vecSmul (F : FieldData) {n : Nat} (c : F.Carrier) (v : Fin n → F.Carrier) : Fin n → F.Carrier :=
  fun i => F.mul c (v i)

/-- Linear subspace of `F^n`. -/
structure Subspace (F : FieldData) (n : Nat) where
  mem : (Fin n → F.Carrier) → Prop
  zero_mem : mem (vecZero F n)
  add_mem : ∀ {u v}, mem u → mem v → mem (vecAdd F u v)
  smul_mem : ∀ (c : F.Carrier) {v}, mem v → mem (vecSmul F c v)

/-- `r`-fold iterate of an endomorphism `N : F^n → F^n`. -/
def iterN {α : Type} (N : α → α) : Nat → α → α
  | 0, v => v
  | r + 1, v => N (iterN N r v)

/-- Membership in `ker(N^r)`. -/
def InKer {F : FieldData} {n : Nat} (N : (Fin n → F.Carrier) → (Fin n → F.Carrier))
    (r : Nat) (v : Fin n → F.Carrier) : Prop :=
  iterN N r v = vecZero F n

/-- Membership in `im(N^r)`. -/
def InIm {F : FieldData} {n : Nat} (N : (Fin n → F.Carrier) → (Fin n → F.Carrier))
    (r : Nat) (w : Fin n → F.Carrier) : Prop :=
  ∃ v, iterN N r v = w

/-- Finite linear combination `∑_{i=0}^{k-1} c_i · B_i` in `F^n`. -/
def finLinComb (F : FieldData) {n : Nat} :
    {k : Nat} → (Fin k → F.Carrier) → (Fin k → (Fin n → F.Carrier)) → (Fin n → F.Carrier)
  | 0, _, _ => vecZero F n
  | _ + 1, c, B =>
    vecAdd F
      (finLinComb F (fun i => c i.castSucc) (fun i => B i.castSucc))
      (vecSmul F (c ⟨_, Nat.lt_succ_self _⟩) (B ⟨_, Nat.lt_succ_self _⟩))

/-- Complete `N`-stable flag in the Springer fiber `ℬ_N`: `0 = F_0 ⊆ F_1 ⊆ … ⊆ F_n = F^n`,
`N(F_{k+1}) ⊆ F_k`, and every `F_k` has a basis of exact size `k` (linearly independent
and spanning `F_k`). -/
structure CompleteSpringerFlag (F : FieldData) {n : Nat}
    (N : (Fin n → F.Carrier) → (Fin n → F.Carrier)) where
  space : Fin (n + 1) → Subspace F n
  bot : ∀ v, (space ⟨0, Nat.zero_lt_succ n⟩).mem v → v = vecZero F n
  top : ∀ v, (space ⟨n, Nat.lt_succ_self n⟩).mem v
  mono : ∀ (k : Nat) (hk : k < n) (v : Fin n → F.Carrier),
    (space ⟨k, Nat.lt_succ_of_lt hk⟩).mem v → (space ⟨k + 1, Nat.succ_lt_succ hk⟩).mem v
  n_stable : ∀ (k : Nat) (hk : k < n) (v : Fin n → F.Carrier),
    (space ⟨k + 1, Nat.succ_lt_succ hk⟩).mem v → (space ⟨k, Nat.lt_succ_of_lt hk⟩).mem (N v)
  has_basis : ∀ (k : Nat) (hk : k ≤ n),
    ∃ B : Fin k → (Fin n → F.Carrier),
      (∀ c, finLinComb F c B = vecZero F n → ∀ i, c i = F.zero) ∧
      (∀ v, (space ⟨k, Nat.lt_succ_of_le hk⟩).mem v ↔ ∃ c, finLinComb F c B = v)

/-- Standard nilpotent operator of hook Jordan type `(a, 1^b)` on `F^(a + b)`:
coordinates `0 .. a-1` form the Jordan block of size `a` (`N e_j = e_{j-1}`),
and coordinates `a .. a+b-1` form `b` Jordan blocks of size `1` (`N f_j = 0`). -/
def hookN (F : FieldData) (a b : Nat) (v : Fin (a + b) → F.Carrier) : Fin (a + b) → F.Carrier :=
  fun t =>
    if h : t.val + 1 < a then
      v ⟨t.val + 1, Nat.lt_of_lt_of_le h (Nat.le_add_right a b)⟩
    else
      F.zero

/-- A standard Young tableau of hook shape `(a, 1^b)` (`a ≥ 1`, `n = a + b`) is encoded
by its row-1 cumulative count function `rowCount : Fin (a + b + 1) → Nat` where
`rowCount m` is the number of entries `≤ m` in row 1 of `T`. -/
structure HookSYT (a b : Nat) where
  rowCount : Fin (a + b + 1) → Nat
  zero_val : rowCount ⟨0, Nat.zero_lt_succ (a + b)⟩ = 0
  top_val : rowCount ⟨a + b, Nat.lt_succ_self (a + b)⟩ = a
  first_in_row : ∀ _ha : 0 < a, rowCount ⟨1, by omega⟩ = 1
  step : ∀ (m : Nat) (hm : m < a + b),
    rowCount ⟨m + 1, Nat.succ_lt_succ hm⟩ = rowCount ⟨m, Nat.lt_succ_of_lt hm⟩ ∨
    rowCount ⟨m + 1, Nat.succ_lt_succ hm⟩ = rowCount ⟨m, Nat.lt_succ_of_lt hm⟩ + 1
  col_bound : ∀ (m : Nat) (hm : m ≤ a + b), m ≤ rowCount ⟨m, Nat.lt_succ_of_le hm⟩ + b

/-- The largest entry `i_a(T)` in row 1 of `T ∈ SYT(a, 1^b)`: the smallest `m ≤ a + b`
with `rowCount m = a`. -/
def hookLastRowAux {a b : Nat} (T : HookSYT a b) : Nat → Nat
  | 0 => 0
  | m + 1 =>
    if h : m + 1 ≤ a + b then
      if T.rowCount ⟨m, Nat.lt_succ_of_le (Nat.le_of_succ_le h)⟩ = a then
        hookLastRowAux T m
      else
        m + 1
    else
      hookLastRowAux T m

/-- Largest entry `i_a(T)` in row 1 of `T ∈ SYT(a, 1^b)`. -/
def hookLastRow {a b : Nat} (T : HookSYT a b) : Nat :=
  hookLastRowAux T (a + b)

/-- Open Spaltenstein stratum condition for a hook tableau `T ∈ SYT(a, 1^b)`:
for every `m ≤ a + b`, `N^{rowCount m}(F_m) = 0`, and at `m = i_a(T)` there exists
`v ∈ F_{i_a(T)}` with `N^{a - 1}(v) ≠ 0`. -/
def InHookStratum {F : FieldData} {a b : Nat} (T : HookSYT a b)
    (fl : CompleteSpringerFlag F (hookN F a b)) : Prop :=
  (∀ (m : Nat) (hm : m ≤ a + b) (v : Fin (a + b) → F.Carrier),
    (fl.space ⟨m, Nat.lt_succ_of_le hm⟩).mem v →
    InKer (hookN F a b) (T.rowCount ⟨m, Nat.lt_succ_of_le hm⟩) v) ∧
  (∃ (hL : hookLastRow T ≤ a + b) (v : Fin (a + b) → F.Carrier),
    (fl.space ⟨hookLastRow T, Nat.lt_succ_of_le hL⟩).mem v ∧
    iterN (hookN F a b) (a - 1) v ≠ vecZero F (a + b))

/-- Closed component `𝒱_{(a, 1^b)}^T ⊆ ℬ_{(a, 1^b)}` defined by the two linear conditions:
1. `F_m ⊆ ker(N^{rowCount m})` for all `m ≤ a + b`;
2. `im(N^r) ⊆ F_{i_a(T) - r}` for all `1 ≤ r < a`. -/
def InHookComponent {F : FieldData} {a b : Nat} (T : HookSYT a b)
    (fl : CompleteSpringerFlag F (hookN F a b)) : Prop :=
  (∀ (m : Nat) (hm : m ≤ a + b) (v : Fin (a + b) → F.Carrier),
    (fl.space ⟨m, Nat.lt_succ_of_le hm⟩).mem v →
    InKer (hookN F a b) (T.rowCount ⟨m, Nat.lt_succ_of_le hm⟩) v) ∧
  (∀ (r : Nat), 1 ≤ r → r < a → ∀ (hsub : hookLastRow T - r ≤ a + b)
    (w : Fin (a + b) → F.Carrier),
    InIm (hookN F a b) r w →
    (fl.space ⟨hookLastRow T - r, Nat.lt_succ_of_le hsub⟩).mem w)

/-- Purely combinatorial criterion for `𝒱_{(a, 1^b)}^{T₁} ∩ 𝒱_{(a, 1^b)}^{T₂} ≠ ∅`:
for every `1 ≤ r < a`, letting `L = min(i_a(T₁), i_a(T₂))`,
`r + min(rowCount₁(L - r), rowCount₂(L - r)) ≥ a`. -/
def HookInterCrit {a b : Nat} (T1 T2 : HookSYT a b) : Prop :=
  ∀ (r : Nat), 1 ≤ r → r < a →
    let L := min (hookLastRow T1) (hookLastRow T2)
    ∀ (hL : L - r ≤ a + b),
      a ≤ r + min (T1.rowCount ⟨L - r, Nat.lt_succ_of_le hL⟩)
                  (T2.rowCount ⟨L - r, Nat.lt_succ_of_le hL⟩)

/-- Standard nilpotent operator of rectangular two-row Jordan type `(k, k)` on `F^(2k)`:
even coordinates `0, 2, …, 2k-2` form the first Jordan block of size `k`, and
odd coordinates `1, 3, …, 2k-1` form the second Jordan block of size `k`. -/
def twoRowN (F : FieldData) (k : Nat) (v : Fin (2 * k) → F.Carrier) : Fin (2 * k) → F.Carrier :=
  fun t =>
    if h : t.val + 2 < 2 * k then
      v ⟨t.val + 2, h⟩
    else
      F.zero

/-- A cup `(i, j)` in a crossingless matching on `{0, …, 2k - 1}` has `i < j < 2k` and
`j - i` odd (so `(j - i + 1) / 2` is the cup nesting depth). -/
structure Cup (k : Nat) where
  left : Nat
  right : Nat
  lt_lr : left < right
  right_lt : right < 2 * k
  odd_diff : (right - left) % 2 = 1

/-- Fung–Khovanov closed component equations for a two-row cup diagram `cups : List (Cup k)`:
for every cup `(i, j)` in the diagram, `N^{(j - i + 1)/2}(F_{j + 1}) ⊆ F_i`. -/
def InTwoRowComponent {F : FieldData} {k : Nat} (cups : List (Cup k))
    (fl : CompleteSpringerFlag F (twoRowN F k)) : Prop :=
  ∀ c, c ∈ cups →
    ∀ v : Fin (2 * k) → F.Carrier,
      (fl.space ⟨c.right + 1, Nat.succ_lt_succ c.right_lt⟩).mem v →
      (fl.space ⟨c.left, Nat.lt_succ_of_lt (Nat.lt_trans c.lt_lr c.right_lt)⟩).mem
        (iterN (twoRowN F k) ((c.right - c.left + 1) / 2) v)

/-- Main theorem for MO 331876:

1. **Spaltenstein stratum faithfulness**: for any field `F`, any hook `(a, 1^b)` with `a ≥ 1`,
   and any `T ∈ SYT(a, 1^b)`, every complete `N`-stable flag in the open Spaltenstein stratum
   `InHookStratum T` belongs to the closed component `InHookComponent T`.
2. **Exact combinatorial criterion for hook Springer fibers**: for any field `F`, any hook
   `(a, 1^b)` with `a ≥ 1`, and any `T1, T2 ∈ SYT(a, 1^b)`, the components `𝒱^{T₁}` and `𝒱^{T₂}`
   intersect if and only if `HookInterCrit T1 T2` holds.
3. **Smallest disjoint example `λ = (3, 1)`**: there exist `T1, T2, T3 ∈ SYT(3, 1)` such that
   over every field `F`, `𝒱^{T₁} ∩ 𝒱^{T₂}` and `𝒱^{T₂} ∩ 𝒱^{T₃}` are non-empty, while
   `𝒱^{T₁} ∩ 𝒱^{T₃}` is empty.
4. **Universal intersection for two-row rectangular fibers `ℬ_{(k, k)}`**: over every field `F`
   and for every `k ≥ 1`, there exists a single complete `N`-stable flag lying simultaneously in
   `InTwoRowComponent cups` for every cup diagram `cups : List (Cup k)` (in particular, any two
   components of `ℬ_{(k, k)}` always intersect). -/
theorem main :
    (∀ (F : FieldData) (a b : Nat), 1 ≤ a → ∀ (T : HookSYT a b)
      (fl : CompleteSpringerFlag F (hookN F a b)),
      InHookStratum T fl → InHookComponent T fl) ∧
    (∀ (F : FieldData) (a b : Nat), 1 ≤ a → ∀ (T1 T2 : HookSYT a b),
      (∃ fl : CompleteSpringerFlag F (hookN F a b),
        InHookComponent T1 fl ∧ InHookComponent T2 fl) ↔
      HookInterCrit T1 T2) ∧
    (∃ (T1 T2 T3 : HookSYT 3 1),
      ∀ (F : FieldData),
        (∃ fl : CompleteSpringerFlag F (hookN F 3 1), InHookComponent T1 fl ∧ InHookComponent T2 fl) ∧
        (∃ fl : CompleteSpringerFlag F (hookN F 3 1), InHookComponent T2 fl ∧ InHookComponent T3 fl) ∧
        ¬ (∃ fl : CompleteSpringerFlag F (hookN F 3 1), InHookComponent T1 fl ∧ InHookComponent T3 fl)) ∧
    (∀ (F : FieldData) (k : Nat),
      ∃ fl : CompleteSpringerFlag F (twoRowN F k),
        ∀ (cups : List (Cup k)), InTwoRowComponent cups fl) := by
  sorry

end OMA.S_mo_331876
