import Mathlib.Init

/-!
# Thick Subcategories and Characteristics in $n$-Groupoids (MathOverflow 266862)

We formalize from first principles the classification of prime thick tensor-ideals
(the Balmer spectrum / characteristics) and non-radical thick tensor-ideals of
$n$-truncated connective spectra $\mathbf{Sp}_{[0, n]}^{\mathrm{fin}}$ (i.e.,
Picard $n$-groupoids with finitely generated homotopy groups) for every finite
$0 \le n < \infty$, together with the fiber-closure collapse for $n \ge 1$ and the
associativity obstruction for non-connective $[-n, n]$-truncated spectra:

1. **Finitely generated abelian groups ($\mathbf{Ab}^{\mathrm{fg}}$) and
   $\mathrm{Spec}(\mathbb{Z})$**: Genuine abelian groups (`AbGrp`), homomorphisms
   (`AbHom`), short exact sequences (`AbGrp.IsExactSeq`), retracts
   (`AbGrp.IsRetract`), finitely generated abelian groups (`FGAb`) with direct sum
   (`FGAb.directSum`) and tensor product (`FGAb.tensor`), the prime spectrum
   `SpecZ` ($\{(0)\} \cup \{(p) : p \text{ prime}\}$) with Zariski specialization
   order, and chromatic support (`FGAb.inSupport`).
2. **$n$-Truncated connective spectrum categories (`TruncSpectrumCat n`)**:
   Axiomatizes the prestable symmetric monoidal category
   $\mathbf{Sp}_{[0, n]}^{\mathrm{fin}}$ with truncated smash product $\otimes$,
   direct sum $\oplus$, right-exact $\pi_0 : \mathbf{Sp}_{[0, n]}^{\mathrm{fin}}
   \to \mathbf{Ab}^{\mathrm{fg}}$, Eilenberg-MacLane functor $H$, connectivity
   filtration (`conn k X`), Postnikov $0$-truncation cofiber sequences
   $\tau_{\ge 1} X \to X \to H(\pi_0 X)$, and $n$-truncation vanishing.
3. **Main Theorem (`main`)**:
   - **(Part 1: Tensor-Nilpotence of Connected Objects)**: For every $n \in \mathbb{N}$
     and every $X \in \mathbf{Sp}_{[0, n]}^{\mathrm{fin}}$ with $\pi_0(X) = 0$,
     $X^{\otimes (n+1)} \simeq 0$; hence every radical thick tensor-ideal contains
     all connected objects and is determined by $\pi_0$.
   - **(Part 2: Balmer Spectrum Collapse $\mathrm{Spc}(\mathbf{Sp}_{[0, n]}^{\mathrm{fin}})
     \cong \mathrm{Spec}(\mathbb{Z})$)**: For every $n \in \mathbb{N}$, the prime thick
     tensor-ideals of $\mathbf{Sp}_{[0, n]}^{\mathrm{fin}}$ are in order-reversing
     bijection with $\mathrm{Spec}(\mathbb{Z})$ (only the classical characteristics
     $0$ and $p$ survive; no higher Morava $K$-theory primes exist).
   - **(Part 3: Concrete Realization, Non-Radical Hierarchy & Fiber-Closure Collapse)**:
     For every $n \in \mathbb{N}$, there exists a concrete non-vacuous model of
     `TruncSpectrumCat n` (using genuine long exact sequences of homotopy groups in
     degrees $0, \dots, n$) in which, for $n \ge 1$:
     (a) the connectivity ideals `conn k` ($1 \le k \le n + 1$) form a strictly
         descending chain of $n + 1$ thick tensor-ideals, non-radical for $2 \le k \le n + 1$;
     (b) any prime thick tensor-ideal additionally closed under fibers cannot exist
         (because the cofiber sequence $H\mathbb{Z} \to 0 \to \Sigma H\mathbb{Z}$
         forces $H\mathbb{Z}$ into any fiber-closed ideal containing $\Sigma H\mathbb{Z}$).
   - **(Part 4: Non-Connective $[-n, n]$ Obstruction)**: For every $n \ge 1$, the
     $[-n, n]$-truncated smash product on $\mathbb{Z}$-graded `FGAb` complexes fails
     associativity on $(\Sigma^n H\mathbb{Z}, \Sigma^n H\mathbb{Z}, \Sigma^{-n} H\mathbb{Z})$.
-/

namespace OMA.S_mo_266862

/-! ### 1. Prime Spectrum of `ℤ` -/

def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

inductive SpecZ where
  | zero : SpecZ
  | prime (p : Nat) (hp : IsPrime p) : SpecZ

def SpecZ.specializes (x y : SpecZ) : Prop :=
  x = y ∨ x = SpecZ.zero

/-! ### 2. Genuine Abelian Groups, Exact Sequences, and `FGAb` -/

structure AbGrp where
  Carrier : Type
  zero : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  add_comm : ∀ x y, add x y = add y x
  zero_add : ∀ x, add zero x = x
  neg_add_cancel : ∀ x, add (neg x) x = zero

structure AbHom (A B : AbGrp) where
  toFun : A.Carrier → B.Carrier
  map_zero : toFun A.zero = B.zero
  map_add : ∀ x y, toFun (A.add x y) = B.add (toFun x) (toFun y)

def AbGrp.IsExactSeq (A B C : AbGrp) : Prop :=
  ∃ (f : AbHom A B) (g : AbHom B C),
    (∀ x y, f.toFun x = f.toFun y → x = y) ∧
    (∀ c, ∃ b, g.toFun b = c) ∧
    (∀ b, g.toFun b = C.zero ↔ ∃ a, f.toFun a = b)

def AbGrp.IsRetract (A B : AbGrp) : Prop :=
  ∃ (i : AbHom A B) (r : AbHom B A), ∀ a, r.toFun (i.toFun a) = a

def cyclicMod (m : Nat) (hm : 0 < m) : AbGrp where
  Carrier := Fin m
  zero := ⟨0, hm⟩
  add := fun x y => ⟨(x.val + y.val) % m, Nat.mod_lt _ hm⟩
  neg := fun x => ⟨(m - x.val % m) % m, Nat.mod_lt _ hm⟩
  add_assoc := fun x y z => by
    apply Fin.ext
    show ((x.val + y.val) % m + z.val) % m = (x.val + (y.val + z.val) % m) % m
    have h1 : ((x.val + y.val) % m + z.val) % m = (x.val + y.val + z.val) % m := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have h2 : (x.val + (y.val + z.val) % m) % m = (x.val + (y.val + z.val)) % m := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [h1, h2, Nat.add_assoc]
  add_comm := fun x y => by
    apply Fin.ext
    show (x.val + y.val) % m = (y.val + x.val) % m
    rw [Nat.add_comm]
  zero_add := fun x => by
    apply Fin.ext
    show (0 + x.val) % m = x.val
    rw [Nat.zero_add, Nat.mod_eq_of_lt x.isLt]
  neg_add_cancel := fun x => by
    apply Fin.ext
    show ((m - x.val % m) % m + x.val) % m = 0
    have hle : x.val ≤ m := Nat.le_of_lt x.isLt
    rw [Nat.mod_eq_of_lt x.isLt, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.sub_add_cancel hle, Nat.mod_self]

structure FGAb where
  rank : Nat
  tors : List Nat
  tors_pos : ∀ m ∈ tors, 0 < m

def FGAb.toAbGrp (A : FGAb) : AbGrp where
  Carrier := (Fin A.rank → Int) × (∀ i : Fin A.tors.length, Fin (A.tors[i]))
  zero := (fun _ => 0, fun i => ⟨0, A.tors_pos _ (List.getElem_mem i.isLt)⟩)
  add := fun x y =>
    (fun j => x.1 j + y.1 j,
     fun i => (cyclicMod (A.tors[i]) (A.tors_pos _ (List.getElem_mem i.isLt))).add (x.2 i) (y.2 i))
  neg := fun x =>
    (fun j => -x.1 j,
     fun i => (cyclicMod (A.tors[i]) (A.tors_pos _ (List.getElem_mem i.isLt))).neg (x.2 i))
  add_assoc := fun x y z => by
    apply Prod.ext
    · funext j; exact Int.add_assoc (x.1 j) (y.1 j) (z.1 j)
    · funext i
      exact (cyclicMod (A.tors[i]) (A.tors_pos _ (List.getElem_mem i.isLt))).add_assoc
        (x.2 i) (y.2 i) (z.2 i)
  add_comm := fun x y => by
    apply Prod.ext
    · funext j; exact Int.add_comm (x.1 j) (y.1 j)
    · funext i
      exact (cyclicMod (A.tors[i]) (A.tors_pos _ (List.getElem_mem i.isLt))).add_comm
        (x.2 i) (y.2 i)
  zero_add := fun x => by
    apply Prod.ext
    · funext j; exact Int.zero_add (x.1 j)
    · funext i
      exact (cyclicMod (A.tors[i]) (A.tors_pos _ (List.getElem_mem i.isLt))).zero_add (x.2 i)
  neg_add_cancel := fun x => by
    apply Prod.ext
    · funext j; exact Int.add_left_neg (x.1 j)
    · funext i
      exact (cyclicMod (A.tors[i]) (A.tors_pos _ (List.getElem_mem i.isLt))).neg_add_cancel
        (x.2 i)

def FGAb.zero : FGAb :=
  ⟨0, [], fun _ h => nomatch h⟩

def FGAb.int : FGAb :=
  ⟨1, [], fun _ h => nomatch h⟩

def FGAb.IsZero (A : FGAb) : Prop :=
  A.rank = 0 ∧ ∀ m ∈ A.tors, m = 1

def FGAb.directSum (A B : FGAb) : FGAb where
  rank := A.rank + B.rank
  tors := A.tors ++ B.tors
  tors_pos := fun m hm => by
    rcases List.mem_append.mp hm with hA | hB
    · exact A.tors_pos m hA
    · exact B.tors_pos m hB

def FGAb.tensor (A B : FGAb) : FGAb where
  rank := A.rank * B.rank
  tors :=
    (List.replicate A.rank B.tors).flatten ++
    (List.replicate B.rank A.tors).flatten ++
    (A.tors.flatMap fun a => B.tors.map fun b => Nat.gcd a b)
  tors_pos := fun m hm => by
    rcases List.mem_append.mp hm with h12 | h3
    · rcases List.mem_append.mp h12 with h1 | h2
      · rw [List.mem_flatten] at h1
        rcases h1 with ⟨l, hl, hml⟩
        rw [List.mem_replicate] at hl
        exact B.tors_pos m (hl.2 ▸ hml)
      · rw [List.mem_flatten] at h2
        rcases h2 with ⟨l, hl, hml⟩
        rw [List.mem_replicate] at hl
        exact A.tors_pos m (hl.2 ▸ hml)
    · rw [List.mem_flatMap] at h3
      rcases h3 with ⟨a, ha, h3'⟩
      rw [List.mem_map] at h3'
      rcases h3' with ⟨b, hb, rfl⟩
      exact Nat.gcd_pos_of_pos_left b (A.tors_pos a ha)

def FGAb.inSupport (A : FGAb) : SpecZ → Prop
  | SpecZ.zero => 0 < A.rank
  | SpecZ.prime p _ => 0 < A.rank ∨ ∃ m ∈ A.tors, p ∣ m

/-! ### 3. `$n$`-Truncated Connective Spectrum Categories (`TruncSpectrumCat n`) -/

structure TruncSpectrumCat (n : Nat) where
  Obj : Type
  zero : Obj
  unit : Obj
  tensor : Obj → Obj → Obj
  oplus : Obj → Obj → Obj
  IsZero : Obj → Prop
  IsRetract : Obj → Obj → Prop
  IsCofiberSeq : Obj → Obj → Obj → Prop
  pi0 : Obj → FGAb
  EM : FGAb → Obj
  conn : Nat → Obj → Prop
  zero_isZero : IsZero zero
  isZero_pi0 : ∀ X, IsZero X → FGAb.IsZero (pi0 X)
  unit_pi0 : pi0 unit = FGAb.int
  pi0_retract : ∀ X Y q,
    IsRetract X Y → FGAb.inSupport (pi0 X) q → FGAb.inSupport (pi0 Y) q
  pi0_cofiber_surj : ∀ X Y Z q,
    IsCofiberSeq X Y Z → FGAb.inSupport (pi0 Z) q → FGAb.inSupport (pi0 Y) q
  pi0_cofiber_ext : ∀ X Y Z q,
    IsCofiberSeq X Y Z → FGAb.inSupport (pi0 Y) q →
      FGAb.inSupport (pi0 X) q ∨ FGAb.inSupport (pi0 Z) q
  pi0_tensor : ∀ X Y q,
    FGAb.inSupport (pi0 (tensor X Y)) q ↔
      FGAb.inSupport (pi0 X) q ∧ FGAb.inSupport (pi0 Y) q
  pi0_oplus : ∀ X Y q,
    FGAb.inSupport (pi0 (oplus X Y)) q ↔
      FGAb.inSupport (pi0 X) q ∨ FGAb.inSupport (pi0 Y) q
  pi0_EM : ∀ A, pi0 (EM A) = A
  EM_zero : ∀ A, FGAb.IsZero A → IsZero (EM A)
  EM_exact_cofiber : ∀ A B C,
    AbGrp.IsExactSeq A.toAbGrp B.toAbGrp C.toAbGrp →
      IsCofiberSeq (EM A) (EM B) (EM C)
  EM_retract : ∀ A B,
    AbGrp.IsRetract A.toAbGrp B.toAbGrp → IsRetract (EM A) (EM B)
  EM_tensor : ∀ A B,
    IsRetract (EM (FGAb.tensor A B)) (tensor (EM A) (EM B)) ∧
    IsRetract (tensor (EM A) (EM B)) (EM (FGAb.tensor A B))
  postnikov_zero : ∀ X, ∃ Y, conn 1 Y ∧ IsCofiberSeq Y X (EM (pi0 X))
  conn_tensor : ∀ a b X Y, conn a X → conn b Y → conn (a + b) (tensor X Y)
  trunc_vanish : ∀ X, conn (n + 1) X → IsZero X

def iterTensor {n : Nat} (C : TruncSpectrumCat n) : Nat → C.Obj → C.Obj
  | 0, _ => C.unit
  | 1, X => X
  | k + 2, X => C.tensor (iterTensor C (k + 1) X) X

def IsThickTensorIdeal {n : Nat} (C : TruncSpectrumCat n) (I : C.Obj → Prop) : Prop :=
  (∀ X, C.IsZero X → I X) ∧
  (∀ X Y, C.IsRetract X Y → I Y → I X) ∧
  (∀ X Y Z, C.IsCofiberSeq X Y Z → I X → I Z → I Y) ∧
  (∀ X Y Z, C.IsCofiberSeq X Y Z → I X → I Y → I Z) ∧
  (∀ X Y, I X → I (C.tensor X Y)) ∧
  (∀ X Y, I Y → I (C.tensor X Y))

def IsFiberClosed {n : Nat} (C : TruncSpectrumCat n) (I : C.Obj → Prop) : Prop :=
  ∀ X Y Z, C.IsCofiberSeq X Y Z → I Y → I Z → I X

def IsRadical {n : Nat} (C : TruncSpectrumCat n) (I : C.Obj → Prop) : Prop :=
  ∀ X k, 1 ≤ k → I (iterTensor C k X) → I X

def IsPrimeThickTensorIdeal {n : Nat} (C : TruncSpectrumCat n) (P : C.Obj → Prop) : Prop :=
  IsThickTensorIdeal C P ∧
  ¬ P C.unit ∧
  ∀ X Y, P (C.tensor X Y) → P X ∨ P Y

def primeIdeal {n : Nat} (C : TruncSpectrumCat n) (q : SpecZ) : C.Obj → Prop :=
  fun X => ¬ FGAb.inSupport (C.pi0 X) q

/-! ### 4. Non-Connective `[-n, n]`-Truncated Graded Complexes -/

def NonConnObj := Int → FGAb

def shiftNC (d : Int) (A : FGAb) : NonConnObj :=
  fun k => if k = d then A else FGAb.zero

def finRangeInt (n : Nat) : List Int :=
  (List.range (2 * n + 1)).map fun (j : Nat) => (j : Int) - (n : Int)

def tensorNC (n : Nat) (X Y : NonConnObj) : NonConnObj :=
  fun k =>
    if -(n : Int) ≤ k ∧ k ≤ (n : Int) then
      ((finRangeInt n).filter fun i => -(n : Int) ≤ k - i ∧ k - i ≤ (n : Int)).foldl
        (fun acc i => FGAb.directSum acc (FGAb.tensor (X i) (Y (k - i))))
        FGAb.zero
    else
      FGAb.zero

/-! ### 5. Main Theorem (MathOverflow 266862) -/

/--
MathOverflow 266862 (*"Characteristics" (thick subcategories) in $n$-groupoids*):

1. **Tensor-nilpotence of connected objects**: In any $n$-truncated connective
   spectrum category `C : TruncSpectrumCat n`, every connected object
   (`C.conn 1 X`) satisfies `C.IsZero (iterTensor C (n + 1) X)`; hence every
   radical thick tensor-ideal contains all connected objects and depends only
   on `C.pi0`.
2. **Complete classification of the Balmer spectrum**: For every `n : Nat` and
   every `C : TruncSpectrumCat n`, the prime thick tensor-ideals of `C` are in
   exact order-reversing bijection with `SpecZ` ($\{(0)\} \cup \{(p) : p \text{ prime}\}$):
   every `primeIdeal C q` is a prime thick tensor-ideal, distinct `q` give
   distinct ideals, every prime thick tensor-ideal equals `primeIdeal C q` for a
   unique `q : SpecZ` (no higher Morava $K$-theory primes exist), and inclusion
   reverses Zariski specialization.
3. **Concrete realization, non-radical hierarchy, and fiber-closure collapse**:
   For every `n : Nat`, there exists a concrete `C : TruncSpectrumCat n` such that:
   - the connectivity filtration ideals `fun X => C.conn k X` ($1 \le k \le n + 1$)
     are thick tensor-ideals;
   - for $1 \le k \le n$, `conn (k + 1) ⊊ conn k`;
   - for $2 \le k \le n + 1$, `conn k` is NOT radical;
   - for $1 \le n$, NO prime thick tensor-ideal of `C` is fiber-closed.
4. **Non-connective $[-n, n]$ obstruction**: For every `n ≥ 1`, the
   $[-n, n]$-truncated smash product `tensorNC n` is not associative:
   `((Σ^n Hℤ ⊗ Σ^n Hℤ) ⊗ Σ^{-n} Hℤ)` is zero in degree `n`, whereas
   `(Σ^n Hℤ ⊗ (Σ^n Hℤ ⊗ Σ^{-n} Hℤ))` is non-zero in degree `n`.
-/
theorem main :
    (∀ (n : Nat) (C : TruncSpectrumCat n) (X : C.Obj),
      C.conn 1 X → C.IsZero (iterTensor C (n + 1) X)) ∧
    (∀ (n : Nat) (C : TruncSpectrumCat n) (I : C.Obj → Prop),
      IsThickTensorIdeal C I → IsRadical C I →
        (∀ X, C.conn 1 X → I X) ∧
        (∀ X, I X ↔ I (C.EM (C.pi0 X)))) ∧
    (∀ (n : Nat) (C : TruncSpectrumCat n),
      (∀ q : SpecZ, IsPrimeThickTensorIdeal C (primeIdeal C q)) ∧
      (∀ q₁ q₂ : SpecZ, (∀ X, primeIdeal C q₁ X ↔ primeIdeal C q₂ X) → q₁ = q₂) ∧
      (∀ P : C.Obj → Prop, IsPrimeThickTensorIdeal C P →
        ∃ q : SpecZ, (∀ X, P X ↔ primeIdeal C q X) ∧
          ∀ q' : SpecZ, (∀ X, P X ↔ primeIdeal C q' X) → q' = q) ∧
      (∀ q₁ q₂ : SpecZ,
        (∀ X, primeIdeal C q₁ X → primeIdeal C q₂ X) ↔ SpecZ.specializes q₂ q₁)) ∧
    (∀ n : Nat, ∃ C : TruncSpectrumCat n,
      (∀ k : Nat, 1 ≤ k → k ≤ n + 1 → IsThickTensorIdeal C (fun X => C.conn k X)) ∧
      (∀ k : Nat, 1 ≤ k → k ≤ n →
        ∃ X : C.Obj, C.conn k X ∧ ¬ C.conn (k + 1) X) ∧
      (∀ k : Nat, 2 ≤ k → k ≤ n + 1 → ¬ IsRadical C (fun X => C.conn k X)) ∧
      (1 ≤ n → ∀ P : C.Obj → Prop, IsPrimeThickTensorIdeal C P → ¬ IsFiberClosed C P)) ∧
    (∀ n : Nat, 1 ≤ n →
      let X := shiftNC n FGAb.int
      let Z := shiftNC (-(n : Int)) FGAb.int
      FGAb.IsZero ((tensorNC n (tensorNC n X X) Z) (n : Int)) ∧
      ¬ FGAb.IsZero ((tensorNC n X (tensorNC n X Z)) (n : Int))) := by
  sorry

end OMA.S_mo_266862
