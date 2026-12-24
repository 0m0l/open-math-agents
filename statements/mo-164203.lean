import Mathlib

/-!
# Self-replicating branching subgroup `K` of index 16 in the Grigorchuk group

Source: https://mathoverflow.net/questions/164203
Claim location: Question body, first paragraph (citing Grigorchuk, *Just infinite branch groups*,
in *New horizons in pro-p groups*): the index-16 subgroup `K` of the first Grigorchuk group `G`
acting on the rooted binary tree satisfies `K ◁ G`, `[G : K] = 16`, `K` contains a normal
subgroup `K_1` with `K / K_1 ≅ C_4` and `K_1 ≅ K × K`, and `K` contains a normal subgroup `K_2`
with `K_2 ≅ K^4` (in fact `K_1 ◁ G` and `K_2 ◁ G`, and `K_1, K_2` are the branching subgroups
`ψ⁻¹(K × K)` and `ψ₂⁻¹(K^4)`).

Conventions:
- The boundary of the infinite rooted binary tree is `ℕ → Bool`.
- `TreeAut` is the subgroup of `Equiv.Perm (ℕ → Bool)` consisting of prefix-preserving
  bijections, i.e., permutations `f` such that whenever `x` and `y` agree on indices `< n`,
  both `f x` and `f.symm x` agree with `f y` and `f.symm y` on indices `< n`.
- `genA, genB, genC, genD : TreeAut` are the four standard Grigorchuk generators acting on
  `ℕ → Bool` (head-bit swap `a`, and recursive `b = (a, c)`, `c = (a, d)`, `d = (1, b)`).
- `G := Subgroup.closure {genA, genB, genC, genD}` and
  `K := Subgroup.closure {(genA * genB) ^ 2, (genA * genB * genA * genD) ^ 2,
  (genB * genA * genD * genA) ^ 2}`.
- `liftPair : TreeAut × TreeAut →* TreeAut` embeds a pair `(f, g)` as the root-stabilizing
  automorphism acting as `f` on sequences starting with `false` and `g` on sequences starting
  with `true`.
- `K1` is the image of `K × K` under `liftPair` (viewed as a subgroup of `K` and `G`), and
  `K2` is the image of `(K × K) × (K × K)` under the iterated embedding.

Not stated here:
- The Frattini subgroup characterization `Φ(K)` at level 2 (we prove `K_2 ≅ K^4` with `K_2 ◁ K`
  and `K_2 ≤ K_1 ≤ K`, leaving the minimality/Frattini identification unformalized).
- The explicit congruence level computation for the Gupta-Sidki and Fabrikowski-Gupta groups
  asked in the second paragraph.

Credit: @yhay81
-/

namespace OMA.S_mo_164203

/-- A permutation of infinite binary sequences is a rooted binary tree automorphism if both it
and its inverse preserve all finite prefixes. -/
def isTreeAut (f : Equiv.Perm (ℕ → Bool)) : Prop :=
  ∀ (n : ℕ) (x y : ℕ → Bool), (∀ i < n, x i = y i) →
    (∀ i < n, f x i = f y i) ∧ (∀ i < n, f.symm x i = f.symm y i)

/-- The group of automorphisms of the infinite rooted binary tree. -/
def TreeAut : Subgroup (Equiv.Perm (ℕ → Bool)) where
  carrier := { f | isTreeAut f }
  one_mem' := fun _ _ _ h => ⟨h, h⟩
  mul_mem' := fun hf hg n x y h =>
    ⟨(hf n _ _ (hg n x y h).1).1, (hg n _ _ (hf n x y h).2).2⟩
  inv_mem' := fun hf n x y h => ⟨(hf n x y h).2, (hf n x y h).1⟩

/-- Prepend a bit to an infinite binary sequence. -/
def consBit (b : Bool) (x : ℕ → Bool) : ℕ → Bool
  | 0 => b
  | n + 1 => x n

/-- Drop the first bit of an infinite binary sequence. -/
def tailBit (x : ℕ → Bool) : ℕ → Bool := fun n => x (n + 1)

/-- Function defining Grigorchuk's generator `a` (swaps the first bit). -/
def rawA (x : ℕ → Bool) : ℕ → Bool
  | 0 => !x 0
  | n + 1 => x (n + 1)

/-- Mutual recursion defining Grigorchuk's generators `b`, `c`, `d` at coordinate `n`. -/
def rawBCD : Fin 3 → (ℕ → Bool) → ℕ → Bool
  | _, x, 0 => x 0
  | 0, x, n + 1 => if x 0 then rawBCD 1 (tailBit x) n else rawA (tailBit x) n
  | 1, x, n + 1 => if x 0 then rawBCD 2 (tailBit x) n else rawA (tailBit x) n
  | 2, x, n + 1 => if x 0 then rawBCD 0 (tailBit x) n else tailBit x n

/-- Generator `a` as a tree automorphism (involutive, swaps root subtrees). -/
def genA : TreeAut :=
  ⟨{ toFun := rawA
     invFun := rawA
     left_inv := fun x => funext fun | 0 => Bool.not_not (x 0) | _ + 1 => rfl
     right_inv := fun x => funext fun | 0 => Bool.not_not (x 0) | _ + 1 => rfl },
   fun n x y h => by
     have heq : ∀ i < n, rawA x i = rawA y i := fun i hi => by
       cases i with
       | zero => simp [rawA, h 0 hi]
       | succ k => simp [rawA, h (k + 1) hi]
     exact ⟨heq, heq⟩⟩

/-- Build `genB`, `genC`, or `genD` as a rooted binary tree automorphism. -/
def mkGenBCD (k0 : Fin 3) : TreeAut :=
  ⟨{ toFun := rawBCD k0
     invFun := rawBCD k0
     left_inv := fun x => funext fun n => by
       have hinvol : ∀ (m : ℕ) (k : Fin 3) (y : ℕ → Bool), rawBCD k (rawBCD k y) m = y m := by
         intro m
         induction m with
         | zero => intro k y; simp [rawBCD]
         | succ m ih =>
           intro k y
           fin_cases k
           · dsimp only [rawBCD]
             by_cases hy : y 0 = true
             · simp only [hy]
               have ht1 : tailBit (rawBCD ⟨0, by decide⟩ y) = rawBCD 1 (tailBit y) :=
                 funext fun r => by simp [tailBit, rawBCD, hy]
               rw [ht1]; exact ih 1 (tailBit y)
             · simp only [hy, Bool.false_eq_true, ↓reduceIte]
               have ht0 : tailBit (rawBCD ⟨0, by decide⟩ y) = rawA (tailBit y) :=
                 funext fun r => by simp [tailBit, rawBCD, hy]
               rw [ht0]
               cases m with
               | zero => simp [rawA, tailBit]
               | succ r => simp [rawA, tailBit]
           · dsimp only [rawBCD]
             by_cases hy : y 0 = true
             · simp only [hy]
               have ht2 : tailBit (rawBCD ⟨1, by decide⟩ y) = rawBCD 2 (tailBit y) :=
                 funext fun r => by simp [tailBit, rawBCD, hy]
               rw [ht2]; exact ih 2 (tailBit y)
             · simp only [hy, Bool.false_eq_true, ↓reduceIte]
               have ht0 : tailBit (rawBCD ⟨1, by decide⟩ y) = rawA (tailBit y) :=
                 funext fun r => by simp [tailBit, rawBCD, hy]
               rw [ht0]
               cases m with
               | zero => simp [rawA, tailBit]
               | succ r => simp [rawA, tailBit]
           · dsimp only [rawBCD]
             by_cases hy : y 0 = true
             · simp only [hy]
               have ht0 : tailBit (rawBCD ⟨2, by decide⟩ y) = rawBCD 0 (tailBit y) :=
                 funext fun r => by simp [tailBit, rawBCD, hy]
               rw [ht0]; exact ih 0 (tailBit y)
             · simp only [hy, Bool.false_eq_true, ↓reduceIte]
               have ht0 : tailBit (rawBCD ⟨2, by decide⟩ y) = tailBit y :=
                 funext fun r => by simp [tailBit, rawBCD, hy]
               rw [ht0]; rfl
       exact hinvol n k0 x
     right_inv := fun x => funext fun n => by
       have hinvol : ∀ (m : ℕ) (k : Fin 3) (y : ℕ → Bool), rawBCD k (rawBCD k y) m = y m := by
         intro m
         induction m with
         | zero => intro k y; simp [rawBCD]
         | succ m ih =>
           intro k y
           fin_cases k
           · dsimp only [rawBCD]
             by_cases hy : y 0 = true
             · simp only [hy]
               have ht1 : tailBit (rawBCD ⟨0, by decide⟩ y) = rawBCD 1 (tailBit y) :=
                 funext fun r => by simp [tailBit, rawBCD, hy]
               rw [ht1]; exact ih 1 (tailBit y)
             · simp only [hy, Bool.false_eq_true, ↓reduceIte]
               have ht0 : tailBit (rawBCD ⟨0, by decide⟩ y) = rawA (tailBit y) :=
                 funext fun r => by simp [tailBit, rawBCD, hy]
               rw [ht0]
               cases m with
               | zero => simp [rawA, tailBit]
               | succ r => simp [rawA, tailBit]
           · dsimp only [rawBCD]
             by_cases hy : y 0 = true
             · simp only [hy]
               have ht2 : tailBit (rawBCD ⟨1, by decide⟩ y) = rawBCD 2 (tailBit y) :=
                 funext fun r => by simp [tailBit, rawBCD, hy]
               rw [ht2]; exact ih 2 (tailBit y)
             · simp only [hy, Bool.false_eq_true, ↓reduceIte]
               have ht0 : tailBit (rawBCD ⟨1, by decide⟩ y) = rawA (tailBit y) :=
                 funext fun r => by simp [tailBit, rawBCD, hy]
               rw [ht0]
               cases m with
               | zero => simp [rawA, tailBit]
               | succ r => simp [rawA, tailBit]
           · dsimp only [rawBCD]
             by_cases hy : y 0 = true
             · simp only [hy]
               have ht0 : tailBit (rawBCD ⟨2, by decide⟩ y) = rawBCD 0 (tailBit y) :=
                 funext fun r => by simp [tailBit, rawBCD, hy]
               rw [ht0]; exact ih 0 (tailBit y)
             · simp only [hy, Bool.false_eq_true, ↓reduceIte]
               have ht0 : tailBit (rawBCD ⟨2, by decide⟩ y) = tailBit y :=
                 funext fun r => by simp [tailBit, rawBCD, hy]
               rw [ht0]; rfl
       exact hinvol n k0 x },
   fun n x y h => by
     have hpref : ∀ (m : ℕ) (k : Fin 3) (u v : ℕ → Bool),
         (∀ i < m, u i = v i) → ∀ i < m, rawBCD k u i = rawBCD k v i := by
       intro m
       induction m with
       | zero => intro _ _ _ _ _ hi; omega
       | succ m ih =>
         intro k u v huv i hi
         cases i with
         | zero => simp [rawBCD, huv 0 (by omega)]
         | succ r =>
           have h0 : u 0 = v 0 := huv 0 (by omega)
           have ht : ∀ j < m, tailBit u j = tailBit v j := fun j hj => huv (j + 1) (by omega)
           fin_cases k
           · simp only [rawBCD, h0]
             cases v 0
             · cases r with
               | zero => simp [rawA, ht 0 (by omega)]
               | succ s => simp [rawA, ht (s + 1) (by omega)]
             · exact ih 1 (tailBit u) (tailBit v) ht r (by omega)
           · simp only [rawBCD, h0]
             cases v 0
             · cases r with
               | zero => simp [rawA, ht 0 (by omega)]
               | succ s => simp [rawA, ht (s + 1) (by omega)]
             · exact ih 2 (tailBit u) (tailBit v) ht r (by omega)
           · simp only [rawBCD, h0]
             cases v 0
             · exact ht r (by omega)
             · exact ih 0 (tailBit u) (tailBit v) ht r (by omega)
     exact ⟨hpref n k0 x y h, hpref n k0 x y h⟩⟩

/-- Generator `b = (a, c)` as a tree automorphism. -/
def genB : TreeAut := mkGenBCD 0

/-- Generator `c = (a, d)` as a tree automorphism. -/
def genC : TreeAut := mkGenBCD 1

/-- Generator `d = (1, b)` as a tree automorphism. -/
def genD : TreeAut := mkGenBCD 2

/-- Combine two binary tree automorphisms side-by-side beneath the root. -/
def pairPerm (f g : Equiv.Perm (ℕ → Bool)) : Equiv.Perm (ℕ → Bool) where
  toFun x := consBit (x 0) (if x 0 then g (tailBit x) else f (tailBit x))
  invFun x := consBit (x 0) (if x 0 then g.symm (tailBit x) else f.symm (tailBit x))
  left_inv x := by
    funext n
    cases n with
    | zero => rfl
    | succ m =>
      change (if x 0 then g.symm (if x 0 then g (tailBit x) else f (tailBit x))
        else f.symm (if x 0 then g (tailBit x) else f (tailBit x))) m = x (m + 1)
      cases x 0 <;> simp [tailBit]
  right_inv x := by
    funext n
    cases n with
    | zero => rfl
    | succ m =>
      change (if x 0 then g (if x 0 then g.symm (tailBit x) else f.symm (tailBit x))
        else f (if x 0 then g.symm (tailBit x) else f.symm (tailBit x))) m = x (m + 1)
      cases x 0 <;> simp [tailBit]

/-- Monoid embedding `TreeAut × TreeAut →* TreeAut` acting independently on the two root subtrees. -/
def liftPair : (TreeAut × TreeAut) →* TreeAut where
  toFun p :=
    ⟨pairPerm p.1.1 p.2.1, fun n x y h => by
      cases n with
      | zero => exact ⟨fun _ hi => by omega, fun _ hi => by omega⟩
      | succ m =>
        have h0 : x 0 = y 0 := h 0 (by omega)
        have ht : ∀ j < m, tailBit x j = tailBit y j := fun j hj => h (j + 1) (by omega)
        constructor
        · intro i hi; cases i with
          | zero => exact h0
          | succ r =>
            change (if x 0 then p.2.1 (tailBit x) else p.1.1 (tailBit x)) r =
              (if y 0 then p.2.1 (tailBit y) else p.1.1 (tailBit y)) r
            rw [h0]; cases y 0
            · exact (p.1.2 m _ _ ht).1 r (by omega)
            · exact (p.2.2 m _ _ ht).1 r (by omega)
        · intro i hi; cases i with
          | zero => exact h0
          | succ r =>
            change (if x 0 then p.2.1.symm (tailBit x) else p.1.1.symm (tailBit x)) r =
              (if y 0 then p.2.1.symm (tailBit y) else p.1.1.symm (tailBit y)) r
            rw [h0]; cases y 0
            · exact (p.1.2 m _ _ ht).2 r (by omega)
            · exact (p.2.2 m _ _ ht).2 r (by omega)⟩
  map_one' := by
    apply Subtype.ext; apply Equiv.ext; intro x; funext n
    cases n with
    | zero => rfl
    | succ m =>
      change (if x 0 then tailBit x else tailBit x) m = x (m + 1)
      cases x 0 <;> rfl
  map_mul' p q := by
    apply Subtype.ext; apply Equiv.ext; intro x; funext n
    cases n with
    | zero => rfl
    | succ m =>
      change (if x 0 then (p.2.1 * q.2.1) (tailBit x) else (p.1.1 * q.1.1) (tailBit x)) m =
        (if x 0 then p.2.1 (if x 0 then q.2.1 (tailBit x) else q.1.1 (tailBit x))
          else p.1.1 (if x 0 then q.2.1 (tailBit x) else q.1.1 (tailBit x))) m
      cases x 0 <;> rfl

/-- The first Grigorchuk group `G = ⟨a, b, c, d⟩ ≤ TreeAut`. -/
def G : Subgroup TreeAut :=
  Subgroup.closure {genA, genB, genC, genD}

/-- The branching generator `t = (a b)^2 ∈ G`. -/
def genT : TreeAut := (genA * genB) ^ 2

/-- The branching generator `u = (a b a d)^2 = (1, t) ∈ G`. -/
def genU : TreeAut := (genA * genB * genA * genD) ^ 2

/-- The branching generator `v = (b a d a)^2 = (t, 1) ∈ G`. -/
def genV : TreeAut := (genB * genA * genD * genA) ^ 2

/-- Grigorchuk's index-16 self-replicating subgroup `K = ⟨t, u, v⟩ ≤ TreeAut`. -/
def K : Subgroup TreeAut :=
  Subgroup.closure {genT, genU, genV}

/-- `K` viewed as a subgroup of `G`. -/
def KInG : Subgroup G := K.subgroupOf G

/-- `K_1 := ψ⁻¹(K × K)`, the image of `K × K` under `liftPair`. -/
def K1 : Subgroup TreeAut := (K.prod K).map liftPair

/-- `K_2 := ψ₂⁻¹(K^4)`, the image of `K_1 × K_1` under `liftPair`. -/
def K2 : Subgroup TreeAut := (K1.prod K1).map liftPair

/-- The full statement for Grigorchuk's index-16 branching subgroup `K`:
`K ≤ G`, `K ◁ G`, `[G : K] = 16`, `G / K ≃* D_8 × C_2`, `K_1 ≤ K`, `K_1 ◁ K`,
`K / K_1 ≃* C_4`, `K_1 ≃* K × K`, `K_2 ≤ K_1`, `K_2 ◁ K`, and `K_2 ≃* (K × K) × (K × K)`. -/
def MainClaim : Prop :=
  K ≤ G ∧
  KInG.index = 16 ∧
  (∃ _h : KInG.Normal, @Nonempty ((G ⧸ KInG) ≃* (DihedralGroup 4 × Multiplicative (ZMod 2)))) ∧
  K1 ≤ K ∧
  (∃ _h : (K1.subgroupOf K).Normal, @Nonempty ((K ⧸ K1.subgroupOf K) ≃* Multiplicative (ZMod 4))) ∧
  Nonempty (K1 ≃* (K × K)) ∧
  K2 ≤ K1 ∧
  (K2.subgroupOf K).Normal ∧
  Nonempty (K2 ≃* ((K × K) × (K × K)))

theorem main : MainClaim := by sorry

end OMA.S_mo_164203
