import Mathlib.Algebra.Group.Defs

/-!
# MathOverflow 73495 — Six-Term Exact Sequences in E-Theory for Nonseparable C*-Algebras

This statement formalizes the homological and limit-theoretic structure underlying the
MathOverflow 73495 question: whether the two six-term exact sequences in Connes–Higson
`E`-theory extend to nonseparable `C*`-algebras, comparing the covariant variable
(e.g. `K_*(B) = E(ℂ, B)` and `E(A, B)` for separable `A` and arbitrary nonseparable `B`)
with the contravariant variable (`E(A, B)` for nonseparable `A`).

We formalize four core results:
1. **Six-Term Exact Sequences from Bott Periodicity (Covariant & Contravariant)**:
   Any long exact sequence of abelian groups `(H_n(J) → H_n(A) → H_n(B) → H_{n+1}(J))`
   equipped with natural Bott periodicity isomorphisms `H_2(X) ≃ H_0(X)` yields a
   six-term exact sequence; dually, any contravariant Bott-periodic long exact sequence
   yields the contravariant six-term exact sequence.
2. **Exactness of Directed Colimits of Six-Term Exact Sequences (Nonseparable Second Variable)**:
   For any directed poset `P` and any directed system of six-term exact sequences of abelian
   groups (modeling `E(A, B) = colim E(A, B_λ)` over separable subalgebras `B_λ ⊆ B`,
   including `K_*(B) = E(ℂ, B)`), the induced sequence on explicit directed colimits
   `DirColim` is exact at all six vertices.
3. **Inverse Limits: Left-Exactness and Mittag-Leffler Exactness**:
   For any `ℕ`-indexed inverse system of short exact sequences of abelian groups, the
   inverse limit sequence `0 → InvLim A → InvLim B → InvLim C` is always left-exact; if the
   transition maps `tA n : A (n + 1) → A n` are surjective (the Mittag-Leffler `lim¹ = 0`
   condition), then `InvLim B → InvLim C` is also surjective.
4. **Explicit `lim¹ ≠ 0` Obstruction (Contravariant Nonseparable Failure)**:
   On the explicit `ℕ`-indexed inverse system of short exact sequences
   `0 → ℤ →[·2^n] ℤ →[mod 2^n] Fin (2^n) → 0` with transition maps `(·2, id, mod 2^n)`,
   every finite stage `n` is exact (hence forms a valid six-term exact sequence with zero
   odd degree), yet the induced inverse-limit map `InvLim B → InvLim C` is NOT surjective,
   witnessed by the explicit `2`-adic element `-1/3 ∈ ℤ₂ \ ℤ`.
-/

namespace OMA.S_mo_73495

/-- Additive group homomorphism between `AddCommGroup`s. -/
structure AbHom (A B : Type) [AddCommGroup A] [AddCommGroup B] where
  toFun : A → B
  map_add : ∀ x y, toFun (x + y) = toFun x + toFun y
  map_zero : toFun 0 = 0

/-- Exactness at the middle term of `A →[f] B →[g] C`: `ker g = im f`. -/
def IsExactAt {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (f : AbHom A B) (g : AbHom B C) : Prop :=
  ∀ y : B, g.toFun y = 0 ↔ ∃ x : A, f.toFun x = y

/-- A cyclic six-term exact sequence
`A0 →[i0] B0 →[p0] C0 →[d0] A1 →[i1] B1 →[p1] C1 →[d1] A0`. -/
def IsSixTermExact {A0 B0 C0 A1 B1 C1 : Type}
    [AddCommGroup A0] [AddCommGroup B0] [AddCommGroup C0]
    [AddCommGroup A1] [AddCommGroup B1] [AddCommGroup C1]
    (i0 : AbHom A0 B0) (p0 : AbHom B0 C0) (d0 : AbHom C0 A1)
    (i1 : AbHom A1 B1) (p1 : AbHom B1 C1) (d1 : AbHom C1 A0) : Prop :=
  IsExactAt d1 i0 ∧
  IsExactAt i0 p0 ∧
  IsExactAt p0 d0 ∧
  IsExactAt d0 i1 ∧
  IsExactAt i1 p1 ∧
  IsExactAt p1 d1

/-- Composition of additive group homomorphisms. -/
def abComp {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (g : AbHom B C) (f : AbHom A B) : AbHom A C where
  toFun := fun x => g.toFun (f.toFun x)
  map_add := fun x y => by rw [f.map_add, g.map_add]
  map_zero := by rw [f.map_zero, g.map_zero]

/-- A directed poset with a base index. -/
structure DirPoset where
  I : Type
  le : I → I → Prop
  le_refl : ∀ i, le i i
  le_trans : ∀ {i j k}, le i j → le j k → le i k
  directed : ∀ i j, ∃ k, le i k ∧ le j k
  base : I

/-- A directed system of abelian groups indexed by a directed poset `P`. -/
structure DirSys (P : DirPoset) where
  G : P.I → Type
  inst : ∀ i, AddCommGroup (G i)
  map : ∀ {i j}, P.le i j → G i → G j
  map_add : ∀ {i j} (h : P.le i j) (x y : G i),
    let _ := inst i; let _ := inst j; map h (x + y) = map h x + map h y
  map_zero : ∀ {i j} (h : P.le i j),
    let _ := inst i; let _ := inst j; map h 0 = 0
  map_refl : ∀ i (x : G i), map (P.le_refl i) x = x
  map_trans : ∀ {i j k} (h1 : P.le i j) (h2 : P.le j k) (x : G i),
    map h2 (map h1 x) = map (P.le_trans h1 h2) x

/-- A compatible morphism between directed systems of abelian groups. -/
structure DirSysHom {P : DirPoset} (D1 D2 : DirSys P) where
  hom : ∀ i, D1.G i → D2.G i
  hom_add : ∀ i (x y : D1.G i),
    let _ := D1.inst i; let _ := D2.inst i; hom i (x + y) = hom i x + hom i y
  hom_zero : ∀ i,
    let _ := D1.inst i; let _ := D2.inst i; hom i 0 = 0
  comm : ∀ {i j} (h : P.le i j) (x : D1.G i),
    D2.map h (hom i x) = hom j (D1.map h x)

/-- Equivalence relation defining the directed colimit of `D`. -/
def DirEquiv {P : DirPoset} (D : DirSys P) (p q : Σ i, D.G i) : Prop :=
  ∃ k, ∃ (h1 : P.le p.1 k) (h2 : P.le q.1 k), D.map h1 p.2 = D.map h2 q.2

/-- Explicit directed colimit of a directed system `D`. -/
def DirColim {P : DirPoset} (D : DirSys P) : Type :=
  Quot (DirEquiv D)

/-- Zero element of the directed colimit `DirColim D`. -/
def dirZero {P : DirPoset} (D : DirSys P) : DirColim D :=
  let _ := D.inst P.base
  Quot.mk (DirEquiv D) ⟨P.base, 0⟩

/-- Induced map on directed colimits from a morphism of directed systems. -/
def dirColimMap {P : DirPoset} {D1 D2 : DirSys P} (f : DirSysHom D1 D2) :
    DirColim D1 → DirColim D2 :=
  Quot.lift
    (fun p => Quot.mk (DirEquiv D2) ⟨p.1, f.hom p.1 p.2⟩)
    (fun p q h => by
      rcases h with ⟨k, h1, h2, heq⟩
      apply Quot.sound
      refine ⟨k, h1, h2, ?_⟩
      rw [f.comm h1 p.2, f.comm h2 q.2, heq])

/-- Exactness at the middle term of `DirColim D1 →[f] DirColim D2 →[g] DirColim D3`. -/
def IsDirColimExactAt {P : DirPoset} {D1 D2 D3 : DirSys P}
    (f : DirSysHom D1 D2) (g : DirSysHom D2 D3) : Prop :=
  ∀ y : DirColim D2, dirColimMap g y = dirZero D3 ↔ ∃ x : DirColim D1, dirColimMap f x = y

/-- An `ℕ`-indexed inverse system of abelian groups. -/
structure NatInvSys where
  G : Nat → Type
  inst : ∀ n, AddCommGroup (G n)
  t : ∀ n, G (n + 1) → G n
  t_add : ∀ n (x y : G (n + 1)),
    let _ := inst (n + 1); let _ := inst n; t n (x + y) = t n x + t n y
  t_zero : ∀ n,
    let _ := inst (n + 1); let _ := inst n; t n 0 = 0

/-- Compatible morphism of `ℕ`-indexed inverse systems. -/
structure NatInvHom (S1 S2 : NatInvSys) where
  hom : ∀ n, S1.G n → S2.G n
  hom_add : ∀ n (x y : S1.G n),
    let _ := S1.inst n; let _ := S2.inst n; hom n (x + y) = hom n x + hom n y
  hom_zero : ∀ n,
    let _ := S1.inst n; let _ := S2.inst n; hom n 0 = 0
  comm : ∀ n (x : S1.G (n + 1)), S2.t n (hom (n + 1) x) = hom n (S1.t n x)

/-- Explicit inverse limit of an `ℕ`-indexed inverse system. -/
def InvLim (S : NatInvSys) : Type :=
  { x : ∀ n, S.G n // ∀ n, S.t n (x (n + 1)) = x n }

/-- Zero element of `InvLim S`. -/
def invLimZero (S : NatInvSys) : InvLim S :=
  ⟨fun n => let _ := S.inst n; 0, fun n => S.t_zero n⟩

/-- Induced map on inverse limits. -/
def invLimMap {S1 S2 : NatInvSys} (f : NatInvHom S1 S2) (x : InvLim S1) : InvLim S2 :=
  ⟨fun n => f.hom n (x.1 n), fun n => by rw [f.comm n (x.1 (n + 1)), x.2 n]⟩

/-- Recursive power of two in `ℤ` for the explicit `lim¹` obstruction system. -/
def twoPowInt : Nat → Int
  | 0 => 1
  | n + 1 => 2 * twoPowInt n

/-- Stage-`n` projection `ℤ → Fin (2 ^ n)` taking `b` to `b mod 2^n`. -/
def modTwoPow (n : Nat) (b : Int) : Fin (2 ^ n) :=
  ⟨(b % (2 ^ n : Nat)).toNat, by
    have hpos : (0 : Int) < (2 ^ n : Nat) := by
      have : 0 < 2 ^ n := Nat.pow_pos (by decide : 0 < 2)
      omega
    have hnonneg : 0 ≤ b % (2 ^ n : Nat) := Int.emod_nonneg b (by omega)
    have hlt : b % (2 ^ n : Nat) < (2 ^ n : Nat) := Int.emod_lt_of_pos b hpos
    omega⟩

/-- Transition map `Fin (2 ^ (n + 1)) → Fin (2 ^ n)` reducing modulo `2 ^ n`. -/
def projTwoPow (n : Nat) (c : Fin (2 ^ (n + 1))) : Fin (2 ^ n) :=
  ⟨c.val % 2 ^ n, Nat.mod_lt c.val (Nat.pow_pos (by decide : 0 < 2))⟩

/-- Main theorem for MathOverflow 73495:
six-term exact sequences from Bott periodicity (covariant & contravariant), exactness of
directed colimits of six-term exact sequences (nonseparable second variable), left-exactness
and Mittag-Leffler exactness of inverse limits, and the explicit `lim¹ ≠ 0` obstruction for
inverse limits (nonseparable first variable). -/
theorem main :
    -- Part 1: Bott-periodic long exact sequence yields a 6-term exact sequence
    (∀ (A0 B0 C0 A1 B1 C1 A2 : Type)
       [AddCommGroup A0] [AddCommGroup B0] [AddCommGroup C0]
       [AddCommGroup A1] [AddCommGroup B1] [AddCommGroup C1]
       [AddCommGroup A2]
       (i0 : AbHom A0 B0) (p0 : AbHom B0 C0) (d0 : AbHom C0 A1)
       (i1 : AbHom A1 B1) (p1 : AbHom B1 C1) (d1 : AbHom C1 A2)
       (β : AbHom A2 A0) (βinv : AbHom A0 A2),
       (∀ x, β.toFun (βinv.toFun x) = x) →
       (∀ y, βinv.toFun (β.toFun y) = y) →
       (∀ y, i0.toFun (β.toFun y) = 0 ↔ ∃ x, d1.toFun x = y) →
       IsExactAt i0 p0 →
       IsExactAt p0 d0 →
       IsExactAt d0 i1 →
       IsExactAt i1 p1 →
       IsExactAt p1 d1 →
       IsSixTermExact i0 p0 d0 i1 p1 (abComp β d1)) ∧
    -- Part 2: Exactness of directed colimits of six-term exact sequences
    (∀ (P : DirPoset) (A0 B0 C0 A1 B1 C1 : DirSys P)
       (i0 : DirSysHom A0 B0) (p0 : DirSysHom B0 C0) (d0 : DirSysHom C0 A1)
       (i1 : DirSysHom A1 B1) (p1 : DirSysHom B1 C1) (d1 : DirSysHom C1 A0),
       (∀ k, let _ := A0.inst k; let _ := B0.inst k; let _ := C0.inst k
             let _ := A1.inst k; let _ := B1.inst k; let _ := C1.inst k
             (∀ y, i0.hom k y = 0 ↔ ∃ x, d1.hom k x = y) ∧
             (∀ y, p0.hom k y = 0 ↔ ∃ x, i0.hom k x = y) ∧
             (∀ y, d0.hom k y = 0 ↔ ∃ x, p0.hom k x = y) ∧
             (∀ y, i1.hom k y = 0 ↔ ∃ x, d0.hom k x = y) ∧
             (∀ y, p1.hom k y = 0 ↔ ∃ x, i1.hom k x = y) ∧
             (∀ y, d1.hom k y = 0 ↔ ∃ x, p1.hom k x = y)) →
       IsDirColimExactAt d1 i0 ∧
       IsDirColimExactAt i0 p0 ∧
       IsDirColimExactAt p0 d0 ∧
       IsDirColimExactAt d0 i1 ∧
       IsDirColimExactAt i1 p1 ∧
       IsDirColimExactAt p1 d1) ∧
    -- Part 3: Inverse limits are always left-exact, and fully exact under Mittag-Leffler surjectivity
    (∀ (A B C : NatInvSys) (f : NatInvHom A B) (g : NatInvHom B C),
       (∀ n x y, f.hom n x = f.hom n y → x = y) →
       (∀ n y, let _ := C.inst n; g.hom n y = 0 ↔ ∃ x, f.hom n x = y) →
       (∀ x y : InvLim A, invLimMap f x = invLimMap f y → x = y) ∧
       (∀ y : InvLim B, invLimMap g y = invLimZero C ↔ ∃ x : InvLim A, invLimMap f x = y) ∧
       ((∀ n z, ∃ y, g.hom n y = z) →
        (∀ n a, ∃ a', A.t n a' = a) →
        ∀ z : InvLim C, ∃ y : InvLim B, invLimMap g y = z)) ∧
    -- Part 4: Explicit `lim¹ ≠ 0` obstruction on `0 → ℤ →[·2^n] ℤ →[mod 2^n] Fin (2^n) → 0`
    ((∀ n (a1 a2 : Int), twoPowInt n * a1 = twoPowInt n * a2 → a1 = a2) ∧
     (∀ n (b : Int), (modTwoPow n b).val = 0 ↔ ∃ a : Int, twoPowInt n * a = b) ∧
     (∀ n (c : Fin (2 ^ n)), ∃ b : Int, modTwoPow n b = c) ∧
     (∀ n (a : Int), twoPowInt (n + 1) * a = twoPowInt n * (2 * a)) ∧
     (∀ n (b : Int), projTwoPow n (modTwoPow (n + 1) b) = modTwoPow n b) ∧
     (∃ c : ∀ n, Fin (2 ^ n),
        (∀ n, projTwoPow n (c (n + 1)) = c n) ∧
        ¬ ∃ b : Int, ∀ n, modTwoPow n b = c n)) := by
  sorry

end OMA.S_mo_73495
