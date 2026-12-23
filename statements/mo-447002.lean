import Mathlib.Logic.Equiv.Defs

/-!
# Equational Bases for Laws of Groups under Products and Presentations (MO 447002)

We formalize the universal-algebraic structure of group laws (identities) for
direct products, semidirect products, and finite presentations:

1. **Direct products (`Id(G × H) = Id(G) ∩ Id(H)`) & complete finite bases**:
   - A group word `w` is a law of `G × H` iff it is a law of both `G` and `H`.
   - If `u` is a law of `G` and `v` is a law of `H`, then the commutator word
     `[u, shift k v]` (on disjoint variables) is a law of `G × H`.
   - For all `m, n > 0`, `w` is a law of `ℤ/mℤ × ℤ/nℤ` iff both `m` and `n` divide
     the exponent sum of every variable in `w`; consequently, the two-law set
     `{[x, y] = 1, x^(lcm m n) = 1}` is a **complete finite equational basis** for
     `ℤ/mℤ × ℤ/nℤ` (every group satisfying these two laws satisfies every law of
     `ℤ/mℤ × ℤ/nℤ`).
   - Negative witness: `x^2 = 1` holds in `ℤ/2ℤ` and `x^3 = 1` holds in `ℤ/3ℤ`,
     yet neither holds in `ℤ/2ℤ × ℤ/3ℤ`.
2. **Semidirect products (Neumann variety product) & dependence on the action**:
   - For any semidirect product `N ⋊_φ H`, if `u` is a law of `N` and `v` is a law
     of `H`, then every substitution `substWord u (fun i => v_i)` of laws of `H`
     into `u` is a law of `N ⋊_φ H`.
   - Concrete realization on `S_3 ≅ ℤ/3ℤ ⋊_inv ℤ/2ℤ`: `S_3` satisfies the
     metabelian law `[[x, y], [z, w]] = 1`, `x^6 = 1`, and `[x^2, y^2] = 1`.
   - Negative witness: `ℤ/3ℤ ⋊_triv ℤ/2ℤ` satisfies `[x, y] = 1`, whereas
     `ℤ/3ℤ ⋊_inv ℤ/2ℤ` does not, proving that the laws of a semidirect product
     depend genuinely on the action `φ`.
3. **Birkhoff HSP preservation & presentations vs. laws**:
   - Group laws are preserved under surjective homomorphisms (H), subgroups (S),
     and direct products (P).
   - Negative witness: in `S_3 = ℤ/3ℤ ⋊_inv ℤ/2ℤ`, the generator `s = (0, 1)`
     satisfies the defining relation `s^2 = 1`, yet `x^2 = 1` is not a law of `S_3`.
-/

namespace OMA.S_mo_447002

/-- A self-contained group structure on a type `G`. -/
structure Grp where
  Carrier : Type
  one : Carrier
  mul : Carrier → Carrier → Carrier
  inv : Carrier → Carrier
  mul_assoc : ∀ a b c : Carrier, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a : Carrier, mul one a = a
  mul_one : ∀ a : Carrier, mul a one = a
  inv_mul : ∀ a : Carrier, mul (inv a) a = one
  mul_inv : ∀ a : Carrier, mul a (inv a) = one

/-- A group homomorphism. -/
structure GrpHom (G H : Grp) where
  toFun : G.Carrier → H.Carrier
  map_mul : ∀ a b : G.Carrier, toFun (G.mul a b) = H.mul (toFun a) (toFun b)

/-- A group action of `H` on `N` by automorphisms (for semidirect products). -/
structure GrpAction (H N : Grp) where
  act : H.Carrier → N.Carrier → N.Carrier
  act_one : ∀ n : N.Carrier, act H.one n = n
  act_mul : ∀ h₁ h₂ : H.Carrier, ∀ n : N.Carrier,
    act (H.mul h₁ h₂) n = act h₁ (act h₂ n)
  act_hom : ∀ h : H.Carrier, ∀ n₁ n₂ : N.Carrier,
    act h (N.mul n₁ n₂) = N.mul (act h n₁) (act h n₂)

/-- Direct product of two groups. -/
def prodGrp (G H : Grp) : Grp where
  Carrier := G.Carrier × H.Carrier
  one := (G.one, H.one)
  mul := fun a b => (G.mul a.1 b.1, H.mul a.2 b.2)
  inv := fun a => (G.inv a.1, H.inv a.2)
  mul_assoc := fun a b c => Prod.ext (G.mul_assoc a.1 b.1 c.1) (H.mul_assoc a.2 b.2 c.2)
  one_mul := fun a => Prod.ext (G.one_mul a.1) (H.one_mul a.2)
  mul_one := fun a => Prod.ext (G.mul_one a.1) (H.mul_one a.2)
  inv_mul := fun a => Prod.ext (G.inv_mul a.1) (H.inv_mul a.2)
  mul_inv := fun a => Prod.ext (G.mul_inv a.1) (H.mul_inv a.2)

/-- Semidirect product `N ⋊_φ H` with multiplication `(n₁, h₁)(n₂, h₂) = (n₁ · φ(h₁)(n₂), h₁ h₂)`. -/
def semidirectGrp (N H : Grp) (φ : GrpAction H N) : Grp where
  Carrier := N.Carrier × H.Carrier
  one := (N.one, H.one)
  mul := fun a b => (N.mul a.1 (φ.act a.2 b.1), H.mul a.2 b.2)
  inv := fun a => (φ.act (H.inv a.2) (N.inv a.1), H.inv a.2)
  mul_assoc := fun a b c => by
    apply Prod.ext
    · change N.mul (N.mul a.1 (φ.act a.2 b.1)) (φ.act (H.mul a.2 b.2) c.1) =
        N.mul a.1 (φ.act a.2 (N.mul b.1 (φ.act b.2 c.1)))
      rw [φ.act_hom, φ.act_mul, N.mul_assoc]
    · exact H.mul_assoc a.2 b.2 c.2
  one_mul := fun a => by
    apply Prod.ext
    · change N.mul N.one (φ.act H.one a.1) = a.1
      rw [φ.act_one, N.one_mul]
    · exact H.one_mul a.2
  mul_one := fun a => by
    apply Prod.ext
    · change N.mul a.1 (φ.act a.2 N.one) = a.1
      have h1 : φ.act a.2 N.one = N.one := by
        have hm := φ.act_hom a.2 N.one N.one
        rw [N.one_mul] at hm
        have hmul := congrArg (N.mul (N.inv (φ.act a.2 N.one))) hm
        rw [N.inv_mul, ← N.mul_assoc, N.inv_mul, N.one_mul] at hmul
        exact hmul.symm
      rw [h1, N.mul_one]
    · exact H.mul_one a.2
  inv_mul := fun a => by
    apply Prod.ext
    · change N.mul (φ.act (H.inv a.2) (N.inv a.1)) (φ.act (H.inv a.2) a.1) = N.one
      rw [← φ.act_hom, N.inv_mul]
      have hm := φ.act_hom (H.inv a.2) N.one N.one
      rw [N.one_mul] at hm
      have hmul := congrArg (N.mul (N.inv (φ.act (H.inv a.2) N.one))) hm
      rw [N.inv_mul, ← N.mul_assoc, N.inv_mul, N.one_mul] at hmul
      exact hmul.symm
    · exact H.inv_mul a.2
  mul_inv := fun a => by
    apply Prod.ext
    · change N.mul a.1 (φ.act a.2 (φ.act (H.inv a.2) (N.inv a.1))) = N.one
      rw [← φ.act_mul, H.mul_inv, φ.act_one, N.mul_inv]
    · exact H.mul_inv a.2

/-- A group word over countably many variables `Nat`. -/
inductive Word : Type
  | one : Word
  | var : Nat → Word
  | inv : Word → Word
  | mul : Word → Word → Word

/-- Evaluate a group word in a group `G` under variable assignment `ρ : Nat → G.Carrier`. -/
def evalWord (G : Grp) (ρ : Nat → G.Carrier) : Word → G.Carrier
  | .one => G.one
  | .var i => ρ i
  | .inv w => G.inv (evalWord G ρ w)
  | .mul w₁ w₂ => G.mul (evalWord G ρ w₁) (evalWord G ρ w₂)

/-- A word `w` is a law (identity) of `G` if `evalWord G ρ w = 1` for all `ρ`. -/
def HoldsIn (G : Grp) (w : Word) : Prop :=
  ∀ ρ : Nat → G.Carrier, evalWord G ρ w = G.one

/-- Substitute each variable `i` in `u` by a word `σ i`. -/
def substWord (u : Word) (σ : Nat → Word) : Word :=
  match u with
  | .one => .one
  | .var i => σ i
  | .inv w => .inv (substWord w σ)
  | .mul w₁ w₂ => .mul (substWord w₁ σ) (substWord w₂ σ)

/-- Commutator word `[w₁, w₂] = w₁⁻¹ · w₂⁻¹ · w₁ · w₂`. -/
def commWord (w₁ w₂ : Word) : Word :=
  .mul (.mul (.mul (.inv w₁) (.inv w₂)) w₁) w₂

/-- Power word `w^n` for `n : Nat`. -/
def powWord (w : Word) : Nat → Word
  | 0 => .one
  | n + 1 => .mul (powWord w n) w

/-- Total exponent sum of variable `i` in a group word `w`. -/
def expSum (i : Nat) : Word → Int
  | .one => 0
  | .var j => if j = i then 1 else 0
  | .inv w => -(expSum i w)
  | .mul w₁ w₂ => expSum i w₁ + expSum i w₂

/-- Cyclic group `ℤ/mℤ` (for `m > 0`) realized on `Fin m` under addition mod `m`. -/
def zmodGrp (m : Nat) (hm : 0 < m) : Grp where
  Carrier := Fin m
  one := ⟨0, hm⟩
  mul := fun a b => ⟨(a.val + b.val) % m, Nat.mod_lt _ hm⟩
  inv := fun a => ⟨(m - a.val) % m, Nat.mod_lt _ hm⟩
  mul_assoc := fun a b c => by
    apply Fin.ext
    change ((a.val + b.val) % m + c.val) % m = (a.val + (b.val + c.val) % m) % m
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc,
        Nat.add_mod a.val, ← Nat.mod_mod (b.val + c.val) m, ← Nat.add_mod, Nat.mod_mod]
  one_mul := fun a => by
    apply Fin.ext
    change (0 + a.val) % m = a.val
    rw [Nat.zero_add, Nat.mod_eq_of_lt a.isLt]
  mul_one := fun a => by
    apply Fin.ext
    change (a.val + 0) % m = a.val
    rw [Nat.add_zero, Nat.mod_eq_of_lt a.isLt]
  inv_mul := fun a => by
    apply Fin.ext
    change ((m - a.val) % m + a.val) % m = 0
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.sub_add_cancel (Nat.le_of_lt a.isLt),
        Nat.mod_self]
  mul_inv := fun a => by
    apply Fin.ext
    change (a.val + (m - a.val) % m) % m = 0
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_comm,
        Nat.sub_add_cancel (Nat.le_of_lt a.isLt), Nat.mod_self]

/-- Trivial action of `H` on `N`. -/
def trivAction (H N : Grp) : GrpAction H N where
  act := fun _ n => n
  act_one := fun _ => rfl
  act_mul := fun _ _ _ => rfl
  act_hom := fun _ _ _ => rfl

/-- Inversion action of `ℤ/2ℤ` on `ℤ/3ℤ` (yielding `S_3 = ℤ/3ℤ ⋊_inv ℤ/2ℤ`). -/
def s3Action : GrpAction (zmodGrp 2 (by decide)) (zmodGrp 3 (by decide)) where
  act := fun h n => if h.val = 0 then n else (zmodGrp 3 (by decide)).inv n
  act_one := fun _ => rfl
  act_mul := fun h₁ h₂ n => by
    rcases h₁ with ⟨v₁, hv₁⟩
    rcases h₂ with ⟨v₂, hv₂⟩
    rcases n with ⟨vn, hvn⟩
    have hv1 : v₁ = 0 ∨ v₁ = 1 := by
      cases v₁ with
      | zero => exact Or.inl rfl
      | succ v₁' =>
        cases v₁' with
        | zero => exact Or.inr rfl
        | succ v₁'' => exact absurd (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ hv₁)) (Nat.not_succ_le_zero v₁'')
    have hv2 : v₂ = 0 ∨ v₂ = 1 := by
      cases v₂ with
      | zero => exact Or.inl rfl
      | succ v₂' =>
        cases v₂' with
        | zero => exact Or.inr rfl
        | succ v₂'' => exact absurd (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ hv₂)) (Nat.not_succ_le_zero v₂'')
    have hvn' : vn = 0 ∨ vn = 1 ∨ vn = 2 := by
      cases vn with
      | zero => exact Or.inl rfl
      | succ vn' =>
        cases vn' with
        | zero => exact Or.inr (Or.inl rfl)
        | succ vn'' =>
          cases vn'' with
          | zero => exact Or.inr (Or.inr rfl)
          | succ vn''' => exact absurd (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ hvn))) (Nat.not_succ_le_zero vn''')
    rcases hv1 with rfl | rfl <;> rcases hv2 with rfl | rfl <;>
      rcases hvn' with rfl | rfl | rfl <;> exact Fin.ext (by simp [zmodGrp])
  act_hom := fun h n₁ n₂ => by
    rcases h with ⟨vh, hvh⟩
    rcases n₁ with ⟨v₁, hv₁⟩
    rcases n₂ with ⟨v₂, hv₂⟩
    have hvh' : vh = 0 ∨ vh = 1 := by
      cases vh with
      | zero => exact Or.inl rfl
      | succ vh' =>
        cases vh' with
        | zero => exact Or.inr rfl
        | succ vh'' => exact absurd (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ hvh)) (Nat.not_succ_le_zero vh'')
    have hv1 : v₁ = 0 ∨ v₁ = 1 ∨ v₁ = 2 := by
      cases v₁ with
      | zero => exact Or.inl rfl
      | succ v₁' =>
        cases v₁' with
        | zero => exact Or.inr (Or.inl rfl)
        | succ v₁'' =>
          cases v₁'' with
          | zero => exact Or.inr (Or.inr rfl)
          | succ v₁''' => exact absurd (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ hv₁))) (Nat.not_succ_le_zero v₁''')
    have hv2 : v₂ = 0 ∨ v₂ = 1 ∨ v₂ = 2 := by
      cases v₂ with
      | zero => exact Or.inl rfl
      | succ v₂' =>
        cases v₂' with
        | zero => exact Or.inr (Or.inl rfl)
        | succ v₂'' =>
          cases v₂'' with
          | zero => exact Or.inr (Or.inr rfl)
          | succ v₂''' => exact absurd (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ hv₂))) (Nat.not_succ_le_zero v₂''')
    rcases hvh' with rfl | rfl <;> rcases hv1 with rfl | rfl | rfl <;>
      rcases hv2 with rfl | rfl | rfl <;> exact Fin.ext (by simp [zmodGrp])

/-- Symmetric group `S_3` realized as `ℤ/3ℤ ⋊_inv ℤ/2ℤ`. -/
def s3Grp : Grp :=
  semidirectGrp (zmodGrp 3 (by decide)) (zmodGrp 2 (by decide)) s3Action

/--
Main theorem answering MO 447002:
1. **Direct products & complete finite bases**:
   (a) `HoldsIn (prodGrp G H) w ↔ HoldsIn G w ∧ HoldsIn H w`.
   (b) If `HoldsIn G u` and `HoldsIn H v`, then `HoldsIn (prodGrp G H) (commWord u v)`.
   (c) Exact characterization & complete finite equational basis for `ℤ/mℤ × ℤ/nℤ`:
       for all `m, n > 0`, `HoldsIn (prodGrp (zmodGrp m hm) (zmodGrp n hn)) w ↔
       ∀ i, (m : Int) ∣ expSum i w ∧ (n : Int) ∣ expSum i w`, and any group `K`
       satisfying `{[x, y] = 1, x^(lcm m n) = 1}` satisfies every law of `ℤ/mℤ × ℤ/nℤ`.
   (d) Negative witness: `x^2 = 1` holds in `ℤ/2ℤ`, `x^3 = 1` holds in `ℤ/3ℤ`,
       yet neither holds in `ℤ/2ℤ × ℤ/3ℤ`.
2. **Semidirect products & action dependence**:
   (a) Neumann variety product law: for any `N ⋊_φ H`, if `HoldsIn N u` and
       `∀ i, HoldsIn H (σ i)`, then `HoldsIn (semidirectGrp N H φ) (substWord u σ)`.
   (b) Concrete laws derived for `S_3 = ℤ/3ℤ ⋊_inv ℤ/2ℤ`:
       `[[x, y], [z, w]] = 1`, `x^6 = 1`, and `[x^2, y^2] = 1`.
   (c) Negative witness: `ℤ/3ℤ ⋊_triv ℤ/2ℤ` satisfies `[x, y] = 1`, whereas
       `S_3 = ℤ/3ℤ ⋊_inv ℤ/2ℤ` does not.
3. **Birkhoff HSP preservation & presentations vs. laws**:
   (a) Laws are preserved under surjective homomorphisms (H) and injective homomorphisms (S).
   (b) Negative witness: in `S_3`, the generator `s = (0, 1)` satisfies `s^2 = 1`,
       yet `x^2 = 1` is not a law of `S_3`.
-/
theorem main :
    -- 1(a): Exact direct product law characterization
    (∀ (G H : Grp) (w : Word), HoldsIn (prodGrp G H) w ↔ HoldsIn G w ∧ HoldsIn H w) ∧
    -- 1(b): Commutator of factor laws holds in direct product
    (∀ (G H : Grp) (u v : Word), HoldsIn G u → HoldsIn H v →
      HoldsIn (prodGrp G H) (commWord u v)) ∧
    -- 1(c): Complete finite equational basis {[x,y]=1, x^(lcm m n)=1} for ℤ/mℤ × ℤ/nℤ
    (∀ (m n : Nat) (hm : 0 < m) (hn : 0 < n),
      (∀ w : Word,
        HoldsIn (prodGrp (zmodGrp m hm) (zmodGrp n hn)) w ↔
          ∀ i : Nat, (m : Int) ∣ expSum i w ∧ (n : Int) ∣ expSum i w) ∧
      (∀ K : Grp,
        HoldsIn K (commWord (.var 0) (.var 1)) →
        HoldsIn K (powWord (.var 0) (Nat.lcm m n)) →
        ∀ w : Word, HoldsIn (prodGrp (zmodGrp m hm) (zmodGrp n hn)) w → HoldsIn K w)) ∧
    -- 1(d): Negative witness — factor laws need not hold in direct product
    (HoldsIn (zmodGrp 2 (by decide)) (powWord (.var 0) 2) ∧
     HoldsIn (zmodGrp 3 (by decide)) (powWord (.var 0) 3) ∧
     ¬ HoldsIn (prodGrp (zmodGrp 2 (by decide)) (zmodGrp 3 (by decide))) (powWord (.var 0) 2) ∧
     ¬ HoldsIn (prodGrp (zmodGrp 2 (by decide)) (zmodGrp 3 (by decide))) (powWord (.var 0) 3)) ∧
    -- 2(a): Semidirect product substitution law (Neumann variety product)
    (∀ (N H : Grp) (φ : GrpAction H N) (u : Word) (σ : Nat → Word),
      HoldsIn N u → (∀ i : Nat, HoldsIn H (σ i)) →
      HoldsIn (semidirectGrp N H φ) (substWord u σ)) ∧
    -- 2(b): Concrete laws of S_3 = ℤ/3ℤ ⋊_inv ℤ/2ℤ
    (HoldsIn s3Grp (commWord (commWord (.var 0) (.var 1)) (commWord (.var 2) (.var 3))) ∧
     HoldsIn s3Grp (powWord (.var 0) 6) ∧
     HoldsIn s3Grp (commWord (powWord (.var 0) 2) (powWord (.var 1) 2))) ∧
    -- 2(c): Negative witness — semidirect product laws depend on the action
    (HoldsIn (semidirectGrp (zmodGrp 3 (by decide)) (zmodGrp 2 (by decide))
        (trivAction (zmodGrp 2 (by decide)) (zmodGrp 3 (by decide))))
        (commWord (.var 0) (.var 1)) ∧
     ¬ HoldsIn s3Grp (commWord (.var 0) (.var 1))) ∧
    -- 3(a): Birkhoff H (quotients) and S (subgroups) preservation
    ((∀ (G H : Grp) (f : GrpHom G H),
        (∀ y : H.Carrier, ∃ x : G.Carrier, f.toFun x = y) →
        ∀ w : Word, HoldsIn G w → HoldsIn H w) ∧
     (∀ (G H : Grp) (f : GrpHom G H),
        (∀ x₁ x₂ : G.Carrier, f.toFun x₁ = f.toFun x₂ → x₁ = x₂) →
        ∀ w : Word, HoldsIn H w → HoldsIn G w)) ∧
    -- 3(b): Negative witness — defining relation of a generator is not a law
    (s3Grp.mul (⟨0, by decide⟩, ⟨1, by decide⟩) (⟨0, by decide⟩, ⟨1, by decide⟩) = s3Grp.one ∧
     ¬ HoldsIn s3Grp (powWord (.var 0) 2)) := by
  sorry

end OMA.S_mo_447002
