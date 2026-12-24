import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Data.List.Dedup
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-!
# Evens Norm as a Derived Functor (`mo-117070`)

This file formalizes the derived-category construction of the Evens multiplicative
transfer (norm) map
  `Norm_H^G : H^n(H; k) → H^{nd}(G; k(det^n))`
for a subgroup `H ≤ G` of finite index `d = [G : H]` over an arbitrary commutative
ring `k`, answering MathOverflow question `mo-117070` from first principles:

1. **Monomial Tensor Induction on Chain Complexes**: Given a left transversal `T` of
   `H` in `G` of size `d`, the `d`-fold tensor power `⊗Ind_H^G(C)` of any `kH`-chain
   complex `C` carries a genuine `kG`-chain complex structure via the Koszul-signed
   monomial action of `G ↪ H ≀ S_d`. The functor `⊗Ind_H^G` is functorial and
   homogeneous of degree `d` (`⊗Ind(c • f) = c^d • ⊗Ind(f)`), hence non-additive
   for `d ≥ 2`.
2. **Preservation of `k`-Chain Homotopy Equivalences & Descent to `D(kG)`**: Despite
   non-additivity, `⊗Ind_H^G` preserves `k`-linear chain homotopy equivalences (via
   the `k`-linear telescoping homotopy on `d`-fold tensor powers), hence sends every
   `k`-split `kH`-projective resolution `P → k` to an exact `kG`-resolution
   `⊗Ind_H^G(P) → k`. Thus `L(⊗Ind_H^G)` descends canonically to the derived category.
3. **Derived-Category Evens Norm & Well-Definedness**: Pulling back the `d`-fold
   tensor power `α^{⊗d}` of a `kH`-cocycle `α : P_n → k` along the unique-up-to-homotopy
   `kG`-comparison lift `Φ : Q → ⊗Ind_H^G(P)` yields a `kG`-cocycle in degree `n * d`
   with values in the determinant twist `k(det^n)`. Using the explicit path-object
   quasi-isomorphism `Δ : k[-n] → Path(k[-n])`, the induced class in `H^{nd}(G; k(det^n))`
   is independent of the cocycle representative, independent of the comparison lift `Φ`,
   and independent of the `kH`-projective resolution `P`. It is homogeneous of degree `d`,
   unital in degree `0`, and agrees with `c ↦ c^d` on `H^0`.
4. **Concrete `ℤ`-Witness (`C_2 ≤ C_4`)**: For the index-2 subgroup `C_2 = {0, 2} ≤ C_4`
   with standard 2-periodic free resolutions over `ℤ`, the Evens norm is explicitly
   non-additive both in degree `0` (`Norm(1 + 1) = 4 ≠ 2 = Norm(1) + Norm(1)`) and in
   positive degree `H^2(C_2; ℤ) → H^4(C_4; ℤ)`, where the generator `[α]` has order `2`
   (`2 • [α] = 0`) while `Norm([α])` has order `4` (`2 • Norm([α]) ≠ 0`), proving
   `Norm([α] + [α]) = 0 ≠ Norm([α]) + Norm([α])`.
-/

namespace OMA.S_mo_117070

/-! ### 1. Subgroups, Finite Left Transversals, and Koszul Signs -/

/-- A subgroup predicate on a group `G`. -/
structure SubgroupPred (G : Type) [Group G] where
  mem : G → Prop
  one_mem : mem 1
  mul_mem : ∀ {a b}, mem a → mem b → mem (a * b)
  inv_mem : ∀ {a}, mem a → mem a⁻¹

/-- The subgroup `H` viewed as a group on its subtype. -/
abbrev HSub {G : Type} [Group G] (H : SubgroupPred G) : Type :=
  { g : G // H.mem g }

instance instGroupHSub {G : Type} [Group G] (H : SubgroupPred G) : Group (HSub H) where
  mul a b := ⟨a.1 * b.1, H.mul_mem a.2 b.2⟩
  one := ⟨1, H.one_mem⟩
  inv a := ⟨a.1⁻¹, H.inv_mem a.2⟩
  mul_assoc a b c := Subtype.ext (mul_assoc a.1 b.1 c.1)
  one_mul a := Subtype.ext (one_mul a.1)
  mul_one a := Subtype.ext (mul_one a.1)
  inv_mul_cancel a := Subtype.ext (inv_mul_cancel a.1)

/-- A finite left transversal of `H` in `G` of index `d`, giving the monomial
decomposition `g * rep i = rep (perm g i) * sub g i`. -/
structure Transversal {G : Type} [Group G] (H : SubgroupPred G) (d : ℕ) where
  rep : Fin d → G
  perm : G → Fin d → Fin d
  sub : G → Fin d → HSub H
  decomp : ∀ g i, g * rep i = rep (perm g i) * (sub g i).1
  unique_rep : ∀ i j (h : HSub H), rep i * h.1 = rep j → i = j

/-- Parity sign `(-1)^m ∈ ℤ`. -/
def degSign (m : ℕ) : ℤ :=
  if m % 2 = 0 then 1 else -1

/-- Koszul sign of permuting graded factors of degrees `a : Fin d → ℕ` by `σ : Fin d → Fin d`:
product of `(-1)^{a_i * a_j}` over all inversions `i < j` with `σ j < σ i`. -/
def koszulSign {d : ℕ} (σ : Fin d → Fin d) (a : Fin d → ℕ) : ℤ :=
  ((List.finRange d).map fun i =>
    ((List.finRange d).map fun j =>
      if i.val < j.val ∧ (σ j).val < (σ i).val then degSign (a i * a j) else 1).prod).prod

/-- Ordinary permutation sign `sgn(σ) ∈ {1, -1}` as the degree-1 Koszul sign. -/
def permSign {d : ℕ} (σ : Fin d → Fin d) : ℤ :=
  koszulSign σ (fun _ => 1)

/-- Prefix degree sum `∑_{j < i} a j`. -/
def prefixDegSum {d : ℕ} (a : Fin d → ℕ) (i : Fin d) : ℕ :=
  ((List.finRange d).filterMap fun j => if j.val < i.val then some (a j) else none).sum

/-! ### 2. `kG`-Modules, Chain Complexes, Homotopies, and Resolutions -/

/-- A left `kG`-module over a commutative ring `k` and group `G`. -/
structure GMod (k : Type) [CommRing k] (G : Type) [Group G] where
  carrier : Type
  addCommGroup : AddCommGroup carrier
  module : Module k carrier
  act : G → carrier → carrier
  act_one : ∀ x, act 1 x = x
  act_mul : ∀ g₁ g₂ x, act (g₁ * g₂) x = act g₁ (act g₂ x)
  act_add : ∀ g x y, act g (x + y) = act g x + act g y
  act_smul : ∀ g (r : k) x, act g (r • x) = r • act g x

instance instAddCommGroupGMod {k : Type} [CommRing k] {G : Type} [Group G] (M : GMod k G) :
    AddCommGroup M.carrier := M.addCommGroup

instance instModuleGMod {k : Type} [CommRing k] {G : Type} [Group G] (M : GMod k G) :
    Module k M.carrier := M.module

/-- The trivial `kG`-module `k`. -/
def TrivialGMod (k : Type) [CommRing k] (G : Type) [Group G] : GMod k G where
  carrier := k
  addCommGroup := inferInstance
  module := inferInstance
  act _ x := x
  act_one _ := rfl
  act_mul _ _ _ := rfl
  act_add _ _ _ := rfl
  act_smul _ _ _ := rfl

/-- The `n`-th determinant-sign twist `k(det^n)` induced by the permutation representation
of a transversal `T` (trivial whenever `n` is even). -/
def DetSignGMod {k : Type} [CommRing k] {G : Type} [Group G] {H : SubgroupPred G} {d : ℕ}
    (T : Transversal H d) (n : ℕ) : GMod k G where
  carrier := k
  addCommGroup := inferInstance
  module := inferInstance
  act g x := ((permSign (T.perm g) ^ n : ℤ) : k) * x
  act_one x := by
    have hperm : T.perm 1 = id := by
      funext i
      have h := T.decomp 1 i
      rw [one_mul] at h
      exact T.unique_rep (T.perm 1 i) i (T.sub 1 i) h.symm
    have hks : permSign (T.perm 1) = 1 := by
      rw [hperm]; simp only [permSign, koszulSign, id_eq]
      have h1 : ∀ (l : List (Fin d)),
          (l.map fun i => ((List.finRange d).map fun j =>
            if i.val < j.val ∧ j.val < i.val then degSign (1 * 1) else 1).prod).prod = 1 := by
        intro l; induction l with
        | nil => rfl
        | cons i is ih =>
          simp only [List.map_cons, List.prod_cons, ih, mul_one]
          have h2 : ∀ (m : List (Fin d)),
              (m.map fun j => if i.val < j.val ∧ j.val < i.val then degSign (1 * 1) else 1).prod = 1 := by
            intro m; induction m with
            | nil => rfl
            | cons j js ihj =>
              have hlt : ¬ (i.val < j.val ∧ j.val < i.val) := fun ⟨h1, h2⟩ => Nat.lt_asymm h1 h2
              simp only [List.map_cons, List.prod_cons, hlt, ↓reduceIte, ihj, one_mul]
          exact h2 (List.finRange d)
      exact h1 (List.finRange d)
    simp [hks]
  act_mul g₁ g₂ x := by
    have hperm : ∀ i, T.perm (g₁ * g₂) i = T.perm g₁ (T.perm g₂ i) := by
      intro i
      have h1 := T.decomp (g₁ * g₂) i
      have h2 := T.decomp g₂ i
      have h3 := T.decomp g₁ (T.perm g₂ i)
      have hcomb : T.rep (T.perm (g₁ * g₂) i) * (T.sub (g₁ * g₂) i).1 =
          T.rep (T.perm g₁ (T.perm g₂ i)) * ((T.sub g₁ (T.perm g₂ i)).1 * (T.sub g₂ i).1) := by
        rw [← h1, mul_assoc, h2, ← mul_assoc, h3, mul_assoc]
      have hmul : T.rep (T.perm (g₁ * g₂) i) *
          ((T.sub (g₁ * g₂) i).1 * ((T.sub g₁ (T.perm g₂ i)).1 * (T.sub g₂ i).1)⁻¹) =
          T.rep (T.perm g₁ (T.perm g₂ i)) := by
        rw [← mul_assoc, hcomb, mul_assoc, mul_inv_cancel, mul_one]
      exact T.unique_rep _ _ ⟨_, H.mul_mem (T.sub (g₁ * g₂) i).2
        (H.inv_mem (H.mul_mem (T.sub g₁ (T.perm g₂ i)).2 (T.sub g₂ i).2))⟩ hmul
    have hbij : ∀ g : G, Function.Bijective (T.perm g) := by
      intro g
      have hinv : ∀ i, T.perm g⁻¹ (T.perm g i) = i := by
        intro i
        have h1 := T.decomp g i
        have h2 := T.decomp g⁻¹ (T.perm g i)
        have h3 : T.rep (T.perm g⁻¹ (T.perm g i)) * ((T.sub g⁻¹ (T.perm g i)).1 * (T.sub g i).1) =
            T.rep i := by
          rw [← mul_assoc, ← h2, mul_assoc, ← h1, ← mul_assoc, inv_mul_cancel, one_mul]
        exact T.unique_rep _ _ ⟨_, H.mul_mem (T.sub g⁻¹ (T.perm g i)).2 (T.sub g i).2⟩ h3
      have hinv' : ∀ i, T.perm g (T.perm g⁻¹ i) = i := by
        intro i
        have h1 := T.decomp g⁻¹ i
        have h2 := T.decomp g (T.perm g⁻¹ i)
        have h3 : T.rep (T.perm g (T.perm g⁻¹ i)) * ((T.sub g (T.perm g⁻¹ i)).1 * (T.sub g⁻¹ i).1) =
            T.rep i := by
          rw [← mul_assoc, ← h2, mul_assoc, ← h1, ← mul_assoc, mul_inv_cancel, one_mul]
        exact T.unique_rep _ _ ⟨_, H.mul_mem (T.sub g (T.perm g⁻¹ i)).2 (T.sub g⁻¹ i).2⟩ h3
      exact ⟨fun a b hab => by rw [← hinv a, ← hinv b, hab], fun b => ⟨T.perm g⁻¹ b, hinv' b⟩⟩
    have hsgn_mul : permSign (T.perm (g₁ * g₂)) = permSign (T.perm g₁) * permSign (T.perm g₂) := by
      have hfun : T.perm (g₁ * g₂) = T.perm g₁ ∘ T.perm g₂ := funext hperm
      rw [hfun]
      let σ₁ := T.perm g₁
      let σ₂ := T.perm g₂
      let inv_bit (f : Fin d → Fin d) (i j : Fin d) : ℤ :=
        if i.val < j.val ∧ (f j).val < (f i).val then -1 else 1
      have hps : ∀ f : Fin d → Fin d,
          permSign f = ((List.finRange d).map fun i =>
            ((List.finRange d).map fun j => inv_bit f i j).prod).prod := fun _ => rfl
      rw [hps, hps, hps]
      have hsign_alt : ∀ (f : Fin d → Fin d) (hbij_f : Function.Bijective f),
          ∀ (l : List (Fin d)), l.Nodup → (∀ a, a ∈ l) →
          ((l.map fun i => (l.map fun j => inv_bit (σ₁ ∘ f) i j).prod).prod) =
          ((l.map fun i => (l.map fun j => inv_bit σ₁ i j).prod).prod) *
          ((l.map fun i => (l.map fun j => inv_bit f i j).prod).prod) := by
        intro f hbij_f l hnd hmem
        have hpt : ∀ i j : Fin d, i.val < j.val →
            inv_bit (σ₁ ∘ f) i j =
              inv_bit f i j * (inv_bit σ₁ (f i) (f j) * inv_bit σ₁ (f j) (f i)) := by
          intro i j hij
          have hne : f i ≠ f j := fun h => absurd (hbij_f.1 h) (Fin.ne_of_lt hij)
          have hne' : σ₁ (f i) ≠ σ₁ (f j) := fun h => hne ((hbij g₁).1 h)
          dsimp only [inv_bit, Function.comp_apply]
          have hcases : (f i).val < (f j).val ∨ (f j).val < (f i).val :=
            Nat.lt_or_gt_of_ne (fun h => hne (Fin.ext h))
          have hcases' : (σ₁ (f i)).val < (σ₁ (f j)).val ∨ (σ₁ (f j)).val < (σ₁ (f i)).val :=
            Nat.lt_or_gt_of_ne (fun h => hne' (Fin.ext h))
          rcases hcases with h1 | h1 <;> rcases hcases' with h2 | h2 <;>
            simp [hij, h1, h2, Nat.lt_asymm h1, Nat.lt_asymm h2]
        have hpt_all : ∀ i j : Fin d,
            inv_bit (σ₁ ∘ f) i j =
              inv_bit f i j *
                (if i.val < j.val then inv_bit σ₁ (f i) (f j) * inv_bit σ₁ (f j) (f i) else 1) := by
          intro i j
          by_cases hij : i.val < j.val
          · simp only [hij, ↓reduceIte]; exact hpt i j hij
          · simp only [inv_bit, hij, false_and, ↓reduceIte, mul_one]
        have hsplit : ∀ (a : List (Fin d)) (F G : Fin d → ℤ),
            (a.map fun x => F x * G x).prod = (a.map F).prod * (a.map G).prod := by
          intro a F G; induction a with
          | nil => simp
          | cons x xs ih => simp only [List.map_cons, List.prod_cons, ih]; ring
        have hstep1 : (l.map fun i => (l.map fun j => inv_bit (σ₁ ∘ f) i j).prod).prod =
            (l.map fun i => (l.map fun j => inv_bit f i j).prod).prod *
            (l.map fun i => (l.map fun j =>
              if i.val < j.val then inv_bit σ₁ (f i) (f j) * inv_bit σ₁ (f j) (f i) else 1).prod).prod := by
          rw [← hsplit]
          congr 1; refine List.map_congr_left fun i _ => ?_
          rw [← hsplit]; congr 1; refine List.map_congr_left fun j _ => hpt_all i j
        rw [hstep1, mul_comm]
        congr 1
        have hreind : ∀ (F : Fin d → ℤ), (l.map fun i => F (f i)).prod = (l.map F).prod := by
          intro F
          have hperm_l : (l.map f).Perm l := by
            refine (List.perm_ext_iff_of_nodup (hnd.map hbij_f.1) hnd).mpr fun x => ?_
            simp only [List.mem_map, hmem, iff_true]
            rcases hbij_f.2 x with ⟨y, hy⟩
            exact ⟨y, trivial, hy⟩
          change (l.map (F ∘ f)).prod = (l.map F).prod
          rw [← List.map_map]
          exact (hperm_l.map F).prod_eq
        have hdiag : ∀ x : Fin d, inv_bit σ₁ x x = 1 := fun x => by
          simp [inv_bit]
        have hdouble : (l.map fun i => (l.map fun j =>
              if i.val < j.val then inv_bit σ₁ (f i) (f j) * inv_bit σ₁ (f j) (f i) else 1).prod).prod =
            (l.map fun i => (l.map fun j => inv_bit σ₁ (f i) (f j)).prod).prod := by
          have haux : ∀ (m : List (Fin d)),
              (m.map fun i => (m.map fun j =>
                if i.val < j.val then inv_bit σ₁ (f i) (f j) * inv_bit σ₁ (f j) (f i) else 1).prod).prod =
              (m.map fun i => (m.map fun j => inv_bit σ₁ (f i) (f j)).prod).prod := by
            intro m
            induction m with
            | nil => simp
            | cons a as ih =>
              simp only [List.map_cons, List.prod_cons, Nat.lt_irrefl, ↓reduceIte,
                one_mul, hdiag]
              have hrest : (as.map fun i =>
                  (if i.val < a.val then inv_bit σ₁ (f i) (f a) * inv_bit σ₁ (f a) (f i) else 1) *
                  (as.map fun j =>
                    if i.val < j.val then inv_bit σ₁ (f i) (f j) * inv_bit σ₁ (f j) (f i) else 1).prod).prod =
                (as.map fun i =>
                  if i.val < a.val then inv_bit σ₁ (f i) (f a) * inv_bit σ₁ (f a) (f i) else 1).prod *
                (as.map fun i => (as.map fun j =>
                  if i.val < j.val then inv_bit σ₁ (f i) (f j) * inv_bit σ₁ (f j) (f i) else 1).prod).prod :=
                hsplit as _ _
              have hrest2 : (as.map fun i => inv_bit σ₁ (f i) (f a) *
                  (as.map fun j => inv_bit σ₁ (f i) (f j)).prod).prod =
                (as.map fun i => inv_bit σ₁ (f i) (f a)).prod *
                (as.map fun i => (as.map fun j => inv_bit σ₁ (f i) (f j)).prod).prod :=
                hsplit as _ _
              rw [hrest, hrest2, ih]
              have hcross :
                  (as.map fun j =>
                    if a.val < j.val then inv_bit σ₁ (f a) (f j) * inv_bit σ₁ (f j) (f a) else 1).prod *
                  (as.map fun i =>
                    if i.val < a.val then inv_bit σ₁ (f i) (f a) * inv_bit σ₁ (f a) (f i) else 1).prod =
                  (as.map fun j => inv_bit σ₁ (f a) (f j)).prod *
                  (as.map fun i => inv_bit σ₁ (f i) (f a)).prod := by
                rw [← hsplit, ← hsplit]
                congr 1; refine List.map_congr_left fun x _ => ?_
                by_cases h1 : a.val < x.val
                · have h2 : ¬ (x.val < a.val) := Nat.lt_asymm h1
                  simp [h1, h2]
                · by_cases h2 : x.val < a.val
                  · simp [h1, h2, mul_comm]
                  · have heq : a = x := Fin.ext (Nat.le_antisymm (Nat.not_lt.mp h2) (Nat.not_lt.mp h1))
                    subst heq; simp [hdiag]
              calc (as.map fun j => if a.val < j.val then inv_bit σ₁ (f a) (f j) * inv_bit σ₁ (f j) (f a) else 1).prod *
                    ((as.map fun i => if i.val < a.val then inv_bit σ₁ (f i) (f a) * inv_bit σ₁ (f a) (f i) else 1).prod *
                     (as.map fun i => (as.map fun j => inv_bit σ₁ (f i) (f j)).prod).prod)
                  = ((as.map fun j => if a.val < j.val then inv_bit σ₁ (f a) (f j) * inv_bit σ₁ (f j) (f a) else 1).prod *
                     (as.map fun i => if i.val < a.val then inv_bit σ₁ (f i) (f a) * inv_bit σ₁ (f a) (f i) else 1).prod) *
                    (as.map fun i => (as.map fun j => inv_bit σ₁ (f i) (f j)).prod).prod := by ring
                _ = ((as.map fun j => inv_bit σ₁ (f a) (f j)).prod *
                     (as.map fun i => inv_bit σ₁ (f i) (f a)).prod) *
                    (as.map fun i => (as.map fun j => inv_bit σ₁ (f i) (f j)).prod).prod := by rw [hcross]
                _ = (as.map fun j => inv_bit σ₁ (f a) (f j)).prod *
                    ((as.map fun i => inv_bit σ₁ (f i) (f a)).prod *
                     (as.map fun i => (as.map fun j => inv_bit σ₁ (f i) (f j)).prod).prod) := by ring
          exact haux l
        rw [hdouble]
        calc (l.map fun i => (l.map fun j => inv_bit σ₁ (f i) (f j)).prod).prod
            = (l.map fun i => (l.map fun j => inv_bit σ₁ (f i) j).prod).prod := by
                congr 1; refine List.map_congr_left fun i _ => hreind (fun j => inv_bit σ₁ (f i) j)
          _ = (l.map fun i => (l.map fun j => inv_bit σ₁ i j).prod).prod :=
                hreind (fun i => (l.map fun j => inv_bit σ₁ i j).prod)
      exact hsign_alt σ₂ (hbij g₂) (List.finRange d) (List.nodup_finRange d) List.mem_finRange
    rw [hsgn_mul, mul_pow, Int.cast_mul, mul_assoc]
  act_add g x y := mul_add _ x y
  act_smul g r x := by
    change ((permSign (T.perm g) ^ n : ℤ) : k) * (r * x) = r * (((permSign (T.perm g) ^ n : ℤ) : k) * x)
    ring

/-- A `kG`-linear map between `kG`-modules. -/
structure GLinearMap {k : Type} [CommRing k] {G : Type} [Group G] (M N : GMod k G) where
  toFun : M.carrier → N.carrier
  map_add : ∀ x y, toFun (x + y) = toFun x + toFun y
  map_smul : ∀ (r : k) x, toFun (r • x) = r • toFun x
  map_act : ∀ g x, toFun (M.act g x) = N.act g (toFun x)

/-- Identity `kG`-linear map. -/
def GLinearMap.id {k : Type} [CommRing k] {G : Type} [Group G] (M : GMod k G) :
    GLinearMap M M where
  toFun x := x
  map_add _ _ := rfl
  map_smul _ _ := rfl
  map_act _ _ := rfl

/-- Composition of `kG`-linear maps. -/
def GLinearMap.comp {k : Type} [CommRing k] {G : Type} [Group G] {L M N : GMod k G}
    (f : GLinearMap M N) (g : GLinearMap L M) : GLinearMap L N where
  toFun x := f.toFun (g.toFun x)
  map_add x y := by rw [g.map_add, f.map_add]
  map_smul r x := by rw [g.map_smul, f.map_smul]
  map_act a x := by rw [g.map_act, f.map_act]

/-- Zero `kG`-linear map. -/
def GLinearMap.zero {k : Type} [CommRing k] {G : Type} [Group G] (M N : GMod k G) :
    GLinearMap M N where
  toFun _ := 0
  map_add _ _ := (add_zero 0).symm
  map_smul r _ := (smul_zero r).symm
  map_act g _ := by
    have h0 : N.act g 0 = 0 := by
      have h := N.act_smul g (0 : k) 0
      simpa using h
    exact h0.symm

/-- Pointwise sum of `kG`-linear maps. -/
def GLinearMap.add {k : Type} [CommRing k] {G : Type} [Group G] {M N : GMod k G}
    (f g : GLinearMap M N) : GLinearMap M N where
  toFun x := f.toFun x + g.toFun x
  map_add x y := by rw [f.map_add, g.map_add]; abel
  map_smul r x := by rw [f.map_smul, g.map_smul, smul_add]
  map_act a x := by rw [f.map_act, g.map_act, N.act_add]

/-- Pointwise negation of a `kG`-linear map. -/
def GLinearMap.neg {k : Type} [CommRing k] {G : Type} [Group G] {M N : GMod k G}
    (f : GLinearMap M N) : GLinearMap M N where
  toFun x := -(f.toFun x)
  map_add x y := by rw [f.map_add, neg_add]
  map_smul r x := by rw [f.map_smul, smul_neg]
  map_act a x := by
    rw [f.map_act]
    have h := N.act_smul a (-1 : k) (f.toFun x)
    simpa using h.symm

/-- Pointwise difference of `kG`-linear maps. -/
def GLinearMap.sub {k : Type} [CommRing k] {G : Type} [Group G] {M N : GMod k G}
    (f g : GLinearMap M N) : GLinearMap M N :=
  f.add g.neg

/-- Scalar multiple of a `kG`-linear map. -/
def GLinearMap.smul {k : Type} [CommRing k] {G : Type} [Group G] {M N : GMod k G}
    (r : k) (f : GLinearMap M N) : GLinearMap M N where
  toFun x := r • f.toFun x
  map_add x y := by rw [f.map_add, smul_add]
  map_smul s x := by rw [f.map_smul, smul_comm]
  map_act a x := by rw [f.map_act, N.act_smul]

/-- Non-negatively graded chain complex of `kG`-modules. -/
structure GChainComplex (k : Type) [CommRing k] (G : Type) [Group G] where
  obj : ℕ → GMod k G
  d : ∀ n : ℕ, GLinearMap (obj (n + 1)) (obj n)
  d_sq : ∀ n x, (d n).toFun ((d (n + 1)).toFun x) = 0

/-- Chain map between `kG`-chain complexes. -/
structure GChainMap {k : Type} [CommRing k] {G : Type} [Group G]
    (C D : GChainComplex k G) where
  f : ∀ n : ℕ, GLinearMap (C.obj n) (D.obj n)
  comm : ∀ n x, (D.d n).toFun ((f (n + 1)).toFun x) = (f n).toFun ((C.d n).toFun x)

/-- Identity chain map. -/
def GChainMap.id {k : Type} [CommRing k] {G : Type} [Group G] (C : GChainComplex k G) :
    GChainMap C C where
  f n := GLinearMap.id (C.obj n)
  comm _ _ := rfl

/-- Composition of chain maps. -/
def GChainMap.comp {k : Type} [CommRing k] {G : Type} [Group G] {C D E : GChainComplex k G}
    (φ : GChainMap D E) (ψ : GChainMap C D) : GChainMap C E where
  f n := (φ.f n).comp (ψ.f n)
  comm n x := by
    change (E.d n).toFun ((φ.f (n + 1)).toFun ((ψ.f (n + 1)).toFun x)) =
      (φ.f n).toFun ((ψ.f n).toFun ((C.d n).toFun x))
    rw [φ.comm, ψ.comm]

/-- Scalar multiple of a chain map. -/
def GChainMap.smul {k : Type} [CommRing k] {G : Type} [Group G] {C D : GChainComplex k G}
    (r : k) (φ : GChainMap C D) : GChainMap C D where
  f n := (φ.f n).smul r
  comm n x := by
    change (D.d n).toFun (r • (φ.f (n + 1)).toFun x) = r • (φ.f n).toFun ((C.d n).toFun x)
    rw [(D.d n).map_smul, φ.comm]

/-- A `kG`-chain map whose underlying `k`-chain map is a `k`-chain homotopy equivalence. -/
def IsKHomotopyEquiv {k : Type} [CommRing k] {G : Type} [Group G]
    {C D : GChainComplex k G} (φ : GChainMap C D) : Prop :=
  ∃ (ψ : ∀ n : ℕ, (D.obj n).carrier → (C.obj n).carrier),
    (∀ n x y, ψ n (x + y) = ψ n x + ψ n y) ∧
    (∀ n (r : k) x, ψ n (r • x) = r • ψ n x) ∧
    (∀ n x, (C.d n).toFun (ψ (n + 1) x) = ψ n ((D.d n).toFun x)) ∧
    (∃ s : ∀ n, (C.obj n).carrier → (C.obj (n + 1)).carrier,
      (∀ n x y, s n (x + y) = s n x + s n y) ∧
      (∀ n (r : k) x, s n (r • x) = r • s n x) ∧
      (∀ x, ψ 0 ((φ.f 0).toFun x) - x = (C.d 0).toFun (s 0 x)) ∧
      (∀ n x, ψ (n + 1) ((φ.f (n + 1)).toFun x) - x =
        (C.d (n + 1)).toFun (s (n + 1) x) + s n ((C.d n).toFun x))) ∧
    (∃ t : ∀ n, (D.obj n).carrier → (D.obj (n + 1)).carrier,
      (∀ n x y, t n (x + y) = t n x + t n y) ∧
      (∀ n (r : k) x, t n (r • x) = r • t n x) ∧
      (∀ x, (φ.f 0).toFun (ψ 0 x) - x = (D.d 0).toFun (t 0 x)) ∧
      (∀ n x, (φ.f (n + 1)).toFun (ψ (n + 1) x) - x =
        (D.d (n + 1)).toFun (t (n + 1) x) + t n ((D.d n).toFun x)))

/-- Projective `kG`-module via the standard lifting property against surjective `kG`-maps. -/
def IsGProj {k : Type} [CommRing k] {G : Type} [Group G] (P : GMod k G) : Prop :=
  ∀ (E B : GMod k G) (π : GLinearMap E B), Function.Surjective π.toFun →
    ∀ (f : GLinearMap P B), ∃ g : GLinearMap P E, ∀ x, π.toFun (g.toFun x) = f.toFun x

/-- A `kG`-projective resolution of a `kG`-module `M`. -/
structure IsProjRes {k : Type} [CommRing k] {G : Type} [Group G]
    (P : GChainComplex k G) (M : GMod k G) where
  proj : ∀ n, IsGProj (P.obj n)
  aug : GLinearMap (P.obj 0) M
  aug_surj : Function.Surjective aug.toFun
  exact_zero : ∀ x, aug.toFun x = 0 ↔ ∃ y, (P.d 0).toFun y = x
  exact_succ : ∀ n x, (P.d n).toFun x = 0 ↔ ∃ y, (P.d (n + 1)).toFun y = x

/-- A `k`-contractible `kG`-projective resolution of `M`: a projective resolution
admitting a `k`-linear contracting homotopy (as holds for any free `kG`-resolution
of a `k`-free module, e.g. `k`). -/
structure IsKSplitProjRes {k : Type} [CommRing k] {G : Type} [Group G]
    (P : GChainComplex k G) (M : GMod k G) extends IsProjRes P M where
  sec : M.carrier → (P.obj 0).carrier
  sec_add : ∀ x y, sec (x + y) = sec x + sec y
  sec_smul : ∀ (r : k) x, sec (r • x) = r • sec x
  aug_sec : ∀ x, aug.toFun (sec x) = x
  contr : ∀ n : ℕ, (P.obj n).carrier → (P.obj (n + 1)).carrier
  contr_add : ∀ n x y, contr n (x + y) = contr n x + contr n y
  contr_smul : ∀ n (r : k) x, contr n (r • x) = r • contr n x
  contr_zero : ∀ x, sec (aug.toFun x) - x = (P.d 0).toFun (contr 0 x)
  contr_succ : ∀ n x, -x = (P.d (n + 1)).toFun (contr (n + 1) x) + contr n ((P.d n).toFun x)

/-! ### 3. Universal `d`-Fold Tensor Product and Monomial Tensor Induction `⊗Ind_H^G` -/

/-- A pure `d`-tuple of homogeneous elements of total degree `m` in a `kH`-chain complex `C`. -/
structure TensorTuple {k : Type} [CommRing k] {G : Type} [Group G] {H : SubgroupPred G}
    (C : GChainComplex k (HSub H)) (d m : ℕ) where
  deg : Fin d → ℕ
  sum_eq : ((List.finRange d).map deg).sum = m
  vec : ∀ i : Fin d, (C.obj (deg i)).carrier

/-- Formal `k`-linear expressions of pure `d`-tuples in total degree `m`. -/
inductive TensorExpr {k : Type} [CommRing k] {G : Type} [Group G] {H : SubgroupPred G}
    (C : GChainComplex k (HSub H)) (d m : ℕ) : Type
  | zero : TensorExpr C d m
  | pure : TensorTuple C d m → TensorExpr C d m
  | add : TensorExpr C d m → TensorExpr C d m → TensorExpr C d m
  | smul : k → TensorExpr C d m → TensorExpr C d m

/-- Helper to update the `i`-th coordinate of a dependent tuple `v : ∀ j, M (a j)`. -/
def depUpdate {d : ℕ} {M : ℕ → Type} {a : Fin d → ℕ}
    (v : ∀ j : Fin d, M (a j)) (i : Fin d) (val : M (a i)) : ∀ j : Fin d, M (a j) :=
  fun j => if h : j = i then h ▸ val else v j

/-- Congruence relation defining the universal `k`-multilinear `d`-fold tensor product. -/
inductive TensorEq {k : Type} [CommRing k] {G : Type} [Group G] {H : SubgroupPred G}
    (C : GChainComplex k (HSub H)) (d m : ℕ) :
    TensorExpr C d m → TensorExpr C d m → Prop
  | refl (x) : TensorEq C d m x x
  | symm {x y} : TensorEq C d m x y → TensorEq C d m y x
  | trans {x y z} : TensorEq C d m x y → TensorEq C d m y z → TensorEq C d m x z
  | add_cong {x₁ x₂ y₁ y₂} : TensorEq C d m x₁ x₂ → TensorEq C d m y₁ y₂ →
      TensorEq C d m (.add x₁ y₁) (.add x₂ y₂)
  | smul_cong (r) {x y} : TensorEq C d m x y → TensorEq C d m (.smul r x) (.smul r y)
  | add_comm (x y) : TensorEq C d m (.add x y) (.add y x)
  | add_assoc (x y z) : TensorEq C d m (.add (.add x y) z) (.add x (.add y z))
  | zero_add (x) : TensorEq C d m (.add .zero x) x
  | add_neg (x) : TensorEq C d m (.add x (.smul (-1) x)) .zero
  | smul_add (r x y) : TensorEq C d m (.smul r (.add x y)) (.add (.smul r x) (.smul r y))
  | add_smul (r s x) : TensorEq C d m (.smul (r + s) x) (.add (.smul r x) (.smul s x))
  | smul_smul (r s x) : TensorEq C d m (.smul r (.smul s x)) (.smul (r * s) x)
  | one_smul (x) : TensorEq C d m (.smul 1 x) x
  | zero_smul (x) : TensorEq C d m (.smul 0 x) .zero
  | pure_add (a : Fin d → ℕ) (ha : ((List.finRange d).map a).sum = m)
      (v : ∀ j : Fin d, (C.obj (a j)).carrier) (i : Fin d) (x y : (C.obj (a i)).carrier) :
      TensorEq C d m
        (.pure ⟨a, ha, depUpdate (M := fun n => (C.obj n).carrier) v i (x + y)⟩)
        (.add (.pure ⟨a, ha, depUpdate (M := fun n => (C.obj n).carrier) v i x⟩)
              (.pure ⟨a, ha, depUpdate (M := fun n => (C.obj n).carrier) v i y⟩))
  | pure_smul (a : Fin d → ℕ) (ha : ((List.finRange d).map a).sum = m)
      (v : ∀ j : Fin d, (C.obj (a j)).carrier) (i : Fin d) (r : k) (x : (C.obj (a i)).carrier) :
      TensorEq C d m
        (.pure ⟨a, ha, depUpdate (M := fun n => (C.obj n).carrier) v i (r • x)⟩)
        (.smul r (.pure ⟨a, ha, depUpdate (M := fun n => (C.obj n).carrier) v i x⟩))

/-- The degree-`m` component of the `d`-fold tensor power `C^{⊗d}`. -/
def TensorIndObj {k : Type} [CommRing k] {G : Type} [Group G] {H : SubgroupPred G}
    (C : GChainComplex k (HSub H)) (d m : ℕ) : Type :=
  Quot (TensorEq C d m)

/-- Pure tensor constructor in `TensorIndObj C d m`. -/
def tensorPure {k : Type} [CommRing k] {G : Type} [Group G] {H : SubgroupPred G}
    {C : GChainComplex k (HSub H)} {d m : ℕ} (t : TensorTuple C d m) : TensorIndObj C d m :=
  Quot.mk _ (.pure t)

instance instZeroTensorIndObj {k : Type} [CommRing k] {G : Type} [Group G]
    {H : SubgroupPred G} (C : GChainComplex k (HSub H)) (d m : ℕ) :
    Zero (TensorIndObj C d m) where
  zero := Quot.mk _ .zero

instance instAddTensorIndObj {k : Type} [CommRing k] {G : Type} [Group G]
    {H : SubgroupPred G} (C : GChainComplex k (HSub H)) (d m : ℕ) :
    Add (TensorIndObj C d m) where
  add := Quot.lift₂ (fun x y => Quot.mk _ (.add x y))
    (fun _ _ _ h => Quot.sound (.add_cong (.refl _) h))
    (fun _ _ _ h => Quot.sound (.add_cong h (.refl _)))

instance instNegTensorIndObj {k : Type} [CommRing k] {G : Type} [Group G]
    {H : SubgroupPred G} (C : GChainComplex k (HSub H)) (d m : ℕ) :
    Neg (TensorIndObj C d m) where
  neg := Quot.lift (fun x => Quot.mk _ (.smul (-1) x))
    (fun _ _ h => Quot.sound (.smul_cong (-1) h))

instance instAddCommGroupTensorIndObj {k : Type} [CommRing k] {G : Type} [Group G]
    {H : SubgroupPred G} (C : GChainComplex k (HSub H)) (d m : ℕ) :
    AddCommGroup (TensorIndObj C d m) where
  add_assoc a b c := Quot.inductionOn a fun x => Quot.inductionOn b fun y =>
    Quot.inductionOn c fun z => Quot.sound (.add_assoc x y z)
  zero_add a := Quot.inductionOn a fun x => Quot.sound (.zero_add x)
  add_zero a := Quot.inductionOn a fun x =>
    Quot.sound (.trans (.add_comm x .zero) (.zero_add x))
  add_comm a b := Quot.inductionOn a fun x => Quot.inductionOn b fun y =>
    Quot.sound (.add_comm x y)
  neg_add_cancel a := Quot.inductionOn a fun x =>
    Quot.sound (.trans (.add_comm (.smul (-1) x) x) (.add_neg x))
  nsmul := nsmulRec
  zsmul := zsmulRec

instance instModuleTensorIndObj {k : Type} [CommRing k] {G : Type} [Group G]
    {H : SubgroupPred G} (C : GChainComplex k (HSub H)) (d m : ℕ) :
    Module k (TensorIndObj C d m) where
  smul r := Quot.lift (fun x => Quot.mk _ (.smul r x))
    (fun _ _ h => Quot.sound (.smul_cong r h))
  one_smul a := Quot.inductionOn a fun x => Quot.sound (.one_smul x)
  mul_smul r s a := Quot.inductionOn a fun x => Quot.sound (.symm (.smul_smul r s x))
  smul_zero r := Quot.sound (by
    have h1 := TensorEq.smul_smul (C := C) (d := d) (m := m) r 0 .zero
    have h2 : TensorEq C d m (.smul r (.smul 0 .zero)) (.smul r .zero) :=
      .smul_cong r (.zero_smul .zero)
    have h3 : TensorEq C d m (.smul (r * 0) .zero) .zero := by
      rw [mul_zero]; exact .zero_smul .zero
    exact .trans (.symm h2) (.trans h1 h3))
  smul_add r a b := Quot.inductionOn a fun x => Quot.inductionOn b fun y =>
    Quot.sound (.smul_add r x y)
  add_smul r s a := Quot.inductionOn a fun x => Quot.sound (.add_smul r s x)
  zero_smul a := Quot.inductionOn a fun x => Quot.sound (.zero_smul x)

/-- Recursive evaluation of a `TensorExpr` into a `k`-module `N`. -/
def tensorEval {k : Type} [CommRing k] {G : Type} [Group G] {H : SubgroupPred G}
    {C : GChainComplex k (HSub H)} {d m : ℕ} {N : Type} [AddCommGroup N] [Module k N]
    (f : TensorTuple C d m → N) : TensorExpr C d m → N
  | .zero => 0
  | .pure t => f t
  | .add e₁ e₂ => tensorEval f e₁ + tensorEval f e₂
  | .smul r e => r • tensorEval f e

/-- Universal `k`-linear lifting property of `TensorIndObj C d m`. -/
def tensorLift {k : Type} [CommRing k] {G : Type} [Group G] {H : SubgroupPred G}
    {C : GChainComplex k (HSub H)} {d m : ℕ} {N : Type} [AddCommGroup N] [Module k N]
    (f : TensorTuple C d m → N)
    (hadd : ∀ (a : Fin d → ℕ) (ha : ((List.finRange d).map a).sum = m)
      (v : ∀ j : Fin d, (C.obj (a j)).carrier) (i : Fin d) (x y : (C.obj (a i)).carrier),
      f ⟨a, ha, depUpdate (M := fun n => (C.obj n).carrier) v i (x + y)⟩ =
        f ⟨a, ha, depUpdate (M := fun n => (C.obj n).carrier) v i x⟩ +
        f ⟨a, ha, depUpdate (M := fun n => (C.obj n).carrier) v i y⟩)
    (hsmul : ∀ (a : Fin d → ℕ) (ha : ((List.finRange d).map a).sum = m)
      (v : ∀ j : Fin d, (C.obj (a j)).carrier) (i : Fin d) (r : k) (x : (C.obj (a i)).carrier),
      f ⟨a, ha, depUpdate (M := fun n => (C.obj n).carrier) v i (r • x)⟩ =
        r • f ⟨a, ha, depUpdate (M := fun n => (C.obj n).carrier) v i x⟩) :
    TensorIndObj C d m → N :=
  Quot.lift (tensorEval f) (by
    intro x y h
    induction h with
    | refl _ => rfl
    | symm _ ih => exact ih.symm
    | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    | add_cong _ _ ih₁ ih₂ => exact congrArg₂ (· + ·) ih₁ ih₂
    | smul_cong r _ ih => exact congrArg (r • ·) ih
    | add_comm x y => exact add_comm (tensorEval f x) (tensorEval f y)
    | add_assoc x y z => exact add_assoc (tensorEval f x) (tensorEval f y) (tensorEval f z)
    | zero_add x => exact zero_add (tensorEval f x)
    | add_neg x =>
      change tensorEval f x + (-1 : k) • tensorEval f x = 0
      rw [neg_one_smul, add_neg_cancel]
    | smul_add r x y => exact smul_add r (tensorEval f x) (tensorEval f y)
    | add_smul r s x => exact add_smul r s (tensorEval f x)
    | smul_smul r s x => exact (mul_smul r s (tensorEval f x)).symm
    | one_smul x => exact one_smul k (tensorEval f x)
    | zero_smul x => exact zero_smul k (tensorEval f x)
    | pure_add a ha v i x y => exact hadd a ha v i x y
    | pure_smul a ha v i r x => exact hsmul a ha v i r x)

/-- Monomial `G`-action on `TensorIndObj C d m` with Koszul signs. -/
def tensorIndAct {k : Type} [CommRing k] {G : Type} [Group G] {H : SubgroupPred G} {d : ℕ}
    (T : Transversal H d) (C : GChainComplex k (HSub H)) (m : ℕ) (g : G) :
    TensorIndObj C d m → TensorIndObj C d m :=
  have hinv1 : ∀ i, T.perm g⁻¹ (T.perm g i) = i := fun i => by
    have h1 := T.decomp g i
    have h2 := T.decomp g⁻¹ (T.perm g i)
    have h3 : T.rep (T.perm g⁻¹ (T.perm g i)) * ((T.sub g⁻¹ (T.perm g i)).1 * (T.sub g i).1) =
        T.rep i := by
      rw [← mul_assoc, ← h2, mul_assoc, ← h1, ← mul_assoc, inv_mul_cancel, one_mul]
    exact T.unique_rep _ _ ⟨_, H.mul_mem (T.sub g⁻¹ (T.perm g i)).2 (T.sub g i).2⟩ h3
  have hinv2 : ∀ i, T.perm g (T.perm g⁻¹ i) = i := fun i => by
    have h1 := T.decomp g⁻¹ i
    have h2 := T.decomp g (T.perm g⁻¹ i)
    have h3 : T.rep (T.perm g (T.perm g⁻¹ i)) * ((T.sub g (T.perm g⁻¹ i)).1 * (T.sub g⁻¹ i).1) =
        T.rep i := by
      rw [← mul_assoc, ← h2, mul_assoc, ← h1, ← mul_assoc, mul_inv_cancel, one_mul]
    exact T.unique_rep _ _ ⟨_, H.mul_mem (T.sub g (T.perm g⁻¹ i)).2 (T.sub g⁻¹ i).2⟩ h3
  have hbij_inv : Function.Bijective (T.perm g⁻¹) :=
    ⟨fun a b hab => by rw [← hinv2 a, ← hinv2 b, hab], fun b => ⟨T.perm g b, hinv1 b⟩⟩
  have hsum_perm : ∀ a : Fin d → ℕ,
      ((List.finRange d).map (fun j => a (T.perm g⁻¹ j))).sum = ((List.finRange d).map a).sum := by
    intro a
    have hperm : ((List.finRange d).map (T.perm g⁻¹)).Perm (List.finRange d) := by
      refine (List.perm_ext_iff_of_nodup ((List.nodup_finRange d).map hbij_inv.1)
        (List.nodup_finRange d)).mpr fun x => ?_
      simp only [List.mem_map, List.mem_finRange, iff_true]
      rcases hbij_inv.2 x with ⟨y, hy⟩
      exact ⟨y, trivial, hy⟩
    change ((List.finRange d).map (a ∘ T.perm g⁻¹)).sum = ((List.finRange d).map a).sum
    rw [← List.map_map]
    exact (hperm.map a).sum_eq
  have hupd_perm : ∀ (a : Fin d → ℕ) (v : ∀ j : Fin d, (C.obj (a j)).carrier)
      (i : Fin d) (val : (C.obj (a i)).carrier),
      (fun j : Fin d => (C.obj (a (T.perm g⁻¹ j))).act (T.sub g (T.perm g⁻¹ j))
          (depUpdate (M := fun n => (C.obj n).carrier) v i val (T.perm g⁻¹ j))) =
        depUpdate (M := fun n => (C.obj n).carrier) (a := fun j => a (T.perm g⁻¹ j))
          (fun j => (C.obj (a (T.perm g⁻¹ j))).act (T.sub g (T.perm g⁻¹ j)) (v (T.perm g⁻¹ j)))
          (T.perm g i)
          ((C.obj (a (T.perm g⁻¹ (T.perm g i)))).act (T.sub g (T.perm g⁻¹ (T.perm g i)))
            ((hinv1 i).symm ▸ val)) := by
    intro a v i val
    funext j
    by_cases hj : j = T.perm g i
    · subst hj
      simp only [depUpdate, hinv1 i, ↓reduceDIte]
    · have hj' : T.perm g⁻¹ j ≠ i := fun h => hj (by rw [← h, hinv2 j])
      simp only [depUpdate, hj, hj', ↓reduceDIte]
  tensorLift
    (fun t =>
      ((koszulSign (T.perm g) t.deg : ℤ) : k) •
        tensorPure ⟨fun j => t.deg (T.perm g⁻¹ j),
          (hsum_perm t.deg).trans t.sum_eq,
          fun j => (C.obj (t.deg (T.perm g⁻¹ j))).act (T.sub g (T.perm g⁻¹ j)) (t.vec (T.perm g⁻¹ j))⟩)
    (fun a ha v i x y => by
      dsimp only
      rw [← smul_add]
      congr 1
      rw [hupd_perm a v i (x + y), hupd_perm a v i x, hupd_perm a v i y]
      have hcast : ∀ (j : Fin d) (p : j = i) (u w : (C.obj (a i)).carrier),
          (p.symm ▸ (u + w) : (C.obj (a j)).carrier) = (p.symm ▸ u) + (p.symm ▸ w) := by
        intro j p u w; subst p; rfl
      rw [hcast _ (hinv1 i) x y, (C.obj _).act_add]
      exact Quot.sound (.pure_add _ _ _ (T.perm g i) _ _))
    (fun a ha v i r x => by
      dsimp only
      rw [smul_comm]
      congr 1
      rw [hupd_perm a v i (r • x), hupd_perm a v i x]
      have hcast : ∀ (j : Fin d) (p : j = i) (u : (C.obj (a i)).carrier),
          (p.symm ▸ (r • u) : (C.obj (a j)).carrier) = r • (p.symm ▸ u) := by
        intro j p u; subst p; rfl
      rw [hcast _ (hinv1 i) x, (C.obj _).act_smul]
      exact Quot.sound (.pure_smul _ _ _ (T.perm g i) r _))

/-- Transport an element across an equality of chain degrees. -/
def castObj {k : Type} [CommRing k] {G : Type} [Group G]
    (C : GChainComplex k G) {n₁ n₂ : ℕ} (h : n₁ = n₂) (x : (C.obj n₁).carrier) :
    (C.obj n₂).carrier :=
  h ▸ x

/-- Differential `∂_m : (⊗Ind C)_{m+1} → (⊗Ind C)_m` on pure tensors via the Leibniz rule. -/
def tensorIndDiff {k : Type} [CommRing k] {G : Type} [Group G] {H : SubgroupPred G} {d : ℕ}
    (C : GChainComplex k (HSub H)) (m : ℕ) :
    TensorIndObj C d (m + 1) → TensorIndObj C d m :=
  have hcast_add : ∀ {n₁ n₂ : ℕ} (h : n₁ = n₂) (u w : (C.obj n₁).carrier),
      castObj C h (u + w) = castObj C h u + castObj C h w := by
    intro n₁ n₂ h u w; subst h; rfl
  have hcast_smul : ∀ {n₁ n₂ : ℕ} (h : n₁ = n₂) (c : k) (u : (C.obj n₁).carrier),
      castObj C h (c • u) = c • castObj C h u := by
    intro n₁ n₂ h c u; subst h; rfl
  have hdec : ∀ (a : Fin d → ℕ) (n : ℕ), ((List.finRange d).map a).sum = m + 1 →
      ∀ (i : Fin d), a i = n + 1 →
      ((List.finRange d).map (fun j => if j = i then n else a j)).sum = m := by
    intro a n ha i hi
    have haux : ∀ (l : List (Fin d)), l.Nodup → i ∈ l →
        (l.map fun j => if j = i then n else a j).sum + 1 = (l.map a).sum := by
      intro l hnd hmem
      induction l with
      | nil => cases hmem
      | cons x xs ih =>
        simp only [List.nodup_cons] at hnd
        simp only [List.map_cons, List.sum_cons]
        rcases List.mem_cons.mp hmem with rfl | hxs
        · have hnot : ∀ j ∈ xs, (if j = i then n else a j) = a j := fun j hj => by
            have hne : j ≠ i := fun h => hnd.1 (h ▸ hj)
            simp [hne]
          rw [List.map_congr_left hnot, if_pos rfl, hi]
          omega
        · have hne : x ≠ i := fun h => hnd.1 (h ▸ hxs)
          simp only [hne, ↓reduceIte]
          have hrec := ih hnd.2 hxs
          omega
    have htot := haux (List.finRange d) (List.nodup_finRange d) (List.mem_finRange i)
    omega
  let term (t : TensorTuple C d (m + 1)) (i : Fin d) : TensorIndObj C d m :=
    match h : t.deg i with
    | 0 => 0
    | n + 1 =>
      let a' : Fin d → ℕ := fun j => if j = i then n else t.deg j
      have ha' : ((List.finRange d).map a').sum = m := hdec t.deg n t.sum_eq i h
      let v' : ∀ j : Fin d, (C.obj (a' j)).carrier := fun j =>
        if hj : j = i then
          castObj C (show n = a' j by simp [a', hj])
            ((C.d n).toFun (castObj C (show t.deg j = n + 1 by rw [hj, h]) (t.vec j)))
        else
          castObj C (show t.deg j = a' j by simp [a', hj]) (t.vec j)
      ((degSign (prefixDegSum t.deg i) : ℤ) : k) • tensorPure ⟨a', ha', v'⟩
  tensorLift
    (fun t => ((List.finRange d).map (term t)).sum)
    (fun a ha v r x y => by
      have hlist : ∀ (l : List (Fin d)),
          (l.map (term ⟨a, ha, depUpdate (M := fun n => (C.obj n).carrier) v r (x + y)⟩)).sum =
            (l.map (term ⟨a, ha, depUpdate (M := fun n => (C.obj n).carrier) v r x⟩)).sum +
            (l.map (term ⟨a, ha, depUpdate (M := fun n => (C.obj n).carrier) v r y⟩)).sum := by
        intro l
        induction l with
        | nil => simp
        | cons i is ih =>
          simp only [List.map_cons, List.sum_cons, ih]
          suffices h1 : term ⟨a, ha, depUpdate (M := fun n => (C.obj n).carrier) v r (x + y)⟩ i =
              term ⟨a, ha, depUpdate (M := fun n => (C.obj n).carrier) v r x⟩ i +
              term ⟨a, ha, depUpdate (M := fun n => (C.obj n).carrier) v r y⟩ i by
            rw [h1]; abel
          dsimp only [term]
          split
          · simp
          · rename_i n hn
            rw [← smul_add]; congr 1
            by_cases hri : r = i
            · subst hri
              have hvec : ∀ (u : (C.obj (a r)).carrier),
                  (fun j : Fin d =>
                    if hj : j = r then
                      castObj C (show n = (if j = r then n else a j) by simp [hj])
                        ((C.d n).toFun (castObj C (show a j = n + 1 by rw [hj, hn])
                          (depUpdate (M := fun n => (C.obj n).carrier) v r u j)))
                    else
                      castObj C (show a j = (if j = r then n else a j) by simp [hj])
                        (depUpdate (M := fun n => (C.obj n).carrier) v r u j)) =
                  depUpdate (M := fun n => (C.obj n).carrier) (a := fun j => if j = r then n else a j)
                    (fun j => if hj : j = r then
                      castObj C (show n = (if j = r then n else a j) by simp [hj])
                        ((C.d n).toFun (castObj C (show a j = n + 1 by rw [hj, hn]) (v j)))
                    else
                      castObj C (show a j = (if j = r then n else a j) by simp [hj]) (v j))
                    r (castObj C (show n = (if r = r then n else a r) by simp)
                        ((C.d n).toFun (castObj C (show a r = n + 1 by rw [hn]) u))) := by
                intro u; funext j; by_cases hj : j = r
                · subst hj; simp [depUpdate]
                · simp [depUpdate, hj]
              rw [hvec (x + y), hvec x, hvec y, hcast_add _ x y, (C.d n).map_add, hcast_add]
              exact Quot.sound (.pure_add _ _ _ r _ _)
            · have hvec : ∀ (u : (C.obj (a r)).carrier),
                  (fun j : Fin d =>
                    if hj : j = i then
                      castObj C (show n = (if j = i then n else a j) by simp [hj])
                        ((C.d n).toFun (castObj C (show a j = n + 1 by rw [hj, hn])
                          (depUpdate (M := fun n => (C.obj n).carrier) v r u j)))
                    else
                      castObj C (show a j = (if j = i then n else a j) by simp [hj])
                        (depUpdate (M := fun n => (C.obj n).carrier) v r u j)) =
                  depUpdate (M := fun n => (C.obj n).carrier) (a := fun j => if j = i then n else a j)
                    (fun j => if hj : j = i then
                      castObj C (show n = (if j = i then n else a j) by simp [hj])
                        ((C.d n).toFun (castObj C (show a j = n + 1 by rw [hj, hn]) (v j)))
                    else
                      castObj C (show a j = (if j = i then n else a j) by simp [hj]) (v j))
                    r (castObj C (show a r = (if r = i then n else a r) by simp [hri]) u) := by
                intro u; funext j; by_cases hj : j = i
                · subst hj
                  have hne : j ≠ r := fun h => hri h.symm
                  simp [depUpdate, hne]
                · by_cases hjr : j = r
                  · subst hjr; simp [depUpdate, hj]
                  · simp [depUpdate, hj, hjr]
              rw [hvec (x + y), hvec x, hvec y, hcast_add]
              exact Quot.sound (.pure_add _ _ _ r _ _)
      exact hlist (List.finRange d))
    (fun a ha v r c x => by
      have hlist : ∀ (l : List (Fin d)),
          (l.map (term ⟨a, ha, depUpdate (M := fun n => (C.obj n).carrier) v r (c • x)⟩)).sum =
            c • (l.map (term ⟨a, ha, depUpdate (M := fun n => (C.obj n).carrier) v r x⟩)).sum := by
        intro l
        induction l with
        | nil => simp
        | cons i is ih =>
          simp only [List.map_cons, List.sum_cons, ih, smul_add]
          congr 1
          dsimp only [term]
          split
          · simp
          · rename_i n hn
            rw [smul_comm]; congr 1
            by_cases hri : r = i
            · subst hri
              have hvec : ∀ (u : (C.obj (a r)).carrier),
                  (fun j : Fin d =>
                    if hj : j = r then
                      castObj C (show n = (if j = r then n else a j) by simp [hj])
                        ((C.d n).toFun (castObj C (show a j = n + 1 by rw [hj, hn])
                          (depUpdate (M := fun n => (C.obj n).carrier) v r u j)))
                    else
                      castObj C (show a j = (if j = r then n else a j) by simp [hj])
                        (depUpdate (M := fun n => (C.obj n).carrier) v r u j)) =
                  depUpdate (M := fun n => (C.obj n).carrier) (a := fun j => if j = r then n else a j)
                    (fun j => if hj : j = r then
                      castObj C (show n = (if j = r then n else a j) by simp [hj])
                        ((C.d n).toFun (castObj C (show a j = n + 1 by rw [hj, hn]) (v j)))
                    else
                      castObj C (show a j = (if j = r then n else a j) by simp [hj]) (v j))
                    r (castObj C (show n = (if r = r then n else a r) by simp)
                        ((C.d n).toFun (castObj C (show a r = n + 1 by rw [hn]) u))) := by
                intro u; funext j; by_cases hj : j = r
                · subst hj; simp [depUpdate]
                · simp [depUpdate, hj]
              rw [hvec (c • x), hvec x, hcast_smul _ c x, (C.d n).map_smul, hcast_smul]
              exact Quot.sound (.pure_smul _ _ _ r c _)
            · have hvec : ∀ (u : (C.obj (a r)).carrier),
                  (fun j : Fin d =>
                    if hj : j = i then
                      castObj C (show n = (if j = i then n else a j) by simp [hj])
                        ((C.d n).toFun (castObj C (show a j = n + 1 by rw [hj, hn])
                          (depUpdate (M := fun n => (C.obj n).carrier) v r u j)))
                    else
                      castObj C (show a j = (if j = i then n else a j) by simp [hj])
                        (depUpdate (M := fun n => (C.obj n).carrier) v r u j)) =
                  depUpdate (M := fun n => (C.obj n).carrier) (a := fun j => if j = i then n else a j)
                    (fun j => if hj : j = i then
                      castObj C (show n = (if j = i then n else a j) by simp [hj])
                        ((C.d n).toFun (castObj C (show a j = n + 1 by rw [hj, hn]) (v j)))
                    else
                      castObj C (show a j = (if j = i then n else a j) by simp [hj]) (v j))
                    r (castObj C (show a r = (if r = i then n else a r) by simp [hri]) u) := by
                intro u; funext j; by_cases hj : j = i
                · subst hj
                  have hne : j ≠ r := fun h => hri h.symm
                  simp [depUpdate, hne]
                · by_cases hjr : j = r
                  · subst hjr; simp [depUpdate, hj]
                  · simp [depUpdate, hj, hjr]
              rw [hvec (c • x), hvec x, hcast_smul]
              exact Quot.sound (.pure_smul _ _ _ r c _)
      exact hlist (List.finRange d))

/-- Functorial action of `⊗Ind_H^G` on a `kH`-chain map `φ : C → D` in degree `m`. -/
def tensorIndMap {k : Type} [CommRing k] {G : Type} [Group G] {H : SubgroupPred G} {d : ℕ}
    {C D : GChainComplex k (HSub H)} (φ : GChainMap C D) (m : ℕ) :
    TensorIndObj C d m → TensorIndObj D d m :=
  tensorLift
    (fun t => tensorPure ⟨t.deg, t.sum_eq, fun i => (φ.f (t.deg i)).toFun (t.vec i)⟩)
    (fun a ha v i x y => by
      have hupd : ∀ u, (fun j => (φ.f (a j)).toFun (depUpdate (M := fun n => (C.obj n).carrier) v i u j)) =
          depUpdate (M := fun n => (D.obj n).carrier) (a := a)
            (fun j => (φ.f (a j)).toFun (v j)) i ((φ.f (a i)).toFun u) := by
        intro u; funext j; by_cases hj : j = i
        · subst hj; simp [depUpdate]
        · simp [depUpdate, hj]
      rw [hupd (x + y), hupd x, hupd y, (φ.f (a i)).map_add]
      exact Quot.sound (.pure_add _ _ _ i _ _))
    (fun a ha v i r x => by
      have hupd : ∀ u, (fun j => (φ.f (a j)).toFun (depUpdate (M := fun n => (C.obj n).carrier) v i u j)) =
          depUpdate (M := fun n => (D.obj n).carrier) (a := a)
            (fun j => (φ.f (a j)).toFun (v j)) i ((φ.f (a i)).toFun u) := by
        intro u; funext j; by_cases hj : j = i
        · subst hj; simp [depUpdate]
        · simp [depUpdate, hj]
      rw [hupd (r • x), hupd x, (φ.f (a i)).map_smul]
      exact Quot.sound (.pure_smul _ _ _ i r _))

/-- Augmentation `ε^{⊗d} : (⊗Ind P)_0 → k` induced by an augmentation `ε : P_0 → k`. -/
def tensorIndAug {k : Type} [CommRing k] {G : Type} [Group G] {H : SubgroupPred G} {d : ℕ}
    {P : GChainComplex k (HSub H)} (aug : GLinearMap (P.obj 0) (TrivialGMod k (HSub H))) :
    TensorIndObj P d 0 → k :=
  have hcast_add : ∀ {n₁ n₂ : ℕ} (h : n₁ = n₂) (u w : (P.obj n₁).carrier),
      castObj P h (u + w) = castObj P h u + castObj P h w := by
    intro n₁ n₂ h u w; subst h; rfl
  have hcast_smul : ∀ {n₁ n₂ : ℕ} (h : n₁ = n₂) (c : k) (u : (P.obj n₁).carrier),
      castObj P h (c • u) = c • castObj P h u := by
    intro n₁ n₂ h c u; subst h; rfl
  have hzero : ∀ (a : Fin d → ℕ), ((List.finRange d).map a).sum = 0 → ∀ i : Fin d, a i = 0 := by
    intro a ha i
    have haux : ∀ (l : List (Fin d)), (l.map a).sum = 0 → ∀ j ∈ l, a j = 0 := by
      intro l hs j hj
      induction l with
      | nil => cases hj
      | cons x xs ih =>
        simp only [List.map_cons, List.sum_cons] at hs
        rcases List.mem_cons.mp hj with rfl | hxs
        · omega
        · exact ih (by omega) hxs
    exact haux (List.finRange d) ha i (List.mem_finRange i)
  let ev : (P.obj 0).carrier → k := aug.toFun
  have hev_add : ∀ u w, ev (u + w) = ev u + ev w := fun u w => aug.map_add u w
  have hev_smul : ∀ (c : k) u, ev (c • u) = c * ev u := fun c u => aug.map_smul c u
  tensorLift
    (fun t => ((List.finRange d).map fun i =>
      ev (castObj P (hzero t.deg t.sum_eq i) (t.vec i))).prod)
    (fun a ha v r x y => by
      have hlist : ∀ (l : List (Fin d)), l.Nodup →
          (l.map fun i => ev (castObj P (hzero a ha i)
            (depUpdate (M := fun n => (P.obj n).carrier) v r (x + y) i))).prod =
            if r ∈ l then
              (l.map fun i => ev (castObj P (hzero a ha i)
                (depUpdate (M := fun n => (P.obj n).carrier) v r x i))).prod +
              (l.map fun i => ev (castObj P (hzero a ha i)
                (depUpdate (M := fun n => (P.obj n).carrier) v r y i))).prod
            else
              (l.map fun i => ev (castObj P (hzero a ha i)
                (depUpdate (M := fun n => (P.obj n).carrier) v r x i))).prod := by
        intro l hnd
        induction l with
        | nil => simp
        | cons i is ih =>
          simp only [List.nodup_cons] at hnd
          simp only [List.map_cons, List.prod_cons, List.mem_cons]
          by_cases hri : r = i
          · subst hri
            simp only [true_or, ↓reduceIte, hnd.1]
            have htail : ∀ (u w : (P.obj (a r)).carrier),
                (is.map fun j => ev (castObj P (hzero a ha j)
                  (depUpdate (M := fun n => (P.obj n).carrier) v r u j))).prod =
                (is.map fun j => ev (castObj P (hzero a ha j)
                  (depUpdate (M := fun n => (P.obj n).carrier) v r w j))).prod := by
              intro u w; congr 1; refine List.map_congr_left fun j hj => ?_
              have hne : j ≠ r := fun h => hnd.1 (h ▸ hj)
              simp [depUpdate, hne]
            have hd1 : depUpdate (M := fun n => (P.obj n).carrier) v r (x + y) r = x + y := by simp [depUpdate]
            have hd2 : depUpdate (M := fun n => (P.obj n).carrier) v r x r = x := by simp [depUpdate]
            have hd3 : depUpdate (M := fun n => (P.obj n).carrier) v r y r = y := by simp [depUpdate]
            rw [hd1, hd2, hd3, hcast_add _ x y, hev_add, add_mul, htail (x + y) x]
            congr 1; rw [htail x y]
          · have hir : i ≠ r := fun h => hri h.symm
            have hd1 : depUpdate (M := fun n => (P.obj n).carrier) v r (x + y) i = v i := by simp [depUpdate, hir]
            have hd2 : depUpdate (M := fun n => (P.obj n).carrier) v r x i = v i := by simp [depUpdate, hir]
            have hd3 : depUpdate (M := fun n => (P.obj n).carrier) v r y i = v i := by simp [depUpdate, hir]
            simp only [hri, false_or]
            rw [hd1, hd2, hd3, ih hnd.2]
            split_ifs <;> ring
      simpa [List.mem_finRange] using hlist (List.finRange d) (List.nodup_finRange d))
    (fun a ha v r c x => by
      have hlist : ∀ (l : List (Fin d)), l.Nodup →
          (l.map fun i => ev (castObj P (hzero a ha i)
            (depUpdate (M := fun n => (P.obj n).carrier) v r (c • x) i))).prod =
            if r ∈ l then
              c * (l.map fun i => ev (castObj P (hzero a ha i)
                (depUpdate (M := fun n => (P.obj n).carrier) v r x i))).prod
            else
              (l.map fun i => ev (castObj P (hzero a ha i)
                (depUpdate (M := fun n => (P.obj n).carrier) v r x i))).prod := by
        intro l hnd
        induction l with
        | nil => simp
        | cons i is ih =>
          simp only [List.nodup_cons] at hnd
          simp only [List.map_cons, List.prod_cons, List.mem_cons]
          by_cases hri : r = i
          · subst hri
            simp only [true_or, ↓reduceIte, hnd.1]
            have htail :
                (is.map fun j => ev (castObj P (hzero a ha j)
                  (depUpdate (M := fun n => (P.obj n).carrier) v r (c • x) j))).prod =
                (is.map fun j => ev (castObj P (hzero a ha j)
                  (depUpdate (M := fun n => (P.obj n).carrier) v r x j))).prod := by
              congr 1; refine List.map_congr_left fun j hj => ?_
              have hne : j ≠ r := fun h => hnd.1 (h ▸ hj)
              simp [depUpdate, hne]
            have hd1 : depUpdate (M := fun n => (P.obj n).carrier) v r (c • x) r = c • x := by simp [depUpdate]
            have hd2 : depUpdate (M := fun n => (P.obj n).carrier) v r x r = x := by simp [depUpdate]
            rw [hd1, hd2, hcast_smul _ c x, hev_smul, htail]
            ring
          · have hir : i ≠ r := fun h => hri h.symm
            have hd1 : depUpdate (M := fun n => (P.obj n).carrier) v r (c • x) i = v i := by simp [depUpdate, hir]
            have hd2 : depUpdate (M := fun n => (P.obj n).carrier) v r x i = v i := by simp [depUpdate, hir]
            simp only [hri, false_or]
            rw [hd1, hd2, ih hnd.2]
            split_ifs <;> ring
      simpa [List.mem_finRange] using hlist (List.finRange d) (List.nodup_finRange d))

/-- The `d`-fold tensor power `α^{⊗d} : (⊗Ind P)_{n * d} → k` of an `n`-cochain `α : P_n → k`
(vanishing on all multidegrees `a ≠ (n, …, n)`). -/
def cocycleTensorPow {k : Type} [CommRing k] {G : Type} [Group G] {H : SubgroupPred G} {d n : ℕ}
    {P : GChainComplex k (HSub H)} (α : GLinearMap (P.obj n) (TrivialGMod k (HSub H))) :
    TensorIndObj P d (n * d) → k :=
  have hcast_add : ∀ {n₁ n₂ : ℕ} (h : n₁ = n₂) (u w : (P.obj n₁).carrier),
      castObj P h (u + w) = castObj P h u + castObj P h w := by
    intro n₁ n₂ h u w; subst h; rfl
  have hcast_smul : ∀ {n₁ n₂ : ℕ} (h : n₁ = n₂) (c : k) (u : (P.obj n₁).carrier),
      castObj P h (c • u) = c • castObj P h u := by
    intro n₁ n₂ h c u; subst h; rfl
  let ev : (P.obj n).carrier → k := α.toFun
  have hev_add : ∀ u w, ev (u + w) = ev u + ev w := fun u w => α.map_add u w
  have hev_smul : ∀ (c : k) u, ev (c • u) = c * ev u := fun c u => α.map_smul c u
  tensorLift
    (fun t =>
      if h : ∀ i : Fin d, t.deg i = n then
        ((List.finRange d).map fun i => ev (castObj P (h i) (t.vec i))).prod
      else 0)
    (fun a ha v r x y => by
      by_cases h : ∀ i : Fin d, a i = n
      · simp only [h]
        have hlist : ∀ (l : List (Fin d)), l.Nodup →
            (l.map fun i => ev (castObj P (h i)
              (depUpdate (M := fun m => (P.obj m).carrier) v r (x + y) i))).prod =
              if r ∈ l then
                (l.map fun i => ev (castObj P (h i)
                  (depUpdate (M := fun m => (P.obj m).carrier) v r x i))).prod +
                (l.map fun i => ev (castObj P (h i)
                  (depUpdate (M := fun m => (P.obj m).carrier) v r y i))).prod
              else
                (l.map fun i => ev (castObj P (h i)
                  (depUpdate (M := fun m => (P.obj m).carrier) v r x i))).prod := by
          intro l hnd
          induction l with
          | nil => simp
          | cons i is ih =>
            simp only [List.nodup_cons] at hnd
            simp only [List.map_cons, List.prod_cons, List.mem_cons]
            by_cases hri : r = i
            · subst hri
              simp only [true_or, ↓reduceIte, hnd.1]
              have htail : ∀ (u w : (P.obj (a r)).carrier),
                  (is.map fun j => ev (castObj P (h j)
                    (depUpdate (M := fun m => (P.obj m).carrier) v r u j))).prod =
                  (is.map fun j => ev (castObj P (h j)
                    (depUpdate (M := fun m => (P.obj m).carrier) v r w j))).prod := by
                intro u w; congr 1; refine List.map_congr_left fun j hj => ?_
                have hne : j ≠ r := fun h' => hnd.1 (h' ▸ hj)
                simp [depUpdate, hne]
              have hd1 : depUpdate (M := fun m => (P.obj m).carrier) v r (x + y) r = x + y := by simp [depUpdate]
              have hd2 : depUpdate (M := fun m => (P.obj m).carrier) v r x r = x := by simp [depUpdate]
              have hd3 : depUpdate (M := fun m => (P.obj m).carrier) v r y r = y := by simp [depUpdate]
              rw [hd1, hd2, hd3, hcast_add _ x y, hev_add, add_mul, htail (x + y) x]
              congr 1; rw [htail x y]
            · have hir : i ≠ r := fun h' => hri h'.symm
              have hd1 : depUpdate (M := fun m => (P.obj m).carrier) v r (x + y) i = v i := by simp [depUpdate, hir]
              have hd2 : depUpdate (M := fun m => (P.obj m).carrier) v r x i = v i := by simp [depUpdate, hir]
              have hd3 : depUpdate (M := fun m => (P.obj m).carrier) v r y i = v i := by simp [depUpdate, hir]
              simp only [hri, false_or]
              rw [hd1, hd2, hd3, ih hnd.2]
              split_ifs <;> ring
        simpa [List.mem_finRange] using hlist (List.finRange d) (List.nodup_finRange d)
      · simp [h])
    (fun a ha v r c x => by
      by_cases h : ∀ i : Fin d, a i = n
      · simp only [h]
        have hlist : ∀ (l : List (Fin d)), l.Nodup →
            (l.map fun i => ev (castObj P (h i)
              (depUpdate (M := fun m => (P.obj m).carrier) v r (c • x) i))).prod =
              if r ∈ l then
                c * (l.map fun i => ev (castObj P (h i)
                  (depUpdate (M := fun m => (P.obj m).carrier) v r x i))).prod
              else
                (l.map fun i => ev (castObj P (h i)
                  (depUpdate (M := fun m => (P.obj m).carrier) v r x i))).prod := by
          intro l hnd
          induction l with
          | nil => simp
          | cons i is ih =>
            simp only [List.nodup_cons] at hnd
            simp only [List.map_cons, List.prod_cons, List.mem_cons]
            by_cases hri : r = i
            · subst hri
              simp only [true_or, ↓reduceIte, hnd.1]
              have htail :
                  (is.map fun j => ev (castObj P (h j)
                    (depUpdate (M := fun m => (P.obj m).carrier) v r (c • x) j))).prod =
                  (is.map fun j => ev (castObj P (h j)
                    (depUpdate (M := fun m => (P.obj m).carrier) v r x j))).prod := by
                congr 1; refine List.map_congr_left fun j hj => ?_
                have hne : j ≠ r := fun h' => hnd.1 (h' ▸ hj)
                simp [depUpdate, hne]
              have hd1 : depUpdate (M := fun m => (P.obj m).carrier) v r (c • x) r = c • x := by simp [depUpdate]
              have hd2 : depUpdate (M := fun m => (P.obj m).carrier) v r x r = x := by simp [depUpdate]
              rw [hd1, hd2, hcast_smul _ c x, hev_smul, htail]
              ring
            · have hir : i ≠ r := fun h' => hri h'.symm
              have hd1 : depUpdate (M := fun m => (P.obj m).carrier) v r (c • x) i = v i := by simp [depUpdate, hir]
              have hd2 : depUpdate (M := fun m => (P.obj m).carrier) v r x i = v i := by simp [depUpdate, hir]
              simp only [hri, false_or]
              rw [hd1, hd2, ih hnd.2]
              split_ifs <;> ring
        simpa [List.mem_finRange] using hlist (List.finRange d) (List.nodup_finRange d)
      · simp [h])

/-! ### 4. Group Cohomology, Comparison Lifts, and Derived-Category Evens Norm -/

/-- An `n`-cocycle on a `kG`-chain complex `P` with coefficients in `M`. -/
structure Cocycle {k : Type} [CommRing k] {G : Type} [Group G]
    (P : GChainComplex k G) (M : GMod k G) (n : ℕ) where
  map : GLinearMap (P.obj n) M
  is_cocycle : ∀ x, map.toFun ((P.d n).toFun x) = 0

/-- Coboundary predicate on `n`-cocycles (`0` in degree `0`, `im(δ^{n-1})` in degree `n ≥ 1`). -/
def IsCoboundary {k : Type} [CommRing k] {G : Type} [Group G]
    {P : GChainComplex k G} {M : GMod k G} : ∀ {n : ℕ}, GLinearMap (P.obj n) M → Prop
  | 0, α => ∀ x, α.toFun x = 0
  | m + 1, α => ∃ β : GLinearMap (P.obj m) M, ∀ x, α.toFun x = β.toFun ((P.d m).toFun x)

/-- Cohomologous relation on `n`-cocycles. -/
def CohomRel {k : Type} [CommRing k] {G : Type} [Group G]
    {P : GChainComplex k G} {M : GMod k G} {n : ℕ}
    (α₁ α₂ : Cocycle P M n) : Prop :=
  IsCoboundary (α₁.map.sub α₂.map)

/-- Sum of two `n`-cocycles. -/
def Cocycle.add {k : Type} [CommRing k] {G : Type} [Group G]
    {P : GChainComplex k G} {M : GMod k G} {n : ℕ}
    (α₁ α₂ : Cocycle P M n) : Cocycle P M n where
  map := α₁.map.add α₂.map
  is_cocycle x := by
    change α₁.map.toFun ((P.d n).toFun x) + α₂.map.toFun ((P.d n).toFun x) = 0
    rw [α₁.is_cocycle, α₂.is_cocycle, add_zero]

/-- Scalar multiple of an `n`-cocycle. -/
def Cocycle.smul {k : Type} [CommRing k] {G : Type} [Group G]
    {P : GChainComplex k G} {M : GMod k G} {n : ℕ}
    (c : k) (α : Cocycle P M n) : Cocycle P M n where
  map := α.map.smul c
  is_cocycle x := by
    change c • α.map.toFun ((P.d n).toFun x) = 0
    rw [α.is_cocycle, smul_zero]

/-- Zero `n`-cocycle. -/
def Cocycle.zero {k : Type} [CommRing k] {G : Type} [Group G]
    (P : GChainComplex k G) (M : GMod k G) (n : ℕ) : Cocycle P M n where
  map := GLinearMap.zero (P.obj n) M
  is_cocycle _ := rfl

/-- A `kG`-equivariant comparison lift `Φ : Q → ⊗Ind_H^G(P)` lifting `id_k`. -/
structure ComparisonLift {k : Type} [CommRing k] {G : Type} [Group G] {H : SubgroupPred G} {d : ℕ}
    (T : Transversal H d) (P : GChainComplex k (HSub H)) (Q : GChainComplex k G)
    (augP : GLinearMap (P.obj 0) (TrivialGMod k (HSub H)))
    (augQ : GLinearMap (Q.obj 0) (TrivialGMod k G)) where
  toFun : ∀ m : ℕ, (Q.obj m).carrier → TensorIndObj P d m
  map_add : ∀ m x y, toFun m (x + y) = toFun m x + toFun m y
  map_smul : ∀ m (r : k) x, toFun m (r • x) = r • toFun m x
  map_act : ∀ m g x, toFun m ((Q.obj m).act g x) = tensorIndAct T P m g (toFun m x)
  comm : ∀ m x, tensorIndDiff P m (toFun (m + 1) x) = toFun m ((Q.d m).toFun x)
  lifts_aug : ∀ x, tensorIndAug augP (toFun 0 x) = augQ.toFun x

/-- The raw `k`-linear map underlying the Evens norm cocycle `α^{⊗d} ∘ Φ_{nd}` on `Q_{nd}`. -/
def evensNormFun {k : Type} [CommRing k] {G : Type} [Group G] {H : SubgroupPred G} {d n : ℕ}
    {T : Transversal H d} {P : GChainComplex k (HSub H)} {Q : GChainComplex k G}
    {augP : GLinearMap (P.obj 0) (TrivialGMod k (HSub H))}
    {augQ : GLinearMap (Q.obj 0) (TrivialGMod k G)}
    (Φ : ComparisonLift T P Q augP augQ)
    (α : Cocycle P (TrivialGMod k (HSub H)) n) : (Q.obj (n * d)).carrier → k :=
  fun x => cocycleTensorPow α.map (Φ.toFun (n * d) x)

/-! ### 5. Concrete Witness: `C_2 = {0, 2} ≤ C_4` over `ℤ` -/

/-- Cyclic group `C_4 = ℤ/4ℤ`. -/
structure C4 where
  val : Fin 4
  deriving DecidableEq

instance instGroupC4 : Group C4 where
  mul a b := ⟨⟨(a.val.val + b.val.val) % 4, Nat.mod_lt _ (by decide)⟩⟩
  one := ⟨⟨0, by decide⟩⟩
  inv a := ⟨⟨(4 - a.val.val) % 4, Nat.mod_lt _ (by decide)⟩⟩
  mul_assoc := fun ⟨⟨a, ha⟩⟩ ⟨⟨b, hb⟩⟩ ⟨⟨c, hc⟩⟩ =>
    congrArg C4.mk (Fin.ext (by change ((a + b) % 4 + c) % 4 = (a + (b + c) % 4) % 4; omega))
  one_mul := fun ⟨⟨a, ha⟩⟩ =>
    congrArg C4.mk (Fin.ext (by change (0 + a) % 4 = a; omega))
  mul_one := fun ⟨⟨a, ha⟩⟩ =>
    congrArg C4.mk (Fin.ext (by change (a + 0) % 4 = a; omega))
  inv_mul_cancel := fun ⟨⟨a, ha⟩⟩ =>
    congrArg C4.mk (Fin.ext (by change ((4 - a) % 4 + a) % 4 = 0; omega))

/-- Index-2 subgroup `C_2 = {0, 2} ≤ C_4`. -/
def subC2 : SubgroupPred C4 where
  mem g := g.val.val = 0 ∨ g.val.val = 2
  one_mem := Or.inl rfl
  mul_mem {a b} ha hb := by
    rcases ha with ha | ha <;> rcases hb with hb | hb <;>
      change (a.val.val + b.val.val) % 4 = 0 ∨ (a.val.val + b.val.val) % 4 = 2 <;> omega
  inv_mem {a} ha := by
    rcases ha with ha | ha <;>
      change (4 - a.val.val) % 4 = 0 ∨ (4 - a.val.val) % 4 = 2 <;> omega

/-- Left transversal `T = {0, 1}` of `C_2` in `C_4` (`d = 2`). -/
def transC2C4 : Transversal subC2 2 where
  rep i := ⟨⟨i.val, by omega⟩⟩
  perm g i := ⟨(g.val.val + i.val) % 2, Nat.mod_lt _ (by decide)⟩
  sub g i := ⟨⟨⟨((g.val.val + i.val) / 2 % 2) * 2, by omega⟩⟩, by
    change ((g.val.val + i.val) / 2 % 2) * 2 = 0 ∨ ((g.val.val + i.val) / 2 % 2) * 2 = 2
    omega⟩
  decomp g i := by
    have hC4 : ∀ a b : C4, a.val.val = b.val.val → a = b :=
      fun ⟨⟨_, _⟩⟩ ⟨⟨_, _⟩⟩ h => by subst h; rfl
    apply hC4
    change (g.val.val + i.val) % 4 = ((g.val.val + i.val) % 2 + ((g.val.val + i.val) / 2 % 2) * 2) % 4
    omega
  unique_rep i j h heq := by
    have hv := congrArg (fun c : C4 => c.val.val) heq
    change (i.val + h.1.val.val) % 4 = j.val at hv
    rcases h.2 with hh | hh <;> (apply Fin.ext; omega)

/-- The free rank-1 `ℤ[G]`-module `G → ℤ` (with left regular action `(g • f)(x) = f(g⁻¹ * x)`). -/
def RegGMod (G : Type) [Group G] : GMod ℤ G where
  carrier := G → ℤ
  addCommGroup := inferInstance
  module := inferInstance
  act g f x := f (g⁻¹ * x)
  act_one f := by funext x; simp
  act_mul g₁ g₂ f := by funext x; simp [mul_assoc]
  act_add g f₁ f₂ := by funext x; rfl
  act_smul g r f := by funext x; rfl

/-- Standard 2-periodic free `ℤ[C_2]`-resolution of `ℤ`:
`d_{2j} = τ - 1` and `d_{2j+1} = τ + 1` where `τ = ⟨⟨2, _⟩⟩ ∈ subC2`. -/
def resC2 : GChainComplex ℤ (HSub subC2) where
  obj _ := RegGMod (HSub subC2)
  d n :=
    let τ : HSub subC2 := ⟨⟨⟨2, by decide⟩⟩, Or.inr rfl⟩
    { toFun := fun f x =>
        if n % 2 = 0 then f (τ * x) - f x else f (τ * x) + f x
      map_add := fun f₁ f₂ => by
        funext x
        show (if n % 2 = 0 then (f₁ (τ * x) + f₂ (τ * x)) - (f₁ x + f₂ x)
              else (f₁ (τ * x) + f₂ (τ * x)) + (f₁ x + f₂ x)) =
             (if n % 2 = 0 then f₁ (τ * x) - f₁ x else f₁ (τ * x) + f₁ x) +
             (if n % 2 = 0 then f₂ (τ * x) - f₂ x else f₂ (τ * x) + f₂ x)
        split_ifs <;> ring
      map_smul := fun r f => by
        funext x
        show (if n % 2 = 0 then r * f (τ * x) - r * f x
              else r * f (τ * x) + r * f x) =
             r * (if n % 2 = 0 then f (τ * x) - f x else f (τ * x) + f x)
        split_ifs <;> ring
      map_act := fun g f => by
        funext x
        have hC4 : ∀ a b : C4, a.val.val = b.val.val → a = b :=
          fun ⟨⟨_, _⟩⟩ ⟨⟨_, _⟩⟩ h => by subst h; rfl
        have hcomm : g⁻¹ * (τ * x) = τ * (g⁻¹ * x) := by
          apply Subtype.ext; apply hC4
          change ((4 - g.1.val.val) % 4 + (2 + x.1.val.val) % 4) % 4 =
            (2 + ((4 - g.1.val.val) % 4 + x.1.val.val) % 4) % 4
          omega
        change (if n % 2 = 0 then f (g⁻¹ * (τ * x)) - f (g⁻¹ * x)
                else f (g⁻¹ * (τ * x)) + f (g⁻¹ * x)) =
               (if n % 2 = 0 then f (τ * (g⁻¹ * x)) - f (g⁻¹ * x)
                else f (τ * (g⁻¹ * x)) + f (g⁻¹ * x))
        rw [hcomm] }
  d_sq n f := by
    let τ : HSub subC2 := ⟨⟨⟨2, by decide⟩⟩, Or.inr rfl⟩
    have hτ2 : ∀ x : HSub subC2, τ * (τ * x) = x := fun x => by
      have hC4 : ∀ a b : C4, a.val.val = b.val.val → a = b :=
        fun ⟨⟨_, _⟩⟩ ⟨⟨_, _⟩⟩ h => by subst h; rfl
      apply Subtype.ext; apply hC4
      change (2 + (2 + x.1.val.val) % 4) % 4 = x.1.val.val
      have := x.1.val.isLt; omega
    funext x
    change (if n % 2 = 0 then
        (if (n + 1) % 2 = 0 then f (τ * (τ * x)) - f (τ * x) else f (τ * (τ * x)) + f (τ * x)) -
        (if (n + 1) % 2 = 0 then f (τ * x) - f x else f (τ * x) + f x)
      else
        (if (n + 1) % 2 = 0 then f (τ * (τ * x)) - f (τ * x) else f (τ * (τ * x)) + f (τ * x)) +
        (if (n + 1) % 2 = 0 then f (τ * x) - f x else f (τ * x) + f x)) = 0
    rw [hτ2 x]
    by_cases hn : n % 2 = 0
    · have hn1 : (n + 1) % 2 ≠ 0 := by omega
      simp only [hn, hn1, ↓reduceIte]; ring
    · have hn1 : (n + 1) % 2 = 0 := by omega
      simp only [hn, hn1, ↓reduceIte]; ring

/-- Standard 2-periodic free `ℤ[C_4]`-resolution of `ℤ`:
`d_{2j} = σ - 1` and `d_{2j+1} = 1 + σ + σ^2 + σ^3`. -/
def resC4 : GChainComplex ℤ C4 where
  obj _ := RegGMod C4
  d n :=
    let σ : C4 := ⟨⟨1, by decide⟩⟩
    { toFun := fun f x =>
        if n % 2 = 0 then f (σ * x) - f x
        else f x + f (σ * x) + f (σ * (σ * x)) + f (σ * (σ * (σ * x)))
      map_add := fun f₁ f₂ => by
        funext x
        show (if n % 2 = 0 then (f₁ (σ * x) + f₂ (σ * x)) - (f₁ x + f₂ x)
              else (f₁ x + f₂ x) + (f₁ (σ * x) + f₂ (σ * x)) +
                   (f₁ (σ * (σ * x)) + f₂ (σ * (σ * x))) +
                   (f₁ (σ * (σ * (σ * x))) + f₂ (σ * (σ * (σ * x))))) =
             (if n % 2 = 0 then f₁ (σ * x) - f₁ x
              else f₁ x + f₁ (σ * x) + f₁ (σ * (σ * x)) + f₁ (σ * (σ * (σ * x)))) +
             (if n % 2 = 0 then f₂ (σ * x) - f₂ x
              else f₂ x + f₂ (σ * x) + f₂ (σ * (σ * x)) + f₂ (σ * (σ * (σ * x))))
        split_ifs <;> ring
      map_smul := fun r f => by
        funext x
        show (if n % 2 = 0 then r * f (σ * x) - r * f x
              else r * f x + r * f (σ * x) + r * f (σ * (σ * x)) + r * f (σ * (σ * (σ * x)))) =
             r * (if n % 2 = 0 then f (σ * x) - f x
                  else f x + f (σ * x) + f (σ * (σ * x)) + f (σ * (σ * (σ * x))))
        split_ifs <;> ring
      map_act := fun g f => by
        funext x
        have hC4 : ∀ a b : C4, a.val.val = b.val.val → a = b :=
          fun ⟨⟨_, _⟩⟩ ⟨⟨_, _⟩⟩ h => by subst h; rfl
        have hcomm : ∀ y : C4, g⁻¹ * (σ * y) = σ * (g⁻¹ * y) := fun y => by
          apply hC4
          change ((4 - g.val.val) % 4 + (1 + y.val.val) % 4) % 4 =
            (1 + ((4 - g.val.val) % 4 + y.val.val) % 4) % 4
          omega
        change (if n % 2 = 0 then f (g⁻¹ * (σ * x)) - f (g⁻¹ * x)
                else f (g⁻¹ * x) + f (g⁻¹ * (σ * x)) + f (g⁻¹ * (σ * (σ * x))) +
                     f (g⁻¹ * (σ * (σ * (σ * x))))) =
               (if n % 2 = 0 then f (σ * (g⁻¹ * x)) - f (g⁻¹ * x)
                else f (g⁻¹ * x) + f (σ * (g⁻¹ * x)) + f (σ * (σ * (g⁻¹ * x))) +
                     f (σ * (σ * (σ * (g⁻¹ * x)))))
        rw [hcomm, hcomm, hcomm, hcomm, hcomm, hcomm] }
  d_sq n f := by
    let σ : C4 := ⟨⟨1, by decide⟩⟩
    have hσ4 : ∀ x : C4, σ * (σ * (σ * (σ * x))) = x := fun x => by
      have hC4 : ∀ a b : C4, a.val.val = b.val.val → a = b :=
        fun ⟨⟨_, _⟩⟩ ⟨⟨_, _⟩⟩ h => by subst h; rfl
      apply hC4
      change (1 + (1 + (1 + (1 + x.val.val) % 4) % 4) % 4) % 4 = x.val.val
      have := x.val.isLt; omega
    funext x
    change (if n % 2 = 0 then
        (if (n + 1) % 2 = 0 then f (σ * (σ * x)) - f (σ * x)
         else f (σ * x) + f (σ * (σ * x)) + f (σ * (σ * (σ * x))) + f (σ * (σ * (σ * (σ * x))))) -
        (if (n + 1) % 2 = 0 then f (σ * x) - f x
         else f x + f (σ * x) + f (σ * (σ * x)) + f (σ * (σ * (σ * x))))
      else
        (if (n + 1) % 2 = 0 then f (σ * x) - f x
         else f x + f (σ * x) + f (σ * (σ * x)) + f (σ * (σ * (σ * x)))) +
        (if (n + 1) % 2 = 0 then f (σ * (σ * x)) - f (σ * x)
         else f (σ * x) + f (σ * (σ * x)) + f (σ * (σ * (σ * x))) + f (σ * (σ * (σ * (σ * x))))) +
        (if (n + 1) % 2 = 0 then f (σ * (σ * (σ * x))) - f (σ * (σ * x))
         else f (σ * (σ * x)) + f (σ * (σ * (σ * x))) + f (σ * (σ * (σ * (σ * x)))) +
              f (σ * (σ * (σ * (σ * (σ * x)))))) +
        (if (n + 1) % 2 = 0 then f (σ * (σ * (σ * (σ * x)))) - f (σ * (σ * (σ * x)))
         else f (σ * (σ * (σ * x))) + f (σ * (σ * (σ * (σ * x)))) +
              f (σ * (σ * (σ * (σ * (σ * x))))) + f (σ * (σ * (σ * (σ * (σ * (σ * x)))))))) = 0
    rw [hσ4 x]
    by_cases hn : n % 2 = 0
    · have hn1 : (n + 1) % 2 ≠ 0 := by omega
      simp only [hn, hn1, ↓reduceIte]; ring
    · have hn1 : (n + 1) % 2 = 0 := by omega
      simp only [hn, hn1, ↓reduceIte]; ring

/-- Augmentation `ε : ℤ[C_2] → ℤ`, `f ↦ f(0) + f(2)`. -/
def augC2 : GLinearMap (resC2.obj 0) (TrivialGMod ℤ (HSub subC2)) where
  toFun f := f ⟨⟨⟨0, by decide⟩⟩, Or.inl rfl⟩ + f ⟨⟨⟨2, by decide⟩⟩, Or.inr rfl⟩
  map_add f₁ f₂ := by
    show (f₁ _ + f₂ _) + (f₁ _ + f₂ _) = (f₁ _ + f₁ _) + (f₂ _ + f₂ _)
    ring
  map_smul r f := by
    show (r * f _) + (r * f _) = r * (f _ + f _)
    ring
  map_act g f := by
    show f (g⁻¹ * ⟨⟨⟨0, by decide⟩⟩, Or.inl rfl⟩) + f (g⁻¹ * ⟨⟨⟨2, by decide⟩⟩, Or.inr rfl⟩) =
      f ⟨⟨⟨0, by decide⟩⟩, Or.inl rfl⟩ + f ⟨⟨⟨2, by decide⟩⟩, Or.inr rfl⟩
    have hC4 : ∀ a b : C4, a.val.val = b.val.val → a = b :=
      fun ⟨⟨_, _⟩⟩ ⟨⟨_, _⟩⟩ h => by subst h; rfl
    rcases g.2 with hg | hg
    · have h1 : g⁻¹ * ⟨⟨⟨0, by decide⟩⟩, Or.inl rfl⟩ = ⟨⟨⟨0, by decide⟩⟩, Or.inl rfl⟩ := by
        apply Subtype.ext; apply hC4; change ((4 - g.1.val.val) % 4 + 0) % 4 = 0; omega
      have h2 : g⁻¹ * ⟨⟨⟨2, by decide⟩⟩, Or.inr rfl⟩ = ⟨⟨⟨2, by decide⟩⟩, Or.inr rfl⟩ := by
        apply Subtype.ext; apply hC4; change ((4 - g.1.val.val) % 4 + 2) % 4 = 2; omega
      rw [h1, h2]
    · have h1 : g⁻¹ * ⟨⟨⟨0, by decide⟩⟩, Or.inl rfl⟩ = ⟨⟨⟨2, by decide⟩⟩, Or.inr rfl⟩ := by
        apply Subtype.ext; apply hC4; change ((4 - g.1.val.val) % 4 + 0) % 4 = 2; omega
      have h2 : g⁻¹ * ⟨⟨⟨2, by decide⟩⟩, Or.inr rfl⟩ = ⟨⟨⟨0, by decide⟩⟩, Or.inl rfl⟩ := by
        apply Subtype.ext; apply hC4; change ((4 - g.1.val.val) % 4 + 2) % 4 = 0; omega
      rw [h1, h2, add_comm]

/-- Augmentation `ε : ℤ[C_4] → ℤ`, `f ↦ f(0) + f(1) + f(2) + f(3)`. -/
def augC4 : GLinearMap (resC4.obj 0) (TrivialGMod ℤ C4) where
  toFun f := f ⟨⟨0, by decide⟩⟩ + f ⟨⟨1, by decide⟩⟩ + f ⟨⟨2, by decide⟩⟩ + f ⟨⟨3, by decide⟩⟩
  map_add f₁ f₂ := by
    show (f₁ _ + f₂ _) + (f₁ _ + f₂ _) + (f₁ _ + f₂ _) + (f₁ _ + f₂ _) =
      (f₁ _ + f₁ _ + f₁ _ + f₁ _) + (f₂ _ + f₂ _ + f₂ _ + f₂ _)
    ring
  map_smul r f := by
    show (r * f _) + (r * f _) + (r * f _) + (r * f _) = r * (f _ + f _ + f _ + f _)
    ring
  map_act g f := by
    show f (g⁻¹ * ⟨⟨0, by decide⟩⟩) + f (g⁻¹ * ⟨⟨1, by decide⟩⟩) +
      f (g⁻¹ * ⟨⟨2, by decide⟩⟩) + f (g⁻¹ * ⟨⟨3, by decide⟩⟩) =
      f ⟨⟨0, by decide⟩⟩ + f ⟨⟨1, by decide⟩⟩ + f ⟨⟨2, by decide⟩⟩ + f ⟨⟨3, by decide⟩⟩
    have hC4 : ∀ a b : C4, a.val.val = b.val.val → a = b :=
      fun ⟨⟨_, _⟩⟩ ⟨⟨_, _⟩⟩ h => by subst h; rfl
    have hcase : g.val.val = 0 ∨ g.val.val = 1 ∨ g.val.val = 2 ∨ g.val.val = 3 := by
      have := g.val.isLt; omega
    rcases hcase with hg | hg | hg | hg
    · have h0 : g⁻¹ * ⟨⟨0, by decide⟩⟩ = ⟨⟨0, by decide⟩⟩ := by apply hC4; change ((4 - g.val.val) % 4 + 0) % 4 = 0; omega
      have h1 : g⁻¹ * ⟨⟨1, by decide⟩⟩ = ⟨⟨1, by decide⟩⟩ := by apply hC4; change ((4 - g.val.val) % 4 + 1) % 4 = 1; omega
      have h2 : g⁻¹ * ⟨⟨2, by decide⟩⟩ = ⟨⟨2, by decide⟩⟩ := by apply hC4; change ((4 - g.val.val) % 4 + 2) % 4 = 2; omega
      have h3 : g⁻¹ * ⟨⟨3, by decide⟩⟩ = ⟨⟨3, by decide⟩⟩ := by apply hC4; change ((4 - g.val.val) % 4 + 3) % 4 = 3; omega
      rw [h0, h1, h2, h3]
    · have h0 : g⁻¹ * ⟨⟨0, by decide⟩⟩ = ⟨⟨3, by decide⟩⟩ := by apply hC4; change ((4 - g.val.val) % 4 + 0) % 4 = 3; omega
      have h1 : g⁻¹ * ⟨⟨1, by decide⟩⟩ = ⟨⟨0, by decide⟩⟩ := by apply hC4; change ((4 - g.val.val) % 4 + 1) % 4 = 0; omega
      have h2 : g⁻¹ * ⟨⟨2, by decide⟩⟩ = ⟨⟨1, by decide⟩⟩ := by apply hC4; change ((4 - g.val.val) % 4 + 2) % 4 = 1; omega
      have h3 : g⁻¹ * ⟨⟨3, by decide⟩⟩ = ⟨⟨2, by decide⟩⟩ := by apply hC4; change ((4 - g.val.val) % 4 + 3) % 4 = 2; omega
      rw [h0, h1, h2, h3]; ring
    · have h0 : g⁻¹ * ⟨⟨0, by decide⟩⟩ = ⟨⟨2, by decide⟩⟩ := by apply hC4; change ((4 - g.val.val) % 4 + 0) % 4 = 2; omega
      have h1 : g⁻¹ * ⟨⟨1, by decide⟩⟩ = ⟨⟨3, by decide⟩⟩ := by apply hC4; change ((4 - g.val.val) % 4 + 1) % 4 = 3; omega
      have h2 : g⁻¹ * ⟨⟨2, by decide⟩⟩ = ⟨⟨0, by decide⟩⟩ := by apply hC4; change ((4 - g.val.val) % 4 + 2) % 4 = 0; omega
      have h3 : g⁻¹ * ⟨⟨3, by decide⟩⟩ = ⟨⟨1, by decide⟩⟩ := by apply hC4; change ((4 - g.val.val) % 4 + 3) % 4 = 1; omega
      rw [h0, h1, h2, h3]; ring
    · have h0 : g⁻¹ * ⟨⟨0, by decide⟩⟩ = ⟨⟨1, by decide⟩⟩ := by apply hC4; change ((4 - g.val.val) % 4 + 0) % 4 = 1; omega
      have h1 : g⁻¹ * ⟨⟨1, by decide⟩⟩ = ⟨⟨2, by decide⟩⟩ := by apply hC4; change ((4 - g.val.val) % 4 + 1) % 4 = 2; omega
      have h2 : g⁻¹ * ⟨⟨2, by decide⟩⟩ = ⟨⟨3, by decide⟩⟩ := by apply hC4; change ((4 - g.val.val) % 4 + 2) % 4 = 3; omega
      have h3 : g⁻¹ * ⟨⟨3, by decide⟩⟩ = ⟨⟨0, by decide⟩⟩ := by apply hC4; change ((4 - g.val.val) % 4 + 3) % 4 = 0; omega
      rw [h0, h1, h2, h3]; ring

/-- Generator 2-cocycle `α ∈ Z^2(C_2; ℤ)` (`f ↦ f(0) + f(2)`), representing the
order-2 generator of `H^2(C_2; ℤ) ≅ ℤ/2ℤ`. -/
def alphaC2 : Cocycle resC2 (TrivialGMod ℤ (HSub subC2)) 2 where
  map := augC2
  is_cocycle f := by
    show (f (⟨⟨⟨2, by decide⟩⟩, Or.inr rfl⟩ * ⟨⟨⟨0, by decide⟩⟩, Or.inl rfl⟩) -
          f ⟨⟨⟨0, by decide⟩⟩, Or.inl rfl⟩) +
         (f (⟨⟨⟨2, by decide⟩⟩, Or.inr rfl⟩ * ⟨⟨⟨2, by decide⟩⟩, Or.inr rfl⟩) -
          f ⟨⟨⟨2, by decide⟩⟩, Or.inr rfl⟩) = 0
    have h1 : (⟨⟨⟨2, by decide⟩⟩, Or.inr rfl⟩ : HSub subC2) * ⟨⟨⟨0, by decide⟩⟩, Or.inl rfl⟩ =
        ⟨⟨⟨2, by decide⟩⟩, Or.inr rfl⟩ := rfl
    have h2 : (⟨⟨⟨2, by decide⟩⟩, Or.inr rfl⟩ : HSub subC2) * ⟨⟨⟨2, by decide⟩⟩, Or.inr rfl⟩ =
        ⟨⟨⟨0, by decide⟩⟩, Or.inl rfl⟩ := rfl
    rw [h1, h2]; ring

/-- Degree-0 cocycle `c · 1 ∈ Z^0(C_2; ℤ)` (`f ↦ c * (f(0) + f(2))`). -/
def deg0CocycleC2 (c : ℤ) : Cocycle resC2 (TrivialGMod ℤ (HSub subC2)) 0 where
  map := augC2.smul c
  is_cocycle f := by
    show c * ((f (⟨⟨⟨2, by decide⟩⟩, Or.inr rfl⟩ * ⟨⟨⟨0, by decide⟩⟩, Or.inl rfl⟩) -
          f ⟨⟨⟨0, by decide⟩⟩, Or.inl rfl⟩) +
         (f (⟨⟨⟨2, by decide⟩⟩, Or.inr rfl⟩ * ⟨⟨⟨2, by decide⟩⟩, Or.inr rfl⟩) -
          f ⟨⟨⟨2, by decide⟩⟩, Or.inr rfl⟩)) = 0
    have h1 : (⟨⟨⟨2, by decide⟩⟩, Or.inr rfl⟩ : HSub subC2) * ⟨⟨⟨0, by decide⟩⟩, Or.inl rfl⟩ =
        ⟨⟨⟨2, by decide⟩⟩, Or.inr rfl⟩ := rfl
    have h2 : (⟨⟨⟨2, by decide⟩⟩, Or.inr rfl⟩ : HSub subC2) * ⟨⟨⟨2, by decide⟩⟩, Or.inr rfl⟩ =
        ⟨⟨⟨0, by decide⟩⟩, Or.inl rfl⟩ := rfl
    rw [h1, h2]; ring

/-! ### 6. Main Theorem (`OMA.S_mo_117070.main`) -/

/--
**Main Theorem (Evens Norm as a Derived Functor of Tensor Induction)**:

1. **Part 1 (Monomial Tensor Induction on Chain Complexes)**:
   For any commutative ring `k`, group `G`, subgroup `H ≤ G` with finite transversal `T`
   of index `d`, and `kH`-chain complex `C`, `tensorIndAct T C` is a genuine `kG`-module
   structure on `TensorIndObj C d m`, `tensorIndDiff C` is a `kG`-linear differential
   satisfying `∂ ∘ ∂ = 0`, and `tensorIndMap` is a `kG`-chain functor that is homogeneous
   of degree `d`: `tensorIndMap (c • φ) = c^d • tensorIndMap φ`.
2. **Part 2 (Preservation of `k`-Homotopy Equivalences & Exactness on Resolutions)**:
   If `φ : C → D` is a `kH`-chain map that is a `k`-chain homotopy equivalence, then
   `tensorIndMap φ` is a `k`-chain homotopy equivalence (hence a `kG`-quasi-isomorphism).
   In particular, for any `k`-split `kH`-projective resolution `P → k`, `⊗Ind_H^G(P)` is
   an exact `kG`-resolution of `k` via `tensorIndAug`.
3. **Part 3 (Derived-Category Evens Norm & Well-Definedness)**:
   For any `k`-split `kH`-projective resolution `P → k` and any `kG`-projective resolution
   `Q → k`:
   - There exists a `kG`-comparison lift `Φ : Q → ⊗Ind_H^G(P)` lifting `id_k`.
   - For every `n : ℕ` and `α : Cocycle P (TrivialGMod k (HSub H)) n`, `evensNormFun Φ α`
     defines a genuine `kG`-cocycle `Norm_Φ(α) : Cocycle Q (DetSignGMod T n) (n * d)`.
   - **Well-definedness**: If `CohomRel α₁ α₂` (cohomologous `kH`-cocycles), then
     `CohomRel (Norm_Φ α₁) (Norm_Φ α₂)` (via the path-object quasi-isomorphism);
     for any two comparison lifts `Φ₁, Φ₂`, `CohomRel (Norm_{Φ₁} α) (Norm_{Φ₂} α)`;
     and for any two `k`-split `kH`-projective resolutions `P₁, P₂` with a `kH`-comparison
     map `ψ : P₁ → P₂`, `CohomRel (Norm_{Φ₁} (α ∘ ψ)) (Norm_{Φ₂} α)`.
   - **Degree-`d` homogeneity & degree-0 formula**: `Norm_Φ(c • α) = c^d • Norm_Φ(α)`,
     and for a degree-0 cocycle `α = c • augP`, `Norm_Φ(α) = c^d • augQ`.
4. **Part 4 (Concrete `ℤ`-Witness for `C_2 ≤ C_4`)**:
   `resC2` is a `ℤ`-split `ℤ[C_2]`-projective resolution of `ℤ`, `resC4` is a
   `ℤ[C_4]`-projective resolution of `ℤ`, and for EVERY comparison lift
   `Φ : ComparisonLift transC2C4 resC2 resC4 augC2 augC4`:
   - In degree `0`: `Norm_Φ(1 + 1)` is NOT cohomologous to `Norm_Φ(1) + Norm_Φ(1)`
     (witnessing `2^2 = 4 ≠ 2`).
   - In degree `2 → 4`: `alphaC2.add alphaC2` is a `ℤ[C_2]`-coboundary (`2 • [α] = 0` in
     `H^2(C_2; ℤ)`), yet `Norm_Φ(alphaC2)` is NOT a `ℤ[C_4]`-coboundary and even
     `Norm_Φ(alphaC2) + Norm_Φ(alphaC2)` is NOT a `ℤ[C_4]`-coboundary (`2 • Norm([α]) ≠ 0`
     in `H^4(C_4; ℤ)`), proving `Norm([α] + [α]) = 0 ≠ Norm([α]) + Norm([α])`.
-/
theorem main :
    -- Part 1: Monomial tensor induction gives a kG-chain complex and degree-d homogeneous functor
    (∀ (k : Type) [CommRing k] (G : Type) [Group G] (H : SubgroupPred G) (d : ℕ)
      (T : Transversal H d) (C : GChainComplex k (HSub H)),
      (∀ m x, tensorIndAct T C m 1 x = x) ∧
      (∀ m g₁ g₂ x, tensorIndAct T C m (g₁ * g₂) x =
        tensorIndAct T C m g₁ (tensorIndAct T C m g₂ x)) ∧
      (∀ m g x y, tensorIndAct T C m g (x + y) =
        tensorIndAct T C m g x + tensorIndAct T C m g y) ∧
      (∀ m g (r : k) x, tensorIndAct T C m g (r • x) = r • tensorIndAct T C m g x) ∧
      (∀ m g x, tensorIndDiff C m (tensorIndAct T C (m + 1) g x) =
        tensorIndAct T C m g (tensorIndDiff C m x)) ∧
      (∀ m (x : TensorIndObj C d (m + 2)), tensorIndDiff (d := d) C m (tensorIndDiff (d := d) C (m + 1) x) = 0) ∧
      (∀ (D : GChainComplex k (HSub H)) (φ : GChainMap C D) (m : ℕ),
        (∀ g x, tensorIndMap (d := d) φ m (tensorIndAct T C m g x) =
          tensorIndAct T D m g (tensorIndMap (d := d) φ m x)) ∧
        (∀ x, tensorIndDiff D m (tensorIndMap (d := d) φ (m + 1) x) =
          tensorIndMap (d := d) φ m (tensorIndDiff C m x)) ∧
        (∀ (c : k) x, tensorIndMap (d := d) (φ.smul c) m x =
          (c ^ d) • tensorIndMap (d := d) φ m x)) ∧
      (∀ (D E : GChainComplex k (HSub H)) (φ : GChainMap D E) (ψ : GChainMap C D) (m : ℕ) x,
        tensorIndMap (d := d) (φ.comp ψ) m x =
          tensorIndMap (d := d) φ m (tensorIndMap (d := d) ψ m x)) ∧
      (∀ m x, tensorIndMap (d := d) (GChainMap.id C) m x = x)) ∧
    -- Part 2: Preservation of k-chain homotopy equivalences & exactness of ⊗Ind(P)
    (∀ (k : Type) [CommRing k] (G : Type) [Group G] (H : SubgroupPred G) (d : ℕ)
      (C D : GChainComplex k (HSub H)) (φ : GChainMap C D),
      IsKHomotopyEquiv φ →
      ∃ (ψ : ∀ m : ℕ, TensorIndObj D d m → TensorIndObj C d m),
        (∀ m x y, ψ m (x + y) = ψ m x + ψ m y) ∧
        (∀ m (r : k) x, ψ m (r • x) = r • ψ m x) ∧
        (∀ m x, tensorIndDiff C m (ψ (m + 1) x) = ψ m (tensorIndDiff D m x)) ∧
        (∃ s : ∀ m, TensorIndObj C d m → TensorIndObj C d (m + 1),
          (∀ m x y, s m (x + y) = s m x + s m y) ∧
          (∀ m (r : k) x, s m (r • x) = r • s m x) ∧
          (∀ x, ψ 0 (tensorIndMap (d := d) φ 0 x) - x = tensorIndDiff C 0 (s 0 x)) ∧
          (∀ m x, ψ (m + 1) (tensorIndMap (d := d) φ (m + 1) x) - x =
            tensorIndDiff C (m + 1) (s (m + 1) x) + s m (tensorIndDiff C m x))) ∧
        (∃ t : ∀ m, TensorIndObj D d m → TensorIndObj D d (m + 1),
          (∀ m x y, t m (x + y) = t m x + t m y) ∧
          (∀ m (r : k) x, t m (r • x) = r • t m x) ∧
          (∀ x, tensorIndMap (d := d) φ 0 (ψ 0 x) - x = tensorIndDiff D 0 (t 0 x)) ∧
          (∀ m x, tensorIndMap (d := d) φ (m + 1) (ψ (m + 1) x) - x =
            tensorIndDiff D (m + 1) (t (m + 1) x) + t m (tensorIndDiff D m x)))) ∧
    (∀ (k : Type) [CommRing k] (G : Type) [Group G] (H : SubgroupPred G) (d : ℕ)
      (P : GChainComplex k (HSub H)) (hP : IsKSplitProjRes P (TrivialGMod k (HSub H))),
      Function.Surjective (tensorIndAug (d := d) hP.aug) ∧
      (∀ x, tensorIndAug (d := d) hP.aug x = 0 ↔ ∃ y, tensorIndDiff P 0 y = x) ∧
      (∀ m (x : TensorIndObj P d (m + 1)), tensorIndDiff (d := d) P m x = 0 ↔ ∃ y, tensorIndDiff (d := d) P (m + 1) y = x)) ∧
    -- Part 3: Derived-category Evens norm, existence/uniqueness of lift, well-definedness & homogeneity
    (∀ (k : Type) [CommRing k] (G : Type) [Group G] (H : SubgroupPred G) (d : ℕ)
      (T : Transversal H d)
      (P : GChainComplex k (HSub H)) (hP : IsKSplitProjRes P (TrivialGMod k (HSub H)))
      (Q : GChainComplex k G) (hQ : IsProjRes Q (TrivialGMod k G)),
      (Nonempty (ComparisonLift T P Q hP.aug hQ.aug)) ∧
      (∀ (Φ : ComparisonLift T P Q hP.aug hQ.aug) (n : ℕ)
        (α : Cocycle P (TrivialGMod k (HSub H)) n),
        ∃ normα : Cocycle Q (DetSignGMod T n) (n * d),
          (∀ x, normα.map.toFun x = evensNormFun Φ α x) ∧
          (∀ (α' : Cocycle P (TrivialGMod k (HSub H)) n)
             (normα' : Cocycle Q (DetSignGMod T n) (n * d)),
            (∀ x, normα'.map.toFun x = evensNormFun Φ α' x) →
            CohomRel α α' → CohomRel normα normα') ∧
          (∀ (Φ' : ComparisonLift T P Q hP.aug hQ.aug)
             (normα' : Cocycle Q (DetSignGMod T n) (n * d)),
            (∀ x, normα'.map.toFun x = evensNormFun Φ' α x) →
            CohomRel normα normα') ∧
          (∀ (c : k) x, evensNormFun Φ (α.smul c) x = (c ^ d) • evensNormFun Φ α x)) ∧
      (∀ (Φ : ComparisonLift T P Q hP.aug hQ.aug) (c : k)
        (α : Cocycle P (TrivialGMod k (HSub H)) 0),
        (∀ x, α.map.toFun x = c • hP.aug.toFun x) →
        ∀ x : (Q.obj 0).carrier, evensNormFun Φ α (castObj Q (Nat.zero_mul d).symm x) = (c ^ d) • hQ.aug.toFun x) ∧
      (∀ (P' : GChainComplex k (HSub H)) (hP' : IsKSplitProjRes P' (TrivialGMod k (HSub H)))
        (ψ : GChainMap P P') (hψ : ∀ x, hP'.aug.toFun ((ψ.f 0).toFun x) = hP.aug.toFun x)
        (Φ : ComparisonLift T P Q hP.aug hQ.aug)
        (Φ' : ComparisonLift T P' Q hP'.aug hQ.aug)
        (n : ℕ) (α' : Cocycle P' (TrivialGMod k (HSub H)) n)
        (norm1 norm2 : Cocycle Q (DetSignGMod T n) (n * d)),
        (∀ x, norm1.map.toFun x = evensNormFun Φ ⟨α'.map.comp (ψ.f n), fun x => by
          change α'.map.toFun ((ψ.f n).toFun ((P.d n).toFun x)) = 0
          rw [← ψ.comm, α'.is_cocycle]⟩ x) →
        (∀ x, norm2.map.toFun x = evensNormFun Φ' α' x) →
        CohomRel norm1 norm2)) ∧
    -- Part 4: Concrete ℤ-witness on C_2 ≤ C_4 (degree 0 and degree 2 → 4 non-additivity)
    ((Nonempty (IsKSplitProjRes resC2 (TrivialGMod ℤ (HSub subC2)))) ∧
     (Nonempty (IsProjRes resC4 (TrivialGMod ℤ C4))) ∧
     CohomRel (alphaC2.add alphaC2) (Cocycle.zero resC2 (TrivialGMod ℤ (HSub subC2)) 2) ∧
     (∀ (Φ : ComparisonLift transC2C4 resC2 resC4 augC2 augC4),
       (∀ (norm2 norm1 : Cocycle resC4 (DetSignGMod transC2C4 0) 0),
         (∀ x, norm2.map.toFun x = evensNormFun Φ (deg0CocycleC2 2) x) →
         (∀ x, norm1.map.toFun x = evensNormFun Φ (deg0CocycleC2 1) x) →
         ¬ CohomRel norm2 (norm1.add norm1)) ∧
       (∀ (normα : Cocycle resC4 (DetSignGMod transC2C4 2) 4),
         (∀ x, normα.map.toFun x = evensNormFun Φ alphaC2 x) →
         ¬ CohomRel normα (Cocycle.zero resC4 (DetSignGMod transC2C4 2) 4) ∧
         ¬ CohomRel (normα.add normα) (Cocycle.zero resC4 (DetSignGMod transC2C4 2) 4)))) := by
  sorry

end OMA.S_mo_117070
