import OMAStatements.S_arxiv_2608_30354
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.Field.ZMod
import Mathlib.NumberTheory.Bertrand
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Order.Cover
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sum

/-!
# A four-element tree refuting the induced lower bound in Conjecture 1.9

Li, Patkós and Wang, arXiv:2608.30354.
Credit: @bdilouya

The order is x < y < z and w < z, with w incomparable to x and y.
The three-layer covering idea is inspired by the diamond construction
in Tompkins, arXiv:2607.09497. Here we take independent uniform subsets,
give them random shades, retain uncovered bottom sets and delete certain
near collisions of the same shade. This yields a linear palette even
though the weak middle-layer exponent is two.
-/

/-! ## The four-element tree and the random three-layer family -/

namespace FourPattern
open OMA.S_arxiv_2608_30354
inductive T where
  | x | y | z | w
  deriving DecidableEq
instance : Fintype T := ⟨{.x, .y, .z, .w}, by intro i; cases i <;> simp⟩

def below : T → T → Bool
  | .x, .y | .x, .z | .y, .z | .w, .z => true
  | i, j => decide (i = j)

instance : PartialOrder T where
  le i j := below i j = true
  le_refl := by decide
  le_trans := by decide
  le_antisymm := by decide

variable {n q : ℕ} {F : Finset (Finset (Fin n))} {c : ↥F → Fin q}
abbrev Pt (F : Finset (Finset (Fin n))) := ↥F


variable {m t : ℕ}

abbrev Draw (n t q : ℕ) := (Fin t → Finset (Fin n)) × (Fin t → Fin q)

open scoped Classical in
noncomputable def prob {α : Type} [Fintype α] (P : α → Prop) : ℝ :=
  ∑ a, (if P a then (1 : ℝ) else 0) / Fintype.card α

def bottomOK (A : Fin t → Finset (Fin n)) (shade : Fin t → Fin q) (X : Finset (Fin n)) : Prop :=
  ∀ i j, i ≠ j → X ⊆ A i → (¬ X ⊆ A j) ∧ (shade i = shade j → 1 < (X \ A j).card)

open scoped Classical in
noncomputable def family (m : ℕ) (A : Fin t → Finset (Fin n)) (shade : Fin t → Fin q) :
    Finset (Finset (Fin n)) :=
  (Finset.univ.powerset).filter fun X =>
    (X.card = m ∧ bottomOK A shade X) ∨
    (X.card = m+1 ∧ ∃ i, X ⊆ A i) ∨
    (X.card = m+2 ∧ ∀ i, ¬ X ⊆ A i)

end FourPattern

/-! ## Quadratic bounds on the weak middle-layer palette -/

namespace FourPattern
open OMA.S_arxiv_2608_30354

local instance : DecidableLE T := fun i j => inferInstanceAs (Decidable (below i j = true))

theorem fits : FitsInLayers T 3 := by
  have h : ∀ a b c d : T, a < b → b < c → c < d → False := by
    simp only [lt_iff_le_not_ge]
    decide
  intro f hf
  exact h (f 0) (f 1) (f 2) (f 3)
    (hf (by decide)) (hf (by decide)) (hf (by decide))

theorem notChain : ¬ Nonempty (T ≃o Fin 3) := by
  rintro ⟨e⟩
  have hc := Fintype.card_congr e.toEquiv
  rw [Fintype.card_fin, show Fintype.card T = 4 by decide] at hc
  contradiction

theorem hasseTree : (hasseGraph T).IsTree := by
  let E : Finset (Sym2 T) := {s(T.x, T.y), s(T.y, T.z), s(T.z, T.w)}
  have adj : ∀ i j : T, (hasseGraph T).Adj i j ↔ s(i, j) ∈ E := by
    change ∀ i j : T, (i ⋖ j ∨ j ⋖ i) ↔ s(i, j) ∈ E
    simp only [CovBy, lt_iff_le_not_ge]
    decide
  rw [SimpleGraph.isTree_iff_connected_and_card]
  constructor
  · have xy := ((adj T.x T.y).mpr (by decide)).reachable
    have yz := ((adj T.y T.z).mpr (by decide)).reachable
    have zw := ((adj T.z T.w).mpr (by decide)).reachable
    have r (i : T) : (hasseGraph T).Reachable T.z i := by
      cases i
      · exact yz.symm.trans xy.symm
      · exact yz.symm
      · exact SimpleGraph.Reachable.rfl
      · exact zw
    let _ : Nonempty T := ⟨T.z⟩
    exact ⟨fun i j => (r i).symm.trans (r j)⟩
  · have edges : (hasseGraph T).edgeSet = (E : Set (Sym2 T)) := by
      ext e
      induction e using Sym2.ind with
      | _ i j => exact adj i j
    rw [edges, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    change Fintype.card (↥E) + 1 = Fintype.card T
    rw [Fintype.card_coe]
    decide

variable {n p : ℕ}

/- A pair of power sums determines an unordered pair over odd prime fields. -/
private theorem twoMoments [Fact p.Prime] (odd : (2 : ZMod p) ≠ 0)
    {a b c d : ZMod p} (hs : a + b = c + d) (ht : a^2 + b^2 = c^2 + d^2) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have hb : b = c + d - a := by rw [← hs]; ring
  rw [hb] at ht
  have h : (2 : ZMod p) * ((a - c) * (a - d)) = 0 := by
    calc
      _ = a^2 + (c + d - a)^2 - (c^2 + d^2) := by ring
      _ = 0 := sub_eq_zero.mpr ht
  rcases mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_left odd) with h | h
  · have e := sub_eq_zero.mp h
    exact Or.inl ⟨e, add_left_cancel (e ▸ hs : c + b = c + d)⟩
  · have e := sub_eq_zero.mp h
    exact Or.inr ⟨e, add_left_cancel ((e ▸ hs : d + b = c + d).trans (add_comm c d))⟩

/- Zero is reserved as padding for the deficits of size zero and one. -/
private theorem pad (f : Fin n → ZMod p) (inj : Function.Injective f) (nz : ∀ i, f i ≠ 0)
    (A : Finset (Fin n)) (small : A.card ≤ 2) :
    ∃ a b : ZMod p, (∑ i ∈ A, f i) = a + b ∧ (∑ i ∈ A, f i ^ 2) = a^2 + b^2 ∧
      ∀ i, i ∈ A ↔ f i = a ∨ f i = b := by
  rcases (show A.card = 0 ∨ A.card = 1 ∨ A.card = 2 by omega) with h | h | h
  · have eq := Finset.card_eq_zero.mp h
    refine ⟨0, 0, ?_⟩
    simp [eq, nz]
  · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h
    refine ⟨f i, 0, ?_⟩
    simp [nz, inj.eq_iff]
  · obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp h
    refine ⟨f i, f j, ?_⟩
    simp [hij, inj.eq_iff]

private def moments (f : Fin n → ZMod p) (A : Finset (Fin n)) :=
  ((∑ i ∈ A, f i), (∑ i ∈ A, f i ^ 2))

private theorem recoverSmall [Fact p.Prime] (odd : (2 : ZMod p) ≠ 0)
    (f : Fin n → ZMod p) (inj : Function.Injective f) (nz : ∀ i, f i ≠ 0)
    {A B : Finset (Fin n)} (ha : A.card ≤ 2) (hb : B.card ≤ 2)
    (h : moments f A = moments f B) : A = B := by
  obtain ⟨a,b,sa,ta,ma⟩ := pad f inj nz A ha
  obtain ⟨c,d,sb,tb,mb⟩ := pad f inj nz B hb
  have hs := sa.symm.trans ((congrArg Prod.fst h).trans sb)
  have ht := ta.symm.trans ((congrArg Prod.snd h).trans tb)
  ext i
  rw [ma, mb]
  rcases twoMoments odd hs ht with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · rfl
  · exact or_comm

private theorem recoverBelow [Fact p.Prime] (odd : (2 : ZMod p) ≠ 0)
    (f : Fin n → ZMod p) (inj : Function.Injective f) (nz : ∀ i, f i ≠ 0)
    {A B Z : Pt (middleLayers n 3)} (az : A.val ⊆ Z.val) (bz : B.val ⊆ Z.val)
    (h : moments f A.val = moments f B.val) : A = B := by
  have small (U : Pt (middleLayers n 3)) (sub : U.val ⊆ Z.val) :
      (Z.val \ U.val).card ≤ 2 := by
    obtain ⟨i, hi⟩ := (Finset.mem_filter.mp U.property).2
    obtain ⟨j, hj⟩ := (Finset.mem_filter.mp Z.property).2
    rw [Finset.card_sdiff_of_subset sub, hi, hj]
    omega
  have hd : moments f (Z.val \ A.val) = moments f (Z.val \ B.val) := by
    unfold moments at *
    rw [Finset.sum_sdiff_eq_sub az, Finset.sum_sdiff_eq_sub az,
      Finset.sum_sdiff_eq_sub bz, Finset.sum_sdiff_eq_sub bz]
    rw [(Prod.mk.inj h).1, (Prod.mk.inj h).2]
  have eq := recoverSmall odd f inj nz (small A az) (small B bz) hd
  exact Subtype.ext (by rw [← Finset.sdiff_sdiff_eq_self az, eq, Finset.sdiff_sdiff_eq_self bz])

private theorem upper (hn : 3 ≤ n) :
    ∃ (q : ℕ) (c : Pt (middleLayers n 3) → Fin q),
      IsRainbowColoring T (middleLayers n 3) false c ∧ (q : ℝ) ≤ 4 * (n : ℝ)^2 := by
  obtain ⟨p, hp, np, pn⟩ := Nat.exists_prime_lt_and_le_two_mul n (by omega)
  let _ : Fact p.Prime := ⟨hp⟩
  have odd : (2 : ZMod p) ≠ 0 := by
    intro h
    have t := ZMod.val_natCast_of_lt (show 2 < p by omega)
    rw [Nat.cast_ofNat, h, ZMod.val_zero] at t
    contradiction
  let f : Fin n → ZMod p := fun i => ((i.val + 1 : ℕ) : ZMod p)
  have value (i : Fin n) : (f i).val = i.val + 1 := ZMod.val_natCast_of_lt (by omega)
  have inj : Function.Injective f := by
    intro i j he
    have v := congrArg ZMod.val he
    rw [value, value] at v
    omega
  have nz (i : Fin n) : f i ≠ 0 := by
    intro h
    have t := value i
    rw [h, ZMod.val_zero] at t
    omega
  let e := Fintype.equivFin (ZMod p × ZMod p)
  refine ⟨_, fun A => e (moments f A.val), ?_, ?_⟩
  · intro g mono _ i j h
    have top (u : T) : u ≤ T.z := by cases u <;> decide
    apply g.injective
    exact recoverBelow odd f inj nz (mono (top i)) (mono (top j)) (e.injective h)
  · rw [Fintype.card_prod, ZMod.card]
    have bound : p * p ≤ 4 * n^2 := by
      calc
        _ ≤ (2 * n) * (2 * n) := Nat.mul_le_mul pn pn
        _ = _ := by ring
    exact_mod_cast bound

private def weakAt {F : Finset (Finset (Fin n))} (X Y Z W : Pt F) : T → Pt F
  | .x => X
  | .y => Y
  | .z => Z
  | .w => W

/- A weak copy only asks for the three inclusions, so W may lie inside Y. -/
private theorem weakConflict {q : ℕ} {F : Finset (Finset (Fin n))} {c : Pt F → Fin q}
    (rain : IsRainbowColoring T F false c)
    {X Y Z W : Pt F} (xy : X.val ⊆ Y.val) (yz : Y.val ⊆ Z.val) (wz : W.val ⊆ Z.val)
    (s : X.val.card = W.val.card) (a : X.val.card < Y.val.card)
    (b : Y.val.card < Z.val.card) (ne : X ≠ W) : c X ≠ c W := by
  let f := weakAt X Y Z W
  have inj : Function.Injective f := by
    intro i j h
    have size := congrArg (fun U : Pt F => U.val.card) h
    cases i <;> cases j <;> first | rfl | skip
    all_goals
      simp only [f, weakAt] at size h
      first | omega | exact (ne h).elim | exact (ne h.symm).elim
  have mono : Monotone (fun i => (f i).val) := by
    intro i j h
    change below i j = true at h
    cases i <;> cases j <;>
      first | exact Finset.Subset.refl _ | exact xy | exact yz | exact wz |
        exact Finset.Subset.trans xy yz | contradiction
  have collision := rain ⟨f, inj⟩ mono (by intro h; contradiction)
  intro eq
  exact (by decide : T.x ≠ T.w) (collision (show (c ∘ f) .x = (c ∘ f) .w from eq))

private theorem inLayer {A : Finset (Fin n)} (i : Fin 3)
    (h : A.card = (n - 3) / 2 + i.val + 1) : A ∈ middleLayers n 3 :=
  Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ A), i, h⟩

private theorem lower (hn : 3 ≤ n) (q : ℕ) (c : Pt (middleLayers n 3) → Fin q)
    (rain : IsRainbowColoring T (middleLayers n 3) false c) :
    (1/12 : ℝ) * (n : ℝ)^2 ≤ (q : ℝ) := by
  let t := (n - 3) / 2 + 3
  obtain ⟨S, _, hS⟩ := Finset.exists_subset_card_eq
    (show t ≤ (Finset.univ : Finset (Fin n)).card by simp; unfold t; omega)
  let Z : Pt (middleLayers n 3) := ⟨S, inLayer 2 (by rw [hS]; rfl)⟩
  let D := S.powersetCard 2
  have sub (d : ↥D) : d.val ⊆ S := (Finset.mem_powersetCard.mp d.property).1
  have size (d : ↥D) : (S \ d.val).card = (n - 3) / 2 + 1 := by
    rw [Finset.card_sdiff_of_subset (sub d), hS, (Finset.mem_powersetCard.mp d.property).2]
    unfold t
    omega
  let X (d : ↥D) : Pt (middleLayers n 3) := ⟨S \ d.val, inLayer 0 (size d)⟩
  have xz (d : ↥D) : (X d).val ⊆ Z.val := Finset.sdiff_subset
  have inj : Function.Injective (fun d : ↥D => c (X d)) := by
    intro d e eq
    by_contra de
    have ne : X d ≠ X e := by
      intro he
      have hs : S \ d.val = S \ e.val := congrArg Subtype.val he
      apply de
      exact Subtype.ext (by
        rw [← Finset.sdiff_sdiff_eq_self (sub d), hs, Finset.sdiff_sdiff_eq_self (sub e)])
    have sd : (X d).val.card = (n - 3) / 2 + 1 := size d
    have sz : Z.val.card = (n - 3) / 2 + 3 := hS
    obtain ⟨i, iz, ix⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (show (X d).val.card < Z.val.card by omega)
    have sy : (insert i (X d).val).card = (n - 3) / 2 + 1 + 1 := by
      rw [Finset.card_insert_of_notMem ix, sd]
    let Y : Pt (middleLayers n 3) := ⟨insert i (X d).val, inLayer 1 sy⟩
    have sy' : Y.val.card = (n - 3) / 2 + 1 + 1 := sy
    exact weakConflict rain (X := X d) (Y := Y) (Z := Z) (W := X e)
      (Finset.subset_insert _ _) (Finset.insert_subset iz (xz d)) (xz e)
      (sd.trans (size e).symm) (by omega) (by omega) ne eq
  have hq := Fintype.card_le_of_injective _ inj
  rw [Fintype.card_coe, Fintype.card_fin] at hq
  unfold D at hq
  rw [Finset.card_powersetCard, hS, Nat.choose_two_right] at hq
  have t1 : n ≤ 2 * (t - 1) := by unfold t; omega
  have sq := Nat.mul_le_mul (show n ≤ 2 * t by omega) t1
  rw [show (2*t)*(2*(t-1)) = 4*(t*(t-1)) by ring] at sq
  have pos := Nat.mul_le_mul (show 2 ≤ t by omega) (show 1 ≤ t - 1 by omega)
  have bound : n^2 ≤ 12 * q := by rw [pow_two]; omega
  have realBound : (n : ℝ)^2 ≤ 12 * (q : ℝ) := by exact_mod_cast bound
  linarith

theorem weak : WeakMiddleExponent T 3 2 := by
  refine ⟨1/12, 4, 3, by norm_num, by norm_num, le_rfl, by decide, ?_⟩
  intro n hn
  exact ⟨lower hn, upper hn⟩

end FourPattern

/-! ## A linear palette for every induced copy in the retained family -/

namespace FourPattern
open OMA.S_arxiv_2608_30354

variable {n m t q : ℕ} {A : Fin t → Finset (Fin n)} {shade : Fin t → Fin q}
  {X Y Z W : Finset (Fin n)}

open scoped Classical in
/-- Uncovered lower sets get a separate color. A retained covered lower set has
    a unique covering index, so the choice of witness is immaterial. -/
private noncomputable def lowerColor (A : Fin t → Finset (Fin n))
    (shade : Fin t → Fin q) (X : Finset (Fin n)) : Option (Fin q) :=
  if h : ∃ i, X ⊆ A i then some (shade h.choose) else none

private theorem coveredColor (ok : bottomOK A shade X) {i : Fin t} (hi : X ⊆ A i) :
    lowerColor A shade X = some (shade i) := by
  have h : ∃ j, X ⊆ A j := ⟨i, hi⟩
  have e : h.choose = i := by
    by_contra ne
    exact (ok _ _ ne h.choose_spec).1 hi
  unfold lowerColor
  rw [dif_pos h, e]

/-- If Y lies in a covering set and Z adds one point outside it, an
    incomparable W below Z cannot have the covering set's shade. -/
private theorem lowerSeparated (ok : bottomOK A shade W) {i : Fin t}
    (hi : Y ⊆ A i) (zi : ¬ Z ⊆ A i) (yz : Y ⊆ Z) (wz : W ⊆ Z)
    (wy : ¬ W ⊆ Y) (gap : Z.card = Y.card + 1) :
    lowerColor A shade W ≠ some (shade i) := by
  have wi : ¬ W ⊆ A i := by
    intro h
    have lt : Y.card < (Y ∪ W).card := Finset.card_lt_card
      ⟨Finset.subset_union_left, fun sub => wy (Finset.Subset.trans Finset.subset_union_right sub)⟩
    have e : Y ∪ W = Z :=
      Finset.eq_of_subset_of_card_le (Finset.union_subset yz wz) (by omega)
    apply zi
    rw [← e]
    exact Finset.union_subset hi h
  have sub : W \ A i ⊆ Z \ Y := by
    intro x hx
    obtain ⟨hw, ha⟩ := Finset.mem_sdiff.mp hx
    exact Finset.mem_sdiff.mpr ⟨wz hw, fun hy => ha (hi hy)⟩
  have bound := Finset.card_le_card sub
  rw [Finset.card_sdiff_of_subset yz] at bound
  intro e
  unfold lowerColor at e
  split at e
  · rename_i h
    have ne : h.choose ≠ i := fun eq => wi (eq ▸ h.choose_spec)
    have bad := (ok _ _ ne h.choose_spec).2 (Option.some.inj e)
    omega
  · contradiction

/-- Two different single deletions from Z have distinct sums modulo n. -/
private theorem middleSeparated [NeZero n] (yz : Y ⊆ Z) (wz : W ⊆ Z) (wy : ¬ W ⊆ Y)
    (gy : Z.card = Y.card + 1) (gw : Z.card = W.card + 1) :
    (∑ a ∈ W, ZMod.finEquiv n a) ≠ ∑ a ∈ Y, ZMod.finEquiv n a := by
  intro e
  obtain ⟨i, hi⟩ := Finset.card_eq_one.mp (show (Z \ Y).card = 1 by
    rw [Finset.card_sdiff_of_subset yz]; omega)
  obtain ⟨j, hj⟩ := Finset.card_eq_one.mp (show (Z \ W).card = 1 by
    rw [Finset.card_sdiff_of_subset wz]; omega)
  have sy := Finset.sum_sdiff (f := ZMod.finEquiv n) yz
  have sw := Finset.sum_sdiff (f := ZMod.finEquiv n) wz
  rw [hi, Finset.sum_singleton] at sy
  rw [hj, Finset.sum_singleton, e] at sw
  have ij : i = j := (ZMod.finEquiv n).injective (add_right_cancel (sy.trans sw.symm))
  have eq : W = Y := by
    calc
      W = Z \ (Z \ W) := (Finset.sdiff_sdiff_eq_self wz).symm
      _ = Z \ (Z \ Y) := by rw [hi, hj, ij]
      _ = Y := Finset.sdiff_sdiff_eq_self yz
  exact wy (by rw [eq])

private theorem injectFour {α : Type} {g : T → α}
    (xy : g .x ≠ g .y) (xz : g .x ≠ g .z) (yz : g .y ≠ g .z)
    (wx : g .w ≠ g .x) (wy : g .w ≠ g .y) (wz : g .w ≠ g .z) :
    Function.Injective g := by
  intro i j h
  cases i <;> cases j <;> grind

/-- For every choice of covering sets and shades the retained family admits
    an induced rainbow coloring with q lower shades, n middle sums and two
    additional colors for uncovered lower sets and for top sets. -/
theorem color (m : ℕ) (A : Fin t → Finset (Fin n)) (shade : Fin t → Fin q) (hn : 0 < n) :
    ∃ c : ↥(family m A shade) → Fin (q + n + 2), IsRainbowColoring T (family m A shade) true c := by
  classical
  let _ : NeZero n := ⟨Nat.ne_of_gt hn⟩
  let palette := Option (Fin q) ⊕ Option (ZMod n)
  let number : palette ≃ Fin (q + n + 2) := Fintype.equivFinOfCardEq (by
    unfold palette
    rw [Fintype.card_sum, Fintype.card_option, Fintype.card_option, Fintype.card_fin, ZMod.card]
    omega)
  let paint : Finset (Fin n) → palette := fun U =>
    if U.card = m then .inl (lowerColor A shade U)
    else if U.card = m + 1 then .inr (some (∑ a ∈ U, ZMod.finEquiv n a))
    else .inr none
  refine ⟨fun U => number (paint U.val), ?_⟩
  intro f mono reflect
  have back := reflect rfl
  let X := (f .x).val
  let Y := (f .y).val
  let Z := (f .z).val
  let W := (f .w).val
  have xy : X ⊆ Y := mono (show T.x ≤ T.y by change below .x .y = true; rfl)
  have yz : Y ⊆ Z := mono (show T.y ≤ T.z by change below .y .z = true; rfl)
  have wz : W ⊆ Z := mono (show T.w ≤ T.z by change below .w .z = true; rfl)
  have wy : ¬ W ⊆ Y := fun h => (by decide : below .w .y ≠ true) (back .w .y h)
  have ltxy : X.card < Y.card := Finset.card_lt_card
    ⟨xy, fun h => (by decide : below .y .x ≠ true) (back .y .x h)⟩
  have ltyz : Y.card < Z.card := Finset.card_lt_card
    ⟨yz, fun h => (by decide : below .z .y ≠ true) (back .z .y h)⟩
  have ltwz : W.card < Z.card := Finset.card_lt_card
    ⟨wz, fun h => (by decide : below .z .w ≠ true) (back .z .w h)⟩
  have layers (U : ↥(family m A shade)) :
      (U.val.card = m ∧ bottomOK A shade U.val) ∨
      (U.val.card = m + 1 ∧ ∃ i, U.val ⊆ A i) ∨
      (U.val.card = m + 2 ∧ ∀ i, ¬ U.val ⊆ A i) :=
    (Finset.mem_filter.mp U.property).2
  have lo : m ≤ X.card := by
    change m ≤ (f .x).val.card
    rcases layers (f .x) with h | h | h <;> rw [h.1] <;> omega
  have hi : Z.card ≤ m + 2 := by
    change (f .z).val.card ≤ m + 2
    rcases layers (f .z) with h | h | h <;> rw [h.1] <;> omega
  have cx : X.card = m := by omega
  have cy : Y.card = m + 1 := by omega
  have cz : Z.card = m + 2 := by omega
  have ox : bottomOK A shade X := by
    rcases layers (f .x) with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩
    · exact h
    · exact absurd (cx.symm.trans h) (by omega)
    · exact absurd (cx.symm.trans h) (by omega)
  obtain ⟨i, iy⟩ : ∃ i, Y ⊆ A i := by
    rcases layers (f .y) with ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩
    · exact absurd (cy.symm.trans h) (by omega)
    · exact h
    · exact absurd (cy.symm.trans h) (by omega)
  have iz : ¬ Z ⊆ A i := by
    rcases layers (f .z) with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩
    · exact absurd (cz.symm.trans h) (by omega)
    · exact absurd (cz.symm.trans h) (by omega)
    · exact h i
  have px : paint X = .inl (some (shade i)) := by
    simp only [paint, cx, if_true, coveredColor ox (Finset.Subset.trans xy iy)]
  have py : paint Y = .inr (some (∑ a ∈ Y, ZMod.finEquiv n a)) := by simp [paint, cy]
  have pz : paint Z = .inr none := by simp [paint, cz]
  have others : paint W ≠ paint X ∧ paint W ≠ paint Y ∧ paint W ≠ paint Z := by
    rw [px, py, pz]
    rcases layers (f .w) with ⟨h, ok⟩ | ⟨h, _⟩ | ⟨h, _⟩
    · have cw : W.card = m := h
      have diff := lowerSeparated ok iy iz yz wz wy (by omega)
      change lowerColor A shade W ≠ some (shade i) at diff
      simp [paint, cw]
      exact fun e => diff (Sum.inl.inj e)
    · have cw : W.card = m + 1 := h
      have diff := middleSeparated yz wz wy (by omega) (by omega)
      simp [paint, cw]
      exact ⟨fun e => diff (Option.some.inj (Sum.inr.inj e)), fun e => nomatch Sum.inr.inj e⟩
    · have cw : W.card = m + 2 := h
      omega
  have inj : Function.Injective (fun v => paint (f v).val) :=
    injectFour (show paint X ≠ paint Y by rw [px, py]; simp)
      (show paint X ≠ paint Z by rw [px, pz]; simp)
      (show paint Y ≠ paint Z by rw [py, pz]; exact fun e => nomatch Sum.inr.inj e)
      others.1 others.2.1 others.2.2
  exact number.injective.comp inj

end FourPattern

/-! ## Sizes of the covering events by finite counting -/

namespace FourPattern
open Finset
open scoped Classical

variable {n t q : ℕ}

private noncomputable def meanVal {α : Type} [Fintype α] (f : α → ℝ) : ℝ :=
  (∑ a, f a) / (Fintype.card α : ℝ)

private noncomputable def hitVal (p : Prop) : ℝ := if p then 1 else 0

private theorem prob_meanVal {α : Type} [Fintype α] (p : α → Prop) :
    prob p = meanVal (fun a => hitVal (p a)) := by
  simp only [prob, meanVal, hitVal, div_eq_mul_inv, Finset.sum_mul]

private theorem meanConst {α : Type} [Fintype α] [Nonempty α] (r : ℝ) :
    meanVal (fun _ : α => r) = r := by
  have hp : 0 < (Fintype.card α : ℝ) := by positivity
  simp only [meanVal, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

private theorem meanProd {α β : Type} [Fintype α] [Fintype β] (f : α × β → ℝ) :
    meanVal f = meanVal (fun a : α => meanVal (fun b : β => f (a,b))) := by
  simp only [meanVal, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul,
    div_eq_mul_inv, ← Finset.sum_mul, mul_inv_rev]
  ring

private theorem meanResample {α : Type} [Fintype α] [Nonempty α]
    (i : Fin t) (f : (Fin t → α) → ℝ) :
    meanVal f = meanVal (fun a : Fin t → α =>
      meanVal (fun v : α => f (Function.update a i v))) := by
  let sw : ((Fin t → α) × α) ≃ ((Fin t → α) × α) := {
    toFun := fun z => (Function.update z.1 i z.2, z.1 i)
    invFun := fun z => (Function.update z.1 i z.2, z.1 i)
    left_inv := by intro z; simp
    right_inv := by intro z; simp
  }
  have e := Equiv.sum_comp sw (fun z => f z.1)
  have he : meanVal (fun z : (Fin t → α) × α => f (sw z).1) =
      meanVal (fun z : (Fin t → α) × α => f z.1) := by
    unfold meanVal
    rw [e]
  rw [meanProd, meanProd (fun z : (Fin t → α) × α => f z.1)] at he
  simpa only [sw, Equiv.coe_fn_mk, meanConst] using he.symm

private theorem supersetMean (X : Finset (Fin n)) :
    meanVal (fun S : Finset (Fin n) => hitVal (X ⊆ S)) =
      (1/2 : ℝ)^X.card := by
  have hc : (univ.filter fun S : Finset (Fin n) => X ⊆ S).card =
      2 ^ (n - X.card) := by
    have h : (univ.filter fun S : Finset (Fin n) => X ⊆ S).card =
        (Xᶜ.powerset).card := by
      apply card_bij (fun S _ => Sᶜ)
      · intro S hS
        exact mem_powerset.mpr (compl_le_compl (mem_filter.mp hS).2)
      · intro A _ B _ hab
        exact compl_injective hab
      · intro S hS
        refine ⟨Sᶜ, mem_filter.mpr ⟨mem_univ _, ?_⟩, compl_compl _⟩
        exact subset_compl_comm.mpr (mem_powerset.mp hS)
    simpa only [card_powerset, card_compl, Fintype.card_fin] using h
  have hx : X.card ≤ n := by simpa using X.card_le_univ
  have hh (S : Finset (Fin n)) : hitVal (X ⊆ S) = (if X ⊆ S then 1 else 0) := by
    by_cases h : X ⊆ S <;> simp [h, hitVal]
  simp only [hh]
  rw [meanVal, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, hc,
    Fintype.card_finset, Fintype.card_fin]
  push_cast
  rw [div_pow, one_pow, div_eq_div_iff (by positivity) (by positivity),
    ← pow_add, Nat.sub_add_cancel hx, one_mul]

private theorem meanLeft {α : Type} [Fintype α] [Nonempty α]
    (p : Prop) (f : α → Prop) :
    meanVal (fun x => hitVal (p ∧ f x)) =
      meanVal (fun x => hitVal (f x)) * (hitVal (p)) := by
  by_cases hp : p <;> simp [hp, meanConst, hitVal]

private theorem meanMulLeft {α : Type} [Fintype α] (r : ℝ) (f : α → ℝ) :
    meanVal (fun x => r * f x) = r * meanVal f := by
  simp only [meanVal, ← Finset.mul_sum, mul_div_assoc]

private theorem meanSingle (i : Fin t) (X : Finset (Fin n)) :
    meanVal (fun A : Fin t → Finset (Fin n) => hitVal (X ⊆ A i)) =
      (1/2 : ℝ)^X.card := by
  rw [meanResample i]
  simp only [Function.update_self, supersetMean, meanConst]

private theorem meanPair {i j : Fin t} (h : i ≠ j) (X Y : Finset (Fin n)) :
    meanVal (fun A : Fin t → Finset (Fin n) =>
      hitVal (X ⊆ A i ∧ Y ⊆ A j)) =
      (1/2 : ℝ)^X.card * (1/2 : ℝ)^Y.card := by
  rw [meanResample j]
  simp only [Function.update_self, Function.update_of_ne h, meanLeft, supersetMean,
    meanMulLeft, meanSingle]
  rw [mul_comm]

private theorem meanShade (hq : 0 < q) {i j : Fin t} (h : i ≠ j) :
    meanVal (fun a : Fin t → Fin q => hitVal (a i = a j)) = (1:ℝ) / q := by
  let : NeZero q := ⟨hq.ne'⟩
  have ha (u : Fin q) : meanVal (fun v => hitVal (u = v)) = (1:ℝ)/q := by
    have hh (v : Fin q) : hitVal (u = v) = (if u = v then 1 else 0) := by
      by_cases h : u = v <;> simp [h, hitVal]
    simp [meanVal, hh]
  rw [meanResample j]
  simp only [Function.update_self, Function.update_of_ne h, ha, meanConst]

theorem singleProb (hq : 0 < q) (i : Fin t) (X : Finset (Fin n)) :
    prob (fun d : Draw n t q => X ⊆ d.1 i) = (1/2 : ℝ)^X.card := by
  let : NeZero q := ⟨hq.ne'⟩
  rw [prob_meanVal, meanProd]
  simp only [meanConst, meanSingle]

theorem pairProb (hq : 0 < q) {i j : Fin t} (h : i ≠ j) (X Y : Finset (Fin n)) :
    prob (fun d : Draw n t q => X ⊆ d.1 i ∧ Y ⊆ d.1 j) =
      (1/2 : ℝ)^X.card * (1/2 : ℝ)^Y.card := by
  let : NeZero q := ⟨hq.ne'⟩
  rw [prob_meanVal, meanProd]
  simp only [meanConst, meanPair h]

theorem shadeProb (hq : 0 < q) {i j : Fin t} (h : i ≠ j) (X Y : Finset (Fin n)) :
    prob (fun d : Draw n t q => X ⊆ d.1 i ∧ Y ⊆ d.1 j ∧ d.2 i = d.2 j) =
      (1/2 : ℝ)^X.card * (1/2 : ℝ)^Y.card / q := by
  let : NeZero q := ⟨hq.ne'⟩
  rw [prob_meanVal, meanProd]
  simp only [← and_assoc, meanLeft, meanShade hq h, meanMulLeft, meanPair h]
  ring

end FourPattern

/-! ## Elementary finite probability bounds -/

namespace FourPattern
open Finset
open scoped Classical
noncomputable section

variable {α β : Type} [Fintype α]

def ind (P : Prop) : ℝ := if P then 1 else 0

theorem ind_nonneg (P : Prop) : 0 ≤ ind P := by unfold ind; split <;> norm_num

theorem prob_mul_card (P : α → Prop) :
    prob P * Fintype.card α = ∑ a, ind (P a) := by
  by_cases e : Nonempty α
  · have := e
    have pos : (Fintype.card α : ℝ) ≠ 0 := by positivity
    unfold prob ind
    rw [sum_mul]
    simp_rw [div_mul_cancel₀ _ pos]
  · let : IsEmpty α := not_nonempty_iff.mp e
    simp [prob]

theorem prob_mono' {P Q : α → Prop} (h : ∀ a, P a → Q a) :
    prob P ≤ prob Q := by
  unfold prob
  apply sum_le_sum
  intro a _
  apply div_le_div_of_nonneg_right _ (by positivity)
  split_ifs with hp hq
  · exact le_rfl
  · exact (hq (h a hp)).elim
  · norm_num
  · exact le_rfl

theorem prob_zero {P : α → Prop} (h : ∀ a, ¬ P a) : prob P = 0 := by
  simp [prob,h]

theorem prob_not' [Nonempty α] (P : α → Prop) :
    prob (fun a => ¬P a) = 1 - prob P := by
  have pos : 0 < (Fintype.card α : ℝ) := by positivity
  apply (mul_right_cancel₀ pos.ne')
  rw [sub_mul, one_mul, prob_mul_card, prob_mul_card, eq_sub_iff_add_eq, ← sum_add_distrib]
  calc
    _ = ∑ _a : α, (1 : ℝ) := by
      apply sum_congr rfl
      intro a _
      by_cases h : P a <;> simp [ind,h]
    _ = _ := by simp

theorem prob_or_le' [Nonempty α] (P Q : α → Prop) :
    prob (fun a => P a ∨ Q a) ≤ prob P + prob Q := by
  have pos : 0 < (Fintype.card α : ℝ) := by positivity
  apply le_of_mul_le_mul_right _ pos
  rw [add_mul, prob_mul_card, prob_mul_card, prob_mul_card, ← sum_add_distrib]
  apply sum_le_sum
  intro a _
  by_cases p : P a <;> by_cases q : Q a <;> norm_num [ind,p,q]

lemma prob_fiber (s : Finset β) (P : β → α → Prop) :
    (∑ i ∈ s, prob (P i)) * Fintype.card α =
      ∑ a, ∑ i ∈ s, ind (P i a) := by
  rw [sum_mul, sum_comm (s := univ) (t := s)]
  simp_rw [prob_mul_card]

theorem prob_any_le' [Nonempty α] (s : Finset β) (P : β → α → Prop) :
    prob (fun a => ∃ i ∈ s, P i a) ≤ ∑ i ∈ s, prob (P i) := by
  have pos : 0 < (Fintype.card α : ℝ) := by positivity
  apply le_of_mul_le_mul_right _ pos
  rw [prob_mul_card, prob_fiber]
  apply sum_le_sum
  intro a _
  by_cases e : ∃ i ∈ s, P i a
  · obtain ⟨i, hi, yes⟩ := e
    have l := single_le_sum (f := fun i => ind (P i a)) (fun i _ => ind_nonneg _) hi
    simpa [ind,yes,show ∃ i ∈ s, P i a from ⟨i,hi,yes⟩] using l
  · rw [ind, if_neg e]
    exact sum_nonneg fun _ _ => ind_nonneg _

theorem prob_exists_le' [Nonempty α] [Fintype β] (P : β → α → Prop) :
    prob (fun a => ∃ i, P i a) ≤ ∑ i, prob (P i) := by
  simpa using prob_any_le' univ P

theorem prob_bonferroni [Nonempty α] [Fintype β] (P : β → α → Prop) :
    (∑ i, prob (P i)) - (∑ i, ∑ j, prob (fun a => i ≠ j ∧ P i a ∧ P j a)) ≤
      prob (fun a => ∃ i, P i a) := by
  let Q (i : β) (a : α) := ∃ j, i ≠ j ∧ P i a ∧ P j a
  have bound : (∑ i, prob (Q i)) ≤ ∑ i, ∑ j, prob (fun a => i ≠ j ∧ P i a ∧ P j a) :=
    sum_le_sum fun i _ => prob_exists_le' (fun j a => i ≠ j ∧ P i a ∧ P j a)
  apply le_trans (sub_le_sub_left bound _)
  rw [sub_le_iff_le_add]
  have pos : 0 < (Fintype.card α : ℝ) := by positivity
  apply le_of_mul_le_mul_right _ pos
  rw [add_mul, prob_fiber, prob_mul_card, prob_fiber, ← sum_add_distrib]
  apply sum_le_sum
  intro a _
  by_cases e : ∃ i, P i a
  · obtain ⟨j,hj⟩ := e
    have aux (i : β) : ind (P i a) ≤ (if i = j then 1 else 0 : ℝ) + ind (Q i a) := by
      by_cases h : P i a
      · by_cases d : i = j
        · simp [ind,d,hj]
          split <;> norm_num
        · have f : Q i a := ⟨j,d,h,hj⟩
          simp [ind,h,d,f]
      · rw [ind,if_neg h]
        exact add_nonneg (by split <;> simp) (ind_nonneg _)
    have h := sum_le_sum (s := univ) (fun i _ => aux i)
    rw [sum_add_distrib] at h
    rw [show ind (∃ i, P i a) = 1 by simp [ind,show ∃ i, P i a from ⟨j,hj⟩]]
    simpa using h
  · have h (i : β) : ¬ P i a := fun hi => e ⟨i,hi⟩
    have z : (∑ i, ind (P i a)) = 0 := by simp [ind,h]
    rw [z]
    exact add_nonneg (ind_nonneg _) (sum_nonneg fun _ _ => ind_nonneg _)

end
end FourPattern

/-! ## Sufficient conditions for retaining each layer -/

namespace FourPattern
open Finset
open scoped Classical
noncomputable section
variable {n t q : ℕ}

lemma draw_ne (n t : ℕ) (hq : 0 < q) : Nonempty (Draw n t q) :=
  ⟨(fun _ => ∅, fun _ => ⟨0,hq⟩)⟩

lemma erase_of_almost {X Y : Finset (Fin n)} (bad : ¬ X ⊆ Y)
    (small : ¬ 1 < (X \ Y).card) : ∃ a ∈ X, X.erase a ⊆ Y := by
  obtain ⟨a,ha,na⟩ := Finset.not_subset.mp bad
  refine ⟨a,ha,?_⟩
  intro b hb
  obtain ⟨ne,mem⟩ := mem_erase.mp hb
  by_contra h
  exact ne (card_le_one.mp (le_of_not_gt small) b (mem_sdiff.mpr ⟨mem,h⟩) a (mem_sdiff.mpr ⟨ha,na⟩))

def badPair (X : Finset (Fin n)) (i j : Fin t) (d : Draw n t q) : Prop :=
  i ≠ j ∧ X ⊆ d.1 i ∧ (X ⊆ d.1 j ∨ (d.2 i = d.2 j ∧ ¬1 < (X \ d.1 j).card))

lemma badPairBound (hq : 0 < q)
    (pair : ∀ {i j : Fin t}, i ≠ j → ∀ X Y : Finset (Fin n),
      prob (fun d : Draw n t q => X ⊆ d.1 i ∧ Y ⊆ d.1 j) = (1/2:ℝ)^X.card * (1/2:ℝ)^Y.card)
    (shade : ∀ {i j : Fin t}, i ≠ j → ∀ X Y : Finset (Fin n),
      prob (fun d : Draw n t q => X ⊆ d.1 i ∧ Y ⊆ d.1 j ∧ d.2 i = d.2 j) =
      (1/2:ℝ)^X.card * (1/2:ℝ)^Y.card / q)
    (X : Finset (Fin n)) (i j : Fin t) :
    prob (badPair (q := q) X i j) ≤
      (1/2:ℝ)^X.card * (1/2:ℝ)^X.card +
        X.card * ((1/2:ℝ)^X.card * (1/2:ℝ)^(X.card-1) / q) := by
  have : Nonempty (Draw n t q) := draw_ne n t hq
  by_cases h : i = j
  · rw [prob_zero (fun _ hh => hh.1 h)]
    positivity
  let P (d : Draw n t q) := X ⊆ d.1 i ∧ X ⊆ d.1 j
  let Q (a : Fin n) (d : Draw n t q) :=
    X ⊆ d.1 i ∧ X.erase a ⊆ d.1 j ∧ d.2 i = d.2 j
  have rel (d : Draw n t q) (b : badPair X i j d) : P d ∨ ∃ a ∈ X, Q a d := by
    by_cases yes : X ⊆ d.1 j
    · exact Or.inl ⟨b.2.1,yes⟩
    have both := b.2.2.resolve_left yes
    obtain ⟨a,ha,save⟩ := erase_of_almost yes both.2
    exact Or.inr ⟨a,ha,b.2.1,save,both.1⟩
  refine (prob_mono' rel).trans ((prob_or_le' P _).trans (add_le_add ?_ ((prob_any_le' X Q).trans ?_)))
  · exact (pair h X X).le
  · calc
      _ = ∑ _a ∈ X, (1/2:ℝ)^X.card * (1/2:ℝ)^(X.card-1) / q := by
        apply sum_congr rfl
        intro a ha
        exact (shade h X (X.erase a)).trans (by rw [card_erase_of_mem ha])
      _ ≤ _ := by rw [sum_const, nsmul_eq_mul]

lemma badBottomBound (hq : 0 < q)
    (pair : ∀ {i j : Fin t}, i ≠ j → ∀ X Y : Finset (Fin n),
      prob (fun d : Draw n t q => X ⊆ d.1 i ∧ Y ⊆ d.1 j) = (1/2:ℝ)^X.card * (1/2:ℝ)^Y.card)
    (shade : ∀ {i j : Fin t}, i ≠ j → ∀ X Y : Finset (Fin n),
      prob (fun d : Draw n t q => X ⊆ d.1 i ∧ Y ⊆ d.1 j ∧ d.2 i = d.2 j) =
      (1/2:ℝ)^X.card * (1/2:ℝ)^Y.card / q)
    (X : Finset (Fin n)) :
    prob (fun d : Draw n t q => ¬ bottomOK d.1 d.2 X) ≤
      t * (t * ((1/2:ℝ)^X.card * (1/2:ℝ)^X.card +
        X.card * ((1/2:ℝ)^X.card * (1/2:ℝ)^(X.card-1) / q))) := by
  have : Nonempty (Draw n t q) := draw_ne n t hq
  have rel (d : Draw n t q) (b : ¬ bottomOK d.1 d.2 X) : ∃ i j, badPair X i j d := by
    by_contra hh
    refine b (fun i j ne hit => ⟨fun both => hh ⟨i,j,ne,hit,Or.inl both⟩, fun eq => ?_⟩)
    by_contra small
    exact hh ⟨i,j,ne,hit,Or.inr ⟨eq,small⟩⟩
  refine (prob_mono' rel).trans ((prob_exists_le' (fun i d => ∃ j, badPair X i j d)).trans ?_)
  have hh := fun i => (prob_exists_le' (fun j => badPair (q := q) X i j)).trans
    (sum_le_sum fun j _ => badPairBound hq pair shade X i j)
  simpa only [sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin] using
    (sum_le_sum (s := univ) fun i _ => hh i)

lemma coverBounds (hq : 0 < q)
    (one : ∀ i : Fin t, ∀ X : Finset (Fin n),
      prob (fun d : Draw n t q => X ⊆ d.1 i) = (1/2:ℝ)^X.card)
    (pair : ∀ {i j : Fin t}, i ≠ j → ∀ X Y : Finset (Fin n),
      prob (fun d : Draw n t q => X ⊆ d.1 i ∧ Y ⊆ d.1 j) = (1/2:ℝ)^X.card * (1/2:ℝ)^Y.card)
    (X : Finset (Fin n)) :
    let p := (t:ℝ) * (1/2:ℝ)^X.card
    let z := prob (fun d : Draw n t q => ∃ i, X ⊆ d.1 i)
    p - p^2 ≤ z ∧ z ≤ p := by
  have : Nonempty (Draw n t q) := draw_ne n t hq
  let P (i : Fin t) (d : Draw n t q) := X ⊆ d.1 i
  have tot : (∑ i, prob (P i)) = (t:ℝ) * (1/2:ℝ)^X.card := by
    simp [P,one]
  have bound (i j : Fin t) :
      prob (fun d => i ≠ j ∧ P i d ∧ P j d) ≤ (1/2:ℝ)^X.card * (1/2:ℝ)^X.card := by
    by_cases ne : i ≠ j
    · exact (prob_mono' (fun _ h => h.2)).trans (pair ne X X).le
    · rw [prob_zero (fun _ h => ne h.1)]
      positivity
  constructor
  · apply le_trans _ (prob_bonferroni P)
    rw [tot]
    apply sub_le_sub_left
    apply le_trans (sum_le_sum fun i _ => sum_le_sum fun j _ => bound i j)
    simp only [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]
    exact le_of_eq (by ring)
  · exact (prob_exists_le' P).trans tot.le

end
end FourPattern

/-! ## Applying the bounds to independent uniform subsets and their shades -/

namespace FourPattern
open Finset
open scoped Classical
noncomputable section
variable {n : ℕ}

/-- There are 2^s random subsets of [n]. A set of size s+4
has an expected 1/16 covers. -/
lemma rate (s k : ℕ) :
    (((2^s : ℕ) : ℝ) * (1/2:ℝ)^(s+k)) = (1/2:ℝ)^k := by
  push_cast
  rw [pow_add, ← mul_assoc, ← mul_pow]
  norm_num

abbrev samples (n s : ℕ) := Draw n (2^s) (2*(s+4))

def picked (s : ℕ) (d : samples n s) : Finset (Finset (Fin n)) :=
  family (s+4) d.1 d.2

theorem keepBottom (s : ℕ) (X : Finset (Fin n)) (size : X.card = s+4) :
    (127/128:ℝ) ≤ prob (fun d : samples n s => X ∈ picked s d) := by
  have hp : 0 < 2*(s+4) := by omega
  have : Nonempty (samples n s) := draw_ne n (2^s) hp
  have b := badBottomBound (t := 2^s) hp (pairProb hp) (shadeProb hp) X
  have cost : prob (fun d : samples n s => ¬bottomOK d.1 d.2 X) ≤ 1/128 := by
    apply b.trans
    rw [size, show s+4-1 = s+3 by omega]
    have e := rate s 4
    have f := rate s 3
    have g : (0:ℝ) < ↑(s+4 : ℕ) := by positivity
    rw [Nat.cast_mul, Nat.cast_ofNat]
    calc
      _ = (((2^s:ℕ):ℝ) * (1/2:ℝ)^(s+4))^2 +
          (((2^s:ℕ):ℝ) * (1/2:ℝ)^(s+4)) * (((2^s:ℕ):ℝ) * (1/2:ℝ)^(s+3)) / 2 := by
          field_simp
      _ ≤ _ := by rw [e,f]; norm_num
  rw [prob_not'] at cost
  have lower : (127/128:ℝ) ≤ prob (fun d : samples n s => bottomOK d.1 d.2 X) := by
    linarith
  apply lower.trans
  apply prob_mono'
  intro d hd
  exact mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),Or.inl ⟨size,hd⟩⟩

theorem keepMiddle (s : ℕ) (X : Finset (Fin n)) (size : X.card = s+4+1) :
    (31/1024:ℝ) ≤ prob (fun d : samples n s => X ∈ picked s d) := by
  have hp : 0 < 2*(s+4) := by omega
  have b := (coverBounds (t := 2^s) hp (singleProb hp) (pairProb hp) X).1
  refine le_trans ?_ (b.trans (prob_mono' ?_))
  · rw [size, show s+4+1 = s+5 by omega, rate]
    norm_num
  · intro d hd
    exact mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),Or.inr (Or.inl ⟨size,hd⟩)⟩

theorem keepTop (s : ℕ) (X : Finset (Fin n)) (size : X.card = s+4+2) :
    (63/64:ℝ) ≤ prob (fun d : samples n s => X ∈ picked s d) := by
  have hp : 0 < 2*(s+4) := by omega
  have : Nonempty (samples n s) := draw_ne n (2^s) hp
  have b := (coverBounds (t := 2^s) hp (singleProb hp) (pairProb hp) X).2
  have lower : (63/64:ℝ) ≤ prob (fun d : samples n s => ¬ ∃ i, X ⊆ d.1 i) := by
    rw [prob_not']
    rw [size, show s+4+2 = s+6 by omega, rate] at b
    linarith
  apply lower.trans
  apply prob_mono'
  intro d hd
  exact mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),
    Or.inr (Or.inr ⟨size,fun i hi => hd ⟨i,hi⟩⟩)⟩

end
end FourPattern

/-! ## Existence by averaging over the finite sample space -/

namespace FourPattern
open Finset

/-- The sum of the inclusion probabilities over a test family is a lower
    bound on the size attained by some draw. -/
private theorem attainMass {α β : Type} [Fintype α] [Nonempty α]
    (F : α → Finset β) (U : Finset β) :
    ∃ d, (∑ X ∈ U, prob (fun d => X ∈ F d)) ≤ ((F d).card : ℝ) := by
  classical
  let P (X : β) (d : α) := X ∈ F d
  have bound (d : α) : (∑ X ∈ U, ind (P X d)) ≤ ((F d).card : ℝ) := by
    calc
      _ = ((U.filter (fun X => P X d)).card : ℝ) := by
        simp [ind]
        congr 1
        ext
        simp
      _ ≤ _ := by
        exact_mod_cast card_le_card (show U.filter (fun X => P X d) ⊆ F d from
          fun _ h => (mem_filter.mp h).2)
  by_contra! h
  have strict : (∑ d, ∑ X ∈ U, ind (P X d)) < ∑ _d : α, (∑ X ∈ U, prob (P X)) :=
    sum_lt_sum_of_nonempty univ_nonempty fun d _ => lt_of_le_of_lt (bound d) (h d)
  rw [← prob_fiber U P, sum_const, card_univ, nsmul_eq_mul, mul_comm] at strict
  exact lt_irrefl _ strict

/-- Add the three contributions from disjoint cardinality layers and average
    over the finite space of draws. -/
theorem largeFamily {n : ℕ} {α : Type} [Fintype α] [Nonempty α]
    (F : α → Finset (Finset (Fin n))) (m : ℕ)
    (h0 : ∀ X : Finset (Fin n), X.card = m → (127/128:ℝ) ≤ prob (fun d => X ∈ F d))
    (h1 : ∀ X : Finset (Fin n), X.card = m+1 → (31/1024:ℝ) ≤ prob (fun d => X ∈ F d))
    (h2 : ∀ X : Finset (Fin n), X.card = m+2 → (63/64:ℝ) ≤ prob (fun d => X ∈ F d)) :
    ∃ d, (n.choose m : ℝ) * (127/128) + (n.choose (m+1) : ℝ) * (31/1024) +
      (n.choose (m+2) : ℝ) * (63/64) ≤ ((F d).card : ℝ) := by
  let layer (r : ℕ) := powersetCard r (univ : Finset (Fin n))
  have lower (r : ℕ) (p : ℝ)
      (hp : ∀ X : Finset (Fin n), X.card = r → p ≤ prob (fun d => X ∈ F d)) :
      (n.choose r : ℝ) * p ≤ ∑ X ∈ layer r, prob (fun d => X ∈ F d) := by
    calc
      _ = ∑ _X ∈ layer r, p := by simp [layer, card_powersetCard]
      _ ≤ _ := sum_le_sum fun X hX => hp X (mem_powersetCard.mp hX).2
  have apart {r s : ℕ} (ne : r ≠ s) : Disjoint (layer r) (layer s) := by
    refine disjoint_left.mpr ?_
    intro X hr hs
    exact ne ((mem_powersetCard.mp hr).2.symm.trans (mem_powersetCard.mp hs).2)
  have d01 : Disjoint (layer m) (layer (m+1)) := apart (by omega)
  have d012 : Disjoint (layer m ∪ layer (m+1)) (layer (m+2)) :=
    disjoint_union_left.mpr ⟨apart (by omega), apart (by omega)⟩
  obtain ⟨d, hd⟩ := attainMass F (layer m ∪ layer (m+1) ∪ layer (m+2))
  rw [sum_union d012, sum_union d01] at hd
  exact ⟨d, (add_le_add (add_le_add (lower _ _ h0) (lower _ _ h1)) (lower _ _ h2)).trans hd⟩

end FourPattern

/-! ## The adjacent layer sizes -/

namespace FourPattern

/-- The two outer layers each have (m+1)/(m+2) times as many sets
as the middle one. The combined surplus after clearing this denominator
is (6m - 2012)/1024 times the central binomial coefficient. -/
theorem sizeEstimate (m : ℕ) (hm : 512 ≤ m) :
    let n := 2 * (m + 1)
    (2 + 1/1024 : ℝ) * (n.choose (n/2) : ℝ) ≤
      (n.choose m : ℝ) * (127/128) + (n.choose (m+1) : ℝ) * (31/1024) +
      (n.choose (m+2) : ℝ) * (63/64) := by
  intro n
  have half : n / 2 = m + 1 := by unfold n; omega
  have sym : n.choose (m+2) = n.choose m :=
    Nat.choose_symm_of_eq_add (by unfold n; omega)
  have ratio := Nat.choose_succ_right_eq n m
  rw [show n - m = m + 2 by unfold n; omega] at ratio
  have eq : (n.choose (m+1) : ℝ) * ((m : ℝ) + 1) =
      (n.choose m : ℝ) * ((m : ℝ) + 2) := by exact_mod_cast ratio
  have pos : 0 ≤ (n.choose (m+1) : ℝ) := by positivity
  have large : (512 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  rw [half, sym]
  apply le_of_mul_le_mul_right _ (show 0 < (m : ℝ) + 2 by positivity)
  linarith only [eq, pos, mul_le_mul_of_nonneg_left large pos]

end FourPattern

/-! ## Counterexamples for unbounded n -/

namespace FourPattern
open OMA.S_arxiv_2608_30354

/-- For every sufficiently large even ground set a family above two
    central layers has an induced rainbow coloring with twice n colors. -/
theorem construction (s : ℕ) (hs : 508 ≤ s) :
    let n := 2 * (s+4+1)
    ∃ F : Finset (Finset (Fin n)),
      (2 + 1/1024 : ℝ) * (n.choose (n/2) : ℝ) ≤ (F.card : ℝ) ∧
      ∃ c : ↥F → Fin (2*n), IsRainbowColoring T F true c := by
  intro n
  have : Nonempty (samples n s) := draw_ne n (2^s) (by omega)
  obtain ⟨d,hd⟩ := largeFamily (picked (n := n) s) (s+4)
    (keepBottom s) (keepMiddle s) (keepTop s)
  refine ⟨picked s d, (sizeEstimate (s+4) (by omega)).trans hd, ?_⟩
  have col := color (s+4) d.1 d.2 (by dsimp [n]; omega)
  rw [show 2*(s+4)+n+2 = 2*n by dsimp [n]; omega] at col
  exact col

end FourPattern

open OMA.S_arxiv_2608_30354
open FourPattern

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2608_30354.main) := by
  intro h
  obtain ⟨δ,N,hδ,_,bound⟩ :=
    h T 3 2 hasseTree fits notChain weak (1/1024) (by norm_num)
  obtain ⟨l,hl⟩ := exists_nat_gt (2 / δ)
  let s := l+N+508
  let n := 2*(s+4+1)
  have hn : N ≤ n := by unfold n s; omega
  have pos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have big : (2 : ℝ) < (n : ℝ) * δ := by
    apply (div_lt_iff₀ hδ).mp
    exact hl.trans_le (by exact_mod_cast (show l ≤ n by omega))
  obtain ⟨F,hF,c,hc⟩ := construction s (by omega)
  have forced := bound n hn F (by rw [show ((↑(3:ℕ):ℝ) - 1) = 2 by norm_num]; exact hF) (2*n) c hc
  push_cast at forced
  nlinarith only [forced, mul_lt_mul_of_pos_right big pos]
