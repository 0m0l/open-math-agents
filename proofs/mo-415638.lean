import OMAStatements.S_mo_415638
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace OMA.Mo415638Proof

open scoped BigOperators
open OMA.S_mo_415638

private def IsNormalized {G R : Type*} [One G] [Zero R] {m : ℕ} (f : Cochain G R m) : Prop :=
  ∀ (g : Fin m → G) (i : Fin m), g i = 1 → f g = 0

/-! ## Section 1: Basic cochain, cup-product, and bar-chain properties -/

private lemma coboundary_zero {G R : Type*} [Mul G] [CommRing R] (m : ℕ) :
    coboundary m (0 : Cochain G R m) = 0 := by
  funext g
  simp [coboundary]

private lemma coboundary_neg {G R : Type*} [Mul G] [CommRing R] (m : ℕ)
    (f : Cochain G R m) :
    coboundary m (fun g => -f g) = fun g => -coboundary m f g := by
  funext g
  simp only [coboundary, mul_neg, Finset.sum_neg_distrib]
  ring

private lemma coboundary_add {G R : Type*} [Mul G] [CommRing R] (m : ℕ)
    (f₁ f₂ : Cochain G R m) :
    coboundary m (fun g => f₁ g + f₂ g) =
      fun g => coboundary m f₁ g + coboundary m f₂ g := by
  funext g
  simp only [coboundary, mul_add, Finset.sum_add_distrib]
  ring

private lemma cohomRel_equivalence (G R : Type*) [Group G] [CommRing R] (m : ℕ) :
    Equivalence (CohomRel G R m) := by
  refine ⟨?_, ?_, ?_⟩
  · intro f
    cases m with
    | zero => exact funext fun g => sub_self (f.1 g)
    | succ d =>
      refine ⟨0, ?_⟩
      rw [coboundary_zero]; funext g; exact (sub_self (f.1 g)).symm
  · intro f₁ f₂ h
    cases m with
    | zero =>
      exact funext fun g => sub_eq_zero.mpr (sub_eq_zero.mp (congrFun h g)).symm
    | succ d =>
      rcases h with ⟨u, hu⟩
      refine ⟨fun g => -u g, ?_⟩
      rw [coboundary_neg, hu]; funext g; ring
  · intro f₁ f₂ f₃ h₁₂ h₂₃
    cases m with
    | zero =>
      exact funext fun g => by
        have h1 : f₁.1 g - f₂.1 g = 0 := congrFun h₁₂ g
        have h2 : f₂.1 g - f₃.1 g = 0 := congrFun h₂₃ g
        rw [sub_eq_zero.mp h1]; exact h2
    | succ d =>
      rcases h₁₂ with ⟨u₁, hu₁⟩
      rcases h₂₃ with ⟨u₂, hu₂⟩
      refine ⟨fun g => u₁ g + u₂ g, ?_⟩
      rw [coboundary_add, hu₁, hu₂]; funext g; ring

private lemma cohomMk_eq_iff {G R : Type*} [Group G] [CommRing R] {m : ℕ}
    (f₁ f₂ : Cocycle G R m) :
    cohomMk f₁ = cohomMk f₂ ↔ CohomRel G R m f₁ f₂ := by
  constructor
  · intro h
    exact (cohomRel_equivalence G R m).eqvGen_iff.mp (Quot.eq.mp h)
  · exact Quot.sound

private lemma cochainPull_coboundary {H G R : Type*} [Group H] [Group G] [CommRing R]
    (φ : H →* G) (m : ℕ) (f : Cochain G R m) :
    coboundary m (cochainPull φ f) = cochainPull φ (coboundary m f) := by
  funext h
  simp only [coboundary, cochainPull]
  congr 2
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 2
  funext j
  simp only [faceTuple]
  split_ifs with h1 h2
  · rfl
  · exact map_mul φ _ _
  · rfl

private lemma isNormalized_cup {G R : Type*} [One G] [CommRing R] {a b : ℕ}
    {f : Cochain G R a} {h : Cochain G R b}
    (hf : IsNormalized f) (hh : IsNormalized h) :
    IsNormalized (cochainCup f h) := by
  intro g i hi
  simp only [cochainCup]
  by_cases hlt : i.val < a
  · have h0 : f (fun k => g (Fin.castAdd b k)) = 0 :=
      hf _ ⟨i.val, hlt⟩ (by simpa using hi)
    rw [h0, zero_mul]
  · have hge : a ≤ i.val := Nat.le_of_not_lt hlt
    have hsub : i.val - a < b := by omega
    have h0 : h (fun k => g (Fin.natAdd a k)) = 0 :=
      hh _ ⟨i.val - a, hsub⟩ (by
        have heq : Fin.natAdd a (⟨i.val - a, hsub⟩ : Fin b) = i := by
          ext; simp [Nat.add_sub_of_le hge]
        rw [heq]; exact hi)
    rw [h0, mul_zero]

private lemma coboundary_cup {G R : Type*} [Mul G] [CommRing R] {a b : ℕ}
    (f : Cochain G R a) (h : Cochain G R b) :
    coboundary (a + b) (cochainCup f h) = fun g =>
      cochainCup (coboundary a f) h (fun k => g ⟨k.val, by omega⟩) +
        (-1 : R) ^ a * cochainCup f (coboundary b h) (fun k => g ⟨k.val, by omega⟩) := by
  funext g
  simp only [coboundary, cochainCup]
  let gL : Fin (a + 1) → G := fun i => g ⟨i.val, by omega⟩
  let gR : Fin (b + 1) → G := fun j => g ⟨a + j.val, by omega⟩
  let gL0 : Fin a → G := fun i => g ⟨i.val, by omega⟩
  let gR1 : Fin b → G := fun j => g ⟨a + 1 + j.val, by omega⟩
  have hcast_succ : (fun i : Fin a => g (Fin.castAdd b i).succ) = fun i => gL i.succ := by
    funext i; rfl
  have hnat_succ : (fun j : Fin b => g (Fin.natAdd a j).succ) = gR1 := by
    funext j; refine congrArg g (Fin.ext ?_); simp; omega
  have hcast_cs : (fun i : Fin a => g (Fin.castAdd b i).castSucc) = gL0 := by
    funext i; rfl
  have hnat_cs : (fun j : Fin b => g (Fin.natAdd a j).castSucc) = fun j => gR j.castSucc := by
    funext j; rfl
  have hsum_split :
      (∑ k : Fin (a + b), (-1 : R) ^ (k.val + 1) *
        (f (fun i => faceTuple k g (Fin.castAdd b i)) *
          h (fun j => faceTuple k g (Fin.natAdd a j)))) =
      (∑ i : Fin a, (-1 : R) ^ (i.val + 1) * (f (faceTuple i gL) * h gR1)) +
      (∑ j : Fin b, (-1 : R) ^ (a + j.val + 1) * (f gL0 * h (faceTuple j gR))) := by
    rw [Fin.sum_univ_add]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      congr 1; congr 1
      · refine congrArg f (funext fun u => ?_)
        simp only [faceTuple, Fin.lt_def, Fin.ext_iff, Fin.val_castAdd, gL]
        split_ifs <;> rfl
      · refine congrArg h (funext fun v => ?_)
        have h1 : ¬ (Fin.natAdd a v < Fin.castAdd b i) := by
          simp only [Fin.lt_def, Fin.val_natAdd, Fin.val_castAdd]; omega
        have h2 : Fin.natAdd a v ≠ Fin.castAdd b i := by
          intro heq; have := congrArg Fin.val heq; simp at this; omega
        simp only [faceTuple, if_neg h1, if_neg h2, gR1]
        refine congrArg g (Fin.ext ?_); simp; omega
    · refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Fin.val_natAdd]
      congr 1; congr 1
      · refine congrArg f (funext fun u => ?_)
        have h1 : Fin.castAdd b u < Fin.natAdd a j := by
          simp only [Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd]; omega
        simp only [faceTuple, if_pos h1, gL0]; rfl
      · refine congrArg h (funext fun v => ?_)
        simp only [faceTuple, Fin.lt_def, Fin.ext_iff, Fin.val_natAdd, gR]
        by_cases hlt : v.val < j.val
        · have ha : a + v.val < a + j.val := by omega
          rw [if_pos ha, if_pos hlt]; rfl
        · have hna : ¬ (a + v.val < a + j.val) := by omega
          rw [if_neg hna, if_neg hlt]
          by_cases heq : v.val = j.val
          · have hae : a + v.val = a + j.val := by omega
            rw [if_pos hae, if_pos heq]
            exact congrArg₂ (· * ·) rfl (congrArg g (Fin.ext (by simp [Nat.add_assoc])))
          · have hnae : ¬ (a + v.val = a + j.val) := by omega
            rw [if_neg hnae, if_neg heq]; rfl
  rw [hcast_succ, hnat_succ, hcast_cs, hnat_cs, hsum_split]
  have hmid : f (fun j => gL j.castSucc) * h (fun j => gR j.succ) =
      f gL0 * h (fun j => gR j.succ) := rfl
  have hmid' : h gR1 = h (fun j => gR j.succ) := by
    refine congrArg h (funext fun j => congrArg g (Fin.ext ?_)); simp; omega
  have hpow_add : (-1 : R) ^ (a + b + 1) = (-1 : R) ^ a * (-1 : R) ^ (b + 1) := by
    rw [← pow_add]; congr 1
  have hsumR :
      (∑ j : Fin b, (-1 : R) ^ (a + j.val + 1) * (f gL0 * h (faceTuple j gR))) =
      (-1 : R) ^ a * f gL0 *
        (∑ j : Fin b, (-1 : R) ^ (j.val + 1) * h (faceTuple j gR)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show a + j.val + 1 = a + (j.val + 1) by omega, pow_add]; ring
  have hsumL :
      (∑ i : Fin a, (-1 : R) ^ (i.val + 1) * (f (faceTuple i gL) * h gR1)) =
      (∑ i : Fin a, (-1 : R) ^ (i.val + 1) * f (faceTuple i gL)) * h gR1 := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => (mul_assoc _ _ _).symm
  rw [hsumL, hsumR, hpow_add]
  change (f (fun j => gL j.succ) * h gR1 +
      ((∑ i : Fin a, (-1 : R) ^ (i.val + 1) * f (faceTuple i gL)) * h gR1 +
        (-1 : R) ^ a * f gL0 *
          (∑ j : Fin b, (-1 : R) ^ (j.val + 1) * h (faceTuple j gR))) +
      (-1 : R) ^ a * (-1 : R) ^ (b + 1) * (f gL0 * h (fun j => gR j.castSucc))) =
    (f (fun j => gL j.succ) +
        (∑ i : Fin a, (-1 : R) ^ (i.val + 1) * f (faceTuple i gL)) +
        (-1 : R) ^ (a + 1) * f gL0) * h gR1 +
      (-1 : R) ^ a * (f gL0 *
        (h (fun j => gR j.succ) +
          (∑ j : Fin b, (-1 : R) ^ (j.val + 1) * h (faceTuple j gR)) +
          (-1 : R) ^ (b + 1) * h (fun j => gR j.castSucc)))
  rw [hmid', pow_succ (-1 : R) a]
  ring

private lemma isNormalized_and_isCocycle_pow {G R : Type*} [One G] [Mul G] [CommRing R]
    {m : ℕ} (_hm : 0 < m) {f : Cochain G R m}
    (hfN : IsNormalized f) (hfC : IsCocycle f) :
    ∀ d : ℕ, 0 < d → IsNormalized (cochainPow f d) ∧ IsCocycle (cochainPow f d) := by
  intro d hd
  induction d with
  | zero => exact absurd hd (lt_irrefl 0)
  | succ d ih =>
    cases d with
    | zero =>
      refine ⟨?_, ?_⟩
      · intro g i hi
        simp only [cochainPow, cochainCup, one_mul]
        exact hfN _ ⟨i.val, by simpa using i.isLt⟩ (by simpa using hi)
      · unfold IsCocycle
        change coboundary (0 + m) (cochainCup (fun _ : Fin 0 → G => (1 : R)) f) = 0
        rw [coboundary_cup]
        funext g

        have hcb0 : coboundary (G := G) (R := R) 0 (fun _ : Fin 0 → G => (1 : R)) = 0 := by
          funext _; simp [coboundary]
        have hcbm : coboundary m f = 0 := hfC
        simp [cochainCup, hcb0, hcbm]
    | succ d' =>
      obtain ⟨hN, hC⟩ := ih (Nat.succ_pos d')
      refine ⟨isNormalized_cup hN hfN, ?_⟩
      unfold IsCocycle
      change coboundary (m * (d' + 1) + m) (cochainCup (cochainPow f (d' + 1)) f) = 0
      rw [coboundary_cup]
      funext g
      simp only [cochainCup, show coboundary _ (cochainPow f (d' + 1)) = 0 from hC,
        show coboundary m f = 0 from hfC]
      change 0 * _ + (-1 : R) ^ (m * (d' + 1)) * (_ * 0) = 0
      ring

private lemma cochainPow_eval {G R : Type*} [CommRing R] {m : ℕ}
    (f : Cochain G R m) (d : ℕ) (g : Fin (m * d) → G) :
    cochainPow f d g =
      ∏ l : Fin d, f (fun r : Fin m => g ⟨m * l.val + r.val, by
        have hl : l.val + 1 ≤ d := l.isLt
        have hr : r.val < m := r.isLt
        nlinarith⟩) := by
  induction d with
  | zero => simp [cochainPow]
  | succ d ih =>
    simp only [cochainPow, cochainCup]
    rw [ih, Fin.prod_univ_castSucc]
    congr 1

/-! ## Section 2: Inhomogeneous bar chains, boundary-coboundary duality, and shuffles -/

private abbrev Chain (G R : Type*) [Zero R] (m : ℕ) :=
  (Fin m → G) →₀ R

private noncomputable def singleChain {G R : Type*} [Zero R] {m : ℕ}
    (g : Fin m → G) (r : R) : Chain G R m :=
  Finsupp.single g r

private noncomputable def pair {G R : Type*} [CommRing R] {m : ℕ}
    (f : Cochain G R m) (c : Chain G R m) : R :=
  c.sum fun g r => r * f g

private lemma pair_add {G R : Type*} [CommRing R] {m : ℕ}
    (f : Cochain G R m) (c₁ c₂ : Chain G R m) :
    pair f (c₁ + c₂) = pair f c₁ + pair f c₂ :=
  Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)

private lemma pair_zero {G R : Type*} [CommRing R] {m : ℕ} (f : Cochain G R m) :
    pair f (0 : Chain G R m) = 0 :=
  Finsupp.sum_zero_index

private lemma pair_neg {G R : Type*} [CommRing R] {m : ℕ}
    (f : Cochain G R m) (c : Chain G R m) :
    pair f (-c) = -pair f c := by
  have h := pair_add f c (-c)
  rw [add_neg_cancel, pair_zero] at h
  exact eq_neg_of_add_eq_zero_right h.symm

private lemma pair_smul {G R : Type*} [CommRing R] {m : ℕ}
    (f : Cochain G R m) (a : R) (c : Chain G R m) :
    pair f (a • c) = a * pair f c := by
  unfold pair
  rw [Finsupp.sum_smul_index' (fun _ => zero_mul _), Finsupp.mul_sum]
  exact Finset.sum_congr rfl fun g _ => mul_assoc _ _ _

private lemma pair_sum {G R ι : Type*} [CommRing R] {m : ℕ}
    (f : Cochain G R m) (s : Finset ι) (c : ι → Chain G R m) :
    pair f (∑ i ∈ s, c i) = ∑ i ∈ s, pair f (c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [pair_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, pair_add, ih, Finset.sum_insert ha]

private lemma pair_single {G R : Type*} [CommRing R] {m : ℕ}
    (f : Cochain G R m) (g : Fin m → G) (r : R) :
    pair f (singleChain g r) = r * f g :=
  Finsupp.sum_single_index (zero_mul _)

private lemma pair_sub_cochain {G R : Type*} [CommRing R] {m : ℕ}
    (f₁ f₂ : Cochain G R m) (c : Chain G R m) :
    pair (fun g => f₁ g - f₂ g) c = pair f₁ c - pair f₂ c := by
  unfold pair Finsupp.sum
  simp only [mul_sub, Finset.sum_sub_distrib]

/-- Simplicial boundary of a single `(m + 1)`-simplex in the bar complex of `G`. -/
private noncomputable def boundarySimplex {G R : Type*} [Mul G] [CommRing R] (m : ℕ)
    (g : Fin (m + 1) → G) : Chain G R m :=
  singleChain (fun j => g j.succ) 1 +
  (∑ i : Fin m, singleChain (faceTuple i g) ((-1 : R) ^ (i.val + 1))) +
  singleChain (fun j => g j.castSucc) ((-1 : R) ^ (m + 1))

/-- Linear boundary operator `C_{m+1}(G; R) →ₗ[R] C_m(G; R)`. -/
private noncomputable def boundary {G R : Type*} [Mul G] [CommRing R] (m : ℕ) :
    Chain G R (m + 1) →ₗ[R] Chain G R m :=
  Finsupp.linearCombination R (boundarySimplex m)

private lemma boundary_single {G R : Type*} [Mul G] [CommRing R] (m : ℕ)
    (g : Fin (m + 1) → G) (r : R) :
    boundary m (singleChain g r) = r • boundarySimplex m g :=
  Finsupp.linearCombination_single (R := R) (v := boundarySimplex m) r g

private lemma pair_coboundary {G R : Type*} [Mul G] [CommRing R] (m : ℕ)
    (f : Cochain G R m) (c : Chain G R (m + 1)) :
    pair (coboundary m f) c = pair f (boundary m c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp [pair_zero]
  | add c₁ c₂ ih₁ ih₂ => rw [pair_add, map_add, pair_add, ih₁, ih₂]
  | single g r =>
    change pair (coboundary m f) (singleChain g r) = pair f (boundary m (singleChain g r))
    rw [pair_single, boundary_single, pair_smul]
    congr 1
    simp only [coboundary, boundarySimplex, pair_add, pair_sum, pair_single, one_mul]

/-- Covariant pushforward of bar chains along a group homomorphism `φ : H →* G`. -/
private noncomputable def chainMap {H G R : Type*} [Group H] [Group G] [CommRing R]
    (φ : H →* G) (m : ℕ) : Chain H R m →ₗ[R] Chain G R m :=
  Finsupp.lmapDomain R R (fun h i => φ (h i))

private lemma chainMap_single {H G R : Type*} [Group H] [Group G] [CommRing R]
    (φ : H →* G) {m : ℕ} (h : Fin m → H) (r : R) :
    chainMap φ m (singleChain h r) = singleChain (fun i => φ (h i)) r :=
  Finsupp.mapDomain_single

private lemma pair_cochainPull {H G R : Type*} [Group H] [Group G] [CommRing R]
    (φ : H →* G) {m : ℕ} (f : Cochain G R m) (c : Chain H R m) :
    pair (cochainPull φ f) c = pair f (chainMap φ m c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp [pair_zero]
  | add c₁ c₂ ih₁ ih₂ => rw [pair_add, map_add, pair_add, ih₁, ih₂]
  | single h r =>
    change pair (cochainPull φ f) (singleChain h r) =
      pair f (chainMap φ m (singleChain h r))
    rw [pair_single, chainMap_single, pair_single]; rfl

/-! ### Eilenberg-Zilber shuffle product for commuting bar chains -/

/-- An `(a, b)`-shuffle is a subset `S ⊆ Fin (a + b)` of cardinality `a`. -/
private def Shuffles (a b : ℕ) : Finset (Finset (Fin (a + b))) :=
  Finset.univ.filter fun S => S.card = a

/-- Number of elements of `S` strictly less than `k`. -/
private def rankIn {n : ℕ} (S : Finset (Fin n)) (k : Fin n) : ℕ :=
  (S.filter fun u => u < k).card

private lemma rankIn_lt_card {n : ℕ} {S : Finset (Fin n)} {k : Fin n} (hk : k ∈ S) :
    rankIn S k < S.card :=
  Finset.card_lt_card
    ⟨fun _ hu => (Finset.mem_filter.mp hu).1,
      fun hsub => (lt_irrefl k) (Finset.mem_filter.mp (hsub hk)).2⟩

private lemma card_compl_of_mem_shuffles {a b : ℕ} {S : Finset (Fin (a + b))}
    (hS : S ∈ Shuffles a b) : Sᶜ.card = b := by
  have hc : S.card = a := (Finset.mem_filter.mp hS).2
  rw [Finset.card_compl, Fintype.card_fin, hc, Nat.add_sub_cancel_left]

/-- Sign exponent of a shuffle `S`: number of pairs `(u, v) ∈ S × Sᶜ` with `v < u`. -/
private def shuffleInv {n : ℕ} (S : Finset (Fin n)) : ℕ :=
  ∑ u ∈ S, rankIn Sᶜ u

/-- Merged `(a + b)`-tuple placing `gA` on `S` (in order) and `gB` on `Sᶜ` (in order). -/
private def mergeTuple {G : Type*} [One G] {a b : ℕ} (S : Finset (Fin (a + b)))
    (gA : Fin a → G) (gB : Fin b → G) : Fin (a + b) → G :=
  fun k =>
    if k ∈ S then
      if hlt : rankIn S k < a then gA ⟨rankIn S k, hlt⟩ else 1
    else
      if hlt : rankIn Sᶜ k < b then gB ⟨rankIn Sᶜ k, hlt⟩ else 1

private lemma mergeTuple_mem {G : Type*} [One G] {a b : ℕ} {S : Finset (Fin (a + b))}
    (hS : S ∈ Shuffles a b) (gA : Fin a → G) (gB : Fin b → G)
    {k : Fin (a + b)} (hk : k ∈ S) :
    mergeTuple S gA gB k =
      gA ⟨rankIn S k, Nat.lt_of_lt_of_eq (rankIn_lt_card hk) (Finset.mem_filter.mp hS).2⟩ := by
  have hlt : rankIn S k < a := Nat.lt_of_lt_of_eq (rankIn_lt_card hk) (Finset.mem_filter.mp hS).2
  unfold mergeTuple
  rw [if_pos hk, dif_pos hlt]

private lemma mergeTuple_not_mem {G : Type*} [One G] {a b : ℕ} {S : Finset (Fin (a + b))}
    (hS : S ∈ Shuffles a b) (gA : Fin a → G) (gB : Fin b → G)
    {k : Fin (a + b)} (hk : k ∉ S) :
    mergeTuple S gA gB k =
      gB ⟨rankIn Sᶜ k, Nat.lt_of_lt_of_eq (rankIn_lt_card (Finset.mem_compl.mpr hk))
        (card_compl_of_mem_shuffles hS)⟩ := by
  have hlt : rankIn Sᶜ k < b :=
    Nat.lt_of_lt_of_eq (rankIn_lt_card (Finset.mem_compl.mpr hk)) (card_compl_of_mem_shuffles hS)
  unfold mergeTuple
  rw [if_neg hk, dif_pos hlt]

/-- Shuffle product of two simplices. -/
private noncomputable def shuffleSimplex {G R : Type*} [One G] [CommRing R] {a b : ℕ}
    (gA : Fin a → G) (gB : Fin b → G) : Chain G R (a + b) :=
  ∑ S ∈ Shuffles a b, singleChain (mergeTuple S gA gB) ((-1 : R) ^ shuffleInv S)

/-- Bilinear shuffle product `C_a(G; R) → C_b(G; R) → C_{a+b}(G; R)`. -/
private noncomputable def shuffleChain {G R : Type*} [One G] [CommRing R] {a b : ℕ}
    (cA : Chain G R a) (cB : Chain G R b) : Chain G R (a + b) :=
  cA.sum fun gA rA => cB.sum fun gB rB => (rA * rB) • shuffleSimplex gA gB

private lemma shuffleChain_add_left {G R : Type*} [One G] [CommRing R] {a b : ℕ}
    (c₁ c₂ : Chain G R a) (cB : Chain G R b) :
    shuffleChain (c₁ + c₂) cB = shuffleChain c₁ cB + shuffleChain c₂ cB := by
  unfold shuffleChain
  refine Finsupp.sum_add_index' (fun _ => ?_) (fun g r₁ r₂ => ?_)
  · simp [Finsupp.sum]
  · simp only [add_mul, add_smul, Finsupp.sum, Finset.sum_add_distrib]

private lemma shuffleChain_add_right {G R : Type*} [One G] [CommRing R] {a b : ℕ}
    (cA : Chain G R a) (c₁ c₂ : Chain G R b) :
    shuffleChain cA (c₁ + c₂) = shuffleChain cA c₁ + shuffleChain cA c₂ := by
  unfold shuffleChain
  simp only [← Finsupp.sum_add]
  refine Finset.sum_congr rfl fun gA _ => ?_
  exact Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by simp [mul_add, add_smul])

private lemma shuffleChain_zero_left {G R : Type*} [One G] [CommRing R] {a b : ℕ}
    (cB : Chain G R b) : shuffleChain (0 : Chain G R a) cB = 0 :=
  Finsupp.sum_zero_index

private lemma shuffleChain_zero_right {G R : Type*} [One G] [CommRing R] {a b : ℕ}
    (cA : Chain G R a) : shuffleChain cA (0 : Chain G R b) = 0 := by
  unfold shuffleChain; simp [Finsupp.sum]

private lemma shuffleChain_smul_left {G R : Type*} [One G] [CommRing R] {a b : ℕ}
    (r : R) (cA : Chain G R a) (cB : Chain G R b) :
    shuffleChain (r • cA) cB = r • shuffleChain cA cB := by
  unfold shuffleChain
  rw [Finsupp.sum_smul_index' (fun _ => by simp [Finsupp.sum])]
  unfold Finsupp.sum
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun gA _ => ?_
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun gB _ => by dsimp only; rw [smul_eq_mul, smul_smul, mul_assoc]

private lemma shuffleChain_smul_right {G R : Type*} [One G] [CommRing R] {a b : ℕ}
    (cA : Chain G R a) (r : R) (cB : Chain G R b) :
    shuffleChain cA (r • cB) = r • shuffleChain cA cB := by
  unfold shuffleChain
  unfold Finsupp.sum
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun gA _ => ?_
  dsimp only
  change Finsupp.sum (r • cB) (fun gB rB => (cA gA * rB) • shuffleSimplex gA gB) =
    r • Finsupp.sum cB (fun gB rB => (cA gA * rB) • shuffleSimplex gA gB)
  rw [Finsupp.sum_smul_index' (fun _ => by simp)]
  unfold Finsupp.sum
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun gB _ => ?_
  dsimp only; rw [smul_eq_mul, smul_smul]; congr 1; ring

private lemma shuffleChain_single {G R : Type*} [One G] [CommRing R] {a b : ℕ}
    (gA : Fin a → G) (rA : R) (gB : Fin b → G) (rB : R) :
    shuffleChain (singleChain gA rA) (singleChain gB rB) =
      (rA * rB) • shuffleSimplex gA gB := by
  unfold shuffleChain singleChain
  rw [Finsupp.sum_single_index (by simp [Finsupp.sum]),
    Finsupp.sum_single_index (by simp)]

private lemma chainMap_shuffleChain {H G R : Type*} [Group H] [Group G] [CommRing R]
    (φ : H →* G) {a b : ℕ} (cA : Chain H R a) (cB : Chain H R b) :
    chainMap φ (a + b) (shuffleChain cA cB) =
      shuffleChain (chainMap φ a cA) (chainMap φ b cB) := by
  induction cA using Finsupp.induction_linear with
  | zero => simp [shuffleChain_zero_left]
  | add c₁ c₂ ih₁ ih₂ =>
    simp only [shuffleChain_add_left, map_add, ih₁, ih₂]
  | single gA rA =>
    induction cB using Finsupp.induction_linear with
    | zero => simp [shuffleChain_zero_right]
    | add d₁ d₂ ih₁ ih₂ =>
      simp only [shuffleChain_add_right, map_add, ih₁, ih₂]
    | single gB rB =>
      change chainMap φ (a + b) (shuffleChain (singleChain gA rA) (singleChain gB rB)) =
        shuffleChain (chainMap φ a (singleChain gA rA)) (chainMap φ b (singleChain gB rB))
      rw [shuffleChain_single, chainMap_single, chainMap_single, shuffleChain_single,
        map_smul]
      congr 1
      simp only [shuffleSimplex, map_sum, chainMap_single]
      refine Finset.sum_congr rfl fun S hS => ?_
      congr 1; funext k
      by_cases hk : k ∈ S
      · rw [mergeTuple_mem hS _ _ hk, mergeTuple_mem hS _ _ hk]
      · rw [mergeTuple_not_mem hS _ _ hk, mergeTuple_not_mem hS _ _ hk]

/-! ### Combinatorial identities for the Eilenberg-Zilber boundary formula -/

/-- Delete position `i` from a subset `T ⊆ Fin (n + 1)` by pulling back along `i.succAbove`. -/
private def dropAt {n : ℕ} (i : Fin (n + 1)) (T : Finset (Fin (n + 1))) : Finset (Fin n) :=
  Finset.univ.filter fun j => i.succAbove j ∈ T

private lemma mem_dropAt {n : ℕ} (i : Fin (n + 1)) (T : Finset (Fin (n + 1))) (j : Fin n) :
    j ∈ dropAt i T ↔ i.succAbove j ∈ T :=
  Finset.mem_filter.trans (and_iff_right (Finset.mem_univ j))

private lemma dropAt_compl {n : ℕ} (i : Fin (n + 1)) (T : Finset (Fin (n + 1))) :
    dropAt i Tᶜ = (dropAt i T)ᶜ := by
  ext j; simp [mem_dropAt]

private lemma card_dropAt_of_mem {n : ℕ} {i : Fin (n + 1)} {T : Finset (Fin (n + 1))}
    (hi : i ∈ T) : (dropAt i T).card + 1 = T.card := by
  have himg : Finset.image i.succAbove (dropAt i T) = T.erase i := by
    ext u
    simp only [Finset.mem_image, mem_dropAt, Finset.mem_erase]
    constructor
    · rintro ⟨j, hj, rfl⟩; exact ⟨Fin.succAbove_ne i j, hj⟩
    · rintro ⟨hne, hu⟩
      obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hne
      exact ⟨j, hu, rfl⟩
  rw [← Finset.card_image_of_injective _ (Fin.succAbove_right_injective), himg,
    Finset.card_erase_add_one hi]

private lemma card_dropAt_of_not_mem {n : ℕ} {i : Fin (n + 1)} {T : Finset (Fin (n + 1))}
    (hi : i ∉ T) : (dropAt i T).card = T.card := by
  have himg : Finset.image i.succAbove (dropAt i T) = T := by
    ext u
    simp only [Finset.mem_image, mem_dropAt]
    constructor
    · rintro ⟨j, hj, rfl⟩; exact hj
    · intro hu
      have hne : u ≠ i := fun h => hi (h ▸ hu)
      obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hne
      exact ⟨j, hu, rfl⟩
  rw [← Finset.card_image_of_injective _ (Fin.succAbove_right_injective), himg]

/-- Inverse of `dropAt i`: lift `S ⊆ Fin n` along `i.succAbove` and optionally insert `i`. -/
private def liftAt {n : ℕ} (i : Fin (n + 1)) (addI : Bool) (S : Finset (Fin n)) :
    Finset (Fin (n + 1)) :=
  if addI then insert i (Finset.image i.succAbove S) else Finset.image i.succAbove S

private lemma liftAt_not_mem_image {n : ℕ} (i : Fin (n + 1)) (S : Finset (Fin n)) :
    i ∉ Finset.image i.succAbove S := by
  simp only [Finset.mem_image, not_exists, not_and]
  intro j _; exact Fin.succAbove_ne i j

private lemma dropAt_liftAt {n : ℕ} (i : Fin (n + 1)) (addI : Bool) (S : Finset (Fin n)) :
    dropAt i (liftAt i addI S) = S := by
  ext j
  cases addI <;>
    simp [mem_dropAt, liftAt, Fin.succAbove_ne,
      (Fin.succAbove_right_injective (p := i)).eq_iff]

private lemma liftAt_dropAt {n : ℕ} (i : Fin (n + 1)) (T : Finset (Fin (n + 1))) :
    liftAt i (if i ∈ T then true else false) (dropAt i T) = T := by
  ext u
  by_cases hi : i ∈ T
  · simp only [if_pos hi, liftAt, ↓reduceIte, Finset.mem_insert, Finset.mem_image,
      mem_dropAt]
    by_cases hui : u = i
    · subst hui; simp [hi]
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hui
      simp [Fin.succAbove_ne, (Fin.succAbove_right_injective (p := i)).eq_iff]
  · simp only [if_neg hi, liftAt, Bool.false_eq_true, ↓reduceIte, Finset.mem_image,
      mem_dropAt]
    by_cases hui : u = i
    · subst hui; simp [hi, Fin.succAbove_ne]
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hui
      simp [(Fin.succAbove_right_injective (p := i)).eq_iff]

private lemma rankIn_succAbove {n : ℕ} (i : Fin (n + 1)) (T : Finset (Fin (n + 1)))
    (j : Fin n) :
    rankIn T (i.succAbove j) =
      rankIn (dropAt i T) j + (if i ∈ T ∧ i < i.succAbove j then 1 else 0) := by
  have himg : Finset.image i.succAbove ((dropAt i T).filter fun v => v < j) =
      (T.filter fun u => u < i.succAbove j).erase i := by
    ext u
    simp only [Finset.mem_image, Finset.mem_filter, mem_dropAt, Finset.mem_erase]
    constructor
    · rintro ⟨v, ⟨hv, hlt⟩, rfl⟩
      exact ⟨Fin.succAbove_ne i v, hv, Fin.succAbove_lt_succAbove_iff.mpr hlt⟩
    · rintro ⟨hne, hu, hlt⟩
      obtain ⟨v, rfl⟩ := Fin.exists_succAbove_eq hne
      exact ⟨v, ⟨hu, Fin.succAbove_lt_succAbove_iff.mp hlt⟩, rfl⟩
  have hcard : rankIn (dropAt i T) j =
      ((T.filter fun u => u < i.succAbove j).erase i).card := by
    unfold rankIn
    rw [← Finset.card_image_of_injective _ (Fin.succAbove_right_injective), himg]
  rw [hcard]
  split_ifs with h
  · have hmem : i ∈ T.filter fun u => u < i.succAbove j := Finset.mem_filter.mpr h
    exact (Finset.card_erase_add_one hmem).symm
  · have hnmem : i ∉ T.filter fun u => u < i.succAbove j := fun hm =>
      h (Finset.mem_filter.mp hm)
    exact congrArg Finset.card (Finset.erase_eq_of_notMem hnmem).symm

private lemma shuffleInv_liftAt_zero_true {n : ℕ} (S : Finset (Fin n)) :
    shuffleInv (liftAt 0 true S) = shuffleInv S := by
  let T := liftAt (0 : Fin (n + 1)) true S
  have h0 : (0 : Fin (n + 1)) ∈ T := by simp [T, liftAt]
  have hd : dropAt 0 T = S := dropAt_liftAt 0 true S
  have hdc : dropAt 0 Tᶜ = Sᶜ := by rw [dropAt_compl, hd]
  change ∑ u ∈ T, rankIn Tᶜ u = _
  unfold shuffleInv
  have hT : T = insert 0 (Finset.image Fin.succ S) := by
    simp [T, liftAt, Fin.succAbove_zero]
  rw [Finset.sum_congr hT fun _ _ => rfl, Finset.sum_insert (by simp [Fin.succ_ne_zero])]
  have hr0 : rankIn Tᶜ 0 = 0 := by
    unfold rankIn; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro u _; exact Fin.not_lt_zero u
  rw [hr0, zero_add, Finset.sum_image (fun _ _ _ _ h => Fin.succ_injective _ h)]
  refine Finset.sum_congr rfl fun j _ => ?_
  have := rankIn_succAbove 0 Tᶜ j
  simp only [Fin.succAbove_zero, Finset.mem_compl, h0, not_true_eq_false, false_and,
    ↓reduceIte, hdc] at this
  exact this

private lemma shuffleInv_liftAt_zero_false {n : ℕ} (S : Finset (Fin n)) :
    shuffleInv (liftAt 0 false S) = shuffleInv S + S.card := by
  let T := liftAt (0 : Fin (n + 1)) false S
  have h0 : (0 : Fin (n + 1)) ∉ T := by simp [T, liftAt, Fin.succAbove_zero]
  have hd : dropAt 0 T = S := dropAt_liftAt 0 false S
  have hdc : dropAt 0 Tᶜ = Sᶜ := by rw [dropAt_compl, hd]
  change ∑ u ∈ T, rankIn Tᶜ u = _
  unfold shuffleInv
  have hT : T = Finset.image Fin.succ S := by simp [T, liftAt, Fin.succAbove_zero]
  rw [Finset.sum_congr hT fun _ _ => rfl,
    Finset.sum_image (fun _ _ _ _ h => Fin.succ_injective _ h)]
  have h1 : ∀ j ∈ S, rankIn Tᶜ j.succ = rankIn Sᶜ j + 1 := fun j _ => by
    have := rankIn_succAbove 0 Tᶜ j
    simp only [Fin.succAbove_zero, Finset.mem_compl, h0, not_false_eq_true, Fin.succ_pos,
      and_self, ↓reduceIte, hdc] at this
    exact this
  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]

private lemma shuffleInv_liftAt_last_true {n : ℕ} (S : Finset (Fin n)) :
    shuffleInv (liftAt (Fin.last n) true S) = shuffleInv S + Sᶜ.card := by
  let T := liftAt (Fin.last n) true S
  have hl : Fin.last n ∈ T := by simp [T, liftAt]
  have hd : dropAt (Fin.last n) T = S := dropAt_liftAt (Fin.last n) true S
  have hdc : dropAt (Fin.last n) Tᶜ = Sᶜ := by rw [dropAt_compl, hd]
  change ∑ u ∈ T, rankIn Tᶜ u = _
  unfold shuffleInv
  have hT : T = insert (Fin.last n) (Finset.image Fin.castSucc S) := by
    simp [T, liftAt, Fin.succAbove_last]
  rw [Finset.sum_congr hT fun _ _ => rfl, Finset.sum_insert (by
    simp only [Finset.mem_image, not_exists, not_and]
    intro j _; exact Fin.castSucc_ne_last j)]
  have hrl : rankIn Tᶜ (Fin.last n) = Sᶜ.card := by
    have hfilt : Tᶜ.filter (fun u => u < Fin.last n) = Tᶜ :=
      Finset.filter_true_of_mem fun u hu =>
        lt_of_le_of_ne (Fin.le_last u) fun heq => (Finset.mem_compl.mp hu) (heq ▸ hl)
    unfold rankIn
    rw [hfilt, ← card_dropAt_of_not_mem (i := Fin.last n) (by simp [hl]), hdc]
  rw [hrl, Finset.sum_image (fun _ _ _ _ h => Fin.castSucc_inj.mp h), add_comm]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  have := rankIn_succAbove (Fin.last n) Tᶜ j
  simp only [Fin.succAbove_last, Finset.mem_compl, hl, not_true_eq_false, false_and,
    ↓reduceIte, hdc] at this
  exact this

private lemma shuffleInv_liftAt_last_false {n : ℕ} (S : Finset (Fin n)) :
    shuffleInv (liftAt (Fin.last n) false S) = shuffleInv S := by
  let T := liftAt (Fin.last n) false S
  have hl : Fin.last n ∉ T := liftAt_not_mem_image (Fin.last n) S
  have hd : dropAt (Fin.last n) T = S := dropAt_liftAt (Fin.last n) false S
  have hdc : dropAt (Fin.last n) Tᶜ = Sᶜ := by rw [dropAt_compl, hd]
  change ∑ u ∈ T, rankIn Tᶜ u = _
  unfold shuffleInv
  have hT : T = Finset.image Fin.castSucc S := by simp [T, liftAt, Fin.succAbove_last]
  rw [Finset.sum_congr hT fun _ _ => rfl, Finset.sum_image (fun _ _ _ _ h => Fin.castSucc_inj.mp h)]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hnl : ¬ (Fin.last n < j.castSucc) := not_lt_of_ge (Fin.le_last _)
  have := rankIn_succAbove (Fin.last n) Tᶜ j
  simp only [Fin.succAbove_last, hnl, and_false, ↓reduceIte, hdc] at this
  exact this

/-- For `k.castSucc` and `k.succ` both in `T`, dropping `k.succ` changes `shuffleInv` by the
number of complement elements strictly below `k.succ`, i.e. `k.val - rankIn (dropAt k.succ T) k`. -/
private lemma rankIn_add_compl {n : ℕ} (T : Finset (Fin n)) (u : Fin n) :
    rankIn T u + rankIn Tᶜ u = u.val := by
  unfold rankIn
  have hunion : (T.filter fun v => v < u) ∪ (Tᶜ.filter fun v => v < u) =
      Finset.univ.filter fun v : Fin n => v < u := by
    ext v; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_compl, Finset.mem_univ,
      true_and]; tauto
  have hdisj : Disjoint (T.filter fun v => v < u) (Tᶜ.filter fun v => v < u) :=
    Finset.disjoint_left.mpr fun v h1 h2 =>
      (Finset.mem_compl.mp (Finset.mem_filter.mp h2).1) (Finset.mem_filter.mp h1).1
  rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hIio : (Finset.univ.filter fun v : Fin n => v < u) = Finset.Iio u := by ext v; simp
  rw [hIio, Fin.card_Iio]

private lemma shuffleInv_drop_succ_both_mem {n : ℕ} (k : Fin n)
    (T : Finset (Fin (n + 1))) (_h1 : k.castSucc ∈ T) (h2 : k.succ ∈ T) :
    shuffleInv T = shuffleInv (dropAt k.succ T) + rankIn Tᶜ k.succ := by
  have hTeq : T = insert k.succ (Finset.image k.succ.succAbove (dropAt k.succ T)) := by
    have := liftAt_dropAt k.succ T
    simpa [liftAt, if_pos h2] using this.symm
  unfold shuffleInv
  rw [Finset.sum_congr hTeq fun _ _ => rfl]
  rw [Finset.sum_insert (liftAt_not_mem_image k.succ _),
    Finset.sum_image (fun _ _ _ _ h => Fin.succAbove_right_injective h), add_comm]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  have := rankIn_succAbove k.succ Tᶜ j
  simp only [Finset.mem_compl, h2, not_true_eq_false, false_and, ↓reduceIte,
    dropAt_compl] at this
  exact this

private lemma shuffleInv_drop_succ_both_not_mem {n : ℕ} (k : Fin n)
    (T : Finset (Fin (n + 1))) (h1 : k.castSucc ∉ T) (h2 : k.succ ∉ T) :
    shuffleInv T = shuffleInv (dropAt k.succ T) +
      ((dropAt k.succ T).card - rankIn (dropAt k.succ T) k) := by
  let S := dropAt k.succ T
  have hTeq : T = Finset.image k.succ.succAbove S := by
    have := liftAt_dropAt k.succ T
    simpa [S, liftAt, if_neg h2] using this.symm
  have hsumL : shuffleInv T = ∑ j ∈ S, rankIn Tᶜ (k.succ.succAbove j) := by
    unfold shuffleInv
    exact (Finset.sum_congr hTeq fun _ _ => rfl).trans
      (Finset.sum_image (fun _ _ _ _ h => Fin.succAbove_right_injective h))
  rw [hsumL]
  unfold shuffleInv
  have hterm : ∀ j ∈ S, rankIn Tᶜ (k.succ.succAbove j) =
      rankIn Sᶜ j + (if k < j then 1 else 0) := fun j hj => by
    have hss_k : (Fin.succ k).succAbove k = Fin.castSucc k :=
      Fin.succAbove_of_castSucc_lt k.succ k Fin.castSucc_lt_succ
    have hjk : j ≠ k := fun heq => h1 (hss_k ▸ (mem_dropAt k.succ T k).mp (by simpa [heq] using hj))
    have := rankIn_succAbove k.succ Tᶜ j
    rw [dropAt_compl] at this
    simp only [Finset.mem_compl, h2, not_false_eq_true, true_and] at this
    have hiff : k.succ < k.succ.succAbove j ↔ k < j := by
      by_cases hlt : k < j
      · have hge : k.succ ≤ j.castSucc := Fin.succ_le_castSucc_iff.mpr hlt
        rw [Fin.succAbove_of_le_castSucc _ _ hge]
        exact ⟨fun _ => hlt,
          fun _ => Fin.lt_def.mpr (by
            have : k.val < j.val := Fin.lt_def.mp hlt
            simp only [Fin.val_succ]; omega)⟩
      · have hjlt : j < k := lt_of_le_of_ne (le_of_not_gt hlt) hjk
        have hcs : j.castSucc < k.succ :=
          lt_trans (Fin.castSucc_lt_castSucc_iff.mpr hjlt) Fin.castSucc_lt_succ
        rw [Fin.succAbove_of_castSucc_lt _ _ hcs]
        exact ⟨fun h => absurd (lt_trans hcs h) (lt_irrefl _), fun h => absurd h hlt⟩
    simpa [S, hiff] using this
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
  congr 1
  have hnk : k ∉ S := by
    intro hk
    have hss : (Fin.succ k).succAbove k = Fin.castSucc k :=
      Fin.succAbove_of_castSucc_lt k.succ k Fin.castSucc_lt_succ
    exact h1 (hss ▸ (mem_dropAt k.succ T k).mp hk)
  have hpart : (S.filter fun j => j < k).card + (S.filter fun j => k < j).card = S.card := by
    rw [← Finset.card_union_of_disjoint
      (Finset.disjoint_left.mpr fun j h1 h2 =>
        not_lt_of_gt (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2)]
    congr 1; ext j
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hj, _⟩ | ⟨hj, _⟩) <;> exact hj
    · intro hj
      have hne : j ≠ k := fun h => hnk (h ▸ hj)
      exact (lt_or_gt_of_ne hne).imp (fun h => ⟨hj, h⟩) (fun h => ⟨hj, h⟩)
  have hsum1 : (∑ x ∈ S, if k < x then 1 else 0) = (S.filter fun j => k < j).card := by
    simp only [Finset.sum_boole, Nat.cast_id]
  rw [hsum1]; unfold rankIn; dsimp only [S] at hpart ⊢; omega

/-- Swapping `k.castSucc` and `k.succ` when exactly one is in `T` changes `shuffleInv` by `1`. -/
private def swapAdj {n : ℕ} (k : Fin n) (T : Finset (Fin (n + 1))) : Finset (Fin (n + 1)) :=
  Finset.image (Equiv.swap k.castSucc k.succ) T

private lemma swapAdj_invol {n : ℕ} (k : Fin n) (T : Finset (Fin (n + 1))) :
    swapAdj k (swapAdj k T) = T := by
  ext u; simp [swapAdj]

private lemma mem_swapAdj {n : ℕ} (k : Fin n) (T : Finset (Fin (n + 1))) (u : Fin (n + 1)) :
    u ∈ swapAdj k T ↔ Equiv.swap k.castSucc k.succ u ∈ T := by
  simp only [swapAdj, Finset.mem_image]
  constructor
  · rintro ⟨v, hv, rfl⟩; simpa using hv
  · intro hu; exact ⟨Equiv.swap k.castSucc k.succ u, hu, by simp⟩

private lemma card_swapAdj {n : ℕ} (k : Fin n) (T : Finset (Fin (n + 1))) :
    (swapAdj k T).card = T.card :=
  Finset.card_image_of_injective T (Equiv.injective _)

private lemma shuffleInv_swapAdj {n : ℕ} (k : Fin n) (T : Finset (Fin (n + 1)))
    (h1 : k.castSucc ∈ T) (h2 : k.succ ∉ T) :
    shuffleInv (swapAdj k T) = shuffleInv T + 1 := by
  let sw := Equiv.swap k.castSucc k.succ
  unfold shuffleInv
  have hsc : (swapAdj k T)ᶜ = swapAdj k Tᶜ := by
    ext u; simp [mem_swapAdj]
  have hsw_sum : (∑ u ∈ swapAdj k T, rankIn (swapAdj k T)ᶜ u) = ∑ u ∈ T,
    rankIn (swapAdj k T)ᶜ (sw u) :=
    Finset.sum_image (fun _ _ _ _ h => sw.injective h)
  rw [hsw_sum]
  have hterm : ∀ u ∈ T, rankIn (swapAdj k T)ᶜ (sw u) =
      rankIn Tᶜ u + (if u = k.castSucc then 1 else 0) := fun u hu => by
    rw [hsc]
    by_cases huk : u = k.castSucc
    · subst huk
      have hsw1 : sw k.castSucc = k.succ := Equiv.swap_apply_left _ _
      rw [hsw1, if_pos rfl]
      have hset : (swapAdj k Tᶜ).filter (fun v => v < k.succ) =
          insert k.castSucc (Tᶜ.filter fun v => v < k.castSucc) := by
        ext v
        simp only [Finset.mem_filter, mem_swapAdj, Finset.mem_compl, Finset.mem_insert,
          Fin.lt_def, Fin.val_succ, Fin.val_castSucc]
        by_cases hvk : v = k.castSucc
        · subst hvk
          simp [Equiv.swap_apply_left, h2]
        · by_cases hvs : v = k.succ
          · subst hvs; simp [Fin.ext_iff]
          · have hfix : sw v = v := Equiv.swap_apply_of_ne_of_ne hvk hvs
            have hne_val : v.val ≠ k.val := fun h => hvk (Fin.ext h)
            have hfix' : Equiv.swap k.castSucc k.succ v = v := hfix
            rw [hfix']; simp only [hvk, false_or]
            exact and_congr_right fun _ => by omega
      unfold rankIn
      rw [hset, Finset.card_insert_of_notMem (by simp)]
    · have hus : u ≠ k.succ := fun h => h2 (h ▸ hu)
      have hfix : sw u = u := Equiv.swap_apply_of_ne_of_ne huk hus
      rw [hfix, if_neg huk]
      unfold rankIn
      have himg : Finset.image sw (Tᶜ.filter fun v => v < u) =
          (swapAdj k Tᶜ).filter (fun v => v < u) := by
        ext v
        simp only [Finset.mem_image, Finset.mem_filter, mem_swapAdj, Finset.mem_compl]
        constructor
        · rintro ⟨w, ⟨hw, hwu⟩, rfl⟩
          refine ⟨by simpa [sw] using hw, ?_⟩
          by_cases hwk : w = k.castSucc
          · subst hwk; exact absurd h1 hw
          · by_cases hws : w = k.succ
            · subst hws
              have : sw k.succ = k.castSucc := Equiv.swap_apply_right _ _
              rw [this]; exact lt_trans Fin.castSucc_lt_succ hwu
            · rwa [Equiv.swap_apply_of_ne_of_ne hwk hws]
        · rintro ⟨hv, hvu⟩
          refine ⟨sw v, ⟨hv, ?_⟩, Equiv.swap_apply_self _ _ v⟩
          by_cases hvk : v = k.castSucc
          · subst hvk
            have : sw k.castSucc = k.succ := Equiv.swap_apply_left _ _
            rw [this]
            exact Fin.lt_def.mpr (by
              have hlt1 : k.val < u.val := Fin.lt_def.mp hvu
              have hne1 : u.val ≠ k.val + 1 := fun h => hus (Fin.ext h)
              simp only [Fin.val_succ]; omega)
          · by_cases hvs : v = k.succ
            · subst hvs; exact absurd hv (by simp [Equiv.swap_apply_right, h1])
            · rwa [Equiv.swap_apply_of_ne_of_ne hvk hvs]
      rw [← himg, Finset.card_image_of_injective _ (Equiv.injective sw), add_zero]
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
  simp [Finset.sum_ite_eq', h1]

/-- Eilenberg-Zilber boundary formula for two simplices whose entries pairwise commute. -/
private lemma boundary_shuffleSimplex {G R : Type*} [Group G] [CommRing R] {a b : ℕ}
    (ha : 0 < a) (hb : 0 < b) (gA : Fin a → G) (gB : Fin b → G)
    (hcomm : ∀ i j, gA i * gB j = gB j * gA i) :
    ∀ (m : ℕ) (hm : m + 1 = a + b),
      boundary m (Fin.castOrderIso hm.symm |> fun e =>
        ∑ T ∈ Shuffles a b,
          singleChain (fun u : Fin (m + 1) => mergeTuple T gA gB (e.symm u))
            ((-1 : R) ^ shuffleInv T)) =
      match a, b, ha, hb, gA, gB, hcomm, hm with
      | a' + 1, b' + 1, _, _, gA', gB', _, hm' =>
        (Finsupp.lmapDomain R R (fun (h : Fin (a' + (b' + 1)) → G) (u : Fin m) =>
            h (Fin.cast (by omega) u)))
          (shuffleChain (boundary a' (singleChain gA' 1)) (singleChain gB' 1)) +
        ((-1 : R) ^ (a' + 1)) •
          (Finsupp.lmapDomain R R (fun (h : Fin ((a' + 1) + b') → G) (u : Fin m) =>
              h (Fin.cast (by omega) u)))
            (shuffleChain (singleChain gA' 1) (boundary b' (singleChain gB' 1))) := by
  intro m hm
  cases a with
  | zero => exact absurd ha (lt_irrefl 0)
  | succ a' =>
    cases b with
    | zero => exact absurd hb (lt_irrefl 0)
    | succ b' =>
      dsimp only
      let Ntot : ℕ := a' + b' + 1
      have hmN : m = Ntot := by omega
      subst hmN
      -- Now `Ntot + 1 = (a' + 1) + (b' + 1)` up to arithmetic; reindex `Shuffles` over `Fin (Ntot
      -- + 1)`
      let eN : Fin (Ntot + 1) ≃o Fin ((a' + 1) + (b' + 1)) :=
        Fin.castOrderIso (by dsimp [Ntot]; omega)
      let ShN : Finset (Finset (Fin (Ntot + 1))) :=
        Finset.univ.filter fun T => T.card = a' + 1
      have hcompl_card : ∀ {T : Finset (Fin (Ntot + 1))}, T ∈ ShN → Tᶜ.card = b' + 1 := by
        intro T hT
        have hc := (Finset.mem_filter.mp hT).2
        rw [Finset.card_compl, Fintype.card_fin, hc]; dsimp [Ntot]; omega
      let mT : Finset (Fin (Ntot + 1)) → Fin (Ntot + 1) → G := fun T u =>
        if u ∈ T then
          if hlt : rankIn T u < a' + 1 then gA ⟨rankIn T u, hlt⟩ else 1
        else
          if hlt : rankIn Tᶜ u < b' + 1 then gB ⟨rankIn Tᶜ u, hlt⟩ else 1
      have hLHS_reindex :
          (∑ T ∈ Shuffles (a' + 1) (b' + 1),
            singleChain (fun u : Fin (Ntot + 1) => mergeTuple T gA gB (eN u))
              ((-1 : R) ^ shuffleInv T)) =
          ∑ T ∈ ShN, singleChain (mT T) ((-1 : R) ^ shuffleInv T) := by
        refine Finset.sum_bij (fun S _ => S.filter (fun _ => True) |> fun _ =>
          Finset.univ.filter fun u => eN u ∈ S) ?_ ?_ ?_ ?_
        · intro S hS
          simp only [ShN, Finset.mem_filter, Finset.mem_univ, true_and]
          have hc : S.card = a' + 1 := (Finset.mem_filter.mp hS).2
          refine Eq.trans ?_ hc
          refine Finset.card_bij (fun u _ => eN u)
            (fun u hu => (Finset.mem_filter.mp hu).2)
            (fun _ _ _ _ h => eN.injective h)
            (fun v hv => ⟨eN.symm v, by simp [hv], eN.apply_symm_apply v⟩)
        · intro S₁ _ S₂ _ heq
          ext v
          have := Finset.ext_iff.mp heq (eN.symm v)
          simpa using this
        · intro T hT
          refine ⟨Finset.univ.filter fun v => eN.symm v ∈ T, ?_, ?_⟩
          · simp only [Shuffles, Finset.mem_filter, Finset.mem_univ, true_and]
            have hc := (Finset.mem_filter.mp hT).2
            refine Eq.trans ?_ hc
            refine Finset.card_bij (fun v _ => eN.symm v)
              (fun v hv => (Finset.mem_filter.mp hv).2)
              (fun _ _ _ _ h => eN.symm.injective h)
              (fun u hu => ⟨eN u, by simp [hu], eN.symm_apply_apply u⟩)
          · ext u; simp
        · intro S hS
          let T : Finset (Fin (Ntot + 1)) := Finset.univ.filter fun u => eN u ∈ S
          have hrk : ∀ u, rankIn T u = rankIn S (eN u) := fun u => by
            unfold rankIn
            refine Finset.card_bij (fun w _ => eN w)
              (fun w hw => by
                obtain ⟨hwT, hwu⟩ := Finset.mem_filter.mp hw
                exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hwT).2, eN.strictMono hwu⟩)
              (fun _ _ _ _ h => eN.injective h)
              (fun v hv => by
                obtain ⟨hvS, hvu⟩ := Finset.mem_filter.mp hv
                refine ⟨eN.symm v, Finset.mem_filter.mpr ⟨by simp [T, hvS], ?_⟩,
                  eN.apply_symm_apply v⟩
                exact (eN.lt_iff_lt).mp (by simpa using hvu))
          have hrkc : ∀ u, rankIn Tᶜ u = rankIn Sᶜ (eN u) := fun u => by
            unfold rankIn
            refine Finset.card_bij (fun w _ => eN w)
              (fun w hw => by
                obtain ⟨hwT, hwu⟩ := Finset.mem_filter.mp hw
                simp only [Finset.mem_compl, T, Finset.mem_filter, Finset.mem_univ,
                  true_and] at hwT
                exact Finset.mem_filter.mpr ⟨Finset.mem_compl.mpr hwT, eN.strictMono hwu⟩)
              (fun _ _ _ _ h => eN.injective h)
              (fun v hv => by
                obtain ⟨hvS, hvu⟩ := Finset.mem_filter.mp hv
                refine ⟨eN.symm v, Finset.mem_filter.mpr ⟨?_, ?_⟩, eN.apply_symm_apply v⟩
                · simp [T, Finset.mem_compl.mp hvS]
                · exact (eN.lt_iff_lt).mp (by simpa using hvu))
          congr 1
          · funext u
            change mergeTuple S gA gB (eN u) = mT T u
            have hiffT : u ∈ T ↔ eN u ∈ S := by simp [T]
            by_cases huT : u ∈ T
            · simp only [mergeTuple, mT, huT, hiffT.mp huT, ↓reduceIte, hrk]
            · simp only [mergeTuple, mT, huT, hiffT.not.mp huT, ↓reduceIte, hrkc]
          · congr 1
            unfold shuffleInv
            symm
            refine Finset.sum_bij (fun u _ => eN u)
              (fun u hu => (Finset.mem_filter.mp hu).2)
              (fun _ _ _ _ h => eN.injective h)
              (fun v hv => ⟨eN.symm v, by simp [hv], eN.apply_symm_apply v⟩)
              (fun u _ => hrkc u)
      have hcast_eq : (fun u : Fin (Ntot + 1) =>
          (Fin.castOrderIso hm.symm).symm u) = fun u => eN u := by funext u; rfl
      simp only [hcast_eq]
      rw [hLHS_reindex, map_sum]
      simp only [boundary_single, boundarySimplex, smul_add, Finset.smul_sum,
        Finset.sum_add_distrib]
      rw [Finset.sum_comm (s := ShN)]
      -- Helper to reindex `Shuffles p q` to `ShP p` on `Fin Ntot`
      let ShA : Finset (Finset (Fin Ntot)) := Finset.univ.filter fun S => S.card = a'
      let ShB : Finset (Finset (Fin Ntot)) := Finset.univ.filter fun S => S.card = a' + 1
      let mTA : (Fin a' → G) → Finset (Fin Ntot) → Fin Ntot → G := fun fA S j =>
        if j ∈ S then
          if hlt : rankIn S j < a' then fA ⟨rankIn S j, hlt⟩ else 1
        else
          if hlt : rankIn Sᶜ j < b' + 1 then gB ⟨rankIn Sᶜ j, hlt⟩ else 1
      let mTB : (Fin b' → G) → Finset (Fin Ntot) → Fin Ntot → G := fun fB S j =>
        if j ∈ S then
          if hlt : rankIn S j < a' + 1 then gA ⟨rankIn S j, hlt⟩ else 1
        else
          if hlt : rankIn Sᶜ j < b' then fB ⟨rankIn Sᶜ j, hlt⟩ else 1
      have hreA : ∀ fA : Fin a' → G,
          (Finsupp.lmapDomain R R (fun (h : Fin (a' + (b' + 1)) → G) (u : Fin Ntot) =>
            h (Fin.cast (by dsimp [Ntot]; omega) u))) (shuffleSimplex fA gB) =
          ∑ S ∈ ShA, singleChain (mTA fA S) ((-1 : R) ^ shuffleInv S) := fun fA => by
        simp only [shuffleSimplex, map_sum, singleChain, Finsupp.lmapDomain_apply,
          Finsupp.mapDomain_single]
        let eA : Fin Ntot ≃o Fin (a' + (b' + 1)) :=
          Fin.castOrderIso (by dsimp [Ntot]; omega)
        refine Finset.sum_bij (fun S _ => Finset.univ.filter fun u => eA u ∈ S)
          (fun S hS => by
            simp only [ShA, Finset.mem_filter, Finset.mem_univ, true_and]
            refine Eq.trans ?_ (Finset.mem_filter.mp hS).2
            exact Finset.card_bij (fun u _ => eA u) (fun u hu => (Finset.mem_filter.mp hu).2)
              (fun _ _ _ _ h => eA.injective h)
              (fun v hv => ⟨eA.symm v, by simp [hv], eA.apply_symm_apply v⟩))
          (fun S₁ _ S₂ _ h => by ext v; simpa using Finset.ext_iff.mp h (eA.symm v))
          (fun T hT => ⟨Finset.univ.filter fun v => eA.symm v ∈ T, by
            simp only [Shuffles, Finset.mem_filter, Finset.mem_univ, true_and]
            refine Eq.trans ?_ (Finset.mem_filter.mp hT).2
            exact Finset.card_bij (fun v _ => eA.symm v)
              (fun v hv => (Finset.mem_filter.mp hv).2)
              (fun _ _ _ _ h => eA.symm.injective h)
              (fun u hu => ⟨eA u, by simp [hu], eA.symm_apply_apply u⟩), by ext u; simp⟩)
          (fun S hS => by
            let T : Finset (Fin Ntot) := Finset.univ.filter fun u => eA u ∈ S
            have hrk : ∀ u, rankIn T u = rankIn S (eA u) := fun u =>
              Finset.card_bij (fun w _ => eA w)
                (fun w hw => Finset.mem_filter.mpr
                  ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hw).1).2,
                    eA.strictMono (Finset.mem_filter.mp hw).2⟩)
                (fun _ _ _ _ h => eA.injective h)
                (fun v hv => ⟨eA.symm v, Finset.mem_filter.mpr
                  ⟨by simp [T, (Finset.mem_filter.mp hv).1],
                    eA.lt_iff_lt.mp (by simpa using (Finset.mem_filter.mp hv).2)⟩,
                  eA.apply_symm_apply v⟩)
            have hrkc : ∀ u, rankIn Tᶜ u = rankIn Sᶜ (eA u) := fun u =>
              Finset.card_bij (fun w _ => eA w)
                (fun w hw => Finset.mem_filter.mpr
                  ⟨Finset.mem_compl.mpr (by
                    have := (Finset.mem_filter.mp hw).1; simp [T] at this; exact this),
                    eA.strictMono (Finset.mem_filter.mp hw).2⟩)
                (fun _ _ _ _ h => eA.injective h)
                (fun v hv => ⟨eA.symm v, Finset.mem_filter.mpr
                  ⟨by simp [T, Finset.mem_compl.mp (Finset.mem_filter.mp hv).1],
                    eA.lt_iff_lt.mp (by simpa using (Finset.mem_filter.mp hv).2)⟩,
                  eA.apply_symm_apply v⟩)
            congr 1
            · funext u
              change mergeTuple S fA gB (eA u) = mTA fA T u
              have hiffT : u ∈ T ↔ eA u ∈ S := by simp [T]
              by_cases huT : u ∈ T
              · simp only [mergeTuple, mTA, huT, hiffT.mp huT, ↓reduceIte, hrk]
              · simp only [mergeTuple, mTA, huT, hiffT.not.mp huT, ↓reduceIte, hrkc]
            · congr 1; symm
              exact Finset.sum_bij (fun u _ => eA u)
                (fun u hu => (Finset.mem_filter.mp hu).2)
                (fun _ _ _ _ h => eA.injective h)
                (fun v hv => ⟨eA.symm v, by simp [hv], eA.apply_symm_apply v⟩)
                (fun u _ => hrkc u))
      have hreB : ∀ fB : Fin b' → G,
          (Finsupp.lmapDomain R R (fun (h : Fin ((a' + 1) + b') → G) (u : Fin Ntot) =>
            h (Fin.cast (by dsimp [Ntot]; omega) u))) (shuffleSimplex gA fB) =
          ∑ S ∈ ShB, singleChain (mTB fB S) ((-1 : R) ^ shuffleInv S) := fun fB => by
        simp only [shuffleSimplex, map_sum, singleChain, Finsupp.lmapDomain_apply,
          Finsupp.mapDomain_single]
        let eB : Fin Ntot ≃o Fin ((a' + 1) + b') :=
          Fin.castOrderIso (by dsimp [Ntot]; omega)
        refine Finset.sum_bij (fun S _ => Finset.univ.filter fun u => eB u ∈ S)
          (fun S hS => by
            simp only [ShB, Finset.mem_filter, Finset.mem_univ, true_and]
            refine Eq.trans ?_ (Finset.mem_filter.mp hS).2
            exact Finset.card_bij (fun u _ => eB u) (fun u hu => (Finset.mem_filter.mp hu).2)
              (fun _ _ _ _ h => eB.injective h)
              (fun v hv => ⟨eB.symm v, by simp [hv], eB.apply_symm_apply v⟩))
          (fun S₁ _ S₂ _ h => by ext v; simpa using Finset.ext_iff.mp h (eB.symm v))
          (fun T hT => ⟨Finset.univ.filter fun v => eB.symm v ∈ T, by
            simp only [Shuffles, Finset.mem_filter, Finset.mem_univ, true_and]
            refine Eq.trans ?_ (Finset.mem_filter.mp hT).2
            exact Finset.card_bij (fun v _ => eB.symm v)
              (fun v hv => (Finset.mem_filter.mp hv).2)
              (fun _ _ _ _ h => eB.symm.injective h)
              (fun u hu => ⟨eB u, by simp [hu], eB.symm_apply_apply u⟩), by ext u; simp⟩)
          (fun S hS => by
            let T : Finset (Fin Ntot) := Finset.univ.filter fun u => eB u ∈ S
            have hrk : ∀ u, rankIn T u = rankIn S (eB u) := fun u =>
              Finset.card_bij (fun w _ => eB w)
                (fun w hw => Finset.mem_filter.mpr
                  ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hw).1).2,
                    eB.strictMono (Finset.mem_filter.mp hw).2⟩)
                (fun _ _ _ _ h => eB.injective h)
                (fun v hv => ⟨eB.symm v, Finset.mem_filter.mpr
                  ⟨by simp [T, (Finset.mem_filter.mp hv).1],
                    eB.lt_iff_lt.mp (by simpa using (Finset.mem_filter.mp hv).2)⟩,
                  eB.apply_symm_apply v⟩)
            have hrkc : ∀ u, rankIn Tᶜ u = rankIn Sᶜ (eB u) := fun u =>
              Finset.card_bij (fun w _ => eB w)
                (fun w hw => Finset.mem_filter.mpr
                  ⟨Finset.mem_compl.mpr (by
                    have := (Finset.mem_filter.mp hw).1; simp [T] at this; exact this),
                    eB.strictMono (Finset.mem_filter.mp hw).2⟩)
                (fun _ _ _ _ h => eB.injective h)
                (fun v hv => ⟨eB.symm v, Finset.mem_filter.mpr
                  ⟨by simp [T, Finset.mem_compl.mp (Finset.mem_filter.mp hv).1],
                    eB.lt_iff_lt.mp (by simpa using (Finset.mem_filter.mp hv).2)⟩,
                  eB.apply_symm_apply v⟩)
            congr 1
            · funext u
              change mergeTuple S gA fB (eB u) = mTB fB T u
              have hiffT : u ∈ T ↔ eB u ∈ S := by simp [T]
              by_cases huT : u ∈ T
              · simp only [mergeTuple, mTB, huT, hiffT.mp huT, ↓reduceIte, hrk]
              · simp only [mergeTuple, mTB, huT, hiffT.not.mp huT, ↓reduceIte, hrkc]
            · congr 1; symm
              exact Finset.sum_bij (fun u _ => eB u)
                (fun u hu => (Finset.mem_filter.mp hu).2)
                (fun _ _ _ _ h => eB.injective h)
                (fun v hv => ⟨eB.symm v, by simp [hv], eB.apply_symm_apply v⟩)
                (fun u _ => hrkc u))
      -- (1) Zeroth face `d_0` splits by `0 ∈ T` vs `0 ∉ T`:
      have hd0 : (∑ T ∈ ShN, singleChain (fun j => mT T j.succ) ((-1 : R) ^ shuffleInv T)) =
          (∑ S ∈ ShA, singleChain (mTA (fun j => gA j.succ) S) ((-1 : R) ^ shuffleInv S)) +
          ((-1 : R) ^ (a' + 1)) •
            (∑ S ∈ ShB, singleChain (mTB (fun j => gB j.succ) S) ((-1 : R) ^ shuffleInv S)) := by
        rw [← Finset.sum_filter_add_sum_filter_not ShN (fun T => (0 : Fin (Ntot + 1)) ∈ T)]
        congr 1
        · symm
          refine Finset.sum_bij (fun S _ => liftAt 0 true S)
            (fun S hS => by
              simp only [Finset.mem_filter, ShN, Finset.mem_univ, true_and]
              refine ⟨?_, by simp [liftAt]⟩
              have hc := (Finset.mem_filter.mp hS).2
              change (insert (0 : Fin (Ntot + 1)) (Finset.image (Fin.succAbove 0) S)).card = a' + 1
              rw [Finset.card_insert_of_notMem (liftAt_not_mem_image 0 S),
                Finset.card_image_of_injective _ Fin.succAbove_right_injective, hc])
            (fun S₁ _ S₂ _ h => by
              simpa [dropAt_liftAt] using congrArg (dropAt 0) h)
            (fun T hT => by
              obtain ⟨hTs, h0⟩ := Finset.mem_filter.mp hT
              refine ⟨dropAt 0 T, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
              · have := card_dropAt_of_mem h0
                have hc := (Finset.mem_filter.mp hTs).2; omega
              · simpa [if_pos h0] using liftAt_dropAt 0 T)
            (fun S hS => by
              rw [shuffleInv_liftAt_zero_true]
              congr 1; funext j
              let T := liftAt (0 : Fin (Ntot + 1)) true S
              have h0 : (0 : Fin (Ntot + 1)) ∈ T := by simp [T, liftAt]
              have hd : dropAt 0 T = S := dropAt_liftAt 0 true S
              have hdc : dropAt 0 Tᶜ = Sᶜ := by rw [dropAt_compl, hd]
              have hmem : j.succ ∈ T ↔ j ∈ S := by
                rw [← hd, mem_dropAt, Fin.succAbove_zero]
              have hrA : rankIn T j.succ = rankIn S j + 1 := by
                have := rankIn_succAbove 0 T j
                simpa [Fin.succAbove_zero, h0, Fin.succ_pos, hd] using this
              have hrB : rankIn Tᶜ j.succ = rankIn Sᶜ j := by
                have := rankIn_succAbove 0 Tᶜ j
                simpa [Fin.succAbove_zero, h0, hdc] using this
              by_cases hj : j ∈ S
              · have hlt : rankIn S j < a' :=
                  (Finset.mem_filter.mp hS).2 ▸ rankIn_lt_card hj
                have hlt' : rankIn S j + 1 < a' + 1 := Nat.succ_lt_succ hlt
                change mTA (fun u => gA u.succ) S j = mT T j.succ
                simp only [mTA, mT, if_pos hj, if_pos (hmem.mpr hj), hrA, dif_pos hlt,
                  dif_pos hlt']; rfl
              · have hsc : Sᶜ.card = b' + 1 := by
                  rw [Finset.card_compl, Fintype.card_fin, (Finset.mem_filter.mp hS).2]
                  dsimp [Ntot]; omega
                have hlt : rankIn Sᶜ j < b' + 1 :=
                  hsc ▸ rankIn_lt_card (Finset.mem_compl.mpr hj)
                change mTA (fun u => gA u.succ) S j = mT T j.succ
                simp only [mTA, mT, if_neg hj, if_neg (hmem.not.mpr hj), hrB, dif_pos hlt])
        · rw [Finset.smul_sum]; symm
          refine Finset.sum_bij (fun S _ => liftAt 0 false S)
            (fun S hS => by
              simp only [Finset.mem_filter, ShN, Finset.mem_univ, true_and]
              have hc := (Finset.mem_filter.mp hS).2
              exact ⟨by
                change (Finset.image (Fin.succAbove (0 : Fin (Ntot + 1))) S).card = a' + 1
                rw [Finset.card_image_of_injective _ Fin.succAbove_right_injective, hc],
                liftAt_not_mem_image 0 S⟩)
            (fun S₁ _ S₂ _ h => by simpa [dropAt_liftAt] using congrArg (dropAt 0) h)
            (fun T hT => by
              obtain ⟨hTs, h0⟩ := Finset.mem_filter.mp hT
              refine ⟨dropAt 0 T, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
              · rw [card_dropAt_of_not_mem h0]; exact (Finset.mem_filter.mp hTs).2
              · simpa [if_neg h0] using liftAt_dropAt 0 T)
            (fun S hS => by
              have hc := (Finset.mem_filter.mp hS).2
              rw [shuffleInv_liftAt_zero_false, hc]
              simp only [singleChain, Finsupp.smul_single, smul_eq_mul]
              congr 1; swap
              · rw [pow_add, pow_succ']; ring
              funext j
              let T := liftAt (0 : Fin (Ntot + 1)) false S
              have h0 : (0 : Fin (Ntot + 1)) ∉ T := liftAt_not_mem_image 0 S
              have hd : dropAt 0 T = S := dropAt_liftAt 0 false S
              have hdc : dropAt 0 Tᶜ = Sᶜ := by rw [dropAt_compl, hd]
              have hmem : j.succ ∈ T ↔ j ∈ S := by
                rw [← hd, mem_dropAt, Fin.succAbove_zero]
              have hrA : rankIn T j.succ = rankIn S j := by
                have := rankIn_succAbove 0 T j
                simpa [Fin.succAbove_zero, h0, hd] using this
              have hrB : rankIn Tᶜ j.succ = rankIn Sᶜ j + 1 := by
                have := rankIn_succAbove 0 Tᶜ j
                simpa [Fin.succAbove_zero, h0, Fin.succ_pos, hdc] using this
              by_cases hj : j ∈ S
              · have hlt : rankIn S j < a' + 1 := Nat.lt_of_lt_of_eq (rankIn_lt_card hj) hc
                change mTB (fun u => gB u.succ) S j = mT T j.succ
                simp only [mTB, mT, if_pos hj, if_pos (hmem.mpr hj), hrA, dif_pos hlt]
              · have hsc : Sᶜ.card = b' := by
                  rw [Finset.card_compl, Fintype.card_fin, hc]; dsimp [Ntot]; omega
                have hlt : rankIn Sᶜ j < b' :=
                  Nat.lt_of_lt_of_eq (rankIn_lt_card (Finset.mem_compl.mpr hj)) hsc
                have hlt' : rankIn Sᶜ j + 1 < b' + 1 := Nat.succ_lt_succ hlt
                change mTB (fun u => gB u.succ) S j = mT T j.succ
                simp only [mTB, mT, if_neg hj, if_neg (hmem.not.mpr hj), hrB, dif_pos hlt,
                  dif_pos hlt']; rfl)
      -- (2) Last face `d_{Ntot + 1}` splits by `Fin.last Ntot ∈ T` vs `∉ T`:
      have hdlast : (∑ T ∈ ShN, singleChain (fun j => mT T j.castSucc)
            ((-1 : R) ^ shuffleInv T * (-1 : R) ^ (Ntot + 1))) =
          ((-1 : R) ^ (a' + 1)) •
            (∑ S ∈ ShA, singleChain (mTA (fun j => gA j.castSucc) S)
              ((-1 : R) ^ shuffleInv S)) +
          ((-1 : R) ^ (a' + 1) * (-1 : R) ^ (b' + 1)) •
            (∑ S ∈ ShB, singleChain (mTB (fun j => gB j.castSucc) S)
              ((-1 : R) ^ shuffleInv S)) := by
        rw [← Finset.sum_filter_add_sum_filter_not ShN (fun T => Fin.last Ntot ∈ T)]
        congr 1
        · rw [Finset.smul_sum]; symm
          refine Finset.sum_bij (fun S _ => liftAt (Fin.last Ntot) true S)
            (fun S hS => by
              simp only [Finset.mem_filter, ShN, Finset.mem_univ, true_and]
              have hc := (Finset.mem_filter.mp hS).2
              exact ⟨by
                change (insert (Fin.last Ntot) (Finset.image (Fin.last Ntot).succAbove S)).card =
                  a' + 1
                rw [Finset.card_insert_of_notMem (liftAt_not_mem_image _ S),
                  Finset.card_image_of_injective _ Fin.succAbove_right_injective, hc],
                by simp [liftAt]⟩)
            (fun S₁ _ S₂ _ h => by simpa [dropAt_liftAt] using congrArg (dropAt (Fin.last Ntot)) h)
            (fun T hT => by
              obtain ⟨hTs, hl⟩ := Finset.mem_filter.mp hT
              refine ⟨dropAt (Fin.last Ntot) T, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
              · have := card_dropAt_of_mem hl
                have hc := (Finset.mem_filter.mp hTs).2; omega
              · simpa [if_pos hl] using liftAt_dropAt (Fin.last Ntot) T)
            (fun S hS => by
              have hc := (Finset.mem_filter.mp hS).2
              have hsc : Sᶜ.card = b' + 1 := by
                rw [Finset.card_compl, Fintype.card_fin, hc]; dsimp [Ntot]; omega
              rw [shuffleInv_liftAt_last_true, hsc, singleChain, Finsupp.smul_single,
                smul_eq_mul]
              congr 1
              · funext j
                let T := liftAt (Fin.last Ntot) true S
                have hl : Fin.last Ntot ∈ T := by simp [T, liftAt]
                have hd : dropAt (Fin.last Ntot) T = S := dropAt_liftAt _ true S
                have hdc : dropAt (Fin.last Ntot) Tᶜ = Sᶜ := by rw [dropAt_compl, hd]
                have hmem : j.castSucc ∈ T ↔ j ∈ S := by
                  rw [← hd, mem_dropAt, Fin.succAbove_last]
                have hnl : ¬ (Fin.last Ntot < j.castSucc) := not_lt_of_ge (Fin.le_last _)
                have hrA : rankIn T j.castSucc = rankIn S j := by
                  have := rankIn_succAbove (Fin.last Ntot) T j
                  simpa [Fin.succAbove_last, hnl, hd] using this
                have hrB : rankIn Tᶜ j.castSucc = rankIn Sᶜ j := by
                  have := rankIn_succAbove (Fin.last Ntot) Tᶜ j
                  simpa [Fin.succAbove_last, hnl, hdc] using this
                by_cases hj : j ∈ S
                · have hlt : rankIn S j < a' := hc ▸ rankIn_lt_card hj
                  have hlt' : rankIn S j < a' + 1 := Nat.lt_succ_of_lt hlt
                  change mTA (fun u => gA u.castSucc) S j = mT T j.castSucc
                  simp only [mTA, mT, if_pos hj, if_pos (hmem.mpr hj), hrA, dif_pos hlt,
                    dif_pos hlt']; rfl
                · have hlt : rankIn Sᶜ j < b' + 1 :=
                    hsc ▸ rankIn_lt_card (Finset.mem_compl.mpr hj)
                  change mTA (fun u => gA u.castSucc) S j = mT T j.castSucc
                  simp only [mTA, mT, if_neg hj, if_neg (hmem.not.mpr hj), hrB, dif_pos hlt]
              · have hsign : (-1 : R) ^ (shuffleInv S + (b' + 1)) * (-1 : R) ^ (Ntot + 1) =
                    (-1 : R) ^ (a' + 1) * (-1 : R) ^ shuffleInv S := by
                  rw [pow_add, mul_assoc, ← pow_add,
                    show b' + 1 + (Ntot + 1) = (a' + 1) + 2 * (b' + 1) by dsimp [Ntot]; omega,
                    pow_add, pow_mul, neg_one_sq, one_pow, mul_one, mul_comm]
                exact hsign.symm)
        · rw [Finset.smul_sum]; symm
          refine Finset.sum_bij (fun S _ => liftAt (Fin.last Ntot) false S)
            (fun S hS => by
              simp only [Finset.mem_filter, ShN, Finset.mem_univ, true_and]
              have hc := (Finset.mem_filter.mp hS).2
              exact ⟨by
                change (Finset.image (Fin.last Ntot).succAbove S).card = a' + 1
                rw [Finset.card_image_of_injective _ Fin.succAbove_right_injective, hc],
                liftAt_not_mem_image _ S⟩)
            (fun S₁ _ S₂ _ h => by simpa [dropAt_liftAt] using congrArg (dropAt (Fin.last Ntot)) h)
            (fun T hT => by
              obtain ⟨hTs, hl⟩ := Finset.mem_filter.mp hT
              refine ⟨dropAt (Fin.last Ntot) T, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
              · rw [card_dropAt_of_not_mem hl]; exact (Finset.mem_filter.mp hTs).2
              · simpa [if_neg hl] using liftAt_dropAt (Fin.last Ntot) T)
            (fun S hS => by
              have hc := (Finset.mem_filter.mp hS).2
              have hsc : Sᶜ.card = b' := by
                rw [Finset.card_compl, Fintype.card_fin, hc]; dsimp [Ntot]; omega
              rw [shuffleInv_liftAt_last_false, singleChain, Finsupp.smul_single, smul_eq_mul]
              congr 1
              · funext j
                let T := liftAt (Fin.last Ntot) false S
                have hd : dropAt (Fin.last Ntot) T = S := dropAt_liftAt _ false S
                have hdc : dropAt (Fin.last Ntot) Tᶜ = Sᶜ := by rw [dropAt_compl, hd]
                have hmem : j.castSucc ∈ T ↔ j ∈ S := by
                  rw [← hd, mem_dropAt, Fin.succAbove_last]
                have hnl : ¬ (Fin.last Ntot < j.castSucc) := not_lt_of_ge (Fin.le_last _)
                have hrA : rankIn T j.castSucc = rankIn S j := by
                  have := rankIn_succAbove (Fin.last Ntot) T j
                  simpa [Fin.succAbove_last, hnl, hd] using this
                have hrB : rankIn Tᶜ j.castSucc = rankIn Sᶜ j := by
                  have := rankIn_succAbove (Fin.last Ntot) Tᶜ j
                  simpa [Fin.succAbove_last, hnl, hdc] using this
                by_cases hj : j ∈ S
                · have hlt : rankIn S j < a' + 1 := hc ▸ rankIn_lt_card hj
                  change mTB (fun u => gB u.castSucc) S j = mT T j.castSucc
                  simp only [mTB, mT, if_pos hj, if_pos (hmem.mpr hj), hrA, dif_pos hlt]
                · have hlt : rankIn Sᶜ j < b' :=
                    hsc ▸ rankIn_lt_card (Finset.mem_compl.mpr hj)
                  have hlt' : rankIn Sᶜ j < b' + 1 := Nat.lt_succ_of_lt hlt
                  change mTB (fun u => gB u.castSucc) S j = mT T j.castSucc
                  simp only [mTB, mT, if_neg hj, if_neg (hmem.not.mpr hj), hrB, dif_pos hlt,
                    dif_pos hlt']; rfl
              · rw [← pow_add, show a' + 1 + (b' + 1) = Ntot + 1 by dsimp [Ntot]; omega,
                  mul_comm])
      -- (3) Internal faces `1 ≤ k+1 ≤ Ntot`: mixed pairs cancel by `swapAdj k` + `hcomm`,
      -- while `(∈, ∈)` gives internal faces of `gA` and `(∉, ∉)` gives internal faces of `gB`.
      have hdmid :
          (∑ k : Fin Ntot, ∑ T ∈ ShN, singleChain (faceTuple k (mT T))
            ((-1 : R) ^ shuffleInv T * (-1 : R) ^ (k.val + 1))) =
          (∑ i : Fin a', ((-1 : R) ^ (i.val + 1)) •
            ∑ S ∈ ShA, singleChain (mTA (faceTuple i gA) S) ((-1 : R) ^ shuffleInv S)) +
          (∑ j : Fin b', ((-1 : R) ^ (a' + 1) * (-1 : R) ^ (j.val + 1)) •
            ∑ S ∈ ShB, singleChain (mTB (faceTuple j gB) S) ((-1 : R) ^ shuffleInv S)) := by
        have hsplit_k : ∀ k : Fin Ntot,
            (∑ T ∈ ShN, singleChain (faceTuple k (mT T))
              ((-1 : R) ^ shuffleInv T * (-1 : R) ^ (k.val + 1))) =
            (∑ T ∈ ShN.filter (fun T => k.castSucc ∈ T ∧ k.succ ∈ T),
              singleChain (faceTuple k (mT T))
                ((-1 : R) ^ shuffleInv T * (-1 : R) ^ (k.val + 1))) +
            (∑ T ∈ ShN.filter (fun T => k.castSucc ∉ T ∧ k.succ ∉ T),
              singleChain (faceTuple k (mT T))
                ((-1 : R) ^ shuffleInv T * (-1 : R) ^ (k.val + 1))) := fun k => by
          rw [← Finset.sum_filter_add_sum_filter_not ShN
            (fun T => k.castSucc ∈ T ↔ k.succ ∈ T)]
          have hmixed : (∑ T ∈ ShN.filter (fun T => ¬ (k.castSucc ∈ T ↔ k.succ ∈ T)),
              singleChain (faceTuple k (mT T))
                ((-1 : R) ^ shuffleInv T * (-1 : R) ^ (k.val + 1))) = 0 := by
            let M1 := ShN.filter (fun T => k.castSucc ∈ T ∧ k.succ ∉ T)
            let M2 := ShN.filter (fun T => k.castSucc ∉ T ∧ k.succ ∈ T)
            have hun : ShN.filter (fun T => ¬ (k.castSucc ∈ T ↔ k.succ ∈ T)) = M1 ∪ M2 := by
              ext T; simp only [Finset.mem_filter, Finset.mem_union, M1, M2]; tauto
            have hdj : Disjoint M1 M2 :=
              Finset.disjoint_left.mpr fun T h1 h2 =>
                (Finset.mem_filter.mp h2).2.1 (Finset.mem_filter.mp h1).2.1
            rw [hun, Finset.sum_union hdj]
            have hbij : (∑ T ∈ M2, singleChain (faceTuple k (mT T))
                  ((-1 : R) ^ shuffleInv T * (-1 : R) ^ (k.val + 1))) =
                ∑ T ∈ M1, -singleChain (faceTuple k (mT T))
                  ((-1 : R) ^ shuffleInv T * (-1 : R) ^ (k.val + 1)) := by
              symm
              refine Finset.sum_bij (fun T _ => swapAdj k T)
                (fun T hT => by
                  obtain ⟨hTs, h1, h2⟩ := Finset.mem_filter.mp hT
                  refine Finset.mem_filter.mpr ⟨?_, ?_, ?_⟩
                  · simp [ShN, card_swapAdj, (Finset.mem_filter.mp hTs).2]
                  · simp [mem_swapAdj, h2]
                  · simp [mem_swapAdj, h1])
                (fun T₁ _ T₂ _ h => by
                  rw [← swapAdj_invol k T₁, ← swapAdj_invol k T₂, h])
                (fun T hT => by
                  obtain ⟨hTs, h1, h2⟩ := Finset.mem_filter.mp hT
                  refine ⟨swapAdj k T, Finset.mem_filter.mpr
                    ⟨by simp [ShN, card_swapAdj, (Finset.mem_filter.mp hTs).2],
                      by rw [mem_swapAdj, Equiv.swap_apply_left]; exact h2,
                      by rw [mem_swapAdj, Equiv.swap_apply_right]; exact h1⟩,
                    swapAdj_invol k T⟩)
                (fun T hT => by
                  obtain ⟨hTs, h1, h2⟩ := Finset.mem_filter.mp hT
                  have hc := (Finset.mem_filter.mp hTs).2
                  have hcc := hcompl_card hTs
                  have hft : faceTuple k (mT (swapAdj k T)) = faceTuple k (mT T) := by
                    funext j
                    simp only [faceTuple]
                    let sw := Equiv.swap k.castSucc k.succ
                    have hfix_mT : ∀ u : Fin (Ntot + 1), u ≠ k.castSucc → u ≠ k.succ →
                        mT (swapAdj k T) u = mT T u := fun u hu1 hu2 => by
                      have hswu : sw u = u := Equiv.swap_apply_of_ne_of_ne hu1 hu2
                      have hmem : u ∈ swapAdj k T ↔ u ∈ T := by
                        rw [mem_swapAdj]; simp [sw, hswu]
                      have hr1 : rankIn (swapAdj k T) u = rankIn T u := by
                        unfold rankIn
                        refine Finset.card_bij (fun v _ => sw v)
                          (fun v hv => by
                            obtain ⟨hvT, hvu⟩ := Finset.mem_filter.mp hv
                            refine Finset.mem_filter.mpr ⟨(mem_swapAdj k T v).mp hvT, ?_⟩
                            by_cases hv1 : v = k.castSucc
                            · subst hv1; simp only [sw, Equiv.swap_apply_left]
                              exact Fin.lt_def.mpr (by
                                have : k.val < u.val := Fin.lt_def.mp hvu
                                have : u.val ≠ k.val + 1 := fun h => hu2 (Fin.ext h)
                                simp only [Fin.val_succ]; omega)
                            · by_cases hv2 : v = k.succ
                              · subst hv2; simp only [sw, Equiv.swap_apply_right]
                                exact lt_trans Fin.castSucc_lt_succ hvu
                              · rwa [Equiv.swap_apply_of_ne_of_ne hv1 hv2])
                          (fun _ _ _ _ h => sw.injective h)
                          (fun w hw => by
                            obtain ⟨hwT, hwu⟩ := Finset.mem_filter.mp hw
                            refine ⟨sw w, Finset.mem_filter.mpr
                              ⟨by rw [mem_swapAdj]; simpa [sw] using hwT, ?_⟩,
                              Equiv.swap_apply_self _ _ w⟩
                            by_cases hw1 : w = k.castSucc
                            · subst hw1; simp only [sw, Equiv.swap_apply_left]
                              exact Fin.lt_def.mpr (by
                                have : k.val < u.val := Fin.lt_def.mp hwu
                                have : u.val ≠ k.val + 1 := fun h => hu2 (Fin.ext h)
                                simp only [Fin.val_succ]; omega)
                            · by_cases hw2 : w = k.succ
                              · subst hw2; simp only [sw, Equiv.swap_apply_right]
                                exact lt_trans Fin.castSucc_lt_succ hwu
                              · rwa [Equiv.swap_apply_of_ne_of_ne hw1 hw2])
                      have hr2 : rankIn (swapAdj k T)ᶜ u = rankIn Tᶜ u := by
                        have := rankIn_add_compl (swapAdj k T) u
                        have := rankIn_add_compl T u
                        omega
                      simp only [mT, hmem, hr1, hr2]
                    split_ifs with hlt heq
                    · exact hfix_mT j.castSucc
                        (fun h => (ne_of_lt hlt) (Fin.castSucc_inj.mp h))
                        (fun h => by have := congrArg Fin.val h; simp at this; omega)
                    · -- `j = k`: `gB * gA = gA * gB` by `hcomm`!
                      have hm1 : k.castSucc ∉ swapAdj k T := by simp [mem_swapAdj, h2]
                      have hm2 : k.succ ∈ swapAdj k T := by simp [mem_swapAdj, h1]
                      have hrA_eq : rankIn (swapAdj k T) k.succ = rankIn T k.castSucc := by
                        unfold rankIn
                        refine Finset.card_bij (fun v _ => v)
                          (fun v hv => by
                            obtain ⟨hvT, hvs⟩ := Finset.mem_filter.mp hv
                            have hvk : v ≠ k.castSucc := fun h => hm1 (h ▸ hvT)
                            have hvne : v ≠ k.succ := ne_of_lt hvs
                            have hlt' : v < k.castSucc := Fin.lt_def.mpr (by
                              have : v.val < k.val + 1 := Fin.lt_def.mp hvs
                              have : v.val ≠ k.val := fun h => hvk (Fin.ext h)
                              simp only [Fin.val_castSucc]; omega)
                            have hvT' : v ∈ T := by
                              have := (mem_swapAdj k T v).mp hvT
                              rwa [Equiv.swap_apply_of_ne_of_ne hvk hvne] at this
                            exact Finset.mem_filter.mpr ⟨hvT', hlt'⟩)
                          (fun _ _ _ _ h => h)
                          (fun v hv => by
                            obtain ⟨hvT, hvk⟩ := Finset.mem_filter.mp hv
                            have hne1 : v ≠ k.castSucc := ne_of_lt hvk
                            have hne2 : v ≠ k.succ :=
                              ne_of_lt (lt_trans hvk Fin.castSucc_lt_succ)
                            refine ⟨v, Finset.mem_filter.mpr ⟨?_,
                              lt_trans hvk Fin.castSucc_lt_succ⟩, rfl⟩
                            rw [mem_swapAdj, Equiv.swap_apply_of_ne_of_ne hne1 hne2]; exact hvT)
                      have hrB_eq : rankIn (swapAdj k T)ᶜ k.castSucc = rankIn Tᶜ k.succ := by
                        have hA1 := rankIn_add_compl (swapAdj k T) k.castSucc
                        have hA2 := rankIn_add_compl T k.succ
                        have hrA0 : rankIn (swapAdj k T) k.castSucc = rankIn T k.castSucc := by
                          rw [← hrA_eq]; unfold rankIn; congr 1; ext v
                          simp only [Finset.mem_filter]
                          exact and_congr_right fun hv =>
                            ⟨fun h => lt_trans h Fin.castSucc_lt_succ, fun h =>
                              Fin.lt_def.mpr (by
                                have hvk : v ≠ k.castSucc := fun he => hm1 (he ▸ hv)
                                have : v.val < k.val + 1 := Fin.lt_def.mp h
                                have : v.val ≠ k.val := fun he => hvk (Fin.ext he)
                                simp only [Fin.val_castSucc]; omega)⟩
                        have hrA1 : rankIn T k.succ = rankIn T k.castSucc + 1 := by
                          unfold rankIn
                          have hset : T.filter (fun v => v < k.succ) =
                              insert k.castSucc (T.filter fun v => v < k.castSucc) := by
                            ext v
                            simp only [Finset.mem_filter, Finset.mem_insert, Fin.lt_def,
                              Fin.val_succ, Fin.val_castSucc]
                            by_cases hvk : v = k.castSucc
                            · subst hvk; simp [h1]
                            · simp only [hvk, false_or]
                              have : v.val ≠ k.val := fun he => hvk (Fin.ext he)
                              exact and_congr_right fun _ => by omega
                          rw [hset, Finset.card_insert_of_notMem (by simp)]
                        simp only [Fin.val_castSucc, Fin.val_succ] at hA1 hA2; omega
                      have hltA : rankIn T k.castSucc < a' + 1 := hc ▸ rankIn_lt_card h1
                      have hltB : rankIn Tᶜ k.succ < b' + 1 :=
                        hcc ▸ rankIn_lt_card (Finset.mem_compl.mpr h2)
                      simp only [mT, h1, h2, hm1, hm2, hrA_eq, hrB_eq, hltA, hltB, ↓reduceDIte]
                      exact (hcomm _ _).symm
                    · have hgt : k < j := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm heq)
                      exact hfix_mT j.succ
                        (fun h => by have := congrArg Fin.val h; simp at this; omega)
                        (fun h => (ne_of_gt hgt) (Fin.succ_injective _ h))
                  rw [hft, shuffleInv_swapAdj k T h1 h2]
                  have hsgn : -((-1 : R) ^ shuffleInv T * (-1 : R) ^ (k.val + 1)) =
                      (-1 : R) ^ (shuffleInv T + 1) * (-1 : R) ^ (k.val + 1) :=
                        by rw [pow_succ]; ring
                  simp only [singleChain, ← Finsupp.single_neg, hsgn])
            rw [hbij, Finset.sum_neg_distrib, add_neg_cancel]
          rw [hmixed, add_zero]
          have hsame : ShN.filter (fun T => k.castSucc ∈ T ↔ k.succ ∈ T) =
              ShN.filter (fun T => k.castSucc ∈ T ∧ k.succ ∈ T) ∪
              ShN.filter (fun T => k.castSucc ∉ T ∧ k.succ ∉ T) := by
            ext T; simp only [Finset.mem_filter, Finset.mem_union]; tauto
          have hdj : Disjoint (ShN.filter (fun T => k.castSucc ∈ T ∧ k.succ ∈ T))
              (ShN.filter (fun T => k.castSucc ∉ T ∧ k.succ ∉ T)) :=
            Finset.disjoint_left.mpr fun T h1 h2 =>
              (Finset.mem_filter.mp h2).2.1 (Finset.mem_filter.mp h1).2.1
          rw [hsame, Finset.sum_union hdj]
        simp_rw [hsplit_k, Finset.sum_add_distrib]
        congr 1
        · -- Both `k.castSucc, k.succ ∈ T`: bijection `(k, T) ↔ (S ∈ ShA, k ∈ S)`
          simp_rw [Finset.smul_sum]
          rw [Finset.sum_comm (t := ShA)]
          have hrk_bij : ∀ (S : Finset (Fin Ntot)) (hS : S ∈ ShA),
              (∑ i : Fin a', ((-1 : R) ^ (i.val + 1)) •
                singleChain (mTA (faceTuple i gA) S) ((-1 : R) ^ shuffleInv S)) =
              ∑ k ∈ S.attach, ((-1 : R) ^ (rankIn S k.1 + 1)) •
                singleChain (mTA (faceTuple ⟨rankIn S k.1,
                  Nat.lt_of_lt_of_eq (rankIn_lt_card k.2) (Finset.mem_filter.mp hS).2⟩ gA) S)
                  ((-1 : R) ^ shuffleInv S) := fun S hS => by
            have hc : S.card = a' := (Finset.mem_filter.mp hS).2
            symm
            refine Finset.sum_bij
              (fun k _ => ⟨rankIn S k.1, hc ▸ rankIn_lt_card k.2⟩)
              (fun _ _ => Finset.mem_univ _)
              (fun k₁ _ k₂ _ heq => by
                have hv : rankIn S k₁.1 = rankIn S k₂.1 := congrArg Fin.val heq
                by_contra hne
                rcases lt_or_gt_of_ne (Subtype.coe_ne_coe.mpr hne) with hlt | hlt
                · have : rankIn S k₁.1 < rankIn S k₂.1 := Finset.card_lt_card
                    ⟨fun u hu => Finset.mem_filter.mpr
                      ⟨(Finset.mem_filter.mp hu).1, lt_trans (Finset.mem_filter.mp hu).2 hlt⟩,
                      fun hs => (lt_irrefl k₁.1)
                        (Finset.mem_filter.mp (hs (Finset.mem_filter.mpr ⟨k₁.2, hlt⟩))).2⟩
                  omega
                · have : rankIn S k₂.1 < rankIn S k₁.1 := Finset.card_lt_card
                    ⟨fun u hu => Finset.mem_filter.mpr
                      ⟨(Finset.mem_filter.mp hu).1, lt_trans (Finset.mem_filter.mp hu).2 hlt⟩,
                      fun hs => (lt_irrefl k₂.1)
                        (Finset.mem_filter.mp (hs (Finset.mem_filter.mpr ⟨k₂.2, hlt⟩))).2⟩
                  omega)
              (fun i _ => by
                have hInj : Function.Injective (fun k : {x // x ∈ S} =>
                    (⟨rankIn S k.1, hc ▸ rankIn_lt_card k.2⟩ : Fin a')) := by
                  intro k₁ k₂ heq
                  have hv : rankIn S k₁.1 = rankIn S k₂.1 := congrArg Fin.val heq
                  by_contra hne
                  rcases lt_or_gt_of_ne (Subtype.coe_ne_coe.mpr hne) with hlt | hlt
                  · have : rankIn S k₁.1 < rankIn S k₂.1 := Finset.card_lt_card
                      ⟨fun u hu => Finset.mem_filter.mpr
                        ⟨(Finset.mem_filter.mp hu).1, lt_trans (Finset.mem_filter.mp hu).2 hlt⟩,
                        fun hs => (lt_irrefl k₁.1)
                          (Finset.mem_filter.mp (hs (Finset.mem_filter.mpr ⟨k₁.2, hlt⟩))).2⟩
                    omega
                  · have : rankIn S k₂.1 < rankIn S k₁.1 := Finset.card_lt_card
                      ⟨fun u hu => Finset.mem_filter.mpr
                        ⟨(Finset.mem_filter.mp hu).1, lt_trans (Finset.mem_filter.mp hu).2 hlt⟩,
                        fun hs => (lt_irrefl k₂.1)
                          (Finset.mem_filter.mp (hs (Finset.mem_filter.mpr ⟨k₂.2, hlt⟩))).2⟩
                    omega
                have hcard_eq : Fintype.card {x // x ∈ S} = Fintype.card (Fin a') := by
                  rw [Fintype.card_coe, Fintype.card_fin, hc]
                obtain ⟨k, rfl⟩ := (Finite.injective_iff_surjective_of_equiv
                  (Fintype.equivOfCardEq hcard_eq)).mp hInj i
                exact ⟨k, Finset.mem_univ k, rfl⟩)
              (fun k _ => rfl)
          let termA : Finset (Fin Ntot) → Fin Ntot → Chain G R Ntot := fun S k =>
            if hk : rankIn S k < a' then
              ((-1 : R) ^ (rankIn S k + 1)) •
                singleChain (mTA (faceTuple ⟨rankIn S k, hk⟩ gA) S) ((-1 : R) ^ shuffleInv S)
            else 0
          have hcbA : ∀ S ∈ ShA, (∑ k ∈ S.attach, termA S k.1) =
              ∑ i : Fin a', (-1 : R) ^ (i.val + 1) •
                singleChain (mTA (faceTuple i gA) S) ((-1 : R) ^ shuffleInv S) := fun S hS => by
            refine (Finset.sum_congr rfl fun k _ => ?_).trans (hrk_bij S hS).symm
            exact dif_pos (Nat.lt_of_lt_of_eq (rankIn_lt_card k.2) (Finset.mem_filter.mp hS).2)
          refine Eq.trans (Finset.sum_sigma' _ _ _) ?_
          refine Eq.trans ?_ (Finset.sum_congr rfl hcbA)
          refine Eq.trans ?_ (Finset.sum_sigma' ShA (fun S => S.attach) (fun S k => termA S
            k.1)).symm
          symm
          refine Finset.sum_bij
            (fun q _ => ⟨q.2.1, liftAt q.2.1.succ true q.1⟩)
            (fun q hq => by
              obtain ⟨hSs, _⟩ := Finset.mem_sigma.mp hq
              have hc : q.1.card = a' := (Finset.mem_filter.mp hSs).2
              refine Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨?_, ?_, ?_⟩⟩
              · simp only [ShN, Finset.mem_filter, Finset.mem_univ, true_and]
                change (insert q.2.1.succ (Finset.image q.2.1.succ.succAbove q.1)).card = a' + 1
                rw [Finset.card_insert_of_notMem (liftAt_not_mem_image _ _),
                  Finset.card_image_of_injective _ Fin.succAbove_right_injective, hc]
              · simp only [liftAt, ↓reduceIte, Finset.mem_insert, Finset.mem_image]
                exact Or.inr ⟨q.2.1, q.2.2,
                  Fin.succAbove_of_castSucc_lt _ _ Fin.castSucc_lt_succ⟩
              · simp [liftAt])
            (fun q₁ _ q₂ _ heq => by
              have hk : q₁.2.1 = q₂.2.1 := congrArg Sigma.fst heq
              have hT : liftAt q₁.2.1.succ true q₁.1 = liftAt q₂.2.1.succ true q₂.1 :=
                eq_of_heq (Sigma.mk.inj_iff.mp heq).2
              rw [hk] at hT
              have hS : q₁.1 = q₂.1 := by
                simpa [dropAt_liftAt] using congrArg (dropAt q₂.2.1.succ) hT
              cases q₁ with | mk S₁ k₁ =>
              cases q₂ with | mk S₂ k₂ =>
              dsimp at hS hk; subst hS; congr 1; exact Subtype.ext hk)
            (fun p hp => by
              obtain ⟨_, hTp⟩ := Finset.mem_sigma.mp hp
              obtain ⟨hTs, h1, h2⟩ := Finset.mem_filter.mp hTp
              let S := dropAt p.1.succ p.2
              have hc : S.card = a' := by
                have h1c : S.card + 1 = p.2.card := card_dropAt_of_mem h2
                have h2c : p.2.card = a' + 1 := (Finset.mem_filter.mp hTs).2
                omega
              have hkS : p.1 ∈ S := by
                rw [mem_dropAt, Fin.succAbove_of_castSucc_lt _ _ Fin.castSucc_lt_succ]
                exact h1
              refine ⟨⟨S, ⟨p.1, hkS⟩⟩, Finset.mem_sigma.mpr
                ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩, Finset.mem_univ _⟩, ?_⟩
              refine Sigma.ext rfl (heq_of_eq ?_)
              simpa [S, if_pos h2] using liftAt_dropAt p.1.succ p.2)
            (fun q hq => by
              obtain ⟨hSs, _⟩ := Finset.mem_sigma.mp hq
              let S := q.1
              let k := q.2.1
              have hkS : k ∈ S := q.2.2
              have hc : S.card = a' := (Finset.mem_filter.mp hSs).2
              have hsc : Sᶜ.card = b' + 1 := by
                rw [Finset.card_compl, Fintype.card_fin, hc]; dsimp [Ntot]; omega
              let T := liftAt k.succ true S
              have h2 : k.succ ∈ T := by simp [T, liftAt]
              have h1 : k.castSucc ∈ T := by
                simp only [T, liftAt, ↓reduceIte, Finset.mem_insert, Finset.mem_image]
                exact Or.inr ⟨k, hkS, Fin.succAbove_of_castSucc_lt _ _ Fin.castSucc_lt_succ⟩
              have hd : dropAt k.succ T = S := dropAt_liftAt k.succ true S
              have hdc : dropAt k.succ Tᶜ = Sᶜ := by rw [dropAt_compl, hd]
              dsimp only [termA]
              rw [dif_pos (Nat.lt_of_lt_of_eq (rankIn_lt_card hkS) hc),
                singleChain, Finsupp.smul_single, smul_eq_mul, singleChain]
              congr 1
              · -- Tuple equality `mTA (faceTuple i gA) S = faceTuple k (mT T)`
                funext j
                have hmem_sa : k.succ.succAbove j ∈ T ↔ j ∈ S := by
                  rw [← hd, mem_dropAt]
                have hrA_sa : rankIn T (k.succ.succAbove j) =
                    rankIn S j + (if k < j then 1 else 0) := by
                  have := rankIn_succAbove k.succ T j
                  rw [hd] at this
                  have hiff : k.succ < k.succ.succAbove j ↔ k < j := by
                    by_cases hlt : k < j
                    · have hge := Fin.succ_le_castSucc_iff.mpr hlt
                      rw [Fin.succAbove_of_le_castSucc _ _ hge]
                      exact ⟨fun _ => hlt,
                        fun _ => Fin.lt_def.mpr (by
                          have :=
                            Fin.lt_def.mp hlt; simp only [Fin.val_succ]; omega)⟩
                    · have hcs : j.castSucc < k.succ :=
                        Fin.lt_def.mpr (by
                          have : j.val ≤ k.val :=
                            Fin.le_def.mp (le_of_not_gt hlt); simp only [Fin.val_succ,
                              Fin.val_castSucc]; omega)
                      rw [Fin.succAbove_of_castSucc_lt _ _ hcs]
                      exact ⟨fun h => absurd (lt_trans hcs h) (lt_irrefl _),
                        fun h => absurd h hlt⟩
                  simpa [h2, hiff] using this
                have hrB_sa : rankIn Tᶜ (k.succ.succAbove j) = rankIn Sᶜ j := by
                  have := rankIn_succAbove k.succ Tᶜ j
                  simpa [h2, hdc] using this
                by_cases hlt : j < k
                · have hsa : k.succ.succAbove j = j.castSucc :=
                    Fin.succAbove_of_castSucc_lt _ _
                      (lt_trans (Fin.castSucc_lt_castSucc_iff.mpr hlt) Fin.castSucc_lt_succ)
                  have hnkj : ¬ (k < j) := not_lt_of_gt hlt
                  change mTA (faceTuple ⟨rankIn S k, _⟩ gA) S j = faceTuple k (mT T) j
                  rw [faceTuple, if_pos hlt, ← hsa]
                  by_cases hjS : j ∈ S
                  · have hltA : rankIn S j < a' := Nat.lt_of_lt_of_eq (rankIn_lt_card hjS) hc
                    have hrk_lt : (⟨rankIn S j, hltA⟩ : Fin a') < ⟨rankIn S k,
                      Nat.lt_of_lt_of_eq (rankIn_lt_card hkS) hc⟩ :=
                      Fin.lt_def.mpr (Finset.card_lt_card
                        ⟨fun u hu => Finset.mem_filter.mpr
                          ⟨(Finset.mem_filter.mp hu).1, lt_trans (Finset.mem_filter.mp hu).2 hlt⟩,
                          fun hs => (lt_irrefl j)
                            (Finset.mem_filter.mp (hs (Finset.mem_filter.mpr ⟨hjS, hlt⟩))).2⟩)
                    have hr0 : rankIn T (k.succ.succAbove j) = rankIn S j := by simp [hrA_sa, hnkj]
                    simp only [mTA, mT, if_pos hjS, if_pos (hmem_sa.mpr hjS), dif_pos hltA, hr0,
                      dif_pos (Nat.lt_succ_of_lt hltA)]
                    rw [faceTuple, if_pos hrk_lt]; rfl
                  · have hltB : rankIn Sᶜ j < b' + 1 :=
                      Nat.lt_of_lt_of_eq (rankIn_lt_card (Finset.mem_compl.mpr hjS)) hsc
                    simp only [mTA, mT, if_neg hjS, if_neg (hmem_sa.not.mpr hjS), hrB_sa,
                      dif_pos hltB]
                · by_cases heq : j = k
                  · subst heq
                    have hsa : k.succ.succAbove k = k.castSucc :=
                      Fin.succAbove_of_castSucc_lt _ _ Fin.castSucc_lt_succ
                    have hltA : rankIn S k < a' := hc ▸ rankIn_lt_card hkS
                    have hrk_cs : rankIn T k.castSucc = rankIn S k := by
                      simpa [hsa] using hrA_sa
                    have hrk_s : rankIn T k.succ = rankIn S k + 1 := by
                      unfold rankIn
                      have hset : T.filter (fun v => v < k.succ) =
                          insert k.castSucc (T.filter fun v => v < k.castSucc) := by
                        ext v; simp only [Finset.mem_filter, Finset.mem_insert, Fin.lt_def,
                          Fin.val_succ, Fin.val_castSucc]
                        by_cases hv : v = k.castSucc
                        · subst hv; simp [h1]
                        · have : v.val ≠ k.val := fun he => hv (Fin.ext he)
                          simp only [hv, false_or]; exact and_congr_right fun _ => by omega
                      rw [hset, Finset.card_insert_of_notMem (by simp)];
                        exact congrArg (· + 1) hrk_cs
                    change mTA (faceTuple ⟨rankIn S k, _⟩ gA) S k = faceTuple k (mT T) k
                    simp only [mTA, if_pos hkS, dif_pos hltA]
                    rw [faceTuple, if_neg (lt_irrefl _), if_pos rfl,
                      faceTuple, if_neg (lt_irrefl _), if_pos rfl]
                    simp only [mT, if_pos h1, if_pos h2, hrk_cs, hrk_s,
                      dif_pos (Nat.lt_succ_of_lt hltA), dif_pos (Nat.succ_lt_succ hltA)]; rfl
                  · have hgt : k < j := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm heq)
                    have hsa : k.succ.succAbove j = j.succ :=
                      Fin.succAbove_of_le_castSucc _ _ (Fin.succ_le_castSucc_iff.mpr hgt)
                    change mTA (faceTuple ⟨rankIn S k, _⟩ gA) S j = faceTuple k (mT T) j
                    rw [faceTuple, if_neg hlt, if_neg heq, ← hsa]
                    by_cases hjS : j ∈ S
                    · have hltA : rankIn S j < a' := Nat.lt_of_lt_of_eq (rankIn_lt_card hjS) hc
                      have hrk_gt : rankIn S k < rankIn S j := Finset.card_lt_card
                        ⟨fun u hu => Finset.mem_filter.mpr
                          ⟨(Finset.mem_filter.mp hu).1, lt_trans (Finset.mem_filter.mp hu).2 hgt⟩,
                          fun hs => (lt_irrefl k)
                            (Finset.mem_filter.mp (hs (Finset.mem_filter.mpr ⟨hkS, hgt⟩))).2⟩
                      have h1' : ¬ ((⟨rankIn S j, hltA⟩ : Fin a') < ⟨rankIn S k,
                        Nat.lt_of_lt_of_eq (rankIn_lt_card hkS) hc⟩) :=
                        not_lt_of_gt (Fin.lt_def.mpr hrk_gt)
                      have h2' : (⟨rankIn S j, hltA⟩ : Fin a') ≠ ⟨rankIn S k,
                        Nat.lt_of_lt_of_eq (rankIn_lt_card hkS) hc⟩ :=
                        fun h => (ne_of_gt hrk_gt) (congrArg Fin.val h)
                      have hr1 : rankIn T (k.succ.succAbove j) = rankIn S j + 1 :=
                        by simp [hrA_sa, hgt]
                      simp only [mTA, mT, if_pos hjS, if_pos (hmem_sa.mpr hjS), dif_pos hltA, hr1,
                        dif_pos (Nat.succ_lt_succ hltA)]
                      rw [faceTuple, if_neg h1', if_neg h2']; rfl
                    · have hltB : rankIn Sᶜ j < b' + 1 :=
                        Nat.lt_of_lt_of_eq (rankIn_lt_card (Finset.mem_compl.mpr hjS)) hsc
                      simp only [mTA, mT, if_neg hjS, if_neg (hmem_sa.not.mpr hjS), hrB_sa,
                        dif_pos hltB]
              · -- Sign equality: `(-1)^(rk + 1) * (-1)^(inv S) = (-1)^(inv T) * (-1)^(k + 1)`
                have hinv := shuffleInv_drop_succ_both_mem k T h1 h2
                rw [hd] at hinv
                have hrk_s : rankIn T k.succ + rankIn Tᶜ k.succ = k.val + 1 :=
                  rankIn_add_compl T k.succ
                have hrk_A : rankIn T k.succ = rankIn S k + 1 := by
                  have hsa : k.succ.succAbove k = k.castSucc :=
                    Fin.succAbove_of_castSucc_lt _ _ Fin.castSucc_lt_succ
                  have hr0 : rankIn T k.castSucc = rankIn S k := by
                    have := rankIn_succAbove k.succ T k
                    rw [hd, hsa] at this
                    simpa [h2, show ¬ (k.succ < k.castSucc) from
                      not_lt_of_gt Fin.castSucc_lt_succ] using this
                  unfold rankIn
                  have hset : T.filter (fun v => v < k.succ) =
                      insert k.castSucc (T.filter fun v => v < k.castSucc) := by
                    ext v; simp only [Finset.mem_filter, Finset.mem_insert, Fin.lt_def,
                      Fin.val_succ, Fin.val_castSucc]
                    by_cases hv : v = k.castSucc
                    · subst hv; simp [h1]
                    · have : v.val ≠ k.val := fun he => hv (Fin.ext he)
                      simp only [hv, false_or]; exact and_congr_right fun _ => by omega
                  rw [hset, Finset.card_insert_of_notMem (by simp)]; exact congrArg (· + 1) hr0
                have hexp : shuffleInv T + (k.val + 1) =
                    (rankIn S k + 1) + shuffleInv S + 2 * rankIn Tᶜ k.succ := by omega
                symm
                calc (-1 : R) ^ shuffleInv T * (-1 : R) ^ (k.val + 1)
                    = (-1 : R) ^ (shuffleInv T + (k.val + 1)) := (pow_add _ _ _).symm
                  _ = (-1 : R) ^ ((rankIn S k + 1 + shuffleInv S) + 2 * rankIn Tᶜ k.succ) :=
                      congrArg _ hexp
                  _ = (-1 : R) ^ (rankIn S k + 1) * (-1 : R) ^ shuffleInv S := by
                      rw [pow_add, pow_mul, neg_one_sq, one_pow, mul_one, pow_add])
        · -- Both `k.castSucc, k.succ ∉ T`: bijection `(k, T) ↔ (S ∈ ShB, k ∈ Sᶜ)`
          simp_rw [Finset.smul_sum]
          rw [Finset.sum_comm (t := ShB)]
          have hrk_bijB : ∀ (S : Finset (Fin Ntot)) (hS : S ∈ ShB),
              (∑ j : Fin b', ((-1 : R) ^ (a' + 1) * (-1 : R) ^ (j.val + 1)) •
                singleChain (mTB (faceTuple j gB) S) ((-1 : R) ^ shuffleInv S)) =
              ∑ k ∈ Sᶜ.attach,
                ((-1 : R) ^ (a' + 1) * (-1 : R) ^ (rankIn Sᶜ k.1 + 1)) •
                  singleChain (mTB (faceTuple ⟨rankIn Sᶜ k.1, by
                    have hsc : Sᶜ.card = b' := by
                      rw [Finset.card_compl, Fintype.card_fin, (Finset.mem_filter.mp hS).2]
                      dsimp [Ntot]; omega
                    exact hsc ▸ rankIn_lt_card k.2⟩ gB) S)
                    ((-1 : R) ^ shuffleInv S) := fun S hS => by
            have hsc : Sᶜ.card = b' := by
              rw [Finset.card_compl, Fintype.card_fin, (Finset.mem_filter.mp hS).2]
              dsimp [Ntot]; omega
            have hInj : Function.Injective (fun k : {x // x ∈ Sᶜ} =>
                (⟨rankIn Sᶜ k.1, hsc ▸ rankIn_lt_card k.2⟩ : Fin b')) := by
              intro k₁ k₂ heq
              have hv : rankIn Sᶜ k₁.1 = rankIn Sᶜ k₂.1 := congrArg Fin.val heq
              by_contra hne
              rcases lt_or_gt_of_ne (Subtype.coe_ne_coe.mpr hne) with hlt | hlt
              · have : rankIn Sᶜ k₁.1 < rankIn Sᶜ k₂.1 := Finset.card_lt_card
                  ⟨fun u hu => Finset.mem_filter.mpr
                    ⟨(Finset.mem_filter.mp hu).1, lt_trans (Finset.mem_filter.mp hu).2 hlt⟩,
                    fun hs => (lt_irrefl k₁.1)
                      (Finset.mem_filter.mp (hs (Finset.mem_filter.mpr ⟨k₁.2, hlt⟩))).2⟩
                omega
              · have : rankIn Sᶜ k₂.1 < rankIn Sᶜ k₁.1 := Finset.card_lt_card
                  ⟨fun u hu => Finset.mem_filter.mpr
                    ⟨(Finset.mem_filter.mp hu).1, lt_trans (Finset.mem_filter.mp hu).2 hlt⟩,
                    fun hs => (lt_irrefl k₂.1)
                      (Finset.mem_filter.mp (hs (Finset.mem_filter.mpr ⟨k₂.2, hlt⟩))).2⟩
                omega
            symm
            refine Finset.sum_bij
              (fun k _ => ⟨rankIn Sᶜ k.1, hsc ▸ rankIn_lt_card k.2⟩)
              (fun _ _ => Finset.mem_univ _)
              (fun _ _ _ _ h => hInj h)
              (fun j _ => by
                have hce : Fintype.card {x // x ∈ Sᶜ} = Fintype.card (Fin b') := by
                  rw [Fintype.card_coe, Fintype.card_fin, hsc]
                obtain ⟨k, rfl⟩ := (Finite.injective_iff_surjective_of_equiv
                  (Fintype.equivOfCardEq hce)).mp hInj j
                exact ⟨k, Finset.mem_univ k, rfl⟩)
              (fun _ _ => rfl)
          let termB : Finset (Fin Ntot) → Fin Ntot → Chain G R Ntot := fun S k =>
            if hk : rankIn Sᶜ k < b' then
              ((-1 : R) ^ (a' + 1) * (-1 : R) ^ (rankIn Sᶜ k + 1)) •
                singleChain (mTB (faceTuple ⟨rankIn Sᶜ k, hk⟩ gB) S) ((-1 : R) ^ shuffleInv S)
            else 0
          have hcbB : ∀ S ∈ ShB, (∑ k ∈ Sᶜ.attach, termB S k.1) =
              ∑ j : Fin b', ((-1 : R) ^ (a' + 1) * (-1 : R) ^ (j.val + 1)) •
                singleChain (mTB (faceTuple j gB) S) ((-1 : R) ^ shuffleInv S) := fun S hS => by
            have hsc : Sᶜ.card = b' := by
              rw [Finset.card_compl, Fintype.card_fin, (Finset.mem_filter.mp hS).2]
              dsimp [Ntot]; omega
            refine (Finset.sum_congr rfl fun k _ => ?_).trans (hrk_bijB S hS).symm
            exact dif_pos (Nat.lt_of_lt_of_eq (rankIn_lt_card k.2) hsc)
          refine Eq.trans (Finset.sum_sigma' _ _ _) ?_
          refine Eq.trans ?_ (Finset.sum_congr rfl hcbB)
          refine Eq.trans ?_ (Finset.sum_sigma' ShB (fun S => Sᶜ.attach) (fun S k => termB S
            k.1)).symm
          symm
          refine Finset.sum_bij
            (fun q _ => ⟨q.2.1, liftAt q.2.1.succ false q.1⟩)
            (fun q hq => by
              obtain ⟨hSs, _⟩ := Finset.mem_sigma.mp hq
              have hc : q.1.card = a' + 1 := (Finset.mem_filter.mp hSs).2
              have hk : q.2.1 ∉ q.1 := Finset.mem_compl.mp q.2.2
              refine Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨?_, ?_, ?_⟩⟩
              · simp only [ShN, Finset.mem_filter, Finset.mem_univ, true_and]
                change (Finset.image q.2.1.succ.succAbove q.1).card = a' + 1
                rw [Finset.card_image_of_injective _ Fin.succAbove_right_injective, hc]
              · simp only [liftAt, Bool.false_eq_true, ↓reduceIte, Finset.mem_image,
                  not_exists, not_and]
                intro j hj heq
                have hsa : q.2.1.succ.succAbove q.2.1 = q.2.1.castSucc :=
                  Fin.succAbove_of_castSucc_lt _ _ Fin.castSucc_lt_succ
                have hjk : j = q.2.1 := Fin.succAbove_right_injective (heq.trans hsa.symm)
                exact hk (hjk ▸ hj)
              · exact liftAt_not_mem_image _ _)
            (fun q₁ _ q₂ _ heq => by
              have hk : q₁.2.1 = q₂.2.1 := congrArg Sigma.fst heq
              have hT : liftAt q₁.2.1.succ false q₁.1 = liftAt q₂.2.1.succ false q₂.1 :=
                eq_of_heq (Sigma.mk.inj_iff.mp heq).2
              rw [hk] at hT
              have hS : q₁.1 = q₂.1 := by
                simpa [dropAt_liftAt] using congrArg (dropAt q₂.2.1.succ) hT
              cases q₁ with | mk S₁ k₁ =>
              cases q₂ with | mk S₂ k₂ =>
              dsimp at hS hk; subst hS; congr 1; exact Subtype.ext hk)
            (fun p hp => by
              obtain ⟨_, hTp⟩ := Finset.mem_sigma.mp hp
              obtain ⟨hTs, h1, h2⟩ := Finset.mem_filter.mp hTp
              let S := dropAt p.1.succ p.2
              have hc : S.card = a' + 1 := by
                rw [card_dropAt_of_not_mem h2]; exact (Finset.mem_filter.mp hTs).2
              have hkS : p.1 ∈ Sᶜ := by
                rw [Finset.mem_compl, mem_dropAt,
                  Fin.succAbove_of_castSucc_lt _ _ Fin.castSucc_lt_succ]
                exact h1
              refine ⟨⟨S, ⟨p.1, hkS⟩⟩, Finset.mem_sigma.mpr
                ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩, Finset.mem_univ _⟩, ?_⟩
              refine Sigma.ext rfl (heq_of_eq ?_)
              simpa [S, if_neg h2] using liftAt_dropAt p.1.succ p.2)
            (fun q hq => by
              obtain ⟨hSs, _⟩ := Finset.mem_sigma.mp hq
              let S := q.1
              let k := q.2.1
              have hkSc : k ∈ Sᶜ := q.2.2
              have hnkS : k ∉ S := Finset.mem_compl.mp hkSc
              have hc : S.card = a' + 1 := (Finset.mem_filter.mp hSs).2
              have hsc : Sᶜ.card = b' := by
                rw [Finset.card_compl, Fintype.card_fin, hc]; dsimp [Ntot]; omega
              let T := liftAt k.succ false S
              have h2 : k.succ ∉ T := liftAt_not_mem_image k.succ S
              have hd : dropAt k.succ T = S := dropAt_liftAt k.succ false S
              have hdc : dropAt k.succ Tᶜ = Sᶜ := by rw [dropAt_compl, hd]
              have h1 : k.castSucc ∉ T := by
                have hsa : k.succ.succAbove k = k.castSucc :=
                  Fin.succAbove_of_castSucc_lt _ _ Fin.castSucc_lt_succ
                rw [← hsa, ← mem_dropAt, hd]; exact hnkS
              dsimp only [termB]
              rw [dif_pos (Nat.lt_of_lt_of_eq (rankIn_lt_card hkSc) hsc),
                singleChain, Finsupp.smul_single, smul_eq_mul, singleChain]
              congr 1
              · funext j
                have hmem_sa : k.succ.succAbove j ∈ T ↔ j ∈ S := by rw [← hd, mem_dropAt]
                have hiff_kj : k.succ < k.succ.succAbove j ↔ k < j := by
                  by_cases hlt : k < j
                  · have hge := Fin.succ_le_castSucc_iff.mpr hlt
                    rw [Fin.succAbove_of_le_castSucc _ _ hge]
                    exact ⟨fun _ => hlt,
                      fun _ => Fin.lt_def.mpr (by
                        have :=
                          Fin.lt_def.mp hlt; simp only [Fin.val_succ]; omega)⟩
                  · have hcs : j.castSucc < k.succ :=
                      Fin.lt_def.mpr (by
                        have : j.val ≤ k.val :=
                          Fin.le_def.mp (le_of_not_gt hlt); simp only [Fin.val_succ,
                            Fin.val_castSucc]; omega)
                    rw [Fin.succAbove_of_castSucc_lt _ _ hcs]
                    exact ⟨fun h => absurd (lt_trans hcs h) (lt_irrefl _),
                      fun h => absurd h hlt⟩
                have hrA_sa : rankIn T (k.succ.succAbove j) = rankIn S j := by
                  have := rankIn_succAbove k.succ T j
                  simpa [h2, hd] using this
                have hrB_sa : rankIn Tᶜ (k.succ.succAbove j) =
                    rankIn Sᶜ j + (if k < j then 1 else 0) := by
                  have := rankIn_succAbove k.succ Tᶜ j
                  simpa [h2, hdc, hiff_kj] using this
                by_cases hlt : j < k
                · have hsa : k.succ.succAbove j = j.castSucc :=
                    Fin.succAbove_of_castSucc_lt _ _
                      (lt_trans (Fin.castSucc_lt_castSucc_iff.mpr hlt) Fin.castSucc_lt_succ)
                  have hnkj : ¬ (k < j) := not_lt_of_gt hlt
                  change mTB (faceTuple ⟨rankIn Sᶜ k, _⟩ gB) S j = faceTuple k (mT T) j
                  rw [faceTuple, if_pos hlt, ← hsa]
                  by_cases hjS : j ∈ S
                  · have hltA : rankIn S j < a' + 1 := Nat.lt_of_lt_of_eq (rankIn_lt_card hjS) hc
                    simp only [mTB, mT, if_pos hjS, if_pos (hmem_sa.mpr hjS), hrA_sa, dif_pos hltA]
                  · have hjSc : j ∈ Sᶜ := Finset.mem_compl.mpr hjS
                    have hltB : rankIn Sᶜ j < b' := Nat.lt_of_lt_of_eq (rankIn_lt_card hjSc) hsc
                    have hrk_lt : (⟨rankIn Sᶜ j, hltB⟩ : Fin b') < ⟨rankIn Sᶜ k,
                      Nat.lt_of_lt_of_eq (rankIn_lt_card hkSc) hsc⟩ :=
                      Fin.lt_def.mpr (Finset.card_lt_card
                        ⟨fun u hu => Finset.mem_filter.mpr
                          ⟨(Finset.mem_filter.mp hu).1, lt_trans (Finset.mem_filter.mp hu).2 hlt⟩,
                          fun hs => (lt_irrefl j)
                            (Finset.mem_filter.mp (hs (Finset.mem_filter.mpr ⟨hjSc, hlt⟩))).2⟩)
                    have hr0 : rankIn Tᶜ (k.succ.succAbove j) = rankIn Sᶜ j := by simp [hrB_sa,
                      hnkj]
                    simp only [mTB, mT, if_neg hjS, if_neg (hmem_sa.not.mpr hjS), dif_pos hltB, hr0,
                      dif_pos (Nat.lt_succ_of_lt hltB)]
                    rw [faceTuple, if_pos hrk_lt]; rfl
                · by_cases heq : j = k
                  · subst heq
                    have hsa : k.succ.succAbove k = k.castSucc :=
                      Fin.succAbove_of_castSucc_lt _ _ Fin.castSucc_lt_succ
                    have hltB : rankIn Sᶜ k < b' := hsc ▸ rankIn_lt_card hkSc
                    have hrk_cs : rankIn Tᶜ k.castSucc = rankIn Sᶜ k := by
                      simpa [hsa] using hrB_sa
                    have hrk_s : rankIn Tᶜ k.succ = rankIn Sᶜ k + 1 := by
                      unfold rankIn
                      have hset : Tᶜ.filter (fun v => v < k.succ) =
                          insert k.castSucc (Tᶜ.filter fun v => v < k.castSucc) := by
                        ext v; simp only [Finset.mem_filter, Finset.mem_insert, Fin.lt_def,
                          Fin.val_succ, Fin.val_castSucc, Finset.mem_compl]
                        by_cases hv : v = k.castSucc
                        · subst hv; simp [h1]
                        · have : v.val ≠ k.val := fun he => hv (Fin.ext he)
                          simp only [hv, false_or]; exact and_congr_right fun _ => by omega
                      rw [hset, Finset.card_insert_of_notMem (by simp)];
                        exact congrArg (· + 1) hrk_cs
                    change mTB (faceTuple ⟨rankIn Sᶜ k, _⟩ gB) S k = faceTuple k (mT T) k
                    simp only [mTB, if_neg hnkS, dif_pos hltB]
                    rw [faceTuple, if_neg (lt_irrefl _), if_pos rfl,
                      faceTuple, if_neg (lt_irrefl _), if_pos rfl]
                    simp only [mT, if_neg h1, if_neg h2, hrk_cs, hrk_s,
                      dif_pos (Nat.lt_succ_of_lt hltB), dif_pos (Nat.succ_lt_succ hltB)]; rfl
                  · have hgt : k < j := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm heq)
                    have hsa : k.succ.succAbove j = j.succ :=
                      Fin.succAbove_of_le_castSucc _ _ (Fin.succ_le_castSucc_iff.mpr hgt)
                    change mTB (faceTuple ⟨rankIn Sᶜ k, _⟩ gB) S j = faceTuple k (mT T) j
                    rw [faceTuple, if_neg hlt, if_neg heq, ← hsa]
                    by_cases hjS : j ∈ S
                    · have hltA : rankIn S j < a' + 1 := Nat.lt_of_lt_of_eq (rankIn_lt_card hjS) hc
                      simp only [mTB, mT, if_pos hjS, if_pos (hmem_sa.mpr hjS), hrA_sa,
                        dif_pos hltA]
                    · have hjSc : j ∈ Sᶜ := Finset.mem_compl.mpr hjS
                      have hltB : rankIn Sᶜ j < b' := Nat.lt_of_lt_of_eq (rankIn_lt_card hjSc) hsc
                      have hrk_gt : rankIn Sᶜ k < rankIn Sᶜ j := Finset.card_lt_card
                        ⟨fun u hu => Finset.mem_filter.mpr
                          ⟨(Finset.mem_filter.mp hu).1, lt_trans (Finset.mem_filter.mp hu).2 hgt⟩,
                          fun hs => (lt_irrefl k)
                            (Finset.mem_filter.mp (hs (Finset.mem_filter.mpr ⟨hkSc, hgt⟩))).2⟩
                      have h1' : ¬ ((⟨rankIn Sᶜ j, hltB⟩ : Fin b') < ⟨rankIn Sᶜ k,
                        Nat.lt_of_lt_of_eq (rankIn_lt_card hkSc) hsc⟩) :=
                        not_lt_of_gt (Fin.lt_def.mpr hrk_gt)
                      have h2' : (⟨rankIn Sᶜ j, hltB⟩ : Fin b') ≠ ⟨rankIn Sᶜ k,
                        Nat.lt_of_lt_of_eq (rankIn_lt_card hkSc) hsc⟩ :=
                        fun h => (ne_of_gt hrk_gt) (congrArg Fin.val h)
                      have hr1 : rankIn Tᶜ (k.succ.succAbove j) = rankIn Sᶜ j + 1 :=
                        by simp [hrB_sa, hgt]
                      simp only [mTB, mT, if_neg hjS, if_neg (hmem_sa.not.mpr hjS), dif_pos hltB,
                        hr1,
                        dif_pos (Nat.succ_lt_succ hltB)]
                      rw [faceTuple, if_neg h1', if_neg h2']; rfl
              · -- Sign: `(-1)^(a'+1) * (-1)^(rk_c + 1) * (-1)^(inv S) = (-1)^(inv T) * (-1)^(k+1)`
                have hinv := shuffleInv_drop_succ_both_not_mem k T h1 h2
                rw [hd, hc] at hinv
                have hrsum := rankIn_add_compl S k
                have hle : rankIn S k ≤ a' + 1 :=
                  le_of_le_of_eq (Finset.card_filter_le S _) hc
                have hsub : (a' + 1 - rankIn S k) + rankIn S k = a' + 1 := Nat.sub_add_cancel hle
                have hexp : (a' + 1) + ((rankIn Sᶜ k + 1) + shuffleInv S) =
                    shuffleInv T + (k.val + 1) := by
                  rw [hinv, ← hrsum]; generalize a' + 1 - rankIn S k = u at hsub ⊢; omega
                rw [mul_assoc, ← pow_add, ← pow_add, ← pow_add, hexp])
      -- Combine `hd0`, `hdmid`, `hdlast`!
      simp only [one_smul, shuffleChain_add_left, shuffleChain_add_right, map_add, smul_add]
      have hsumA :
          (Finsupp.lmapDomain R R (fun (h : Fin (a' + (b' + 1)) → G) (u : Fin Ntot) =>
            h (Fin.cast (by dsimp [Ntot]; omega) u)))
            (shuffleChain (∑ i : Fin a', singleChain (faceTuple i gA) ((-1 : R) ^ (i.val + 1)))
              (singleChain gB 1)) =
          ∑ i : Fin a', ((-1 : R) ^ (i.val + 1)) •
            ∑ S ∈ ShA, singleChain (mTA (faceTuple i gA) S) ((-1 : R) ^ shuffleInv S) := by
        have : ∀ s : Finset (Fin a'),
            (Finsupp.lmapDomain R R (fun (h : Fin (a' + (b' + 1)) → G) (u : Fin Ntot) =>
              h (Fin.cast (by dsimp [Ntot]; omega) u)))
              (shuffleChain (∑ i ∈ s, singleChain (faceTuple i gA) ((-1 : R) ^ (i.val + 1)))
                (singleChain gB 1)) =
            ∑ i ∈ s, ((-1 : R) ^ (i.val + 1)) •
              ∑ S ∈ ShA, singleChain (mTA (faceTuple i gA) S) ((-1 : R) ^ shuffleInv S) := by
          intro s
          induction s using Finset.induction_on with
          | empty => simp [shuffleChain_zero_left]
          | insert i s hi ih =>
            rw [Finset.sum_insert hi, shuffleChain_add_left, map_add, ih,
              shuffleChain_single, mul_one, map_smul, hreA, Finset.sum_insert hi]
        exact this Finset.univ
      have hsumB :
          ((-1 : R) ^ (a' + 1)) •
            (Finsupp.lmapDomain R R (fun (h : Fin ((a' + 1) + b') → G) (u : Fin Ntot) =>
              h (Fin.cast (by dsimp [Ntot]; omega) u)))
              (shuffleChain (singleChain gA 1)
                (∑ j : Fin b', singleChain (faceTuple j gB) ((-1 : R) ^ (j.val + 1)))) =
          ∑ j : Fin b', ((-1 : R) ^ (a' + 1) * (-1 : R) ^ (j.val + 1)) •
            ∑ S ∈ ShB, singleChain (mTB (faceTuple j gB) S) ((-1 : R) ^ shuffleInv S) := by
        have : ∀ s : Finset (Fin b'),
            ((-1 : R) ^ (a' + 1)) •
              (Finsupp.lmapDomain R R (fun (h : Fin ((a' + 1) + b') → G) (u : Fin Ntot) =>
                h (Fin.cast (by dsimp [Ntot]; omega) u)))
                (shuffleChain (singleChain gA 1)
                  (∑ j ∈ s, singleChain (faceTuple j gB) ((-1 : R) ^ (j.val + 1)))) =
            ∑ j ∈ s, ((-1 : R) ^ (a' + 1) * (-1 : R) ^ (j.val + 1)) •
              ∑ S ∈ ShB, singleChain (mTB (faceTuple j gB) S) ((-1 : R) ^ shuffleInv S) := by
          intro s
          induction s using Finset.induction_on with
          | empty => simp [shuffleChain_zero_right]
          | insert j s hj ih =>
            rw [Finset.sum_insert hj, shuffleChain_add_right, map_add, smul_add, ih,
              shuffleChain_single, one_mul, map_smul, hreB, smul_smul, Finset.sum_insert hj]
        exact this Finset.univ
      have hsc_smul : ∀ (t : Fin Ntot → G) (r₁ r₂ : R),
          r₁ • singleChain t r₂ = singleChain t (r₁ * r₂) :=
        fun _ _ _ => by simp [singleChain]
      simp only [hsc_smul, mul_one]
      rw [hd0, hdmid, hdlast, hsumA, hsumB]
      simp only [shuffleChain_single, one_mul, map_smul, hreA, hreB, smul_smul, mul_one, one_smul]
      have hab : ∀ (A1 A2 B1 B2 C1 C2 : Chain G R Ntot),
          A1 + A2 + (B1 + B2) + (C1 + C2) = A1 + B1 + C1 + (A2 + B2 + C2) :=
        fun _ _ _ _ _ _ => by abel
      exact hab _ _ _ _ _ _

/-- Chain-level Eilenberg-Zilber boundary formula when `cB` is pushed forward from a central
subgroup `N` of `G`. -/
private lemma boundary_shuffleChain_central {G R : Type*} [Group G] [CommRing R]
    {N : Subgroup G} (hcent : ∀ n ∈ N, ∀ x : G, x * n = n * x)
    {a b : ℕ} (cA : Chain G R (a + 1)) (cB : Chain N R (b + 1)) :
    boundary (a + b + 1)
      ((Finsupp.lmapDomain R R
        (fun (h : Fin ((a + 1) + (b + 1)) → G) (u : Fin (a + b + 2)) =>
          h (Fin.cast (by omega) u)))
        (shuffleChain cA (chainMap N.subtype (b + 1) cB))) =
    (Finsupp.lmapDomain R R
      (fun (h : Fin (a + (b + 1)) → G) (u : Fin (a + b + 1)) =>
        h (Fin.cast (by omega) u)))
      (shuffleChain (boundary a cA) (chainMap N.subtype (b + 1) cB)) +
    ((-1 : R) ^ (a + 1)) •
      (Finsupp.lmapDomain R R
        (fun (h : Fin ((a + 1) + b) → G) (u : Fin (a + b + 1)) =>
          h (Fin.cast (by omega) u)))
        (shuffleChain cA (chainMap N.subtype b (boundary b cB))) := by
  have hbd_map : ∀ (m : ℕ) (d : Chain N R (m + 1)),
      chainMap N.subtype m (boundary m d) = boundary m (chainMap N.subtype (m + 1) d) := by
    intro m d
    induction d using Finsupp.induction_linear with
    | zero => simp
    | add d₁ d₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
    | single h r =>
      change chainMap N.subtype m (boundary m (singleChain h r)) =
        boundary m (chainMap N.subtype (m + 1) (singleChain h r))
      rw [boundary_single, chainMap_single, boundary_single, map_smul]
      congr 1
      simp only [boundarySimplex, map_add, map_sum, chainMap_single]
      congr 2
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 1; funext j; simp only [faceTuple]; split_ifs <;> rfl
  rw [hbd_map]
  induction cA using Finsupp.induction_linear with
  | zero => simp [shuffleChain_zero_left]
  | add c₁ c₂ ih₁ ih₂ =>
    simp only [shuffleChain_add_left, map_add, smul_add, ih₁, ih₂]; abel
  | single gA rA =>
    induction cB using Finsupp.induction_linear with
    | zero => simp [shuffleChain_zero_right]
    | add d₁ d₂ ih₁ ih₂ =>
      simp only [map_add, shuffleChain_add_right, smul_add, ih₁, ih₂]; abel
    | single gB rB =>
      change boundary (a + b + 1) _ = _
      have hgA : (Finsupp.single gA rA : Chain G R (a + 1)) = rA • singleChain gA 1 := by
        simp [singleChain]
      have hgB : (Finsupp.single gB rB : Chain N R (b + 1)) = rB • singleChain gB 1 := by
        simp [singleChain]
      rw [hgA, hgB]
      simp only [map_smul, shuffleChain_smul_left, shuffleChain_smul_right]
      simp only [smul_smul]
      rw [show (-1 : R) ^ (a + 1) * (rB * rA) = (rB * rA) * (-1 : R) ^ (a + 1) by ring,
        mul_smul (rB * rA), ← smul_add]
      congr 1
      rw [chainMap_single, shuffleChain_single, one_mul, one_smul]
      have hcomm : ∀ i j, gA i * (N.subtype (gB j)) = N.subtype (gB j) * gA i :=
        fun i j => hcent (gB j).1 (gB j).2 (gA i)
      have hbs := boundary_shuffleSimplex (R := R) (Nat.succ_pos a) (Nat.succ_pos b)
        gA (fun j => N.subtype (gB j)) hcomm (a + b + 1) (by omega)
      simpa [shuffleSimplex, map_sum, singleChain, Finsupp.lmapDomain_apply,
        Finsupp.mapDomain_single] using hbs

/-! ## Section 3: Finite Heisenberg group over `ZMod M` and universal counterexample -/

/-- The finite Heisenberg group `Heis(ZMod M)` of order `M ^ 3` on `(a, b, c) ∈ (ZMod M)^3`
with multiplication `(a₁, b₁, c₁) * (a₂, b₂, c₂) = (a₁ + a₂, b₁ + b₂, c₁ + c₂ + b₁ * a₂)`. -/
private structure Heis (M : ℕ) where
  a : ZMod M
  b : ZMod M
  c : ZMod M

private instance (M : ℕ) : Group (Heis M) where
  mul u v := ⟨u.a + v.a, u.b + v.b, u.c + v.c + u.b * v.a⟩
  one := ⟨0, 0, 0⟩
  inv u := ⟨-u.a, -u.b, -u.c + u.b * u.a⟩
  mul_assoc := fun ⟨a1, b1, c1⟩ ⟨a2, b2, c2⟩ ⟨a3, b3, c3⟩ => by
    change Heis.mk ((a1 + a2) + a3) ((b1 + b2) + b3) ((c1 + c2 + b1 * a2) + c3 + (b1 + b2) * a3) =
      Heis.mk (a1 + (a2 + a3)) (b1 + (b2 + b3)) (c1 + (c2 + c3 + b2 * a3) + b1 * (a2 + a3))
    simp only [Heis.mk.injEq]; exact ⟨by ring, by ring, by ring⟩
  one_mul := fun ⟨a1, b1, c1⟩ => by
    change Heis.mk (0 + a1) (0 + b1) (0 + c1 + 0 * a1) = Heis.mk a1 b1 c1
    simp only [Heis.mk.injEq]; exact ⟨by ring, by ring, by ring⟩
  mul_one := fun ⟨a1, b1, c1⟩ => by
    change Heis.mk (a1 + 0) (b1 + 0) (c1 + 0 + b1 * 0) = Heis.mk a1 b1 c1
    simp only [Heis.mk.injEq]; exact ⟨by ring, by ring, by ring⟩
  inv_mul_cancel := fun ⟨a1, b1, c1⟩ => by
    have ha : -a1 + a1 = 0 := neg_add_cancel a1
    have hb : -b1 + b1 = 0 := neg_add_cancel b1
    have hc : (-c1 + b1 * a1) + c1 + (-b1) * a1 = 0 := by ring
    exact (congrArg (fun x => Heis.mk x (-b1 + b1) ((-c1 + b1 * a1) + c1 + (-b1) * a1)) ha).trans
      ((congrArg (fun y => Heis.mk 0 y ((-c1 + b1 * a1) + c1 + (-b1) * a1)) hb).trans
        (congrArg (Heis.mk 0 0) hc))

private lemma heis_mul_mk {M : ℕ} (a₁ b₁ c₁ a₂ b₂ c₂ : ZMod M) :
    (⟨a₁, b₁, c₁⟩ : Heis M) * ⟨a₂, b₂, c₂⟩ = ⟨a₁ + a₂, b₁ + b₂, c₁ + c₂ + b₁ * a₂⟩ := rfl

private lemma heis_ext {M : ℕ} {u v : Heis M}
    (ha : u.a = v.a) (hb : u.b = v.b) (hc : u.c = v.c) : u = v := by
  cases u; cases v; simp_all

/-- The central normal subgroup `N = {(0, 0, c)} ≅ ZMod M` of `Heis M`. -/
private def centerN (M : ℕ) : Subgroup (Heis M) where
  carrier := {u | u.a = 0 ∧ u.b = 0}
  mul_mem' := by
    rintro u v ⟨ha1, hb1⟩ ⟨ha2, hb2⟩
    exact ⟨by change u.a + v.a = 0; simp [ha1, ha2], by change u.b + v.b = 0; simp [hb1, hb2]⟩
  one_mem' := ⟨rfl, rfl⟩
  inv_mem' := by
    rintro u ⟨ha, hb⟩
    exact ⟨by change -u.a = 0; simp [ha], by change -u.b = 0; simp [hb]⟩

private lemma centerN_comm (M : ℕ) : ∀ n ∈ centerN M, ∀ x : Heis M, x * n = n * x := by
  rintro ⟨a, b, c⟩ ⟨ha, hb⟩ ⟨x, y, z⟩
  dsimp at ha hb; subst ha; subst hb
  refine heis_ext (by change x + 0 = 0 + x; ring) (by change y + 0 = 0 + y; ring) ?_
  change z + c + y * 0 = c + z + 0 * x; ring

private instance centerN_normal (M : ℕ) : (centerN M).Normal where
  conj_mem n hn g := by
    rw [centerN_comm M n hn g, mul_assoc, mul_inv_cancel, mul_one]; exact hn

private lemma centerN_trivialAction (M : ℕ) (R : Type*) [CommRing R] :
    HasTrivialCohomAction (centerN M) R := by
  intro m γ f hγ
  have heq : cochainPull (MulAut.conjNormal (H := centerN M) γ).toMonoidHom f.1 = f.1 := by
    funext h
    refine congrArg f.1 (funext fun i => Subtype.ext ?_)
    change γ * (h i).1 * γ⁻¹ = (h i).1
    rw [centerN_comm M (h i).1 (h i).2 γ, mul_assoc, mul_inv_cancel, mul_one]
  congr 1; exact Subtype.ext heq

/-- Quotient projection `Heis M →* ZMod M × ZMod M`, `(a, b, c) ↦ (a, b)`. -/
private def projQ (M : ℕ) : Heis M →* Multiplicative (ZMod M × ZMod M) where
  toFun u := Multiplicative.ofAdd (u.a, u.b)
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Factored homomorphism `Heis M ⧸ centerN M →* Multiplicative (ZMod M × ZMod M)`. -/
private def quotToQ (M : ℕ) : Heis M ⧸ centerN M →* Multiplicative (ZMod M × ZMod M) :=
  QuotientGroup.lift (centerN M) (projQ M) fun _ hu =>
    congrArg Multiplicative.ofAdd (Prod.ext hu.1 hu.2)

private def nElem {M : ℕ} (c : ZMod M) : centerN M :=
  ⟨⟨0, 0, c⟩, rfl, rfl⟩

/-! ### Explicit transgressive degree-2 class `x` on `centerN M` -/

private def carryNat {M : ℕ} (r s : ZMod M) : ℕ :=
  (r.val + s.val) / M

private lemma val_add_eq_sub_carry {M : ℕ} [NeZero M] (r s : ZMod M) :
    ((r + s).val : ℤ) + (M : ℤ) * (carryNat r s : ℤ) = (r.val : ℤ) + (s.val : ℤ) := by
  have h1 : (r + s).val = (r.val + s.val) % M := ZMod.val_add r s
  have h2 : (r.val + s.val) % M + M * ((r.val + s.val) / M) = r.val + s.val :=
    Nat.mod_add_div (r.val + s.val) M
  unfold carryNat; rw [h1]; exact_mod_cast h2

private def xtilde (M : ℕ) : Cochain (Heis M) (ZMod M) 2 :=
  fun g => ((((g 0).c.val + (g 1).c.val + (g 0).b.val * (g 1).a.val) / M : ℕ) : ZMod M)

private lemma xtilde_mul_eq {M : ℕ} [NeZero M] (u v : Heis M) :
    ((u * v).c.val : ℤ) +
      (M : ℤ) * (((u.c.val + v.c.val + u.b.val * v.a.val) / M : ℕ) : ℤ) =
    (u.c.val : ℤ) + (v.c.val : ℤ) + (u.b.val : ℤ) * (v.a.val : ℤ) := by
  let S : ℕ := u.c.val + v.c.val + u.b.val * v.a.val
  have hc : (u * v).c = (S : ZMod M) := by
    change u.c + v.c + u.b * v.a = (S : ZMod M)
    simp [S]
  have hv : (u * v).c.val = S % M := by rw [hc, ZMod.val_natCast]
  have hmd : S % M + M * (S / M) = S := Nat.mod_add_div S M
  rw [hv]; exact_mod_cast hmd

private lemma isNormalized_xtilde (M : ℕ) [NeZero M] : IsNormalized (xtilde M) := by
  intro g i hi
  fin_cases i
  · change g 0 = ⟨0, 0, 0⟩ at hi
    simp only [xtilde, hi, ZMod.val_zero, zero_add, zero_mul, add_zero]
    rw [Nat.div_eq_of_lt (g 1).c.val_lt, Nat.cast_zero]
  · change g 1 = ⟨0, 0, 0⟩ at hi
    simp only [xtilde, hi, ZMod.val_zero, add_zero, mul_zero]
    rw [Nat.div_eq_of_lt (g 0).c.val_lt, Nat.cast_zero]

private def zBase (M : ℕ) : Cochain (Multiplicative (ZMod M × ZMod M)) (ZMod M) 3 :=
  fun q => (carryNat (Multiplicative.toAdd (q 0)).2 (Multiplicative.toAdd (q 1)).2 : ZMod M) *
      (Multiplicative.toAdd (q 2)).1 -
    (Multiplicative.toAdd (q 0)).2 *
      (carryNat (Multiplicative.toAdd (q 1)).1 (Multiplicative.toAdd (q 2)).1 : ZMod M)

private def zQuot (M : ℕ) : Cochain (Heis M ⧸ centerN M) (ZMod M) 3 :=
  cochainPull (quotToQ M) (zBase M)

private lemma isNormalized_zQuot (M : ℕ) [NeZero M] : IsNormalized (zQuot M) := by
  intro q i hi
  have hq : Multiplicative.toAdd (quotToQ M (q i)) = (0, 0) := by rw [hi, map_one]; rfl
  have hcar0L : ∀ r : ZMod M, carryNat 0 r = 0 := fun r => by
    simp [carryNat, Nat.div_eq_of_lt r.val_lt]
  have hcar0R : ∀ r : ZMod M, carryNat r 0 = 0 := fun r => by
    simp [carryNat, Nat.div_eq_of_lt r.val_lt]
  unfold zQuot cochainPull zBase
  fin_cases i
  · rw [show Multiplicative.toAdd (quotToQ M (q 0)) = (0, 0) from hq]; simp [hcar0L]
  · rw [show Multiplicative.toAdd (quotToQ M (q 1)) = (0, 0) from hq]; simp [hcar0L, hcar0R]
  · rw [show Multiplicative.toAdd (quotToQ M (q 2)) = (0, 0) from hq]; simp [hcar0R]

private lemma coboundary_xtilde (M : ℕ) [NeZero M] :
    coboundary 2 (xtilde M) = cochainPull (QuotientGroup.mk' (centerN M)) (zQuot M) := by
  funext g
  have hsum : (∑ i : Fin 2, (-1 : ZMod M) ^ (i.val + 1) * xtilde M (faceTuple i g)) =
      -xtilde M (faceTuple 0 g) + xtilde M (faceTuple 1 g) := by
    rw [Fin.sum_univ_two]; simp only [Fin.val_zero, Fin.val_one]; ring
  simp only [coboundary, hsum, cochainPull, zQuot]
  have hft0 : faceTuple 0 g 0 = g 0 * g 1 ∧ faceTuple 0 g 1 = g 2 := ⟨rfl, rfl⟩
  have hft1 : faceTuple 1 g 0 = g 0 ∧ faceTuple 1 g 1 = g 1 * g 2 := ⟨rfl, rfl⟩
  let q0 := (g 0 * g 1 * g 2)
  let t0 : ℤ := (((g 1).c.val + (g 2).c.val + (g 1).b.val * (g 2).a.val) / M : ℕ)
  let t1 : ℤ := (((g 0 * g 1).c.val + (g 2).c.val + (g 0 * g 1).b.val * (g 2).a.val) / M : ℕ)
  let t2 : ℤ := (((g 0).c.val + (g 1 * g 2).c.val + (g 0).b.val * (g 1 * g 2).a.val) / M : ℕ)
  let t3 : ℤ := (((g 0).c.val + (g 1).c.val + (g 0).b.val * (g 1).a.val) / M : ℕ)
  have e0 := xtilde_mul_eq (g 1) (g 2)
  have e1 := xtilde_mul_eq (g 0 * g 1) (g 2)
  have e2 := xtilde_mul_eq (g 0) (g 1 * g 2)
  have e3 := xtilde_mul_eq (g 0) (g 1)
  rw [mul_assoc (g 0) (g 1) (g 2)] at e1
  have hb01 : ((g 0 * g 1).b.val : ℤ) + (M : ℤ) * (carryNat (g 0).b (g 1).b : ℤ) =
      ((g 0).b.val : ℤ) + ((g 1).b.val : ℤ) := val_add_eq_sub_carry (g 0).b (g 1).b
  have ha12 : ((g 1 * g 2).a.val : ℤ) + (M : ℤ) * (carryNat (g 1).a (g 2).a : ℤ) =
      ((g 1).a.val : ℤ) + ((g 2).a.val : ℤ) := val_add_eq_sub_carry (g 1).a (g 2).a
  have hM_eq : (M : ℤ) * (t0 - t1 + t2 - t3) =
      (M : ℤ) * ((carryNat (g 0).b (g 1).b : ℤ) * ((g 2).a.val : ℤ) -
        ((g 0).b.val : ℤ) * (carryNat (g 1).a (g 2).a : ℤ)) := by
    have hb_sub : ((g 0 * g 1).b.val : ℤ) =
        ((g 0).b.val : ℤ) + ((g 1).b.val : ℤ) - (M : ℤ) * (carryNat (g 0).b (g 1).b : ℤ) := by
      linarith
    have ha_sub : ((g 1 * g 2).a.val : ℤ) =
        ((g 1).a.val : ℤ) + ((g 2).a.val : ℤ) - (M : ℤ) * (carryNat (g 1).a (g 2).a : ℤ) := by
      linarith
    change _ at e0 e1 e2 e3
    have hlin : (M : ℤ) * (t0 - t1 + t2 - t3) =
        ((g 1).b.val : ℤ) * ((g 2).a.val : ℤ) -
        ((g 0 * g 1).b.val : ℤ) * ((g 2).a.val : ℤ) +
        ((g 0).b.val : ℤ) * ((g 1 * g 2).a.val : ℤ) -
        ((g 0).b.val : ℤ) * ((g 1).a.val : ℤ) := by
      dsimp only [t0, t1, t2, t3]; linarith
    rw [hlin, hb_sub, ha_sub]; ring
  have hMne : (M : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  have hZ : t0 - t1 + t2 - t3 =
      (carryNat (g 0).b (g 1).b : ℤ) * ((g 2).a.val : ℤ) -
        ((g 0).b.val : ℤ) * (carryNat (g 1).a (g 2).a : ℤ) :=
    mul_left_cancel₀ hMne hM_eq
  have hcast := congrArg (Int.cast : ℤ → ZMod M) hZ
  have hlhs : ((t0 - t1 + t2 - t3 : ℤ) : ZMod M) =
      xtilde M (fun j => g j.succ) +
        (-xtilde M (faceTuple 0 g) + xtilde M (faceTuple 1 g)) +
        (-1 : ZMod M) ^ (2 + 1) * xtilde M (fun j => g j.castSucc) := by
    simp only [t0, t1, t2, t3, Int.cast_sub, Int.cast_add, Int.cast_natCast]
    unfold xtilde
    rw [hft0.1, hft0.2, hft1.1, hft1.2]
    change _ = ((((g 1).c.val + (g 2).c.val + (g 1).b.val * (g 2).a.val) / M : ℕ) : ZMod M) +
      (-((((g 0 * g 1).c.val + (g 2).c.val + (g 0 * g 1).b.val * (g 2).a.val) / M : ℕ) : ZMod M) +
       ((((g 0).c.val + (g 1 * g 2).c.val + (g 0).b.val * (g 1 * g 2).a.val) / M : ℕ) : ZMod M)) +
      (-1 : ZMod M) ^ (2 + 1) *
        ((((g 0).c.val + (g 1).c.val + (g 0).b.val * (g 1).a.val) / M : ℕ) : ZMod M)
    ring
  have hrhs : (((carryNat (g 0).b (g 1).b : ℤ) * ((g 2).a.val : ℤ) -
      ((g 0).b.val : ℤ) * (carryNat (g 1).a (g 2).a : ℤ) : ℤ) : ZMod M) =
      zBase M (fun i => quotToQ M (QuotientGroup.mk' (centerN M) (g i))) := by
    push_cast
    simp only [ZMod.natCast_zmod_val, zBase, quotToQ, QuotientGroup.mk'_apply,
      QuotientGroup.lift_mk, projQ, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd]
  rw [← hlhs, hcast, hrhs]

private lemma isCocycle_zQuot (M : ℕ) [NeZero M] : IsCocycle (zQuot M) := by
  have hcar_assoc : ∀ r s t : ZMod M,
      (carryNat s t : ZMod M) - (carryNat (r + s) t : ZMod M) +
        (carryNat r (s + t) : ZMod M) - (carryNat r s : ZMod M) = 0 := fun r s t => by
    have e1 := val_add_eq_sub_carry s t
    have e2 := val_add_eq_sub_carry (r + s) t
    have e3 := val_add_eq_sub_carry r (s + t)
    have e4 := val_add_eq_sub_carry r s
    rw [add_assoc r s t] at e2
    have hMne : (M : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
    have hZ : (carryNat s t : ℤ) - (carryNat (r + s) t : ℤ) +
        (carryNat r (s + t) : ℤ) - (carryNat r s : ℤ) = 0 :=
      mul_left_cancel₀ hMne (by linarith)
    have hc := congrArg (Int.cast : ℤ → ZMod M) hZ
    simpa using hc
  have hzB : coboundary 3 (zBase M) = 0 := by
    funext q
    have hs : (∑ i : Fin 3, (-1 : ZMod M) ^ (i.val + 1) * zBase M (faceTuple i q)) =
        -zBase M (faceTuple 0 q) + zBase M (faceTuple 1 q) - zBase M (faceTuple 2 q) := by
      rw [Fin.sum_univ_three]; simp only [Fin.val_zero, Fin.val_one, Fin.val_two]; ring
    simp only [coboundary, hs, Pi.zero_apply]
    have h0 : faceTuple 0 q 0 = q 0 * q 1 ∧ faceTuple 0 q 1 = q 2 ∧ faceTuple 0 q 2 = q 3 :=
      ⟨rfl, rfl, rfl⟩
    have h1 : faceTuple 1 q 0 = q 0 ∧ faceTuple 1 q 1 = q 1 * q 2 ∧ faceTuple 1 q 2 = q 3 :=
      ⟨rfl, rfl, rfl⟩
    have h2 : faceTuple 2 q 0 = q 0 ∧ faceTuple 2 q 1 = q 1 ∧ faceTuple 2 q 2 = q 2 * q 3 :=
      ⟨rfl, rfl, rfl⟩
    let p : Fin 4 → ZMod M × ZMod M := fun i => Multiplicative.toAdd (q i)
    have hz0 : (fun j : Fin 3 => q j.succ) 0 = q 1 ∧ (fun j : Fin 3 => q j.succ) 1 =
      q 2 ∧ (fun j : Fin 3 => q j.succ) 2 = q 3 := ⟨rfl, rfl, rfl⟩
    have hzc : (fun j : Fin 3 => q j.castSucc) 0 = q 0 ∧ (fun j : Fin 3 => q j.castSucc) 1 =
      q 1 ∧ (fun j : Fin 3 => q j.castSucc) 2 = q 2 := ⟨rfl, rfl, rfl⟩
    unfold zBase
    rw [hz0.1, hz0.2.1, hz0.2.2, hzc.1, hzc.2.1, hzc.2.2, h0.1, h0.2.1, h0.2.2, h1.1, h1.2.1,
      h1.2.2, h2.1, h2.2.1, h2.2.2]
    simp only [toAdd_mul, Prod.fst_add, Prod.snd_add]
    have ha := hcar_assoc (Multiplicative.toAdd (q 0)).2 (Multiplicative.toAdd (q 1)).2
      (Multiplicative.toAdd (q 2)).2
    have hb := hcar_assoc (Multiplicative.toAdd (q 1)).1 (Multiplicative.toAdd (q 2)).1
      (Multiplicative.toAdd (q 3)).1
    calc _ = ((carryNat (Multiplicative.toAdd (q 1)).2 (Multiplicative.toAdd (q 2)).2 : ZMod M) -
              (carryNat ((Multiplicative.toAdd (q 0)).2 +
                (Multiplicative.toAdd (q 1)).2) (Multiplicative.toAdd (q 2)).2 : ZMod M) +
              (carryNat (Multiplicative.toAdd (q 0)).2 ((Multiplicative.toAdd (q 1)).2 +
                (Multiplicative.toAdd (q 2)).2) : ZMod M) -
              (carryNat (Multiplicative.toAdd (q 0)).2 (Multiplicative.toAdd (q 1)).2 : ZMod M)) *
                (Multiplicative.toAdd (q 3)).1 +
            (Multiplicative.toAdd (q 0)).2 *
              ((carryNat (Multiplicative.toAdd (q 2)).1 (Multiplicative.toAdd (q 3)).1 : ZMod M) -
              (carryNat ((Multiplicative.toAdd (q 1)).1 +
                (Multiplicative.toAdd (q 2)).1) (Multiplicative.toAdd (q 3)).1 : ZMod M) +
              (carryNat (Multiplicative.toAdd (q 1)).1 ((Multiplicative.toAdd (q 2)).1 +
                (Multiplicative.toAdd (q 3)).1) : ZMod M) -
              (carryNat (Multiplicative.toAdd (q 1)).1 (Multiplicative.toAdd (q 2)).1 : ZMod M))
                := by ring
      _ = 0 := by rw [ha, hb]; ring
  unfold IsCocycle zQuot
  rw [cochainPull_coboundary, hzB]; rfl

private lemma isNormalized_and_isCocycle_xN (M : ℕ) [NeZero M] :
    IsNormalized (cochainPull (centerN M).subtype (xtilde M)) ∧
      IsCocycle (cochainPull (centerN M).subtype (xtilde M)) := by
  refine ⟨fun g i hi => isNormalized_xtilde M _ i (by simp [hi]), ?_⟩
  unfold IsCocycle
  rw [cochainPull_coboundary, coboundary_xtilde]
  funext g
  unfold cochainPull
  apply isNormalized_zQuot M _ 0
  simp [QuotientGroup.eq_one_iff, (g 0).2]

private lemma xN_eval {M : ℕ} (g : Fin 2 → centerN M) :
    cochainPull (centerN M).subtype (xtilde M) g =
      (carryNat (g 0).1.c (g 1).1.c : ZMod M) := by
  have hb : (g 0).1.b = 0 := (g 0).2.2
  have ha : (g 1).1.a = 0 := (g 1).2.1
  simp [cochainPull, xtilde, carryNat, hb, ha]

/-! ### Explicit relative 3-chain `h3` and periodic `(2 * d)`-cycles `zeta d` -/

private def tuple2 {α : Type*} (x₀ x₁ : α) : Fin 2 → α :=
  ![x₀, x₁]

private def tuple3 {α : Type*} (x₀ x₁ x₂ : α) : Fin 3 → α :=
  ![x₀, x₁, x₂]

private lemma boundary_tuple3 {G R : Type*} [Mul G] [CommRing R] (x₀ x₁ x₂ : G) :
    boundary 2 (singleChain (tuple3 x₀ x₁ x₂) (1 : R)) =
      singleChain (tuple2 x₁ x₂) 1 - singleChain (tuple2 (x₀ * x₁) x₂) 1 +
      singleChain (tuple2 x₀ (x₁ * x₂)) 1 - singleChain (tuple2 x₀ x₁) 1 := by
  rw [boundary_single, one_smul]
  simp only [boundarySimplex, Fin.sum_univ_two]
  have hf0 : (fun j : Fin 2 => tuple3 x₀ x₁ x₂ j.succ) = tuple2 x₁ x₂ := by
    funext j; fin_cases j <;> rfl
  have hf1 : faceTuple 0 (tuple3 x₀ x₁ x₂) = tuple2 (x₀ * x₁) x₂ := by
    funext j; fin_cases j <;> rfl
  have hf2 : faceTuple 1 (tuple3 x₀ x₁ x₂) = tuple2 x₀ (x₁ * x₂) := by
    funext j; fin_cases j <;> rfl
  have hf3 : (fun j : Fin 2 => tuple3 x₀ x₁ x₂ j.castSucc) = tuple2 x₀ x₁ := by
    funext j; fin_cases j <;> rfl
  have hneg : ∀ t : Fin 2 → G, singleChain t (-1 : R) = -singleChain t (1 : R) := by
    intro t; simp [singleChain]
  rw [hf0, hf1, hf2, hf3]
  simp only [Fin.val_zero, Fin.val_one, show (-1 : R) ^ (0 + 1) = -1 by ring,
    show (-1 : R) ^ (1 + 1) = 1 by ring, show (-1 : R) ^ (2 + 1) = -1 by ring, hneg]
  abel

private lemma sum_zmod_eq_zero {M : ℕ} [NeZero M] (hodd : Odd M) :
    (∑ j : ZMod M, j) = 0 := by
  have hneg : (∑ j : ZMod M, j) = ∑ j : ZMod M, (-j) :=
    Fintype.sum_equiv (Equiv.neg (ZMod M)) _ _ (fun x => (neg_neg x).symm)
  rw [Finset.sum_neg_distrib] at hneg
  have h2 : (2 : ZMod M) * (∑ j : ZMod M, j) = 0 := by
    have : (∑ j : ZMod M, j) + (∑ j : ZMod M, j) = 0 := by
      conv_lhs => arg 1; rw [hneg]
      exact neg_add_cancel _
    rwa [← two_mul] at this
  rcases hodd with ⟨m, hm⟩
  have hunit : (-((m : ZMod M))) * (2 : ZMod M) = 1 := by
    have hM0 : ((2 * m + 1 : ℕ) : ZMod M) = 0 := hm ▸ ZMod.natCast_self M
    calc (-(m : ZMod M)) * 2 = 1 - ((2 * m + 1 : ℕ) : ZMod M) := by push_cast; ring
      _ = 1 := by rw [hM0, sub_zero]
  calc (∑ j : ZMod M, j) = 1 * (∑ j : ZMod M, j) := (one_mul _).symm
    _ = (-(m : ZMod M) * 2) * (∑ j : ZMod M, j) := by rw [hunit]
    _ = -(m : ZMod M) * (2 * ∑ j : ZMod M, j) := by ring
    _ = 0 := by rw [h2, mul_zero]

/-- Explicit 10-term bar 3-chain on `Heis M` whose boundary equals the fundamental 2-cycle
`∑ j, [(0, 0, j) | (0, 0, 1)]` of `centerN M`. -/
private noncomputable def h3Chain (M : ℕ) [NeZero M] : Chain (Heis M) (ZMod M) 3 :=
  let e1 : Heis M := ⟨1, 0, 0⟩
  let e2 : Heis M := ⟨0, 1, 0⟩
  let e3 : Heis M := ⟨0, 0, 1⟩
  let e12 : Heis M := ⟨1, 1, 0⟩
  ∑ j : ZMod M,
    (singleChain (tuple3 e2 ⟨0, j, 0⟩ e1) 1 -
     singleChain (tuple3 e2 e1 ⟨0, j, 0⟩) 1 +
     singleChain (tuple3 e1 e2 ⟨0, j, 0⟩) 1 +
     singleChain (tuple3 e3 e12 ⟨0, j, 0⟩) 1 -
     singleChain (tuple3 e2 ⟨0, 0, j⟩ ⟨1, j, 0⟩) 1 +
     singleChain (tuple3 ⟨0, 0, j⟩ e2 ⟨1, j, 0⟩) 1 -
     singleChain (tuple3 ⟨0, 0, j⟩ e3 ⟨1, j + 1, 0⟩) 1 +
     (((j + 1 : ZMod M)) •
       (singleChain (tuple3 e2 e3 ⟨0, 0, j⟩) 1 -
        singleChain (tuple3 e3 e2 ⟨0, 0, j⟩) 1 +
        singleChain (tuple3 e3 ⟨0, 0, j⟩ e2) 1)))

/-- Fundamental 2-cycle `ζ₂ = ∑ j, [nElem j | nElem 1]` of `centerN M`. -/
private noncomputable def zeta2 (M : ℕ) [NeZero M] : Chain (centerN M) (ZMod M) 2 :=
  ∑ j : ZMod M, singleChain (tuple2 (nElem j) (nElem 1)) 1

private lemma boundary_h3Chain {M : ℕ} [NeZero M] (hodd : Odd M) :
    boundary 2 (h3Chain M) = chainMap (centerN M).subtype 2 (zeta2 M) := by
  let e1 : Heis M := ⟨1, 0, 0⟩
  let e2 : Heis M := ⟨0, 1, 0⟩
  let e3 : Heis M := ⟨0, 0, 1⟩
  let e12 : Heis M := ⟨1, 1, 0⟩
  have hshift : ∀ F : ZMod M → Chain (Heis M) (ZMod M) 2,
      (∑ j : ZMod M, F (j + 1)) = ∑ j : ZMod M, F j := fun F =>
    Fintype.sum_equiv (Equiv.addRight (1 : ZMod M)) _ _ (fun _ => rfl)
  have hconst : ∀ v : Chain (Heis M) (ZMod M) 2,
      (∑ _j : ZMod M, v) = 0 := fun v => by
    simp [Finset.sum_const, ZMod.card, ← Nat.cast_smul_eq_nsmul (ZMod M)]
  have hcore :
      boundary 2 (∑ j : ZMod M,
        (singleChain (tuple3 e2 ⟨0, j, 0⟩ e1) (1 : ZMod M) -
         singleChain (tuple3 e2 e1 ⟨0, j, 0⟩) 1 +
         singleChain (tuple3 e1 e2 ⟨0, j, 0⟩) 1 +
         singleChain (tuple3 e3 e12 ⟨0, j, 0⟩) 1 -
         singleChain (tuple3 e2 ⟨0, 0, j⟩ ⟨1, j, 0⟩) 1 +
         singleChain (tuple3 ⟨0, 0, j⟩ e2 ⟨1, j, 0⟩) 1 -
         singleChain (tuple3 ⟨0, 0, j⟩ e3 ⟨1, j + 1, 0⟩) 1)) =
      (∑ j : ZMod M, singleChain (tuple2 ⟨0, 0, j⟩ e3) 1) +
      (∑ j : ZMod M,
        (singleChain (tuple2 e2 ⟨0, 0, j⟩) 1 - singleChain (tuple2 ⟨0, 0, j⟩ e2) 1)) := by
    rw [map_sum]
    simp only [map_add, map_sub, boundary_tuple3]
    have hm1 : ∀ j : ZMod M, e2 * (⟨0, j, 0⟩ : Heis M) = ⟨0, j + 1, 0⟩ := fun j =>
      by rw [heis_mul_mk]; simp only [Heis.mk.injEq]; exact ⟨by ring, by ring, by ring⟩
    have hm2 : ∀ j : ZMod M, (⟨0, j, 0⟩ : Heis M) * e1 = ⟨1, j, j⟩ := fun j =>
      by change Heis.mk _ _ _ = Heis.mk _ _ _; simp only [Heis.mk.injEq]; exact ⟨by ring, by ring,
        by ring⟩
    have hm3 : e2 * e1 = ⟨1, 1, 1⟩ :=
      by change Heis.mk _ _ _ = Heis.mk _ _ _; simp only [Heis.mk.injEq]; exact ⟨by ring, by ring,
        by ring⟩
    have hm4 : ∀ j : ZMod M, e1 * (⟨0, j, 0⟩ : Heis M) = ⟨1, j, 0⟩ := fun j =>
      by change Heis.mk _ _ _ = Heis.mk _ _ _; simp only [Heis.mk.injEq]; exact ⟨by ring, by ring,
        by ring⟩
    have hm5 : e1 * e2 = e12 :=
      by change Heis.mk _ _ _ = Heis.mk _ _ _; simp only [Heis.mk.injEq]; exact ⟨by ring, by ring,
        by ring⟩
    have hm6 : e3 * e12 = ⟨1, 1, 1⟩ :=
      by change Heis.mk _ _ _ = Heis.mk _ _ _; simp only [Heis.mk.injEq]; exact ⟨by ring, by ring,
        by ring⟩
    have hm7 : ∀ j : ZMod M, e12 * (⟨0, j, 0⟩ : Heis M) = ⟨1, j + 1, 0⟩ := fun j =>
      by change Heis.mk _ _ _ = Heis.mk _ _ _; simp only [Heis.mk.injEq]; exact ⟨by ring, by ring,
        by ring⟩
    have hm8 : ∀ j : ZMod M, e2 * (⟨0, 0, j⟩ : Heis M) = ⟨0, 1, j⟩ := fun j =>
      by change Heis.mk _ _ _ = Heis.mk _ _ _; simp only [Heis.mk.injEq]; exact ⟨by ring, by ring,
        by ring⟩
    have hm9 : ∀ j : ZMod M, (⟨0, 0, j⟩ : Heis M) * ⟨1, j, 0⟩ = ⟨1, j, j⟩ := fun j =>
      by change Heis.mk _ _ _ = Heis.mk _ _ _; simp only [Heis.mk.injEq]; exact ⟨by ring, by ring,
        by ring⟩
    have hm10 : ∀ j : ZMod M, (⟨0, 0, j⟩ : Heis M) * e2 = ⟨0, 1, j⟩ := fun j =>
      by change Heis.mk _ _ _ = Heis.mk _ _ _; simp only [Heis.mk.injEq]; exact ⟨by ring, by ring,
        by ring⟩
    have hm11 : ∀ j : ZMod M, e2 * (⟨1, j, 0⟩ : Heis M) = ⟨1, j + 1, 1⟩ := fun j =>
      by change Heis.mk _ _ _ = Heis.mk _ _ _; simp only [Heis.mk.injEq]; exact ⟨by ring, by ring,
        by ring⟩
    have hm12 : ∀ j : ZMod M, (⟨0, 0, j⟩ : Heis M) * e3 = ⟨0, 0, j + 1⟩ := fun j =>
      by change Heis.mk _ _ _ = Heis.mk _ _ _; simp only [Heis.mk.injEq]; exact ⟨by ring, by ring,
        by ring⟩
    have hm13 : ∀ j : ZMod M, e3 * (⟨1, j + 1, 0⟩ : Heis M) = ⟨1, j + 1, 1⟩ := fun j =>
      by change Heis.mk _ _ _ = Heis.mk _ _ _; simp only [Heis.mk.injEq]; exact ⟨by ring, by ring,
        by ring⟩
    simp only [hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9, hm10, hm11, hm12, hm13]
    have hsimp : ∀ j : ZMod M,
        (singleChain (tuple2 ⟨0, j, 0⟩ e1) (1 : ZMod M) -
          singleChain (tuple2 ⟨0, j + 1, 0⟩ e1) 1 +
          singleChain (tuple2 e2 ⟨1, j, j⟩) 1 - singleChain (tuple2 e2 ⟨0, j, 0⟩) 1) -
        (singleChain (tuple2 e1 ⟨0, j, 0⟩) 1 - singleChain (tuple2 ⟨1, 1, 1⟩ ⟨0, j, 0⟩) 1 +
          singleChain (tuple2 e2 ⟨1, j, 0⟩) 1 - singleChain (tuple2 e2 e1) 1) +
        (singleChain (tuple2 e2 ⟨0, j, 0⟩) 1 - singleChain (tuple2 e12 ⟨0, j, 0⟩) 1 +
          singleChain (tuple2 e1 ⟨0, j + 1, 0⟩) 1 - singleChain (tuple2 e1 e2) 1) +
        (singleChain (tuple2 e12 ⟨0, j, 0⟩) 1 - singleChain (tuple2 ⟨1, 1, 1⟩ ⟨0, j, 0⟩) 1 +
          singleChain (tuple2 e3 ⟨1, j + 1, 0⟩) 1 - singleChain (tuple2 e3 e12) 1) -
        (singleChain (tuple2 ⟨0, 0, j⟩ ⟨1, j, 0⟩) 1 -
          singleChain (tuple2 ⟨0, 1, j⟩ ⟨1, j, 0⟩) 1 +
          singleChain (tuple2 e2 ⟨1, j, j⟩) 1 - singleChain (tuple2 e2 ⟨0, 0, j⟩) 1) +
        (singleChain (tuple2 e2 ⟨1, j, 0⟩) 1 - singleChain (tuple2 ⟨0, 1, j⟩ ⟨1, j, 0⟩) 1 +
          singleChain (tuple2 ⟨0, 0, j⟩ ⟨1, j + 1, 1⟩) 1 -
          singleChain (tuple2 ⟨0, 0, j⟩ e2) 1) -
        (singleChain (tuple2 e3 ⟨1, j + 1, 0⟩) 1 -
          singleChain (tuple2 ⟨0, 0, j + 1⟩ ⟨1, j + 1, 0⟩) 1 +
          singleChain (tuple2 ⟨0, 0, j⟩ ⟨1, j + 1, 1⟩) 1 -
          singleChain (tuple2 ⟨0, 0, j⟩ e3) 1) =
        singleChain (tuple2 ⟨0, 0, j⟩ e3) 1 +
        (singleChain (tuple2 e2 ⟨0, 0, j⟩) 1 - singleChain (tuple2 ⟨0, 0, j⟩ e2) 1) +
        (singleChain (tuple2 ⟨0, j, 0⟩ e1) 1 - singleChain (tuple2 ⟨0, j + 1, 0⟩ e1) 1) +
        (singleChain (tuple2 e1 ⟨0, j + 1, 0⟩) 1 - singleChain (tuple2 e1 ⟨0, j, 0⟩) 1) +
        (singleChain (tuple2 ⟨0, 0, j + 1⟩ ⟨1, j + 1, 0⟩) 1 -
          singleChain (tuple2 ⟨0, 0, j⟩ ⟨1, j, 0⟩) 1) +
        (singleChain (tuple2 e2 e1) 1 - singleChain (tuple2 e1 e2) 1 -
          singleChain (tuple2 e3 e12) 1) := fun j => by abel
    simp_rw [hsimp, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      hshift (fun j => singleChain (tuple2 ⟨0, j, 0⟩ e1) 1),
      hshift (fun j => singleChain (tuple2 e1 ⟨0, j, 0⟩) 1),
      hshift (fun j => singleChain (tuple2 ⟨0, 0, j⟩ ⟨1, j, 0⟩) 1), hconst]
    abel
  have htel :
      boundary 2 (∑ j : ZMod M, ((j + 1 : ZMod M)) •
        (singleChain (tuple3 e2 e3 ⟨0, 0, j⟩) (1 : ZMod M) -
         singleChain (tuple3 e3 e2 ⟨0, 0, j⟩) 1 +
         singleChain (tuple3 e3 ⟨0, 0, j⟩ e2) 1)) =
      -(∑ j : ZMod M,
        (singleChain (tuple2 e2 ⟨0, 0, j⟩) 1 - singleChain (tuple2 ⟨0, 0, j⟩ e2) 1)) := by
    rw [map_sum]
    have hstep : ∀ j : ZMod M,
        boundary 2 (singleChain (tuple3 e2 e3 ⟨0, 0, j⟩) (1 : ZMod M) -
          singleChain (tuple3 e3 e2 ⟨0, 0, j⟩) 1 +
          singleChain (tuple3 e3 ⟨0, 0, j⟩ e2) 1) =
        let w : ZMod M → Chain (Heis M) (ZMod M) 2 := fun c =>
          singleChain (tuple2 e2 ⟨0, 0, c⟩) 1 - singleChain (tuple2 ⟨0, 0, c⟩ e2) 1
        w (j + 1) - w j - w 1 := fun j => by
      simp only [map_add, map_sub, boundary_tuple3]
      have ha1 : e2 * e3 = ⟨0, 1, 1⟩ :=
        by change Heis.mk _ _ _ = Heis.mk _ _ _; simp only [Heis.mk.injEq]; exact ⟨by ring,
          by ring, by ring⟩
      have ha2 : e3 * e2 = ⟨0, 1, 1⟩ :=
        by change Heis.mk _ _ _ = Heis.mk _ _ _; simp only [Heis.mk.injEq]; exact ⟨by ring,
          by ring, by ring⟩
      have ha3 : e3 * (⟨0, 0, j⟩ : Heis M) = ⟨0, 0, j + 1⟩ :=
        by change Heis.mk _ _ _ = Heis.mk _ _ _; simp only [Heis.mk.injEq]; exact ⟨by ring,
          by ring, by ring⟩
      have ha4 : e2 * (⟨0, 0, j⟩ : Heis M) = ⟨0, 1, j⟩ :=
        by change Heis.mk _ _ _ = Heis.mk _ _ _; simp only [Heis.mk.injEq]; exact ⟨by ring,
          by ring, by ring⟩
      have ha5 : (⟨0, 0, j⟩ : Heis M) * e2 = ⟨0, 1, j⟩ :=
        by change Heis.mk _ _ _ = Heis.mk _ _ _; simp only [Heis.mk.injEq]; exact ⟨by ring,
          by ring, by ring⟩
      have he3_eq : e3 = ⟨0, 0, 1⟩ := rfl
      rw [ha1, ha2, ha3, ha4, ha5, he3_eq]; abel
    let w : ZMod M → Chain (Heis M) (ZMod M) 2 := fun c =>
      singleChain (tuple2 e2 ⟨0, 0, c⟩) 1 - singleChain (tuple2 ⟨0, 0, c⟩ e2) 1
    simp_rw [map_smul, hstep, smul_sub, Finset.sum_sub_distrib]
    have htel1 : (∑ j : ZMod M, (j + 1) • w (j + 1)) - (∑ j : ZMod M, (j + 1) • w j) =
        -(∑ j : ZMod M, w j) := by
      have hs1 : (∑ j : ZMod M, (j + 1) • w (j + 1)) = ∑ j : ZMod M, j • w j :=
        hshift (fun j => j • w j)
      rw [hs1, ← Finset.sum_sub_distrib]
      have : ∀ j : ZMod M, j • w j - (j + 1) • w j = -w j := fun j => by
        rw [add_smul, one_smul]; abel
      simp_rw [this, Finset.sum_neg_distrib]
    have htel2 : (∑ j : ZMod M, (j + 1 : ZMod M) • w 1) = 0 := by
      have hss : ∀ s : Finset (ZMod M),
          (∑ j ∈ s, (j + 1 : ZMod M) • w 1) = (∑ j ∈ s, (j + 1 : ZMod M)) • w 1 := fun s => by
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, add_smul (a + 1)]
      rw [hss]
      have hs0 : (∑ j : ZMod M, (j + 1 : ZMod M)) = 0 := by
        exact (Fintype.sum_equiv (Equiv.addRight (1 : ZMod M)) (fun j => j +
          1) (fun j => j) (fun _ => rfl)).trans (sum_zmod_eq_zero hodd)
      -- done
      rw [hs0, zero_smul]
    have htel_eq : (∑ j : ZMod M, (j + 1 : ZMod M) • w (j + 1) - ∑ j : ZMod M,
      (j + 1 : ZMod M) • w j) -
        ∑ j : ZMod M, (j + 1 : ZMod M) • w 1 = -(∑ j : ZMod M, w j) := by
      rw [htel1, htel2, sub_zero]
    have htel_lhs : (∑ j : ZMod M, ((j + 1 : ZMod M) • singleChain (tuple2 e2 ⟨0, 0, j + 1⟩) 1 -
          (j + 1 : ZMod M) • singleChain (tuple2 ⟨0, 0, j + 1⟩ e2) 1) -
        ∑ j : ZMod M, ((j + 1 : ZMod M) • singleChain (tuple2 e2 ⟨0, 0, j⟩) 1 -
          (j + 1 : ZMod M) • singleChain (tuple2 ⟨0, 0, j⟩ e2) 1)) -
        ∑ j : ZMod M, ((j + 1 : ZMod M) • singleChain (tuple2 e2 ⟨0, 0, 1⟩) 1 -
          (j + 1 : ZMod M) • singleChain (tuple2 ⟨0, 0, 1⟩ e2) 1) =
        (∑ j : ZMod M, (j + 1 : ZMod M) • w (j + 1) - ∑ j : ZMod M, (j + 1 : ZMod M) • w j) -
        ∑ j : ZMod M, (j + 1 : ZMod M) • w 1 := by
      simp only [w, smul_sub]
    simp only [Finset.sum_sub_distrib] at htel_lhs
    exact htel_lhs.trans (htel_eq.trans (by simp only [w, Finset.sum_sub_distrib]))
  unfold h3Chain
  rw [Finset.sum_add_distrib, map_add, hcore, htel]
  simp only [zeta2, map_sum, chainMap_single]
  have hfn : ∀ j : ZMod M,
      (fun i : Fin 2 => (centerN M).subtype (tuple2 (nElem j) (nElem 1) i)) =
      tuple2 ⟨0, 0, j⟩ e3 := fun j => by funext i; fin_cases i <;> rfl
  simp_rw [hfn]; abel

/-- Periodic `(2 * d)`-cycle `ζ_{2d} = ∑_{c : Fin d → ZMod M}, [c_0 | 1 | c_1 | 1 | ...]`
in `C_{2d}(centerN M; ZMod M)`. -/
private def zetaTuple {M : ℕ} {d : ℕ} (c : Fin d → ZMod M) : Fin (2 * d) → centerN M :=
  fun i => if i.val % 2 = 0 then nElem (c ⟨i.val / 2, by omega⟩) else nElem 1

private noncomputable def zetaChain (M : ℕ) [NeZero M] (d : ℕ) :
    Chain (centerN M) (ZMod M) (2 * d) :=
  ∑ c : Fin d → ZMod M, singleChain (zetaTuple c) 1

private lemma zetaChain_one (M : ℕ) [NeZero M] : zetaChain M 1 = zeta2 M := by
  unfold zetaChain zeta2
  refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (ZMod M)) _ _ fun c => ?_
  congr 1; funext i; fin_cases i <;> rfl

private lemma boundary_zetaChain (M : ℕ) [NeZero M] {d : ℕ} (hd : 0 < d) :
    boundary (2 * d - 1)
      ((Finsupp.lmapDomain (ZMod M) (ZMod M)
        (fun (h : Fin (2 * d) → centerN M) (u : Fin ((2 * d - 1) + 1)) =>
          h (Fin.cast (by omega) u))) (zetaChain M d)) = 0 := by
  cases d with
  | zero => exact absurd hd (lt_irrefl 0)
  | succ d' =>
    let m : ℕ := 2 * d' + 1
    have hmeq : 2 * (d' + 1) - 1 = m := by dsimp [m]; omega
    unfold zetaChain
    simp only [map_sum, singleChain, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
    have hbd1 : ∀ t : Fin (2 * (d' + 1) - 1 + 1) → centerN M,
        boundary (2 * (d' + 1) - 1) (Finsupp.single t (1 : ZMod M)) =
          boundarySimplex (2 * (d' + 1) - 1) t := fun t => by
      change boundary _ (singleChain t 1) = _; rw [boundary_single, one_smul]
    simp only [hbd1, boundarySimplex, Finset.sum_add_distrib]
    rw [Finset.sum_comm (t := Finset.univ (α := Fin (2 * (d' + 1) - 1)))]
    -- First face `d_0` (dropping `c 0`, independent of `c 0`, vanishes mod `M`):
    have hfirst : (∑ c : Fin (d' + 1) → ZMod M,
        singleChain (fun j : Fin (2 * (d' + 1) - 1) =>
          zetaTuple c (Fin.cast (by omega) j.succ)) (1 : ZMod M)) = 0 := by
      let tailT : (Fin d' → ZMod M) → Fin (2 * (d' + 1) - 1) → centerN M := fun t j =>
        if hev : (j.val + 1) % 2 = 0 then nElem (t ⟨(j.val + 1) / 2 - 1,
          by have := j.isLt; omega⟩) else nElem 1
      have hindep : ∀ (a : ZMod M) (t : Fin d' → ZMod M),
          (fun j : Fin (2 * (d' + 1) - 1) =>
            zetaTuple (Fin.cons a t) (Fin.cast (by omega) j.succ)) = tailT t := fun a t => by
        funext j
        simp only [zetaTuple, Fin.val_cast, Fin.val_succ, tailT]
        by_cases hev : (j.val + 1) % 2 = 0
        · rw [if_pos hev, dif_pos hev]
          let idx : Fin (d' + 1) := ⟨(j.val + 1) / 2, by have := j.isLt; omega⟩
          have hidx : idx = (⟨(j.val + 1) / 2 - 1, by have := j.isLt; omega⟩ : Fin d').succ := by
            ext; simp only [idx, Fin.val_succ]; omega
          change nElem (Fin.cons (α := fun _ => ZMod M) a t idx) = _
          rw [hidx, Fin.cons_succ]
        · rw [if_neg hev, dif_neg hev]
      rw [← (Fin.consEquiv (fun _ : Fin (d' + 1) => ZMod M)).sum_comp]
      change (∑ p : ZMod M × (Fin d' → ZMod M),
        singleChain (fun j => zetaTuple (Fin.cons p.1 p.2) (Fin.cast (by omega) j.succ))
          (1 : ZMod M)) = 0
      rw [Fintype.sum_prod_type_right]
      refine Finset.sum_eq_zero fun t _ => ?_
      simp_rw [hindep]
      simp [Finset.sum_const, ZMod.card, ← Nat.cast_smul_eq_nsmul (ZMod M)]
    -- Pair internal faces `2r` and `2r + 1` for `0 ≤ r < d'`, plus last internal face `2d'`
    -- paired with `d_{2d'+2}`!
    have hnElem_mul : ∀ x y : ZMod M, nElem x * nElem y = nElem (x + y) := fun x y => by
      apply Subtype.ext; refine heis_ext (add_zero 0) (add_zero 0) ?_
      change x + y + 0 * 0 = x + y; ring
    have hpair_cancel : ∀ r : Fin d',
        (∑ c : Fin (d' + 1) → ZMod M,
          singleChain (faceTuple ⟨2 * r.val, by omega⟩
            (fun u : Fin ((2 * (d' + 1) - 1) + 1) => zetaTuple c (Fin.cast (by omega) u)))
            ((-1 : ZMod M) ^ (2 * r.val + 1))) +
        (∑ c : Fin (d' + 1) → ZMod M,
          singleChain (faceTuple ⟨2 * r.val + 1, by omega⟩
            (fun u : Fin ((2 * (d' + 1) - 1) + 1) => zetaTuple c (Fin.cast (by omega) u)))
            ((-1 : ZMod M) ^ (2 * r.val + 2))) = 0 := fun r => by
      have hs1 : (-1 : ZMod M) ^ (2 * r.val + 1) = -1 := by
        rw [pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one]
      have hs2 : (-1 : ZMod M) ^ (2 * r.val + 2) = 1 := by
        rw [show 2 * r.val + 2 = 2 * (r.val + 1) by omega, pow_mul, neg_one_sq, one_pow]
      have hneg1 : ∀ t : Fin (2 * (d' + 1) - 1) → centerN M,
          Finsupp.single t (-1 : ZMod M) = -Finsupp.single t 1 := fun t => by simp
      simp_rw [hs1, hs2, singleChain, hneg1, Finset.sum_neg_distrib]
      refine neg_add_eq_zero.mpr ?_
      -- Bijection `c ↦ Function.update (Function.update c r.castSucc (c r.castSucc - 1)) r.succ
      -- (c r.succ + 1)`
      let sh : (Fin (d' + 1) → ZMod M) ≃ (Fin (d' + 1) → ZMod M) :=
        { toFun := fun c i =>
            if i = r.castSucc then c i - 1 else if i = r.succ then c i + 1 else c i
          invFun := fun c i =>
            if i = r.castSucc then c i + 1 else if i = r.succ then c i - 1 else c i
          left_inv := fun c => by
            funext i; dsimp only
            by_cases h1 : i = r.castSucc
            · simp only [if_pos h1, sub_add_cancel]
            · by_cases h2 : i = r.succ
              · simp only [if_neg h1, if_pos h2, add_sub_cancel_right]
              · simp only [if_neg h1, if_neg h2]
          right_inv := fun c => by
            funext i; dsimp only
            by_cases h1 : i = r.castSucc
            · simp only [if_pos h1, add_sub_cancel_right]
            · by_cases h2 : i = r.succ
              · simp only [if_neg h1, if_pos h2, sub_add_cancel]
              · simp only [if_neg h1, if_neg h2] }
      refine Fintype.sum_equiv sh.symm _ _ fun c => ?_
      congr 1; funext j
      simp only [faceTuple, Fin.lt_def, Fin.ext_iff, Fin.val_cast, Fin.val_castSucc,
        Fin.val_succ, zetaTuple]
      by_cases hj1 : j.val < 2 * r.val
      · have hj2 : j.val < 2 * r.val + 1 := by omega
        rw [if_pos hj1, if_pos hj2]
        split_ifs with hev
        · have hne1 : (⟨j.val / 2, by omega⟩ : Fin (d' + 1)) ≠ r.castSucc := by
            intro h; have := congrArg Fin.val h; simp at this; omega
          have hne2 : (⟨j.val / 2, by omega⟩ : Fin (d' + 1)) ≠ r.succ := by
            intro h; have := congrArg Fin.val h; simp at this; omega
          simp [sh, hne1, hne2]
        · rfl
      · by_cases hj2 : j.val = 2 * r.val
        · have hlt2 : j.val < 2 * r.val + 1 := by omega
          rw [if_neg hj1, if_pos hj2, if_pos hlt2]
          have hev0 : (2 * r.val) % 2 = 0 := by omega
          have hod1 : (2 * r.val + 1) % 2 ≠ 0 := by omega
          have hevj : j.val % 2 = 0 := by omega
          simp only [hev0, hod1, hevj, ↓reduceIte, hnElem_mul]
          have heq1 : (⟨j.val / 2, by omega⟩ : Fin (d' + 1)) = r.castSucc := by
            ext; simp; omega
          have heq0 : (⟨2 * r.val / 2, by omega⟩ : Fin (d' + 1)) = r.castSucc := by
            ext; simp
          rw [heq0, heq1]; exact congrArg nElem (by simp [sh])
        · by_cases hj3 : j.val = 2 * r.val + 1
          · have h1 : ¬ (j.val < 2 * r.val + 1) := by omega
            rw [if_neg hj1, if_neg hj2, if_neg h1, if_pos hj3]
            have hev2 : (j.val + 1) % 2 = 0 := by omega
            have hod1 : (2 * r.val + 1) % 2 ≠ 0 := by omega
            have hev3 : (2 * r.val + 1 + 1) % 2 = 0 := by omega
            simp only [hev2, hod1, hev3, ↓reduceIte, hnElem_mul]
            have heq2 : (⟨(j.val + 1) / 2, by omega⟩ : Fin (d' + 1)) = r.succ := by
              ext; simp; omega
            have heq3 : (⟨(2 * r.val + 1 + 1) / 2, by omega⟩ : Fin (d' + 1)) = r.succ := by
              ext; simp; omega
            have hne1 : r.succ ≠ r.castSucc := fun h => by
              have := congrArg Fin.val h; simp at this
            rw [heq2, heq3]; exact congrArg nElem (by
              simp only [sh, Equiv.coe_fn_symm_mk,
                if_neg hne1, ↓reduceIte]; ring)
          · have h1 : ¬ (j.val < 2 * r.val + 1) := by omega
            rw [if_neg hj1, if_neg hj2, if_neg h1, if_neg hj3]
            split_ifs with hev
            · have hne1 : (⟨(j.val + 1) / 2, by omega⟩ : Fin (d' + 1)) ≠ r.castSucc := by
                intro h; have := congrArg Fin.val h; simp at this; omega
              have hne2 : (⟨(j.val + 1) / 2, by omega⟩ : Fin (d' + 1)) ≠ r.succ := by
                intro h; have := congrArg Fin.val h; simp at this; omega
              simp [sh, hne1, hne2]
            · rfl
    have hlast_cancel :
        (∑ c : Fin (d' + 1) → ZMod M,
          singleChain (faceTuple ⟨2 * d', by omega⟩
            (fun u : Fin ((2 * (d' + 1) - 1) + 1) => zetaTuple c (Fin.cast (by omega) u)))
            ((-1 : ZMod M) ^ (2 * d' + 1))) +
        (∑ c : Fin (d' + 1) → ZMod M,
          singleChain (fun j : Fin (2 * (d' + 1) - 1) =>
            zetaTuple c (Fin.cast (by omega) j.castSucc))
            ((-1 : ZMod M) ^ (2 * (d' + 1) - 1 + 1))) = 0 := by
      have hs1 : (-1 : ZMod M) ^ (2 * d' + 1) = -1 := by
        rw [pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one]
      have hs2 : (-1 : ZMod M) ^ (2 * (d' + 1) - 1 + 1) = 1 := by
        rw [show 2 * (d' + 1) - 1 + 1 = 2 * (d' + 1) by omega, pow_mul, neg_one_sq, one_pow]
      have hneg1 : ∀ t : Fin (2 * (d' + 1) - 1) → centerN M,
          Finsupp.single t (-1 : ZMod M) = -Finsupp.single t 1 := fun t => by simp
      simp_rw [hs1, hs2, singleChain, hneg1, Finset.sum_neg_distrib]
      refine neg_add_eq_zero.mpr ?_
      let shL : (Fin (d' + 1) → ZMod M) ≃ (Fin (d' + 1) → ZMod M) :=
        { toFun := fun c i => if i = Fin.last d' then c i + 1 else c i
          invFun := fun c i => if i = Fin.last d' then c i - 1 else c i
          left_inv := fun c => by funext i; by_cases h : i = Fin.last d' <;> simp [h]
          right_inv := fun c => by funext i; by_cases h : i = Fin.last d' <;> simp [h] }
      refine Fintype.sum_equiv shL _ _ fun c => ?_
      congr 1; funext j
      simp only [faceTuple, Fin.lt_def, Fin.ext_iff, Fin.val_cast, Fin.val_castSucc,
        Fin.val_succ, zetaTuple]
      by_cases hlt : j.val < 2 * d'
      · rw [if_pos hlt]
        split_ifs with hev
        · have hne : (⟨j.val / 2, by omega⟩ : Fin (d' + 1)) ≠ Fin.last d' := by
            intro h; have := congrArg Fin.val h; simp at this; omega
          simp [shL, hne]
        · rfl
      · have heq : j.val = 2 * d' := by omega
        rw [if_neg hlt, if_pos heq]
        have hev0 : (2 * d') % 2 = 0 := by omega
        have hod1 : (2 * d' + 1) % 2 ≠ 0 := by omega
        have hevj : j.val % 2 = 0 := by omega
        simp only [hev0, hod1, hevj, ↓reduceIte, hnElem_mul]
        have hl1 : (⟨2 * d' / 2, by omega⟩ : Fin (d' + 1)) = Fin.last d' := by ext; simp
        have hl2 : (⟨j.val / 2, by omega⟩ : Fin (d' + 1)) = Fin.last d' := by ext; simp; omega
        rw [hl1, hl2]; dsimp only [shL]; simp only [Equiv.coe_fn_mk, ↓reduceIte]
    -- Reassemble the internal sum into the `d'` canceling pairs + the `2 * d'` term!
    let F : Fin (2 * (d' + 1) - 1) → Chain (centerN M) (ZMod M) (2 * (d' + 1) - 1) :=
      fun i => ∑ c : Fin (d' + 1) → ZMod M,
        singleChain (faceTuple i
          (fun u : Fin ((2 * (d' + 1) - 1) + 1) => zetaTuple c (Fin.cast (by omega) u)))
          ((-1 : ZMod M) ^ (i.val + 1))
    have hsplit_int : (∑ i : Fin (2 * (d' + 1) - 1), F i) =
        (∑ r : Fin d', (F ⟨2 * r.val, by omega⟩ + F ⟨2 * r.val + 1, by omega⟩)) +
        F ⟨2 * d', by omega⟩ := by
      have : ∀ t : ℕ, ∀ ht : 2 * t + 1 ≤ 2 * (d' + 1) - 1,
          (∑ i ∈ Finset.univ.filter (fun i : Fin (2 * (d' + 1) - 1) => i.val < 2 * t + 1),
            F i) =
          (∑ r : Fin t, (F ⟨2 * r.val, by omega⟩ + F ⟨2 * r.val + 1, by omega⟩)) +
          F ⟨2 * t, by omega⟩ := by
        intro t
        induction t with
        | zero =>
          intro ht
          have hset : Finset.univ.filter
              (fun i : Fin (2 * (d' + 1) - 1) => i.val < 1) = {⟨0, by omega⟩} := by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
              Fin.ext_iff]; omega
          rw [hset, Finset.sum_singleton]; simp
        | succ t ih =>
          intro ht
          have h1 : Finset.univ.filter
              (fun i : Fin (2 * (d' + 1) - 1) => i.val < 2 * (t + 1) + 1) =
              insert ⟨2 * t + 2, by omega⟩ (insert ⟨2 * t + 1, by omega⟩
                (Finset.univ.filter fun i => i.val < 2 * t + 1)) := by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_insert, Fin.ext_iff]; omega
          have hni1 : (⟨2 * t + 2, by omega⟩ : Fin (2 * (d' + 1) - 1)) ∉
              insert ⟨2 * t + 1, by omega⟩ (Finset.univ.filter fun i => i.val < 2 * t + 1) := by
            simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and,
              Fin.ext_iff]; omega
          have hni2 : (⟨2 * t + 1, by omega⟩ : Fin (2 * (d' + 1) - 1)) ∉
              Finset.univ.filter (fun i => i.val < 2 * t + 1) := by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
          rw [h1, Finset.sum_insert hni1, Finset.sum_insert hni2, ih (by omega),
            Fin.sum_univ_castSucc]
          simp only [Fin.val_castSucc, Fin.val_last, show 2 * (t + 1) = 2 * t + 2 by omega]; abel
      have hall := this d' (by omega)
      have huniv : Finset.univ.filter
          (fun i : Fin (2 * (d' + 1) - 1) => i.val < 2 * d' + 1) = Finset.univ :=
        Finset.filter_true_of_mem fun i _ => by have := i.isLt; omega
      rwa [huniv] at hall
    change _ + (∑ i, F i) + _ = 0
    rw [hfirst, zero_add, hsplit_int, Finset.sum_congr rfl fun r _ => hpair_cancel r,
      Finset.sum_const_zero, zero_add]
    exact hlast_cancel

/-- Vanishing of the quotient pushforward of `zetaChain M d` for all `d ≥ 1`. -/
private lemma chainMap_quot_zetaChain (M : ℕ) [NeZero M] {d : ℕ} (hd : 0 < d) :
    chainMap ((QuotientGroup.mk' (centerN M)).comp (centerN M).subtype) (2 * d)
      (zetaChain M d) = 0 := by
  unfold zetaChain
  simp only [map_sum, chainMap_single]
  have h1 : ∀ c : Fin d → ZMod M,
      (fun i : Fin (2 * d) =>
        ((QuotientGroup.mk' (centerN M)).comp (centerN M).subtype) (zetaTuple c i)) =
      fun _ => 1 := fun c => by
    funext i; simp
  simp_rw [h1]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_pi]
  simp only [ZMod.card, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul (ZMod M), Nat.cast_pow, ZMod.natCast_self, zero_pow hd.ne',
    zero_smul]

/-! ### Exact pairing `<x^p, shuf(zeta2, zeta_{2(p-1)})> = p` in `ZMod M` -/

private lemma sum_carryNat_one_right {M : ℕ} [NeZero M] (hM : 2 ≤ M) :
    (∑ r : ZMod M, (carryNat r 1 : ZMod M)) = 1 := by
  have hv1 : (1 : ZMod M).val = 1 := ZMod.val_one'' (by omega)
  have hterm : ∀ r : ZMod M, (carryNat r 1 : ZMod M) = if r = -1 then 1 else 0 := fun r => by
    unfold carryNat; rw [hv1]
    have hlt : r.val < M := r.val_lt
    by_cases hr : r.val = M - 1
    · have hreq : r = -1 := by
        have : (r.val : ZMod M) = ((M - 1 : ℕ) : ZMod M) := congrArg Nat.cast hr
        rw [ZMod.natCast_zmod_val, Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub,
          Nat.cast_one] at this
        exact this
      rw [if_pos hreq, hr, show M - 1 + 1 = M by omega, Nat.div_self (by omega), Nat.cast_one]
    · have hrne : r ≠ -1 := by
        intro heq; apply hr; subst heq
        have h1ne : (1 : ZMod M) ≠ 0 := fun h0 => by
          have := congrArg ZMod.val h0; rw [hv1, ZMod.val_zero] at this; omega
        rw [ZMod.neg_val, if_neg h1ne, hv1]
      rw [if_neg hrne, Nat.div_eq_of_lt (by omega), Nat.cast_zero]
  simp [hterm]

private lemma sum_carryNat_one_left {M : ℕ} [NeZero M] (hM : 2 ≤ M) :
    (∑ r : ZMod M, (carryNat 1 r : ZMod M)) = 1 := by
  have : ∀ r : ZMod M, carryNat 1 r = carryNat r 1 := fun r => by
    simp [carryNat, Nat.add_comm]
  simp_rw [this]; exact sum_carryNat_one_right hM

private lemma carryNat_one_one {M : ℕ} [NeZero M] (hM : 3 ≤ M) :
    (carryNat (1 : ZMod M) 1 : ZMod M) = 0 := by
  have hv1 : (1 : ZMod M).val = 1 := ZMod.val_one'' (by omega)
  unfold carryNat; rw [hv1, Nat.div_eq_of_lt (by omega), Nat.cast_zero]

private lemma sum_carryNat_both {M : ℕ} [NeZero M] (hodd : Odd M) :
    (∑ r : ZMod M, ∑ s : ZMod M, (carryNat r s : ZMod M)) = 0 := by
  have hrow : ∀ r : ZMod M, (∑ s : ZMod M, carryNat r s) = r.val := fun r => by
    have hterm : ∀ s : ZMod M, carryNat r s = if M ≤ r.val + s.val then 1 else 0 := fun s => by
      unfold carryNat
      have hr := r.val_lt; have hs := s.val_lt
      split_ifs with hge
      · exact le_antisymm (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)))
          ((Nat.le_div_iff_mul_le (by omega)).mpr (by omega))
      · exact Nat.div_eq_of_lt (by omega)
    simp_rw [hterm]
    rw [Finset.sum_boole, Nat.cast_id]
    have hbij : (Finset.univ.filter fun s : ZMod M => M ≤ r.val + s.val).card =
        (Finset.Ico (M - r.val) M).card := by
      refine Finset.card_bij (fun s _ => s.val)
        (fun s hs => by
          have hge := (Finset.mem_filter.mp hs).2
          exact Finset.mem_Ico.mpr ⟨by omega, s.val_lt⟩)
        (fun _ _ _ _ h => ZMod.val_injective M h)
        (fun k hk => by
          obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hk
          refine ⟨(k : ZMod M), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
            ZMod.val_natCast_of_lt h2⟩
          rw [ZMod.val_natCast_of_lt h2]; omega)
    rw [hbij, Nat.card_Ico]; have := r.val_lt; omega
  have hcast : ∀ r : ZMod M, (∑ s : ZMod M, (carryNat r s : ZMod M)) = r := fun r => by
    rw [← Nat.cast_sum, hrow, ZMod.natCast_zmod_val]
  simp_rw [hcast]; exact sum_zmod_eq_zero hodd

private lemma sum_slot_prod_eq_zero {M p : ℕ} [NeZero M] (hodd : Odd M)
    (slot : Fin (2 * p) → Option (Fin p))
    (hinj : ∀ {u₁ u₂ : Fin (2 * p)} {idx : Fin p},
      slot u₁ = some idx → slot u₂ = some idx → u₁ = u₂)
    (l₀ i₁ i₂ : Fin p) (hne12 : i₁ ≠ i₂)
    (hi₁ : slot ⟨2 * l₀.val, by omega⟩ = some i₁)
    (hi₂ : slot ⟨2 * l₀.val + 1, by omega⟩ = some i₂) :
    (∑ v : Fin p → ZMod M,
      ∏ l : Fin p,
        (carryNat
          (match slot ⟨2 * l.val, by omega⟩ with | some idx => v idx | none => 1)
          (match slot ⟨2 * l.val + 1, by omega⟩ with | some idx => v idx | none => 1) :
          ZMod M)) = 0 := by
  let Rest := {idx : Fin p // idx ≠ i₁ ∧ idx ≠ i₂}
  let splitV : (ZMod M × ZMod M) × (Rest → ZMod M) ≃ (Fin p → ZMod M) :=
    { toFun := fun ⟨⟨r, s⟩, w⟩ idx =>
        if h1 : idx = i₁ then r else if h2 : idx = i₂ then s else w ⟨idx, h1, h2⟩
      invFun := fun v => (⟨v i₁, v i₂⟩, fun idx => v idx.1)
      left_inv := fun ⟨⟨r, s⟩, w⟩ => by
        ext
        · simp
        · simp [hne12.symm]
        · rename_i idx; simp [idx.2.1, idx.2.2]
      right_inv := fun v => by
        funext idx; dsimp only
        by_cases h1 : idx = i₁
        · subst h1; simp
        · by_cases h2 : idx = i₂
          · subst h2; simp [h1]
          · simp [h1, h2] }
  let valAt : (Fin p → ZMod M) → Fin (2 * p) → ZMod M := fun v u =>
    match slot u with | some idx => v idx | none => 1
  change (∑ v : Fin p → ZMod M, ∏ l : Fin p,
    (carryNat (valAt v ⟨2 * l.val, by omega⟩) (valAt v ⟨2 * l.val + 1, by omega⟩) : ZMod M)) = 0
  rw [← splitV.sum_comp, Fintype.sum_prod_type_right]
  refine Finset.sum_eq_zero fun w _ => ?_
  have hfac : ∀ rs : ZMod M × ZMod M,
      (∏ l : Fin p, (carryNat (valAt (splitV (rs, w)) ⟨2 * l.val, by omega⟩)
        (valAt (splitV (rs, w)) ⟨2 * l.val + 1, by omega⟩) : ZMod M)) =
      (carryNat rs.1 rs.2 : ZMod M) *
        ∏ l ∈ Finset.univ.erase l₀, (carryNat (valAt (splitV ((0, 0), w)) ⟨2 * l.val, by omega⟩)
          (valAt (splitV ((0, 0), w)) ⟨2 * l.val + 1, by omega⟩) : ZMod M) := by
    rintro ⟨r, s⟩
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l₀)]
    congr 1
    · simp only [valAt, hi₁, hi₂, splitV, Equiv.coe_fn_mk, ↓reduceDIte, dif_neg hne12.symm]
    · refine Finset.prod_congr rfl fun l hl => ?_
      have hne_l : l ≠ l₀ := (Finset.mem_erase.mp hl).1
      have hsame : ∀ (u : Fin (2 * p)), u.val / 2 = l.val →
          valAt (splitV ((r, s), w)) u = valAt (splitV ((0, 0), w)) u := fun u hu => by
        dsimp only [valAt]
        cases hs : slot u with
        | none => rfl
        | some idx =>
          have hn1 : idx ≠ i₁ := fun h => by
            have := congrArg Fin.val (hinj (h ▸ hs) hi₁); dsimp at this
            exact hne_l (Fin.ext (by omega))
          have hn2 : idx ≠ i₂ := fun h => by
            have := congrArg Fin.val (hinj (h ▸ hs) hi₂); dsimp at this
            exact hne_l (Fin.ext (by omega))
          simp only [splitV, Equiv.coe_fn_mk, dif_neg hn1, dif_neg hn2]
      rw [hsame _ (by dsimp; omega), hsame _ (by dsimp; omega)]
  rw [Finset.sum_congr rfl fun rs _ => hfac rs, ← Finset.sum_mul,
    Fintype.sum_prod_type, sum_carryNat_both hodd, zero_mul]

private lemma pair_xPow_shuffle_zeta {M p : ℕ} [NeZero M]
    (hodd : Odd M) (hM : 3 ≤ M) (hp : 2 ≤ p) :
    let xN := cochainPull (centerN M).subtype (xtilde M)
    let e : Fin (2 * p) ≃ Fin (2 + 2 * (p - 1)) := Fin.castOrderIso (by omega) |>.toEquiv
    pair (cochainPow xN p)
      ((Finsupp.lmapDomain (ZMod M) (ZMod M)
        (fun (h : Fin (2 + 2 * (p - 1)) → centerN M) (u : Fin (2 * p)) => h (e u)))
        (shuffleChain (zeta2 M) (zetaChain M (p - 1)))) = (p : ZMod M) := by
  intro xN e
  unfold zeta2 zetaChain
  have hexp :
      shuffleChain (∑ j : ZMod M, singleChain (tuple2 (nElem j) (nElem 1)) (1 : ZMod M))
        (∑ c : Fin (p - 1) → ZMod M, singleChain (zetaTuple c) (1 : ZMod M)) =
      ∑ S ∈ Shuffles 2 (2 * (p - 1)), ∑ j : ZMod M, ∑ c : Fin (p - 1) → ZMod M,
        singleChain (mergeTuple S (tuple2 (nElem j) (nElem 1)) (zetaTuple c))
          ((-1 : ZMod M) ^ shuffleInv S) := by
    have hL : ∀ (s : Finset (ZMod M)),
        shuffleChain (∑ j ∈ s, singleChain (tuple2 (nElem j) (nElem 1)) (1 : ZMod M))
          (∑ c : Fin (p - 1) → ZMod M, singleChain (zetaTuple c) (1 : ZMod M)) =
        ∑ j ∈ s, ∑ c : Fin (p - 1) → ZMod M,
          shuffleSimplex (tuple2 (nElem j) (nElem 1)) (zetaTuple c) := by
      intro s; induction s using Finset.induction_on with
      | empty => simp [shuffleChain_zero_left]
      | insert j s hj ih =>
        rw [Finset.sum_insert hj, shuffleChain_add_left, ih, Finset.sum_insert hj]
        congr 1
        have hR : ∀ (t : Finset (Fin (p - 1) → ZMod M)),
            shuffleChain (singleChain (tuple2 (nElem j) (nElem 1)) (1 : ZMod M))
              (∑ c ∈ t, singleChain (zetaTuple c) (1 : ZMod M)) =
            ∑ c ∈ t, shuffleSimplex (tuple2 (nElem j) (nElem 1)) (zetaTuple c) := by
          intro t; induction t using Finset.induction_on with
          | empty => simp [shuffleChain_zero_right]
          | insert c t hc ihR =>
            rw [Finset.sum_insert hc, shuffleChain_add_right, ihR, Finset.sum_insert hc,
              shuffleChain_single, one_mul, one_smul]
        exact hR Finset.univ
    rw [hL Finset.univ]
    simp only [shuffleSimplex]
    trans (∑ j : ZMod M, ∑ S ∈ Shuffles 2 (2 * (p - 1)), ∑ c : Fin (p - 1) → ZMod M,
        singleChain (mergeTuple S (tuple2 (nElem j) (nElem 1)) (zetaTuple c)) ((-1 : ZMod M) ^
          shuffleInv S))
    · exact Finset.sum_congr rfl fun j _ => Finset.sum_comm
    · exact Finset.sum_comm
  -- Expand sum cleanly
  rw [hexp]
  simp only [map_sum, singleChain, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, pair_sum]
  have hps : ∀ t (r : ZMod M),
    pair (cochainPow xN p) (Finsupp.single t r) = r * cochainPow xN p t :=
      fun t r => pair_single _ t r
  simp only [hps]
  -- Pull `(-1) ^ shuffleInv S` out and evaluate the inner sum over `v : Fin p → ZMod M`!
  let diagS : Fin p → Finset (Fin (2 + 2 * (p - 1))) := fun a =>
    {e ⟨2 * a.val, by omega⟩, e ⟨2 * a.val + 1, by omega⟩}
  have hdiag_inj : Function.Injective diagS := by
    intro a₁ a₂ heq
    have hmem : e ⟨2 * a₁.val, by omega⟩ ∈ diagS a₂ := heq ▸ Finset.mem_insert_self _ _
    simp only [diagS, Finset.mem_insert, Finset.mem_singleton, e.apply_eq_iff_eq,
      Fin.ext_iff] at hmem
    ext; omega
  have hdiag_mem : ∀ a : Fin p, diagS a ∈ Shuffles 2 (2 * (p - 1)) := fun a => by
    simp only [Shuffles, Finset.mem_filter, Finset.mem_univ, true_and, diagS]
    refine Finset.card_pair ?_
    intro heq; have := congrArg Fin.val (e.injective heq); dsimp at this; omega
  have hterm_S : ∀ S ∈ Shuffles 2 (2 * (p - 1)),
      (∑ j : ZMod M, ∑ c : Fin (p - 1) → ZMod M,
        (-1 : ZMod M) ^ shuffleInv S *
          cochainPow xN p (fun u =>
            mergeTuple S (tuple2 (nElem j) (nElem 1)) (zetaTuple c) (e u))) =
      if S ∈ Finset.image diagS Finset.univ then 1 else 0 := by
    intro S hS
    -- Combine `(j, c)` into `v : Fin p → ZMod M` via `Fin.cons j c`
    simp_rw [← Finset.mul_sum]
    have hcons :
        (∑ j : ZMod M, ∑ c : Fin (p - 1) → ZMod M,
          cochainPow xN p (fun u =>
            mergeTuple S (tuple2 (nElem j) (nElem 1)) (zetaTuple c) (e u))) =
        ∑ v : Fin p → ZMod M,
          cochainPow xN p (fun u =>
            mergeTuple S (tuple2 (nElem (v ⟨0, by omega⟩)) (nElem 1))
              (zetaTuple (fun t : Fin (p - 1) => v ⟨t.val + 1, by omega⟩)) (e u)) := by
      let eqv : ZMod M × (Fin (p - 1) → ZMod M) ≃ (Fin p → ZMod M) :=
        { toFun := fun q i => if h0 : i.val = 0 then q.1 else q.2 ⟨i.val - 1, by omega⟩
          invFun := fun v => (v ⟨0, by omega⟩, fun t => v ⟨t.val + 1, by omega⟩)
          left_inv := fun ⟨j, c⟩ => by simp
          right_inv := fun v => by
            funext i; by_cases h0 : i.val = 0
            · simp [h0]; congr 1; ext; exact h0.symm
            · simp [h0]; congr 1; ext; dsimp; omega }
      refine (Fintype.sum_prod_type (fun jc : ZMod M × (Fin (p - 1) → ZMod M) =>
        cochainPow xN p (fun u => mergeTuple S (tuple2 (nElem jc.1) (nElem 1)) (zetaTuple jc.2) (e
          u)))).symm.trans ?_
      refine Fintype.sum_equiv eqv _ _ fun ⟨j, c⟩ => ?_
      have hv0 : eqv (j, c) ⟨0, by omega⟩ = j := by simp [eqv]
      have hvt : (fun t : Fin (p - 1) => eqv (j, c) ⟨t.val + 1, by omega⟩) = c := by
        funext t; simp [eqv]
      dsimp only; rw [hv0, hvt]
    rw [hcons]
    -- Describe each slot `u : Fin (2 * p)` as either `some (idx : Fin p)` (variable `v idx`) or
    -- `none` (constant `1`)!
    let _instNeZeroP : NeZero p := ⟨by omega⟩
    let slot : Fin (2 * p) → Option (Fin p) := fun u =>
      if hA : e u ∈ S then
        if rankIn S (e u) = 0 then some ⟨0, by omega⟩ else none
      else
        if (rankIn Sᶜ (e u)) % 2 = 0 then
          some ⟨rankIn Sᶜ (e u) / 2 + 1, by
            have := Nat.lt_of_lt_of_eq (rankIn_lt_card (Finset.mem_compl.mpr hA))
              (card_compl_of_mem_shuffles hS)
            omega⟩
        else none
    have hslot_eval : ∀ (v : Fin p → ZMod M) (u : Fin (2 * p)),
        (mergeTuple S (tuple2 (nElem (v ⟨0, by omega⟩)) (nElem 1))
          (zetaTuple (fun t : Fin (p - 1) => v ⟨t.val + 1, by omega⟩)) (e u)).1.c =
        match slot u with
        | some idx => v idx
        | none => 1 := fun v u => by
      by_cases hA : e u ∈ S
      · rw [mergeTuple_mem hS _ _ hA]
        have hlt : rankIn S (e u) < 2 :=
          Nat.lt_of_lt_of_eq (rankIn_lt_card hA) (Finset.mem_filter.mp hS).2
        by_cases hr0 : rankIn S (e u) = 0
        · have hidx : (⟨rankIn S (e u),
          Nat.lt_of_lt_of_eq (rankIn_lt_card hA) (Finset.mem_filter.mp hS).2⟩ : Fin 2) = 0 :=
            Fin.ext hr0
          rw [hidx]; simp only [slot, dif_pos hA, if_pos hr0, tuple2, nElem]; rfl
        · have hr1 : rankIn S (e u) = 1 := by omega
          have hidx : (⟨rankIn S (e u),
            Nat.lt_of_lt_of_eq (rankIn_lt_card hA) (Finset.mem_filter.mp hS).2⟩ : Fin 2) = 1 :=
              Fin.ext hr1
          rw [hidx]; simp only [slot, dif_pos hA, if_neg hr0, tuple2, nElem]; rfl
      · rw [mergeTuple_not_mem hS _ _ hA]
        simp only [slot, dif_neg hA, zetaTuple]
        by_cases hev : rankIn Sᶜ (e u) % 2 = 0
        · simp only [if_pos hev, nElem]
        · simp only [if_neg hev, nElem]
    have hslot_inj : ∀ {u₁ u₂ : Fin (2 * p)} {idx : Fin p},
        slot u₁ = some idx → slot u₂ = some idx → u₁ = u₂ := by
      intro u₁ u₂ idx h1 h2
      have hinj_rk : ∀ {T : Finset (Fin (2 + 2 * (p - 1)))} {w₁ w₂},
          w₁ ∈ T → w₂ ∈ T → rankIn T w₁ = rankIn T w₂ → w₁ = w₂ := by
        intro T w₁ w₂ hw1 hw2 hrk
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hlt
        · have : rankIn T w₁ < rankIn T w₂ := Finset.card_lt_card
            ⟨fun x hx => Finset.mem_filter.mpr
              ⟨(Finset.mem_filter.mp hx).1, lt_trans (Finset.mem_filter.mp hx).2 hlt⟩,
              fun hs => (lt_irrefl w₁)
                (Finset.mem_filter.mp (hs (Finset.mem_filter.mpr ⟨hw1, hlt⟩))).2⟩
          omega
        · have : rankIn T w₂ < rankIn T w₁ := Finset.card_lt_card
            ⟨fun x hx => Finset.mem_filter.mpr
              ⟨(Finset.mem_filter.mp hx).1, lt_trans (Finset.mem_filter.mp hx).2 hlt⟩,
              fun hs => (lt_irrefl w₂)
                (Finset.mem_filter.mp (hs (Finset.mem_filter.mpr ⟨hw2, hlt⟩))).2⟩
          omega
      by_cases hA1 : e u₁ ∈ S <;> by_cases hA2 : e u₂ ∈ S
      · simp only [slot, hA1, hA2, ↓reduceDIte] at h1 h2
        split_ifs at h1 with hr1; split_ifs at h2 with hr2
        exact e.injective (hinj_rk hA1 hA2 (hr1.trans hr2.symm))
      · simp only [slot, hA1, hA2, ↓reduceDIte] at h1 h2
        split_ifs at h1; split_ifs at h2
        have h1v := congrArg Fin.val (Option.some.inj h1)
        have h2v := congrArg Fin.val (Option.some.inj h2)
        dsimp at h1v h2v; omega
      · simp only [slot, hA1, hA2, ↓reduceDIte] at h1 h2
        split_ifs at h1; split_ifs at h2
        have h1v := congrArg Fin.val (Option.some.inj h1)
        have h2v := congrArg Fin.val (Option.some.inj h2)
        dsimp at h1v h2v; omega
      · simp only [slot, hA1, hA2, ↓reduceDIte] at h1 h2
        split_ifs at h1 with he1; split_ifs at h2 with he2
        have h1v := congrArg Fin.val (Option.some.inj h1)
        have h2v := congrArg Fin.val (Option.some.inj h2)
        dsimp at h1v h2v
        exact e.injective (hinj_rk (Finset.mem_compl.mpr hA1)
          (Finset.mem_compl.mpr hA2) (by omega))
    -- Write `S = {w₀, w₁}` with `w₀ < w₁`!
    have hc2 : S.card = 2 := (Finset.mem_filter.mp hS).2
    obtain ⟨w₀, w₁, hw_ne, hS_pair⟩ := Finset.card_eq_two.mp hc2
    obtain ⟨u₀, u₁, hlt_u, hS_eq⟩ :
        ∃ u₀ u₁ : Fin (2 * p), u₀ < u₁ ∧ S = {e u₀, e u₁} := by
      rcases lt_or_gt_of_ne (e.symm.injective.ne hw_ne) with h | h
      · exact ⟨e.symm w₀, e.symm w₁, h, by simp [hS_pair]⟩
      · exact ⟨e.symm w₁, e.symm w₀, h, by rw [Finset.pair_comm] at hS_pair; simp [hS_pair]⟩
    have he_mono : ∀ {x y : Fin (2 * p)}, e x < e y ↔ x < y :=
      fun {x y} => (Fin.castOrderIso (by omega)).lt_iff_lt
    have hrkS_u0 : rankIn S (e u₀) = 0 := by
      unfold rankIn; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro w hw; rw [hS_eq] at hw
      rcases Finset.mem_insert.mp hw with rfl | hw
      · exact lt_irrefl _
      · rw [Finset.mem_singleton.mp hw, he_mono]; exact not_lt_of_gt hlt_u
    have hrkS_u1 : rankIn S (e u₁) = 1 := by
      unfold rankIn
      have hset : S.filter (fun w => w < e u₁) = {e u₀} := by
        ext w; simp only [hS_eq, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl, h⟩
          · rfl
          · exact absurd h (lt_irrefl _)
        · rintro rfl; exact ⟨Or.inl rfl, he_mono.mpr hlt_u⟩
      simp [hset]
    by_cases hdiag : S ∈ Finset.image diagS Finset.univ
    · -- `S = diagS a`, so `u₀ = 2a, u₁ = 2a + 1`, `shuffleInv S = 4a` (even!), and every block
      -- `l` is `(some idx_l, none)` with `p` distinct variables, giving `1^p = 1`!
      rw [if_pos hdiag]
      obtain ⟨a, _, hSa⟩ := Finset.mem_image.mp hdiag
      have hu01 : u₀.val = 2 * a.val ∧ u₁.val = 2 * a.val + 1 := by
        have h0 : e u₀ ∈ diagS a := hSa ▸ hS_eq ▸ Finset.mem_insert_self _ _
        have h1 : e u₁ ∈ diagS a :=
          hSa ▸ hS_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        simp only [diagS, Finset.mem_insert, Finset.mem_singleton, e.apply_eq_iff_eq,
          Fin.ext_iff] at h0 h1
        have : u₀.val < u₁.val := hlt_u
        omega
      have hinv_even : (-1 : ZMod M) ^ shuffleInv S = 1 := by
        have hne01 : e u₀ ≠ e u₁ := e.injective.ne (ne_of_lt hlt_u)
        unfold shuffleInv
        rw [hS_eq, Finset.sum_pair hne01]
        have hc0 := rankIn_add_compl S (e u₀)
        have hc1 := rankIn_add_compl S (e u₁)
        rw [hrkS_u0] at hc0; rw [hrkS_u1] at hc1
        have hv0 : (e u₀).val = 2 * a.val := hu01.1
        have hv1 : (e u₁).val = 2 * a.val + 1 := hu01.2
        have hexp : rankIn Sᶜ (e u₀) + rankIn Sᶜ (e u₁) = 2 * (2 * a.val) := by omega
        rw [← hS_eq, hexp, pow_mul, neg_one_sq, one_pow]
      rw [hinv_even, one_mul]
      -- Each block `l : Fin p` has `slot (2l) = some (π l)` and `slot (2l + 1) = none`
      let π : Fin p → Fin p := fun l =>
        if l.val = a.val then ⟨0, by omega⟩
        else if hlt_la : l.val < a.val then ⟨l.val + 1, Nat.lt_of_le_of_lt hlt_la a.isLt⟩
        else ⟨l.val, l.isLt⟩
      have hπ_bij : Function.Bijective π := by
        refine (Fintype.bijective_iff_injective_and_card π).mpr ⟨?_, rfl⟩
        intro l₁ l₂ heq
        have hv := congrArg Fin.val heq
        dsimp only [π] at hv
        have h1lt := l₁.isLt; have h2lt := l₂.isLt; have halt := a.isLt
        by_cases e1 : l₁.val = a.val <;> by_cases e2 : l₂.val = a.val
        · exact Fin.ext (e1.trans e2.symm)
        · by_cases c2 : l₂.val < a.val <;> simp only [e1, e2, c2, ↓reduceIte,
          ↓reduceDIte] at hv <;> omega
        · by_cases c1 : l₁.val < a.val <;> simp only [e1, e2, c1, ↓reduceIte,
          ↓reduceDIte] at hv <;> omega
        · by_cases c1 : l₁.val < a.val <;> by_cases c2 : l₂.val < a.val <;>
            simp only [e1, e2, c1, c2, ↓reduceIte, ↓reduceDIte] at hv <;> exact Fin.ext (by omega)
      have hblock : ∀ (v : Fin p → ZMod M),
          cochainPow xN p (fun u =>
            mergeTuple S (tuple2 (nElem (v ⟨0, by omega⟩)) (nElem 1))
              (zetaTuple (fun t : Fin (p - 1) => v ⟨t.val + 1, by omega⟩)) (e u)) =
          ∏ l : Fin p, (carryNat (v (π l)) 1 : ZMod M) := fun v => by
        rw [cochainPow_eval]
        refine Finset.prod_congr rfl fun l _ => ?_
        dsimp only [xN]; rw [xN_eval]
        simp only [Fin.val_zero, Fin.val_one, add_zero, hslot_eval]
        let x0 : Fin (2 * p) := ⟨2 * l.val, by omega⟩
        let x1 : Fin (2 * p) := ⟨2 * l.val + 1, by omega⟩
        have hs0 : slot x0 = some (π l) := by
          by_cases hla : l.val = a.val
          · have hx0 : x0 = u₀ := Fin.ext (by dsimp [x0]; omega)
            have hm0 : e u₀ ∈ S := by simp [hS_eq]
            rw [hx0]; simp only [slot, dif_pos hm0, if_pos hrkS_u0, π, if_pos hla]
          · have hnA : e x0 ∉ S := by
              simp only [hS_eq, Finset.mem_insert, Finset.mem_singleton, e.apply_eq_iff_eq,
                Fin.ext_iff, x0]; omega
            have hrc := rankIn_add_compl S (e x0)
            have hrS : rankIn S (e x0) = if l.val < a.val then 0 else 2 := by
              unfold rankIn
              by_cases hlt : l.val < a.val
              · rw [if_pos hlt, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
                intro w hw; simp only [hS_eq, Finset.mem_insert, Finset.mem_singleton] at hw
                rcases hw with rfl | rfl <;> (rw [he_mono, Fin.lt_def]; dsimp [x0]; omega)
              · rw [if_neg hlt]
                have hfl : S.filter (fun w => w < e x0) = S := by
                  refine Finset.filter_true_of_mem fun w hw => ?_
                  simp only [hS_eq, Finset.mem_insert, Finset.mem_singleton] at hw
                  rcases hw with rfl | rfl <;> (rw [he_mono, Fin.lt_def]; dsimp [x0]; omega)
                rw [hfl, hc2]
            have hvx : (e x0).val = 2 * l.val := rfl
            by_cases hlt : l.val < a.val
            · rw [if_pos hlt] at hrS
              have hrc0 : rankIn Sᶜ (e x0) = 2 * l.val := by omega
              simp only [slot, dif_neg hnA, hrc0, Nat.mul_mod_right, ↓reduceIte,
                Nat.mul_div_cancel_left _ two_pos, π, if_neg hla, dif_pos hlt]
            · rw [if_neg hlt] at hrS
              have hrc0 : rankIn Sᶜ (e x0) = 2 * (l.val - 1) := by omega
              simp only [slot, dif_neg hnA, hrc0, Nat.mul_mod_right, ↓reduceIte,
                Nat.mul_div_cancel_left _ two_pos, π, if_neg hla, dif_neg hlt, Option.some.injEq,
                  Fin.ext_iff]
              omega
        have hs1 : slot x1 = none := by
          by_cases hla : l.val = a.val
          · have hx1 : x1 = u₁ := Fin.ext (by dsimp [x1]; omega)
            have hm1 : e u₁ ∈ S := by simp [hS_eq]
            rw [hx1]; simp only [slot, dif_pos hm1, hrkS_u1]; rfl
          · have hnA : e x1 ∉ S := by
              simp only [hS_eq, Finset.mem_insert, Finset.mem_singleton, e.apply_eq_iff_eq,
                Fin.ext_iff, x1]; omega
            have hrc := rankIn_add_compl S (e x1)
            have hrS : rankIn S (e x1) = if l.val < a.val then 0 else 2 := by
              unfold rankIn
              by_cases hlt : l.val < a.val
              · rw [if_pos hlt, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
                intro w hw; simp only [hS_eq, Finset.mem_insert, Finset.mem_singleton] at hw
                rcases hw with rfl | rfl <;> (rw [he_mono, Fin.lt_def]; dsimp [x1]; omega)
              · rw [if_neg hlt]
                have hfl : S.filter (fun w => w < e x1) = S := by
                  refine Finset.filter_true_of_mem fun w hw => ?_
                  simp only [hS_eq, Finset.mem_insert, Finset.mem_singleton] at hw
                  rcases hw with rfl | rfl <;> (rw [he_mono, Fin.lt_def]; dsimp [x1]; omega)
                rw [hfl, hc2]
            have hvx : (e x1).val = 2 * l.val + 1 := rfl
            have hodd_rc : rankIn Sᶜ (e x1) % 2 ≠ 0 := by
              split_ifs at hrS <;> omega
            simp [slot, hnA, hodd_rc]
        change (carryNat (match slot x0 with | some idx => v idx | none => 1)
          (match slot x1 with | some idx => v idx | none => 1) : ZMod M) = _
        rw [hs0, hs1]
      simp_rw [hblock]
      let eπ := Equiv.ofBijective π hπ_bij
      have hre : (∑ v : Fin p → ZMod M, ∏ l : Fin p, (carryNat (v (π l)) 1 : ZMod M)) =
          ∑ w : Fin p → ZMod M, ∏ l : Fin p, (carryNat (w l) 1 : ZMod M) :=
        Fintype.sum_equiv (Equiv.piCongrLeft' (fun _ => ZMod M) eπ.symm) _ _ fun v =>
          Finset.prod_congr rfl fun l _ => by
            change (carryNat (v (eπ l)) 1 : ZMod M) =
              (carryNat (v (eπ.symm.symm l)) 1 : ZMod M)
            simp
      rw [hre, ← (Fintype.prod_sum (fun (_ : Fin p) (r : ZMod M) => (carryNat r 1 : ZMod M)))]
      have hsc1 : (∑ r : ZMod M, (carryNat r 1 : ZMod M)) = 1 := sum_carryNat_one_right (by omega)
      simp only [hsc1, Finset.prod_const_one]
    · -- Non-diagonal shuffle `S ∉ image diagS`: some block `l₀` is either `(none, none)` (so
      -- `carryNat 1 1 = 0`) or `(some i₁, some i₂)` with `i₁ ≠ i₂` (so summing over `v` kills it)!
      rw [if_neg hdiag]
      suffices h0 : (∑ v : Fin p → ZMod M,
          cochainPow xN p (fun u =>
            mergeTuple S (tuple2 (nElem (v ⟨0, by omega⟩)) (nElem 1))
              (zetaTuple (fun t : Fin (p - 1) => v ⟨t.val + 1, by omega⟩)) (e u))) = 0 by
        rw [h0, mul_zero]
      -- Find a block `l₀ : Fin p` with `(slot (2l₀)).isSome = (slot (2l₀+1)).isSome`!
      have hex_bad : ∃ l₀ : Fin p,
          (slot ⟨2 * l₀.val, by omega⟩ = none ∧ slot ⟨2 * l₀.val + 1, by omega⟩ = none) ∨
          (∃ i₁ i₂ : Fin p, i₁ ≠ i₂ ∧
            slot ⟨2 * l₀.val, by omega⟩ = some i₁ ∧
            slot ⟨2 * l₀.val + 1, by omega⟩ = some i₂) := by
        have hbad_pair : ∃ l₀ : Fin p,
            slot ⟨2 * l₀.val, by omega⟩ ≠ none ∧ slot ⟨2 * l₀.val + 1, by omega⟩ ≠ none := by
          by_cases hu0_odd : u₀.val % 2 = 1
          · -- Block `l₀ = u₀ / 2` has `2 l₀ = u₀ - 1 < u₀` (`rankIn Sᶜ = 2 l₀` even -> `some`)
            -- and `2 l₀ + 1 = u₀` (`rankIn S = 0` -> `some`)!
            let l₀ : Fin p := ⟨u₀.val / 2, by omega⟩
            refine ⟨l₀, ?_, ?_⟩
            · let x0 : Fin (2 * p) := ⟨2 * l₀.val, by omega⟩
              have hlt0 : x0 < u₀ := Fin.lt_def.mpr (by dsimp [x0, l₀]; omega)
              have hnA : e x0 ∉ S := by
                simp only [hS_eq, Finset.mem_insert, Finset.mem_singleton, e.apply_eq_iff_eq]
                exact not_or.mpr ⟨ne_of_lt hlt0, ne_of_lt (lt_trans hlt0 hlt_u)⟩
              have hrS : rankIn S (e x0) = 0 := by
                unfold rankIn; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
                intro w hw; simp only [hS_eq, Finset.mem_insert, Finset.mem_singleton] at hw
                rcases hw with rfl | rfl
                · exact not_lt_of_gt (he_mono.mpr hlt0)
                · exact not_lt_of_gt (he_mono.mpr (lt_trans hlt0 hlt_u))
              have hrc := rankIn_add_compl S (e x0)
              have hvx : (e x0).val = 2 * l₀.val := rfl
              have hev : rankIn Sᶜ (e x0) % 2 = 0 := by omega
              change slot x0 ≠ none; simp only [slot, dif_neg hnA,
                if_pos hev]; exact Option.some_ne_none _
            · have hx1 : (⟨2 * l₀.val + 1, by omega⟩ : Fin (2 * p)) = u₀ :=
                Fin.ext (by dsimp [l₀]; omega)
              have hm0 : e u₀ ∈ S := by simp [hS_eq]
              rw [hx1]; simp only [slot, dif_pos hm0, if_pos hrkS_u0]; exact Option.some_ne_none _
          · -- `u₀ = 2 a` is even! Since `S ≠ diagS a`, `u₁ > 2 a + 1`, so block `a` has
            -- `2 a = u₀` (`some 0`) and `2 a + 1 < u₁` (`rankIn S = 1`, `rankIn Sᶜ = 2 a` even ->
            -- `some`)!
            let a : Fin p := ⟨u₀.val / 2, by omega⟩
            have hu0_eq : u₀.val = 2 * a.val := by dsimp [a]; omega
            have hu1_ne : u₁.val ≠ 2 * a.val + 1 := by
              intro heq; apply hdiag
              refine Finset.mem_image.mpr ⟨a, Finset.mem_univ a, ?_⟩
              rw [hS_eq]; simp only [diagS]
              congr 1
              · exact congrArg e (Fin.ext hu0_eq.symm)
              · exact congrArg (fun x => ({e x} : Finset _)) (Fin.ext heq.symm)
            have hu1_gt : 2 * a.val + 1 < u₁.val := by
              have : u₀.val < u₁.val := Fin.lt_def.mp hlt_u; omega
            refine ⟨a, ?_, ?_⟩
            · have hx0 : (⟨2 * a.val, by omega⟩ : Fin (2 * p)) = u₀ := Fin.ext hu0_eq.symm
              have hm0 : e u₀ ∈ S := by simp [hS_eq]
              rw [hx0]; simp only [slot, dif_pos hm0, if_pos hrkS_u0]; exact Option.some_ne_none _
            · let x1 : Fin (2 * p) := ⟨2 * a.val + 1, by omega⟩
              have hnA : e x1 ∉ S := by
                simp only [hS_eq, Finset.mem_insert, Finset.mem_singleton, e.apply_eq_iff_eq,
                  Fin.ext_iff, x1]; omega
              have hrS : rankIn S (e x1) = 1 := by
                unfold rankIn
                have hfl : S.filter (fun w => w < e x1) = {e u₀} := by
                  ext w; simp only [hS_eq, Finset.mem_filter, Finset.mem_insert,
                    Finset.mem_singleton]
                  have hlt01 : e u₀ < e x1 := he_mono.mpr (Fin.lt_def.mpr (by dsimp [x1]; omega))
                  have hnlt11 : ¬ (e u₁ < e x1) :=
                    not_lt_of_gt (he_mono.mpr (Fin.lt_def.mpr (by dsimp [x1]; omega)))
                  constructor
                  · rintro ⟨rfl | rfl, h⟩
                    · rfl
                    · exact absurd h hnlt11
                  · rintro rfl; exact ⟨Or.inl rfl, hlt01⟩
                simp [hfl]
              have hrc := rankIn_add_compl S (e x1)
              have hvx : (e x1).val = 2 * a.val + 1 := rfl
              have hev : rankIn Sᶜ (e x1) % 2 = 0 := by omega
              change slot x1 ≠ none; simp only [slot, dif_neg hnA,
                if_pos hev]; exact Option.some_ne_none _
        obtain ⟨l₀, h1, h2⟩ := hbad_pair
        obtain ⟨i₁, hi₁⟩ := Option.ne_none_iff_exists'.mp h1
        obtain ⟨i₂, hi₂⟩ := Option.ne_none_iff_exists'.mp h2
        refine ⟨l₀, Or.inr ⟨i₁, i₂, ?_, hi₁, hi₂⟩⟩
        intro heq; subst heq
        have := congrArg Fin.val (hslot_inj hi₁ hi₂); dsimp at this; omega
      obtain ⟨l₀, ⟨hn1, hn2⟩ | ⟨i₁, i₂, hne12, hi₁, hi₂⟩⟩ := hex_bad
      · refine Finset.sum_eq_zero fun v _ => ?_
        rw [cochainPow_eval]
        refine Finset.prod_eq_zero (Finset.mem_univ l₀) ?_
        dsimp only [xN]; rw [xN_eval]; simp only [Fin.val_zero, Fin.val_one, add_zero, hslot_eval,
          hn1, hn2]
        exact carryNat_one_one hM
      · -- Factor out `(v i₁, v i₂)` from `v : Fin p → ZMod M`! Every other block `l ≠ l₀` is
        -- independent of `v i₁` and `v i₂` by `hslot_inj`, and `∑_{r, s} carryNat r s = 0`!
        have hrw : ∀ v : Fin p → ZMod M,
            cochainPow xN p (fun u =>
              mergeTuple S (tuple2 (nElem (v ⟨0, by omega⟩)) (nElem 1))
                (zetaTuple (fun t : Fin (p - 1) => v ⟨t.val + 1, by omega⟩)) (e u)) =
            ∏ l : Fin p,
              (carryNat
                (match slot ⟨2 * l.val, by omega⟩ with | some idx => v idx | none => 1)
                (match slot ⟨2 * l.val + 1, by omega⟩ with | some idx => v idx | none => 1) :
                ZMod M) := fun v => by
          rw [cochainPow_eval]
          refine Finset.prod_congr rfl fun l _ => ?_
          refine (xN_eval _).trans ?_
          simp only [Fin.val_zero, Fin.val_one, add_zero, hslot_eval]
        simp_rw [hrw]
        exact sum_slot_prod_eq_zero hodd slot hslot_inj l₀ i₁ i₂ hne12 hi₁ hi₂
  refine (Finset.sum_congr rfl fun S hS => hterm_S S hS).trans ?_
  have hsub : Finset.image diagS Finset.univ ⊆ Shuffles 2 (2 * (p - 1)) := by
    intro S hS; obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hS; exact hdiag_mem a
  rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub,
    Finset.card_image_of_injective _ hdiag_inj, Finset.card_univ, Fintype.card_fin]

/-! ### Universal disproof for every odd prime `p` and every `n ≥ 2` -/

theorem kudo_fails_for_all_odd_prime_powers {p n : ℕ}
    (hp : Nat.Prime p) (hodd : Odd p) (hn : 2 ≤ n) :
    ∃ (G : Type) (_ : Group G) (N : Subgroup G) (_ : N.Normal),
      HasTrivialCohomAction N (ZMod (p ^ n)) ∧
      ∃ (x : GroupCohom N (ZMod (p ^ n)) (2 * 1))
        (y : GroupCohom (G ⧸ N) (ZMod (p ^ n)) (2 * 1 + 1))
        (xp : GroupCohom N (ZMod (p ^ n)) (2 * 1 * p)),
        TransgressesTo N (ZMod (p ^ n)) x y ∧
        IsCupPower x p xp ∧
        ¬ IsTransgressive N (ZMod (p ^ n)) xp := by
  have hp3 : 3 ≤ p := by
    have h2 := hp.two_le
    rcases hodd with ⟨m, hm⟩; omega
  let M : ℕ := p ^ n
  have hM_pos : 0 < M := Nat.pow_pos hp.pos
  have hM9 : 9 ≤ M := calc
    9 = 3 ^ 2 := by norm_num
    _ ≤ p ^ 2 := Nat.pow_le_pow_left hp3 2
    _ ≤ p ^ n := Nat.pow_le_pow_right hp.pos hn
  have hM_odd : Odd M := hodd.pow
  let _instNeZero : NeZero M := ⟨hM_pos.ne'⟩
  refine ⟨Heis M, inferInstance, centerN M, inferInstance,
    centerN_trivialAction M (ZMod M), ?_⟩
  have hxN := isNormalized_and_isCocycle_xN M
  let xCoc : Cocycle (centerN M) (ZMod M) 2 :=
    ⟨cochainPull (centerN M).subtype (xtilde M), hxN.2⟩
  let yCoc : Cocycle (Heis M ⧸ centerN M) (ZMod M) 3 :=
    ⟨zQuot M, isCocycle_zQuot M⟩
  have hxPow : IsCocycle (cochainPow xCoc.1 p) :=
    (isNormalized_and_isCocycle_pow two_pos hxN.1 hxN.2 p hp.pos).2
  let xpCoc : Cocycle (centerN M) (ZMod M) (2 * p) := ⟨cochainPow xCoc.1 p, hxPow⟩
  refine ⟨cohomMk xCoc, cohomMk yCoc, cohomMk xpCoc, ?_, ?_, ?_⟩
  · exact ⟨xtilde M, yCoc, hxN.2, rfl, rfl, coboundary_xtilde M⟩
  · exact ⟨xCoc, hxPow, rfl, rfl⟩
  · rintro ⟨_, c, z, hcN, hc_eq, _, hδc⟩
    -- Build the `(2 * p + 1)`-chain `Σ = shuf(h3, ι_*(zeta_{p - 1}))` in `Heis M`!
    let d : ℕ := p - 2
    have hpm1 : p - 1 = d + 1 := by dsimp [d]; omega
    have h2pm1 : 2 * (p - 1) = (2 * d + 1) + 1 := by omega
    let zetaCast : Chain (centerN M) (ZMod M) ((2 * d + 1) + 1) :=
      (Finsupp.lmapDomain (ZMod M) (ZMod M)
        (fun (h : Fin (2 * (p - 1)) → centerN M) (u : Fin ((2 * d + 1) + 1)) =>
          h (Fin.cast (by omega) u))) (zetaChain M (p - 1))
    have hbd_zeta : boundary (2 * d + 1) zetaCast = 0 := by
      have haux : ∀ {A K₁ K₂ : ℕ} (hK : K₁ = K₂) (h1 : K₁ + 1 = A) (h2 : K₂ + 1 = A)
          (q : Chain (centerN M) (ZMod M) A),
          boundary K₁ ((Finsupp.lmapDomain (ZMod M) (ZMod M)
            (fun (h : Fin A → centerN M) (u : Fin (K₁ + 1)) => h (Fin.cast h1 u))) q) = 0 →
          boundary K₂ ((Finsupp.lmapDomain (ZMod M) (ZMod M)
            (fun (h : Fin A → centerN M) (u : Fin (K₂ + 1)) => h (Fin.cast h2 u))) q) = 0 := by
        intro A K₁ K₂ hK; subst hK; intro _ _ _ h; exact h
      exact haux (show 2 * (p - 1) - 1 = 2 * d + 1 by omega) (by omega) (by omega)
        (zetaChain M (p - 1)) (boundary_zetaChain M (d := p - 1) (by omega))
    let sigRaw := shuffleChain (h3Chain M) (chainMap (centerN M).subtype _ zetaCast)
    let Sigma : Chain (Heis M) (ZMod M) (2 * p + 1) :=
      (Finsupp.lmapDomain (ZMod M) (ZMod M)
        (fun (h : Fin (3 + ((2 * d + 1) + 1)) → Heis M) (u : Fin (2 * p + 1)) =>
          h (Fin.cast (by omega) u))) sigRaw
    -- (1) `pair (coboundary (2 * p) c) Sigma = 0` via `δ c = π^* z` and `π_* Sigma = 0`:
    have hlhs0 : pair (coboundary (2 * p) c) Sigma = 0 := by
      rw [hδc, pair_cochainPull]
      suffices hpi0 : chainMap (QuotientGroup.mk' (centerN M)) (2 * p + 1) Sigma = 0 by
        rw [hpi0, pair_zero]
      have hcomm_cast :
          chainMap (QuotientGroup.mk' (centerN M)) (2 * p + 1) Sigma =
          (Finsupp.lmapDomain (ZMod M) (ZMod M)
            (fun (h : Fin (3 + ((2 * d + 1) + 1)) → Heis M ⧸ centerN M) (u : Fin (2 * p + 1)) =>
              h (Fin.cast (by omega) u)))
            (chainMap (QuotientGroup.mk' (centerN M)) _ sigRaw) := by
        unfold Sigma chainMap
        simp only [Finsupp.lmapDomain_apply, ← Finsupp.mapDomain_comp]; rfl
      rw [hcomm_cast]
      dsimp only [sigRaw]
      rw [chainMap_shuffleChain]
      have hz0 : chainMap (QuotientGroup.mk' (centerN M)) _
          (chainMap (centerN M).subtype _ zetaCast) = 0 := by
        have hcomp : chainMap (QuotientGroup.mk' (centerN M)) _
            (chainMap (centerN M).subtype _ zetaCast) =
            (Finsupp.lmapDomain (ZMod M) (ZMod M)
              (fun (h : Fin (2 * (p - 1)) → Heis M ⧸ centerN M) (u : Fin ((2 * d + 1) + 1)) =>
                h (Fin.cast (by omega) u)))
              (chainMap ((QuotientGroup.mk' (centerN M)).comp (centerN M).subtype)
                (2 * (p - 1)) (zetaChain M (p - 1))) := by
          unfold zetaCast chainMap
          simp only [Finsupp.lmapDomain_apply, ← Finsupp.mapDomain_comp]
          rfl
        rw [hcomp, chainMap_quot_zetaChain M (by omega), map_zero]
      rw [hz0, shuffleChain_zero_right, map_zero]
    -- (2) `boundary (2 * p) Sigma = ι_*(tau)` where `tau = shuf(zeta2, zeta_{p - 1})` is a
    -- `2p`-cycle!
    let tau : Chain (centerN M) (ZMod M) (2 * p) :=
      (Finsupp.lmapDomain (ZMod M) (ZMod M)
        (fun (h : Fin (2 + ((2 * d + 1) + 1)) → centerN M) (u : Fin (2 * p)) =>
          h (Fin.cast (by omega) u)))
        (shuffleChain (zeta2 M) zetaCast)
    have hbd_Sigma : boundary (2 * p) Sigma = chainMap (centerN M).subtype (2 * p) tau := by
      have h1 := boundary_shuffleChain_central (centerN_comm M) (a := 2) (b := 2 * d + 1)
        (h3Chain M) zetaCast
      rw [boundary_h3Chain hM_odd, hbd_zeta, map_zero, shuffleChain_zero_right, map_zero,
        smul_zero, add_zero, ← chainMap_shuffleChain] at h1
      have h2p : 2 * p = 2 + (2 * d + 1) + 1 := by omega
      have hcomm_tau :
          (Finsupp.lmapDomain (ZMod M) (ZMod M)
            (fun (h : Fin (2 + ((2 * d + 1) + 1)) → Heis M) (u : Fin (2 + (2 * d + 1) + 1)) =>
              h (Fin.cast (by omega) u)))
            (chainMap (centerN M).subtype _ (shuffleChain (zeta2 M) zetaCast)) =
          chainMap (centerN M).subtype (2 + (2 * d + 1) + 1)
            ((Finsupp.lmapDomain (ZMod M) (ZMod M)
              (fun (h : Fin (2 + ((2 * d + 1) + 1)) → centerN M)
                (u : Fin (2 + (2 * d + 1) + 1)) => h (Fin.cast (by omega) u)))
              (shuffleChain (zeta2 M) zetaCast)) := by
        unfold chainMap; simp only [Finsupp.lmapDomain_apply, ← Finsupp.mapDomain_comp]; rfl
      rw [hcomm_tau] at h1
      have hcast_bd : ∀ {A B K₁ K₂ : ℕ} (hK : K₁ = K₂)
          (ha1 : K₁ + 1 = A) (hb1 : K₁ = B) (ha2 : K₂ + 1 = A) (hb2 : K₂ = B)
          (q : Chain (Heis M) (ZMod M) A) (r : Chain (centerN M) (ZMod M) B),
          boundary K₁ ((Finsupp.lmapDomain (ZMod M) (ZMod M)
            (fun (h : Fin A → Heis M) (u : Fin (K₁ + 1)) => h (Fin.cast ha1 u))) q) =
          chainMap (centerN M).subtype K₁ ((Finsupp.lmapDomain (ZMod M) (ZMod M)
            (fun (h : Fin B → centerN M) (u : Fin K₁) => h (Fin.cast hb1 u))) r) →
          boundary K₂ ((Finsupp.lmapDomain (ZMod M) (ZMod M)
            (fun (h : Fin A → Heis M) (u : Fin (K₂ + 1)) => h (Fin.cast ha2 u))) q) =
          chainMap (centerN M).subtype K₂ ((Finsupp.lmapDomain (ZMod M) (ZMod M)
            (fun (h : Fin B → centerN M) (u : Fin K₂) => h (Fin.cast hb2 u))) r) := by
        intro A B K₁ K₂ hK; subst hK; intro _ _ _ _ _ _ h; exact h
      exact hcast_bd h2p.symm (by omega) (by omega) (by omega) (by omega)
        sigRaw (shuffleChain (zeta2 M) zetaCast) h1
    have hbd_tau : boundary (2 * p - 1)
        ((Finsupp.lmapDomain (ZMod M) (ZMod M)
          (fun (h : Fin (2 * p) → centerN M) (u : Fin ((2 * p - 1) + 1)) =>
            h (Fin.cast (by omega) u))) tau) = 0 := by
      have hcentN : ∀ n ∈ (⊤ : Subgroup (centerN M)), ∀ x : centerN M, x * n = n * x := by
        intro n _ x; apply Subtype.ext
        exact centerN_comm M n.1 n.2 x.1
      let topIso : (⊤ : Subgroup (centerN M)) →* centerN M := (⊤ : Subgroup (centerN M)).subtype
      have hbd_z2 : boundary 1 (zeta2 M) = 0 := by
        rw [← zetaChain_one M]
        have h0 := boundary_zetaChain M (d := 1) one_pos
        have hid : (Finsupp.lmapDomain (ZMod M) (ZMod M)
            (fun (h : Fin (2 * 1) → centerN M) (u : Fin (2 * 1 - 1 + 1)) => h (Fin.cast rfl u)))
            (zetaChain M 1) = zetaChain M 1 := Finsupp.mapDomain_id
        exact hid ▸ h0
      let zCastTop : Chain (⊤ : Subgroup (centerN M)) (ZMod M) ((2 * d + 1) + 1) :=
        Finsupp.lmapDomain (ZMod M) (ZMod M)
          (fun (h : Fin ((2 * d + 1) + 1) → centerN M) i => (⟨h i, trivial⟩ : (⊤ : Subgroup _)))
          zetaCast
      have htop_map : chainMap (⊤ : Subgroup (centerN M)).subtype _ zCastTop = zetaCast := by
        unfold zCastTop chainMap; simp only [Finsupp.lmapDomain_apply, ← Finsupp.mapDomain_comp]
        exact Finsupp.mapDomain_id
      have hbd_top : boundary (2 * d + 1) zCastTop = 0 := by
        have hinj : Function.Injective (chainMap (R :=
          ZMod M) (⊤ : Subgroup (centerN M)).subtype (2 * d + 1)) :=
          Finsupp.mapDomain_injective fun h₁ h₂ heq => funext fun i =>
            Subtype.ext (congrFun heq i)
        apply hinj
        rw [map_zero]
        have hcm : ∀ q : Chain (⊤ : Subgroup (centerN M)) (ZMod M) ((2 * d + 1) + 1),
            chainMap (⊤ : Subgroup (centerN M)).subtype (2 * d + 1) (boundary (2 * d + 1) q) =
            boundary (2 * d + 1) (chainMap (⊤ : Subgroup (centerN M)).subtype _ q) := fun q => by
          induction q using Finsupp.induction_linear with
          | zero => simp
          | add q₁ q₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
          | single h r =>
            change chainMap _ _ (boundary _ (singleChain h r)) =
              boundary _ (chainMap _ _ (singleChain h r))
            rw [boundary_single, chainMap_single, boundary_single, map_smul]
            congr 1; simp only [boundarySimplex, map_add, map_sum, chainMap_single]
            congr 2; refine Finset.sum_congr rfl fun i _ => by
              congr 1; funext j; simp only [faceTuple]; split_ifs <;> rfl
        rw [hcm, htop_map, hbd_zeta]
      have h2 := boundary_shuffleChain_central hcentN (a := 1) (b := 2 * d + 1)
        (zeta2 M) zCastTop
      rw [hbd_z2, hbd_top, map_zero, shuffleChain_zero_left, map_zero, shuffleChain_zero_right,
        map_zero, smul_zero, add_zero, htop_map] at h2
      have hcomp_tau :
          (Finsupp.lmapDomain (ZMod M) (ZMod M)
            (fun (h : Fin (2 * p) → centerN M) (u : Fin ((2 * p - 1) + 1)) =>
              h (Fin.cast (by omega) u))) tau =
          (Finsupp.lmapDomain (ZMod M) (ZMod M)
            (fun (h : Fin (2 + ((2 * d + 1) + 1)) → centerN M) (u : Fin ((2 * p - 1) + 1)) =>
              h (Fin.cast (by omega) u)))
            (shuffleChain (zeta2 M) zetaCast) := by
        unfold tau; simp only [Finsupp.lmapDomain_apply, ← Finsupp.mapDomain_comp]; rfl
      rw [hcomp_tau]
      have haux : ∀ {A K₁ K₂ : ℕ} (hK : K₁ = K₂) (h1 : K₁ + 1 = A) (h2 : K₂ + 1 = A)
          (q : Chain (centerN M) (ZMod M) A),
          boundary K₁ ((Finsupp.lmapDomain (ZMod M) (ZMod M)
            (fun (h : Fin A → centerN M) (u : Fin (K₁ + 1)) => h (Fin.cast h1 u))) q) = 0 →
          boundary K₂ ((Finsupp.lmapDomain (ZMod M) (ZMod M)
            (fun (h : Fin A → centerN M) (u : Fin (K₂ + 1)) => h (Fin.cast h2 u))) q) = 0 := by
        intro A K₁ K₂ hK; subst hK; intro _ _ _ h; exact h
      exact haux (show 1 + (2 * d + 1) + 1 = 2 * p - 1 by omega) (by omega) (by omega)
        (shuffleChain (zeta2 M) zetaCast) h2
    -- (3) `pair (cochainPull N.subtype c) tau = pair (cochainPow xCoc.1 p) tau = (p : ZMod M)`!
    have hrel : CohomRel (centerN M) (ZMod M) (2 * p)
        ⟨cochainPull (centerN M).subtype c, hcN⟩ xpCoc :=
      (cohomMk_eq_iff _ _).mp hc_eq
    have hpair_diff : pair (fun g => cochainPull (centerN M).subtype c g - xpCoc.1 g) tau = 0 := by
      have hm_eq : 2 * p = (2 * p - 1) + 1 := by omega
      have hrel' : ∃ u : Cochain (centerN M) (ZMod M) (2 * p - 1),
          coboundary (2 * p - 1) u = fun g : Fin ((2 * p - 1) + 1) → centerN M =>
            cochainPull (centerN M).subtype c (fun i => g (Fin.cast hm_eq i)) -
            xpCoc.1 (fun i => g (Fin.cast hm_eq i)) := by
        have haux : ∀ {A B : ℕ} (hAB : A = B + 1) (f₁ f₂ : Cochain (centerN M) (ZMod M) A),
            IsCoboundary (fun g => f₁ g - f₂ g) →
            ∃ u : Cochain (centerN M) (ZMod M) B,
              coboundary B u = fun g : Fin (B + 1) → centerN M =>
                f₁ (fun i => g (Fin.cast hAB i)) - f₂ (fun i => g (Fin.cast hAB i)) := by
          intro A B hAB; subst hAB; rintro f₁ f₂ ⟨u, hu⟩; exact ⟨u, hu⟩
        exact haux hm_eq (cochainPull (centerN M).subtype c) xpCoc.1 hrel
      obtain ⟨u, hu⟩ := hrel'
      have hcast_p :
          pair (fun g => cochainPull (centerN M).subtype c g - xpCoc.1 g) tau =
          pair (coboundary (2 * p - 1) u)
            ((Finsupp.lmapDomain (ZMod M) (ZMod M)
              (fun (h : Fin (2 * p) → centerN M) (u : Fin ((2 * p - 1) + 1)) =>
                h (Fin.cast (by omega) u))) tau) := by
        rw [hu]
        induction tau using Finsupp.induction_linear with
        | zero => simp [pair_zero]
        | add t₁ t₂ ih₁ ih₂ => simp [map_add, pair_add, ih₁, ih₂]
        | single h r =>
          have hL : pair (fun g => cochainPull (centerN M).subtype c g -
            xpCoc.1 g) (Finsupp.single h r) =
              r * (cochainPull (centerN M).subtype c h - xpCoc.1 h) := pair_single _ h r
          rw [hL, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
          have hR : pair (R := ZMod M)
              (fun g : Fin (2 * p - 1 + 1) → centerN M =>
                cochainPull (centerN M).subtype c (fun i => g (Fin.cast hm_eq i)) -
                xpCoc.1 (fun i => g (Fin.cast hm_eq i)))
              (Finsupp.single (fun u : Fin (2 * p - 1 + 1) => h (Fin.cast (by omega) u)) r) =
              r * (cochainPull (centerN M).subtype c h - xpCoc.1 h) := pair_single _ _ r
          exact hR.symm
      rw [hcast_p, pair_coboundary, hbd_tau, pair_zero]
    have hpair_xp : pair xpCoc.1 tau = (p : ZMod M) := by
      have hp0 := pair_xPow_shuffle_zeta (M := M) (p := p) hM_odd (by omega) (by omega)
      dsimp only [xpCoc, xCoc]
      refine Eq.trans ?_ hp0
      congr 1
      unfold tau zetaCast
      have hsh_cast : ∀ (q : Chain (centerN M) (ZMod M) (2 * (p - 1))),
          (Finsupp.lmapDomain (ZMod M) (ZMod M)
            (fun (h : Fin (2 + ((2 * d + 1) + 1)) → centerN M) (u : Fin (2 * p)) =>
              h (Fin.cast (by omega) u)))
            (shuffleChain (zeta2 M)
              ((Finsupp.lmapDomain (ZMod M) (ZMod M)
                (fun (h : Fin (2 * (p - 1)) → centerN M) (u : Fin ((2 * d + 1) + 1)) =>
                  h (Fin.cast (by omega) u))) q)) =
          (Finsupp.lmapDomain (ZMod M) (ZMod M)
            (fun (h : Fin (2 + 2 * (p - 1)) → centerN M) (u : Fin (2 * p)) =>
              h ((Fin.castOrderIso (by omega)).toEquiv u)))
            (shuffleChain (zeta2 M) q) := by
        have haux : ∀ {A B : ℕ} (hAB : A = B) (h2pA : 2 * p = 2 + A) (h2pB : 2 * p = 2 + B)
            (q : Chain (centerN M) (ZMod M) A),
            (Finsupp.lmapDomain (ZMod M) (ZMod M)
              (fun (h : Fin (2 + B) → centerN M) (u : Fin (2 * p)) =>
                h (Fin.cast h2pB u)))
              (shuffleChain (zeta2 M)
                ((Finsupp.lmapDomain (ZMod M) (ZMod M)
                  (fun (h : Fin A → centerN M) (u : Fin B) =>
                    h (Fin.cast hAB.symm u))) q)) =
            (Finsupp.lmapDomain (ZMod M) (ZMod M)
              (fun (h : Fin (2 + A) → centerN M) (u : Fin (2 * p)) =>
                h ((Fin.castOrderIso h2pA).toEquiv u)))
              (shuffleChain (zeta2 M) q) := by
          intro A B hAB; subst hAB; intro h2pA _ q
          have hid : (Finsupp.lmapDomain (ZMod M) (ZMod M)
              (fun (h : Fin A → centerN M) (u : Fin A) => h (Fin.cast rfl u))) q = q :=
            Finsupp.mapDomain_id
          rw [hid]; rfl
        exact haux h2pm1 (by omega) (by omega)
      exact hsh_cast (zetaChain M (p - 1))
    -- Combine: `0 = pair (δ c) Sigma = pair c (∂ Sigma) = pair (res c) tau = (p : ZMod M)`!
    have hp_zero : (p : ZMod M) = 0 := by
      rw [pair_coboundary, hbd_Sigma, ← pair_cochainPull] at hlhs0
      rw [pair_sub_cochain, hlhs0, zero_sub, neg_eq_zero] at hpair_diff
      exact hpair_xp.symm.trans hpair_diff
    -- Contradiction: `0 < p < p ^ 2 ≤ p ^ n = M`, so `(p : ZMod M) ≠ 0`!
    have hp_lt_M : p < M := calc
      p < p * p := (Nat.lt_mul_iff_one_lt_right hp.pos).mpr hp.one_lt
      _ = p ^ 2 := (sq p).symm
      _ ≤ p ^ n := Nat.pow_le_pow_right hp.pos hn
    have hval := congrArg ZMod.val hp_zero
    rw [ZMod.val_natCast_of_lt hp_lt_M, ZMod.val_zero] at hval
    exact hp.ne_zero hval

theorem main_disproof :
    ¬ (∀ (p n : ℕ), Nat.Prime p → Odd p → 2 ≤ n →
      ∀ (G : Type) [Group G] (N : Subgroup G) [N.Normal],
        HasTrivialCohomAction N (ZMod (p ^ n)) →
        ∀ (k : ℕ), 0 < k →
          ∀ (x : GroupCohom N (ZMod (p ^ n)) (2 * k))
            (y : GroupCohom (G ⧸ N) (ZMod (p ^ n)) (2 * k + 1)),
            TransgressesTo N (ZMod (p ^ n)) x y →
            ∀ (xp : GroupCohom N (ZMod (p ^ n)) (2 * k * p)),
              IsCupPower x p xp →
              IsTransgressive N (ZMod (p ^ n)) xp) := by
  intro hmain
  obtain ⟨G, hG, N, hN, hact, x, y, xp, htr, hpow, hnot⟩ :=
    kudo_fails_for_all_odd_prime_powers Nat.prime_three ⟨1, by norm_num⟩ (le_refl 2)
  exact hnot (@hmain 3 2 Nat.prime_three ⟨1, by norm_num⟩ (le_refl 2)
    G hG N hN hact 1 one_pos x y htr xp hpow)

end OMA.Mo415638Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_415638.main) :=
  OMA.Mo415638Proof.main_disproof
