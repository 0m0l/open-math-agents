/-
SPDX-License-Identifier: Apache-2.0
Formal statement by @petepp2 (upstream commit 4480294e54031302e7c4090f49e62bc248fb73cd).
Proof from @apullin (PR #200119, commit 97feab6c927c15b60b114446978673f97793270f).
Source: https://github.com/apullin/open-math-agents/blob/97feab6c927c15b60b114446978673f97793270f/proofs/mo-278759.lean
Changes: added source attribution and normalized line endings.
-/

import OMAStatements.S_mo_278759

/-!
T. C. Hurley, Dimension and Fox subgroups, surveys the classical free-group
dimension subgroup theorem: https://revistas.usp.br/resenhasimeusp/article/view/75101.
Here the truncated Magnus kernel theorem is proved by eliminating a generator.
The relative result uses integral Magnus coordinates and rational finite differences.
-/

namespace ImproveDim

open scoped commutatorElement Pointwise

noncomputable section
open MonoidAlgebra

variable {K α : Type} [CommRing K]

abbrev Pol (K α : Type) [CommRing K] := MonoidAlgebra K (FreeMonoid α)

/-- The weighted degree used to truncate the noncommutative polynomial ring. -/
def wtWord (wt : α → ℕ) (w : FreeMonoid α) : ℕ :=
  (w.toList.map wt).sum

@[simp] theorem wtWord_one (wt : α → ℕ) : wtWord wt 1 = 0 := rfl
@[simp] theorem wtWord_of (wt : α → ℕ) (a : α) :
    wtWord wt (FreeMonoid.of a) = wt a := by simp [wtWord]
@[simp] theorem wtWord_mul (wt : α → ℕ) (a b : FreeMonoid α) :
    wtWord wt (a * b) = wtWord wt a + wtWord wt b := by
  simp [wtWord]

theorem coeff_mul_bound (wt : α → ℕ) {i j : ℕ} {p q : Pol K α}
    (hp : ∀ w, wtWord wt w < i → p.coeff w = 0)
    (hq : ∀ w, wtWord wt w < j → q.coeff w = 0) :
    ∀ w, wtWord wt w < i + j → (p * q).coeff w = 0 := by
  classical
  intro w hw
  by_contra hne
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_mul.mp
    (MonoidAlgebra.support_coeff_mul_subset p q (Finsupp.mem_support_iff.mpr hne))
  have ha' : i ≤ wtWord wt a := le_of_not_gt fun h => (Finsupp.mem_support_iff.mp ha) (hp a h)
  have hb' : j ≤ wtWord wt b := le_of_not_gt fun h => (Finsupp.mem_support_iff.mp hb) (hq b h)
  rw [wtWord_mul] at hw
  omega

def high (wt : α → ℕ) (d : ℕ) : Ideal (Pol K α) where
  carrier := {p | ∀ w, wtWord wt w < d → p.coeff w = 0}
  zero_mem' := by simp
  add_mem' {p q} hp hq := by
    intro w hw
    simp [hp w hw, hq w hw]
  smul_mem' p q hq := by
    simpa using coeff_mul_bound wt (i := 0) (p := p) (by simp) hq

@[simp] theorem mem_high {wt : α → ℕ} {d : ℕ} {p : Pol K α} :
    p ∈ high wt d ↔ ∀ w, wtWord wt w < d → p.coeff w = 0 := Iff.rfl

instance (wt : α → ℕ) (d : ℕ) : (high (K := K) wt d).IsTwoSided where
  mul_mem_of_left {p} q hp := by
    simpa using coeff_mul_bound wt (j := 0) (q := q) hp (by simp)

theorem high_anti (wt : α → ℕ) : Antitone (high (K := K) wt) :=
  fun _ _ h _ hp w hw => hp w (hw.trans_le h)

theorem high_mul {wt : α → ℕ} {i j : ℕ} {p q : Pol K α}
    (hp : p ∈ high wt i) (hq : q ∈ high wt j) : p * q ∈ high wt (i + j) :=
  coeff_mul_bound wt hp hq

theorem word_mem_high {wt : α → ℕ} {i : ℕ} (w : FreeMonoid α) (h : i ≤ wtWord wt w) :
    of K (FreeMonoid α) w ∈ high wt i := by
  classical
  intro v hv
  have hne : w ≠ v := fun e => (not_lt_of_ge h) (e ▸ hv)
  simp [MonoidAlgebra.of, Ne.symm hne]

abbrev Cut (K : Type) [CommRing K] (wt : α → ℕ) (s : ℕ) :=
  Pol K α ⧸ high wt s

abbrev mkCut (K : Type) [CommRing K] (wt : α → ℕ) (s : ℕ) :
    Pol K α →+* Cut K wt s :=
  Ideal.Quotient.mk _

def layer {wt : α → ℕ} {s : ℕ} (n : ℕ) : Ideal (Cut K wt s) :=
  Ideal.map (mkCut K wt s) (high wt n)

theorem layer_eq (wt : α → ℕ) {s n : ℕ} {u : Cut K wt s} :
    u ∈ layer n ↔ ∃ p ∈ high wt n, mkCut K wt s p = u := by
  exact Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective

instance {wt : α → ℕ} {s : ℕ} (n : ℕ) : (layer (K := K) (wt := wt) (s := s) n).IsTwoSided where
  mul_mem_of_left {a} b ha := by
    rcases (layer_eq wt).1 ha with ⟨p, hp, rfl⟩
    rcases Ideal.Quotient.mk_surjective b with ⟨q, rfl⟩
    exact (layer_eq wt).2 ⟨p * q, Ideal.mul_mem_right _ _ hp, map_mul _ _ _⟩

theorem layer_anti (wt : α → ℕ) (s : ℕ) : Antitone (layer (K := K) (wt := wt) (s := s)) :=
  fun _ _ h => Ideal.map_mono (high_anti wt h)

theorem layer_mul {wt : α → ℕ} {s i j : ℕ} {p q : Cut K wt s}
    (hp : p ∈ layer i) (hq : q ∈ layer j) : p * q ∈ layer (i + j) := by
  obtain ⟨P, hP, rfl⟩ := (layer_eq wt).1 hp
  obtain ⟨Q, hQ, rfl⟩ := (layer_eq wt).1 hq
  exact (layer_eq wt).2 ⟨P * Q, high_mul hP hQ, map_mul _ _ _⟩

theorem layer_pow {wt : α → ℕ} {s i : ℕ} {u : Cut K wt s} (hu : u ∈ layer i) (n : ℕ) :
    u ^ n ∈ layer (i * n) := by
  induction n with
  | zero =>
    rw [Nat.mul_zero, pow_zero]
    exact (layer_eq wt).2 ⟨1, by simp, map_one _⟩
  | succ n ihn =>
    rw [pow_succ, Nat.mul_succ]
    exact layer_mul ihn hu

theorem layer_cut {wt : α → ℕ} {s : ℕ} : layer (K := K) (wt := wt) (s := s) s = ⊥ := by
  apply bot_unique
  rintro a ha
  obtain ⟨p, hp, rfl⟩ := (layer_eq wt).1 ha
  simpa using (Ideal.Quotient.eq_zero_iff_mem (I := high wt s)).2 hp

def cCoeff (wt : α → ℕ) (s : ℕ) (w : FreeMonoid α) (hw : wtWord wt w < s) :
    Cut K wt s →+ K :=
  QuotientAddGroup.lift (high (K := K) wt s).toAddSubgroup
    { toFun := fun p => p.coeff w
      map_zero' := by simp
      map_add' := by simp }
    (by intro p hp; exact hp w hw)

@[simp] theorem cCoeff_mk (wt : α → ℕ) (s : ℕ) (w : FreeMonoid α) (hw : wtWord wt w < s)
    (p : Pol K α) : cCoeff wt s w hw (mkCut K wt s p) = p.coeff w := rfl

theorem mem_layer_by_coeff {wt : α → ℕ} {s n : ℕ} (h : n ≤ s) (p : Cut K wt s) :
    p ∈ layer n ↔ ∀ w (hw : wtWord wt w < n), cCoeff wt s w (hw.trans_le h) p = 0 := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective p
  constructor
  · rintro hp w hw
    obtain ⟨q, hq, heq⟩ := (layer_eq wt).1 hp
    rw [← heq, cCoeff_mk]
    exact hq w hw
  · exact fun hp => (layer_eq wt).2 ⟨p, hp, rfl⟩

def letter (wt : α → ℕ) (s : ℕ) (a : α) : Cut K wt s :=
  mkCut K wt s (of K (FreeMonoid α) (FreeMonoid.of a))

theorem letter_mem_layer (wt : α → ℕ) (s : ℕ) (a : α) :
    letter (K := K) wt s a ∈ layer (wt a) :=
  (layer_eq wt).2 ⟨_, word_mem_high _ (by simp), rfl⟩

def nearOne {wt : α → ℕ} {s : ℕ} (n : ℕ) : Subgroup (Cut K wt s)ˣ where
  carrier := {u | (u : Cut K wt s) - 1 ∈ layer n}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    change (↑a - 1 : Cut K wt s) ∈ layer n at ha
    change (↑b - 1 : Cut K wt s) ∈ layer n at hb
    change ((↑a * ↑b : Cut K wt s) - 1) ∈ layer n
    rw [show (↑a * ↑b : Cut K wt s) - 1 = (↑a - 1) * ↑b + (↑b - 1) by noncomm_ring]
    exact add_mem (Ideal.mul_mem_right _ _ ha) hb
  inv_mem' {a} ha := by
    change (↑a - 1 : Cut K wt s) ∈ layer n at ha
    change ((↑a⁻¹ : Cut K wt s) - 1) ∈ layer n
    rw [show (↑a⁻¹ : Cut K wt s) - 1 = -(↑a⁻¹ * (↑a - 1)) by simp [mul_sub]]
    exact neg_mem (Ideal.mul_mem_left _ _ ha)

@[simp] theorem mem_nearOne {wt : α → ℕ} {s n : ℕ} {u : (Cut K wt s)ˣ} :
    u ∈ nearOne n ↔ (u : Cut K wt s) - 1 ∈ layer n := Iff.rfl

theorem nearOne_anti (wt : α → ℕ) (s : ℕ) :
    Antitone (nearOne (K := K) (wt := wt) (s := s)) :=
  fun _ _ h _ hu => layer_anti wt s h hu

theorem nearOne_cut {wt : α → ℕ} {s : ℕ} :
    nearOne (K := K) (wt := wt) (s := s) s = ⊥ := by
  ext u
  rw [mem_nearOne, layer_cut, Ideal.mem_bot, sub_eq_zero, Subgroup.mem_bot]
  exact ⟨fun h => Units.ext h, fun h => by rw [h, Units.val_one]⟩

theorem unit_comm_formula {A : Type*} [Ring A] (a b : Aˣ) :
    (↑⁅a, b⁆ : A) - 1 =
      ((↑a - 1) * (↑b - 1) - (↑b - 1) * (↑a - 1)) * (↑a⁻¹ * ↑b⁻¹) := by
  rw [show (↑a - 1) * (↑b - 1) - (↑b - 1) * (↑a - 1) = (↑a * ↑b - ↑b * ↑a : A) by
    noncomm_ring]
  simp [commutatorElement_def, sub_mul, mul_assoc]

theorem nearOne_comm {wt : α → ℕ} {s i j : ℕ} {a b : (Cut K wt s)ˣ}
    (ha : a ∈ nearOne i) (hb : b ∈ nearOne j) : ⁅a, b⁆ ∈ nearOne (i + j) := by
  rw [mem_nearOne, unit_comm_formula]
  apply Ideal.mul_mem_right
  exact sub_mem (layer_mul ha hb) (by simpa [Nat.add_comm] using layer_mul hb ha)

def gen (wt : α → ℕ) (s : ℕ) (hwt : ∀ a, 0 < wt a) (a : α) :
    (Cut K wt s)ˣ :=
  IsUnit.unit <| IsNilpotent.isUnit_one_add (r := letter wt s a) <| by
    refine ⟨s, ?_⟩
    have hp := layer_pow (letter_mem_layer (K := K) wt s a) s
    have h := layer_anti (K := K) wt s (Nat.le_mul_of_pos_left _ (hwt a)) hp
    simpa [layer_cut] using h

@[simp] theorem gen_val (wt : α → ℕ) (s : ℕ) (hwt : ∀ a, 0 < wt a) (a : α) :
    ((gen wt s hwt a : (Cut K wt s)ˣ) : Cut K wt s) = 1 + letter wt s a :=
  IsUnit.unit_spec _

abbrev mu (wt : α → ℕ) (s : ℕ) (hwt : ∀ a, 0 < wt a) : FreeGroup α →* (Cut K wt s)ˣ :=
  FreeGroup.lift (gen wt s hwt)

@[simp] theorem mu_of_val (wt : α → ℕ) (s : ℕ) (hwt : ∀ a, 0 < wt a) (a : α) :
    ((mu wt s hwt (FreeGroup.of a) : (Cut K wt s)ˣ) : Cut K wt s) = 1 + letter wt s a := by
  simp

theorem gen_near (wt : α → ℕ) (s : ℕ) (hwt : ∀ a, 0 < wt a) (a : α) :
    gen (K := K) wt s hwt a ∈ nearOne (wt a) := by
  simpa using letter_mem_layer (K := K) wt s a

theorem mu_near (wt : α → ℕ) (s : ℕ) (hwt : ∀ a, 0 < wt a) (g : FreeGroup α) :
    mu (K := K) wt s hwt g ∈ nearOne 1 :=
  FreeGroup.range_lift_le (s := nearOne 1)
    (by rintro _ ⟨a, rfl⟩; exact nearOne_anti wt s (hwt a) (gen_near wt s hwt a))
    ⟨g, rfl⟩

end

end ImproveDim

namespace ImproveDim

open scoped commutatorElement Pointwise
open Subgroup

variable {G : Type} [Group G] {α : Type}

abbrev gamma (G : Type) [Group G] (n : ℕ) : Subgroup G :=
  (⊤ : Subgroup G).lowerCentralSeries n

theorem comm_rotate_le {A B C N : Subgroup G} [N.Normal]
    (h₁ : ⁅⁅B, C⁆, A⁆ ≤ N) (h₂ : ⁅⁅C, A⁆, B⁆ ≤ N) : ⁅⁅A, B⁆, C⁆ ≤ N := by
  let q := QuotientGroup.mk' N
  rw [← QuotientGroup.ker_mk' N, ← Subgroup.map_eq_bot_iff]
  simp only [map_commutator]
  apply Subgroup.commutator_commutator_eq_bot_of_rotate
  · rw [← map_commutator, ← map_commutator, Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk']
    exact h₁
  · rw [← map_commutator, ← map_commutator, Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk']
    exact h₂

theorem gamma_comm (i j : ℕ) : ⁅gamma G i, gamma G j⁆ ≤ gamma G (i + j + 1) := by
  unfold gamma
  induction i generalizing j with
  | zero =>
    rw [Nat.zero_add, Subgroup.lowerCentralSeries_succ, commutator_comm ((⊤ : Subgroup G).lowerCentralSeries 0)]
    rfl
  | succ i ih =>
    rw [Subgroup.lowerCentralSeries_succ (⊤ : Subgroup G) i]
    apply comm_rotate_le
    · rw [commutator_comm (⊤ : Subgroup G), ← Subgroup.lowerCentralSeries_succ, commutator_comm]
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih (j + 1)
    · rw [commutator_comm ((⊤ : Subgroup G).lowerCentralSeries j), show i + 1 + j + 1 = (i + j + 1) + 1 by omega,
        Subgroup.lowerCentralSeries_succ]
      exact commutator_mono (ih j) le_rfl

theorem gamma_weighted_comm {i j : ℕ} (hi : 0 < i) (hj : 0 < j) {a b : G}
    (ha : a ∈ gamma G (i - 1)) (hb : b ∈ gamma G (j - 1)) :
    ⁅a, b⁆ ∈ gamma G (i + j - 1) := by
  rw [show i + j - 1 = (i - 1) + (j - 1) + 1 by omega]
  exact gamma_comm (i - 1) (j - 1) (commutator_mem_commutator ha hb)

def adIter (x y : G) : ℕ → G
  | 0 => y
  | n + 1 => ⁅x, adIter x y n⁆

abbrev NewLetters (x : α) := ℕ × {y : α // y ≠ x}

def newWt (wt : α → ℕ) (x : α) (b : NewLetters x) : ℕ := b.1 * wt x + wt b.2

def newGen (v : α → G) (x : α) (b : NewLetters x) : G :=
  adIter (v x) (v b.2) b.1

theorem newGen_mem {wt : α → ℕ} {v : α → G} {x : α} {C : ℕ → Subgroup G}
    (hcomm : ∀ i j, ∀ a ∈ C i, ∀ b ∈ C j, ⁅a,b⁆ ∈ C (i + j))
    (hv : ∀ a, v a ∈ C (wt a)) (b : NewLetters x) : newGen v x b ∈ C (newWt wt x b) := by
  obtain ⟨n, y⟩ := b
  induction n with
  | zero => simpa [newGen, adIter, newWt] using hv (y : α)
  | succ n ih =>
    unfold newGen adIter
    rw [show newWt wt x (n + 1, y) = wt x + newWt wt x (n, y) by
      simp [newWt, Nat.succ_mul]; omega]
    exact hcomm _ _ _ (hv x) _ ih

theorem adIter_conj (x y : G) (n : ℕ) :
    x * adIter x y n * x⁻¹ = adIter x y (n+1) * adIter x y n := by
  simp [adIter, commutatorElement_def, mul_assoc]

theorem adIter_conj_inv (x y : G) (n : ℕ) :
    x⁻¹ * adIter x y n * x = (x⁻¹ * adIter x y (n+1) * x)⁻¹ * adIter x y n := by
  simp [adIter, commutatorElement_def, mul_assoc]

/-- Collect all powers of one generator, keeping iterated commutators in the rest of the word. -/
theorem elimGroup (v : α → G) (x : α) (s : ℕ)
    (hz : ∀ (n : ℕ) (y : {y : α // y ≠ x}), s ≤ n → adIter (v x) (v y) n = 1)
    (g : FreeGroup α) :
    ∃ (g' : FreeGroup (NewLetters x)) (m : ℤ),
      FreeGroup.lift v g = FreeGroup.lift (newGen v x) g' * (v x) ^ m := by
  classical
  let B : Subgroup G := (FreeGroup.lift (newGen v x)).range
  have hgen (b : NewLetters x) : newGen v x b ∈ B := ⟨FreeGroup.of b, by simp⟩
  have hplus (b : NewLetters x) : v x * newGen v x b * (v x)⁻¹ ∈ B := by
    rcases b with ⟨n, y⟩
    rw [newGen, adIter_conj]
    exact B.mul_mem (hgen (n+1, y)) (hgen (n, y))
  have hminus (b : NewLetters x) : (v x)⁻¹ * newGen v x b * v x ∈ B := by
    rcases b with ⟨n, y⟩
    change (v x)⁻¹ * adIter (v x) (v y) n * v x ∈ B
    generalize hr : s - n = r
    induction r generalizing n with
    | zero => simp [hz n y (by omega)]
    | succ r ih =>
      rw [adIter_conj_inv]
      exact B.mul_mem (B.inv_mem (ih (n+1) (by omega))) (hgen (n,y))
  have hstable (z : G) (h : ∀ b, z * newGen v x b * z⁻¹ ∈ B) :
      ∀ p ∈ B, z * p * z⁻¹ ∈ B := by
    intro p hp
    change p ∈ (FreeGroup.lift (newGen v x)).range at hp
    rw [FreeGroup.range_lift_eq_closure] at hp
    have hincl : Subgroup.closure (Set.range (newGen v x)) ≤ B.comap (MulAut.conj z).toMonoidHom :=
      (Subgroup.closure_le _).2 (by rintro _ ⟨b, rfl⟩; exact h b)
    exact hincl hp
  have hnorm : v x ∈ Subgroup.normalizer (B : Set G) := by
    rw [Subgroup.mem_normalizer_iff]
    intro p
    constructor
    · exact hstable _ hplus p
    · intro hp
      have hh := hstable (v x)⁻¹ (by simpa using hminus) _ hp
      simpa [mul_assoc] using hh
  let Z := Subgroup.zpowers (v x)
  have hzB : Z ≤ Subgroup.normalizer (B : Set G) := Subgroup.zpowers_le.mpr hnorm
  have hrange : (FreeGroup.lift v).range ≤ B ⊔ Z := by
    apply FreeGroup.range_lift_le
    rintro _ ⟨a, rfl⟩
    by_cases h : a = x
    · subst a
      exact Subgroup.mem_sup_right (Subgroup.mem_zpowers _)
    · exact Subgroup.mem_sup_left (hgen (0, ⟨a,h⟩))
  have hg := hrange ⟨g, rfl⟩
  change FreeGroup.lift v g ∈ ((↑(B ⊔ Z) : Set G)) at hg
  rw [Subgroup.coe_mul_of_right_le_normalizer_left B Z hzB] at hg
  obtain ⟨p, hp, q, hq, heq⟩ := Set.mem_mul.mp hg
  rcases hp with ⟨g', rfl⟩
  rcases hq with ⟨m, rfl⟩
  exact ⟨g', m, heq.symm⟩

end ImproveDim

namespace ImproveDim

open MonoidAlgebra
open scoped Pointwise commutatorElement

noncomputable section

variable {α β K : Type} [CommRing K]

abbrev wlen (w : FreeMonoid α) : ℕ := w.toList.length

/-- At a fixed length, compare words by their binary mask of letters other than `x`. -/
def scoreList (x : α) [DecidableEq α] : List α → ℕ
  | [] => 0
  | a :: w => (if a = x then 0 else 2 ^ w.length) + scoreList x w

abbrev score (x : α) [DecidableEq α] (w : FreeMonoid α) : ℕ := scoreList x w.toList

@[simp] theorem scoreList_append (x : α) [DecidableEq α] (u v : List α) :
    scoreList x (u ++ v) = scoreList x u * 2 ^ v.length + scoreList x v := by
  induction u with
  | nil => simp [scoreList]
  | cons a u ih =>
    by_cases h : a = x <;> simp [scoreList, h, ih, pow_add, Nat.add_mul, Nat.add_assoc]

theorem score_mul (x : α) [DecidableEq α] (u v : FreeMonoid α) :
    score x (u * v) = score x u * 2 ^ wlen v + score x v :=
  scoreList_append x _ _

@[simp] theorem score_of_same (x : α) [DecidableEq α] : score x (FreeMonoid.of x) = 0 := by
  simp [score, scoreList]

@[simp] theorem score_of_other (x y : α) [DecidableEq α] (hy : y ≠ x) :
    score x (FreeMonoid.of y) = 1 := by simp [score, scoreList, hy]

def codeLetter (x : α) (b : NewLetters x) : FreeMonoid α :=
  FreeMonoid.ofList (List.replicate b.1 x ++ [b.2.val])

abbrev code (x : α) : FreeMonoid (NewLetters x) →* FreeMonoid α :=
  FreeMonoid.lift (codeLetter x)

@[simp] theorem codeLetter_zero (x : α) (y : {y : α // y ≠ x}) :
    codeLetter x (0,y) = FreeMonoid.of y.val := rfl

theorem codeLetter_succ (x : α) (n : ℕ) (y : {y : α // y ≠ x}) :
    codeLetter x (n+1,y) = FreeMonoid.of x * codeLetter x (n,y) := rfl

@[simp] theorem score_codeLetter (x : α) [DecidableEq α] (b : NewLetters x) :
    score x (codeLetter x b) = 1 := by
  obtain ⟨n,y⟩ := b
  induction n with
  | zero => simpa using score_of_other x y.val y.property
  | succ n ih => simp [codeLetter_succ, score_mul, ih]

@[simp] theorem wt_codeLetter (wt : α → ℕ) (x : α) (b : NewLetters x) :
    wtWord wt (codeLetter x b) = newWt wt x b := by
  obtain ⟨n,y⟩ := b
  simp [codeLetter, wtWord, newWt, List.sum_replicate]

theorem code_wt (wt : α → ℕ) (x : α) (w : FreeMonoid (NewLetters x)) :
    wtWord wt (code x w) = wtWord (newWt wt x) w := by
  induction w using FreeMonoid.inductionOn' with
  | one => simp
  | of_mul b a ih => simp [ih]

def readCode (x : α) [DecidableEq α] (i : ℕ) : List α → List (NewLetters x)
  | [] => []
  | a :: w => if h : a = x then readCode x (i + 1) w else (i, ⟨a, h⟩) :: readCode x 0 w

theorem readCode_replicate (x : α) [DecidableEq α] (i n : ℕ) (w : List α) :
    readCode x i (List.replicate n x ++ w) = readCode x (i+n) w := by
  induction n generalizing i with
  | zero => simp
  | succ n ih => simp [List.replicate_succ, readCode, ih, Nat.add_comm, Nat.add_left_comm]

theorem code_inj (x : α) : Function.Injective (code x) := by
  classical
  suffices h : Function.LeftInverse (fun w => FreeMonoid.ofList (readCode x 0 w.toList)) (code x) from
    h.injective
  intro w
  induction w using FreeMonoid.inductionOn' with
  | one => rfl
  | of_mul b a ih =>
    obtain ⟨n,y⟩ := b
    change FreeMonoid.ofList (readCode x 0 (code x (FreeMonoid.of (n,y) * a)).toList) =
      FreeMonoid.of (n,y) * a
    rw [map_mul, FreeMonoid.lift_eval_of, FreeMonoid.toList_mul]
    simp only [codeLetter, FreeMonoid.toList_ofList, List.append_assoc, List.singleton_append,
      readCode_replicate, Nat.zero_add, readCode, dif_neg y.property]
    exact congrArg (fun u => FreeMonoid.of (n,y) * u) ih

structure First (wt : α → ℕ) (x : α) [DecidableEq α] (p : Pol K α) (w : FreeMonoid α) : Prop where
  one : p.coeff w = 1
  atTerm : ∀ v, p.coeff v ≠ 0 →
    wtWord wt v = wtWord wt w ∧ wlen v = wlen w ∧ (v = w ∨ score x w < score x v)

theorem first_word (wt : α → ℕ) (x : α) [DecidableEq α] (w : FreeMonoid α) :
    First wt x (MonoidAlgebra.of K (FreeMonoid α) w) w where
  one := by simp [MonoidAlgebra.of]
  atTerm := by
    intro v hv
    have : v = w := by by_contra h; simp [MonoidAlgebra.of, h] at hv
    subst v
    exact ⟨rfl, rfl, Or.inl rfl⟩

theorem first_mul {wt : α → ℕ} {x : α} [DecidableEq α] {p q : Pol K α}
    {u v : FreeMonoid α} (hp : First wt x p u) (hq : First wt x q v) :
    First wt x (p*q) (u*v) := by
  classical
  constructor
  · rw [MonoidAlgebra.coeff_mul_mul_of_uniqueMul, hp.one, hq.one, mul_one]
    intro a b ha _ he
    obtain ⟨_, hlen, _⟩ := hp.atTerm a (Finsupp.mem_support_iff.mp ha)
    exact List.append_inj he hlen
  · intro z hz
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_mul.mp
      (MonoidAlgebra.support_coeff_mul_subset p q (Finsupp.mem_support_iff.mpr hz))
    obtain ⟨haw, hal, has⟩ := hp.atTerm a (Finsupp.mem_support_iff.mp ha)
    obtain ⟨hbw, hbl, hbs⟩ := hq.atTerm b (Finsupp.mem_support_iff.mp hb)
    refine ⟨by simp only [wtWord_mul, haw, hbw], by simp only [wlen, FreeMonoid.toList_mul, List.length_append, hal, hbl], ?_⟩
    simp only [score_mul, hbl]
    rcases has with rfl | has <;> rcases hbs with rfl | hbs
    · exact Or.inl rfl
    · exact Or.inr (by omega)
    · exact Or.inr (Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_right has (by positivity)) _)
    · exact Or.inr (Nat.add_lt_add (Nat.mul_lt_mul_of_pos_right has (by positivity)) hbs)

abbrev symbol (K : Type) [CommRing K] (x : α) : Pol K α :=
  MonoidAlgebra.of K (FreeMonoid α) (FreeMonoid.of x)

def lead (x y : α) : ℕ → Pol K α
  | 0 => symbol K y
  | n+1 => symbol K x * lead x y n - lead x y n * symbol K x

theorem lead_first (wt : α → ℕ) (x : α) [DecidableEq α] (b : NewLetters x) :
    First wt x (lead (K := K) x b.2 b.1) (codeLetter x b) := by
  obtain ⟨n,y⟩ := b
  induction n with
  | zero => exact first_word wt x _
  | succ n ih =>
    let w := codeLetter x (n,y)
    let l := FreeMonoid.of x
    let p : Pol K α := lead x y n
    have hl : First wt x (symbol K x * p) (l * w) := first_mul (first_word wt x l) ih
    have hr : First wt x (p * symbol K x) (w * l) := first_mul ih (first_word wt x l)
    have hsl : score x (l*w) = 1 := score_codeLetter x (n+1,y)
    have hsr : score x (w*l) = 2 := by rw [score_mul, show score x w = 1 from score_codeLetter x (n,y), show score x l = 0 from score_of_same x]; rfl
    have hrgt (a : FreeMonoid α) (ha : (p * symbol K x).coeff a ≠ 0) : 1 < score x a := by
      rcases (hr.atTerm _ ha).2.2 with rfl | h
      · omega
      · omega
    rw [codeLetter_succ]
    constructor
    · change ((symbol K x * p - p * symbol K x).coeff (l*w)) = 1
      have hh : (p * symbol K x).coeff (l*w) = 0 := by by_contra h; have := hrgt _ h; omega
      rw [MonoidAlgebra.coeff_sub, Finsupp.sub_apply, hl.one, hh, sub_zero]
    · intro a ha
      change (symbol K x * p).coeff a - (p * symbol K x).coeff a ≠ 0 at ha
      by_cases hh : (symbol K x * p).coeff a = 0
      · have hq : (p * symbol K x).coeff a ≠ 0 := by intro hz; exact ha (by rw [hh, hz, sub_zero])
        obtain ⟨hw, hn, _⟩ := hr.atTerm _ hq
        exact ⟨by change wtWord wt a = wtWord wt (l*w); rw [hw, wtWord_mul, wtWord_mul, Nat.add_comm],
          by change wlen a = wlen (l*w); rw [hn]; simp only [wlen, FreeMonoid.toList_mul, List.length_append, Nat.add_comm],
          Or.inr (by rw [hsl]; exact hrgt _ hq)⟩
      · exact hl.atTerm _ hh

def substPol {A : Type} [Ring A] [Algebra K A] (v : α → A) : Pol K α →ₐ[K] A :=
  MonoidAlgebra.lift K A (FreeMonoid α) (FreeMonoid.lift v)

@[simp] theorem substPol_of {A : Type} [Ring A] [Algebra K A] (v : α → A) (w : FreeMonoid α) :
    substPol v (of K (FreeMonoid α) w) = FreeMonoid.lift v w :=
  MonoidAlgebra.lift_of _ _

theorem substPol_sum {A : Type} [Ring A] [Algebra K A] (v : α → A) (p : Pol K α) :
    substPol v p = ∑ w ∈ p.coeff.support, p.coeff w • FreeMonoid.lift v w := by
  classical
  conv_lhs => rw [← MonoidAlgebra.sum_coeff_single p]
  simp only [Finsupp.sum, map_sum]
  congr 1
  funext w
  rw [show single w (p.coeff w) = p.coeff w • of K (FreeMonoid α) w by
    simp [MonoidAlgebra.of]]
  rw [map_smul, substPol_of]

theorem subst_word_layer {wt : α → ℕ} {wt' : β → ℕ} {s : ℕ} {v : β → Cut K wt s}
    (hv : ∀ a, v a ∈ layer (wt' a)) (w : FreeMonoid β) :
    FreeMonoid.lift v w ∈ layer (wtWord wt' w) := by
  induction w using FreeMonoid.inductionOn' with
  | one =>
    simp only [map_one, wtWord_one]
    exact (layer_eq wt).2 ⟨1, by simp, map_one _⟩
  | of_mul b a ih =>
    simpa only [map_mul, FreeMonoid.lift_eval_of, wtWord_mul, wtWord_of] using layer_mul (hv b) ih

theorem eval_layer {wt : α → ℕ} {wt' : β → ℕ} {s d : ℕ} {v : β → Cut K wt s}
    (hv : ∀ a, v a ∈ layer (wt' a)) {p : Pol K β} (hp : p ∈ high wt' d) :
    substPol v p ∈ layer d := by
  classical
  rw [substPol_sum]
  refine sum_mem fun w hw => ?_
  have hd : d ≤ wtWord wt' w := le_of_not_gt fun h => (Finsupp.mem_support_iff.mp hw) (hp w h)
  exact Submodule.smul_of_tower_mem (layer d) _ (layer_anti wt s hd (subst_word_layer hv w))

def substCut {wt : α → ℕ} {wt' : β → ℕ} {s : ℕ} (v : β → Cut K wt s)
    (hv : ∀ a, v a ∈ layer (wt' a)) : Cut K wt' s →ₐ[K] Cut K wt s :=
  Ideal.Quotient.liftₐ _ (substPol v) fun p hp => by
    simpa [layer_cut] using eval_layer (d := s) hv hp

@[simp] theorem substCut_mk {wt : α → ℕ} {wt' : β → ℕ} {s : ℕ} (v : β → Cut K wt s)
    (hv : ∀ a, v a ∈ layer (wt' a)) (p : Pol K β) :
    substCut v hv (mkCut K wt' s p) = substPol v p := rfl

end

end ImproveDim

namespace ImproveDim

open MonoidAlgebra
open scoped Pointwise commutatorElement

noncomputable section

variable {α β K : Type} [CommRing K]

theorem first_mem_high {wt : α → ℕ} {x : α} [DecidableEq α]
    {p : Pol K α} {w : FreeMonoid α} (h : First wt x p w) :
    p ∈ high wt (wtWord wt w) := by
  intro v hv
  by_contra hn
  exact (ne_of_lt hv) (h.atTerm v hn).1

abbrev muSub (wt : α → ℕ) (s : ℕ) (hwt : ∀ a, 0 < wt a) (x : α) (b : NewLetters x) :
    Cut K wt s :=
  (↑(newGen (gen (K := K) wt s hwt) x b) : Cut K wt s) - 1

theorem muSub_layer (wt : α → ℕ) (s : ℕ) (hwt : ∀ a, 0 < wt a) (x : α) (b : NewLetters x) :
    muSub (K := K) wt s hwt x b ∈ layer (newWt wt x b) :=
  newGen_mem (C := nearOne) (fun _ _ _ h _ h' => nearOne_comm h h') (gen_near wt s hwt) b

theorem muSub_lead (wt : α → ℕ) (s : ℕ) (hwt : ∀ a, 0 < wt a) (x : α) (b : NewLetters x) :
    muSub (K := K) wt s hwt x b - mkCut K wt s (lead x b.2 b.1) ∈
      layer (newWt wt x b + 1) := by
  obtain ⟨n,y⟩ := b
  induction n with
  | zero =>
    change ((↑(gen (K := K) wt s hwt (↑y : α)) : Cut K wt s) - 1) -
      mkCut K wt s (symbol K y) ∈ _
    rw [gen_val, show mkCut K wt s (symbol K y) = letter wt s y from rfl]
    simp
  | succ n ih =>
    let a : (Cut K wt s)ˣ := gen wt s hwt x
    let b : (Cut K wt s)ˣ := newGen (gen (K := K) wt s hwt) x (n,y)
    let X : Cut K wt s := letter wt s x
    let B : Cut K wt s := (b : Cut K wt s) - 1
    let P : Cut K wt s := mkCut K wt s (lead x y n)
    let k := wt x
    let d := newWt wt x (n,y)
    have hdeg : newWt wt x (n+1,y) = k+d := by
      dsimp [newWt,k,d]; rw [Nat.succ_mul]; omega
    have ha : (a : Cut K wt s) - 1 = X := by simp [a, X]
    have hX : X ∈ layer k := letter_mem_layer wt s x
    have hB : B ∈ layer d := muSub_layer wt s hwt x (n,y)
    have hi : B - P ∈ layer (d+1) := ih
    have ha' : a ∈ nearOne 1 := nearOne_anti wt s (hwt x) (gen_near wt s hwt x)
    have hb' : b ∈ nearOne 1 := nearOne_anti wt s
      (show 1 ≤ d by have := hwt y.val; dsimp [d,newWt]; omega) hB
    let c := a⁻¹ * b⁻¹
    have hc : (c : Cut K wt s) - 1 ∈ layer 1 :=
      (nearOne 1).mul_mem ((nearOne 1).inv_mem ha') ((nearOne 1).inv_mem hb')
    have hCB : X * B - B * X ∈ layer (k+d) :=
      sub_mem (layer_mul hX hB) (by simpa only [Nat.add_comm] using layer_mul hB hX)
    have hR : X * (B-P) - (B-P) * X ∈ layer (k+d+1) := by
      apply sub_mem
      · simpa only [Nat.add_assoc] using layer_mul hX hi
      · simpa only [show d+1+k = k+d+1 by omega] using layer_mul hi hX
    change ((↑⁅a,b⁆ : Cut K wt s) - 1) -
      mkCut K wt s (symbol K x * lead x y n - lead x y n * symbol K x) ∈ _
    rw [hdeg, unit_comm_formula, ha, map_sub, map_mul, map_mul]
    change (X*B - B*X) * (c : Cut K wt s) - (X*P - P*X) ∈ _
    rw [show (X*B - B*X) * (c : Cut K wt s) - (X*P - P*X) =
      (X*B-B*X) * ((c : Cut K wt s)-1) + (X*(B-P)-(B-P)*X) by noncomm_ring]
    exact add_mem (layer_mul hCB hc) hR

abbrev leadWord (x : α) (w : FreeMonoid (NewLetters x)) : Pol K α :=
  FreeMonoid.lift (fun b : NewLetters x => lead x b.2 b.1) w

theorem leadWord_first (wt : α → ℕ) (x : α) [DecidableEq α] (w : FreeMonoid (NewLetters x)) :
    First wt x (leadWord (K := K) x w) (code x w) := by
  induction w using FreeMonoid.inductionOn' with
  | one =>
    simp only [leadWord, map_one]
    exact first_word wt x 1
  | of_mul b v ih =>
    simp only [leadWord, map_mul, FreeMonoid.lift_eval_of]
    exact first_mul (lead_first wt x b) ih

theorem subst_word_lead (wt : α → ℕ) (s : ℕ) (hwt : ∀ a, 0 < wt a) (x : α)
    (w : FreeMonoid (NewLetters x)) :
    FreeMonoid.lift (muSub (K := K) wt s hwt x) w - mkCut K wt s (leadWord x w) ∈
      layer (wtWord (newWt wt x) w + 1) := by
  classical
  induction w using FreeMonoid.inductionOn' with
  | one => simp
  | of_mul b w ih =>
    let U := FreeMonoid.lift (muSub (K := K) wt s hwt x) w
    let L := mkCut K wt s (leadWord (K := K) x w)
    let u : Cut K wt s := muSub wt s hwt x b
    let l := mkCut K wt s (lead (K := K) x b.2 b.1)
    have hU : U ∈ layer (wtWord (newWt wt x) w) := subst_word_layer (muSub_layer wt s hwt x) w
    have hl : l ∈ layer (newWt wt x b) := (layer_eq wt).2
      ⟨_, (wt_codeLetter wt x b) ▸ first_mem_high (lead_first wt x b), rfl⟩
    have hdiff : u-l ∈ layer (newWt wt x b + 1) := muSub_lead wt s hwt x b
    simp only [leadWord, map_mul, FreeMonoid.lift_eval_of, wtWord_mul, wtWord_of]
    change u*U - l*L ∈ _
    rw [show u*U - l*L = (u-l)*U + l*(U-L) by noncomm_ring]
    refine add_mem ?_ ?_
    · simpa only [Nat.add_right_comm] using layer_mul hdiff hU
    · simpa only [Nat.add_assoc] using layer_mul hl ih

/-- The leading word of an iterated commutator is a run of `x` followed by one other letter.
These runs parse uniquely, giving a triangular substitution in the truncated ring. -/
theorem substCut_inj (wt : α → ℕ) (s : ℕ) (hwt : ∀ a, 0 < wt a) (x : α) :
    Function.Injective (substCut (muSub (K := K) wt s hwt x) (muSub_layer wt s hwt x)) := by
  classical
  apply (injective_iff_map_eq_zero _).2
  intro P hP
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective P
  by_contra hp
  rw [Ideal.Quotient.eq_zero_iff_mem, mem_high] at hp
  push Not at hp
  obtain ⟨w, hw, hne⟩ := hp
  let v := muSub (K := K) wt s hwt x
  let wt' := newWt wt x
  let deg := wtWord wt'
  obtain ⟨a, ha, haMin⟩ := Finset.exists_min_image p.coeff.support deg
    ⟨w, Finsupp.mem_support_iff.mpr hne⟩
  let S := p.coeff.support.filter (fun q => deg q = deg a ∧ wlen (code x q) = wlen (code x a))
  obtain ⟨b, hb, hbMin⟩ := Finset.exists_min_image S (fun q => score x (code x q))
    ⟨a, Finset.mem_filter.mpr ⟨ha,rfl,rfl⟩⟩
  obtain ⟨hbs, hbd, hbl⟩ := Finset.mem_filter.mp hb
  have hlow : deg b < s := hbd ▸ (haMin w (Finsupp.mem_support_iff.mpr hne)).trans_lt hw
  let output := code x b
  have hout : wtWord wt output = deg b := code_wt wt x b
  let extract : Cut K wt s →+ K := cCoeff wt s output (hout ▸ hlow)
  have extract_eq (q : Pol K α) : extract (mkCut K wt s q) = q.coeff output := rfl
  have extract_smul (c : K) (q : Cut K wt s) : extract (c • q) = c * extract q := by
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective q
    change extract (c • (Ideal.Quotient.mkₐ K (high wt s)) q) = _
    rw [← map_smul]
    exact Finsupp.smul_apply c q.coeff output
  have extract_zero {i : ℕ} (hle : wtWord wt output < i) {q : Cut K wt s} (hq : q ∈ layer i) :
      extract q = 0 := by
    obtain ⟨Q,hQ,rfl⟩ := (layer_eq wt).1 hq
    exact hQ output hle
  have hcoeff (q : FreeMonoid (NewLetters x)) (hq : q ∈ p.coeff.support) :
      extract (FreeMonoid.lift v q) = if q = b then 1 else 0 := by
    by_cases heq : deg q = deg b
    · have hdiff := subst_word_lead (K := K) wt s hwt x q
      have hvan := extract_zero (i := deg q+1) (by rw [hout, heq]; omega) hdiff
      rw [map_sub, extract_eq, sub_eq_zero] at hvan
      rw [hvan]
      have hqf := leadWord_first (K := K) wt x q
      by_cases hqb : q = b
      · subst q; simpa using hqf.one
      · rw [if_neg hqb]
        by_contra hqnc
        obtain ⟨_, hlen, hsc⟩ := hqf.atTerm output hqnc
        have hqin : q ∈ S := Finset.mem_filter.mpr ⟨hq, heq.trans hbd, hlen.symm.trans hbl⟩
        rcases hsc with he | hlt
        · exact hqb ((code_inj x he).symm)
        · exact (not_lt_of_ge (hbMin q hqin)) hlt
    · have hlt : deg b < deg q := lt_of_le_of_ne (hbd.trans_le (haMin _ hq)) (Ne.symm heq)
      have hne : q ≠ b := fun h => heq (congrArg deg h)
      rw [if_neg hne]
      exact extract_zero (hout ▸ hlt) (subst_word_layer (muSub_layer wt s hwt x) q)
  rw [substCut_mk, substPol_sum] at hP
  have h := congrArg extract hP
  rw [map_sum, map_zero] at h
  simp only [extract_smul] at h
  rw [Finset.sum_eq_single b] at h
  · rw [hcoeff b hbs, if_pos rfl, mul_one] at h
    exact Finsupp.mem_support_iff.mp hbs h
  · intro q hq hne
    rw [hcoeff q hq, if_neg hne, mul_zero]
  · exact fun h => (h hbs).elim

theorem substCut_lift (wt : α → ℕ) (s : ℕ) (hwt : ∀ a, 0 < wt a)
    (x : α) (hwt' : ∀ b, 0 < newWt wt x b) (f : FreeGroup (NewLetters x)) :
    Units.map (substCut (muSub (K := K) wt s hwt x) (muSub_layer wt s hwt x)).toRingHom.toMonoidHom
        (mu (newWt wt x) s hwt' f) =
      FreeGroup.lift (newGen (gen (K := K) wt s hwt) x) f := by
  change ((Units.map _).comp (mu (newWt wt x) s hwt')) f = _
  congr 1
  apply FreeGroup.ext_hom
  intro b
  apply Units.ext
  let T := substCut (muSub (K := K) wt s hwt x) (muSub_layer wt s hwt x)
  change T (↑(mu (K := K) (newWt wt x) s hwt' (FreeGroup.of b)) : Cut K (newWt wt x) s) =
    (↑(FreeGroup.lift (newGen (gen (K := K) wt s hwt) x) (FreeGroup.of b)) : Cut K wt s)
  rw [mu_of_val, map_add, map_one, FreeGroup.lift_apply_of]
  have hT : T (letter (newWt wt x) s b) = muSub wt s hwt x b := by
    change substCut _ (muSub_layer wt s hwt x) (mkCut K (newWt wt x) s (symbol K b)) = _
    rw [substCut_mk, substPol_of, FreeMonoid.lift_eval_of]
  rw [hT]
  change 1 + ((↑(newGen (gen (K := K) wt s hwt) x b) : Cut K wt s) - 1) = _
  abel

end

end ImproveDim

namespace ImproveDim

open MonoidAlgebra
open scoped commutatorElement

noncomputable section

variable {α β K G : Type} [CommRing K] [Group G]

theorem cCoeff_layer {wt : α → ℕ} {s n : ℕ} {w : FreeMonoid α} {hw : wtWord wt w < s}
    (hn : wtWord wt w < n) {p : Cut K wt s} (hp : p ∈ layer n) :
    cCoeff wt s w hw p = 0 := by
  obtain ⟨P,hP,rfl⟩ := (layer_eq wt).1 hp
  exact hP w hn

@[simp] theorem cCoeff_letter {wt : α → ℕ} {s : ℕ} {w : FreeMonoid α} (hw : wtWord wt w < s)
    (a : α) [DecidableEq (FreeMonoid α)] :
    cCoeff wt s w hw (letter (K := K) wt s a) = if w = FreeMonoid.of a then 1 else 0 := by
  rw [letter, cCoeff_mk]
  change (Finsupp.single (FreeMonoid.of a) (1 : K)) w = _
  simp [Finsupp.single_apply, eq_comm]

def coord {wt : α → ℕ} {s k : ℕ} (hpos : 0 < k)
    (w : FreeMonoid α) (hw : wtWord wt w = k) (hs : k < s) :
    (nearOne (K := K) (wt := wt) (s := s) k) →* Multiplicative K where
  toFun a := Multiplicative.ofAdd (cCoeff wt s w (hw ▸ hs) ((↑(a.1) : Cut K wt s) - 1))
  map_one' := by change Multiplicative.ofAdd (cCoeff wt s w _ ((1 : Cut K wt s) - 1)) = 1; simp
  map_mul' a b := by
    let A : Cut K wt s := ↑a.1
    let B : Cut K wt s := ↑b.1
    let c : Cut K wt s →+ K := cCoeff wt s w (hw ▸ hs)
    change c (A*B - 1) = c (A-1) + c (B-1)
    have hzero : c ((A-1)*(B-1)) = 0 :=
      cCoeff_layer (show wtWord wt w < k + k by omega) (layer_mul a.property b.property)
    rw [show A*B - 1 = (A-1) + (B-1) + (A-1)*(B-1) by noncomm_ring]
    simp only [map_add, hzero, add_zero]

theorem lift_after_hom {H : Type} [Group H] (v : α → G) (m : G →* H) (g : FreeGroup α) :
    m (FreeGroup.lift v g) = FreeGroup.lift (fun a => m (v a)) g :=
  FreeGroup.lift_unique (m.comp (FreeGroup.lift v)) (by simp)

theorem lift_all_one (v : α → G) (hv : ∀ x, v x = 1) (g : FreeGroup α) :
    FreeGroup.lift v g = 1 := by
  have he := FreeGroup.ext_hom (FreeGroup.lift v) 1 (by simp [hv])
  rw [he]; rfl

theorem newWt_pos {wt : α → ℕ} (hwt : ∀ a, 0 < wt a) (x : α) (a : NewLetters x) :
    0 < newWt wt x a := by
  have := hwt a.2.val
  unfold newWt; omega

theorem exp_zero [CharZero K] (wt : α → ℕ) (s : ℕ) (hwt : ∀ a, 0 < wt a)
    (x : α) (hmin : ∀ a, wt x ≤ wt a) (hs : wt x < s)
    (g : FreeGroup (NewLetters x)) (m : ℤ)
    (he : FreeGroup.lift (newGen (gen (K := K) wt s hwt) x) g * (gen wt s hwt x) ^ m = 1) :
    m = 0 := by
  classical
  let U := nearOne (K := K) (wt := wt) (s := s) (wt x)
  let c : U →* Multiplicative K := coord (hwt x) (FreeMonoid.of x) (by simp) hs
  let X : U := ⟨gen wt s hwt x, gen_near wt s hwt x⟩
  let v : NewLetters x → U := fun b => ⟨newGen (gen wt s hwt) x b,
    (nearOne_anti wt s) (show wt x ≤ newWt wt x b by
      have := hmin b.2.val; unfold newWt; omega) (muSub_layer wt s hwt x b)⟩
  have hv (b : NewLetters x) : c (v b) = 1 := by
    obtain ⟨n,y⟩ := b
    change cCoeff (K := K) wt s (FreeMonoid.of x) (by simpa using hs)
      (muSub wt s hwt x (n,y)) = 0
    cases n with
    | zero =>
      change cCoeff wt s (FreeMonoid.of x) (by simpa using hs)
        ((↑(gen (K := K) wt s hwt y) : Cut K wt s) - 1) = _
      rw [gen_val, add_sub_cancel_left, cCoeff_letter, if_neg]
      exact fun hh => y.property ((FreeMonoid.of_injective hh).symm)
    | succ n =>
      apply cCoeff_layer _ (muSub_layer wt s hwt x (n+1,y))
      rw [wtWord_of]
      have hm := hmin y.val
      have hp := hwt x
      change wt x < (n+1) * wt x + wt (y : α)
      rw [Nat.succ_mul]
      omega
  have hX : c X = Multiplicative.ofAdd 1 := by
    change cCoeff wt s (FreeMonoid.of x) (by simpa using hs)
      ((↑(gen (K := K) wt s hwt x) : Cut K wt s) - 1) = 1
    rw [gen_val, add_sub_cancel_left, cCoeff_letter, if_pos rfl]
  have hU : FreeGroup.lift v g * X ^ m = 1 := by
    apply Subtype.ext
    change U.subtype (FreeGroup.lift v g * X ^ m) = (1 : (Cut K wt s)ˣ)
    rw [map_mul, map_zpow, lift_after_hom]
    exact he
  have h := congrArg c hU
  rw [map_mul, map_zpow, map_one, lift_after_hom, lift_all_one _ hv, one_mul, hX] at h
  have hm := congrArg Multiplicative.toAdd h
  change m • (1 : K) = 0 at hm
  rw [zsmul_one] at hm
  exact_mod_cast hm

theorem lift_in_pair {H : Type} [Group H] (a : α → H) (b : α → G)
    (g : FreeGroup α) :
    FreeGroup.lift (fun x => (a x,b x)) g = (FreeGroup.lift a g, FreeGroup.lift b g) := by
  apply Prod.ext
  · exact lift_after_hom _ (MonoidHom.fst H G) g
  · exact lift_after_hom _ (MonoidHom.snd H G) g

theorem adIter_pair {H : Type} [Group H] (a₁ b₁ : H) (a₂ b₂ : G) (n : ℕ) :
    adIter (a₁,a₂) (b₁,b₂) n = (adIter a₁ b₁ n, adIter a₂ b₂ n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [adIter, ih, commutatorElement_def]; rfl

theorem elim_weighted [CharZero K] (wt : α → ℕ) (s : ℕ) (hwt : ∀ a, 0 < wt a)
    (x : α) (hmin : ∀ a, wt x ≤ wt a) (hs : wt x < s) (v : α → G)
    (C : ℕ → Subgroup G)
    (hcomm : ∀ i j, ∀ a ∈ C i, ∀ b ∈ C j, ⁅a,b⁆ ∈ C (i+j))
    (hzero : ∀ i, s ≤ i → C i = ⊥) (hv : ∀ a, v a ∈ C (wt a))
    (g : FreeGroup α) (hg : mu (K := K) wt s hwt g = 1) :
    ∃ g' : FreeGroup (NewLetters x),
      mu (K := K) (newWt wt x) s (newWt_pos hwt x) g' = 1 ∧
      FreeGroup.lift v g = FreeGroup.lift (newGen v x) g' := by
  let u := gen (K := K) wt s hwt
  have hup (b : NewLetters x) : newGen u x b ∈ nearOne (newWt wt x b) :=
    muSub_layer wt s hwt x b
  have hz (n : ℕ) (y : {y : α // y ≠ x}) (hn : s ≤ n) :
      adIter (u x,v x) (u y,v y) n = 1 := by
    have hsn : s ≤ newWt wt x (n,y) := by
      have hnn := Nat.le_mul_of_pos_right n (hwt x)
      change s ≤ n * wt x + wt y
      omega
    have h₁ := nearOne_anti wt s hsn (hup (n,y))
    rw [nearOne_cut, Subgroup.mem_bot] at h₁
    have h₂ := newGen_mem hcomm hv (n,y)
    rw [hzero _ hsn, Subgroup.mem_bot] at h₂
    rw [adIter_pair]
    exact Prod.ext h₁ h₂
  obtain ⟨g', m, he⟩ := elimGroup (fun a => (u a, v a)) x s hz g
  have hvpair : newGen (fun a => (u a,v a)) x = fun b => (newGen u x b, newGen v x b) := by
    funext b
    exact adIter_pair _ _ _ _ _
  rw [hvpair, lift_in_pair, lift_in_pair] at he
  have he₁ := congrArg Prod.fst he
  change mu wt s hwt g = FreeGroup.lift (newGen u x) g' * (u x)^m at he₁
  rw [hg] at he₁
  have hm : m = 0 := exp_zero wt s hwt x hmin hs g' m he₁.symm
  simp only [hm, zpow_zero, mul_one] at he₁ he
  refine ⟨g', ?_, congrArg Prod.snd he⟩
  let T := substCut (muSub (K := K) wt s hwt x) (muSub_layer wt s hwt x)
  have ht : Units.map T.toRingHom.toMonoidHom (mu (newWt wt x) s (newWt_pos hwt x) g') = 1 :=
    (substCut_lift wt s hwt x _ g').trans he₁.symm
  apply Units.ext
  apply substCut_inj wt s hwt x
  change T (↑(mu (K := K) (newWt wt x) s (newWt_pos hwt x) g') : Cut K (newWt wt x) s) = T 1
  rw [map_one]
  exact congrArg Units.val ht

def LocFinite (wt : α → ℕ) (s : ℕ) : Prop := ∀ j, j < s → Finite {a // wt a = j}

theorem newWt_finite {wt : α → ℕ} {s : ℕ} (hwt : ∀ a, 0 < wt a) (hf : LocFinite wt s) (x : α) :
    LocFinite (newWt wt x) s := by
  intro j hj
  have hfin (k : Fin (j+1)) : Finite {a // wt a = k.val} := hf _ (by omega)
  let F : {b : NewLetters x // newWt wt x b = j} →
      Fin (j+1) × (Σ k : Fin (j+1), {a : α // wt a = k.val}) := fun b =>
     let n := b.val.1
     let a := b.val.2.val
     have ha : wt a ≤ j := by
       have he : n * wt x + wt a = j := b.property
       omega
     have hn : n ≤ j := by
       have he : n * wt x + wt a = j := b.property
       have hm := Nat.le_mul_of_pos_right n (hwt x)
       omega
     (⟨n, by omega⟩, ⟨⟨wt a, by omega⟩, ⟨a,rfl⟩⟩)
  exact Finite.of_injective F (by
    intro a b he
    apply Subtype.ext
    apply Prod.ext (congrArg (fun v => v.1.val) he)
    apply Subtype.ext
    exact congrArg (fun v => v.2.2.val) he)

theorem newWt_card {wt : α → ℕ} {s : ℕ} (hwt : ∀ a, 0 < wt a) (hf : LocFinite wt s)
    (x : α) (hmin : ∀ a, wt x ≤ wt a) (hs : wt x < s) :
    Nat.card {a : NewLetters x // newWt wt x a = wt x} < Nat.card {a : α // wt a = wt x} := by
  classical
  have := hf _ hs
  have := newWt_finite hwt hf x _ hs
  let : Fintype {a : NewLetters x // newWt wt x a = wt x} := Fintype.ofFinite _
  let : Fintype {a : α // wt a = wt x} := Fintype.ofFinite _
  have hparts (b : {a : NewLetters x // newWt wt x a = wt x}) :
      b.val.1 = 0 ∧ wt b.val.2.val = wt x := by
    have h := b.property
    have hm := hmin b.val.2.val
    have hn := Nat.le_mul_of_pos_right b.val.1 (hwt x)
    unfold newWt at h
    omega
  let F : {a : NewLetters x // newWt wt x a = wt x} → {a : α // wt a = wt x} :=
    fun b => ⟨b.val.2.val, (hparts b).2⟩
  simp only [Nat.card_eq_fintype_card]
  apply Fintype.card_lt_of_injective_not_surjective F
  · intro b c he
    apply Subtype.ext
    apply Prod.ext ((hparts b).1.trans (hparts c).1.symm)
    apply Subtype.ext
    exact congrArg (fun q : {a : α // wt a = wt x} => (q : α)) he
  · intro h
    obtain ⟨b,hb⟩ := h ⟨x,rfl⟩
    exact b.val.2.property (congrArg (fun q : {a : α // wt a = wt x} => (q : α)) hb)

end

end ImproveDim

namespace ImproveDim

open MonoidAlgebra
open scoped commutatorElement

noncomputable section

variable {G K α β : Type} [Group G] [CommRing K] [CharZero K]

/-- Elimination decreases the number of letters of minimum weight. When that weight
is absent we can increase the lower bound, up to the truncation level. -/
theorem weightedUniversal (K : Type) [CommRing K] [CharZero K] (s : ℕ) {G : Type} [Group G]
    (C : ℕ → Subgroup G) (hzero : ∀ j, s ≤ j → C j = ⊥)
    (hc : ∀ i j, ∀ a ∈ C i, ∀ b ∈ C j, ⁅a,b⁆ ∈ C (i+j)) :
    ∀ t (α : Type) (wt : α → ℕ) k, 0 < k → s ≤ k+t →
      (hmin : ∀ a, k ≤ wt a) → (hwt : ∀ a, 0 < wt a) → LocFinite wt s →
      ∀ (v : α → G), (∀ a, v a ∈ C (wt a)) → ∀ g : FreeGroup α,
        mu (K := K) wt s hwt g = 1 → FreeGroup.lift v g = 1 := by
  intro t
  have easy (α : Type) (wt : α → ℕ) (hh : ∀ a, s ≤ wt a)
      (v : α → G) (hv : ∀ a, v a ∈ C (wt a)) (g : FreeGroup α) : FreeGroup.lift v g = 1 :=
    lift_all_one v (fun a => by simpa [hzero _ (hh a)] using hv a) g
  induction t with
  | zero =>
    intro α wt k _ hst hmin _ _ v hv g _
    exact easy α wt (fun a => hst.trans (hmin a)) v hv g
  | succ t ih =>
    classical
    suffices inner : ∀ k, 0 < k → s ≤ k+(t+1) → ∀ n (α : Type) (wt : α → ℕ),
        (∀ a, k ≤ wt a) → (hwt : ∀ a, 0 < wt a) → LocFinite wt s →
        Nat.card {a // wt a = k} = n →
        ∀ (v : α → G), (∀ a, v a ∈ C (wt a)) → ∀ g : FreeGroup α,
          mu (K := K) wt s hwt g = 1 → FreeGroup.lift v g = 1 by
      intro α wt k hk hst hmin hwt hf v hv g hg
      exact inner k hk hst _ α wt hmin hwt hf rfl v hv g hg
    intro k hk hst n
    induction n using Nat.strong_induction_on with
    | h n ihn =>
      intro α wt hmin hwt hf hn v hv g hg
      by_cases hks : k < s
      · by_cases hex : ∃ x, wt x = k
        · obtain ⟨x,hx⟩ := hex
          have hx_min (a : α) : wt x ≤ wt a := hx ▸ hmin a
          have hxs : wt x < s := hx ▸ hks
          obtain ⟨g', hg', he⟩ := elim_weighted wt s hwt x hx_min hxs v C hc hzero hv g hg
          rw [he]
          have hlt := newWt_card hwt hf x hx_min hxs
          rw [hx, hn] at hlt
          refine ihn _ hlt (NewLetters x) (newWt wt x) ?_ (newWt_pos hwt x)
            (newWt_finite hwt hf x) rfl (newGen v x) (newGen_mem hc hv) g' hg'
          intro a
          exact (hmin a.2.val).trans (Nat.le_add_left _ _)
        · push Not at hex
          exact ih α wt (k+1) (by omega) (by omega) (fun a => by
            have hn := hex a
            have hh := hmin a
            omega) hwt hf v hv g hg
      · exact easy α wt (fun a => (le_of_not_gt hks).trans (hmin a)) v hv g

abbrev unitWt (α : Type) : α → ℕ := fun _ => 1

abbrev rho (K α : Type) [CommRing K] (s : ℕ) : FreeGroup α →* (Cut K (unitWt α) s)ˣ :=
  mu (unitWt α) s (fun _ => Nat.one_pos)

theorem magnusKernel_finite [Finite α] (s : ℕ) (f : FreeGroup α)
    (hf : rho K α s f = 1) :
    f ∈ gamma (FreeGroup α) (s-1) := by
  let N := gamma (FreeGroup α) (s-1)
  let q := QuotientGroup.mk' N
  let C (i : ℕ) := (gamma (FreeGroup α) (i-1)).map q
  have hz (i : ℕ) (hi : s ≤ i) : C i = ⊥ := by
    change (gamma (FreeGroup α) (i-1)).map q = ⊥
    rw [Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk']
    exact Subgroup.lowerCentralSeries_antitone _ (by omega)
  have hc (i j : ℕ) : ⁅C i, C j⁆ ≤ C (i+j) := by
    dsimp [C]
    rw [← Subgroup.map_commutator]
    apply Subgroup.map_mono
    exact (gamma_comm _ _).trans (Subgroup.lowerCentralSeries_antitone _ (by omega))
  have hv (a : α) : q (FreeGroup.of a) ∈ C (unitWt α a) :=
    ⟨FreeGroup.of a, Subgroup.mem_top _, rfl⟩
  have h := weightedUniversal K s C hz
    (fun i j a ha b hb => hc i j (Subgroup.commutator_mem_commutator ha hb)) s α (unitWt α) 1
    (by omega) (by omega) (fun _ => le_rfl) (fun _ => Nat.one_pos) (fun _ _ => inferInstance)
    (fun a => q (FreeGroup.of a)) hv f hf
  have he : q f = 1 := (show q f = _ by
    simpa only [FreeGroup.lift_of_eq_id, MonoidHom.id_apply] using
      lift_after_hom FreeGroup.of q f).trans h
  change f ∈ N
  rw [← QuotientGroup.ker_mk' N]
  exact he

theorem rho_map (K : Type) [CommRing K] {α β : Type} (s : ℕ) (p : α → β) (f : FreeGroup α) :
    rho K α s f = 1 → rho K β s (FreeGroup.map p f) = 1 := by
  let T := substCut (fun a => letter (K := K) (unitWt β) s (p a))
    (wt' := unitWt α) (fun a => letter_mem_layer (unitWt β) s (p a))
  have hT (a : α) : T (letter (unitWt α) s a) = letter (unitWt β) s (p a) := by
    change T (mkCut K (unitWt α) s (symbol K a)) = _
    dsimp only [T]
    rw [substCut_mk, substPol_of, FreeMonoid.lift_eval_of]
  have hm : (rho K β s).comp (FreeGroup.map p) =
      (Units.map T.toRingHom.toMonoidHom).comp (rho K α s) := by
    apply FreeGroup.ext_hom
    intro a
    apply Units.ext
    change (↑(rho K β s (FreeGroup.map p (FreeGroup.of a))) : Cut K (unitWt β) s) =
      T (↑(rho K α s (FreeGroup.of a)) : Cut K (unitWt α) s)
    rw [FreeGroup.map.of, mu_of_val, mu_of_val, map_add, map_one, hT]
  intro h
  change ((rho K β s).comp (FreeGroup.map p)) f = 1
  rw [hm, MonoidHom.comp_apply, h, map_one]

theorem magnusKernel (s : ℕ) (f : FreeGroup α) (hf : rho K α s f = 1) :
    f ∈ gamma (FreeGroup α) (s-1) := by
  classical
  by_cases hα : Nonempty α
  · obtain ⟨a₀⟩ := hα
    let S := insert a₀ (f.toWord.map Prod.fst).toFinset
    let B := {a // a ∈ S}
    let p : α → B := fun a => if h : a ∈ S then ⟨a,h⟩ else ⟨a₀,Finset.mem_insert_self _ _⟩
    let ι : B → α := Subtype.val
    have hre : FreeGroup.map ι (FreeGroup.map p f) = f := by
      nth_rewrite 1 2 [← FreeGroup.mk_toWord (x := f)]
      simp only [FreeGroup.map.mk, List.map_map]
      congr 1
      conv_rhs => rw [← List.map_id f.toWord]
      apply List.map_congr_left
      rintro ⟨a,b⟩ h
      have ha : a ∈ S := Finset.mem_insert_of_mem (List.mem_toFinset.mpr (List.mem_map.mpr ⟨_,h,rfl⟩))
      simp [p, ι, ha]
    have h := magnusKernel_finite s (FreeGroup.map p f) (rho_map K s p f hf)
    rw [← hre]
    have hm := Subgroup.mem_map_of_mem (FreeGroup.map ι) h
    rw [Subgroup.map_lowerCentralSeries] at hm
    exact Subgroup.lowerCentralSeries_mono _ le_top hm
  · have : IsEmpty α := not_nonempty_iff.mp hα
    have h : f = 1 := by
      simpa only [FreeGroup.lift_of_eq_id, MonoidHom.id_apply] using
        lift_all_one FreeGroup.of (fun a => isEmptyElim a) f
    rw [h]
    exact one_mem _

end

end ImproveDim

namespace ImproveDim

noncomputable section

variable {G : Type} [Group G]

abbrev FunQ (G : Type) := G → ℚ

def shift (a : G) : Module.End ℚ (FunQ G) where
  toFun p g := p (a * g)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem shift_apply (a : G) (p : FunQ G) (g : G) : shift a p g = p (a * g) := rfl

def delta (a : G) : Module.End ℚ (FunQ G) := shift a - 1

@[simp] theorem delta_apply (a : G) (p : FunQ G) (g : G) :
    delta a p g = p (a * g) - p g := rfl

abbrev Steps (C : ℕ → Subgroup G) := List (Σ k : ℕ, C k)

def diff {C : ℕ → Subgroup G} : Steps C → Module.End ℚ (FunQ G)
  | [] => 1
  | a :: l => diff l * delta a.2.val

/-- Each finite difference costs the weight assigned to its group element. -/
def degree (C : ℕ → Subgroup G) (d : ℕ) (p : FunQ G) : Prop :=
  ∀ l : Steps C, d < (l.map Sigma.fst).sum → diff l p = 0

namespace degree

variable {C : ℕ → Subgroup G} {d e k : ℕ} {p q : FunQ G}

theorem mono (h : degree C d p) (hde : d ≤ e) : degree C e p :=
  fun l hl => h l (hde.trans_lt hl)

theorem zero : degree C d (0 : FunQ G) := fun l _ => map_zero (diff l)

theorem add (hp : degree C d p) (hq : degree C d q) : degree C d (p + q) := by
  intro l hl
  rw [map_add, hp _ hl, hq _ hl, add_zero]

theorem sub (hp : degree C d p) (hq : degree C d q) : degree C d (p - q) := by
  intro l hl
  rw [map_sub, hp _ hl, hq _ hl, sub_zero]

theorem smul (hp : degree C d p) (r : ℚ) : degree C d (r • p) := by
  intro l hl
  rw [map_smul, hp _ hl, smul_zero]

theorem const (r : ℚ) : degree C d (fun _ => r) := by
  intro l hl
  cases l with
  | nil => simp at hl
  | cons a l =>
    change diff l (delta a.2.val (fun _ => r)) = 0
    have he : delta a.2.val (fun _ => r) = 0 := by ext; simp
    rw [he, map_zero]

theorem delta_of_le (hp : degree C d p) {a : G} (ha : a ∈ C k) (hk : k ≤ d) :
    degree C (d-k) (ImproveDim.delta a p) := by
  intro l hl
  have he : d < ((⟨k, ⟨a, ha⟩⟩ :: l).map Sigma.fst).sum := by
    simp only [List.map_cons, List.sum_cons]
    omega
  exact hp _ he

theorem delta_eq_zero (hp : degree C d p) {a : G} (ha : a ∈ C k) (hk : d < k) :
    ImproveDim.delta a p = 0 := by
  exact hp [⟨k, ⟨a, ha⟩⟩] (by simpa)

theorem shift (hp : degree C d p) {a : G} (ha : a ∈ C k) :
    degree C d (ImproveDim.shift a p) := by
  have he : ImproveDim.shift a p = ImproveDim.delta a p + p := by ext; simp
  rw [he]
  apply add _ hp
  by_cases hk : k ≤ d
  · exact (delta_of_le hp ha hk).mono (Nat.sub_le ..)
  · rw [delta_eq_zero hp ha (by omega)]
    exact zero

theorem mul (hp : degree C d p) (hq : degree C e q) : degree C (d+e) (p*q) := by
  intro l hl
  induction l generalizing d e p q with
  | nil => simp at hl
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons] at hl
    change diff l (delta a.2.val (p * q)) = 0
    have he : delta a.2.val (p*q) = delta a.2.val p * ImproveDim.shift a.2.val q +
        p * delta a.2.val q := by
      ext g
      simp
      ring
    rw [he, map_add]
    have h₁ : diff l (delta a.2.val p * ImproveDim.shift a.2.val q) = 0 := by
      by_cases hk : a.1 ≤ d
      · exact ih (delta_of_le hp a.2.property hk) (hq.shift a.2.property) (by omega)
      · rw [delta_eq_zero hp a.2.property (by omega), zero_mul, map_zero]
    have h₂ : diff l (p * delta a.2.val q) = 0 := by
      by_cases hk : a.1 ≤ e
      · exact ih hp (delta_of_le hq a.2.property hk) (by omega)
      · rw [delta_eq_zero hq a.2.property (by omega), mul_zero, map_zero]
    rw [h₁, h₂, add_zero]

theorem sum {ι : Type} {v : Finset ι} {p : ι → FunQ G}
    (h : ∀ i ∈ v, degree C d (p i)) : degree C d (∑ i ∈ v, p i) := by
  intro l hl
  rw [map_sum]
  exact Finset.sum_eq_zero fun i hi => h i hi l hl

theorem delta_pow (hp : degree C d p) {a : G} (ha : a ∈ C k) (n : ℕ) :
    (k*n ≤ d → degree C (d-k*n) (((ImproveDim.delta a)^n) p)) ∧
    (d < k*n → ((ImproveDim.delta a)^n) p = 0) := by
  induction n with
  | zero => simpa using hp
  | succ n ih =>
    rw [Nat.mul_succ, pow_succ', Module.End.mul_apply]
    by_cases hk : k*n ≤ d
    · exact ⟨fun h => by
        convert delta_of_le (ih.1 hk) ha (by omega) using 1; omega,
        fun h => delta_eq_zero (ih.1 hk) ha (by omega)⟩
    · rw [ih.2 (by omega), map_zero]
      exact ⟨fun _ => zero, fun _ => rfl⟩

end degree

def chooseQ (x : ℚ) (n : ℕ) : ℚ := (descPochhammer ℚ n).eval x / n.factorial

@[simp] theorem chooseQ_nat (t n : ℕ) : chooseQ (t : ℚ) n = (t.choose n : ℚ) :=
  (Nat.cast_choose_eq_descPochhammer_div ℚ t n).symm

theorem degree_choose {C : ℕ → Subgroup G} {k : ℕ} {m : FunQ G}
    (hm : degree C k m) (n : ℕ) : degree C (k*n) (fun g => chooseQ (m g) n) := by
  have h : degree C (k*n) (fun g => (descPochhammer ℚ n).eval (m g)) := by
    induction n with
    | zero => simpa using (degree.const (C := C) (d := 0) 1)
    | succ n ih =>
      rw [Nat.mul_succ]
      simp only [descPochhammer_succ_eval]
      exact ih.mul (hm.sub (degree.const (n : ℚ)))
  convert h.smul (↑n.factorial : ℚ)⁻¹ using 1
  funext g
  simp [chooseQ, div_eq_mul_inv, mul_comm]

theorem shift_pow (a : G) (t : ℕ) : (shift a)^t = shift (a^t) := by
  induction t with
  | zero => ext p g; simp
  | succ t ih =>
    rw [pow_succ, ih]
    ext p g
    rw [Module.End.mul_apply, shift_apply, shift_apply, shift_apply, pow_succ', mul_assoc]

theorem shift_newton (a : G) (t : ℕ) (p : FunQ G) (g : G) :
    p (a^t*g) = ∑ n ∈ Finset.range (t+1), (t.choose n : ℚ) * (((delta a)^n) p) g := by
  have h : (shift a)^t = ∑ n ∈ Finset.range (t+1), (delta a)^n * (t.choose n : Module.End ℚ (FunQ G)) := by
    have he : shift a = delta a + 1 := by ext q x; simp
    rw [he, (Commute.one_right (delta a)).add_pow]
    simp
  calc
    p (a^t*g) = ((shift a)^t) p g := by rw [shift_pow]; rfl
    _ = _ := by
      rw [h, LinearMap.sum_apply, Finset.sum_apply]
      apply Finset.sum_congr rfl
      intro n _
      rw [Module.End.mul_apply, Module.End.natCast_apply, map_nsmul]
      change t.choose n • (((delta a)^n) p) g = _
      rw [nsmul_eq_mul]

/-- Newton's formula interpolates a variable power of a weight-`k` element without
increasing the degree of the function being evaluated. -/
theorem interpolate_twist {C : ℕ → Subgroup G} {k d : ℕ} {a : G} (ha : a ∈ C k)
    {m : FunQ G} (hm : degree C k m) {p : FunQ G} (hp : degree C d p) (N : ℕ) :
    ∃ q : FunQ G, degree C d q ∧ ∀ g t : _, t ≤ N → m g = (t : ℚ) →
      q g = p (a^t*g) := by
  refine ⟨∑ n ∈ Finset.range (N+1), (fun g => chooseQ (m g) n) * (((delta a)^n) p), ?_, ?_⟩
  · apply degree.sum
    intro n _
    obtain ⟨hl, hg⟩ := hp.delta_pow ha n
    by_cases hk : k*n ≤ d
    · exact ((degree_choose hm n).mul (hl hk)).mono (by omega)
    · rw [hg (by omega), mul_zero]
      exact degree.zero
  · intro g t ht hm'
    simp only [Finset.sum_apply, Pi.mul_apply, hm', chooseQ_nat]
    rw [shift_newton a t p g]
    symm
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro n hn hn'
    have hlt : t < n := by simp only [Finset.mem_range] at hn'; omega
    simp [Nat.choose_eq_zero_of_lt hlt]

end

end ImproveDim

namespace ImproveDim

noncomputable section

variable {G ι : Type} [Group G] {C : ℕ → Subgroup G} {d k : ℕ}
variable {I : Finset ι} {c : ι → ℤ} {f : G} {r : ι → G}

/-- A finite integral relation tested against functions of bounded difference degree. -/
def Relation (C : ℕ → Subgroup G) (d : ℕ) (I : Finset ι) (c : ι → ℤ) (f : G) (r : ι → G) : Prop :=
  ∀ p : FunQ G, degree C d p → p f = ∑ i ∈ I, (c i : ℚ) * p (r i)

theorem Relation.twist (hrel : Relation C d I c f r) {a : G} (ha : a ∈ C k)
    {m : FunQ G} (hm : degree C k m) (e : G → ℤ)
    (hf : m f = (e f : ℚ)) (hr : ∀ i ∈ I, m (r i) = (e (r i) : ℚ)) :
    Relation C d I c (a^(e f)*f) (fun i => a^(e (r i))*r i) := by
  classical
  intro p hp
  let S := insert f (I.image r)
  let M : ℕ := S.sup fun g => (e g).natAbs
  let m' : FunQ G := fun g => ↑M + m g
  have hm' : degree C k m' := (degree.const (M : ℚ)).add hm
  let b := a ^ (-(M : ℤ))
  have hb : b ∈ C k := (C k).zpow_mem ha _
  obtain ⟨q, hq, hfit⟩ := interpolate_twist ha hm' (hp.shift hb) (M+M)
  have he (g : G) (hg : g ∈ S) (hme : m g = (e g : ℚ)) : q g = p (a^(e g)*g) := by
    have hM : (e g).natAbs ≤ M := Finset.le_sup (f := fun g => (e g).natAbs) hg
    have hM' : ((e g).natAbs : ℤ) ≤ M := by exact_mod_cast hM
    have hlo' : -(e g) ≤ ((-(e g)).natAbs : ℤ) := Int.le_natAbs
    rw [Int.natAbs_neg] at hlo'
    have hlo : -(M : ℤ) ≤ e g := by omega
    have hhi := (show e g ≤ ((e g).natAbs : ℤ) from Int.le_natAbs).trans hM'
    let t := ((M : ℤ) + e g).toNat
    have ht : (t : ℤ) = (M : ℤ) + e g := Int.toNat_of_nonneg (by omega)
    have htM : t ≤ M + M := by omega
    have hm't : m' g = (t : ℚ) := by
      dsimp [m']
      rw [hme]
      exact_mod_cast ht.symm
    rw [hfit g t htM hm't, shift_apply, ← mul_assoc]
    have heq : b * a ^ t = a ^ (e g) := by
      dsimp only [b]
      rw [← zpow_natCast, ← zpow_add, ht]
      congr 1
      omega
    rw [heq]
  calc
    p (a^(e f)*f) = q f := (he f (Finset.mem_insert_self ..) hf).symm
    _ = ∑ i ∈ I, (c i : ℚ) * q (r i) := hrel q hq
    _ = ∑ i ∈ I, (c i : ℚ) * p (a^(e (r i))*r i) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [he _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem r hi)) (hr i hi)]

theorem Relation.int_eq (hrel : Relation C d I c f r) {z : G → ℤ}
    (hz : degree C d fun g => (z g : ℚ)) : z f = ∑ i ∈ I, c i * z (r i) := by
  exact_mod_cast (hrel _ hz)

/-- Eliminate one integral coordinate by multiplying each point by a power of the same element. -/
theorem zero_coordinate (hrel : Relation C d I c f r) (hkd : k ≤ d)
    (hf : f ∈ C k) (hr : ∀ i ∈ I, r i ∈ C k) (H : Subgroup (C k))
    (hrH : ∀ i (hi : i ∈ I), (⟨r i, hr i hi⟩ : C k) ∈ H)
    (z : C k →* Multiplicative ℤ) (m : G → ℤ)
    (hz : ∀ g : C k, Multiplicative.toAdd (z g) = m g)
    (hm : degree C k fun g => (m g : ℚ)) :
    ∃ b : C k, b ∈ H ∧ ∃ u : ι → C k, (∀ i ∈ I, u i ∈ H) ∧
      Relation C d I c ((b : G)*f) (fun i => (u i : G)*r i) ∧
      m ((b : G)*f) = 0 ∧ ∀ i ∈ I, m ((u i : G)*r i) = 0 := by
  let D := H.map z
  obtain ⟨v, hv⟩ := D.isCyclic_iff_exists_zpowers_eq_top.mp inferInstance
  obtain ⟨a, ha, haz⟩ : v ∈ D := hv ▸ Subgroup.mem_zpowers v
  let n := m a
  have hd (g : C k) (hg : g ∈ H) : n ∣ m g := by
    have hmem : z g ∈ D := ⟨g, hg, rfl⟩
    rw [← hv, ← haz, Subgroup.mem_zpowers_iff] at hmem
    obtain ⟨t, ht⟩ := hmem
    refine ⟨t, ?_⟩
    have ht' := congrArg Multiplicative.toAdd ht
    change t • Multiplicative.toAdd (z a) = Multiplicative.toAdd (z g) at ht'
    rw [hz a, hz g, zsmul_eq_mul, mul_comm] at ht'
    exact ht'.symm
  have hdi (i : ι) (hi : i ∈ I) : n ∣ m (r i) := hd ⟨r i, hr i hi⟩ (hrH i hi)
  have hdf : n ∣ m f := by
    rw [hrel.int_eq (hm.mono hkd)]
    apply Finset.dvd_sum
    exact fun i hi => dvd_mul_of_dvd_right (hdi i hi) (c i)
  by_cases hn : n = 0
  · refine ⟨1, H.one_mem, fun _ => 1, fun _ _ => H.one_mem, ?_, ?_, ?_⟩
    · simpa using hrel
    · simpa [hn] using hdf
    · intro i hi
      simpa [hn] using hdi i hi
  · let e (g : G) : ℤ := -(m g / n)
    let p : FunQ G := (-(n : ℚ)⁻¹) • fun g => (m g : ℚ)
    have hp : degree C k p := hm.smul _
    have hmul (g : G) (hg : n ∣ m g) : e g * n = - m g := by
      simp only [e, neg_mul, Int.ediv_mul_cancel hg]
    have he (g : G) (hg : n ∣ m g) : p g = (e g : ℚ) := by
      have hcast : (e g : ℚ) * (n : ℚ) = -(m g : ℚ) := by exact_mod_cast hmul g hg
      change (-(n : ℚ)⁻¹) * (m g : ℚ) = (e g : ℚ)
      have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast hn
      rw [neg_mul, mul_comm (n : ℚ)⁻¹, ← neg_mul, ← div_eq_mul_inv]
      exact (div_eq_iff hn').2 hcast.symm
    have hzero (g : C k) (hg : n ∣ m g) : m ((a : G) ^ (e g) * (g : G)) = 0 := by
      have hh := hz (a ^ (e g) * g)
      rw [map_mul, map_zpow] at hh
      change e g • Multiplicative.toAdd (z a) + Multiplicative.toAdd (z g) =
        m ((a : G) ^ (e g) * (g : G)) at hh
      rw [hz a, hz g, zsmul_eq_mul] at hh
      change e (g : G) * n + m g = _ at hh
      rw [hmul _ hg, neg_add_cancel] at hh
      exact hh.symm
    refine ⟨a^(e f), H.zpow_mem ha _, fun i => a^(e (r i)),
      fun _ _ => H.zpow_mem ha _, ?_, hzero ⟨f,hf⟩ hdf, fun i hi => hzero ⟨r i,hr i hi⟩ (hdi i hi)⟩
    simpa only [Subgroup.coe_zpow] using
      hrel.twist a.property hp e (he f hdf) (fun i hi => he (r i) (hdi i hi))

end

end ImproveDim

namespace ImproveDim

open MonoidAlgebra
noncomputable section

variable {α ι : Type}

abbrev ICut (α : Type) (s : ℕ) := Cut ℤ (unitWt α) s

def magnusFilt (α : Type) (s k : ℕ) : Subgroup (FreeGroup α) :=
  (nearOne k).comap (rho ℤ α s)

theorem mem_magnusFilt {s k : ℕ} {g : FreeGroup α} :
    g ∈ magnusFilt α s k ↔ ((rho ℤ α s g : ICut α s) - 1) ∈ layer k :=
  Iff.rfl

theorem magnusFilt_one (s : ℕ) (g : FreeGroup α) : g ∈ magnusFilt α s 1 :=
  mu_near (unitWt α) s (fun _ => Nat.one_pos) g

def magEval (s : ℕ) (w : FreeMonoid α) (hw : wtWord (unitWt α) w < s) (x : ICut α s) :
    FunQ (FreeGroup α) :=
  fun g => (cCoeff (K := ℤ) (unitWt α) s w hw (x * (rho ℤ α s g : ICut α s)) : ℚ)

theorem delta_magEval (s : ℕ) (w : FreeMonoid α) (hw : wtWord (unitWt α) w < s)
    (x : ICut α s) (a : FreeGroup α) :
    delta a (magEval s w hw x) = magEval s w hw (x * ((rho ℤ α s a : ICut α s) - 1)) := by
  ext g
  simp only [delta_apply, magEval, map_mul, Units.val_mul, ← Int.cast_sub, ← map_sub]
  congr 2
  noncomm_ring

theorem diff_magEval_zero {s n : ℕ} (w : FreeMonoid α) (hw : wtWord (unitWt α) w < s)
    (l : Steps (magnusFilt α s)) (x : ICut α s) (hx : x ∈ layer n)
    (h : wtWord (unitWt α) w < n + (l.map Sigma.fst).sum) :
    diff l (magEval s w hw x) = 0 := by
  induction l generalizing n x with
  | nil =>
    simp only [List.map_nil, List.sum_nil, Nat.add_zero] at h
    funext g
    change (cCoeff (K := ℤ) (unitWt α) s w hw (x * (rho ℤ α s g : ICut α s)) : ℚ) = 0
    rw [cCoeff_layer h (Ideal.mul_mem_right _ _ hx), Int.cast_zero]
  | cons a l ih =>
    change diff l (delta a.2.val (magEval s w hw x)) = 0
    rw [delta_magEval]
    apply ih _ (layer_mul hx (mem_magnusFilt.mp a.2.property))
    simpa only [List.map_cons, List.sum_cons, Nat.add_assoc] using h

def zCoord (s : ℕ) (w : FreeMonoid α) (hw : wtWord (unitWt α) w < s)
    (g : FreeGroup α) : ℤ :=
  cCoeff (unitWt α) s w hw ((rho ℤ α s g : ICut α s) - 1)

theorem degree_zCoord {s : ℕ} (w : FreeMonoid α) (hw : wtWord (unitWt α) w < s) :
    degree (magnusFilt α s) (wtWord (unitWt α) w) (fun g => (zCoord s w hw g : ℚ)) := by
  have hone : (1 : ICut α s) ∈ layer 0 :=
    (layer_eq (unitWt α)).mpr ⟨1, by simp, map_one _⟩
  have h : degree (magnusFilt α s) (wtWord (unitWt α) w) (magEval s w hw 1) :=
    fun l hl => diff_magEval_zero w hw l 1 hone (by simpa using hl)
  convert h.sub (degree.const (↑(cCoeff (K := ℤ) (unitWt α) s w hw (1 : ICut α s)) : ℚ)) using 1
  funext g
  simp [zCoord, magEval]

def zHom {s k : ℕ} (hk : 0 < k) (hks : k < s) (w : FreeMonoid α)
    (hw : wtWord (unitWt α) w = k) : (magnusFilt α s k) →* Multiplicative ℤ :=
  (coord hk w hw hks).comp
    (((rho ℤ α s).comp (magnusFilt α s k).subtype).codRestrict (nearOne k) fun g => g.property)

theorem zCoord_mul {s k : ℕ} (hk : 0 < k) (hks : k < s) (w : FreeMonoid α)
    (hw : wtWord (unitWt α) w = k) {a b : FreeGroup α}
    (ha : a ∈ magnusFilt α s k) (hb : b ∈ magnusFilt α s k) :
    zCoord s w (hw ▸ hks) (a*b) =
      zCoord s w (hw ▸ hks) a + zCoord s w (hw ▸ hks) b :=
  congrArg Multiplicative.toAdd ((zHom hk hks w hw).map_mul ⟨a, ha⟩ ⟨b, hb⟩)

def vanishesOutside {s k : ℕ} (hks : k < s) (S : Finset (FreeMonoid α)) (g : FreeGroup α) : Prop :=
  ∀ w ∉ S, ∀ hw : wtWord (unitWt α) w = k, zCoord s w (hw ▸ hks) g = 0

variable {s k : ℕ} {I : Finset ι} {c : ι → ℤ} {R : Subgroup (FreeGroup α)}
variable {f : FreeGroup α} {r : ι → FreeGroup α}

/-- Eliminate the remaining coordinates of degree `k`. Each correction is built from
the subgroup points, so it preserves all the coordinates already zero on those points. -/
theorem elim_outside (hk : 0 < k) (hks : k < s) (S : Finset (FreeMonoid α))
    (hrel : Relation (magnusFilt α s) (s-1) I c f r)
    (hf : f ∈ magnusFilt α s k) (hfo : vanishesOutside hks S f)
    (hr : ∀ i ∈ I, r i ∈ R ∧ r i ∈ magnusFilt α s k ∧ vanishesOutside hks S (r i)) :
    ∃ b ∈ R, ∃ r' : ι → FreeGroup α,
      Relation (magnusFilt α s) (s-1) I c (b*f) r' ∧
      (b*f ∈ magnusFilt α s k ∧ vanishesOutside hks ∅ (b*f)) ∧
      ∀ i ∈ I, r' i ∈ R ∧ r' i ∈ magnusFilt α s k ∧ vanishesOutside hks ∅ (r' i) := by
  classical
  induction S using Finset.induction_on generalizing f r with
  | empty =>
    refine ⟨1, R.one_mem, r, ?_⟩
    simpa only [one_mul] using And.intro hrel (And.intro (And.intro hf hfo) hr)
  | insert x S hx ih =>
    let C := magnusFilt α s k
    by_cases hxk : wtWord (unitWt α) x = k
    · let H : Subgroup C := Subgroup.closure {g : C | ∃ i ∈ I, (g : FreeGroup α) = r i}
      have hH : H ≤ R.comap C.subtype := by
        apply (Subgroup.closure_le _).2
        rintro g ⟨i, hi, he⟩
        change (g : FreeGroup α) ∈ R
        rw [he]
        exact (hr i hi).1
      have hHO (w : FreeMonoid α) (hw : w ∉ insert x S) (hwk : wtWord (unitWt α) w = k) :
          H ≤ (zHom hk hks w hwk).ker := by
        apply (Subgroup.closure_le _).2
        rintro g ⟨i, hi, he⟩
        change zCoord s w (hwk ▸ hks) (g : FreeGroup α) = 0
        rw [he]
        exact (hr i hi).2.2 w hw hwk
      have hmem (i) (hi : i ∈ I) : (⟨r i,(hr i hi).2.1⟩ : C) ∈ H :=
        Subgroup.subset_closure ⟨i,hi,rfl⟩
      have hp : degree (magnusFilt α s) k (fun g => (zCoord s x (hxk ▸ hks) g : ℚ)) :=
        (degree_zCoord x (hxk ▸ hks)).mono (le_of_eq hxk)
      obtain ⟨b,hb,u,hu,he,hbzero,huzero⟩ :=
        zero_coordinate hrel (by omega) hf (fun i hi => (hr i hi).2.1) H hmem
          (zHom hk hks x hxk) (zCoord s x (hxk ▸ hks)) (fun _ => rfl) hp
      have hout (g : FreeGroup α) (hg : g ∈ C) (v : C) (hv : v ∈ H)
          (ho : vanishesOutside hks (insert x S) g)
          (hz : zCoord s x (hxk ▸ hks) ((v : FreeGroup α)*g) = 0) :
          vanishesOutside hks S ((v : FreeGroup α)*g) := by
        intro w hw hwk
        by_cases h : w = x
        · subst w
          exact hz
        · have hn : w ∉ insert x S := by simp [h,hw]
          have hv0 : zCoord s w (hwk ▸ hks) (v : FreeGroup α) = 0 := hHO w hn hwk hv
          rw [zCoord_mul hk hks w hwk v.property hg, hv0, ho w hn hwk, add_zero]
      obtain ⟨a, ha, r', hr'⟩ := ih he (C.mul_mem b.property hf) (hout f hf b hb hfo hbzero)
        (fun i hi => ⟨R.mul_mem (hH (hu i hi)) (hr i hi).1,
          C.mul_mem (u i).property (hr i hi).2.1,
          hout (r i) (hr i hi).2.1 (u i) (hu i hi) (hr i hi).2.2 (huzero i hi)⟩)
      refine ⟨a * (b : FreeGroup α), R.mul_mem ha (hH hb), r', ?_⟩
      simpa only [mul_assoc] using hr'
    · have hout (g : FreeGroup α) (h : vanishesOutside hks (insert x S) g) :
          vanishesOutside hks S g := by
        intro w hw hwk
        have hn : w ≠ x := fun he => hxk (he ▸ hwk)
        exact h w (by simp [hn,hw]) hwk
      exact ih hrel hf (hout f hfo) (fun i hi => ⟨(hr i hi).1, (hr i hi).2.1, hout _ (hr i hi).2.2⟩)

theorem succ_magnusFilt (hks : k < s) {g : FreeGroup α}
    (hg : g ∈ magnusFilt α s k) (h : vanishesOutside hks ∅ g) :
    g ∈ magnusFilt α s (k+1) := by
  rw [mem_magnusFilt, mem_layer_by_coeff (by omega : k+1 ≤ s)]
  intro w hw
  by_cases hlt : wtWord (unitWt α) w < k
  · exact cCoeff_layer hlt (mem_magnusFilt.mp hg)
  · exact h w (Finset.notMem_empty w) (by omega)

theorem relative_step (hk : 0 < k) (hks : k < s)
    (hrel : Relation (magnusFilt α s) (s-1) I c f r)
    (hf : f ∈ magnusFilt α s k) (hr : ∀ i ∈ I, r i ∈ R ∧ r i ∈ magnusFilt α s k) :
    ∃ b ∈ R, ∃ r' : ι → FreeGroup α,
      Relation (magnusFilt α s) (s-1) I c (b*f) r' ∧ b*f ∈ magnusFilt α s (k+1) ∧
      ∀ i ∈ I, r' i ∈ R ∧ r' i ∈ magnusFilt α s (k+1) := by
  classical
  let q (g : FreeGroup α) : ICut α s := (rho ℤ α s g : ICut α s) - 1
  let P (g : FreeGroup α) : Pol ℤ α := Classical.choose (Ideal.Quotient.mk_surjective (q g))
  have hP (g : FreeGroup α) : mkCut ℤ (unitWt α) s (P g) = q g :=
    Classical.choose_spec (Ideal.Quotient.mk_surjective (q g))
  let S := (P f).coeff.support ∪ I.biUnion (fun i => (P (r i)).coeff.support)
  have ho (g : FreeGroup α) (hg : (P g).coeff.support ⊆ S) : vanishesOutside hks S g := by
    intro w hw hwk
    change cCoeff (unitWt α) s w (hwk ▸ hks) (q g) = 0
    rw [← hP g, cCoeff_mk]
    exact Finsupp.notMem_support_iff.mp (fun hh => hw (hg hh))
  have hfo := ho f Finset.subset_union_left
  have hro (i : ι) (hi : i ∈ I) := ho (r i) (fun w h =>
    Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i,hi,h⟩))
  obtain ⟨b,hb,r',he,hbf,hr'⟩ := elim_outside hk hks S hrel hf hfo
    (fun i hi => ⟨(hr i hi).1, (hr i hi).2, hro i hi⟩)
  refine ⟨b,hb,r',he,succ_magnusFilt hks hbf.1 hbf.2,fun i hi => ?_⟩
  obtain ⟨h₁,h₂,h₃⟩ := hr' i hi
  exact ⟨h₁,succ_magnusFilt hks h₂ h₃⟩

theorem relative_magnus (hs : 1 ≤ s) (hrel : Relation (magnusFilt α s) (s-1) I c f r)
    (hr : ∀ i ∈ I, r i ∈ R) : ∃ b ∈ R, rho ℤ α s (b*f) = 1 := by
  have h : ∀ k, 1 ≤ k → k ≤ s → ∃ b ∈ R, ∃ r' : ι → FreeGroup α,
      Relation (magnusFilt α s) (s-1) I c (b*f) r' ∧ b*f ∈ magnusFilt α s k ∧
        ∀ i ∈ I, r' i ∈ R ∧ r' i ∈ magnusFilt α s k := by
    intro k
    induction k with
    | zero => omega
    | succ k ih =>
      intro hk hks
      by_cases h0 : k = 0
      · subst k
        refine ⟨1,R.one_mem,r,?_,magnusFilt_one s _,fun i hi => ⟨hr i hi,magnusFilt_one s _⟩⟩
        simpa only [one_mul] using hrel
      · obtain ⟨b,hb,r',he,hf',hr'⟩ := ih (by omega) (by omega)
        obtain ⟨a,ha,r'',he',hf'',hr''⟩ := relative_step (by omega : 0 < k) (by omega : k < s) he hf' hr'
        refine ⟨a*b,R.mul_mem ha hb,r'',?_,?_,hr''⟩
        · simpa only [mul_assoc] using he'
        · simpa only [mul_assoc] using hf''
  obtain ⟨b,hb,_,_,hbF,_⟩ := h s hs le_rfl
  refine ⟨b,hb,?_⟩
  change rho ℤ α s (b*f) ∈ nearOne s at hbF
  rwa [nearOne_cut, Subgroup.mem_bot] at hbF

end

end ImproveDim

namespace ImproveDim

open MonoidAlgebra
open OMA.S_mo_278759

noncomputable section

variable {G α : Type}

def gaEval (p : FunQ G) : MonoidAlgebra ℤ G →+ ℚ :=
  MonoidAlgebra.liftNC (Int.castRingHom ℚ).toAddMonoidHom p

@[simp] theorem gaEval_single (p : FunQ G) (g : G) (n : ℤ) :
    gaEval p (single g n) = (n : ℚ) * p g := by
  simp [gaEval]

variable [Group G]

@[simp] theorem gaEval_of (p : FunQ G) (g : G) :
    gaEval p (of ℤ G g) = p g := by
  simp [MonoidAlgebra.of]

@[simp] theorem gaEval_one (p : FunQ G) : gaEval p 1 = p 1 := by
  simp [MonoidAlgebra.one_def]

theorem gaEval_mul_of_left (a : G) (p : FunQ G) (x : MonoidAlgebra ℤ G) :
    gaEval p (of ℤ G a * x) = gaEval (shift a p) x := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [mul_add, map_add, hx, hy, map_add]
  | single g n => simp [MonoidAlgebra.of, MonoidAlgebra.single_mul_single]

theorem gaEval_delta (a : G) (p : FunQ G) (x : MonoidAlgebra ℤ G) :
    gaEval p ((of ℤ G a - 1) * x) = gaEval (delta a p) x := by
  rw [sub_mul, one_mul, map_sub, gaEval_mul_of_left]
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy =>
    rw [map_add, map_add, map_add, ← hx, ← hy]
    abel
  | single g n => simp [mul_sub]

theorem gaEval_steps {C : ℕ → Subgroup G} (p : FunQ G) (l : Steps C) :
    gaEval p (l.map fun a => of ℤ G a.2.val - 1).prod = diff l p 1 := by
  induction l generalizing p with
  | nil => simp [diff]
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons, gaEval_delta, ih, diff, Module.End.mul_apply]

theorem gaEval_augPow {s : ℕ} (hs : 1 ≤ s) {p : FunQ (FreeGroup α)}
    (hd : degree (magnusFilt α s) (s-1) p)
    {x : MonoidAlgebra ℤ (FreeGroup α)} (hx : x ∈ augPow (FreeGroup α) s) :
    gaEval p x = 0 := by
  have hk : augPow (FreeGroup α) s ≤ (gaEval p).ker := by
    rw [augPow, AddSubgroup.closure_le]
    rintro _ ⟨l,hl,rfl⟩
    let l' : Steps (magnusFilt α s) := l.map fun a => ⟨1, ⟨a, magnusFilt_one s a⟩⟩
    have hprod : (l'.map fun a => of ℤ (FreeGroup α) a.2.val - 1) =
        l.map (fun g => of ℤ (FreeGroup α) g - 1) := by
      simp [l', List.map_map, Function.comp_def]
    have hweights : (l'.map Sigma.fst).sum = s := by
      simp [l', List.map_map, Function.comp_def, hl]
    change gaEval p (l.map fun g => of ℤ (FreeGroup α) g - 1).prod = 0
    rw [← hprod, gaEval_steps, hd _ (by rw [hweights]; omega)]
    rfl
  exact hk hx

theorem coeff_augmentation_subgroup {R : Subgroup G} {a : MonoidAlgebra ℤ G}
    (ha : a ∈ augR R) {g : G} (hg : g ∉ R) : (a+1).coeff g = 0 := by
  classical
  let c : MonoidAlgebra ℤ G →+ ℤ :=
    { toFun := fun b => b.coeff g
      map_zero' := by simp
      map_add' := by simp }
  have h1 : (1 : MonoidAlgebra ℤ G).coeff g = 0 := by
    have hne : (1 : G) ≠ g := fun e => hg (e ▸ R.one_mem)
    simp [MonoidAlgebra.one_def, hne]
  have hR : augR R ≤ c.ker := by
    rw [augR, AddSubgroup.closure_le]
    rintro _ ⟨r,hr,rfl⟩
    have hne : r ≠ g := fun e => hg (e ▸ hr)
    change (of ℤ G r - 1).coeff g = 0
    simp [MonoidAlgebra.of, h1, hne]
  have h0 : a.coeff g = 0 := hR ha
  simp [h0, h1]

omit [Group G] in
theorem gaEval_sum (p : FunQ G) (a : MonoidAlgebra ℤ G) :
    gaEval p a = ∑ g ∈ a.coeff.support, (a.coeff g : ℚ) * p g := by
  conv_lhs => rw [← MonoidAlgebra.sum_coeff_single a]
  simp [Finsupp.sum]

theorem aug_relation {s : ℕ} (hs : 1 ≤ s) {R : Subgroup (FreeGroup α)} {f : FreeGroup α}
    (h : of ℤ (FreeGroup α) f - 1 ∈ augPow (FreeGroup α) s ⊔ augR R) :
    ∃ A : MonoidAlgebra ℤ (FreeGroup α),
      (∀ g ∈ A.coeff.support, g ∈ R) ∧
      Relation (magnusFilt α s) (s-1) A.coeff.support (fun g => A.coeff g) f id := by
  classical
  obtain ⟨x,hx,a,ha,he⟩ := AddSubgroup.mem_sup.mp h
  refine ⟨a+1,?_,?_⟩
  · intro g hg
    by_contra hg'
    exact (Finsupp.mem_support_iff.mp hg) (coeff_augmentation_subgroup ha hg')
  · intro p hp
    have h0 := congrArg (gaEval p) he
    rw [map_add, map_sub, gaEval_of, gaEval_one, gaEval_augPow hs hp hx, zero_add] at h0
    have heq : p f = gaEval p (a+1) := by
      rw [map_add, gaEval_one]
      exact (sub_eq_iff_eq_add.mp h0.symm)
    rw [heq, gaEval_sum]
    rfl

end

end ImproveDim

-- Problem: Improved dimension subgroups
-- Source: https://mathoverflow.net/questions/278759
-- Upstream: formal-conjectures statements/mo-278759.lean:0 (declaration OMA.S_mo_278759.main)
-- Credit: @apullin

theorem OMA.solution : type_of% @OMA.S_mo_278759.main := by
  intro α R _ s hs f h
  obtain ⟨A,hA,hrel⟩ := ImproveDim.aug_relation hs h
  obtain ⟨b,hb,hbF⟩ := ImproveDim.relative_magnus hs hrel hA
  have hf := ImproveDim.magnusKernel s (b*f) hbF
  have hm := Subgroup.mul_mem_sup (R.inv_mem hb) hf
  simpa only [inv_mul_cancel_left] using hm
